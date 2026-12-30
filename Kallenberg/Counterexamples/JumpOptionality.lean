/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.OptionalJumpDefinitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.Stopping

/-! # A pure-jump Markov process whose first jump is not optional

[kallenberg2021], Chapter 13.

The first jump of a homogeneous pure-jump Markov process need not be a stopping time of the
right-continuous filtration induced by the process, even after a change on a null set, when the
σ-field of the state space does not separate its points. On a standard Borel space it is one, see
`Kallenberg.isStoppingTime_jumpTime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PureJump

/-- A two-point state space whose σ-field is trivial. -/
private inductive State
  | zero
  | one
  deriving DecidableEq

private instance nodeStateMeasurableSpace : MeasurableSpace State := ⊥

/-- The fair coin law on `Bool`. -/
private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance nodeFairCoinIsProbabilityMeasure : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, Measure.add_apply, ENNReal.inv_two_add_inv_two]

private lemma fairCoin_singleton_true : fairCoin {true} = 1 / 2 := by
  simp [fairCoin, Measure.add_apply]

private lemma fairCoin_singleton_false : fairCoin {false} = 1 / 2 := by
  simp [fairCoin, Measure.add_apply]

private lemma fairCoin_singleton_true_ne_zero : fairCoin {true} ≠ 0 := by
  rw [fairCoin_singleton_true]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩

private lemma fairCoin_singleton_false_ne_zero : fairCoin {false} ≠ 0 := by
  rw [fairCoin_singleton_false]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩

/-- The jump time of the path with outcome `ω`: `1` for `true`, `2` for `false`. -/
private def jumpLaw (ω : Bool) : ℝ≥0 :=
  if ω then 1 else 2

private lemma jumpLaw_pos (ω : Bool) : 0 < jumpLaw ω := by
  cases ω <;> simp [jumpLaw]

private noncomputable def jumpProcess (t : ℝ≥0) (ω : Bool) : State :=
  if jumpLaw ω ≤ t then State.one else State.zero

private lemma jumpProcess_of_lt (ω : Bool) {r : ℝ≥0} (hr : r < jumpLaw ω) :
    jumpProcess r ω = State.zero := by
  simp [jumpProcess, not_le.mpr hr]

private lemma jumpProcess_at_jump (ω : Bool) :
    jumpProcess (jumpLaw ω) ω = State.one := by
  simp [jumpProcess]

private lemma isPureJumpPath_step {S : Type*} (a : ℝ≥0) (b₀ b₁ : S) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ if a ≤ t then b₁ else b₀) := by
  constructor
  · intro t
    by_cases h : a ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [h, h.trans hs.le]
    · have hlt : t < a := lt_of_not_ge h
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      simp [h, not_le.mpr hs.2]
  · intro t
    by_cases h : t ≤ a
    · refine ⟨b₀, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hs h))
    · have hlt : a < t := lt_of_not_ge h
      refine ⟨b₁, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      simp [hs.1.le]

private lemma jumpProcess_isPureJumpPath (ω : Bool) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ jumpProcess t ω) :=
  isPureJumpPath_step (jumpLaw ω) State.zero State.one

private lemma jumpTime_jumpProcess_one (ω : Bool) :
    jumpTime (fun t : ℝ≥0 ↦ jumpProcess t ω) 1 = jumpLaw ω := by
  rw [Kallenberg.Internal.JumpProcess.jumpTime_one]
  rw [Kallenberg.Internal.JumpProcess.nextJump_eq_coe_iff (jumpProcess_isPureJumpPath ω) 0 (jumpLaw ω)]
  refine ⟨jumpLaw_pos ω, ?_, ?_⟩
  · rw [jumpProcess_at_jump, jumpProcess_of_lt ω (jumpLaw_pos ω)]
    simp
  · intro r _ hr
    rw [jumpProcess_of_lt ω hr, jumpProcess_of_lt ω (jumpLaw_pos ω)]

private lemma measurable_to_bot {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (hβ : mβ = ⊥) (f : α → β) : @Measurable α β mα mβ f := by
  rw [hβ]
  intro s hs
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl <;> simp

private lemma adapted_induced {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    (X : ℝ≥0 → Ω → S) (hX : ∀ t, Measurable (X t)) :
    Adapted (Filtration.induced X hX) X := by
  intro t
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (X s) inferInstance) t le_rfl

private lemma induced_filtration_apply_eq_bot {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {mS : MeasurableSpace S} (hS : mS = ⊥) (X : ℝ≥0 → Ω → S)
    (hX : ∀ t, @Measurable _ _ mΩ mS (X t)) (t : ℝ≥0) :
    (@Filtration.induced Ω ℝ≥0 S mΩ mS _ X hX) t = ⊥ := by
  subst hS
  change ⨆ s ≤ t, MeasurableSpace.comap (X s) ⊥ = ⊥
  simp only [MeasurableSpace.comap_bot]
  refine le_antisymm ?_ bot_le
  exact iSup_le fun _ => iSup_le fun _ => le_rfl

private lemma induced_rightCont_apply_eq_bot {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {mS : MeasurableSpace S} (hS : mS = ⊥) (X : ℝ≥0 → Ω → S)
    (hX : ∀ t, @Measurable _ _ mΩ mS (X t)) (t : ℝ≥0) :
    (Filtration.rightCont (@Filtration.induced Ω ℝ≥0 S mΩ mS _ X hX)) t = ⊥ := by
  rw [Filtration.rightCont_eq]
  refine le_antisymm ?_ bot_le
  calc
    (⨅ j > t, (@Filtration.induced Ω ℝ≥0 S mΩ mS _ X hX) j) ≤
        (@Filtration.induced Ω ℝ≥0 S mΩ mS _ X hX) (t + 1) := iInf₂_le (t + 1) (lt_add_one t)
    _ = ⊥ := induced_filtration_apply_eq_bot hS X hX (t + 1)

private lemma isTransitionSemigroup_id (S : Type*) [MeasurableSpace S] :
    Kernel.IsTransitionSemigroup (fun _ : ℝ≥0 ↦ (Kernel.id : Kernel S S)) where
  isMarkovKernel _ := inferInstance
  zero := rfl
  add _ _ := (Kernel.id_comp Kernel.id).symm

private lemma measurable_jumpProcess : ∀ t, Measurable (jumpProcess t) :=
  fun t ↦ measurable_to_bot rfl (jumpProcess t)

private noncomputable def nodeFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
  Filtration.induced jumpProcess measurable_jumpProcess

private lemma nodeFiltration_apply_eq_bot (t : ℝ≥0) : nodeFiltration t = ⊥ :=
  induced_filtration_apply_eq_bot (Ω := Bool) (S := State) (mΩ := ⊤) (mS := ⊥)
    rfl jumpProcess measurable_jumpProcess t

private lemma nodeFiltration_rightCont_apply_eq_bot (t : ℝ≥0) :
    (Filtration.rightCont nodeFiltration) t = ⊥ :=
  induced_rightCont_apply_eq_bot (Ω := Bool) (S := State) (mΩ := ⊤) (mS := ⊥)
    rfl jumpProcess measurable_jumpProcess t

private lemma hasTransitionKernels_jumpProcess :
    HasTransitionKernels (jumpProcess : ℝ≥0 → Bool → State) nodeFiltration
      (fun _ _ ↦ (Kernel.id : Kernel State State)) fairCoin where
  adapted := adapted_induced jumpProcess measurable_jumpProcess
  isMarkovKernel := fun _ _ _ ↦ inferInstance
  condProb := by
    intro s t _ B hB
    rw [nodeFiltration_apply_eq_bot s, condExp_bot]
    rw [MeasurableSpace.measurableSet_bot_iff] at hB
    rcases hB with rfl | rfl
    · simp [Kernel.id_apply]
    · simpa [Kernel.id_apply] using (probReal_univ (μ := fairCoin))

private lemma eq_of_ae_eq_of_measure_singleton_ne_zero {Ω α : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → α} (h : f =ᵐ[P] g) {ω : Ω} (hω : P {ω} ≠ 0) : f ω = g ω := by
  by_contra hne
  have hzero : P {x | ¬ f x = g x} = 0 := ae_iff.mp h
  have hsub : ({ω} : Set Ω) ⊆ {x | ¬ f x = g x} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hne
  exact hω (measure_mono_null hsub hzero)

private lemma not_isStoppingTime_jumpProcess :
    ∀ τ : Bool → WithTop ℝ≥0,
      IsStoppingTime (Filtration.rightCont nodeFiltration) τ →
      ¬ ∀ᵐ ω ∂fairCoin, τ ω = jumpTime (fun t ↦ jumpProcess t ω) 1 := by
  intro τ hτ hae
  have hmeas : MeasurableSet[⊥] {ω : Bool | τ ω ≤ 1} := by
    have h := hτ 1
    rwa [nodeFiltration_rightCont_apply_eq_bot 1] at h
  have hτ_true : τ true = 1 := by
    have h := eq_of_ae_eq_of_measure_singleton_ne_zero hae fairCoin_singleton_true_ne_zero
    rw [jumpTime_jumpProcess_one true] at h
    simpa [jumpLaw] using h
  have hτ_false : τ false = 2 := by
    have h := eq_of_ae_eq_of_measure_singleton_ne_zero hae fairCoin_singleton_false_ne_zero
    rw [jumpTime_jumpProcess_one false] at h
    simpa [jumpLaw] using h
  have hmem_true : (true : Bool) ∈ {ω : Bool | τ ω ≤ 1} := by
    simp [hτ_true]
  have hnot_false : (false : Bool) ∉ {ω : Bool | τ ω ≤ 1} := by
    simp only [Set.mem_ofPred_eq, hτ_false, not_le]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  rw [MeasurableSpace.measurableSet_bot_iff] at hmeas
  rcases hmeas with hempty | huniv
  · rw [hempty] at hmem_true
    exact hmem_true
  · rw [huniv] at hnot_false
    exact hnot_false (Set.mem_univ false)

private lemma exists_counterexample :
    ∃ (Ω S : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace S) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
      (hX : ∀ t, Measurable (X t)),
      IsProbabilityMeasure P ∧ (∀ ω, IsPureJumpPath fun t ↦ X t ω) ∧
      (∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
        HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ μ (t - s)) P) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime (Filtration.induced X hX).rightCont τ →
        ¬ ∀ᵐ ω ∂P, τ ω = jumpTime (fun t ↦ X t ω) 1 := by
  let hX : ∀ t, Measurable (jumpProcess t) := measurable_jumpProcess
  refine ⟨Bool, State, ⊤, ⊥, fairCoin, jumpProcess, hX, inferInstance, ?_, ?_, ?_⟩
  · exact jumpProcess_isPureJumpPath
  · refine ⟨fun _ : ℝ≥0 ↦ (Kernel.id : Kernel State State),
      isTransitionSemigroup_id State, ?_⟩
    exact hasTransitionKernels_jumpProcess
  · exact not_isStoppingTime_jumpProcess

end Kallenberg.Internal.PureJump

namespace Kallenberg

/-- The first jump of a homogeneous Markov process of pure jump type need not be a stopping time of
the right-continuous filtration that the process induces, even after a change on a null set, when
the σ-field of the state space does not separate its points. -/
theorem exists_hasTransitionKernels_isPureJumpPath_not_isStoppingTime_jumpTime :
    ∃ (Ω S : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace S) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
      (hX : ∀ t, Measurable (X t)),
      IsProbabilityMeasure P ∧ (∀ ω, IsPureJumpPath fun t ↦ X t ω) ∧
      (∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
        HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ μ (t - s)) P) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime (Filtration.induced X hX).rightCont τ →
        ¬ ∀ᵐ ω ∂P, τ ω = jumpTime (fun t ↦ X t ω) 1 := by
  exact Internal.PureJump.exists_counterexample

end Kallenberg
