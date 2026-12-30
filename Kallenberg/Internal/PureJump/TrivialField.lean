/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.JumpProcess.Definitions

/-! # Auxiliary results: The two-point group with the trivial field

Lemmas for the proofs of the statements of `Kallenberg.Counterexamples.CompoundPoisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PureJump

/-- The two-point group, as a type synonym of `ZMod 2` whose underlying type does not expose the
discrete measurable-space structure of `ZMod 2`. -/
private def Group2 : Type := ZMod 2

private instance nodeGroup2AddCommGroup : AddCommGroup Group2 :=
  inferInstanceAs (AddCommGroup (ZMod 2))

private instance nodeGroup2MeasurableSpace : MeasurableSpace Group2 := ⊥

private def zero2 : Group2 := (0 : ZMod 2)

private def one2 : Group2 := (1 : ZMod 2)

private lemma zero2_ne_one2 : zero2 ≠ one2 := by
  intro h
  have h' : (0 : ZMod 2) = (1 : ZMod 2) := h
  exact absurd h' (by decide)

private lemma measurable_to_trivial {α : Type*} [MeasurableSpace α] (f : α → Group2) :
    Measurable f := by
  intro s hs
  change MeasurableSet[⊥] s at hs
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl <;> simp

private lemma measurableAdd₂_group2 : MeasurableAdd₂ Group2 :=
  ⟨measurable_to_trivial _⟩

private lemma measurableNeg_group2 : MeasurableNeg Group2 :=
  ⟨measurable_to_trivial _⟩

private lemma map_eq_of_trivial {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω₁ → Group2) (g : Ω₂ → Group2) : P.map f = Q.map g := by
  have hf : Measurable f := measurable_to_trivial f
  have hg : Measurable g := measurable_to_trivial g
  ext s hs
  change MeasurableSet[⊥] s at hs
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl
  · simp
  · rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ]
    simp

private lemma identDistrib_to_trivial {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω₁ → Group2) (g : Ω₂ → Group2) : IdentDistrib f g P Q :=
  ⟨(measurable_to_trivial f).aemeasurable, (measurable_to_trivial g).aemeasurable,
    map_eq_of_trivial f g⟩

private noncomputable def stepProcess (t : ℝ≥0) (_ : Unit) : Group2 :=
  if (1 : ℝ≥0) ≤ t then one2 else zero2

private lemma isPureJumpPath_stepProcess (ω : Unit) :
    IsPureJumpPath fun t : ℝ≥0 ↦ stepProcess t ω := by
  constructor
  · intro t
    by_cases h : (1 : ℝ≥0) ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [stepProcess, h, h.trans hs.le]
    · have hlt : t < 1 := lt_of_not_ge h
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      simp [stepProcess, h, not_le.mpr hs.2]
  · intro t
    by_cases h : t ≤ 1
    · refine ⟨zero2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : s < 1 := lt_of_lt_of_le hs h
      simp [stepProcess, not_le.mpr hs1]
    · have hlt : 1 < t := lt_of_not_ge h
      refine ⟨one2, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      simp [stepProcess, hs.1.le]

private lemma induced_filtration_eq_bot (X : ℝ≥0 → Unit → Group2)
    (hXm : ∀ t, Measurable (X t)) (s : ℝ≥0) :
    (Filtration.induced X hXm) s = ⊥ := by
  change ⨆ r ≤ s, MeasurableSpace.comap (X r) (⊥ : MeasurableSpace Group2) = ⊥
  simp only [MeasurableSpace.comap_bot]
  exact le_antisymm (iSup_le fun _ => iSup_le fun _ => le_rfl) bot_le

universe v

set_option linter.unusedVariables false in
/-- There exists a measurable Abelian group with a pure-jump process whose increments are stationary
and whose increment at time `t` is independent of the filtration induced by the process up to `s`,
for `s ≤ t`, yet which is not compound Poisson on any extension of the probability space.
This disproves the implication (ii) ⇒ (iii) of [kallenberg2021], Corollary 13.8 without a
standard-Borel assumption. -/
theorem exists_hasStationaryIncrements_indep_not_isCompoundPoisson :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : MeasurableSpace S) (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → S) (hXm : ∀ t, Measurable (X t)),
      MeasurableAdd₂ S ∧ MeasurableNeg S ∧ IsProbabilityMeasure P ∧ (∀ ω, IsPureJumpPath fun t ↦ X t ω) ∧
        (HasStationaryIncrements X P ∧ ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (Filtration.induced X hXm s) P) ∧
        ¬ ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧ IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P' := by
  let hXm : ∀ t, Measurable (stepProcess t) := fun t => measurable_to_trivial (stepProcess t)
  refine ⟨Group2, inferInstance, nodeGroup2MeasurableSpace, Unit, inferInstance, Measure.dirac (),
    stepProcess, hXm, measurableAdd₂_group2, measurableNeg_group2, inferInstance, ?_, ?_, ?_⟩
  · intro ω
    exact isPureJumpPath_stepProcess ω
  · constructor
    · intro s t h
      exact identDistrib_to_trivial
        (fun ω : Unit ↦ stepProcess (s + h) ω - stepProcess s ω)
        (fun ω : Unit ↦ stepProcess (t + h) ω - stepProcess t ω)
    · intro s t _hst
      rw [show MeasurableSpace.comap (fun ω ↦ stepProcess t ω - stepProcess s ω) inferInstance = ⊥ from
        MeasurableSpace.comap_bot, induced_filtration_eq_bot stepProcess hXm s]
      exact indep_bot_left ⊥
  · rintro ⟨Ω', mΩ', P', π, Y, N, q, c, _, _, _, _, hcp⟩
    rcases hcp with ⟨κ, _hκ, hpp⟩
    have hpois : IsPoissonCounting N c P' := hpp.isPoissonCounting
    have hae : ∀ᵐ ω ∂P', ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω := hpp.ae_eq
    have hzero_ae : ∀ᵐ ω ∂P', N 0 ω = 0 := hpois.zero_ae
    have hinc : HasLaw (fun ω ↦ N 1 ω - N 0 ω) (poissonMeasure c) P' := by
      simpa using hpois.hasLaw_increment 0 1
    have hB : P' {ω | N 1 ω - N 0 ω = 0} = poissonMeasure c {0} := by
      have h := hinc.measure_eq (p := fun n : ℕ => n = 0) (measurableSet_singleton 0)
      simpa using h
    have hBpos : 0 < P' {ω | N 1 ω - N 0 ω = 0} := by
      rw [hB, poissonMeasure_singleton]
      positivity
    have hA0 : P' {ω | N 0 ω ≠ 0} = 0 := by
      rw [ae_iff] at hzero_ae
      exact hzero_ae
    have hAeq : P' {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω} = 0 := by
      rw [ae_iff] at hae
      exact hae
    have hsub : {ω | N 1 ω - N 0 ω = 0} ⊆
        {ω | N 0 ω ≠ 0} ∪ {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω} := by
      intro ω hω
      by_cases h0 : N 0 ω = 0
      · by_cases ht : ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω
        · exfalso
          have hN1 : N 1 ω = 0 := by
            simpa [h0] using hω
          have h1 : (stepProcess 1 ∘ π) ω = one2 := by
            simp [Function.comp, stepProcess]
          have h0' : (stepProcess 0 ∘ π) ω = zero2 := by
            simp [Function.comp, stepProcess]
          have hY : Y (N 1 ω) ω = Y (N 0 ω) ω := by rw [hN1, h0]
          have h_eq : one2 = zero2 := by
            calc
              one2 = (stepProcess 1 ∘ π) ω := h1.symm
              _ = Y (N 1 ω) ω := ht 1
              _ = Y (N 0 ω) ω := hY
              _ = (stepProcess 0 ∘ π) ω := (ht 0).symm
              _ = zero2 := h0'
          exact zero2_ne_one2 h_eq.symm
        · exact Or.inr ht
      · exact Or.inl h0
    have hzeroB : P' {ω | N 1 ω - N 0 ω = 0} = 0 := by
      have hle : P' {ω | N 1 ω - N 0 ω = 0} ≤
          P' ({ω | N 0 ω ≠ 0} ∪ {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω}) :=
        measure_mono hsub
      have hle2 : P' ({ω | N 0 ω ≠ 0} ∪ {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω}) ≤
          P' {ω | N 0 ω ≠ 0} + P' {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω} :=
        measure_union_le _ _
      have hsum : P' {ω | N 0 ω ≠ 0} + P' {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω} = 0 := by
        rw [hA0, hAeq, add_zero]
      have hle0 : P' {ω | N 1 ω - N 0 ω = 0} ≤ 0 := by
        calc
          P' {ω | N 1 ω - N 0 ω = 0}
              ≤ P' ({ω | N 0 ω ≠ 0} ∪ {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω}) := hle
          _ ≤ P' {ω | N 0 ω ≠ 0} + P' {ω | ¬ ∀ t, (stepProcess t ∘ π) ω = Y (N t ω) ω} := hle2
          _ = 0 := hsum
      exact le_antisymm hle0 zero_le
    exact hBpos.ne' hzeroB

end Kallenberg.Internal.PureJump
