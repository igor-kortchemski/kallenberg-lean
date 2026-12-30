/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.CouplingENNReal
public import Kallenberg.Internal.ErgodicTheory.EntropyInformationBasics
public import Kallenberg.Internal.ErgodicTheory.ConditionalInformationBound
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyChainRule
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.VaryingFunctionErgodicTheorem
public import Mathlib.Probability.Martingale.Convergence

/-! # Auxiliary results: The Shannon, McMillan and Breiman theorem: almost sure convergence

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InformationLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

section Reductions

/-- The information of a random element pulled back along a measure-preserving map is the
composition of the original information with the map. -/
theorem information_comp_measurePreserving
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {Φ : Ω' → Ω}
    (hΦ : MeasurePreserving Φ P' P)
    {X : Ω → S} (hX : Measurable X) :
    information P' (X ∘ Φ) = fun ω ↦ information P X (Φ ω) := by
  funext ω
  unfold information
  have hA : MeasurableSet (X ⁻¹' {X (Φ ω)}) := hX (measurableSet_singleton _)
  have hpre : (X ∘ Φ) ⁻¹' {(X ∘ Φ) ω} = Φ ⁻¹' (X ⁻¹' {X (Φ ω)}) := rfl
  rw [hpre]
  have hmeas : P (X ⁻¹' {X (Φ ω)}) = P' (Φ ⁻¹' (X ⁻¹' {X (Φ ω)})) := by
    rw [← Measure.map_apply hΦ.measurable hA, hΦ.map_eq]
  simp only [Measure.real_def]
  rw [hmeas]

/-- The conditional information of a countably valued random element pulled back along a
measure-preserving map is almost surely the composition of the original conditional information
with the map. -/
theorem condInformation_comp_measurePreserving
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Φ : Ω' → Ω} (hΦ : MeasurePreserving Φ P' P)
    (𝓖 : MeasurableSpace Ω) (h𝓖 : 𝓖 ≤ m)
    {X : Ω → S} (hX : Measurable[m] X) :
    condInformation (𝓖.comap Φ) P' (X ∘ Φ) =ᵐ[P']
      fun ω ↦ condInformation 𝓖 P X (Φ ω) := by
  classical
  let A : S → Set Ω := fun j ↦ X ⁻¹' {j}
  let f : S → Ω → ℝ := fun j ↦ (A j).indicator (fun _ ↦ (1 : ℝ))
  have hA : ∀ j, MeasurableSet[m] (A j) := fun j ↦ hX (measurableSet_singleton j)
  have hf : ∀ j, Integrable (f j) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hA j)
  have hce : ∀ j, P'⟦Φ ⁻¹' A j | 𝓖.comap Φ⟧ =ᵐ[P'] P⟦A j | 𝓖⟧ ∘ Φ := by
    intro j
    have h := condExp_comp_measurePreserving h𝓖 hΦ (hf j)
    rw [show (f j) ∘ Φ = (Φ ⁻¹' A j).indicator (fun _ ↦ (1 : ℝ)) from rfl] at h
    exact h
  have hall : ∀ᵐ ω ∂P', ∀ j, (P'⟦Φ ⁻¹' A j | 𝓖.comap Φ⟧) ω = (P⟦A j | 𝓖⟧) (Φ ω) := by
    rw [ae_all_iff]
    refine fun j ↦ ?_
    filter_upwards [hce j] with ω hω
    exact hω
  filter_upwards [hall] with ω hω
  let j := X (Φ ω)
  have hpre : (X ∘ Φ) ⁻¹' {(X ∘ Φ) ω} = Φ ⁻¹' A j := rfl
  change ENNReal.negLog ((P'⟦(X ∘ Φ) ⁻¹' {(X ∘ Φ) ω} | 𝓖.comap Φ⟧) ω) =
    ENNReal.negLog ((P⟦X ⁻¹' {X (Φ ω)} | 𝓖⟧) (Φ ω))
  rw [hpre]
  simpa [A, j] using congrArg ENNReal.negLog (hω j)

/-- The conditional entropy of a countably valued random element pulled back along a
measure-preserving map is the original conditional entropy. -/
theorem condEntropy_comp_measurePreserving
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Φ : Ω' → Ω} (hΦ : MeasurePreserving Φ P' P)
    (𝓖 : MeasurableSpace Ω) (h𝓖 : 𝓖 ≤ m)
    {X : Ω → S} (hX : Measurable[m] X) :
    condEntropy (𝓖.comap Φ) P' (X ∘ Φ) = condEntropy 𝓖 P X := by
  have hce := condInformation_comp_measurePreserving hΦ 𝓖 h𝓖 hX
  have hmeas : Measurable[m] (condInformation (m := m) 𝓖 P X) :=
    measurable_condInformation (P := P) 𝓖 hX
  calc condEntropy (𝓖.comap Φ) P' (X ∘ Φ)
      = ∫⁻ ω, condInformation (m := m) 𝓖 P X (Φ ω) ∂P' := lintegral_congr_ae hce
    _ = ∫⁻ y, condInformation (m := m) 𝓖 P X y ∂P :=
      @MeasurePreserving.lintegral_comp Ω' Ω m' m P' P Φ hΦ
        (condInformation (m := m) 𝓖 P X) hmeas

/-- The information of a countably valued random element is measurable. -/
theorem measurable_information {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {X : Ω → S} (hX : Measurable X) : Measurable (information P X) := by
  let h : S → ℝ≥0∞ := fun j ↦ ENNReal.negLog (P.real (X ⁻¹' {j}))
  have hh : Measurable h := measurable_of_countable h
  have hcomp : information P X = h ∘ X := rfl
  rw [hcomp]
  exact hh.comp hX

/-- The entropy of a countably valued random element pulled back along a measure-preserving map
is the original entropy. -/
theorem entropy_comp_measurePreserving
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Φ : Ω' → Ω} (hΦ : MeasurePreserving Φ P' P)
    {X : Ω → S} (hX : Measurable X) :
    entropy P' (X ∘ Φ) = entropy P X := by
  have hinfo := information_comp_measurePreserving hΦ hX
  have hmeas : Measurable (information P X) := measurable_information hX
  calc entropy P' (X ∘ Φ)
      = ∫⁻ ω, information P' (X ∘ Φ) ω ∂P' := rfl
    _ = ∫⁻ ω, information P X (Φ ω) ∂P' :=
        lintegral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hinfo ω)
    _ = ∫⁻ y, information P X y ∂P :=
        @MeasurePreserving.lintegral_comp Ω' Ω m' m P' P Φ hΦ (information P X) hmeas

end Reductions

section Canonical

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- The filtration generated by the past coordinates `x_{-1}, …, x_{-n}` of a two-sided
sequence. -/
noncomputable def pastFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → S)) where
  seq n := ⨆ i : Fin n,
    MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) inferInstance
  mono' := by
    intro n m hnm
    refine iSup_le fun i ↦ ?_
    exact le_iSup (fun j : Fin m ↦
      MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((j : ℤ) + 1))) inferInstance)
      ⟨i.1, lt_of_lt_of_le i.2 hnm⟩
  le' := by
    intro n
    refine iSup_le fun i ↦ ?_
    exact (measurable_pi_apply (-((i : ℤ) + 1))).comap_le

omit [Countable S] [MeasurableSingletonClass S] in
/-- The supremum of the past filtration is the σ-field generated by all the past coordinates
`x_{-1}, x_{-2}, …` of a two-sided sequence. -/
lemma iSup_pastFiltration :
    (⨆ n, pastFiltration (S := S) n) =
      ⨆ k : ℕ, MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((k : ℤ) + 1))) inferInstance := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    change (⨆ i : Fin n, MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) inferInstance) ≤ _
    refine iSup_le fun i ↦ ?_
    exact le_iSup (fun k : ℕ ↦
      MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((k : ℤ) + 1))) inferInstance) i.1
  · refine iSup_le fun k ↦ ?_
    refine le_trans ?_ (le_iSup (fun n ↦ pastFiltration (S := S) n) (k + 1))
    change _ ≤ (⨆ i : Fin (k + 1),
      MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) inferInstance)
    exact le_iSup (fun i : Fin (k + 1) ↦
      MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) inferInstance)
      ⟨k, Nat.lt_succ_self k⟩

/-- Iterating the unit shift of a two-sided sequence by `n` shifts the index by `n`. -/
theorem shiftPath_one_iterate_int {S : Type*} (n : ℕ) :
    (shiftPath (1 : ℤ))^[n] = fun (x : ℤ → S) (i : ℤ) ↦ x (i + n) := by
  induction n with
  | zero =>
    funext x i
    simp
  | succ n ih =>
    funext x i
    rw [Function.iterate_succ_apply']
    rw [ih]
    simp only [shiftPath]
    congr 1
    push_cast
    ring

omit [Countable S] [MeasurableSingletonClass S] in
/-- Pulling back the past filtration by the shift `T^{n+1}` gives the σ-field generated by the
coordinates `x_1, …, x_n`. -/
lemma pastFiltration_comap_shift (n : ℕ) :
    (pastFiltration (S := S) n).comap ((shiftPath (1 : ℤ))^[n + 1]) =
      ⨆ j : Fin n, MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance := by
  change (⨆ i : Fin n,
    MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) inferInstance).comap _ = _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  trans ⨆ i : Fin n,
    MeasurableSpace.comap (fun x : ℤ → S ↦ x ((i.rev : ℤ) + 1)) inferInstance
  · refine iSup_congr fun i ↦ ?_
    rw [show ((fun x : ℤ → S ↦ x (-((i : ℤ) + 1))) ∘ (shiftPath (1 : ℤ))^[n + 1]) =
      fun x : ℤ → S ↦ x ((i.rev : ℤ) + 1) from ?_]
    funext x
    simp only [Function.comp_apply, shiftPath_one_iterate_int]
    congr 1
    rw [Fin.val_rev]
    have hi : (i : ℕ) < n := i.isLt
    omega
  · have h := Equiv.iSup_comp (Fin.revPerm (n := n)) (g := fun j : Fin n ↦
      MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance)
    simpa [Fin.revPerm] using h

/-- The conditional information `g_n = I(x_0 | x_{-1}, …, x_{-n})` of the zeroth coordinate of a
two-sided sequence given its `n` past coordinates. -/
noncomputable def condInformationPast (Q : Measure (ℤ → S)) (n : ℕ) (x : ℤ → S) : ℝ≥0∞ :=
  condInformation (pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) x

/-- The limit `g = I(x_0 | x_{-1}, x_{-2}, …)` of `condInformationPast`. -/
noncomputable def condInformationPastLimit (Q : Measure (ℤ → S)) (x : ℤ → S) : ℝ≥0∞ :=
  condInformation (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) x

/-- A special case of [kallenberg2021], Lemma 25.30, for the past filtration of a two-sided
sequence: `E sup_n g_n ≤ H(x_0) + 1`. -/
theorem lintegral_iSup_condInformationPast_le_entropy_add_one
    {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q] :
    ∫⁻ x, ⨆ n, condInformationPast Q n x ∂Q ≤
      entropy Q (fun x : ℤ → S ↦ x 0) + 1 :=
  lintegral_iSup_condInformation_le_entropy_add_one (P := Q)
    (measurable_pi_apply (0 : ℤ)) (pastFiltration (S := S))

/-- The conditional expectation of the indicator of an event is almost surely strictly positive
on the event itself. -/
private lemma ae_pos_condExp_indicator {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {A : Set Ω}
    (hA : MeasurableSet[m₀] A) :
    ∀ᵐ x ∂μ, x ∈ A → 0 < (μ⟦A | m⟧) x := by
  classical
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hM_nonneg : 0 ≤ᵐ[μ] μ[f | m] := by
    refine condExp_nonneg (Eventually.of_forall fun x ↦ ?_)
    simp only [f, Pi.zero_apply, Set.indicator_apply]
    split_ifs <;> norm_num
  have hM_meas : Measurable[m] (μ[f | m]) := stronglyMeasurable_condExp.measurable
  let B0 : Set Ω := {x | (μ[f | m]) x = 0}
  have hB0_m : MeasurableSet[m] B0 := hM_meas (measurableSet_singleton 0)
  have hB0 : MeasurableSet[m₀] B0 := hm B0 hB0_m
  have hset : ∫ x in B0, (μ[f | m]) x ∂μ = ∫ x in B0, f x ∂μ :=
    setIntegral_condExp hm hf hB0_m
  have hleft : ∫ x in B0, (μ[f | m]) x ∂μ = 0 := by
    have hcongr := setIntegral_congr_fun (μ := μ) hB0
      (f := fun x ↦ (μ[f | m]) x) (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ hx)
    rw [hcongr]
    simp
  have hright : ∫ x in B0, f x ∂μ = μ.real (A ∩ B0) := by
    rw [show f = A.indicator (fun _ ↦ (1 : ℝ)) from rfl]
    rw [setIntegral_indicator hA]
    rw [Set.inter_comm]
    simp [Measure.real_def]
  have hzero : μ.real (A ∩ B0) = 0 := by
    rw [← hright, ← hset, hleft]
  have hnull_inter : μ (A ∩ B0) = 0 :=
    (measureReal_eq_zero_iff (μ := μ) (s := A ∩ B0)).mp hzero
  have hnull : ∀ᵐ x ∂μ, x ∉ A ∩ B0 := measure_eq_zero_iff_ae_notMem.mp hnull_inter
  filter_upwards [hM_nonneg, hnull] with x hnonneg hnot hxA
  have hne : (μ[f | m]) x ≠ 0 := fun h0 ↦ hnot ⟨hxA, h0⟩
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Step for [kallenberg2021], Theorem 25.29: the conditional information `g_n` converges almost
surely to `g = I(x_0 | x_{-1}, x_{-2}, …)`. -/
theorem tendsto_condInformationPast {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ condInformationPast Q n x) atTop
      (𝓝 (condInformationPastLimit Q x)) := by
  classical
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hle : (⨆ n, pastFiltration (S := S) n) ≤
      (inferInstance : MeasurableSpace (ℤ → S)) :=
    iSup_le fun n ↦ (pastFiltration (S := S)).le n
  let A : S → Set (ℤ → S) := fun j ↦ X0 ⁻¹' {j}
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ hX0 (measurableSet_singleton j)
  have hlim_j : ∀ j : S, ∀ᵐ x ∂Q,
      Tendsto (fun n ↦ (Q⟦A j | pastFiltration (S := S) n⟧) x) atTop
        (𝓝 ((Q⟦A j | ⨆ n, pastFiltration (S := S) n⟧) x)) := by
    intro j
    have h := tendsto_ae_condExp (μ := Q) (ℱ := pastFiltration (S := S))
      ((A j).indicator fun _ ↦ (1 : ℝ))
    simpa [A] using h
  have hpos_j : ∀ j : S, ∀ᵐ x ∂Q,
      x ∈ A j → 0 < (Q⟦A j | ⨆ n, pastFiltration (S := S) n⟧) x := fun j ↦
    ae_pos_condExp_indicator (μ := Q) hle (hA j)
  have hconv_all : ∀ᵐ x ∂Q, ∀ j : S,
      Tendsto (fun n ↦ (Q⟦A j | pastFiltration (S := S) n⟧) x) atTop
        (𝓝 ((Q⟦A j | ⨆ n, pastFiltration (S := S) n⟧) x)) := by
    rw [ae_all_iff]
    exact hlim_j
  have hpos_all : ∀ᵐ x ∂Q, ∀ j : S,
      x ∈ A j → 0 < (Q⟦A j | ⨆ n, pastFiltration (S := S) n⟧) x := by
    rw [ae_all_iff]
    exact hpos_j
  filter_upwards [hconv_all, hpos_all] with x hconv hpos
  let j : S := X0 x
  have hxmem : x ∈ A j := rfl
  have hposj : 0 < (Q⟦A j | ⨆ n, pastFiltration (S := S) n⟧) x := hpos j hxmem
  have hcont := (continuousAt_negLog hposj).tendsto.comp (hconv j)
  simpa [condInformationPast, condInformationPastLimit, condInformation, A, X0, j,
    Function.comp_def] using hcont

/-- Step for [kallenberg2021], Theorem 25.29: the conditional entropy `H(x_0 | x_{-1}, x_{-2}, …)`
is finite if `H(x_0)` is finite. -/
theorem condEntropy_past_lt_top {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (hH : entropy Q (fun x : ℤ → S ↦ x 0) < ∞) :
    condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) < ∞ := by
  classical
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hmeas : ∀ n : ℕ, Measurable (condInformationPast Q n) := fun n ↦
    measurable_condInformation (P := Q) (pastFiltration (S := S) n) hX0
  have hmeas_sup : Measurable (fun x ↦ ⨆ n, condInformationPast Q n x) :=
    Measurable.iSup hmeas
  have hbound := lintegral_iSup_condInformationPast_le_entropy_add_one (S := S) (Q := Q)
  have hfin_sup : (∫⁻ x, ⨆ n, condInformationPast Q n x ∂Q) < ∞ :=
    hbound.trans_lt (by simp [hH])
  have hae_sup_lt : ∀ᵐ x ∂Q, (⨆ n, condInformationPast Q n x) < ∞ :=
    ae_lt_top hmeas_sup hfin_sup.ne
  have hae_le : ∀ᵐ x ∂Q, condInformationPastLimit Q x ≤ ⨆ n, condInformationPast Q n x := by
    filter_upwards [tendsto_condInformationPast (S := S) (Q := Q)] with x hx
    exact le_of_tendsto hx (Eventually.of_forall fun n ↦ le_iSup (fun n ↦ condInformationPast Q n x) n)
  change ∫⁻ x, condInformationPastLimit Q x ∂Q < ∞
  exact (lintegral_mono_ae hae_le).trans_lt hfin_sup

omit [Countable S] [MeasurableSingletonClass S] in
private lemma iSup_lt_eq_iSup_fin (k : ℕ) :
    (⨆ (j : ℕ), ⨆ (_ : j < k),
      MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance) =
      ⨆ j : Fin k,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    exact le_iSup (fun i : Fin k ↦
      MeasurableSpace.comap (fun x : ℤ → S ↦ x ((i : ℤ) + 1)) inferInstance) ⟨j, hj⟩
  · refine iSup_le fun i ↦ ?_
    exact le_iSup₂_of_le (i : ℕ) i.isLt le_rfl

/-- Step for [kallenberg2021], Theorem 25.29: if the shift `T` preserves `Q`, then for every `k` the
conditional information `I(x_{k+1} | x_1, …, x_k)` is almost surely `g_k ∘ T^{k+1}`. -/
theorem condInformation_shift_eq_condInformationPast {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (hT : MeasurePreserving (shiftPath (1 : ℤ)) Q Q) (k : ℕ) :
    condInformation (⨆ j < k,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance) Q
        (fun x : ℤ → S ↦ x ((k : ℤ) + 1)) =ᵐ[Q]
      fun x ↦ condInformationPast Q k ((shiftPath (1 : ℤ))^[k + 1] x) := by
  let T : (ℤ → S) → (ℤ → S) := shiftPath (1 : ℤ)
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hTk : MeasurePreserving (T^[k + 1]) Q Q := hT.iterate (k + 1)
  have hfield : (⨆ j < k,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance) =
      (pastFiltration (S := S) k).comap (T^[k + 1]) := by
    rw [iSup_lt_eq_iSup_fin, pastFiltration_comap_shift]
  have hXk : (fun x : ℤ → S ↦ x ((k : ℤ) + 1)) = X0 ∘ (T^[k + 1]) := by
    funext x
    simp only [X0, T, Function.comp_apply, shiftPath_one_iterate_int]
    congr 1
    push_cast
    ring
  have hred := condInformation_comp_measurePreserving (P := Q) (P' := Q) hTk
    (pastFiltration (S := S) k) ((pastFiltration (S := S)).le k) (X := X0) hX0
  rw [← hfield, ← hXk] at hred
  simpa [condInformationPast, T] using hred

/-- If the shift preserves `Q`, then for every `k` the conditional entropy
`H(x_{k+1} | x_1, …, x_k)` is `H(x_0 | x_{-1}, …, x_{-k})`. -/
theorem condEntropy_shift_eq_condEntropyPast {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (hT : MeasurePreserving (shiftPath (1 : ℤ)) Q Q) (k : ℕ) :
    condEntropy (⨆ j < k,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance) Q
        (fun x : ℤ → S ↦ x ((k : ℤ) + 1)) =
      condEntropy (pastFiltration (S := S) k) Q (fun x : ℤ → S ↦ x 0) := by
  let T : (ℤ → S) → (ℤ → S) := shiftPath (1 : ℤ)
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hTk : MeasurePreserving (T^[k + 1]) Q Q := hT.iterate (k + 1)
  have hfield : (⨆ j < k,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x ((j : ℤ) + 1)) inferInstance) =
      (pastFiltration (S := S) k).comap (T^[k + 1]) := by
    rw [iSup_lt_eq_iSup_fin, pastFiltration_comap_shift]
  have hXk : (fun x : ℤ → S ↦ x ((k : ℤ) + 1)) = X0 ∘ (T^[k + 1]) := by
    funext x
    simp only [X0, T, Function.comp_apply, shiftPath_one_iterate_int]
    congr 1
    push_cast
    ring
  have hred := condEntropy_comp_measurePreserving (P := Q) (P' := Q) hTk
    (pastFiltration (S := S) k) ((pastFiltration (S := S)).le k) (X := X0) hX0
  rw [← hfield, ← hXk] at hred
  exact hred

/-- Step for [kallenberg2021], Theorem 25.29: if the shift `T` preserves `Q`, then almost surely,
for every `n`, the information of `(x_1, …, x_n)` is the sum `∑_{k < n} g_k ∘ T^{k+1}`. -/
theorem information_eq_sum_condInformationPast {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (hT : MeasurePreserving (shiftPath (1 : ℤ)) Q Q) :
    ∀ᵐ x ∂Q, ∀ n : ℕ,
      information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x =
        ∑ k ∈ Finset.range n,
          condInformationPast Q k ((shiftPath (1 : ℤ))^[k + 1] x) := by
  classical
  let T : (ℤ → S) → (ℤ → S) := shiftPath (1 : ℤ)
  let ξ' : ℕ → (ℤ → S) → S := fun k x ↦ x ((k : ℤ) + 1)
  have hξ' : ∀ k, Measurable (ξ' k) := fun k ↦ measurable_pi_apply _
  have hstep : ∀ k : ℕ,
      condInformation (⨆ j < k, MeasurableSpace.comap (ξ' j) inferInstance) Q (ξ' k) =ᵐ[Q]
        fun x ↦ condInformationPast Q k (T^[k + 1] x) := fun k ↦ by
    simpa [ξ', T] using condInformation_shift_eq_condInformationPast (S := S) (Q := Q) hT k
  have hstep_all : ∀ᵐ x ∂Q, ∀ k : ℕ,
      condInformation (⨆ j < k, MeasurableSpace.comap (ξ' j) inferInstance) Q (ξ' k) x =
        condInformationPast Q k (T^[k + 1] x) := by
    rw [ae_all_iff]
    exact hstep
  rw [ae_all_iff]
  intro n
  filter_upwards [information_ae_eq_sum_condInformation (P := Q) (ξ := ξ') hξ' n, hstep_all]
    with x hx hst
  rw [hx]
  exact Finset.sum_congr rfl fun k _ ↦ hst k

/-- Step for [kallenberg2021], Theorem 25.29, on the space of the two-sided sequences: almost sure
convergence of `n⁻¹ I(x_1, …, x_n)` to `H(x_0 | x_{-1}, x_{-2}, …)`. -/
theorem ae_tendsto_inv_mul_information_condEntropy_of_ergodic_shift
    {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (herg : Ergodic (shiftPath (1 : ℤ) : (ℤ → S) → ℤ → S) Q)
    (hH : entropy Q (fun x : ℤ → S ↦ x 0) < ∞) :
    condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) < ∞ ∧
      ∀ᵐ x ∂Q, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x) atTop
        (𝓝 (condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0))) := by
  classical
  let T : (ℤ → S) → (ℤ → S) := shiftPath (1 : ℤ)
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hT : MeasurePreserving T Q Q := herg.toMeasurePreserving
  have hT' : MeasurePreserving (shiftPath (1 : ℤ)) Q Q := herg.toMeasurePreserving
  let g : ℕ → (ℤ → S) → ℝ≥0∞ := fun k x ↦ condInformationPast Q k x
  let gLim : (ℤ → S) → ℝ≥0∞ := fun x ↦ condInformationPastLimit Q x
  have hmeas_g : ∀ k, Measurable (g k) := fun k ↦
    measurable_condInformation (P := Q) (pastFiltration (S := S) k) hX0
  have hmeas_gLim : Measurable gLim :=
    measurable_condInformation (P := Q) (⨆ n, pastFiltration (S := S) n) hX0
  have hfin_sup : (∫⁻ x, (⨆ k, g k x) ∂Q) < ∞ := by
    have hbound := lintegral_iSup_condInformationPast_le_entropy_add_one (S := S) (Q := Q)
    have : (∫⁻ x, ⨆ k, condInformationPast Q k x ∂Q) < ∞ :=
      hbound.trans_lt (by simp [hH])
    simpa [g] using this
  have hae_sup_lt : ∀ᵐ x ∂Q, (⨆ k, g k x) < ∞ := by
    have hmeas : Measurable (fun x ↦ ⨆ k, g k x) := Measurable.iSup hmeas_g
    exact ae_lt_top hmeas hfin_sup.ne
  have hae_le : ∀ᵐ x ∂Q, gLim x ≤ ⨆ k, g k x := by
    filter_upwards [tendsto_condInformationPast (S := S) (Q := Q)] with x hx
    exact le_of_tendsto hx (Eventually.of_forall fun k ↦
      le_iSup (fun k ↦ g k x) k)
  have hae_g_fin : ∀ᵐ x ∂Q, gLim x < ∞ := by
    filter_upwards [hae_le, hae_sup_lt] with x hx hlt
    exact lt_of_le_of_lt hx hlt
  have hae_all_fin : ∀ᵐ x ∂Q, ∀ k : ℕ, g k x < ∞ := by
    filter_upwards [hae_sup_lt] with x hx k
    exact lt_of_le_of_lt (le_iSup (fun k ↦ g k x) k) hx
  let F : ℕ → ℕ → (ℤ → S) → ℝ := fun _ k x ↦ (g k (T x)).toReal
  let f : (ℤ → S) → ℝ := fun x ↦ (gLim (T x)).toReal
  have hF : ∀ m k, Measurable (F m k) := by
    intro m k
    exact ENNReal.measurable_toReal.comp ((hmeas_g k).comp (measurable_shiftPath (1 : ℤ)))
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp (hmeas_gLim.comp (measurable_shiftPath (1 : ℤ)))
  have hae_T_lim : ∀ᵐ x ∂Q, Tendsto (fun k ↦ g k (T x)) atTop (𝓝 (gLim (T x))) :=
    hT.quasiMeasurePreserving.ae (tendsto_condInformationPast (S := S) (Q := Q))
  have hae_T_fin : ∀ᵐ x ∂Q, gLim (T x) < ∞ :=
    hT.quasiMeasurePreserving.ae hae_g_fin
  have hlim : ∀ᵐ x ∂Q, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 (f x)) := by
    filter_upwards [hae_T_lim, hae_T_fin] with x hx hfin
    have hcomp := (ENNReal.tendsto_toReal hfin.ne).comp hx
    have hprod : Tendsto (fun q : ℕ × ℕ ↦ (g q.2 (T x)).toReal) (atTop ×ˢ atTop) (𝓝 ((gLim (T x)).toReal)) :=
      hcomp.comp (tendsto_snd : Tendsto Prod.snd (atTop ×ˢ atTop : Filter (ℕ × ℕ)) atTop)
    simpa [F, f, Function.comp_def] using hprod
  have hlin : (∫⁻ x, (⨆ k, g k (T x)) ∂Q) = ∫⁻ x, (⨆ k, g k x) ∂Q := by
    have hmeas_sup : Measurable (fun x ↦ ⨆ k, g k x) := Measurable.iSup hmeas_g
    have hmap := lintegral_map (μ := Q) (g := T) (f := fun x ↦ ⨆ k, g k x)
      hmeas_sup (measurable_shiftPath (1 : ℤ))
    rw [hT.map_eq] at hmap
    exact hmap.symm
  have hsup : (∫⁻ x, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ) ∂Q) < ∞ := by
    have hle : ∀ x, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ) ≤ ⨆ k, g k (T x) := by
      intro x
      refine iSup_le fun m ↦ iSup_le fun k ↦ ?_
      calc ‖F m k x‖ₑ = ‖(g k (T x)).toReal‖ₑ := rfl
        _ ≤ g k (T x) := enorm_toReal_le _
        _ ≤ ⨆ k, g k (T x) := le_iSup (fun k ↦ g k (T x)) k
    calc ∫⁻ x, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ) ∂Q
        ≤ ∫⁻ x, (⨆ k, g k (T x)) ∂Q := lintegral_mono hle
      _ = ∫⁻ x, (⨆ k, g k x) ∂Q := hlin
      _ < ∞ := hfin_sup
  have hT_id : MeasurePreserving (shiftPath (1 : ℤ)) (Q.map id) (Q.map id) := by
    simpa using herg.toMeasurePreserving
  have hlim_id : ∀ᵐ s ∂Q.map id, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 s) (atTop ×ˢ atTop) (𝓝 (f s)) := by
    simpa using hlim
  have hsup_id : (∫⁻ s, (⨆ (m : ℕ) (k : ℕ), ‖F m k s‖ₑ) ∂Q.map id) < ∞ := by
    simpa using hsup
  have hmk := ae_tendsto_inv_mul_sum_varying_condExp_invariants
    (P := Q) (ξ := id) (T := shiftPath (1 : ℤ)) (f := f) (F := F)
    measurable_id hT_id hF hlim_id hsup_id
  have hae_le_T : ∀ᵐ x ∂Q, gLim (T x) ≤ ⨆ k, g k (T x) :=
    hT.quasiMeasurePreserving.ae hae_le
  have hf_ae_le : ∀ᵐ x ∂Q, ‖f x‖ₑ ≤ ⨆ k, g k (T x) := by
    filter_upwards [hae_le_T] with x hx
    calc ‖f x‖ₑ = ‖(gLim (T x)).toReal‖ₑ := rfl
      _ ≤ gLim (T x) := enorm_toReal_le _
      _ ≤ ⨆ k, g k (T x) := hx
  have hf_int : Integrable f Q := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    calc ∫⁻ x, ‖f x‖ₑ ∂Q ≤ ∫⁻ x, (⨆ k, g k (T x)) ∂Q := lintegral_mono_ae hf_ae_le
      _ = ∫⁻ x, (⨆ k, g k x) ∂Q := hlin
      _ < ∞ := hfin_sup
  have herg_const : (Q[f | MeasurableSpace.invariants T]) =ᵐ[Q] fun _ ↦ ∫ x, f x ∂Q :=
    Ergodic.condExp_invariants_ae_eq (μ := Q) herg hf_int
  have hint_T : ∫ x, f x ∂Q = ∫ x, (gLim x).toReal ∂Q := by
    have hfm : AEStronglyMeasurable (fun y ↦ (gLim y).toReal) (Q.map T) := by
      rw [hT.map_eq]
      exact (ENNReal.measurable_toReal.comp hmeas_gLim).aestronglyMeasurable
    have h := integral_map (μ := Q) (φ := T) hT.measurable.aemeasurable
      (f := fun y ↦ (gLim y).toReal) hfm
    rw [hT.map_eq] at h
    simpa [f] using h.symm
  have hint_toReal : ∫ x, (gLim x).toReal ∂Q = (∫⁻ x, gLim x ∂Q).toReal :=
    integral_toReal hmeas_gLim.aemeasurable hae_g_fin
  have hcond_fin : condEntropy (⨆ n, pastFiltration (S := S) n) Q X0 < ∞ :=
    condEntropy_past_lt_top (S := S) (Q := Q) hH
  have hlimit_real : ∫ x, f x ∂Q =
      (condEntropy (⨆ n, pastFiltration (S := S) n) Q X0).toReal := by
    rw [hint_T, hint_toReal]
    rfl
  have hchainx := information_eq_sum_condInformationPast (S := S) (Q := Q) hT'
  have hfin_shift : ∀ᵐ x ∂Q, ∀ k : ℕ, g k (T^[k + 1] x) < ∞ := by
    rw [ae_all_iff]
    intro k
    have hk : ∀ᵐ x ∂Q, g k x < ∞ := by
      filter_upwards [hae_all_fin] with x hx
      exact hx k
    have h := (hT.iterate (k + 1)).quasiMeasurePreserving.ae hk
    simpa [T] using h
  refine ⟨hcond_fin, ?_⟩
  filter_upwards [hmk, hchainx, hfin_shift, hae_g_fin, herg_const] with x hmkx hchainx hfinx hfinLimx hergx
  have h_real : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g k (T^[k + 1] x)).toReal)
      atTop (𝓝 ((condEntropy (⨆ n, pastFiltration (S := S) n) Q X0).toReal)) := by
    have hdiag : Tendsto (fun n : ℕ ↦ (n, n)) atTop (atTop ×ˢ atTop) := by
      rw [tendsto_prod_iff']
      exact ⟨tendsto_id, tendsto_id⟩
    have h1 := hmkx.comp hdiag
    have h1' : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g k (T (T^[k] x))).toReal)
        atTop (𝓝 ((Q[f | MeasurableSpace.invariants T]) x)) := by
      simpa [T, F, f, Function.comp_def] using h1
    rw [hergx] at h1'
    rw [hlimit_real] at h1'
    refine h1'.congr' ?_
    filter_upwards with n
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Function.iterate_succ_apply' T k x]
  have h_eq_eventually : ∀ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x =
        ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g k (T^[k + 1] x)).toReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hchainx n]
    exact inv_nat_mul_sum_eq_ofReal (Finset.range n) hn (fun k ↦ g k (T^[k + 1] x))
      (fun k _ ↦ (hfinx k).ne)
  have henntendsto : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g k (T^[k + 1] x)).toReal))
      atTop (𝓝 (ENNReal.ofReal ((condEntropy (⨆ n, pastFiltration (S := S) n) Q X0).toReal))) :=
    ENNReal.tendsto_ofReal h_real
  rw [ENNReal.ofReal_toReal hcond_fin.ne] at henntendsto
  refine henntendsto.congr' ?_
  filter_upwards [h_eq_eventually] with n hn
  exact hn.symm

end Canonical

section Targets

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {ξ : ℤ → Ω → S}

omit [IsProbabilityMeasure P] [Countable S] [MeasurableSingletonClass S] in
/-- Pulling back the σ-field of the past coordinates of a two-sided sequence along its path gives
the σ-field of the past random elements. -/
lemma comap_iSup_shift_coord (ξ : ℤ → Ω → S) :
    (⨆ k : ℕ, MeasurableSpace.comap (ξ (-((k : ℤ) + 1))) inferInstance) =
      (⨆ k : ℕ,
        MeasurableSpace.comap (fun x : ℤ → S ↦ x (-((k : ℤ) + 1))) inferInstance).comap
          (fun ω k ↦ ξ k ω) := by
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]
  congr 1

/-- [kallenberg2021], Theorem 25.29 (Shannon, McMillan, Breiman, Ionescu Tulcea), almost sure
convergence: let `ξ` be a stationary and ergodic sequence in a countable space, indexed by `ℤ`,
with `H(ξ_0) < ∞`. Then `H(ξ_0 | ξ_{-1}, ξ_{-2}, …) < ∞`, and `n⁻¹ I(ξ_1, …, ξ_n)` converges to
it almost surely. That the shift is `Ergodic` for the law of `ξ` includes the stationarity. -/
theorem ae_tendsto_inv_mul_information_condEntropy (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω))
    (hH : entropy P (ξ 0) < ∞) :
    condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) < ∞ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω) atTop
        (𝓝 (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0))) := by
  classical
  let path : Ω → ℤ → S := fun ω k ↦ ξ k ω
  have hpath : Measurable path := measurable_pi_iff.mpr hξ
  let Q : Measure (ℤ → S) := P.map path
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).mpr inferInstance
  have hpath_mp : MeasurePreserving path P Q := ⟨hpath, rfl⟩
  have hX0 : Measurable (fun x : ℤ → S ↦ x 0) := measurable_pi_apply 0
  have hH_Q : entropy Q (fun x : ℤ → S ↦ x 0) < ∞ := by
    have hred := entropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (X := fun x : ℤ → S ↦ x 0) hX0
    have hcomp : (fun x : ℤ → S ↦ x 0) ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    rw [← hred]
    exact hH
  have hergQ : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) Q := herg
  have hcondEnt_eq :
      condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) =
        condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) := by
    rw [comap_iSup_shift_coord ξ, ← iSup_pastFiltration]
    have hle : (⨆ n, pastFiltration (S := S) n) ≤
        (inferInstance : MeasurableSpace (ℤ → S)) :=
      iSup_le fun n ↦ (pastFiltration (S := S)).le n
    have hred := condEntropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (⨆ n, pastFiltration (S := S) n) hle
      (X := fun x : ℤ → S ↦ x 0) hX0
    have hcomp : (fun x : ℤ → S ↦ x 0) ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    exact hred
  have hcanon := ae_tendsto_inv_mul_information_condEntropy_of_ergodic_shift (S := S) (Q := Q)
    hergQ hH_Q
  refine ⟨?_, ?_⟩
  · rw [hcondEnt_eq]
    exact hcanon.1
  · have hconv_pull : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ *
          information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) (path ω)) atTop
          (𝓝 (condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0))) :=
      ae_of_ae_map hpath.aemeasurable hcanon.2
    have hinfo_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
        information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω =
          information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) (path ω) := by
      rw [ae_all_iff]
      intro n
      have hinf := information_comp_measurePreserving (P := Q) (P' := P) hpath_mp
        (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ))
      exact Eventually.of_forall fun ω ↦ congrFun hinf ω
    rw [← hcondEnt_eq] at hconv_pull
    filter_upwards [hconv_pull, hinfo_all] with ω hconv hinfo
    refine hconv.congr' ?_
    filter_upwards with n
    rw [← hinfo n]

end Targets

end Kallenberg.Internal.ErgodicTheory
