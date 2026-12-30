/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.EntropyInformationBasics
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Auxiliary results: The chain rule for information and entropy, formulas (26) and (27)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConditionalInformation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- For a countably valued random element `Y`, the probability mass of the realized value cancels
the denominator in the conditional probability of `{Y = Y ω}` after conditioning on `Y`. -/
private lemma measureReal_preimage_singleton_mul_div {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → S} {A : Set Ω} (j : S) :
    P.real (Y ⁻¹' {j}) * (P.real (A ∩ Y ⁻¹' {j}) / P.real (Y ⁻¹' {j})) =
      P.real (A ∩ Y ⁻¹' {j}) := by
  by_cases hp : P.real (Y ⁻¹' {j}) = 0
  · have hnum : P.real (A ∩ Y ⁻¹' {j}) = 0 :=
      le_antisymm (hp ▸ measureReal_mono Set.inter_subset_right) measureReal_nonneg
    simp [hp, hnum]
  · exact mul_div_cancel₀ _ hp

/-- For a countably valued random element `Y`, the probability of `{Y ∈ C}` is the sum of the
probabilities of the fibers `{Y = y}`, `y ∈ C`. -/
private lemma measureReal_inter_preimage_eq_tsum {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → S} (hY : Measurable Y)
    {A : Set Ω} (hA : MeasurableSet A) (C : Set S) :
    P.real (A ∩ Y ⁻¹' C) = ∑' y : C, P.real (A ∩ Y ⁻¹' {(y : S)}) := by
  have : Countable C := inferInstance
  have hUnion : A ∩ Y ⁻¹' C = ⋃ y : C, A ∩ Y ⁻¹' {(y : S)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxA, hxC⟩
      exact ⟨⟨Y x, hxC⟩, hxA, rfl⟩
    · rintro ⟨y, hxA, hxy⟩
      refine ⟨hxA, ?_⟩
      rw [hxy]
      exact y.2
  have hdisj : Pairwise (Function.onFun Disjoint fun y : C ↦ A ∩ Y ⁻¹' {(y : S)}) := by
    intro y y' hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    exact hne (Subtype.ext (hx.2.symm.trans hx'.2))
  have hmeas : ∀ y : C, MeasurableSet (A ∩ Y ⁻¹' {(y : S)}) :=
    fun y ↦ hA.inter (hY (measurableSet_singleton _))
  have hmeasure : P (A ∩ Y ⁻¹' C) = ∑' y : C, P (A ∩ Y ⁻¹' {(y : S)}) := by
    rw [hUnion]
    exact measure_iUnion hdisj hmeas
  simp only [measureReal_def]
  rw [hmeasure, ENNReal.tsum_toReal_eq]
  intro y
  exact measure_ne_top P _

/-- For a measurable countably valued random element `Y` and an event `A`, the conditional
expectation `P⟦A | σ(Y)⟧` is almost surely equal to `P(A ∩ {Y = Y ω}) / P{Y = Y ω}`. -/
theorem condExp_indicator_ae_eq_measureReal_inter_preimage_singleton
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Y : Ω → S} (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet A) :
    P⟦A | MeasurableSpace.comap Y inferInstance⟧ =ᵐ[P]
      fun ω ↦ P.real (A ∩ Y ⁻¹' {Y ω}) / P.real (Y ⁻¹' {Y ω}) := by
  classical
  let h : S → ℝ := fun j ↦ P.real (A ∩ Y ⁻¹' {j}) / P.real (Y ⁻¹' {j})
  let g : Ω → ℝ := fun ω ↦ h (Y ω)
  have hhm : Measurable h := measurable_of_countable h
  have hgm : Measurable[MeasurableSpace.comap Y inferInstance] g :=
    hhm.comp (comap_measurable Y)
  have hg_meas : Measurable g := hhm.comp hY
  have h_bound : ∀ j : S, ‖h j‖ ≤ 1 := by
    intro j
    have hle : P.real (A ∩ Y ⁻¹' {j}) ≤ P.real (Y ⁻¹' {j}) :=
      measureReal_mono Set.inter_subset_right
    have hnonneg : 0 ≤ h j := div_nonneg measureReal_nonneg measureReal_nonneg
    have hle1 : h j ≤ 1 := by
      by_cases hp : P.real (Y ⁻¹' {j}) = 0
      · have hnum : P.real (A ∩ Y ⁻¹' {j}) = 0 :=
          le_antisymm (hp ▸ hle) measureReal_nonneg
        simp [h, hp, hnum]
      · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp))).mpr hle
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle1
  have hf : Integrable (A.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hg_int_finite : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] s →
      P s < ∞ → IntegrableOn g s P := by
    intro s hs hfin
    rcases hs with ⟨C, hC, rfl⟩
    have hmeas_restrict : AEStronglyMeasurable g (P.restrict (Y ⁻¹' C)) :=
      hg_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine IntegrableOn.of_bound hfin hmeas_restrict 1 ?_
    filter_upwards with x
    exact h_bound (Y x)
  have hg_eq : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] s →
      P s < ∞ → ∫ x in s, g x ∂P = ∫ x in s, (A.indicator fun _ ↦ (1 : ℝ)) x ∂P := by
    intro s hs _
    rcases hs with ⟨C, hC, rfl⟩
    have hL : ∫ x in Y ⁻¹' C, g x ∂P = ∫ y in C, h y ∂P.map Y :=
      (setIntegral_map hC hhm.aestronglyMeasurable hY.aemeasurable).symm
    have hh_int_on : IntegrableOn h C (P.map Y) := by
      refine Integrable.of_bound
        (hhm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) 1 ?_
      filter_upwards with y
      exact h_bound y
    have hterm : ∀ y : C,
        (P.map Y).real {(y : S)} • h (y : S) = P.real (A ∩ Y ⁻¹' {(y : S)}) := by
      intro y
      rw [smul_eq_mul]
      simp only [h]
      rw [map_measureReal_apply hY (measurableSet_singleton (y : S))]
      exact measureReal_preimage_singleton_mul_div (P := P) (Y := Y) (A := A) (y : S)
    have hsum : ∫ y in C, h y ∂P.map Y =
        ∑' y : C, P.real (A ∩ Y ⁻¹' {(y : S)}) := by
      rw [setIntegral_countable h (Set.to_countable C) hh_int_on]
      congr 1 with y
      exact hterm y
    have hR : ∫ x in Y ⁻¹' C, (A.indicator fun _ ↦ (1 : ℝ)) x ∂P =
        P.real (A ∩ Y ⁻¹' C) := by
      rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hreal := measureReal_inter_preimage_eq_tsum (P := P) hY hA C
    calc ∫ x in Y ⁻¹' C, g x ∂P
        = ∫ y in C, h y ∂P.map Y := hL
      _ = ∑' y : C, P.real (A ∩ Y ⁻¹' {(y : S)}) := hsum
      _ = P.real (A ∩ Y ⁻¹' C) := hreal.symm
      _ = ∫ x in Y ⁻¹' C, (A.indicator fun _ ↦ (1 : ℝ)) x ∂P := hR.symm
  have hconv := ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hf hg_int_finite hg_eq
    hgm.aestronglyMeasurable
  simpa [g, h] using hconv.symm

/-- The σ-field generated by the first `k` coordinates of a sequence is the supremum of the
σ-fields generated by the coordinates below `k`. -/
private lemma iSup_comap_lt_eq_comap_fin {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ξ : ℕ → Ω → S) (k : ℕ) :
    (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) =
      MeasurableSpace.comap (fun ω (i : Fin k) ↦ ξ i ω) inferInstance := by
  rw [MeasurableSpace.comap_process_pi (fun (i : Fin k) (ω : Ω) ↦ ξ i ω)]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le ?_
    intro j hj
    exact le_iSup (fun i : Fin k ↦ MeasurableSpace.comap (ξ i) inferInstance) ⟨j, hj⟩
  · refine iSup_le ?_
    intro i
    exact le_iSup₂_of_le (f := fun j (_ : j < k) ↦ MeasurableSpace.comap (ξ j) inferInstance)
      (i : ℕ) i.isLt le_rfl

/-- [kallenberg2021], formula (26) of Chapter 25: the information of a finite sequence of countably
valued random elements is the sum of the conditional informations of its coordinates given the
previous ones. -/
theorem information_ae_eq_sum_condInformation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    information P (fun ω (i : Fin n) ↦ ξ i ω) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n,
        condInformation (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) ω := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun ω ↦ ?_
    have hpre : (fun ω' (i : Fin 0) ↦ ξ i ω') ⁻¹' {fun i : Fin 0 ↦ ξ i ω} = Set.univ := by
      ext ω'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      funext i
      exact i.elim0
    simp [information, hpre, negLog_one, measureReal_def]
  | succ n ih =>
    let Y : Ω → (Fin n → S) := fun ω i ↦ ξ i ω
    let Z : Ω → S := ξ n
    let Ys : Ω → (Fin (n + 1) → S) := fun ω i ↦ ξ i ω
    have hY : Measurable Y := measurable_pi_iff.mpr fun i ↦ hξ i
    have hZ : Measurable Z := hξ n
    have h𝓕 : (⨆ j < n, MeasurableSpace.comap (ξ j) inferInstance) =
        MeasurableSpace.comap Y inferInstance :=
      iSup_comap_lt_eq_comap_fin ξ n
    have hae_cond : ∀ a : S, P⟦Z ⁻¹' {a} | MeasurableSpace.comap Y inferInstance⟧ =ᵐ[P]
        fun ω ↦ P.real (Z ⁻¹' {a} ∩ Y ⁻¹' {Y ω}) / P.real (Y ⁻¹' {Y ω}) := by
      intro a
      exact condExp_indicator_ae_eq_measureReal_inter_preimage_singleton hY
        (hZ (measurableSet_singleton a))
    have hae_all : ∀ᵐ ω ∂P, ∀ a : S,
        (P⟦Z ⁻¹' {a} | MeasurableSpace.comap Y inferInstance⟧) ω =
          P.real (Z ⁻¹' {a} ∩ Y ⁻¹' {Y ω}) / P.real (Y ⁻¹' {Y ω}) := by
      rw [ae_all_iff]
      exact hae_cond
    have hpre : ∀ ω, Ys ⁻¹' {Ys ω} = Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω} := by
      intro ω
      ext ω'
      simp only [Ys, Y, Z, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext i
          exact congrFun h i.castSucc
        · exact congrFun h (Fin.last n)
      · rintro ⟨hY', hZ'⟩
        funext i
        induction i using Fin.lastCases with
        | last => exact hZ'
        | cast j => exact congrFun hY' j
    have hstep : information P Ys =ᵐ[P]
        fun ω ↦ information P Y ω + condInformation (MeasurableSpace.comap Y inferInstance) P Z ω := by
      filter_upwards [hae_all, ae_pos_measureReal_preimage_singleton hY] with ω hall hp_pos
      have hq : (P⟦Z ⁻¹' {Z ω} | MeasurableSpace.comap Y inferInstance⟧) ω =
          P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω}) := by
        have h := hall (Z ω)
        rw [Set.inter_comm] at h
        exact h
      have hp1 : P.real (Y ⁻¹' {Y ω}) ≤ 1 := measureReal_le_one
      have hr_le_p : P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) ≤ P.real (Y ⁻¹' {Y ω}) :=
        measureReal_mono Set.inter_subset_left
      have hq_nonneg : 0 ≤ P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω}) :=
        div_nonneg measureReal_nonneg measureReal_nonneg
      have hq_le_one : P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω}) ≤ 1 :=
        (div_le_one hp_pos).mpr hr_le_p
      have hprod : P.real (Y ⁻¹' {Y ω}) *
          (P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω})) =
          P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) :=
        mul_div_cancel₀ _ hp_pos.ne'
      have hinfo_succ : information P Ys ω =
          ENNReal.negLog (P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω})) := by
        simp only [information]
        rw [hpre ω]
      calc information P Ys ω
          = ENNReal.negLog (P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω})) := hinfo_succ
        _ = ENNReal.negLog (P.real (Y ⁻¹' {Y ω}) *
              (P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω}))) := by rw [hprod]
        _ = ENNReal.negLog (P.real (Y ⁻¹' {Y ω})) +
              ENNReal.negLog (P.real (Y ⁻¹' {Y ω} ∩ Z ⁻¹' {Z ω}) / P.real (Y ⁻¹' {Y ω})) :=
            negLog_mul_eq_add hp_pos.le hp1 hq_nonneg hq_le_one
        _ = information P Y ω + condInformation (MeasurableSpace.comap Y inferInstance) P Z ω := by
            simp only [information, condInformation]
            rw [hq]
    filter_upwards [ih, hstep] with ω hih hst
    rw [hst, hih, Finset.sum_range_succ, h𝓕]

/-- [kallenberg2021], formula (27) of Chapter 25: the entropy of a finite sequence of countably
valued random elements is the sum of the conditional entropies of its coordinates given the
previous ones. -/
theorem entropy_eq_sum_condEntropy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    entropy P (fun ω (i : Fin n) ↦ ξ i ω) =
      ∑ k ∈ Finset.range n,
        condEntropy (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) := by
  have hinfo := information_ae_eq_sum_condInformation (P := P) hξ n
  calc entropy P (fun ω (i : Fin n) ↦ ξ i ω)
      = ∫⁻ ω, information P (fun ω (i : Fin n) ↦ ξ i ω) ω ∂P := rfl
    _ = ∫⁻ ω, (∑ k ∈ Finset.range n,
          condInformation (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) ω) ∂P :=
        lintegral_congr_ae hinfo
    _ = ∑ k ∈ Finset.range n,
          ∫⁻ ω, condInformation (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) ω ∂P :=
        lintegral_finsetSum _ (fun k _ ↦
          measurable_condInformation (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) (hξ k))
    _ = ∑ k ∈ Finset.range n,
          condEntropy (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) := rfl

end Kallenberg.Internal.ErgodicTheory
