/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results ([kallenberg2021], 18.10: covariation of elementary integrals)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Inequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section SingleTerm

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For continuous local martingales `M` and `N` with covariation `C`, an optional time `τ` and a
variable `ξ` measurable for the σ-field at `τ`, the covariation of `ξ (M - M^τ)` with `N` is
`ξ (C - C^τ)`. -/
theorem isCovariation_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsCovariation 𝓕 P (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) N
      (fun t ω ↦ ξ ω * (C t ω - stoppedProcess C τ t ω)) := by
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ ξ ω * (C t ω - stoppedProcess C τ t ω) := by
    filter_upwards [hC.continuous] with ω h
    exact continuous_const.mul (h.sub (continuous_stoppedProcess h τ))
  have hzero : ∀ᵐ ω ∂P, ξ ω * (C 0 ω - stoppedProcess C τ 0 ω) = 0 := by
    filter_upwards [hC.zero] with ω h
    simp [h]
  have hvar : HasLocallyFiniteVariation P fun t ω ↦ ξ ω * (C t ω - stoppedProcess C τ t ω) := by
    filter_upwards [hC.hasLocallyFiniteVariation, hasLocallyFiniteVariation_stoppedProcess (τ := τ) hC.hasLocallyFiniteVariation]
      with ω h1 h2
    exact locallyBoundedVariationOn_const_mul (locallyBoundedVariationOn_sub h1 h2) (ξ ω)
  let L' : ℝ≥0 → Ω → ℝ := fun t ω =>
    (M t ω * N t ω - C t ω) - (stoppedProcess M τ t ω * N t ω - stoppedProcess C τ t ω)
  have hMNVrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - C t ω := by
    filter_upwards [hM.continuous, hN.continuous, hC.continuous] with ω h1 h2 h3
    exact ((h1.mul h2).sub h3).isRightContinuous
  have hMNVstopped := (isCovariation_stoppedProcess h𝓕 hM hN hC hτ).1
  have hMNVstopped_rc : ∀ᵐ ω ∂P,
      IsRightContinuous fun t ↦ stoppedProcess M τ t ω * N t ω - stoppedProcess C τ t ω := by
    filter_upwards [hM.continuous, hN.continuous, hC.continuous] with ω h1 h2 h3
    exact (((continuous_stoppedProcess h1 τ).mul h2).sub (continuous_stoppedProcess h3 τ)).isRightContinuous
  have hL' : IsLocalMartingale 𝓕 P L' :=
    IsLocalMartingale.sub h𝓕 hC.isLocalMartingale hMNVstopped.isLocalMartingale hMNVrc hMNVstopped_rc
  let L : ℝ≥0 → Ω → ℝ := fun t ω =>
    (M t ω - stoppedProcess M τ t ω) * N t ω - (C t ω - stoppedProcess C τ t ω)
  have hL : IsLocalMartingale 𝓕 P L := by
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hL' (.of_forall fun t ω => ?_)
    simp only [L, L']
    ring
  have hLstop : stoppedProcess L τ = 0 := by
    funext t ω
    by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le (u := L) ht]
      simp [L, stoppedProcess_eq_of_le (u := M) ht, stoppedProcess_eq_of_le (u := C) ht]
    · have hle : τ ω ≤ (t : WithTop ℝ≥0) := le_of_lt (not_le.1 ht)
      rw [stoppedProcess_eq_of_ge (u := L) hle]
      set s : ℝ≥0 := (τ ω).untopA
      have hsτ : (s : WithTop ℝ≥0) = τ ω := by
        have h := coe_untopA_min t (τ ω)
        rw [min_eq_right hle] at h
        exact h
      simp [L, stoppedProcess_eq_of_le (u := M) hsτ.le, stoppedProcess_eq_of_le (u := C) hsτ.le]
  have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω := by
    filter_upwards [hM.continuous, hN.continuous, hC.continuous] with ω h1 h2 h3
    exact (((h1.sub (continuous_stoppedProcess h1 τ)).mul h2).sub
      (h3.sub (continuous_stoppedProcess h3 τ))).isRightContinuous
  have hξL : IsLocalMartingale 𝓕 P fun t ω ↦ ξ ω * L t ω := by
    have h := isLocalMartingale_mul_sub_stoppedProcess h𝓕 hL hLrc hτ hξ
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h (.of_forall fun t ω => ?_)
    rw [hLstop]
    simp
  refine ⟨hcont, hzero, hvar, ?_⟩
  convert hξL using 1
  funext t ω
  simp only [L]
  ring

end SingleTerm

section FiniteSums

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- A finite weighted sum of continuous local martingales is a continuous local martingale, and the
weighted sum of their covariations with a fixed continuous local martingale is a covariation of the
sum. -/
private lemma isCovariation_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {M C : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hM : ∀ i ∈ s, IsContinuousLocalMartingale 𝓕 P (M i))
    (hC : ∀ i ∈ s, IsCovariation 𝓕 P (M i) N (C i)) (h𝓕 : 𝓕.IsCompleteFor P) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (∑ i ∈ s, a i * M i t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ (∑ i ∈ s, a i * M i t ω)) N
        (fun t ω ↦ (∑ i ∈ s, a i * C i t ω)) := by
  classical
  revert hM hC
  refine Finset.induction_on s ?base ?step
  · intro hM hC
    obtain ⟨hzeroM, -, hzeroC⟩ :=
      isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ => (0 : ℝ)) measurable_const
    refine ⟨?_, ?_⟩
    · refine IsContinuousLocalMartingale.congr h𝓕 hzeroM (.of_forall fun t ω => ?_)
      simp
    · refine IsCovariation.congr h𝓕 (hzeroC N hN) (.of_forall fun t ω => ?_) (Indistinguishable.refl P N) (.of_forall fun t ω => ?_)
      · simp
      · simp
  · intro i s hi ih hM hC
    obtain ⟨hML, hCL⟩ := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hC j (Finset.mem_insert_of_mem hj))
    have hMi := hM i (Finset.mem_insert_self i s)
    have hCi := hC i (Finset.mem_insert_self i s)
    have hsumM : IsContinuousLocalMartingale 𝓕 P
        (fun t ω => 1 * (∑ j ∈ s, a j * M j t ω) + a i * M i t ω) :=
      IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hML 1) (IsContinuousLocalMartingale.const_mul hMi (a i))
    have hsumC : IsCovariation 𝓕 P
        (fun t ω => 1 * (∑ j ∈ s, a j * M j t ω) + a i * M i t ω) N
        (fun t ω => 1 * (∑ j ∈ s, a j * C j t ω) + a i * C i t ω) :=
      isCovariation_linear h𝓕 hML hMi hN hCL hCi 1 (a i)
    refine ⟨?_, ?_⟩
    · refine IsContinuousLocalMartingale.congr h𝓕 hsumM (.of_forall fun ω t => ?_)
      dsimp only
      rw [Finset.sum_insert hi]
      simp only [one_mul]
      ring
    · refine IsCovariation.congr h𝓕 hsumC (.of_forall fun ω t => ?_) (Indistinguishable.refl P N) (.of_forall fun ω t => ?_)
      · dsimp only
        rw [Finset.sum_insert hi]
        simp only [one_mul]
        ring
      · dsimp only
        rw [Finset.sum_insert hi]
        simp only [one_mul]
        ring

end FiniteSums

section StepIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For a continuous local martingale `M`, an optional time `τ` and a variable `ξ` measurable for
the σ-field at `τ`, the process `ξ (M - M^τ)` is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
  refine ⟨isLocalMartingale_mul_sub_stoppedProcess h𝓕 hM.toIsLocalMartingale
    (hM.continuous.mono fun ω h ↦ h.isRightContinuous) hτ hξ, ?_⟩
  filter_upwards [hM.continuous] with ω h
  exact continuous_const.mul (h.sub (continuous_stoppedProcess h τ))

/-- For a step process `U`, the integral `U · M` is a continuous local martingale, and its
covariation with `N` is the elementary integral `U · C`. -/
private lemma stepProcess_integral_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (U : StepProcess 𝓕) :
    IsContinuousLocalMartingale 𝓕 P (U.integral M) ∧ IsCovariation 𝓕 P (U.integral M) N (U.integral C) := by
  classical
  let Mterm : Sum (Fin U.length) (Fin U.length) → ℝ≥0 → Ω → ℝ
    | Sum.inl k => fun t ω => U.coeff k ω * (M t ω - stoppedProcess M (U.time k.castSucc) t ω)
    | Sum.inr k => fun t ω => (-U.coeff k ω) * (M t ω - stoppedProcess M (U.time k.succ) t ω)
  let Cterm : Sum (Fin U.length) (Fin U.length) → ℝ≥0 → Ω → ℝ
    | Sum.inl k => fun t ω => U.coeff k ω * (C t ω - stoppedProcess C (U.time k.castSucc) t ω)
    | Sum.inr k => fun t ω => (-U.coeff k ω) * (C t ω - stoppedProcess C (U.time k.succ) t ω)
  have hMC : ∀ j, IsContinuousLocalMartingale 𝓕 P (Mterm j) := by
    intro j
    cases j with
    | inl k =>
        exact isContinuousLocalMartingale_mul_sub_stoppedProcess h𝓕 hM (U.isStoppingTime k.castSucc)
          (U.measurable_coeff k)
    | inr k =>
        have hle : (U.isStoppingTime k.castSucc).ambientSpace ≤ (U.isStoppingTime k.succ).ambientSpace :=
          Kallenberg.Internal.Martingale.ambientSpace_mono (U.isStoppingTime k.castSucc) (U.isStoppingTime k.succ)
            (fun ω => U.mono ω (Fin.castSucc_le_succ k))
        have hξ : Measurable[(U.isStoppingTime k.succ).ambientSpace] (fun ω => -U.coeff k ω) :=
          (U.measurable_coeff k).neg.mono hle le_rfl
        exact isContinuousLocalMartingale_mul_sub_stoppedProcess h𝓕 hM (U.isStoppingTime k.succ) hξ
  have hCC : ∀ j, IsCovariation 𝓕 P (Mterm j) N (Cterm j) := by
    intro j
    cases j with
    | inl k =>
        exact isCovariation_mul_sub_stoppedProcess h𝓕 hM hN hC (U.isStoppingTime k.castSucc)
          (U.measurable_coeff k)
    | inr k =>
        have hle : (U.isStoppingTime k.castSucc).ambientSpace ≤ (U.isStoppingTime k.succ).ambientSpace :=
          Kallenberg.Internal.Martingale.ambientSpace_mono (U.isStoppingTime k.castSucc) (U.isStoppingTime k.succ)
            (fun ω => U.mono ω (Fin.castSucc_le_succ k))
        have hξ : Measurable[(U.isStoppingTime k.succ).ambientSpace] (fun ω => -U.coeff k ω) :=
          (U.measurable_coeff k).neg.mono hle le_rfl
        exact isCovariation_mul_sub_stoppedProcess h𝓕 hM hN hC (U.isStoppingTime k.succ) hξ
  have hsum := isCovariation_finset_sum (Finset.univ : Finset (Sum (Fin U.length) (Fin U.length)))
    (fun _ => (1 : ℝ)) hN (fun j _ => hMC j) (fun j _ => hCC j) h𝓕
  have hsumM : (fun t ω => ∑ j ∈ Finset.univ, (1 : ℝ) * Mterm j t ω) = U.integral M := by
    funext t ω
    rw [integral_eq_sum_sub, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Mterm, one_mul]
    ring
  have hsumC : (fun t ω => ∑ j ∈ Finset.univ, (1 : ℝ) * Cterm j t ω) = U.integral C := by
    funext t ω
    rw [integral_eq_sum_sub, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Cterm, one_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hsumM]
    exact hsum.1
  · rw [← hsumM, ← hsumC]
    exact hsum.2

/-- Variant of [kallenberg2021], Lemma 18.10, in asymmetric form: For a step process `U`, the
covariation of `U · M` with `N` is `U · C`, interpreted as the pathwise Stieltjes integral. -/
theorem isCovariation_stepProcess_integral_left (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (U : StepProcess 𝓕) :
    IsCovariation 𝓕 P (U.integral M) N (finiteVariationIntegral U.toProcess C) := by
  obtain ⟨-, hIC⟩ := stepProcess_integral_covariation h𝓕 hM hN hC U
  have hind : Indistinguishable P (U.integral C) (finiteVariationIntegral U.toProcess C) := by
    filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous] with ω hvar hcont t
    exact (finiteVariationIntegral_toProcess U C hvar hcont.isRightContinuous t).symm
  exact IsCovariation.congr h𝓕 hIC (Indistinguishable.refl P (U.integral M)) (Indistinguishable.refl P N) hind

end StepIntegral

section PathwiseIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a fixed `ω`, the path `s ↦ V.toProcess s ω` of a step process is measurable. -/
private lemma measurable_toProcess_fixed (V : StepProcess 𝓕) (ω : Ω) :
    Measurable fun s : ℝ≥0 => V.toProcess s ω := by
  rw [show (fun s : ℝ≥0 => V.toProcess s ω) = fun s : ℝ≥0 =>
      ∑ k : Fin V.length, V.coeff k ω *
        ((if V.time k.castSucc ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) -
          (if V.time k.succ ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0)) from
    funext fun s => toProcess_eq_sum_sub V s ω]
  refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
  refine Measurable.sub ?_ ?_
  · cases hτ : V.time k.castSucc ω with
    | top =>
        have hzero : (fun s : ℝ≥0 => if (⊤ : WithTop ℝ≥0) < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) =
            fun _ => 0 := by
          funext s
          exact ite_eq_right (not_lt_of_ge le_top)
        rw [hzero]
        exact measurable_const
    | coe a =>
        have h : (fun s : ℝ≥0 => if (a : WithTop ℝ≥0) < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) =
            {s : ℝ≥0 | a < s}.indicator (fun _ => (1 : ℝ)) := by
          funext s
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases hs : a < s
          · rw [ite_eq_left (WithTop.coe_lt_coe.2 hs), ite_eq_left hs]
          · rw [ite_eq_right (fun h' => hs (WithTop.coe_lt_coe.1 h')), ite_eq_right hs]
        rw [h]
        exact measurable_const.indicator measurableSet_Ioi
  · cases hτ : V.time k.succ ω with
    | top =>
        have hzero : (fun s : ℝ≥0 => if (⊤ : WithTop ℝ≥0) < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) =
            fun _ => 0 := by
          funext s
          exact ite_eq_right (not_lt_of_ge le_top)
        rw [hzero]
        exact measurable_const
    | coe a =>
        have h : (fun s : ℝ≥0 => if (a : WithTop ℝ≥0) < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) =
            {s : ℝ≥0 | a < s}.indicator (fun _ => (1 : ℝ)) := by
          funext s
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases hs : a < s
          · rw [ite_eq_left (WithTop.coe_lt_coe.2 hs), ite_eq_left hs]
          · rw [ite_eq_right (fun h' => hs (WithTop.coe_lt_coe.1 h')), ite_eq_right hs]
        rw [h]
        exact measurable_const.indicator measurableSet_Ioi

/-- For a fixed `ω`, the path of a step process is bounded by the sum of the absolute values of the
coefficients. -/
private lemma abs_toProcess_le (V : StepProcess 𝓕) (s : ℝ≥0) (ω : Ω) :
    |V.toProcess s ω| ≤ ∑ k : Fin V.length, |V.coeff k ω| := by
  calc |V.toProcess s ω| = |∑ k : Fin V.length,
        {ω | V.time k.castSucc ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ V.time k.succ ω}.indicator (V.coeff k) ω| :=
      rfl
    _ ≤ ∑ k : Fin V.length,
        |{ω | V.time k.castSucc ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ V.time k.succ ω}.indicator (V.coeff k) ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin V.length, |V.coeff k ω| := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : ω ∈ {ω | V.time k.castSucc ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ V.time k.succ ω}
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact abs_nonneg _

/-- The path of a step process is integrable on `(0, t]` for the variation measure of a
right-continuous path of locally finite variation. -/
private lemma integrableOn_stepProcess_pathVariationMeasure (V : StepProcess 𝓕) {C : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hvar : LocallyBoundedVariationOn (fun t => C t ω) Set.univ)
    (hrc : IsRightContinuous fun t => C t ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => V.toProcess s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s => C s ω) := by
  refine Measure.integrableOn_of_bounded (M := ∑ k : Fin V.length, |V.coeff k ω|)
    (ne_of_lt (pathVariationMeasure_Ioc_lt_top hvar hrc t))
    (measurable_toProcess_fixed V ω).aestronglyMeasurable ?_
  refine .of_forall fun s => ?_
  rw [Real.norm_eq_abs]
  exact abs_toProcess_le V s ω

/-- The product of the paths of two step processes is integrable on `(0, t]` for the variation
measure of a right-continuous path of locally finite variation. -/
private lemma integrableOn_mul_stepProcess_pathVariationMeasure (U V : StepProcess 𝓕) {C : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hvar : LocallyBoundedVariationOn (fun t => C t ω) Set.univ)
    (hrc : IsRightContinuous fun t => C t ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => U.toProcess s ω * V.toProcess s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s => C s ω) := by
  refine Measure.integrableOn_of_bounded
    (M := (∑ k : Fin U.length, |U.coeff k ω|) * (∑ k : Fin V.length, |V.coeff k ω|))
    (ne_of_lt (pathVariationMeasure_Ioc_lt_top hvar hrc t))
    ((measurable_toProcess_fixed U ω).mul (measurable_toProcess_fixed V ω)).aestronglyMeasurable ?_
  refine .of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_toProcess_le U s ω) (abs_toProcess_le V s ω) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Pathwise associativity of the Stieltjes integral for two step processes and a right-continuous
path of locally finite variation. -/
private lemma finiteVariationIntegral_stepProcess_comp (U V : StepProcess 𝓕) {C : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hvar : LocallyBoundedVariationOn (fun t => C t ω) Set.univ)
    (hrc : IsRightContinuous fun t => C t ω) (t : ℝ≥0) :
    V.integral (finiteVariationIntegral U.toProcess C) t ω =
      finiteVariationIntegral (fun s ω => U.toProcess s ω * V.toProcess s ω) C t ω := by
  let x : ℝ≥0 → ℝ := fun s => C s ω
  let v : ℝ≥0 → ℝ := fun s => U.toProcess s ω
  let u : ℝ≥0 → ℝ := fun s => V.toProcess s ω
  have hv : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) :=
    fun t => integrableOn_stepProcess_pathVariationMeasure U hvar hrc t
  have huv : IntegrableOn (fun s : ℝ≥0 => u s * v s) (Set.Ioc 0 t) (pathVariationMeasure x) := by
    have h := integrableOn_mul_stepProcess_pathVariationMeasure U V hvar hrc t
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioc
    exact mul_comm (U.toProcess s ω) (V.toProcess s ω)
  have hDvar : LocallyBoundedVariationOn (fun r : ℝ≥0 => finiteVariationIntegral U.toProcess C r ω) Set.univ :=
    locallyBoundedVariationOn_pathIntegral hvar hrc hv
  have hDrc : IsRightContinuous (fun r : ℝ≥0 => finiteVariationIntegral U.toProcess C r ω) :=
    isRightContinuous_pathIntegral hvar hrc hv
  have h1 : V.integral (finiteVariationIntegral U.toProcess C) t ω =
      pathIntegral u (pathIntegral v x) t :=
    (finiteVariationIntegral_toProcess V (finiteVariationIntegral U.toProcess C) hDvar hDrc t).symm
  rw [h1, pathIntegral_pathIntegral hvar hrc hv huv]
  exact pathIntegral_congr x (fun s _ _ => mul_comm (V.toProcess s ω) (U.toProcess s ω))

end PathwiseIntegral

section FullStatement

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 18.10, for all step processes: for continuous local martingales `M` and
`N` with covariation `C` and step processes `U` and `V`, the elementary integrals `U · M` and
`V · N` are continuous local martingales, and their covariation is the pathwise Stieltjes integral
of `U V` with respect to `C`. -/
theorem isCovariation_stepProcess_integral_of_optional (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (U V : StepProcess 𝓕) :
    IsContinuousLocalMartingale 𝓕 P (U.integral M) ∧ IsContinuousLocalMartingale 𝓕 P (V.integral N) ∧
      IsCovariation 𝓕 P (U.integral M) (V.integral N)
        (finiteVariationIntegral (fun t ω ↦ U.toProcess t ω * V.toProcess t ω) C) := by
  have hUCLM : IsContinuousLocalMartingale 𝓕 P (U.integral M) :=
    (stepProcess_integral_covariation h𝓕 hM hN hC U).1
  have hUD : IsCovariation 𝓕 P (U.integral M) N (finiteVariationIntegral U.toProcess C) :=
    isCovariation_stepProcess_integral_left h𝓕 hM hN hC U
  have hDU : IsCovariation 𝓕 P N (U.integral M) (finiteVariationIntegral U.toProcess C) :=
    isCovariation_comm.1 hUD
  have hV := stepProcess_integral_covariation h𝓕 hN hUCLM hDU V
  have hcomm : IsCovariation 𝓕 P (U.integral M) (V.integral N)
      (V.integral (finiteVariationIntegral U.toProcess C)) :=
    isCovariation_comm.1 hV.2
  have hind : Indistinguishable P (V.integral (finiteVariationIntegral U.toProcess C))
      (finiteVariationIntegral (fun t ω => U.toProcess t ω * V.toProcess t ω) C) := by
    filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous] with ω hvar hcont t
    exact finiteVariationIntegral_stepProcess_comp U V hvar hcont.isRightContinuous t
  refine ⟨hUCLM, hV.1, ?_⟩
  exact IsCovariation.congr h𝓕 hcomm (Indistinguishable.refl P (U.integral M))
    (Indistinguishable.refl P (V.integral N)) hind

/-- [kallenberg2021], Lemma 18.10: for continuous local martingales `M` and `N`, with covariation
`C`, and processes `U` and `V` of the class `𝓔`, the elementary integrals `U · M` and `V · N` are
continuous local martingales, and `[U · M, V · N] = (U V) · [M, N]`. The last integral is the
Stieltjes integral, for each `ω`. -/
theorem isCovariation_stepProcess_integral (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {U V : StepProcess 𝓕} (hU : U.IsElementary) (hV : V.IsElementary) :
    IsContinuousLocalMartingale 𝓕 P (U.integral M) ∧ IsContinuousLocalMartingale 𝓕 P (V.integral N) ∧
      IsCovariation 𝓕 P (U.integral M) (V.integral N)
        (finiteVariationIntegral (fun t ω ↦ U.toProcess t ω * V.toProcess t ω) C) := by
  have _ := hU
  have _ := hV
  exact isCovariation_stepProcess_integral_of_optional h𝓕 hM hN hC U V

end FullStatement

end Kallenberg.Internal.StochasticCalculus
