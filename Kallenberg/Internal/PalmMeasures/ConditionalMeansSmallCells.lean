/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.DissectionPartitions
public import Kallenberg.Internal.PalmMeasures.DissectionDifferentiation

/-! # Auxiliary results: Conditional means in small cells

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.LocalPalmApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The conditional integral of a nonnegative function is the ratio of its integral over the
conditioning event by the probability of that event. -/
private lemma lintegral_cond_coe_nnreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (η : Ω → ℝ≥0) :
    ∫⁻ ω, η ω ∂μ[|A] = (μ A)⁻¹ * ∫⁻ ω in A, (η ω : ℝ≥0∞) ∂μ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  rfl

/-- If `m / e → L` and `a / e → 1` with `e` eventually positive and finite, then `m / a → L`. -/
private lemma tendsto_div_of_div_tendsto_one {α : Type*} {l : Filter α} {a m e : α → ℝ≥0∞} {L : ℝ≥0∞}
    (hm : Tendsto (fun n ↦ m n / e n) l (𝓝 L))
    (ha : Tendsto (fun n ↦ a n / e n) l (𝓝 1))
    (he : ∀ᶠ n in l, e n ≠ 0 ∧ e n ≠ ∞) :
    Tendsto (fun n ↦ m n / a n) l (𝓝 L) := by
  have ha_inv : Tendsto (fun n ↦ (a n / e n)⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using ha.inv
  have h := ENNReal.Tendsto.mul hm (Or.inr ENNReal.one_ne_top) ha_inv (Or.inl one_ne_zero)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [he] with n hn
  rw [ENNReal.inv_div (Or.inl hn.2) (Or.inl hn.1), ENNReal.div_mul_div_cancel hn.1 hn.2]

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] {ξ : Ω → Measure S} {I : ℕ → ℕ → Set S}

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- The intensity of `η ξ` is the intensity of `ξ` weighted by the Palm mean. -/
private lemma withDensity_bind_eq_bind_withDensity (hI : IsDissectionSystem I) (hξ : IsPointProcess ξ P) {η : Ω → ℝ≥0} (hη : Measurable η)
    {κ : Kernel S ℝ≥0} (hκ : IsPalmKernel κ (P.bind ξ) ξ η P) :
    (P.withDensity (fun ω ↦ (η ω : ℝ≥0∞))).bind ξ =
      (P.bind ξ).withDensity fun s ↦ ∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂(κ s) := by
  have : LocalizedSpace S := localizedSpace_of_isDissectionSystem hI
  have : SigmaFinite (P.bind ξ) := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  ext A hA
  rw [withDensity_bind_apply hξ.measurable hη.coe_nnreal_ennreal hA, withDensity_apply _ hA]
  let f : S × ℝ≥0 → ℝ≥0∞ := fun z ↦ A.indicator (1 : S → ℝ≥0∞) z.1 * (z.2 : ℝ≥0∞)
  have hf : Measurable f :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      (measurable_coe_nnreal_ennreal.comp measurable_snd)
  have hL : ∫⁻ z, f z ∂(campbellMeasure ξ η P) = ∫⁻ ω, (η ω : ℝ≥0∞) * ξ ω A ∂P := by
    rw [lintegral_campbellMeasure hξ.toIsRandomMeasure hη hf]
    refine lintegral_congr fun ω ↦ ?_
    change ∫⁻ s, A.indicator (fun _ => (1 : ℝ≥0∞)) s * (η ω : ℝ≥0∞) ∂(ξ ω) = _
    rw [lintegral_mul_const _ (measurable_const.indicator hA), lintegral_indicator_const hA 1, one_mul, mul_comm]
  have hR : ∫⁻ z, f z ∂(campbellMeasure ξ η P) =
      ∫⁻ s in A, (∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂(κ s)) ∂(P.bind ξ) := by
    rw [hκ.campbellMeasure_eq, Measure.lintegral_compProd hf]
    have hconst : ∀ s : S, (∫⁻ y : ℝ≥0, f (s, y) ∂(κ s)) =
        A.indicator (fun s ↦ ∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂(κ s)) s := by
      intro s
      simp only [f]
      rw [lintegral_const_mul _ measurable_coe_nnreal_ennreal]
      by_cases hs : s ∈ A <;> simp [Set.indicator, hs]
    simp_rw [hconst]
    rw [lintegral_indicator hA]
  exact hL.symm.trans hR

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 31.9 (iii): for a random variable `η ≥ 0`, the conditional means of
`η` given `ξ B > 0` and given `ξ B = 1` tend to the mean of the Palm measure of `η` at `s`, which is
finite. The hypotheses `hcell` and `hcellη` say that almost every `s` is in some set of the system
with finite `E ξ`, and in one with finite `E(η ξ)`. That `E ξ` and `E(η ξ)` are σ-finite is not
sufficient, see `exists_lintegral_cond_eq_top_and_palmKernel_lt_top`. -/
theorem ae_tendsto_lintegral_cond_palmKernel (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) {η : Ω → ℝ≥0} (hη : Measurable η)
    (hcellη : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ ∫⁻ ω, η ω * ξ ω (I n j) ∂P ≠ ∞) {κ : Kernel S ℝ≥0}
    (hκ : IsPalmKernel κ (P.bind ξ) ξ η P) :
    ∀ᵐ s ∂(P.bind ξ), ∫⁻ y, y ∂(κ s) < ∞ ∧ ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ ∫⁻ ω, η ω ∂P[|{ω | 0 < ξ ω (I n (j n))}]) atTop (𝓝 (∫⁻ y, y ∂(κ s))) ∧
        Tendsto (fun n ↦ ∫⁻ ω, η ω ∂P[|{ω | ξ ω (I n (j n)) = 1}]) atTop (𝓝 (∫⁻ y, y ∂(κ s))) := by
  have : LocalizedSpace S := localizedSpace_of_isDissectionSystem hI
  have : SigmaFinite (P.bind ξ) := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hη_top : Measurable fun ω ↦ (η ω : ℝ≥0∞) := hη.coe_nnreal_ennreal
  let F : S → ℝ≥0∞ := fun s ↦ ∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂(κ s)
  have hF_meas : Measurable F := by
    change Measurable fun s ↦ ∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂(κ s)
    exact Measurable.lintegral_kernel (κ := κ) measurable_coe_nnreal_ennreal
  have hρ_eq : (P.withDensity fun ω ↦ (η ω : ℝ≥0∞)).bind ξ = (P.bind ξ).withDensity F :=
    withDensity_bind_eq_bind_withDensity hI hξ hη hκ
  have hF_lt_top : ∀ᵐ s ∂(P.bind ξ), F s < ∞ := by
    refine ae_of_forall_ae_restrict_dissectionSystem hI hcellη fun n j hqnj ↦ ?_
    have hfin : ∫⁻ s in I n j, F s ∂(P.bind ξ) ≠ ∞ := by
      rw [← withDensity_apply F (hI.measurableSet n j), ← hρ_eq,
        withDensity_bind_apply hξ.measurable hη_top (hI.measurableSet n j)]
      exact hqnj
    exact ae_lt_top (μ := (P.bind ξ).restrict (I n j)) hF_meas hfin
  have hdiffη := ae_tendsto_setLIntegral_div_intensity hξ hsimple hI hcell hη_top hcellη
  have hdiffP : ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ P {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ P {ω | 0 < ξ ω (I n (j n))} / P.bind ξ (I n (j n))) atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_measure_apply_div_intensity_of_absolutelyContinuous (Q := P)
        Measure.AbsolutelyContinuous.rfl hξ hsimple hI hcell hcell,
      Measure.rnDeriv_self (P.bind ξ)] with s h1 h2
    intro j hj
    obtain ⟨ha, hb⟩ := h1.2 j hj
    rw [h2] at ha hb
    exact ⟨ha, hb⟩
  have hrn : ((P.withDensity fun ω ↦ (η ω : ℝ≥0∞)).bind ξ).rnDeriv (P.bind ξ) =ᵐ[P.bind ξ] F := by
    rw [hρ_eq]
    exact Measure.rnDeriv_withDensity (P.bind ξ) hF_meas
  have hne := ae_eventually_dissectionSystem_ne_zero_and_ne_top hI hcell
  filter_upwards [hF_lt_top, hdiffη, hrn, hdiffP, hne] with s hFfin hηdiff hrn_s hPdiff hne_s
  have hFfin' : ∫⁻ y, y ∂(κ s) < ∞ := hFfin
  refine ⟨hFfin', fun j hj ↦ ?_⟩
  obtain ⟨hη_eq, hη_gt⟩ := hηdiff.2 j hj
  rw [hrn_s] at hη_eq hη_gt
  obtain ⟨hP_eq, hP_gt⟩ := hPdiff j hj
  have he := hne_s j hj
  constructor
  · have hlim := tendsto_div_of_div_tendsto_one (l := atTop)
      (a := fun n ↦ P {ω | 0 < ξ ω (I n (j n))})
      (m := fun n ↦ ∫⁻ ω in {ω | 0 < ξ ω (I n (j n))}, (η ω : ℝ≥0∞) ∂P)
      (e := fun n ↦ P.bind ξ (I n (j n))) (L := F s) hη_gt hP_gt he
    simpa only [lintegral_cond_coe_nnreal, ENNReal.div_eq_inv_mul] using hlim
  · have hlim := tendsto_div_of_div_tendsto_one (l := atTop)
      (a := fun n ↦ P {ω | ξ ω (I n (j n)) = 1})
      (m := fun n ↦ ∫⁻ ω in {ω | ξ ω (I n (j n)) = 1}, (η ω : ℝ≥0∞) ∂P)
      (e := fun n ↦ P.bind ξ (I n (j n))) (L := F s) hη_eq hP_eq he
    simpa only [lintegral_cond_coe_nnreal, ENNReal.div_eq_inv_mul] using hlim

end Kallenberg.Internal.PalmMeasures
