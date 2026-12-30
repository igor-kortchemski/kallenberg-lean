/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.ERealAbs
public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp

/-! # Auxiliary results

[kallenberg2021], 26.3 (iii) for p = ∞, and general lemmas on the maximal function.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.OperatorErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-- The maximal average `M f` is measurable, for any exponent `p ≥ 1`. -/
theorem measurable_maximalAverage {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (f : Lp ℝ p μ) :
    Measurable (maximalAverage U f) := by
  unfold maximalAverage
  exact Measurable.iSup fun n =>
    measurable_coe_real_ereal.comp (Lp.stronglyMeasurable _).measurable

/-- Almost everywhere, the Birkhoff average `A_n f` is `(n : ℝ)⁻¹` times the sum of the
iterates `U^[k] f`, `k < n`. -/
theorem ae_birkhoffAverage_coe_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (f : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffAverage ℝ U id n f : Lp ℝ p μ) s =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (U^[k] f : Lp ℝ p μ) s := by
  rw [ae_all_iff]
  intro n
  filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (birkhoffSum U id n f : Lp ℝ p μ),
    Lp.coeFn_finsetSum (Finset.range n) (fun k => (U^[k] f : Lp ℝ p μ))] with s hsmul hsum
  have h1 : (birkhoffAverage ℝ U id n f : Lp ℝ p μ) s =
      (n : ℝ)⁻¹ * (birkhoffSum U id n f : Lp ℝ p μ) s := by
    simpa [birkhoffAverage, smul_eq_mul] using hsmul
  rw [h1]
  congr 1
  simpa [birkhoffSum] using hsum

/-- Almost everywhere, the absolute value of the `n`-th Birkhoff average is bounded by the
`n`-th Birkhoff average of the absolute value. -/
theorem ae_abs_birkhoffAverage_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hU : IsPositiveLpContraction U) (f : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      |(birkhoffAverage ℝ U id n f : Lp ℝ p μ) s| ≤
        (birkhoffAverage ℝ U id n |f| : Lp ℝ p μ) s := by
  have hpt : ∀ᵐ s ∂μ, ∀ k : ℕ,
      |(U^[k] f : Lp ℝ p μ) s| ≤ (U^[k] |f| : Lp ℝ p μ) s := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_abs (U^[k] f : Lp ℝ p μ),
      (Lp.coeFn_le (|U^[k] f|) (U^[k] |f|)).2 (abs_iterate_le hU.nonneg f k)] with s habs hle
    rw [habs] at hle
    exact hle
  filter_upwards [hpt, ae_birkhoffAverage_coe_eq (U := U) f,
    ae_birkhoffAverage_coe_eq (U := U) (|f|)] with s hpt_s hf_s hg_s
  intro n
  rw [hf_s n, hg_s n]
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  calc
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (U^[k] f : Lp ℝ p μ) s|
        = |(n : ℝ)⁻¹| * |∑ k ∈ Finset.range n, (U^[k] f : Lp ℝ p μ) s| :=
          abs_mul _ _
    _ = (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (U^[k] f : Lp ℝ p μ) s| := by
          rw [abs_of_nonneg hnonneg]
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |(U^[k] f : Lp ℝ p μ) s| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnonneg
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (U^[k] |f| : Lp ℝ p μ) s :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt_s k) hnonneg

/-- Almost everywhere, the absolute value of the maximal average `M f` is bounded by
`(M |f|).toENNReal`. -/
theorem ae_abs_maximalAverage_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hU : IsPositiveLpContraction U) (f : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, (maximalAverage U f s).abs ≤ (maximalAverage U |f| s).toENNReal := by
  have hA1 : (birkhoffAverage ℝ U id 1 f : Lp ℝ p μ) = f := by simp
  have hA1_abs : (birkhoffAverage ℝ U id 1 |f| : Lp ℝ p μ) = |f| := by simp
  filter_upwards [ae_abs_birkhoffAverage_le hU f, Lp.coeFn_abs f] with s hle_s habs_s
  have hM_le : maximalAverage U f s ≤ maximalAverage U |f| s := by
    rw [maximalAverage, maximalAverage]
    exact iSup_mono fun n => EReal.coe_le_coe_iff.mpr ((abs_le'.1 (hle_s (n + 1))).1)
  have hA1_le : (((birkhoffAverage ℝ U id 1 f : Lp ℝ p μ) s : ℝ) : EReal) ≤
      maximalAverage U f s :=
    le_iSup (fun n : ℕ =>
      (((birkhoffAverage ℝ U id (n + 1) f : Lp ℝ p μ) s : ℝ) : EReal)) 0
  have hnegM_le : -(maximalAverage U f s) ≤ maximalAverage U |f| s := by
    calc
      -(maximalAverage U f s)
          ≤ -(((birkhoffAverage ℝ U id 1 f : Lp ℝ p μ) s : ℝ) : EReal) :=
            EReal.neg_le_neg_iff.mpr hA1_le
      _ = ((-(((birkhoffAverage ℝ U id 1 f : Lp ℝ p μ) s)) : ℝ) : EReal) :=
            (EReal.coe_neg _).symm
      _ = ((-(f s) : ℝ) : EReal) := by rw [hA1]
      _ ≤ ((|f s| : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (neg_le_abs (f s))
      _ = ((|f| s : ℝ) : EReal) := by rw [← habs_s]
      _ = (((birkhoffAverage ℝ U id 1 |f| : Lp ℝ p μ) s : ℝ) : EReal) := by
            rw [hA1_abs]
      _ ≤ maximalAverage U |f| s :=
            le_iSup (fun n : ℕ =>
              (((birkhoffAverage ℝ U id (n + 1) |f| : Lp ℝ p μ) s : ℝ) : EReal)) 0
  exact EReal.abs_le_toENNReal hM_le hnegM_le

/-- [kallenberg2021], Lemma 26.3 (iii), for `p = ∞`: for any contraction of `L^∞`,
one has `‖M f‖_∞ ≤ ‖f‖_∞`. The operator on `L^∞` is a datum, since an operator on `L¹`
does not determine it in general. -/
theorem eLpNorm_top_maximalAverage_le {U : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ}
    (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (f : Lp ℝ ∞ μ) :
    eLpNorm (fun s ↦ (maximalAverage U f s).abs) ∞ μ ≤ eLpNorm f ∞ μ := by
  have hiter_norm : ∀ k : ℕ, ‖(U^[k] f : Lp ℝ ∞ μ)‖ ≤ ‖f‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hU (U^[k] f)).trans ih
  have hAvg_norm : ∀ n : ℕ,
      ‖(birkhoffAverage ℝ U id (n + 1) f : Lp ℝ ∞ μ)‖ ≤ ‖f‖ := by
    intro n
    have hsum : ‖∑ k ∈ Finset.range (n + 1), (U^[k] f : Lp ℝ ∞ μ)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖f‖ := by
      calc
        ‖∑ k ∈ Finset.range (n + 1), (U^[k] f : Lp ℝ ∞ μ)‖
            ≤ ∑ k ∈ Finset.range (n + 1), ‖(U^[k] f : Lp ℝ ∞ μ)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), ‖f‖ :=
              Finset.sum_le_sum fun k _ => hiter_norm k
        _ = ((n + 1 : ℕ) : ℝ) * ‖f‖ := by simp
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    calc
      ‖(birkhoffAverage ℝ U id (n + 1) f : Lp ℝ ∞ μ)‖
          = ‖(((n + 1 : ℕ) : ℝ)⁻¹) •
              (∑ k ∈ Finset.range (n + 1), (U^[k] f : Lp ℝ ∞ μ))‖ := by
                simp [birkhoffAverage, birkhoffSum]
      _ = ‖(((n + 1 : ℕ) : ℝ)⁻¹)‖ *
            ‖∑ k ∈ Finset.range (n + 1), (U^[k] f : Lp ℝ ∞ μ)‖ :=
              norm_smul _ _
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ *
            ‖∑ k ∈ Finset.range (n + 1), (U^[k] f : Lp ℝ ∞ μ)‖ := by
              rw [Real.norm_of_nonneg hnonneg]
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hsum hnonneg
      _ = ‖f‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hbound : ∀ᵐ s ∂μ, ∀ n : ℕ,
      |(birkhoffAverage ℝ U id (n + 1) f : Lp ℝ ∞ μ) s| ≤ ‖f‖ := by
    rw [ae_all_iff]
    intro n
    set g : Lp ℝ ∞ μ := birkhoffAverage ℝ U id (n + 1) f
    have hg_meas : AEStronglyMeasurable (g : S → ℝ) μ := Lp.aestronglyMeasurable g
    have hg_ne_top : eLpNorm (g : S → ℝ) ∞ μ ≠ ⊤ := Lp.eLpNorm_ne_top g
    have hnorm_le : eLpNorm (g : S → ℝ) ∞ μ ≤ ENNReal.ofReal ‖f‖ := by
      rw [Lp.norm_def] at hAvg_norm
      exact (ENNReal.le_ofReal_iff_toReal_le hg_ne_top (norm_nonneg f)).2 (hAvg_norm n)
    have hbound_g : ∀ᵐ s ∂μ, ‖(g : S → ℝ) s‖ₑ ≤ ENNReal.ofReal ‖f‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := (g : S → ℝ)) (μ := μ)] with s hs
      rw [← eLpNorm_exponent_top hg_meas] at hs
      exact hs.trans hnorm_le
    filter_upwards [hbound_g] with s hs
    rw [Real.enorm_eq_ofReal_abs] at hs
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).1 hs
  have hM_bound : ∀ᵐ s ∂μ, (maximalAverage U f s).abs ≤ eLpNorm f ∞ μ := by
    have hc : ENNReal.ofReal ‖f‖ = eLpNorm f ∞ μ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    filter_upwards [hbound] with s hs
    have hM_le : maximalAverage U f s ≤ (‖f‖ : EReal) := by
      rw [maximalAverage]
      exact iSup_le fun n => EReal.coe_le_coe_iff.mpr ((abs_le'.1 (hs n)).1)
    have hnegM_le : -(maximalAverage U f s) ≤ (‖f‖ : EReal) := by
      have hA1_le : (((birkhoffAverage ℝ U id 1 f : Lp ℝ ∞ μ) s : ℝ) : EReal) ≤
          maximalAverage U f s :=
        le_iSup (fun n : ℕ =>
          (((birkhoffAverage ℝ U id (n + 1) f : Lp ℝ ∞ μ) s : ℝ) : EReal)) 0
      have hnegA1 : -(((birkhoffAverage ℝ U id 1 f : Lp ℝ ∞ μ) s : ℝ) : EReal) ≤
          (‖f‖ : EReal) := by
        rw [← EReal.coe_neg]
        exact EReal.coe_le_coe_iff.mpr ((abs_le'.1 (hs 0)).2)
      exact (EReal.neg_le_neg_iff.mpr hA1_le).trans hnegA1
    have h := EReal.abs_le_toENNReal hM_le hnegM_le
    rwa [EReal.real_coe_toENNReal, hc] at h
  have hmeas : Measurable fun s => (maximalAverage U f s).abs :=
    EReal.measurable_abs.comp (measurable_maximalAverage (U := U) f)
  have haes : AEStronglyMeasurable (fun s => (maximalAverage U f s).abs) μ :=
    hmeas.aestronglyMeasurable
  rw [eLpNorm_exponent_top haes]
  rw [eLpNormEssSup]
  refine essSup_le_of_ae_le (eLpNorm f ∞ μ) ?_
  filter_upwards [hM_bound] with s hs
  simpa only [enorm_eq_self] using hs

end Kallenberg.Internal.ErgodicTheory
