/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.SymmetrizedSums

/-! # Centered truncated parts of random vectors and their variances

* `centeredTruncatedPart`: the random vector `ξ 1 {|ξ| ≤ 1} - E (ξ ; |ξ| ≤ 1)`, which is bounded and
  centered.
* `tsum_unitTruncVariance_add_measure_lt_top`: for independent `ξ_s` with tight symmetrized partial
  sums and almost surely finitely many values of norm larger than `1`, the sum of the variances of
  the truncated parts and of the probabilities `P(|ξ_s| > 1)` is finite. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The truncated random vector `ξ 1 {|ξ| ≤ 1}`. -/
noncomputable def truncatedPart (X : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  {ω | ‖X ω‖ ≤ 1}.indicator X ω

/-- The centered truncated random vector `ξ 1 {|ξ| ≤ 1} - E (ξ ; |ξ| ≤ 1)`. -/
noncomputable def centeredTruncatedPart (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  truncatedPart X ω - truncMeanOf X P 1

/-- The truncated part is measurable. -/
private theorem measurable_truncatedPart {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    Measurable (truncatedPart X) := by
  unfold truncatedPart
  exact hX.indicator (measurableSet_le (continuous_norm.measurable.comp hX) measurable_const)

/-- The truncated part has norm at most one. -/
private theorem norm_truncatedPart_le_one (X : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ‖truncatedPart X ω‖ ≤ 1 := by
  unfold truncatedPart
  by_cases h : ‖X ω‖ ≤ 1
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

/-- The truncated part is integrable on a probability space. -/
private theorem integrable_truncatedPart {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    Integrable (truncatedPart X) P :=
  Integrable.of_bound (measurable_truncatedPart hX).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => norm_truncatedPart_le_one X ω)

omit [IsProbabilityMeasure P] in
/-- The truncated mean is the integral of the truncated part. -/
private theorem truncMeanOf_eq_integral_truncatedPart {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    truncMeanOf X P 1 = ∫ ω, truncatedPart X ω ∂P := by
  unfold truncMeanOf truncatedPart
  have hs : MeasurableSet {ω | ‖X ω‖ ≤ 1} :=
    measurableSet_le (continuous_norm.measurable.comp hX) measurable_const
  rw [integral_indicator hs]

/-- The truncated mean has norm at most one. -/
private theorem norm_truncMeanOf_le_one {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    ‖truncMeanOf X P 1‖ ≤ 1 := by
  rw [truncMeanOf_eq_integral_truncatedPart hX]
  calc ‖∫ ω, truncatedPart X ω ∂P‖ ≤ ∫ ω, ‖truncatedPart X ω‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono (integrable_truncatedPart hX).norm (integrable_const 1)
          fun ω => norm_truncatedPart_le_one X ω
    _ = 1 := by simp

omit [IsProbabilityMeasure P] in
/-- The centered truncated part is measurable. -/
theorem measurable_centeredTruncatedPart {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    Measurable (centeredTruncatedPart X P) :=
  (measurable_truncatedPart hX).sub measurable_const

/-- The centered truncated part has norm at most two. -/
theorem norm_centeredTruncatedPart_le_two {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (ω : Ω) :
    ‖centeredTruncatedPart X P ω‖ ≤ 2 := by
  unfold centeredTruncatedPart
  calc ‖truncatedPart X ω - truncMeanOf X P 1‖
      ≤ ‖truncatedPart X ω‖ + ‖truncMeanOf X P 1‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_truncatedPart_le_one X ω) (norm_truncMeanOf_le_one hX)
    _ = 2 := by norm_num

/-- The centered truncated part has integral zero. -/
theorem integral_centeredTruncatedPart_eq_zero {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    ∫ ω, centeredTruncatedPart X P ω ∂P = 0 := by
  unfold centeredTruncatedPart
  rw [integral_sub (integrable_truncatedPart hX) (integrable_const _), integral_const,
    ← truncMeanOf_eq_integral_truncatedPart hX]
  simp

omit [IsProbabilityMeasure P] in
/-- The truncated variance is the squared `L²` norm of the centered truncated part. -/
private theorem unitTruncVariance_eq_lintegral {X : Ω → EuclideanSpace ℝ (Fin d)} :
    unitTruncVariance X P = ∫⁻ ω, ‖centeredTruncatedPart X P ω‖ₑ ^ 2 ∂P := rfl

/-- The truncated variance is the `ofReal` of the integral of the squared norm of the centered
truncated part. -/
private theorem unitTruncVariance_eq_ofReal_integral {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    unitTruncVariance X P = ENNReal.ofReal (∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P) := by
  rw [unitTruncVariance_eq_lintegral]
  have hmeas : Measurable fun ω => ‖centeredTruncatedPart X P ω‖ ^ 2 :=
    ((measurable_centeredTruncatedPart hX).norm).pow_const 2
  have hint : Integrable (fun ω => ‖centeredTruncatedPart X P ω‖ ^ 2) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable 4 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_centeredTruncatedPart_le_two (P := P) hX ω
      have h0 := norm_nonneg (centeredTruncatedPart X P ω)
      nlinarith)
  have hnonneg : 0 ≤ᵐ[P] fun ω => ‖centeredTruncatedPart X P ω‖ ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  calc ∫⁻ ω, ‖centeredTruncatedPart X P ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ENNReal.ofReal (‖centeredTruncatedPart X P ω‖ ^ 2) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ENNReal.ofReal (∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm

/-- Integrability of squared coordinates of the centered truncated part. -/
private lemma integrable_sq_coord_centeredTruncatedPart {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) (i : Fin d) :
    Integrable (fun ω => (centeredTruncatedPart X P ω i) ^ 2) P := by
  have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
    (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
  have hmeas : Measurable fun ω => (centeredTruncatedPart X P ω i) ^ 2 :=
    (((hproj.comp (measurable_centeredTruncatedPart hX))).pow_const 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 4 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := norm_centeredTruncatedPart_le_two (P := P) hX ω
  have hc : |centeredTruncatedPart X P ω i| ≤ 2 :=
    (show |centeredTruncatedPart X P ω i| ≤ ‖centeredTruncatedPart X P ω‖ from by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (centeredTruncatedPart X P ω) i).trans h
  nlinarith [sq_abs (centeredTruncatedPart X P ω i), abs_nonneg (centeredTruncatedPart X P ω i)]

/-- The squared norm of the difference of two independent truncated parts is twice the truncated
variance. -/
private lemma integral_norm_truncatedPart_sub_prod {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) :
    ∫ p : Ω × Ω, ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 ∂(P.prod P) =
      2 * ∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P := by
  classical
  let T := truncatedPart X
  let m := truncMeanOf X P 1
  let Q := P.prod P
  have hT : Measurable T := measurable_truncatedPart hX
  have hintT : Integrable T P := integrable_truncatedPart hX
  have hcoord (i : Fin d) :
      ∫ p : Ω × Ω, (T p.1 i - T p.2 i) ^ 2 ∂Q =
        2 * ∫ ω, (centeredTruncatedPart X P ω i) ^ 2 ∂P := by
    have hTcoord : Measurable fun ω => T ω i := by fun_prop
    have hTcoordInt : Integrable (fun ω => T ω i) P :=
      Integrable.of_bound hTcoord.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (show |T ω i| ≤ ‖T ω‖ from by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T ω) i).trans
          (norm_truncatedPart_le_one X ω))
    have hTa : ∫ ω, T ω i ∂P = m i := by
      have h1 := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hintT
      have h2 : m i = (∫ ω, T ω ∂P) i := by
        have hEq := truncMeanOf_eq_integral_truncatedPart (P := P) hX
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hEq
      simpa [T, m, EuclideanSpace.coe_proj] using h1.trans h2.symm
    have hcmean : ∫ ω, (centeredTruncatedPart X P ω i) ∂P = 0 := by
      have hsub : (fun ω => centeredTruncatedPart X P ω i) = fun ω => T ω i - m i := by
        funext ω; simp [centeredTruncatedPart, T, m]
      rw [hsub, integral_sub hTcoordInt (integrable_const (m i)), hTa, integral_const]
      simp
    let c : Ω → ℝ := fun ω => centeredTruncatedPart X P ω i
    have hcsq : Integrable (fun ω => c ω ^ 2) P := integrable_sq_coord_centeredTruncatedPart hX i
    have hexp : (fun p : Ω × Ω => (T p.1 i - T p.2 i) ^ 2) =
        fun p => c p.1 ^ 2 + c p.2 ^ 2 - 2 * (c p.1 * c p.2) := by
      funext p
      simp only [c, centeredTruncatedPart, T, PiLp.sub_apply]
      ring
    have hcfst : Integrable (fun p : Ω × Ω => c p.1 ^ 2) Q := hcsq.comp_fst P
    have hcsnd : Integrable (fun p : Ω × Ω => c p.2 ^ 2) Q := hcsq.comp_snd P
    have hcross : Integrable (fun p : Ω × Ω => c p.1 * c p.2) Q := by
      refine Integrable.of_bound ?_ 4 (Eventually.of_forall fun p => ?_)
      · have hmeas : Measurable fun p : Ω × Ω => c p.1 * c p.2 := by
          have hcmeas : Measurable c := by
            have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
              (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
            exact hproj.comp (measurable_centeredTruncatedPart hX)
          exact (hcmeas.comp measurable_fst).mul (hcmeas.comp measurable_snd)
        exact hmeas.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |c p.1| ≤ 2 := by
          have := abs_coord_le_norm (centeredTruncatedPart X P p.1) i
          exact this.trans (norm_centeredTruncatedPart_le_two (P := P) hX p.1)
        have h2 : |c p.2| ≤ 2 := by
          have := abs_coord_le_norm (centeredTruncatedPart X P p.2) i
          exact this.trans (norm_centeredTruncatedPart_le_two (P := P) hX p.2)
        nlinarith [abs_nonneg (c p.1), abs_nonneg (c p.2)]
    have hsubint : ∫ p : Ω × Ω, (c p.1 ^ 2 + c p.2 ^ 2 - 2 * (c p.1 * c p.2)) ∂Q =
        ∫ p : Ω × Ω, (c p.1 ^ 2 + c p.2 ^ 2) ∂Q -
          ∫ p : Ω × Ω, 2 * (c p.1 * c p.2) ∂Q :=
      integral_sub (hcfst.add hcsnd) (hcross.const_mul 2)
    have haddint : ∫ p : Ω × Ω, (c p.1 ^ 2 + c p.2 ^ 2) ∂Q =
        ∫ p : Ω × Ω, c p.1 ^ 2 ∂Q + ∫ p : Ω × Ω, c p.2 ^ 2 ∂Q :=
      integral_add hcfst hcsnd
    have hconstint : ∫ p : Ω × Ω, 2 * (c p.1 * c p.2) ∂Q =
        2 * ∫ p : Ω × Ω, c p.1 * c p.2 ∂Q :=
      integral_const_mul 2 (fun p : Ω × Ω => c p.1 * c p.2)
    rw [hexp, hsubint, haddint, hconstint]
    have h1 : ∫ p : Ω × Ω, c p.1 ^ 2 ∂Q = ∫ ω, c ω ^ 2 ∂P := by
      rw [integral_prod _ hcfst]
      simp [probReal_univ]
    have h2 : ∫ p : Ω × Ω, c p.2 ^ 2 ∂Q = ∫ ω, c ω ^ 2 ∂P := by
      rw [integral_prod _ hcsnd]
      simp [probReal_univ]
    have h3 : ∫ p : Ω × Ω, c p.1 * c p.2 ∂Q = 0 := by
      have hcmean' : ∫ ω, c ω ∂P = 0 := by simpa [c] using hcmean
      have hprod := integral_prod_mul c c (μ := P) (ν := P)
      rw [hcmean', mul_zero] at hprod
      simpa [Q] using hprod
    rw [h1, h2, h3]
    ring
  have hnorm (p : Ω × Ω) :
      ‖T p.1 - T p.2‖ ^ 2 = ∑ i : Fin d, (T p.1 i - T p.2 i) ^ 2 := by
    simpa [PiLp.sub_apply] using EuclideanSpace.norm_sq_eq (T p.1 - T p.2)
  have hnormc (ω : Ω) :
      ‖centeredTruncatedPart X P ω‖ ^ 2 = ∑ i : Fin d, (centeredTruncatedPart X P ω i) ^ 2 := by
    simpa using EuclideanSpace.norm_sq_eq (centeredTruncatedPart X P ω)
  calc
    ∫ p : Ω × Ω, ‖T p.1 - T p.2‖ ^ 2 ∂Q
        = ∫ p : Ω × Ω, ∑ i : Fin d, (T p.1 i - T p.2 i) ^ 2 ∂Q := by
          simp_rw [hnorm]
    _ = ∑ i : Fin d, ∫ p : Ω × Ω, (T p.1 i - T p.2 i) ^ 2 ∂Q := by
          refine integral_finsetSum Finset.univ fun i _ => ?_
          have hmeas : Measurable fun p : Ω × Ω => (T p.1 i - T p.2 i) ^ 2 := by fun_prop
          refine Integrable.of_bound hmeas.aestronglyMeasurable 4 (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : |T p.1 i| ≤ 1 :=
              (show |T p.1 i| ≤ ‖T p.1‖ from by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T p.1) i).trans
                (norm_truncatedPart_le_one X p.1)
            have h2 : |T p.2 i| ≤ 1 :=
              (show |T p.2 i| ≤ ‖T p.2‖ from by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T p.2) i).trans
                (norm_truncatedPart_le_one X p.2)
            have h3 : |T p.1 i - T p.2 i| ≤ 2 := (abs_sub _ _).trans (by linarith)
            nlinarith [sq_abs (T p.1 i - T p.2 i), abs_nonneg (T p.1 i - T p.2 i)])
    _ = ∑ i : Fin d, 2 * ∫ ω, (centeredTruncatedPart X P ω i) ^ 2 ∂P := by
          exact Finset.sum_congr rfl fun i _ => hcoord i
    _ = 2 * ∑ i : Fin d, ∫ ω, (centeredTruncatedPart X P ω i) ^ 2 ∂P := by
          rw [Finset.mul_sum]
    _ = 2 * ∫ ω, ∑ i : Fin d, (centeredTruncatedPart X P ω i) ^ 2 ∂P := by
          congr 1
          rw [integral_finsetSum Finset.univ fun i _ => integrable_sq_coord_centeredTruncatedPart hX i]
    _ = 2 * ∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun ω => (hnormc ω).symm)

/-- Pointwise comparison of the truncated difference with the symmetrized coordinates. -/
private lemma norm_truncatedPart_sub_sq_le {X : Ω → EuclideanSpace ℝ (Fin d)}
    (p : Ω × Ω) :
    ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 ≤
      4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
        4 * ({p : Ω × Ω | 1 < ‖X p.1‖ ∨ 1 < ‖X p.2‖}.indicator (fun _ => (1 : ℝ)) p) := by
  classical
  by_cases hB : 1 < ‖X p.1‖ ∨ 1 < ‖X p.2‖
  · have hleft : ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 ≤ 4 := by
      have h1 : ‖truncatedPart X p.1 - truncatedPart X p.2‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          have h := norm_truncatedPart_le_one X p.1
          have h' := norm_truncatedPart_le_one X p.2
          linarith)
      have h0 := norm_nonneg (truncatedPart X p.1 - truncatedPart X p.2)
      nlinarith
    have hsum : 0 ≤ 4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      exact le_min (sq_nonneg _) zero_le_one
    have hind : ({p : Ω × Ω | 1 < ‖X p.1‖ ∨ 1 < ‖X p.2‖}.indicator (fun _ => (1 : ℝ)) p) = 1 := by
      simp [Set.indicator_of_mem, hB]
    rw [hind]
    linarith
  · have hx : ‖X p.1‖ ≤ 1 := le_of_not_gt (fun h => hB (Or.inl h))
    have hy : ‖X p.2‖ ≤ 1 := le_of_not_gt (fun h => hB (Or.inr h))
    have hTx : truncatedPart X p.1 = X p.1 := by
      simp [truncatedPart, Set.indicator_of_mem, hx]
    have hTy : truncatedPart X p.2 = X p.2 := by
      simp [truncatedPart, Set.indicator_of_mem, hy]
    have hcoord (i : Fin d) :
        (X p.1 i - X p.2 i) ^ 2 ≤ 4 * min ((X p.1 i - X p.2 i) ^ 2) 1 := by
      have h1 : |X p.1 i| ≤ 1 :=
        (show |X p.1 i| ≤ ‖X p.1‖ from by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X p.1) i).trans hx
      have h2 : |X p.2 i| ≤ 1 :=
        (show |X p.2 i| ≤ ‖X p.2‖ from by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X p.2) i).trans hy
      have hdiff : |X p.1 i - X p.2 i| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have hsq : (X p.1 i - X p.2 i) ^ 2 ≤ 4 := by
        have hdiff2 : |X p.1 i - X p.2 i| ^ 2 ≤ (2 : ℝ) ^ 2 :=
          sq_le_sq.mpr (by simpa using hdiff)
        rw [← sq_abs (X p.1 i - X p.2 i)]
        norm_num at hdiff2 ⊢
        exact hdiff2
      by_cases ht : (X p.1 i - X p.2 i) ^ 2 ≤ 1
      · rw [min_eq_left ht]
        have h0 : 0 ≤ (X p.1 i - X p.2 i) ^ 2 := sq_nonneg _
        nlinarith
      · rw [min_eq_right (le_of_not_ge ht)]
        norm_num
        exact hsq
    have hleft : ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 =
        ∑ i : Fin d, (X p.1 i - X p.2 i) ^ 2 := by
      rw [hTx, hTy]
      simpa [PiLp.sub_apply] using EuclideanSpace.norm_sq_eq (X p.1 - X p.2)
    have hind : ({p : Ω × Ω | 1 < ‖X p.1‖ ∨ 1 < ‖X p.2‖}.indicator (fun _ => (1 : ℝ)) p) = 0 := by
      simp [Set.indicator_of_notMem, hB]
    rw [hleft, hind]
    calc ∑ i : Fin d, (X p.1 i - X p.2 i) ^ 2
        ≤ ∑ i : Fin d, 4 * min ((X p.1 i - X p.2 i) ^ 2) 1 :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = 4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) := by rw [Finset.mul_sum]
      _ = 4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) + 4 * 0 := by ring

/-- The truncated variance is bounded by the symmetrized truncated second moments plus the
large-jump probability. -/
private theorem two_mul_unitTruncVariance_le_symmetrized {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) :
    2 * unitTruncVariance X P ≤
      4 * (∑ i : Fin d, ENNReal.ofReal
        (∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂(P.prod P))) +
        8 * P {ω | 1 < ‖X ω‖} := by
  classical
  let Q := P.prod P
  let B : Set (Ω × Ω) := {p : Ω × Ω | 1 < ‖X p.1‖ ∨ 1 < ‖X p.2‖}
  let L : Set Ω := {ω | 1 < ‖X ω‖}
  have hT : Measurable (truncatedPart X) := measurable_truncatedPart hX
  have hMeasXcoord (i : Fin d) : Measurable fun ω => X ω i := by fun_prop
  have hMeasL : MeasurableSet L :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hX)
  have hMeasB : MeasurableSet B := by
    unfold B
    exact (hMeasL.preimage measurable_fst).union (hMeasL.preimage measurable_snd)
  have hintL : Integrable (fun p : Ω × Ω => ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2) Q := by
    have hmeas : Measurable fun p : Ω × Ω => ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 := by
      have h1 : Measurable fun p : Ω × Ω => truncatedPart X p.1 - truncatedPart X p.2 :=
        (hT.comp measurable_fst).sub (hT.comp measurable_snd)
      exact h1.norm.pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable 4 (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := norm_truncatedPart_le_one X p.1
      have h2 := norm_truncatedPart_le_one X p.2
      have h3 : ‖truncatedPart X p.1 - truncatedPart X p.2‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have h0 := norm_nonneg (truncatedPart X p.1 - truncatedPart X p.2)
      nlinarith)
  have hIntR : Integrable (fun p : Ω × Ω =>
      4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
        4 * B.indicator (fun _ => (1 : ℝ)) p) Q := by
    have hmeas : Measurable fun p : Ω × Ω =>
        4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
          4 * B.indicator (fun _ => (1 : ℝ)) p := by
      have hsum : Measurable fun p : Ω × Ω => ∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1 := by
        refine Finset.measurable_sum _ fun i _ => ?_
        have hdiff : Measurable fun p : Ω × Ω => X p.1 i - X p.2 i :=
          ((hMeasXcoord i).comp measurable_fst).sub ((hMeasXcoord i).comp measurable_snd)
        exact (hdiff.pow_const 2).min measurable_const
      exact (hsum.const_mul 4).add ((measurable_const.indicator hMeasB).const_mul 4)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * d + 4) (Eventually.of_forall fun p => by
      have hind0 : 0 ≤ B.indicator (fun _ => (1 : ℝ)) p := by
        by_cases hB : p ∈ B
        · simp [Set.indicator_of_mem, hB]
        · simp [Set.indicator_of_notMem, hB]
      have hsum0 : 0 ≤ ∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1 :=
        Finset.sum_nonneg fun i _ => le_min (sq_nonneg _) zero_le_one
      have hsumle : (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) ≤ (d : ℝ) := by
        calc ∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1
            ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => min_le_right _ _
          _ = d := by simp
      have hindle : B.indicator (fun _ => (1 : ℝ)) p ≤ 1 := by
        by_cases hB : p ∈ B
        · simp [Set.indicator_of_mem, hB]
        · simp [Set.indicator_of_notMem, hB]
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hsum0])]
      nlinarith)
  have hint_mono := integral_mono hintL hIntR fun p => norm_truncatedPart_sub_sq_le p
  -- Evaluate the integral of the majorant.
  have hMinInt (i : Fin d) :
      Integrable (fun p : Ω × Ω => min ((X p.1 i - X p.2 i) ^ 2) 1) Q := by
    have hmeas : Measurable fun p : Ω × Ω => min ((X p.1 i - X p.2 i) ^ 2) 1 := by
      have hdiff : Measurable fun p : Ω × Ω => X p.1 i - X p.2 i :=
        ((hMeasXcoord i).comp measurable_fst).sub ((hMeasXcoord i).comp measurable_snd)
      exact (hdiff.pow_const 2).min measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  have hSumInt : Integrable (fun p : Ω × Ω =>
      ∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) Q :=
    integrable_finsetSum _ fun i _ => hMinInt i
  have hBindicatorInt : Integrable (fun p : Ω × Ω => B.indicator (fun _ => (1 : ℝ)) p) Q :=
    (integrable_const (1 : ℝ)).indicator hMeasB
  have hIntR_eq :
      ∫ p : Ω × Ω, (4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
        4 * B.indicator (fun _ => (1 : ℝ)) p) ∂Q =
        4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q) +
          4 * Q.real B := by
    have h1 : ∫ p : Ω × Ω, (4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
        4 * B.indicator (fun _ => (1 : ℝ)) p) ∂Q =
        ∫ p : Ω × Ω, 4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) ∂Q +
          ∫ p : Ω × Ω, 4 * B.indicator (fun _ => (1 : ℝ)) p ∂Q :=
      integral_add (hSumInt.const_mul 4) (hBindicatorInt.const_mul 4)
    rw [h1, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => hMinInt i,
      integral_indicator_const (1 : ℝ) hMeasB]
    simp [Q]
  have hBbound : Q.real B ≤ 2 * P.real L := by
    have hsub : B = (Prod.fst ⁻¹' L) ∪ (Prod.snd ⁻¹' L) := rfl
    rw [hsub]
    calc Q.real ((Prod.fst ⁻¹' L) ∪ (Prod.snd ⁻¹' L))
        ≤ Q.real (Prod.fst ⁻¹' L) + Q.real (Prod.snd ⁻¹' L) := measureReal_union_le _ _
      _ = P.real L + P.real L := by
        rw [measurePreserving_fst.measureReal_preimage hMeasL.nullMeasurableSet,
          measurePreserving_snd.measureReal_preimage hMeasL.nullMeasurableSet]
      _ = 2 * P.real L := by ring
  have hreal : 2 * (∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P) ≤
      4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂(P.prod P)) +
        8 * P.real L := by
    have hEq := integral_norm_truncatedPart_sub_prod (P := P) hX
    rw [← hEq]
    calc ∫ p : Ω × Ω, ‖truncatedPart X p.1 - truncatedPart X p.2‖ ^ 2 ∂Q
        ≤ ∫ p : Ω × Ω, (4 * (∑ i : Fin d, min ((X p.1 i - X p.2 i) ^ 2) 1) +
            4 * B.indicator (fun _ => (1 : ℝ)) p) ∂Q := hint_mono
      _ = 4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q) +
            4 * Q.real B := hIntR_eq
      _ ≤ 4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q) +
            4 * (2 * P.real L) := by
          gcongr
      _ = 4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q) +
            8 * P.real L := by ring
  have hSheq : ∀ i : Fin d, 0 ≤ ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q :=
    fun i => integral_nonneg fun p => le_min (sq_nonneg _) zero_le_one
  have hPL_ne_top : P L ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc P L ≤ P Set.univ := measure_mono (Set.subset_univ L)
      _ = 1 := measure_univ
  have hPLreal : P.real L = (P L).toReal := measureReal_def P L
  have hofReal_inner :
      ENNReal.ofReal (2 * (∫ ω, ‖centeredTruncatedPart X P ω‖ ^ 2 ∂P)) =
        2 * unitTruncVariance X P := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      unitTruncVariance_eq_ofReal_integral hX]
    norm_num
  have hofReal_rhs :
      ENNReal.ofReal (4 * (∑ i : Fin d, ∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q) +
          8 * P.real L) =
        4 * (∑ i : Fin d, ENNReal.ofReal
          (∫ p : Ω × Ω, min ((X p.1 i - X p.2 i) ^ 2) 1 ∂Q)) + 8 * P L := by
    rw [ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hSheq i))
      (mul_nonneg (by norm_num) (by rw [hPLreal]; exact ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hSheq i),
      show ENNReal.ofReal (4 : ℝ) = 4 by norm_num,
      show ENNReal.ofReal (8 : ℝ) = 8 by norm_num,
      hPLreal, ENNReal.ofReal_toReal hPL_ne_top]
  rw [← hofReal_inner, ← hofReal_rhs]
  exact ENNReal.ofReal_le_ofReal hreal

/-- [kallenberg2021], Proposition 16.5, from (i) to (ii): if the symmetrized laws of the centered
partial sums up to time `t` are tight and almost surely only finitely many `ξ_s` up to each time
have norm larger than `1`, then the truncated variances and the probabilities `P(|ξ_s| > 1)`,
`s ≤ t`, have a finite sum. -/
lemma tsum_unitTruncVariance_add_measure_lt_top {D : Set ℝ≥0} (hD : D.Countable)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (hlarge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖}.Finite)
    {Dn : ℕ → Finset D} (hmono : Monotone Dn) (hDn : ∀ s, ∃ n, s ∈ Dn n) (t : ℝ≥0)
    (htight : IsTightMeasureSet (Set.range fun n ↦ symmetrizedLaw
      (P.map fun ω ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t,
        (ξ s ω - truncMeanOf (ξ s) P 1)))) :
    (∑' s : {s : D // (s : ℝ≥0) ≤ t},
      (unitTruncVariance (ξ s.1) P + P {ω | 1 < ‖ξ s.1 ω‖})) < ∞ := by
  classical
  let S := {s : D // (s : ℝ≥0) ≤ t}
  let Q := P.prod P
  let term (s : S) (i : Fin d) : ℝ≥0∞ :=
    ENNReal.ofReal (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂Q)
  have hcoord (i : Fin d) : (∑' s : S, term s i) < ∞ := by
    simpa [term, Q] using tsum_lintegral_symmetrized_sq_lt_top (P := P) hξ hindep hmono hDn t htight i
  have hcoord_fin : (∑' s : S, ∑ i : Fin d, term s i) < ∞ := by
    have hswap : (∑' s : S, ∑ i : Fin d, term s i) =
        ∑' i : Fin d, ∑' s : S, term s i := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun s : S => fun i : Fin d => term s i))
    rw [hswap]
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => hcoord i
  have hlarge_sum : (∑' s : S, P {ω | 1 < ‖ξ s.1 ω‖}) < ∞ := by
    simpa [S] using tsum_measure_one_lt_norm_lt_top (P := P) hD hξ hindep hlarge t
  have hle : (∑' s : S, unitTruncVariance (ξ s.1) P) ≤
      4 * (∑' s : S, ∑ i : Fin d, term s i) + 8 * (∑' s : S, P {ω | 1 < ‖ξ s.1 ω‖}) := by
    have h1 : (∑' s : S, unitTruncVariance (ξ s.1) P) ≤
        ∑' s : S, (4 * (∑ i : Fin d, term s i) + 8 * P {ω | 1 < ‖ξ s.1 ω‖}) := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      have hmul : unitTruncVariance (ξ s.1) P ≤ 2 * unitTruncVariance (ξ s.1) P := by
        calc unitTruncVariance (ξ s.1) P = 1 * unitTruncVariance (ξ s.1) P := (one_mul _).symm
          _ ≤ 2 * unitTruncVariance (ξ s.1) P := by
            gcongr
            norm_num
      refine hmul.trans ?_
      simpa [term, Q] using two_mul_unitTruncVariance_le_symmetrized (P := P) (hξ s.1)
    refine h1.trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  have hv_lt : (∑' s : S, unitTruncVariance (ξ s.1) P) < ∞ :=
    lt_of_le_of_lt hle (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) hcoord_fin,
        ENNReal.mul_lt_top (by norm_num) hlarge_sum⟩)
  have hsum := ENNReal.tsum_add (f := fun s : S => unitTruncVariance (ξ s.1) P)
    (g := fun s : S => P {ω | 1 < ‖ξ s.1 ω‖})
  rw [hsum]
  exact ENNReal.add_lt_top.2 ⟨hv_lt, hlarge_sum⟩

end Truncation

end Kallenberg.Internal.LevyProcesses
