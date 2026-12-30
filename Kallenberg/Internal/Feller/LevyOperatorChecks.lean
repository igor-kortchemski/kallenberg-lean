/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor

/-! # Auxiliary results: the operator of a Lévy triple

Lemmas for the proofs of the statements of `Kallenberg.Feller.Characteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology ENNReal NNReal ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {d : ℕ}

private lemma deriv_line_comp {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) :
    deriv (fun s : ℝ => f (x + s • y)) 0 = fderiv ℝ f x y := by
  have hline : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hf_deriv : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • y)) (x + (0 : ℝ) • y) :=
    (hf.differentiable (by norm_num) (x + (0 : ℝ) • y)).hasFDerivAt
  have hcomp := hf_deriv.comp_hasDerivAt 0 hline
  simpa [Function.comp_def] using hcomp.deriv

private lemma iteratedDeriv_two_line_comp {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • y)) t =
      iteratedFDeriv ℝ 2 f (x + t • y) (fun _ : Fin 2 => y) := by
  change iteratedDeriv 2 (f ∘ fun s : ℝ => x + s • y) t = _
  rw [iteratedDeriv_vcomp_two]
  · have hderiv : deriv (fun s : ℝ => x + s • y) t = y := by
      have h : HasDerivAt (fun s : ℝ => x + s • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x
      exact h.deriv
    have hiter : iteratedDeriv 2 (fun s : ℝ => x + s • y) t = 0 := by
      have h1 : deriv (fun s : ℝ => x + s • y) = fun _ => y := by
        funext s
        have h : HasDerivAt (fun r : ℝ => x + r • y) y s := by
          simpa using ((hasDerivAt_id s).smul_const y).const_add x
        exact h.deriv
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ]
      simp [h1]
    simp [hderiv, hiter]
  · exact hf.contDiffAt
  · fun_prop

/-- Used for the check `integrable_levyOperator`: a bound on the integrand of
`LevyTriple.levyOperator` at `x` by a multiple of `min (‖y‖ ^ 2) 1`, for `f` bounded and of class
`C²`. -/
theorem norm_levyIntegrand_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {C₀ C₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hC₀ : ∀ z, |f z| ≤ C₀)
    (hC₂ : ∀ z, ‖z - x‖ ≤ 1 → ‖iteratedFDeriv ℝ 2 f z‖ ≤ C₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y => fderiv ℝ f x y) y‖ ≤
      max (C₂ / 2) (2 * C₀) * min (‖y‖ ^ 2) 1 := by
  have hC₀0 : 0 ≤ C₀ := (abs_nonneg (f x)).trans (hC₀ x)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ x (by simp))
  by_cases hy : ‖y‖ ≤ 1
  · have hmem : y ∈ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
    rw [Set.indicator_of_mem hmem]
    have hmin : min (‖y‖ ^ 2) 1 = ‖y‖ ^ 2 := by
      rw [min_eq_left]
      exact pow_le_one₀ (norm_nonneg y) hy
    rw [hmin]
    let g : ℝ → ℝ := fun s => f (x + s • y)
    have hg : ContDiff ℝ 2 g := by
      dsimp [g]
      fun_prop
    have hgIcc : ContDiffOn ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) g (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      convert hg.contDiffOn using 1
      norm_num
    obtain ⟨t, ht, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := g) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 1) (by norm_num) hgIcc
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
    have ht0 : 0 < t := ht'.1
    have ht1 : t < 1 := ht'.2
    have hTaylor : taylorWithinEval g 1 (Set.uIcc (0 : ℝ) 1) 0 1 = g 0 + fderiv ℝ f x y := by
      have hucc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by simp
      rw [hucc, taylorWithinEval_succ, taylor_within_zero_eval]
      rw [show (0 : ℕ) + 1 = 1 by norm_num, iteratedDerivWithin_one]
      have hdiff : DifferentiableAt ℝ g 0 := hg.differentiable (by norm_num) 0
      rw [hdiff.derivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp))]
      have hd : deriv g 0 = fderiv ℝ f x y := by
        dsimp [g]
        exact deriv_line_comp hf
      rw [hd]
      norm_num
    rw [hTaylor] at hrem
    have hg1 : g 1 = f (x + y) := by simp [g]
    have hgder : iteratedDeriv 2 g t =
        iteratedFDeriv ℝ 2 f (x + t • y) (fun _ : Fin 2 => y) := by
      dsimp [g]
      exact iteratedDeriv_two_line_comp hf t
    have hrem' : f (x + y) - (f x + fderiv ℝ f x y) = iteratedDeriv 2 g t / 2 := by
      have hrem2 := hrem
      rw [show (1 + 1 : ℕ) = 2 by norm_num] at hrem2
      simpa [g, hg1, Nat.factorial] using hrem2
    have hnormrem : ‖f (x + y) - f x - fderiv ℝ f x y‖ =
        ‖iteratedDeriv 2 g t‖ / 2 := by
      have hsub : f (x + y) - f x - fderiv ℝ f x y =
          f (x + y) - (f x + fderiv ℝ f x y) := by ring
      rw [hsub, hrem', norm_div]
      norm_num
    have hzball : ‖x + t • y - x‖ ≤ 1 := by
      rw [show x + t • y - x = t • y by abel]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hty : t * ‖y‖ ≤ 1 := by
        have h1 : t * ‖y‖ ≤ t := by simpa using mul_le_mul_of_nonneg_left hy ht0.le
        exact h1.trans ht1.le
      exact hty
    have hM : ‖iteratedFDeriv ℝ 2 f (x + t • y) (fun _ : Fin 2 => y)‖ ≤ C₂ * ‖y‖ ^ 2 := by
      calc
        ‖iteratedFDeriv ℝ 2 f (x + t • y) (fun _ : Fin 2 => y)‖
            ≤ ‖iteratedFDeriv ℝ 2 f (x + t • y)‖ * ∏ _i : Fin 2, ‖y‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ C₂ * ∏ _i : Fin 2, ‖y‖ := by
          gcongr
          exact hC₂ _ hzball
        _ = C₂ * ‖y‖ ^ 2 := by simp
    have hM2 : ‖iteratedDeriv 2 g t‖ ≤ C₂ * ‖y‖ ^ 2 := by
      simpa [hgder] using hM
    rw [hnormrem]
    calc
      ‖iteratedDeriv 2 g t‖ / 2 ≤ (C₂ * ‖y‖ ^ 2) / 2 := by gcongr
      _ = (C₂ / 2) * ‖y‖ ^ 2 := by ring
      _ ≤ max (C₂ / 2) (2 * C₀) * ‖y‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hnot : y ∉ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
    rw [Set.indicator_of_notMem hnot, sub_zero]
    have hmin : min (‖y‖ ^ 2) 1 = 1 := by
      rw [min_eq_right]
      have h1 : 1 ≤ ‖y‖ := le_of_not_ge hy
      nlinarith [norm_nonneg y]
    rw [hmin, mul_one]
    calc
      ‖f (x + y) - f x‖ ≤ |f (x + y)| + |f x| := abs_sub _ _
      _ ≤ C₀ + C₀ := add_le_add (hC₀ _) (hC₀ _)
      _ = 2 * C₀ := by ring
      _ ≤ max (C₂ / 2) (2 * C₀) := le_max_right _ _

/-- Check of `LevyTriple.levyOperator`: the integrand is integrable against the Lévy measure
when `f` is bounded and of class `C²`, so the integral is not a junk value. -/
theorem integrable_levyOperator (T : LevyTriple d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hb : ∃ C, ∀ x, |f x| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y)
      T.levy := by
  obtain ⟨C₀, hC₀⟩ := hb
  have hcompact : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ 2 f z) :=
    hf.continuous_iteratedFDeriv'
  obtain ⟨C₂, hC₂⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  have hC₂' : ∀ z, ‖z - x‖ ≤ 1 → ‖iteratedFDeriv ℝ 2 f z‖ ≤ C₂ := by
    intro z hz
    exact hC₂ z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  let C : ℝ := max (C₂ / 2) (2 * C₀)
  have hInt : Integrable (fun y : EuclideanSpace ℝ (Fin d) => C * min (‖y‖ ^ 2) 1) T.levy :=
    (Kallenberg.Internal.InfinitelyDivisible.integrable_min_norm_sq_one T.isLevyMeasure).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) =>
        f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy := by
    have hD : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} :=
      measurableSet_le continuous_norm.measurable measurable_const
    have hcont1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) => f (x + y) - f x) :=
      (hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    have hind : Measurable
        (fun y : EuclideanSpace ℝ (Fin d) =>
          {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) :=
      (fderiv ℝ f x).measurable.indicator hD
    exact (hcont1.measurable.sub hind).aestronglyMeasurable
  refine Integrable.mono' hInt hmeas (ae_of_all _ fun y => ?_)
  exact norm_levyIntegrand_le hf hC₀ hC₂' y

/-- [kallenberg2021], after Theorem 17.10: if the Lévy measure is finite, the covariance vanishes
and the drift cancels the small-jump compensation, the operator is the jump generator of the
translated rate kernel `y ↦ x + y`. -/
theorem levyOperator_eq_jumpGenerator (T : LevyTriple d) [IsFiniteMeasure T.levy]
    (hcov : T.cov = 0) (hdrift : T.drift = ∫ y in {y | ‖y‖ ≤ 1}, y ∂T.levy)
    {α : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hα : ∀ x, α x = T.levy.map fun y ↦ x + y)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    T.levyOperator f x = α.jumpGenerator f x := by
  let D : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y‖ ≤ 1}
  let ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hfcont : Continuous (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa only [ZeroAtInftyContinuousMap.coe_toContinuousMap] using f.toContinuousMap.continuous
  have hD : MeasurableSet D :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hIntF : Integrable (fun y : EuclideanSpace ℝ (Fin d) => f (x + y) - f x) T.levy := by
    refine Integrable.of_bound ?_ (2 * ‖f‖) ?_
    · exact ((hfcont.comp (continuous_const.add continuous_id)).sub continuous_const).aestronglyMeasurable
    · filter_upwards with y
      calc
        ‖f (x + y) - f x‖ ≤ ‖f (x + y)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := by
          gcongr
          · simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
              f.toBCF.norm_coe_le_norm (x + y)
          · simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
              f.toBCF.norm_coe_le_norm x
        _ = 2 * ‖f‖ := by ring
  have hIntL : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => D.indicator (fun y => ℓ y) y) T.levy := by
    refine Integrable.of_bound ?_ ‖ℓ‖ ?_
    · exact (ℓ.continuous.measurable.indicator hD).aestronglyMeasurable
    · filter_upwards with y
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy]
        exact (ℓ.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg ℓ) hy)
      · rw [Set.indicator_of_notMem hy]
        simp
  have hIntOnId : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => y) D T.levy := by
    refine IntegrableOn.of_bound (measure_lt_top (μ := T.levy) (s := D)) ?_ 1 ?_
    · exact continuous_id.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hD] with y hy
      exact hy
  have hIntL_eq : ∫ y, D.indicator (fun y => ℓ y) y ∂T.levy = ℓ T.drift := by
    rw [integral_indicator hD]
    have hcomp := ℓ.integral_comp_comm hIntOnId
    rw [hcomp, ← hdrift]
  have hIntegral :
      ∫ y, (f (x + y) - f x - D.indicator (fun y => ℓ y) y) ∂T.levy =
        ∫ y, (f (x + y) - f x) ∂T.levy - ℓ T.drift := by
    rw [integral_sub hIntF hIntL, hIntL_eq]
  have hOp : T.levyOperator f x = ∫ y, (f (x + y) - f x) ∂T.levy := by
    have hcovsum :
        (1 / 2 * ∑ i, ∑ j, T.cov i j *
          iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin d) → ℝ) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) = 0 := by
      simp [hcov]
    unfold LevyTriple.levyOperator
    rw [hcovsum, zero_add]
    change ℓ T.drift + ∫ y, (f (x + y) - f x - D.indicator (fun y => ℓ y) y) ∂T.levy =
      ∫ y, (f (x + y) - f x) ∂T.levy
    rw [hIntegral]
    ring
  have hRHS : α.jumpGenerator f x = ∫ y, (f (x + y) - f x) ∂T.levy := by
    unfold Kernel.jumpGenerator
    rw [hα x]
    have hmap : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) => x + y) T.levy :=
      (continuous_const.add continuous_id).measurable.aemeasurable
    have hfm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) => f z - f x)
        (T.levy.map fun y : EuclideanSpace ℝ (Fin d) => x + y) :=
      (hfcont.sub continuous_const).aestronglyMeasurable
    rw [integral_map hmap hfm]
  rw [hOp, hRHS]

end Kallenberg.Internal.Feller
