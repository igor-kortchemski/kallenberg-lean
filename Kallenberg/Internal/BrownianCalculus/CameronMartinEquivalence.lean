/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.CameronMartinDensity
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Piecewise

/-! # Auxiliary results: a shift preserves the null sets iff it has a square integrable density

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.CameronMartin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.BrownianCalculus

/-- The intersection of two initial half-open intervals. -/
private lemma Ioc_zero_inter (s r : ℝ≥0) :
    Set.Ioc 0 s ∩ Set.Ioc 0 r = Set.Ioc 0 (min s r) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
  tauto

/-- Formal finite combinations of vector-valued cumulative indicators. -/
private abbrev StepFamily (d : ℕ) := (ℝ≥0 × EuclideanSpace ℝ (Fin d)) →₀ ℝ

/-- The cumulative indicators as elements of `L²` on a finite time horizon. -/
private noncomputable def stepLpBasis {d : ℕ} (n : ℝ≥0) (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n)) :=
  indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) p.1) 2 measurableSet_Ioc (by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_comm, Ioc_zero_inter,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0]
    exact ENNReal.coe_ne_top) p.2

/-- Evaluate a formal combination of cumulative indicators in `L²`. -/
private noncomputable def stepLp {d : ℕ} (n : ℝ≥0) :
    StepFamily d →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 n)) :=
  Finsupp.linearCombination ℝ (stepLpBasis n)

/-- The Brownian increment paired with one cumulative indicator. -/
private noncomputable def brownianStepBasis {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (_hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0)
    (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
  fun x ↦ inner ℝ p.2 (x.1 (min p.1 n))

/-- The deterministic path increment paired with one cumulative indicator. -/
private noncomputable def pathStepBasis {d : ℕ}
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (n : ℝ≥0)
    (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ p.2 (h.1 (min p.1 n))

/-- The Brownian random variable associated with a formal step function. -/
private noncomputable def brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) :
    StepFamily d →ₗ[ℝ] (ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ) :=
  Finsupp.linearCombination ℝ (brownianStepBasis hB n)

/-- The deterministic pairing associated with a formal step function. -/
private noncomputable def pathStep {d : ℕ}
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (n : ℝ≥0) : StepFamily d →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (pathStepBasis h n)

/-- The canonical vector Brownian motion is a Gaussian process. -/
private lemma isGaussianProcess_eval {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) :
    IsGaussianProcess ContinuousPath.eval P₀ := by
  refine Kallenberg.Internal.Brownian.isGaussianProcess_of_hasIndepIncrements
    (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe) ?_
    (.of_forall fun x ↦ x.2) (Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB)
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with x hx
  exact PiLp.ext fun i ↦ hx i

/-- Every elementary Brownian pairing is Gaussian. -/
private lemma hasGaussianLaw_brownianStepBasis {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0)
    (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    HasGaussianLaw (brownianStepBasis hB n p) P₀ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ p.2
  have hG := (isGaussianProcess_eval hB).comp_left (fun _ : ℝ≥0 ↦ L)
  have hGe : HasGaussianLaw (fun x ↦ L (ContinuousPath.eval (min p.1 n) x)) P₀ :=
    hG.hasGaussianLaw_eval (min p.1 n)
  exact hGe.congr (.of_forall fun x ↦ rfl)

/-- The Brownian random variable of a formal step function is Gaussian. -/
private lemma hasGaussianLaw_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : StepFamily d) :
    HasGaussianLaw (brownianStep hB n w) P₀ := by
  classical
  have hGB : IsGaussianProcess (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      brownianStepBasis hB n p) P₀ := by
    refine (isGaussianProcess_eval hB).of_isGaussianProcess fun p ↦
      ⟨{min p.1 n}, (innerSL ℝ p.2).comp (ContinuousLinearMap.proj ⟨min p.1 n, by simp⟩),
        fun x ↦ rfl⟩
  have hG : IsGaussianProcess (fun _ : Unit ↦ brownianStep hB n w) P₀ := by
    refine hGB.of_isGaussianProcess fun _ ↦
      ⟨w.support, ∑ p : w.support, w p.1 • ContinuousLinearMap.proj p, fun x ↦ ?_⟩
    simp only [brownianStep, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply]
    exact (Finset.sum_attach w.support
      (fun p ↦ w p * brownianStepBasis hB n p x)).symm
  exact hG.hasGaussianLaw_eval ()

/-- The mean of an elementary Brownian pairing is zero. -/
private lemma integral_brownianStepBasis {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0)
    (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    ∫ x, brownianStepBasis hB n p x ∂P₀ = 0 := by
  have hL (i : Fin d) : Integrable (fun x ↦ x.1 (min p.1 n) i) P₀ :=
    (hB.isBrownianReal i).integrable_eval (min p.1 n)
  simp only [brownianStepBasis, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hL i).mul_const (p.2 i)]
  apply Finset.sum_eq_zero
  intro i hi
  rw [integral_mul_const]
  have hzero : ∫ x, x.1 (min p.1 n) i ∂P₀ = 0 := (hB.isBrownianReal i).integral_eval _
  rw [hzero, zero_mul]

/-- The mean of the Brownian random variable of a formal step function is zero. -/
private lemma integral_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : StepFamily d) :
    ∫ x, brownianStep hB n w x ∂P₀ = 0 := by
  classical
  simp only [brownianStep, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum w.support fun p _ ↦
    ((hasGaussianLaw_brownianStepBasis hB n p).integrable).const_mul (w p)]
  apply Finset.sum_eq_zero
  intro p hp
  rw [integral_const_mul, integral_brownianStepBasis hB n p, mul_zero]

/-- Covariance of two inner products of vector Brownian motion. -/
private lemma covariance_inner_eval {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (s r : ℝ≥0)
    (a b : EuclideanSpace ℝ (Fin d)) :
    cov[fun x ↦ inner ℝ a (x.1 s), fun x ↦ inner ℝ b (x.1 r); P₀] =
      ((min s r : ℝ≥0) : ℝ) * inner ℝ a b := by
  have hL (i : Fin d) (t : ℝ≥0) : MemLp (fun x ↦ x.1 t i) 2 P₀ :=
    ((hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [real_inner_comm b a]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [covariance_fun_sum_fun_sum' (fun i _ ↦ (hL i s).mul_const (a i))
    (fun j _ ↦ (hL j r).mul_const (b j))]
  simp_rw [covariance_mul_const_left, covariance_mul_const_right]
  have hc (i j : Fin d) : cov[fun x ↦ x.1 s i, fun x ↦ x.1 r j; P₀] =
      if i = j then min (s : ℝ) r else 0 :=
    Kallenberg.Internal.Brownian.covariance_coord_of_isBrownianVec hB s r i j
  simp_rw [hc]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

/-- Covariance of two elementary Brownian pairings. -/
private lemma covariance_brownianStepBasis {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0)
    (p q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    cov[brownianStepBasis hB n p, brownianStepBasis hB n q; P₀] =
      ((min (min p.1 n) (min q.1 n) : ℝ≥0) : ℝ) * inner ℝ p.2 q.2 := by
  exact covariance_inner_eval hB (min p.1 n) (min q.1 n) p.2 q.2

/-- The `L²` inner product of two cumulative indicators on a finite horizon. -/
private lemma inner_stepLpBasis {d : ℕ} (n : ℝ≥0)
    (p q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    inner ℝ (stepLpBasis n p) (stepLpBasis n q) =
      ((min (min p.1 n) (min q.1 n) : ℝ≥0) : ℝ) * inner ℝ p.2 q.2 := by
  simp only [stepLpBasis, L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul]
  congr 1
  rw [measureReal_def, Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc),
    Ioc_zero_inter, Ioc_zero_inter, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0]
  simp only [ENNReal.coe_zero, tsub_zero, ENNReal.coe_toReal]
  congr 1
  simpa using min_min_min_comm p.1 q.1 n n

/-- The Brownian pairing of a formal step function has the `L²` norm as its variance. -/
private lemma variance_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : StepFamily d) :
    Var[brownianStep hB n w; P₀] = ‖stepLp n w‖ ^ 2 := by
  classical
  have hmem (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
      MemLp (brownianStepBasis hB n p) 2 P₀ :=
    (hasGaussianLaw_brownianStepBasis hB n p).memLp_two
  rw [← real_inner_self_eq_norm_sq (stepLp n w)]
  simp only [brownianStep, stepLp, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [variance_sum' (fun p _ ↦ (hmem p).const_smul (w p))]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    covariance_smul_left, covariance_smul_right,
    covariance_brownianStepBasis, inner_stepLpBasis]
  simp [min_comm, real_inner_comm, mul_comm, mul_left_comm]

/-- Every elementary Brownian pairing is measurable for the raw filtration at its horizon. -/
private lemma measurable_brownianStepBasis {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0)
    (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Measurable[Filtration.pathInduced Continuous n] (brownianStepBasis hB n p) := by
  have hEval : Measurable[Filtration.pathInduced Continuous n]
      (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 (min p.1 n)) :=
    measurable_iff_comap_le.2 (le_iSup₂_of_le
      (f := fun (j : ℝ≥0) (_ : j ≤ n) ↦ MeasurableSpace.comap
        (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 j) _)
      (min p.1 n) (min_le_right _ _) le_rfl)
  exact (innerSL ℝ p.2).measurable.comp hEval

/-- The Brownian pairing of a formal step function is measurable for the raw filtration. -/
private lemma measurable_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : StepFamily d) :
    Measurable[Filtration.pathInduced Continuous n] (brownianStep hB n w) := by
  classical
  simp only [brownianStep, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [show (∑ p ∈ w.support, w p • brownianStepBasis hB n p) =
    (fun x ↦ ∑ p ∈ w.support, (w p • brownianStepBasis hB n p) x) by
      funext x
      simp]
  exact (Finset.stronglyMeasurable_fun_sum w.support fun p _ ↦
    ((measurable_brownianStepBasis hB n p).const_smul (w p)).stronglyMeasurable).measurable

/-- Translation adds the deterministic pairing to a Brownian pairing. -/
private lemma brownianStep_translate {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (n : ℝ≥0) (w : StepFamily d)
    (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    brownianStep hB n w (ContinuousPath.translate h x) =
      brownianStep hB n w x + pathStep h n w := by
  classical
  simp only [brownianStep, pathStep, brownianStepBasis, pathStepBasis,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ContinuousPath.translate, inner_add_right, mul_add, Finset.sum_add_distrib]

/-- The squared `L²` norm of the Brownian pairing is the deterministic step-function energy. -/
private lemma sq_norm_toLp_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : StepFamily d)
    (hm : MemLp (brownianStep hB n w) 2 P₀) :
    ‖hm.toLp (brownianStep hB n w)‖ ^ 2 = ‖stepLp n w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [L2.inner_def]
  have hc : (fun x ↦ inner ℝ (hm.toLp (brownianStep hB n w) x)
      (hm.toLp (brownianStep hB n w) x)) =ᵐ[P₀] fun x ↦ brownianStep hB n w x ^ 2 := by
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    simp [Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hc,
    ← variance_of_integral_eq_zero (hasGaussianLaw_brownianStep hB n w).aemeasurable
      (integral_brownianStep hB n w),
    variance_brownianStep]

/-- A sequence of Brownian pairings tends to zero almost surely along a subsequence if the
corresponding deterministic `L²` norms tend to zero. -/
private lemma exists_subseq_tendsto_brownianStep {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) (n : ℝ≥0) (w : ℕ → StepFamily d)
    (hw : Tendsto (fun k ↦ ‖stepLp n (w k)‖) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂P₀,
      Tendsto (fun i ↦ brownianStep hB n (w (ns i)) x) atTop (𝓝 0) := by
  let hm (k : ℕ) : MemLp (brownianStep hB n (w k)) 2 P₀ :=
    (hasGaussianLaw_brownianStep hB n (w k)).memLp_two
  let f (k : ℕ) : Lp ℝ 2 P₀ := (hm k).toLp (brownianStep hB n (w k))
  have hsq : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0) := by
    simpa only [f, sq_norm_toLp_brownianStep, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hw.pow 2
  have hnorm : Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  have hf : Tendsto f atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  obtain ⟨ns, hns, hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 fun i ↦ (hm (ns i)).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 P₀] with x hx hxmem hzero
  simpa only [f, hxmem, hzero, Pi.zero_apply] using hx

/-- Null-set equivalence for a translated Brownian law bounds the deterministic path pairing by
the deterministic `L²` norm on every finite horizon. -/
private lemma exists_pathStep_bound {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d)))
    (hnull : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))),
      MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) (n : ℝ≥0) :
    ∃ K : ℝ, ∀ w : StepFamily d, |pathStep h n w| ≤ K * ‖stepLp n w‖ := by
  by_contra hno
  push Not at hno
  choose w hw using fun k ↦ hno ((2 : ℝ) ^ (k + 1))
  have habs (k : ℕ) : 0 < |pathStep h n (w k)| :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt (hw k)
  have hne (k : ℕ) : pathStep h n (w k) ≠ 0 := abs_pos.mp (habs k)
  let c (k : ℕ) := (pathStep h n (w k))⁻¹
  let v (k : ℕ) : StepFamily d := c k • w k
  have hvpath (k : ℕ) : pathStep h n (v k) = 1 := by
    simp [v, c, hne k]
  have hvnorm (k : ℕ) : ‖stepLp n (v k)‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    have hnormv : ‖stepLp n (v k)‖ =
        ‖stepLp n (w k)‖ / |pathStep h n (w k)| := by
      simp only [v, map_smul, norm_smul, Real.norm_eq_abs, c, abs_inv]
      rw [div_eq_inv_mul, mul_comm]
    rw [hnormv, div_lt_iff₀ (habs k)]
    have hC : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    calc
      ‖stepLp n (w k)‖ < ((2 : ℝ) ^ (k + 1))⁻¹ * |pathStep h n (w k)| := by
        rw [← div_eq_inv_mul, lt_div_iff₀ hC]
        nlinarith [hw k]
      _ = (1 / 2 : ℝ) ^ (k + 1) * |pathStep h n (w k)| := by
        simp [one_div, inv_pow]
  have hgeo : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    summable_geometric_two.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hvzero : Tendsto (fun k ↦ ‖stepLp n (v k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun _ ↦ norm_nonneg _) (fun k ↦ (hvnorm k).le)
  obtain ⟨ns, hns, hconv⟩ := exists_subseq_tendsto_brownianStep hB n v hvzero
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {x | Tendsto (fun i ↦ brownianStep hB n (v (ns i)) x) atTop (𝓝 0)}
  have hAm : MeasurableSet[Filtration.pathInduced Continuous n] A := by
    let _ :
        MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
      Filtration.pathInduced Continuous n
    exact measurableSet_tendsto_fun
      (fun i ↦ measurable_brownianStep hB n (v (ns i))) measurable_const
  have hPA : P₀ A = 1 := by
    rw [← measure_univ (μ := P₀)]
    apply measure_of_measure_compl_eq_zero
    exact ae_iff.mp hconv
  have hpre : P₀ (ContinuousPath.translate h ⁻¹' A) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hconv] with x hx
    intro hxA
    have hxs : Tendsto (fun i ↦ brownianStep hB n (v (ns i))
        (ContinuousPath.translate h x)) atTop (𝓝 0) := hxA
    have heq : (fun i ↦ brownianStep hB n (v (ns i)) (ContinuousPath.translate h x)) =
        (fun i ↦ brownianStep hB n (v (ns i)) x + 1) := by
      funext i
      rw [brownianStep_translate, hvpath]
    rw [heq] at hxs
    have hc := hxs.sub hx
    have hc0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      convert hc using 1 <;> simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc0)
  have hT : Measurable (ContinuousPath.translate h) :=
    (measurable_translate_and_isBrownianVec h).1
  have hmap : P₀.map (ContinuousPath.translate h) A = 0 := by
    rw [Measure.map_apply hT ((Filtration.pathInduced Continuous).le n A hAm)]
    exact hpre
  have hz : P₀ A = 0 := (hnull n A hAm).mp hmap
  rw [hPA] at hz
  exact one_ne_zero hz

/-- Riesz representation of the path pairing on the closed span of cumulative indicators. -/
private lemma exists_stepLp_inner {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d)))
    (hnull : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))),
      MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) (n : ℝ≥0) :
    ∃ F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n)),
      ∀ w : StepFamily d, inner ℝ F (stepLp n w) = pathStep h n w := by
  obtain ⟨K, hK⟩ := exists_pathStep_bound hB h hnull n
  let R : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 n))) := LinearMap.range (stepLp n)
  let e : StepFamily d →ₗ[ℝ] R := (stepLp n).rangeRestrict
  obtain ⟨g, hg⟩ := e.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict (stepLp n))
  let ℓ : R →ₗ[ℝ] ℝ := (pathStep h n).comp g
  have heval (x : R) : stepLp n (g x) = x.1 := by
    have hx := LinearMap.congr_fun hg x
    simpa [e] using congrArg Subtype.val hx
  have hℓK (x : R) : ‖ℓ x‖ ≤ K * ‖x‖ := by
    have hb := hK (g x)
    rw [heval x] at hb
    change ‖ℓ x‖ ≤ K * ‖(x : Lp (EuclideanSpace ℝ (Fin d)) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 n)))‖
    simpa only [ℓ, LinearMap.comp_apply, Real.norm_eq_abs] using hb
  have hℓrange (w : StepFamily d) :
      ℓ ⟨stepLp n w, LinearMap.mem_range_self (stepLp n) w⟩ = pathStep h n w := by
    let x : R := ⟨stepLp n w, LinearMap.mem_range_self (stepLp n) w⟩
    have he : stepLp n (g x) = stepLp n w := heval x
    have hb := hK (g x - w)
    have hn : ‖stepLp n (g x - w)‖ = 0 := by
      rw [map_sub, he, sub_self, norm_zero]
    have hz : pathStep h n (g x - w) = 0 := by
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg _)
      simpa only [hn, mul_zero] using hb
    change pathStep h n (g x) = pathStep h n w
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  let L : R →L[ℝ] ℝ := ℓ.mkContinuousOfExistsBound ⟨K, hℓK⟩
  let ι : R →ₗ[ℝ] R.topologicalClosure := Submodule.inclusion R.le_topologicalClosure
  have hι : DenseRange ι := by
    have hsub : (SetLike.coe R) ⊆ (SetLike.coe R.topologicalClosure) := by
      intro x hx
      exact R.le_topologicalClosure hx
    have hset : DenseRange (Set.inclusion hsub) := by
      rw [denseRange_inclusion_iff, Submodule.topologicalClosure_coe]
    exact hset
  have hnorm : ∃ C : ℝ, ∀ x : R, ‖L.toLinearMap x‖ ≤ C * ‖ι x‖ := by
    refine ⟨K, fun x ↦ ?_⟩
    exact hℓK x
  let LC : R.topologicalClosure →L[ℝ] ℝ := L.toLinearMap.extendOfNorm ι
  let _ : CompleteSpace R.topologicalClosure :=
    R.isClosed_topologicalClosure.completeSpace_coe
  let F : R.topologicalClosure := (InnerProductSpace.toDual ℝ R.topologicalClosure).symm LC
  refine ⟨F.1, fun w ↦ ?_⟩
  change inner ℝ F (ι ⟨stepLp n w, LinearMap.mem_range_self (stepLp n) w⟩) = pathStep h n w
  rw [InnerProductSpace.toDual_symm_apply]
  change LC (ι ⟨stepLp n w, LinearMap.mem_range_self (stepLp n) w⟩) = pathStep h n w
  rw [LinearMap.extendOfNorm_eq hι hnorm]
  change L ⟨stepLp n w, LinearMap.mem_range_self (stepLp n) w⟩ = pathStep h n w
  rw [LinearMap.mkContinuousOfExistsBound_apply]
  exact hℓrange w

/-- Stop a continuous path at a deterministic time. -/
private noncomputable def stopPath {d : ℕ}
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (n : ℝ≥0) :
    ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ h.1 (min t n), h.2.comp (continuous_id.min continuous_const)⟩

/-- A measurable representative of a finite-horizon `L²` element, extended by zero. -/
private noncomputable def horizonDensity {d : ℕ} {n : ℝ≥0}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n))) :
    ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
  (Set.Ioc 0 n).indicator ((Lp.aestronglyMeasurable F).aemeasurable.mk F)

/-- The horizon density is measurable. -/
private lemma measurable_horizonDensity {d : ℕ} {n : ℝ≥0}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n))) :
    Measurable (horizonDensity F) :=
  (Lp.aestronglyMeasurable F).aemeasurable.measurable_mk.indicator measurableSet_Ioc

/-- A finite-horizon `L²` element agrees with its horizon density almost everywhere. -/
private lemma horizonDensity_ae {d : ℕ} {n : ℝ≥0}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n))) :
    F =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 n)] horizonDensity F := by
  filter_upwards [(Lp.aestronglyMeasurable F).aemeasurable.ae_eq_mk,
    ae_restrict_mem measurableSet_Ioc] with x hx hxn
  rw [horizonDensity, Set.indicator_of_mem hxn]
  exact hx

/-- Integrals of the horizon density up to a time inside its horizon agree with the original
`L²` element. -/
private lemma integral_horizonDensity {d : ℕ} {n : ℝ≥0}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n)))
    {s : ℝ≥0} (hs : s ≤ n) :
    ∫ x in Set.Ioc 0 s, horizonDensity F x ∂lebesgueNNReal =
      ∫ x in Set.Ioc 0 s, F x ∂lebesgueNNReal.restrict (Set.Ioc 0 n) := by
  have hre : lebesgueNNReal.restrict (Set.Ioc 0 s) =
      (lebesgueNNReal.restrict (Set.Ioc 0 n)).restrict (Set.Ioc 0 s) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs)]
  rw [hre]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (horizonDensity_ae F)] with x hx
  exact hx.symm

/-- The squared horizon density has finite integral on every bounded initial interval. -/
private lemma horizonDensity_lintegral_lt_top {d : ℕ} {n : ℝ≥0}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n))) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖horizonDensity F s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have hFi : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 n) < ∞ := by
    have hi := MemLp.integrable_enorm_pow (Lp.memLp F) (p := 2) (by norm_num)
    exact hasFiniteIntegral_iff_enorm.mp hi.2
  have hG : ∫⁻ x, ‖horizonDensity F x‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 n) < ∞ := by
    calc
      (∫⁻ x, ‖horizonDensity F x‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 n)) =
          ∫⁻ x, ‖F x‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 n) :=
        lintegral_congr_ae ((horizonDensity_ae F).mono fun x hx ↦ by simp only [hx])
      _ < ∞ := hFi
  have hs : Function.support (fun x ↦ ‖horizonDensity F x‖ₑ ^ 2) ⊆ Set.Ioc 0 n := by
    intro x hx
    by_contra hxn
    apply hx
    simp [horizonDensity, Set.indicator_of_notMem hxn]
  calc
    (∫⁻ s in Set.Ioc 0 t, ‖horizonDensity F s‖ₑ ^ 2 ∂lebesgueNNReal) =
        ∫⁻ x in Set.Ioc 0 n, ‖horizonDensity F x‖ₑ ^ 2
          ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
      (setLIntegral_eq_of_support_subset hs).symm
    _ = ∫⁻ x in Set.Ioc 0 t ∩ Set.Ioc 0 n, ‖horizonDensity F x‖ₑ ^ 2
          ∂lebesgueNNReal := by
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]
    _ = ∫⁻ x in Set.Ioc 0 t, ‖horizonDensity F x‖ₑ ^ 2
          ∂lebesgueNNReal.restrict (Set.Ioc 0 n) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]
    _ ≤ ∫⁻ x, ‖horizonDensity F x‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 n) :=
      setLIntegral_le_lintegral _ _
    _ < ∞ := hG

/-- Singleton cumulative indicators give the primitive of the Riesz representative. -/
private lemma inner_integral_horizonDensity {d : ℕ} {n : ℝ≥0}
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n)))
    (hF : ∀ w : StepFamily d, inner ℝ F (stepLp n w) = pathStep h n w)
    (a : EuclideanSpace ℝ (Fin d)) {s : ℝ≥0} (hs : s ≤ n) :
    inner ℝ a (h.1 s) = inner ℝ a (∫ x in Set.Ioc 0 s, horizonDensity F x ∂lebesgueNNReal) := by
  have hw := hF (Finsupp.single (s, a) 1)
  simp only [stepLp, pathStep, Finsupp.linearCombination_single, one_smul] at hw
  rw [integral_horizonDensity F hs]
  calc
    inner ℝ a (h.1 s) = pathStepBasis h n (s, a) := by simp [pathStepBasis, min_eq_left hs]
    _ = inner ℝ F (stepLpBasis n (s, a)) := hw.symm
    _ = inner ℝ (stepLpBasis n (s, a)) F := real_inner_comm _ _
    _ = inner ℝ a (∫ x in Set.Ioc 0 s, F x ∂lebesgueNNReal.restrict (Set.Ioc 0 n)) := by
      simp only [stepLpBasis, L2.inner_indicatorConstLp_eq_inner_setIntegral]

/-- The Riesz representative is a Cameron–Martin density of the stopped path. -/
private lemma isCameronMartinDensity_horizon {d : ℕ} {n : ℝ≥0}
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (lebesgueNNReal.restrict (Set.Ioc 0 n)))
    (hF : ∀ w : StepFamily d, inner ℝ F (stepLp n w) = pathStep h n w) :
    IsCameronMartinDensity (horizonDensity F) (stopPath h n).1 := by
  refine ⟨measurable_horizonDensity F, horizonDensity_lintegral_lt_top F, fun t ↦ ?_⟩
  have hmain {s : ℝ≥0} (hs : s ≤ n) :
      (stopPath h n).1 s = ∫ x in Set.Ioc 0 s, horizonDensity F x ∂lebesgueNNReal := by
    apply ext_inner_left ℝ
    intro a
    simpa only [stopPath, min_eq_left hs] using inner_integral_horizonDensity F hF a hs
  by_cases ht : t ≤ n
  · exact hmain ht
  · have hnt : n ≤ t := le_of_not_ge ht
    calc
      (stopPath h n).1 t = h.1 n := by simp [stopPath, min_eq_right hnt]
      _ = ∫ x in Set.Ioc 0 n, horizonDensity F x ∂lebesgueNNReal := by simpa only [stopPath, min_self] using hmain le_rfl
      _ = ∫ x in Set.Ioc 0 t, horizonDensity F x ∂lebesgueNNReal := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right hnt)
        intro x hx
        simp [horizonDensity, Set.indicator_of_notMem hx.2]

/-- Every finite-horizon stopped path has a Cameron–Martin density if translation preserves all
raw-filtration null sets. -/
private lemma exists_isCameronMartinDensity_stopPath {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d)))
    (hnull : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))),
      MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) (n : ℝ≥0) :
    ∃ f : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity f (stopPath h n).1 := by
  obtain ⟨F, hF⟩ := exists_stepLp_inner hB h hnull n
  exact ⟨horizonDensity F, isCameronMartinDensity_horizon F hF⟩

/-- Restricting a density to a shorter horizon gives a density of the shorter stopped path. -/
private lemma isCameronMartinDensity_indicator_stopPath {d : ℕ} {m N : ℝ≥0}
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hMN : m ≤ N) (hf : IsCameronMartinDensity f (stopPath h N).1) :
    IsCameronMartinDensity ((Set.Ioc 0 m).indicator f) (stopPath h m).1 := by
  refine ⟨hf.measurable.indicator measurableSet_Ioc, fun t ↦ ?_, fun t ↦ ?_⟩
  · calc
      (∫⁻ s in Set.Ioc 0 t, ‖(Set.Ioc 0 m).indicator f s‖ₑ ^ 2 ∂lebesgueNNReal) =
          ∫⁻ s in Set.Ioc 0 t, (Set.Ioc 0 m).indicator (fun x ↦ ‖f x‖ₑ ^ 2) s
            ∂lebesgueNNReal := by
        congr with x
        by_cases hx : x ∈ Set.Ioc 0 m <;> simp [hx]
      _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Set.Ioc 0 m <;> simp [hx]
      _ < ∞ := hf.lintegral_lt_top t
  · by_cases ht : t ≤ m
    · calc
        (stopPath h m).1 t = (stopPath h N).1 t := by simp [stopPath, min_eq_left ht, min_eq_left (ht.trans hMN)]
        _ = ∫ x in Set.Ioc 0 t, f x ∂lebesgueNNReal := hf.eq_integral t
        _ = ∫ x in Set.Ioc 0 t, (Set.Ioc 0 m).indicator f x ∂lebesgueNNReal := by
          symm
          apply setIntegral_congr_ae measurableSet_Ioc
          filter_upwards with x
          intro hx
          exact Set.indicator_of_mem (show x ∈ Set.Ioc (0 : ℝ≥0) m from ⟨hx.1, le_trans hx.2 ht⟩) f
    · have hmt : m ≤ t := le_of_not_ge ht
      calc
        (stopPath h m).1 t = (stopPath h N).1 m := by
          simp [stopPath, min_eq_right hmt, min_eq_left hMN]
        _ = ∫ x in Set.Ioc 0 m, f x ∂lebesgueNNReal := hf.eq_integral m
        _ = ∫ x in Set.Ioc 0 t, (Set.Ioc 0 m).indicator f x ∂lebesgueNNReal := by
          symm
          have hEq : (∫ x in Set.Ioc 0 t, (Set.Ioc 0 m).indicator f x ∂lebesgueNNReal) =
              ∫ x in Set.Ioc 0 m, (Set.Ioc 0 m).indicator f x ∂lebesgueNNReal := by
            apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
              (Set.Ioc_subset_Ioc_right hmt)
            intro x hx
            simp [Set.indicator_of_notMem hx.2]
          rw [hEq]
          apply setIntegral_congr_ae measurableSet_Ioc
          filter_upwards with x
          intro hx
          exact Set.indicator_of_mem hx f

/-- Densities of stopped paths agree almost everywhere on their common horizon. -/
private lemma ae_eq_of_isCameronMartinDensity_stopPath_of_le {d : ℕ} {m N : ℝ≥0}
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))} {f g : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hMN : m ≤ N) (hf : IsCameronMartinDensity f (stopPath h m).1)
    (hg : IsCameronMartinDensity g (stopPath h N).1) :
    f =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 m)] g := by
  have hg' := isCameronMartinDensity_indicator_stopPath hMN hg
  have hu := (continuous_and_ae_eq_of_isCameronMartinDensity hf).2.2.2 _ hg'
  filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_Ioc] with x hx hxm
  rw [Set.indicator_of_mem hxm] at hx
  exact hx

/-- The unit interval between consecutive natural times. -/
private def natInterval (k : ℕ) : Set ℝ≥0 := Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)

/-- Consecutive natural intervals up to `N` cover the initial horizon `(0, N]`. -/
private lemma biUnion_natInterval_range (N : ℕ) :
    (⋃ k ∈ Finset.range N, natInterval k) = Set.Ioc 0 (N : ℝ≥0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, Set.union_comm]
      exact Set.Ioc_union_Ioc_eq_Ioc zero_le (by exact_mod_cast Nat.le_succ N)

/-- Null-set equivalence supplies a Cameron–Martin density on the whole half-line. -/
private lemma exists_isCameronMartinDensity_of_null {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d)))
    (hnull : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))),
      MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) :
    ∃ f : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity f h.1 := by
  choose f hf using fun n : ℕ ↦ exists_isCameronMartinDensity_stopPath hB h hnull (n : ℝ≥0)
  have hpair : Pairwise fun i j ↦
      Set.EqOn (f (i + 1)) (f (j + 1)) (natInterval i ∩ natInterval j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · intro x hx
      exfalso
      have hcast : ((i + 1 : ℕ) : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hij'
      exact (not_lt_of_ge (hx.1.2.trans hcast)) hx.2.1
    · intro x hx
      exfalso
      have hcast : ((j + 1 : ℕ) : ℝ≥0) ≤ (i : ℝ≥0) := by exact_mod_cast hij'
      exact (not_lt_of_ge (hx.2.2.trans hcast)) hx.1.1
  obtain ⟨g, hgm, hg⟩ := exists_measurable_piecewise natInterval
    (fun _ ↦ measurableSet_Ioc) (fun n ↦ f (n + 1)) (fun n ↦ (hf (n + 1)).measurable) hpair
  have hcompat (N : ℕ) : g =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 (N : ℝ≥0))] f N := by
    rw [← biUnion_natInterval_range N]
    apply (ae_eq_restrict_biUnion_finset_iff natInterval (Finset.range N) g (f N)).2
    intro k hk
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hcons := ae_eq_of_isCameronMartinDensity_stopPath_of_le
      (m := ((k + 1 : ℕ) : ℝ≥0)) (N := (N : ℝ≥0)) (by exact_mod_cast hkN) (hf (k + 1)) (hf N)
    have hsub : natInterval k ⊆ Set.Ioc 0 ((k + 1 : ℕ) : ℝ≥0) := by
      intro x hx
      exact ⟨zero_le.trans_lt hx.1, hx.2⟩
    have hcons' := ae_restrict_of_ae_restrict_of_subset hsub hcons
    filter_upwards [hcons', ae_restrict_mem measurableSet_Ioc] with x hx hxI
    exact (hg k hxI).trans hx
  refine ⟨g, hgm, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    have hre : lebesgueNNReal.restrict (Set.Ioc 0 t) =
        (lebesgueNNReal.restrict (Set.Ioc 0 (N : ℝ≥0))).restrict (Set.Ioc 0 t) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hN)]
    rw [hre]
    calc
      (∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 (N : ℝ≥0))) =
          ∫⁻ s in Set.Ioc 0 t, ‖f N s‖ₑ ^ 2 ∂lebesgueNNReal.restrict (Set.Ioc 0 (N : ℝ≥0)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (hcompat N)] with x hx
        simp only [hx]
      _ < ∞ := by
        rw [← hre]
        exact (hf N).lintegral_lt_top t
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    have hre : lebesgueNNReal.restrict (Set.Ioc 0 t) =
        (lebesgueNNReal.restrict (Set.Ioc 0 (N : ℝ≥0))).restrict (Set.Ioc 0 t) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hN)]
    calc
      h.1 t = (stopPath h (N : ℝ≥0)).1 t := by simp [stopPath, min_eq_left hN]
      _ = ∫ x in Set.Ioc 0 t, f N x ∂lebesgueNNReal := (hf N).eq_integral t
      _ = ∫ x in Set.Ioc 0 t, g x ∂lebesgueNNReal := by
        rw [hre]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hcompat N)] with x hx
        exact hx.symm

/-- On a measurable set, an almost-everywhere measurable positive function has zero integral
exactly when the set is null. -/
private lemma setLIntegral_eq_zero_iff_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Set Ω} (hA : MeasurableSet A) {D : Ω → ℝ≥0∞}
    (hD : AEMeasurable D (μ.restrict A)) (hpos : ∀ x, 0 < D x) :
    (∫⁻ x in A, D x ∂μ) = 0 ↔ μ A = 0 := by
  rw [lintegral_eq_zero_iff' hD]
  constructor
  · intro hz
    have hz' := (ae_restrict_iff' hA).mp hz
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hz'] with x hx
    intro hxA
    exact (ne_of_gt (hpos x)) (hx hxA)
  · intro hzero
    apply (ae_restrict_iff' hA).2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
    intro hxA
    exact (hx hxA).elim

/-- [kallenberg2021], Theorem 19.23 (Cameron, Martin), (i) ⇔ (ii): translation of Brownian
motion preserves the null sets of every raw finite-time path filtration exactly for paths with a
locally square-integrable Cameron–Martin density. -/
theorem map_translate_eq_zero_iff_iff_exists_isCameronMartinDensity {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    (∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))),
      MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) ↔
      ∃ f : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity f h.1 := by
  constructor
  · intro hnull
    exact exists_isCameronMartinDensity_of_null hB h hnull
  · rintro ⟨f, hf⟩
    obtain ⟨J, hJ⟩ := (map_translate_apply_eq_lintegral_realExponential hB hf).1
    have hformula := (map_translate_apply_eq_lintegral_realExponential hB hf).2
    intro t A hA
    rw [hformula J hJ t A hA]
    apply setLIntegral_eq_zero_iff_of_pos ((Filtration.pathInduced Continuous).le t A hA)
    · let F := (Filtration.pathInduced Continuous).completed P₀
      let _ : IsProbabilityMeasure P₀.completion :=
        ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
      have hNmeasComp : @AEMeasurable
          (NullMeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d))) P₀)
          ℝ _ NullMeasurableSpace.instMeasurableSpace (fun x ↦ ∑ i, J i t x) P₀.completion := by
        exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (((hJ i).isContinuousLocalMartingale.stronglyAdapted t).mono
            (F.le t)).measurable.aemeasurable
      have hNnull : NullMeasurable (fun x ↦ ∑ i, J i t x) P₀ :=
        hNmeasComp.nullMeasurable.measurable_of_complete
      have hNraw : AEMeasurable (fun x ↦ ∑ i, J i t x) P₀ := hNnull.aemeasurable
      change AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp
        ((∑ i, J i t x) - (∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal) / 2)))
        (P₀.restrict A)
      exact (hNraw.sub measurable_const.aemeasurable).exp.ennreal_ofReal.restrict
    · intro x
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

end Kallenberg.Internal.BrownianCalculus
