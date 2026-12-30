/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Auxiliary results: Gaussian integration by parts and scalar cutoffs

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

namespace GaussianStein

private lemma integrable_gaussianPDFReal_mul {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)] at hg
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun x => gaussianPDF_lt_top)).mp hg
  simpa [toReal_gaussianPDF, smul_eq_mul] using h

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  set c : ℝ := (√(2 * Real.pi))⁻¹
  have hfun : gaussianPDFReal 0 1 = fun y : ℝ => c * Real.exp (-(y - 0) ^ 2 / 2) := by
    ext y
    rw [gaussianPDFReal_def]
    simp [c]
  have hid : HasDerivAt (fun y : ℝ => y - 0) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 0
  have hsq : HasDerivAt (fun y : ℝ => (y - 0) ^ 2) (2 * (x - 0)) x := by
    have h := hid.mul hid
    convert h using 1
    · ext y; simp [pow_two]
    · ring
  have hg : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / 2) (-x) x := by
    have h := (hsq.neg).div_const 2
    convert h using 1
    ring
  have hcomp : HasDerivAt (fun y : ℝ => Real.exp (-(y - 0) ^ 2 / 2))
      (Real.exp (-(x - 0) ^ 2 / 2) * (-x)) x :=
    (Real.hasDerivAt_exp _).comp x hg
  have hconst : HasDerivAt (fun y : ℝ => c * Real.exp (-(y - 0) ^ 2 / 2))
      (c * (Real.exp (-(x - 0) ^ 2 / 2) * (-x))) x :=
    hcomp.const_mul c
  rw [hfun]
  convert hconst using 1
  ring

/-- Gaussian integration by parts against the standard normal law. -/
theorem stein {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hi : Integrable f (gaussianReal 0 1))
    (hj : Integrable d (gaussianReal 0 1))
    (hk : Integrable (fun x ↦ f x * x) (gaussianReal 0 1)) :
    (∫ x, d x ∂gaussianReal 0 1) = ∫ x, f x * x ∂gaussianReal 0 1 := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hfi : Integrable (fun x => f x * φ x) volume := by
    have h := integrable_gaussianPDFReal_mul hi
    simpa [φ, mul_comm] using h
  have hdj : Integrable (fun x => d x * φ x) volume := by
    have h := integrable_gaussianPDFReal_mul hj
    simpa [φ, mul_comm] using h
  have hfk : Integrable (fun x => f x * (-x * φ x)) volume := by
    have h := (integrable_gaussianPDFReal_mul hk).neg
    refine h.congr ?_
    filter_upwards with x
    simp [φ]
    ring
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := d) (v := φ) (v' := fun x => -x * φ x)
    (fun x _ => hd x)
    (fun x _ => hasDerivAt_gaussianPDFReal_zero_one x)
    hfk hdj hfi
  have hfkneg : (∫ x, f x * (-x * φ x)) = - ∫ x, (f x * x) * φ x := by
    calc
      (∫ x, f x * (-x * φ x)) = ∫ x, -((f x * x) * φ x) := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = - ∫ x, (f x * x) * φ x := by rw [integral_neg]
  have hIBP' : (∫ x, d x * φ x) = ∫ x, (f x * x) * φ x := by
    rw [hfkneg] at hIBP
    linarith
  have hL : (∫ x, d x ∂gaussianReal 0 1) = ∫ x, φ x * d x := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
    simp [φ, smul_eq_mul]
  have hR : (∫ x, f x * x ∂gaussianReal 0 1) = ∫ x, φ x * (f x * x) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
    simp [φ, smul_eq_mul]
  rw [hL, hR]
  calc
    (∫ x, φ x * d x) = ∫ x, d x * φ x := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = ∫ x, (f x * x) * φ x := hIBP'
    _ = ∫ x, φ x * (f x * x) := by
      apply integral_congr_ae
      filter_upwards with x
      ring

private lemma integrable_abs_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (p := (k : ℝ≥0∞))
    (hp := by simp)).integrable_norm_pow'
  simpa [Real.norm_eq_abs] using h

private lemma nonneg_of_abs_le_mul {g : ℝ → ℝ} {m : ℕ} {C : ℝ}
    (h : ∀ x, |g x| ≤ C * (1 + |x| ^ m)) : 0 ≤ C := by
  have hpos : 0 < 1 + (0 : ℝ) ^ m := by positivity
  have h0 : |g 0| ≤ C * (1 + (0 : ℝ) ^ m) := by simpa using h 0
  have hnonneg : 0 ≤ C * (1 + (0 : ℝ) ^ m) := (abs_nonneg (g 0)).trans h0
  exact (mul_nonneg_iff_of_pos_right hpos).mp hnonneg

private lemma integrable_of_abs_le_gaussian_growth
    {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g (gaussianReal 0 1))
    {m : ℕ} {C : ℝ} (h : ∀ x, |g x| ≤ C * (1 + |x| ^ m)) :
    Integrable g (gaussianReal 0 1) := by
  have hC : 0 ≤ C := nonneg_of_abs_le_mul h
  have hb : Integrable (fun x : ℝ => C * (1 + |x| ^ m)) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).add (integrable_abs_pow_gaussianReal m)).const_mul C
  refine Integrable.mono' hb hgm (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

private lemma integrable_mul_id_of_abs_le_gaussian_growth
    {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g (gaussianReal 0 1))
    {m : ℕ} {C : ℝ} (h : ∀ x, |g x| ≤ C * (1 + |x| ^ m)) :
    Integrable (fun x => g x * x) (gaussianReal 0 1) := by
  have hC : 0 ≤ C := nonneg_of_abs_le_mul h
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa using integrable_abs_pow_gaussianReal 1
  have hsum : Integrable (fun x : ℝ => |x| + |x| ^ (m + 1)) (gaussianReal 0 1) :=
    h1.add (integrable_abs_pow_gaussianReal (m + 1))
  have hb : Integrable (fun x : ℝ => C * (|x| + |x| ^ (m + 1))) (gaussianReal 0 1) :=
    hsum.const_mul C
  refine Integrable.mono' hb (hgm.mul (continuous_id.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_succ]
  calc
    |g x| * |x| ≤ C * (1 + |x| ^ m) * |x| :=
      mul_le_mul_of_nonneg_right (h x) (abs_nonneg x)
    _ = C * (|x| + |x| ^ m * |x|) := by ring

/-- Gaussian integration by parts for functions with polynomial growth of the derivative. -/
theorem steinGrowth {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x) (hc : Continuous d)
    {m : ℕ} {C : ℝ} (h : ∀ x, |f x| + |d x| ≤ C * (1 + |x| ^ m)) :
    (∫ x, d x ∂gaussianReal 0 1) = ∫ x, f x * x ∂gaussianReal 0 1 := by
  have hf_diff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hf_cont : Continuous f := hf_diff.continuous
  have hf : Integrable f (gaussianReal 0 1) := by
    refine integrable_of_abs_le_gaussian_growth hf_cont.aestronglyMeasurable
      (C := C) (m := m) fun x => ?_
    calc
      |f x| ≤ |f x| + |d x| := by linarith [abs_nonneg (d x)]
      _ ≤ C * (1 + |x| ^ m) := h x
  have hd' : Integrable d (gaussianReal 0 1) := by
    refine integrable_of_abs_le_gaussian_growth hc.aestronglyMeasurable
      (C := C) (m := m) fun x => ?_
    calc
      |d x| ≤ |f x| + |d x| := by linarith [abs_nonneg (f x)]
      _ ≤ C * (1 + |x| ^ m) := h x
  have hk : Integrable (fun x => f x * x) (gaussianReal 0 1) := by
    refine integrable_mul_id_of_abs_le_gaussian_growth hf_cont.aestronglyMeasurable
      (C := C) (m := m) fun x => ?_
    calc
      |f x| ≤ |f x| + |d x| := by linarith [abs_nonneg (d x)]
      _ ≤ C * (1 + |x| ^ m) := h x
  exact stein hd hf hd' hk

private lemma hasDerivAt_mul_comp_div {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (R : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * h (y / R))
      (h (x / R) + (x / R) * deriv h (x / R)) x := by
  have hb_deriv : HasDerivAt h (deriv h (x / R)) (x / R) :=
    (hh.differentiableAt).hasDerivAt
  have hdiv : HasDerivAt (fun y : ℝ => y / R) R⁻¹ x := by
    simpa [one_div] using (hasDerivAt_id x).div_const R
  have hcomp : HasDerivAt (fun y : ℝ => h (y / R)) (deriv h (x / R) * R⁻¹) x :=
    hb_deriv.comp x hdiv
  have hmul := (hasDerivAt_id x).mul hcomp
  convert hmul using 1
  · ext y
    rfl
  · simp [div_eq_mul_inv]
    ring

/-- Scalar cutoffs equal to the identity on growing inner balls and supported in fixed-radius balls.
-/
theorem cutoff :
    ∃ (c : ℕ → ℝ → ℝ) (B : ℝ), 1 ≤ B ∧ ∀ n,
      ContDiff ℝ 1 (c n) ∧ HasCompactSupport (c n) ∧
        (∀ x, |c n x| ≤ |x| ∧ |deriv (c n) x| ≤ B) ∧
        ∀ x, |x| ≤ (n : ℝ) + 1 → c n x = x ∧ deriv (c n) x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let bb : ℝ → ℝ := b
  have hbb_contdiff : ContDiff ℝ 1 bb := b.contDiff
  have hbb_cont : Continuous bb := b.continuous
  have hbb_support : HasCompactSupport bb := b.hasCompactSupport
  have hdbb_cont : Continuous (deriv bb) := hbb_contdiff.continuous_deriv_one
  have hdbb_support : HasCompactSupport (deriv bb) := hbb_support.deriv
  let g : ℝ → ℝ := bb + id * deriv bb
  have hg_cont : Continuous g := by
    simpa [g] using hbb_cont.add (continuous_id.mul hdbb_cont)
  have hg_compact : HasCompactSupport g := by
    simpa [g] using hbb_support.add (hdbb_support.mul_left (f := id))
  obtain ⟨B0, hB0⟩ := hg_compact.exists_bound_of_continuous hg_cont
  have hB0_nonneg : 0 ≤ B0 := (norm_nonneg (g 0)).trans (hB0 0)
  let B : ℝ := max B0 1
  have hB1 : 1 ≤ B := le_max_right _ _
  let c : ℕ → ℝ → ℝ := fun n x => x * bb (x / ((n : ℝ) + 1))
  refine ⟨c, B, hB1, fun n => ?_⟩
  set R : ℝ := (n : ℝ) + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hc_eq : c n = fun y : ℝ => y * bb (y / R) := by
    ext y
    change y * bb (y / ((n : ℝ) + 1)) = y * bb (y / R)
    rw [← hRdef]
  have hc_cont : ContDiff ℝ 1 (c n) := by
    rw [hc_eq]
    have hscale : ContDiff ℝ 1 (fun x : ℝ => x / R) := contDiff_id.div_const R
    have hcomp : ContDiff ℝ 1 (fun x : ℝ => bb (x / R)) := hbb_contdiff.comp hscale
    simpa using contDiff_id.mul hcomp
  have hzero_outside : ∀ x, 3 * R < |x| → c n x = 0 := by
    intro x hx
    have hdiv : (3 : ℝ) ≤ |x| / R := by
      rw [le_div_iff₀ hRpos]
      exact hx.le
    have hdist : b.rOut ≤ dist (x / R) 0 := by
      rw [show b.rOut = 3 from rfl, dist_zero_right, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos hRpos]
      exact hdiv
    have hb0 : b (x / R) = 0 := b.zero_of_le_dist hdist
    rw [hc_eq]
    simp [bb, hb0]
  have hc_compact : HasCompactSupport (c n) := by
    rw [HasCompactSupport]
    have hsupp : Function.support (c n) ⊆ Set.Icc (-(3 * R)) (3 * R) := by
      intro x hx
      rw [Function.mem_support] at hx
      constructor
      · by_contra hlt
        have hxlt : x < -(3 * R) := lt_of_not_ge hlt
        have habs : 3 * R < |x| := by
          rw [abs_of_neg (by linarith [hRpos])]
          linarith
        exact hx (hzero_outside x habs)
      · by_contra hgt
        have hxgt : 3 * R < x := lt_of_not_ge hgt
        have habs : 3 * R < |x| := by
          rw [abs_of_pos (by linarith [hRpos])]
          exact hxgt
        exact hx (hzero_outside x habs)
    have hsubset : tsupport (c n) ⊆ Set.Icc (-(3 * R)) (3 * R) :=
      closure_minimal hsupp isClosed_Icc
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport (c n)) hsubset
  have hc_abs : ∀ x, |c n x| ≤ |x| := by
    intro x
    have hb_abs : |bb (x / R)| ≤ 1 := by
      rw [show bb (x / R) = b (x / R) from rfl, abs_of_nonneg b.nonneg]
      exact b.le_one
    calc
      |c n x| = |x| * |bb (x / R)| := by
        rw [hc_eq]
        exact abs_mul x (bb (x / R))
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hb_abs (abs_nonneg x)
      _ = |x| := mul_one _
  have hderiv_eq : ∀ x, deriv (c n) x = g (x / R) := by
    intro x
    have h := hasDerivAt_mul_comp_div (h := bb) hbb_contdiff.differentiable_one R x
    rw [hc_eq, h.deriv]
    rfl
  have hderiv_bound : ∀ x, |deriv (c n) x| ≤ B := by
    intro x
    rw [hderiv_eq x]
    have h := hB0 (x / R)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left B0 1)
  have hlocal : ∀ x, |x| ≤ (n : ℝ) + 1 → c n x = x ∧ deriv (c n) x = 1 := by
    intro x hx
    rw [← hRdef] at hx
    have ht : x / R ∈ Metric.ball (0 : ℝ) b.rIn := by
      rw [Metric.mem_ball]
      have hb_rIn : b.rIn = 2 := rfl
      rw [hb_rIn]
      simp only [dist_zero_right, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos hRpos]
      have hx1 : |x| / R ≤ 1 := by
        rw [div_le_one hRpos]
        exact hx
      calc
        |x| / R ≤ 1 := hx1
        _ < 2 := by norm_num
    have hb_one : b (x / R) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    have hb_deriv_zero : deriv (b : ℝ → ℝ) (x / R) = 0 := by
      have heq := b.eventuallyEq_one_of_mem_ball ht
      rw [heq.deriv_eq]
      simp
    have hb_one' : bb (x / R) = 1 := hb_one
    have hb_deriv_zero' : deriv bb (x / R) = 0 := hb_deriv_zero
    constructor
    · rw [hc_eq]
      simp [hb_one']
    · rw [hderiv_eq x]
      change bb (x / R) + (x / R) * deriv bb (x / R) = 1
      rw [hb_one', hb_deriv_zero']
      ring
  exact ⟨hc_cont, hc_compact, fun x => ⟨hc_abs x, hderiv_bound x⟩, hlocal⟩

/-- Partial derivatives of a product of two scalar functions of separate coordinates. -/
theorem product {c d : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hd : ContDiff ℝ 1 d)
    (hcs : HasCompactSupport c) (hds : HasCompactSupport d) :
    let f := fun z : Fin 2 → ℝ ↦ c (z 0) * d (z 1)
    ContDiff ℝ 1 f ∧ (∃ B : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ B) ∧
      ∀ z, partialDeriv 0 f z = deriv c (z 0) * d (z 1) ∧
        partialDeriv 1 f z = c (z 0) * deriv d (z 1) := by
  let f : (Fin 2 → ℝ) → ℝ := fun z => c (z 0) * d (z 1)
  change ContDiff ℝ 1 f ∧ (∃ B : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ B) ∧
    ∀ z, partialDeriv 0 f z = deriv c (z 0) * d (z 1) ∧
      partialDeriv 1 f z = c (z 0) * deriv d (z 1)
  have hc_diff : Differentiable ℝ c := hc.differentiable_one
  have hd_diff : Differentiable ℝ d := hd.differentiable_one
  have hf_cont : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => c (z 0)) := by
      exact hc.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2))
    have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => d (z 1)) := by
      exact hd.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2))
    simpa [f] using h0.mul h1
  let P0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have hF_diff : ∀ z : Fin 2 → ℝ, DifferentiableAt ℝ (fun z : Fin 2 → ℝ => c (z 0)) z := by
    intro z
    exact DifferentiableAt.comp z hc_diff.differentiableAt (differentiableAt_apply (0 : Fin 2) z)
  have hG_diff : ∀ z : Fin 2 → ℝ, DifferentiableAt ℝ (fun z : Fin 2 → ℝ => d (z 1)) z := by
    intro z
    exact DifferentiableAt.comp z hd_diff.differentiableAt (differentiableAt_apply (1 : Fin 2) z)
  have hF_fderiv : ∀ z : Fin 2 → ℝ, fderiv ℝ (fun z : Fin 2 → ℝ => c (z 0)) z =
      (fderiv ℝ c (z 0)).comp P0 := by
    intro z
    have hc_has : HasFDerivAt c (fderiv ℝ c (z 0)) (z 0) :=
      (hc_diff.differentiableAt).hasFDerivAt
    have hP : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) P0 z := P0.hasFDerivAt
    exact (hc_has.comp z hP).fderiv
  have hG_fderiv : ∀ z : Fin 2 → ℝ, fderiv ℝ (fun z : Fin 2 → ℝ => d (z 1)) z =
      (fderiv ℝ d (z 1)).comp P1 := by
    intro z
    have hd_has : HasFDerivAt d (fderiv ℝ d (z 1)) (z 1) :=
      (hd_diff.differentiableAt).hasFDerivAt
    have hP : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) P1 z := P1.hasFDerivAt
    exact (hd_has.comp z hP).fderiv
  have hpart0 : ∀ z : Fin 2 → ℝ, partialDeriv 0 f z = deriv c (z 0) * d (z 1) := by
    intro z
    have hfderiv := fderiv_fun_mul (c := fun z : Fin 2 → ℝ => c (z 0))
      (d := fun z : Fin 2 → ℝ => d (z 1)) (hF_diff z) (hG_diff z)
    simp only [partialDeriv, f, hfderiv, hF_fderiv z, hG_fderiv z,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fderiv_eq_deriv_mul, P0, P1, ContinuousLinearMap.proj_apply]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    ring
  have hpart1 : ∀ z : Fin 2 → ℝ, partialDeriv 1 f z = c (z 0) * deriv d (z 1) := by
    intro z
    have hfderiv := fderiv_fun_mul (c := fun z : Fin 2 → ℝ => c (z 0))
      (d := fun z : Fin 2 → ℝ => d (z 1)) (hF_diff z) (hG_diff z)
    simp only [partialDeriv, f, hfderiv, hF_fderiv z, hG_fderiv z,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fderiv_eq_deriv_mul, P0, P1, ContinuousLinearMap.proj_apply]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
  have hbounds : ∃ B : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ B := by
    obtain ⟨Cc, hCc⟩ := hcs.exists_bound_of_continuous hc.continuous
    obtain ⟨Cdc, hCdc⟩ := hcs.deriv.exists_bound_of_continuous hc.continuous_deriv_one
    obtain ⟨Cd, hCd⟩ := hds.exists_bound_of_continuous hd.continuous
    obtain ⟨Cdd, hCdd⟩ := hds.deriv.exists_bound_of_continuous hd.continuous_deriv_one
    have hCdc_nonneg : 0 ≤ Cdc := (norm_nonneg (deriv c 0)).trans (hCdc 0)
    have hCd_nonneg : 0 ≤ Cd := (norm_nonneg (d 0)).trans (hCd 0)
    have hCc_nonneg : 0 ≤ Cc := (norm_nonneg (c 0)).trans (hCc 0)
    have hCdd_nonneg : 0 ≤ Cdd := (norm_nonneg (deriv d 0)).trans (hCdd 0)
    refine ⟨max (Cdc * Cd) (Cc * Cdd), ?_⟩
    intro i z
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [hpart0 z, Real.norm_eq_abs, abs_mul]
      have h1 : |deriv c (z 0)| ≤ Cdc := by simpa [Real.norm_eq_abs] using hCdc (z 0)
      have h2 : |d (z 1)| ≤ Cd := by simpa [Real.norm_eq_abs] using hCd (z 1)
      exact (mul_le_mul h1 h2 (abs_nonneg _) hCdc_nonneg).trans (le_max_left _ _)
    · rw [hpart1 z, Real.norm_eq_abs, abs_mul]
      have h1 : |c (z 0)| ≤ Cc := by simpa [Real.norm_eq_abs] using hCc (z 0)
      have h2 : |deriv d (z 1)| ≤ Cdd := by simpa [Real.norm_eq_abs] using hCdd (z 1)
      exact (mul_le_mul h1 h2 (abs_nonneg _) hCc_nonneg).trans (le_max_right _ _)
  exact ⟨hf_cont, hbounds, fun z => ⟨hpart0 z, hpart1 z⟩⟩

end GaussianStein

end Kallenberg.Internal.MalliavinCalculus
