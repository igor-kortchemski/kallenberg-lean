/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.GaussianSeriesConvergence
public import Kallenberg.Internal.Exchangeability.RotatableNoiseArrays
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Moments of Gaussian series with constant coefficients

The moments of the entries `s ζ_{ij} + ∑_k c_k ξ_{ki} η_{kj}` of a Gaussian array with constant
coefficients: the even moments are bounded by powers of the variance `s² + ∑_k c_k²`, and all the
absolute moments are finite. Used for the Gaussian representations of rotatable arrays
([kallenberg2021], Chapter 28). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Exchangeability

/-- An even Gaussian moment is controlled by its variance. -/
private lemma integral_abs_pow_two_mul_gaussianReal_le (q : ℕ) (v : ℝ≥0) :
    ∫ x, |x| ^ (2 * q) ∂(gaussianReal 0 v) ≤
      ((2 * q).factorial : ℝ) * 2 * Real.exp (1 / 2) * (v : ℝ) ^ q := by
  let C : ℝ := ((2 * q).factorial : ℝ)
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    by_cases hq : q = 0
    · subst hq
      rw [integral_dirac]
      have hvq : ((0 : ℝ≥0) : ℝ) ^ 0 = 1 := by norm_num
      rw [hvq]
      norm_num
      have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    · rw [integral_dirac]
      have hz : |(0 : ℝ)| ^ (2 * q) = 0 := by
        rw [abs_zero, zero_pow (Nat.mul_ne_zero (by norm_num) hq)]
      have hvq : ((0 : ℝ≥0) : ℝ) ^ q = 0 := by
        exact_mod_cast (zero_pow hq : (0 : ℝ≥0) ^ q = 0)
      rw [hz, hvq]
      norm_num
  · have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let r : ℝ := Real.sqrt (v : ℝ)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hvpos
    have hr2 : r ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
    have hrpow : r ^ (2 * q) = (v : ℝ) ^ q := by
      rw [pow_mul, hr2]
    have hpoint : ∀ x : ℝ,
        |x| ^ (2 * q) ≤ C * (v : ℝ) ^ q * (Real.exp (x / r) + Real.exp (-(x / r))) := by
      intro x
      have hy : |x| ^ (2 * q) = (v : ℝ) ^ q * (|x| / r) ^ (2 * q) := by
        rw [div_pow, ← hrpow]
        field_simp [hrpos.ne']
      have hle : (|x| / r) ^ (2 * q) ≤ ((2 * q).factorial : ℝ) * Real.exp (|x| / r) := by
        have h := Real.pow_div_factorial_le_exp (|x| / r) (div_nonneg (abs_nonneg x) hrpos.le) (2 * q)
        have hpos : (0 : ℝ) < ((2 * q).factorial : ℝ) := by positivity
        rw [div_le_iff₀ hpos] at h
        calc
          (|x| / r) ^ (2 * q) ≤ Real.exp (|x| / r) * ((2 * q).factorial : ℝ) := h
          _ = ((2 * q).factorial : ℝ) * Real.exp (|x| / r) := by ring
      have hexp : Real.exp (|x| / r) ≤ Real.exp (x / r) + Real.exp (-(x / r)) := by
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg hx, neg_div]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      rw [hy]
      calc
        (v : ℝ) ^ q * (|x| / r) ^ (2 * q)
            ≤ (v : ℝ) ^ q * (((2 * q).factorial : ℝ) * Real.exp (|x| / r)) := by
              gcongr
        _ ≤ (v : ℝ) ^ q * (((2 * q).factorial : ℝ) *
              (Real.exp (x / r) + Real.exp (-(x / r)))) := by gcongr
        _ = C * (v : ℝ) ^ q * (Real.exp (x / r) + Real.exp (-(x / r))) := by
              simp only [C]
              ring
    have hExp1 : Integrable (fun x : ℝ ↦ Real.exp (x / r)) (gaussianReal 0 v) := by
      convert integrable_exp_mul_gaussianReal (μ := 0) (v := v) (1 / r) using 2 with x
      simp [div_eq_mul_inv, mul_comm]
    have hExp2 : Integrable (fun x : ℝ ↦ Real.exp (-(x / r))) (gaussianReal 0 v) := by
      convert integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1 / r) using 2 with x
      ring_nf
    have hIntR : Integrable (fun x : ℝ ↦ C * (v : ℝ) ^ q *
        (Real.exp (x / r) + Real.exp (-(x / r)))) (gaussianReal 0 v) :=
      (hExp1.add hExp2).const_mul (C * (v : ℝ) ^ q)
    have hIntL : Integrable (fun x : ℝ ↦ |x| ^ (2 * q)) (gaussianReal 0 v) :=
      hIntR.mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpoint x)
    have hmono := integral_mono hIntL hIntR hpoint
    have hmgf1 : ∫ x : ℝ, Real.exp (x / r) ∂(gaussianReal 0 v) = Real.exp (1 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (1 / r)
      simp only [mgf, id_eq, zero_mul, zero_add] at h
      have hEq : (fun x : ℝ ↦ Real.exp ((1 / r) * x)) = fun x : ℝ ↦ Real.exp (x / r) := by
        funext x
        congr 1
        ring
      rw [← hEq, h]
      congr 1
      field_simp [hrpos.ne']
      exact hr2.symm
    have hmgf2 : ∫ x : ℝ, Real.exp (-(x / r)) ∂(gaussianReal 0 v) = Real.exp (1 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-1 / r)
      simp only [mgf, id_eq, zero_mul, zero_add] at h
      have h' : (fun x : ℝ ↦ Real.exp ((-1 / r) * x)) = fun x : ℝ ↦ Real.exp (-(x / r)) := by
        funext x
        congr 1
        ring
      rw [← h', h]
      congr 1
      field_simp [hrpos.ne']
      exact hr2.symm
    calc
      ∫ x, |x| ^ (2 * q) ∂(gaussianReal 0 v)
          ≤ ∫ x, C * (v : ℝ) ^ q * (Real.exp (x / r) + Real.exp (-(x / r)))
              ∂(gaussianReal 0 v) := hmono
      _ = C * (v : ℝ) ^ q * ∫ x, (Real.exp (x / r) + Real.exp (-(x / r)))
              ∂(gaussianReal 0 v) := by rw [integral_const_mul]
      _ = C * (v : ℝ) ^ q * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
            rw [integral_add hExp1 hExp2, hmgf1, hmgf2]
      _ = ((2 * q).factorial : ℝ) * 2 * Real.exp (1 / 2) * (v : ℝ) ^ q := by
            simp only [C]
            ring

/-- The coordinates of a finite product of standard Gaussian laws are standard Gaussian. -/
private lemma hasLaw_eval_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.pi_map_eval]
  simp

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ∫ x : ι → ℝ, x i ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have hlaw := hasLaw_eval_pi_gaussianReal (ι := ι) i
  rw [hlaw.integral_eq, integral_id_gaussianReal]

/-- A linear combination of a finite product of standard Gaussian laws is Gaussian. -/
private lemma hasGaussianLaw_pi_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    HasGaussianLaw (fun x : ι → ℝ ↦ ∑ i, d i * x i)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let Y : ι → (ι → ℝ) → ℝ := fun i x ↦ d i * x i
  have hpi : iIndepFun (fun i (x : ι → ℝ) ↦ x i) μ := by
    have h := iIndepFun_pi (μ := fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))
      (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
    simpa [μ] using h
  have hY : iIndepFun Y μ := by
    simpa [Y, Function.comp_def] using
      hpi.comp (fun i (y : ℝ) ↦ d i * y) (fun _ ↦ measurable_const.mul measurable_id)
  have hLaw : ∀ i, HasGaussianLaw (Y i) μ := by
    intro i
    have hcoord : HasGaussianLaw (fun x : ι → ℝ ↦ x i) μ :=
      (hasLaw_eval_pi_gaussianReal (ι := ι) i).hasGaussianLaw
    simpa [Y, smul_eq_mul] using hcoord.fun_smul (d i)
  simpa [Y, μ] using hY.hasGaussianLaw_fun_sum hLaw

private lemma integral_pi_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    ∫ x : ι → ℝ, (∑ i, d i * x i) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hInt : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x : ι → ℝ ↦ d i * x i) μ := by
    intro i _
    have hcoord : HasGaussianLaw (fun x : ι → ℝ ↦ x i) μ :=
      (hasLaw_eval_pi_gaussianReal (ι := ι) i).hasGaussianLaw
    exact hcoord.integrable.const_mul (d i)
  rw [integral_finsetSum Finset.univ hInt]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_eval_pi_gaussianReal, mul_zero]

private lemma variance_pi_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    Var[fun x : ι → ℝ ↦ ∑ i, d i * x i; Measure.pi fun _ : ι ↦ gaussianReal 0 1] =
      ∑ i, d i ^ 2 := by
  have h2 : ∀ i : ι, MemLp (fun y : ℝ ↦ d i * y) 2 (gaussianReal 0 1) := by
    intro i
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).const_mul (d i)
  have h := variance_sum_pi (μ := fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))
    (X := fun i y ↦ d i * y) h2
  have hfun : (fun x : ι → ℝ ↦ ∑ i, d i * x i) = ∑ i, fun x : ι → ℝ ↦ d i * x i := by
    funext x
    simp [Finset.sum_apply]
  rw [hfun, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal]
  norm_num

/-- A linear combination of a finite product of standard Gaussian laws has the corresponding
centered Gaussian law. -/
private lemma hasLaw_pi_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    HasLaw (fun x : ι → ℝ ↦ ∑ i, d i * x i)
      (gaussianReal 0 (Real.toNNReal (∑ i, d i ^ 2)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hG := hasGaussianLaw_pi_linear d
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_pi_linear, variance_pi_linear]

private lemma integrable_abs_pow_gaussianReal (q : ℕ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ |x| ^ (2 * q)) (gaussianReal 0 v) := by
  have hmem : MemLp (id : ℝ → ℝ) ((2 * q : ℕ) : ENNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (μ := 0) (v := v) ((2 * q : ℕ) : ENNReal) (ENNReal.natCast_ne_top _)
  simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow'

/-- Convexity of a power for weights summing to at most one. -/
private lemma pow_sum_mul_le_sum_mul_pow {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, w i ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    (∑ i, w i * x i) ^ q ≤ ∑ i, w i * x i ^ q := by
  let w' : Option ι → ℝ := fun o ↦ o.elim (1 - ∑ i, w i) w
  let x' : Option ι → ℝ := fun o ↦ o.elim 0 x
  have hw' : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w' o := by
    intro o _
    cases o with
    | none => simp [w']; linarith
    | some i => simpa [w'] using hw i
  have hsum' : ∑ o ∈ (Finset.univ : Finset (Option ι)), w' o = 1 := by
    have h : ∑ o : Option ι, w' o = 1 := by rw [Fintype.sum_option]; simp [w']
    simpa using h
  have hx' : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ x' o := by
    intro o _
    cases o with
    | none => simp [x']
    | some i => simpa [x'] using hx i
  have hconv := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Option ι)) w' x' hw' hsum' hx' q
  have hconv' : (∑ o : Option ι, w' o * x' o) ^ q ≤ ∑ o : Option ι, w' o * x' o ^ q := by
    simpa using hconv
  have hzero : (0 : ℝ) ^ q = 0 := by
    exact zero_pow (by omega)
  rw [Fintype.sum_option] at hconv'
  simpa [w', x', hzero] using hconv'

private noncomputable abbrev finGaussMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

private noncomputable abbrev optGaussMeasure (n : ℕ) : Measure (Option (Fin n) → ℝ) :=
  Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1

private noncomputable def constLinearForm (s : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (a : Fin n → ℝ) (b : Option (Fin n) → ℝ) : ℝ :=
  s * b none + ∑ k : Fin n, c k * a k * b (some k)

private lemma constLinearForm_eq_sum_option (s : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (a : Fin n → ℝ) (b : Option (Fin n) → ℝ) :
    constLinearForm s c n a b =
      ∑ o : Option (Fin n), o.elim s (fun k ↦ c k * a k) * b o := by
  rw [Fintype.sum_option]
  simp [constLinearForm, mul_assoc]

private noncomputable def gaussMomentConst (q : ℕ) : ℝ :=
  ((2 * q).factorial : ℝ) * 2 * Real.exp (1 / 2)

private noncomputable def constVariance (s : ℝ) (c : ℕ → ℝ) : ℝ :=
  s ^ 2 + ∑' k, c k ^ 2

private noncomputable def constRowVariance (s : ℝ) (c : ℕ → ℝ) (n : ℕ) (a : Fin n → ℝ) : ℝ :=
  s ^ 2 + ∑ k : Fin n, c k ^ 2 * (a k) ^ 2

private lemma lintegral_constLinearForm_fixed (s : ℝ) (c : ℕ → ℝ) (n q : ℕ) (a : Fin n → ℝ) :
    ∫⁻ b : Option (Fin n) → ℝ,
        ENNReal.ofReal (|constLinearForm s c n a b| ^ (2 * q)) ∂optGaussMeasure n
      ≤ ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q) := by
  let d : Option (Fin n) → ℝ := fun o ↦ o.elim s (fun k ↦ c k * a k)
  let S : ℝ := ∑ o : Option (Fin n), d o ^ 2
  have hfun : (fun b : Option (Fin n) → ℝ ↦ constLinearForm s c n a b) =
      fun b ↦ ∑ o : Option (Fin n), d o * b o := by
    funext b
    exact constLinearForm_eq_sum_option s c n a b
  have hlaw : HasLaw (fun b : Option (Fin n) → ℝ ↦ ∑ o : Option (Fin n), d o * b o)
      (gaussianReal 0 (Real.toNNReal S)) (optGaussMeasure n) := by
    simpa [optGaussMeasure, S] using hasLaw_pi_linear (ι := Option (Fin n)) d
  have hlinMeas : Measurable (fun b : Option (Fin n) → ℝ ↦ ∑ o : Option (Fin n), d o * b o) := by
    fun_prop
  have hfMeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (|y| ^ (2 * q))) := by fun_prop
  have hLint : (fun b : Option (Fin n) → ℝ ↦
      ENNReal.ofReal (|constLinearForm s c n a b| ^ (2 * q))) =
      fun b ↦ ENNReal.ofReal (|∑ o : Option (Fin n), d o * b o| ^ (2 * q)) := by
    funext b
    rw [constLinearForm_eq_sum_option]
  rw [hLint]
  rw [← lintegral_map hfMeas hlinMeas]
  rw [hlaw.map_eq]
  have hint := integrable_abs_pow_gaussianReal q (Real.toNNReal S)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
  have hv : ((Real.toNNReal S : ℝ≥0) : ℝ) = constRowVariance s c n a := by
    dsimp only [S]
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Fintype.sum_option]
    simp only [d, Option.elim_none, Option.elim_some, constRowVariance]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring_nf
  have hb := integral_abs_pow_two_mul_gaussianReal_le q (Real.toNNReal S)
  have hb' : ∫ y : ℝ, |y| ^ (2 * q) ∂(gaussianReal 0 (Real.toNNReal S))
      ≤ gaussMomentConst q * ((Real.toNNReal S : ℝ≥0) : ℝ) ^ q := by
    unfold gaussMomentConst
    exact hb
  rw [hv] at hb'
  exact ENNReal.ofReal_le_ofReal hb'

private lemma hasLaw_coord_finGaussMeasure (n : ℕ) (k : Fin n) :
    HasLaw (fun a : Fin n → ℝ ↦ a k) (gaussianReal 0 1) (finGaussMeasure n) := by
  simpa [finGaussMeasure] using hasLaw_eval_pi_gaussianReal (ι := Fin n) k

private lemma integrable_pow_coord_finGaussMeasure (n q : ℕ) (k : Fin n) :
    Integrable (fun a : Fin n → ℝ ↦ (a k) ^ (2 * q)) (finGaussMeasure n) := by
  have hLaw := hasLaw_coord_finGaussMeasure n k
  have hmem : MemLp (fun a : Fin n → ℝ ↦ a k) ((2 * q : ℕ) : ENNReal) (finGaussMeasure n) :=
    hLaw.hasGaussianLaw.memLp (ENNReal.natCast_ne_top _)
  have h := hmem.integrable_norm_pow'
  have hfun : (fun a : Fin n → ℝ ↦ ‖a k‖ ^ (2 * q)) =
      fun a : Fin n → ℝ ↦ (a k) ^ (2 * q) := by
    funext a
    rw [Real.norm_eq_abs, ← abs_pow]
    exact abs_of_nonneg (Even.pow_nonneg (⟨q, by omega⟩ : Even (2 * q)) (a k))
  rw [hfun] at h
  exact h

private lemma integral_pow_coord_finGaussMeasure_le (n q : ℕ) (k : Fin n) :
    ∫ a : Fin n → ℝ, (a k) ^ (2 * q) ∂finGaussMeasure n ≤ gaussMomentConst q := by
  have hLaw := hasLaw_coord_finGaussMeasure n k
  have hcomp : ∫ a : Fin n → ℝ, (a k) ^ (2 * q) ∂finGaussMeasure n =
      ∫ y : ℝ, y ^ (2 * q) ∂(gaussianReal 0 1) := by
    have h := integral_map (μ := finGaussMeasure n) (φ := fun a : Fin n → ℝ ↦ a k)
      (measurable_pi_apply k).aemeasurable (f := fun y : ℝ ↦ y ^ (2 * q))
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (2 * q))
        ((finGaussMeasure n).map fun a : Fin n → ℝ ↦ a k))
    rw [hLaw.map_eq] at h
    exact h.symm
  rw [hcomp]
  have hfun : (fun y : ℝ ↦ y ^ (2 * q)) = fun y : ℝ ↦ |y| ^ (2 * q) := by
    funext y
    rw [← abs_pow]
    exact (abs_of_nonneg (Even.pow_nonneg (⟨q, by omega⟩ : Even (2 * q)) y)).symm
  rw [hfun]
  have hb := integral_abs_pow_two_mul_gaussianReal_le q 1
  simpa [gaussMomentConst] using hb

private lemma lintegral_constRowVariance_pow_le (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2)
    (n q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ a : Fin n → ℝ,
        ENNReal.ofReal (constRowVariance s c n a ^ q) ∂finGaussMeasure n
      ≤ ENNReal.ofReal (gaussMomentConst q * constVariance s c ^ q) := by
  let μA : Measure (Fin n → ℝ) := finGaussMeasure n
  let W : (Fin n → ℝ) → ℝ := fun a ↦ constRowVariance s c n a
  let v : ℝ := constVariance s c
  have hq0 : q ≠ 0 := by omega
  have hv_nonneg : 0 ≤ v := by
    dsimp only [v, constVariance]
    exact add_nonneg (sq_nonneg s) (tsum_nonneg fun k ↦ sq_nonneg (c k))
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hvpos
  · have hs0 : s = 0 := by
      have h : s ^ 2 = 0 := by
        have hts : 0 ≤ ∑' k, c k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (c k)
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        dsimp only [v, constVariance] at hv0
        linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have hc0 : ∀ k, c k = 0 := by
      intro k
      have hts0 : (∑' k, c k ^ 2) = 0 := by
        have hts : 0 ≤ ∑' k, c k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (c k)
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        dsimp only [v, constVariance] at hv0
        linarith
      have hle : c k ^ 2 ≤ ∑' k, c k ^ 2 := by
        have h := hc.sum_le_tsum ({k} : Finset ℕ) (fun _ _ ↦ sq_nonneg _)
        simpa using h
      have hk : c k ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact pow_eq_zero_iff (by norm_num) |>.1 hk
    have hW0 : ∀ a, W a = 0 := by
      intro a
      dsimp only [W, constRowVariance]
      rw [hs0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hc0 (k : ℕ)]; ring
    have hzero : (fun a : Fin n → ℝ ↦ ENNReal.ofReal (W a ^ q)) = fun _ ↦ 0 := by
      funext a
      rw [hW0 a, zero_pow hq0]
      simp
    have : ∫⁻ a : Fin n → ℝ, ENNReal.ofReal (W a ^ q) ∂μA = 0 := by
      rw [hzero]
      simp
    rw [this]
    simp
  · let w : Option (Fin n) → ℝ := fun o ↦ o.elim (s ^ 2 / v) (fun k ↦ c k ^ 2 / v)
    let x : (Fin n → ℝ) → Option (Fin n) → ℝ := fun a o ↦ o.elim 1 (fun k ↦ (a k) ^ 2)
    have hw : ∀ o, 0 ≤ w o := by
      intro o
      cases o with
      | none => simp [w]; positivity
      | some k => simp [w]; positivity
    have hx : ∀ a o, 0 ≤ x a o := by
      intro a o
      cases o with
      | none => simp [x]
      | some k => simp [x]; positivity
    have hsumk : ∑ k : Fin n, c k ^ 2 ≤ ∑' k, c k ^ 2 := by
      have h := hc.sum_le_tsum (Finset.range n) (fun i _ ↦ sq_nonneg (c i))
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ c k ^ 2) n]
      exact h
    have hsum : ∑ o : Option (Fin n), w o ≤ 1 := by
      have hwsum : ∑ o : Option (Fin n), w o = (s ^ 2 + ∑ k : Fin n, c k ^ 2) / v := by
        rw [Fintype.sum_option]
        simp only [w, Option.elim_none, Option.elim_some]
        rw [← Finset.sum_div]
        ring
      rw [hwsum]
      apply (div_le_one hvpos).2
      dsimp only [v, constVariance]
      linarith
    have hpoint : ∀ a : Fin n → ℝ,
        W a ^ q ≤ v ^ q * ∑ o : Option (Fin n), w o * x a o ^ q := by
      intro a
      have hdiv : W a / v = ∑ o : Option (Fin n), w o * x a o := by
        rw [Fintype.sum_option]
        simp only [w, x, Option.elim_none, Option.elim_some, W, constRowVariance]
        have hterm : ∀ i : Fin n, c i ^ 2 / v * (a i) ^ 2 = c i ^ 2 * (a i) ^ 2 / v := by
          intro i
          ring
        simp_rw [hterm]
        rw [← Finset.sum_div]
        field_simp [hvpos.ne']
      have hconv := pow_sum_mul_le_sum_mul_pow w (x a) hw (hx a) hsum hq
      rw [← hdiv] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hvpos.le q)
      have heq : v ^ q * (W a / v) ^ q = W a ^ q := by
        rw [div_pow]
        field_simp [pow_ne_zero q hvpos.ne']
      simpa [heq] using hmul
    have hW_nonneg : ∀ a : Fin n → ℝ, 0 ≤ W a := by
      intro a
      dsimp only [W, constRowVariance]
      exact add_nonneg (sq_nonneg s)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hK_nonneg : 0 ≤ gaussMomentConst q := by
      unfold gaussMomentConst
      positivity
    have htermInt : ∀ o : Option (Fin n),
        Integrable (fun a : Fin n → ℝ ↦ w o * x a o ^ q) μA := by
      intro o
      cases o with
      | none =>
        simp only [x, Option.elim_none, one_pow, mul_one]
        exact integrable_const (μ := μA) (w none)
      | some k =>
        simp only [x, Option.elim_some]
        have hcoord := integrable_pow_coord_finGaussMeasure n q k
        have hEq : (fun a : Fin n → ℝ ↦ w (some k) * ((a k) ^ 2) ^ q) =
            fun a : Fin n → ℝ ↦ w (some k) * (a k) ^ (2 * q) := by
          funext a
          rw [← pow_mul]
        rw [hEq]
        exact hcoord.const_mul (w (some k))
    have hSumInt : Integrable (fun a : Fin n → ℝ ↦ ∑ o : Option (Fin n), w o * x a o ^ q) μA := by
      simpa using integrable_finsetSum (μ := μA) (Finset.univ : Finset (Option (Fin n)))
        (f := fun o a ↦ w o * x a o ^ q) (fun o _ ↦ htermInt o)
    have hUInt : Integrable (fun a : Fin n → ℝ ↦ v ^ q * ∑ o : Option (Fin n), w o * x a o ^ q) μA :=
      hSumInt.const_mul (v ^ q)
    have hWInt : Integrable (fun a : Fin n → ℝ ↦ W a ^ q) μA := by
      have hWmeas : StronglyMeasurable (fun a : Fin n → ℝ ↦ W a ^ q) := by
        dsimp only [W, constRowVariance]
        fun_prop
      refine hUInt.mono' hWmeas.aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hW_nonneg a) q)]
      exact hpoint a
    have hIntLe : ∫ a : Fin n → ℝ, W a ^ q ∂μA ≤
        ∫ a : Fin n → ℝ, v ^ q * ∑ o : Option (Fin n), w o * x a o ^ q ∂μA :=
      integral_mono hWInt hUInt hpoint
    have hSumIntegral : ∫ a : Fin n → ℝ, (∑ o : Option (Fin n), w o * x a o ^ q) ∂μA =
        ∑ o : Option (Fin n), w o * ∫ a : Fin n → ℝ, x a o ^ q ∂μA := by
      rw [integral_finsetSum Finset.univ (fun o _ ↦ htermInt o)]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      exact integral_const_mul _ _
    have htermBound : ∀ o : Option (Fin n),
        w o * ∫ a : Fin n → ℝ, x a o ^ q ∂μA ≤ w o * gaussMomentConst q := by
      intro o
      apply mul_le_mul_of_nonneg_left _ (hw o)
      cases o with
      | none =>
        simp only [x, Option.elim_none, one_pow]
        simp
        have hK : 1 ≤ gaussMomentConst q := by
          unfold gaussMomentConst
          have hfac : (1 : ℝ) ≤ ((2 * q).factorial : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (2 * q))
          have hexp : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
          have hfac2 : (1 : ℝ) ≤ ((2 * q).factorial : ℝ) * 2 := by
            have h0 : (1 : ℝ) ≤ 2 := by norm_num
            calc
              (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ ((2 * q).factorial : ℝ) * 2 :=
                mul_le_mul hfac h0 (by norm_num) (by positivity)
          have hfac2_nonneg : (0 : ℝ) ≤ ((2 * q).factorial : ℝ) * 2 := by positivity
          calc
            (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ (((2 * q).factorial : ℝ) * 2) * Real.exp (1 / 2) :=
              mul_le_mul hfac2 hexp (by norm_num) hfac2_nonneg
        exact hK
      | some k =>
        simp only [x, Option.elim_some]
        have hEq : (fun a : Fin n → ℝ ↦ ((a k) ^ 2) ^ q) = fun a ↦ (a k) ^ (2 * q) := by
          funext a
          rw [← pow_mul]
        rw [hEq]
        exact integral_pow_coord_finGaussMeasure_le n q k
    have hSumBound : ∑ o : Option (Fin n), w o * ∫ a : Fin n → ℝ, x a o ^ q ∂μA ≤
        gaussMomentConst q := by
      calc
        ∑ o : Option (Fin n), w o * ∫ a : Fin n → ℝ, x a o ^ q ∂μA
            ≤ ∑ o : Option (Fin n), w o * gaussMomentConst q :=
              Finset.sum_le_sum fun o _ ↦ htermBound o
        _ = (∑ o : Option (Fin n), w o) * gaussMomentConst q := by rw [Finset.sum_mul]
        _ ≤ 1 * gaussMomentConst q := by
              exact mul_le_mul_of_nonneg_right hsum hK_nonneg
        _ = gaussMomentConst q := one_mul _
    have hIntBound : ∫ a : Fin n → ℝ, W a ^ q ∂μA ≤ v ^ q * gaussMomentConst q := by
      calc
        ∫ a : Fin n → ℝ, W a ^ q ∂μA
            ≤ ∫ a : Fin n → ℝ, v ^ q * ∑ o : Option (Fin n), w o * x a o ^ q ∂μA := hIntLe
        _ = v ^ q * ∫ a : Fin n → ℝ, (∑ o : Option (Fin n), w o * x a o ^ q) ∂μA :=
              integral_const_mul _ _
        _ = v ^ q * ∑ o : Option (Fin n), w o * ∫ a : Fin n → ℝ, x a o ^ q ∂μA := by
              rw [hSumIntegral]
        _ ≤ v ^ q * gaussMomentConst q :=
              mul_le_mul_of_nonneg_left hSumBound (pow_nonneg hvpos.le q)
    have hLin : ∫⁻ a : Fin n → ℝ, ENNReal.ofReal (W a ^ q) ∂μA =
        ENNReal.ofReal (∫ a : Fin n → ℝ, W a ^ q ∂μA) :=
      (ofReal_integral_eq_lintegral_ofReal hWInt
        (Eventually.of_forall fun a ↦ pow_nonneg (hW_nonneg a) q)).symm
    rw [hLin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∫ a : Fin n → ℝ, W a ^ q ∂μA ≤ v ^ q * gaussMomentConst q := hIntBound
      _ = gaussMomentConst q * constVariance s c ^ q := by
            dsimp only [v]
            ring

private lemma lintegral_abs_constLinearForm_le (s : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2) (n q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ z : (Fin n → ℝ) × (Option (Fin n) → ℝ),
        ENNReal.ofReal (|constLinearForm s c n z.1 z.2| ^ (2 * q))
          ∂((finGaussMeasure n).prod (optGaussMeasure n))
      ≤ ENNReal.ofReal (gaussMomentConst q ^ 2 * constVariance s c ^ q) := by
  have hmeas : AEMeasurable
      (fun z : (Fin n → ℝ) × (Option (Fin n) → ℝ) ↦
        ENNReal.ofReal (|constLinearForm s c n z.1 z.2| ^ (2 * q)))
      ((finGaussMeasure n).prod (optGaussMeasure n)) := by
    dsimp only [constLinearForm]
    fun_prop
  rw [lintegral_prod _ hmeas]
  have hinner : ∀ a : Fin n → ℝ,
      ∫⁻ b : Option (Fin n) → ℝ,
          ENNReal.ofReal (|constLinearForm s c n a b| ^ (2 * q)) ∂optGaussMeasure n
        ≤ ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q) :=
    fun a ↦ lintegral_constLinearForm_fixed s c n q a
  have hstep : ∫⁻ a : Fin n → ℝ,
      (∫⁻ b : Option (Fin n) → ℝ,
        ENNReal.ofReal (|constLinearForm s c n a b| ^ (2 * q)) ∂optGaussMeasure n)
        ∂finGaussMeasure n
      ≤ ∫⁻ a : Fin n → ℝ,
        ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q)
          ∂finGaussMeasure n :=
    lintegral_mono hinner
  have hKmeas : Measurable (fun a : Fin n → ℝ ↦
      ENNReal.ofReal (constRowVariance s c n a ^ q)) := by
    dsimp only [constRowVariance]
    fun_prop
  have hfact : ∫⁻ a : Fin n → ℝ,
        ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q)
          ∂finGaussMeasure n
      = ENNReal.ofReal (gaussMomentConst q) *
        ∫⁻ a : Fin n → ℝ, ENNReal.ofReal (constRowVariance s c n a ^ q)
          ∂finGaussMeasure n := by
    have hEq : (fun a : Fin n → ℝ ↦
        ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q)) =
        fun a ↦ ENNReal.ofReal (gaussMomentConst q) *
          ENNReal.ofReal (constRowVariance s c n a ^ q) := by
      funext a
      rw [ENNReal.ofReal_mul (by unfold gaussMomentConst; positivity)]
    rw [hEq, lintegral_const_mul _ hKmeas]
  have hout := lintegral_constRowVariance_pow_le s c hc n q hq
  have hK_nonneg : 0 ≤ gaussMomentConst q := by
    unfold gaussMomentConst
    positivity
  have hKreal : ENNReal.ofReal (gaussMomentConst q) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ∫⁻ a : Fin n → ℝ,
        (∫⁻ b : Option (Fin n) → ℝ,
          ENNReal.ofReal (|constLinearForm s c n a b| ^ (2 * q)) ∂optGaussMeasure n)
          ∂finGaussMeasure n
        ≤ ∫⁻ a : Fin n → ℝ,
          ENNReal.ofReal (gaussMomentConst q * constRowVariance s c n a ^ q)
            ∂finGaussMeasure n := hstep
    _ = ENNReal.ofReal (gaussMomentConst q) *
        ∫⁻ a : Fin n → ℝ, ENNReal.ofReal (constRowVariance s c n a ^ q)
          ∂finGaussMeasure n := hfact
    _ ≤ ENNReal.ofReal (gaussMomentConst q) *
        ENNReal.ofReal (gaussMomentConst q * constVariance s c ^ q) := by
          exact mul_le_mul_right hout (ENNReal.ofReal (gaussMomentConst q))
    _ = ENNReal.ofReal (gaussMomentConst q ^ 2 * constVariance s c ^ q) := by
          rw [← ENNReal.ofReal_mul hK_nonneg]
          congr 1
          rw [sq, mul_assoc]

private lemma lintegral_abs_separateGaussianSum_const_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2)
    (n q : ℕ) (hq : 1 ≤ q) (i j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        (|separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω| ^ (2 * q)) ∂P
      ≤ ENNReal.ofReal (gaussMomentConst q ^ 2 * constVariance s c ^ q) := by
  let GIdx := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))
  let gauss : GIdx → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  change IsStandardGaussianFamily gauss P at hG
  let idx : Fin n ⊕ Option (Fin n) → GIdx := fun s ↦
    match s with
    | Sum.inl k => Sum.inl (k, i)
    | Sum.inr none => Sum.inr (Sum.inr (i, j))
    | Sum.inr (some k) => Sum.inr (Sum.inl (k, j))
  have hidx : Function.Injective idx := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [idx] at hab
        injection hab with h
        exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst h))
      | inr b =>
        cases b with
        | none => simp [idx] at hab
        | some b => simp only [idx] at hab; injection hab
    | inr a =>
      cases a with
      | none =>
        cases b with
        | inl b => simp [idx] at hab
        | inr b =>
          cases b with
          | none => rfl
          | some b => simp only [idx] at hab; injection hab with h; cases h
      | some a =>
        cases b with
        | inl b => simp [idx] at hab
        | inr b =>
          cases b with
          | none => simp only [idx] at hab; injection hab with h; cases h
          | some b =>
            simp only [idx] at hab
            injection hab with h
            injection h with h2
            exact congrArg (fun k ↦ Sum.inr (some k)) (Fin.ext (congrArg Prod.fst h2))
  let Zfam : Fin n ⊕ Option (Fin n) → Ω → ℝ := fun t ω ↦ gauss (idx t) ω
  have hZind : iIndepFun Zfam P := by
    simpa [Zfam] using hG.iIndepFun.precomp hidx
  have hZmeas : ∀ t, Measurable (Zfam t) := fun t ↦ hG.measurable (idx t)
  have hWmap : P.map (fun ω (t : Fin n ⊕ Option (Fin n)) ↦ Zfam t ω) =
      Measure.pi (fun _ : Fin n ⊕ Option (Fin n) ↦ gaussianReal 0 1) := by
    have h := hZind.map_fun_eq_pi_map (fun t ↦ (hZmeas t).aemeasurable)
    rw [show (fun t : Fin n ⊕ Option (Fin n) ↦ P.map (Zfam t)) =
        fun _ ↦ (gaussianReal 0 1 : Measure ℝ) by
      funext t
      exact (hG.hasLaw (idx t)).map_eq] at h
    exact h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Option (Fin n) ↦ ℝ)
  let V : Ω → (Fin n → ℝ) × (Option (Fin n) → ℝ) := fun ω ↦
    e (fun t ↦ Zfam t ω)
  have hV_eq : V = fun ω ↦
      (fun k : Fin n ↦ ξ k i ω,
        fun o : Option (Fin n) ↦ o.elim (ζ i j ω) (fun k ↦ η k j ω)) := by
    funext ω
    apply Prod.ext
    · funext k
      simp [V, e, Zfam, idx, gauss, MeasurableEquiv.coe_sumPiEquivProdPi]
    · funext o
      cases o <;> simp [V, e, Zfam, idx, gauss, MeasurableEquiv.coe_sumPiEquivProdPi]
  have hVmeas : Measurable V := by
    rw [hV_eq]
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun k ↦ hG.measurable (Sum.inl (k, i))
    · refine measurable_pi_iff.2 fun o ↦ ?_
      cases o with
      | none => exact hG.measurable (Sum.inr (Sum.inr (i, j)))
      | some k => exact hG.measurable (Sum.inr (Sum.inl (k, j)))
  have hVmap : P.map V = (finGaussMeasure n).prod (optGaussMeasure n) := by
    have hpres := measurePreserving_sumPiEquivProdPi
      (fun _ : Fin n ⊕ Option (Fin n) ↦ (gaussianReal 0 1 : Measure ℝ))
    have hcomp : P.map V = (P.map (fun ω (t : Fin n ⊕ Option (Fin n)) ↦ Zfam t ω)).map e := by
      rw [Measure.map_map e.measurable]
      · rfl
      · fun_prop
    rw [hcomp, hWmap]
    simpa [finGaussMeasure, optGaussMeasure] using hpres.map_eq
  let F : (Fin n → ℝ) × (Option (Fin n) → ℝ) → ENNReal := fun z ↦
    ENNReal.ofReal (|constLinearForm s c n z.1 z.2| ^ (2 * q))
  have hFmeas : Measurable F := by
    dsimp only [F, constLinearForm]
    fun_prop
  have hintegrand : (fun ω : Ω ↦ ENNReal.ofReal
      (|separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω| ^ (2 * q))) =
      fun ω ↦ F (V ω) := by
    funext ω
    rw [hV_eq]
    simp only [F, constLinearForm, separateGaussianSum, Option.elim_none, Option.elim_some]
    have hsum : (∑ x : Fin n, c (x : ℕ) * ξ (x : ℕ) i ω * η (x : ℕ) j ω) =
        ∑ x ∈ Finset.range n, c x * ξ x i ω * η x j ω :=
      Fin.sum_univ_eq_sum_range (fun x ↦ c x * ξ x i ω * η x j ω) n
    rw [hsum]
  rw [hintegrand]
  have hchange : ∫⁻ ω : Ω, F (V ω) ∂P =
      ∫⁻ z : (Fin n → ℝ) × (Option (Fin n) → ℝ), F z
        ∂((finGaussMeasure n).prod (optGaussMeasure n)) := by
    rw [← hVmap, lintegral_map hFmeas hVmeas]
  rw [hchange]
  exact lintegral_abs_constLinearForm_le s c hc n q hq

private lemma lintegral_abs_limit_const_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2)
    (q : ℕ) (hq : 1 ≤ q) (i j : ℕ) :
    let L : Ω → ℝ := fun ω ↦ limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
    ∫⁻ ω, ENNReal.ofReal (|L ω| ^ (2 * q)) ∂P
      ≤ ENNReal.ofReal (gaussMomentConst q ^ 2 * constVariance s c ^ q) := by
  intro L
  let f : ℕ → Ω → ENNReal := fun n ω ↦ ENNReal.ofReal
    (|separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω| ^ (2 * q))
  have hξmeas : ∀ k : ℕ, Measurable (fun ω : Ω ↦ ξ k i ω) :=
    fun k ↦ hG.measurable (Sum.inl (k, i))
  have hηmeas : ∀ k : ℕ, Measurable (fun ω : Ω ↦ η k j ω) :=
    fun k ↦ hG.measurable (Sum.inr (Sum.inl (k, j)))
  have hζmeas : Measurable (fun ω : Ω ↦ ζ i j ω) :=
    hG.measurable (Sum.inr (Sum.inr (i, j)))
  have hSmeas : ∀ n : ℕ, Measurable (fun ω : Ω ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) := by
    intro n
    dsimp only [separateGaussianSum]
    refine (hζmeas.const_mul s).add ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact ((hξmeas k).const_mul (c k)).mul (hηmeas k)
  have hfmeas : ∀ n : ℕ, Measurable (f n) := by
    intro n
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (hSmeas n)).pow_const (2 * q))
  have hsys := isSeparateGaussianSystem_const (P := P) hG s c hc
  have hconv : ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω)
      atTop (𝓝 x) := exists_ae_tendsto_separateGaussianSum hsys i j
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (ENNReal.ofReal (|L ω| ^ (2 * q)))) := by
    filter_upwards [hconv] with ω hω
    have hL : Tendsto (fun n ↦
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω)
        atTop (𝓝 (L ω)) := tendsto_nhds_limUnder hω
    have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (2 * q))) :=
      ENNReal.continuous_ofReal.comp (continuous_abs.pow (2 * q))
    exact hcont.tendsto (L ω) |>.comp hL
  have hliminf : ∫⁻ ω, ENNReal.ofReal (|L ω| ^ (2 * q)) ∂P =
      ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with ω hω
    exact (hω.liminf_eq).symm
  rw [hliminf]
  refine (lintegral_liminf_le hfmeas).trans ?_
  have hbound : ∀ n : ℕ, ∫⁻ ω, f n ω ∂P ≤
      ENNReal.ofReal (gaussMomentConst q ^ 2 * constVariance s c ^ q) :=
    fun n ↦ lintegral_abs_separateGaussianSum_const_le hG s c hc n q hq i j
  refine Filter.liminf_le_of_le (hf := by isBoundedDefault) ?_
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hbound n)

/-- The even moments of the entries of a Gaussian array with constant coefficients `s` and `c` are
bounded by a power of the variance `s ^ 2 + ∑' k, c k ^ 2`, with a constant which depends only on
the order of the moment. -/
theorem exists_forall_lintegral_abs_limit_const_pow_le (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} {_m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ η ζ : ℕ → ℕ → Ω → ℝ},
      IsStandardGaussianFamily
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P →
      ∀ (s : ℝ) (c : ℕ → ℝ), (Summable fun k ↦ c k ^ 2) → ∀ i j : ℕ,
        ∫⁻ ω, ENNReal.ofReal (|limUnder atTop fun n ↦
          separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω| ^ (2 * q)) ∂P ≤
          ENNReal.ofReal (C * (s ^ 2 + ∑' k, c k ^ 2) ^ q) :=
  ⟨gaussMomentConst q ^ 2, sq_nonneg _, fun hG s c hc i j ↦ lintegral_abs_limit_const_le hG s c hc q hq i j⟩

/-- A power of `|x|` is bounded by one plus any even power of larger exponent. -/
lemma abs_rpow_le_one_add_abs_pow (x : ℝ) {p : ℝ} (hp : 0 < p)
    {q : ℕ} (hpq : p ≤ 2 * (q : ℝ)) :
    |x| ^ p ≤ 1 + |x| ^ (2 * q) := by
  rcases le_total |x| 1 with hx | hx
  · calc
      |x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hp.le
      _ ≤ 1 + |x| ^ (2 * q) := le_add_of_nonneg_right (by positivity)
  · have hpow : |x| ^ p ≤ |x| ^ (2 * q) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx hpq
      rw [← Real.rpow_natCast]
      convert h using 1; norm_num
    linarith

/-- The entries of a Gaussian array with constant square-summable coefficients have finite absolute
moments of all orders `p > 0`. -/
lemma integrable_abs_rpow_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2)
    {p : ℝ} (hp : 0 < p) (i j : ℕ) :
    let L : Ω → ℝ := fun ω ↦ limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
    Integrable (fun ω ↦ |L ω| ^ p) P := by
  intro L
  let q : ℕ := ⌈p / 2⌉₊
  have hq : 1 ≤ q := Nat.ceil_pos.2 (by positivity)
  have hpq : p ≤ 2 * (q : ℝ) := by
    have h := Nat.le_ceil (p / 2)
    dsimp only [q]
    linarith
  have hξmeas : ∀ k : ℕ, Measurable (fun ω : Ω ↦ ξ k i ω) :=
    fun k ↦ hG.measurable (Sum.inl (k, i))
  have hηmeas : ∀ k : ℕ, Measurable (fun ω : Ω ↦ η k j ω) :=
    fun k ↦ hG.measurable (Sum.inr (Sum.inl (k, j)))
  have hζmeas : Measurable (fun ω : Ω ↦ ζ i j ω) :=
    hG.measurable (Sum.inr (Sum.inr (i, j)))
  have hSmeas : ∀ n : ℕ, Measurable (fun ω : Ω ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) := by
    intro n
    dsimp only [separateGaussianSum]
    refine (hζmeas.const_mul s).add ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact ((hξmeas k).const_mul (c k)).mul (hηmeas k)
  have hLmeas : Measurable L :=
    (StronglyMeasurable.limUnder fun n ↦ (hSmeas n).stronglyMeasurable).measurable
  have hpowMeas : Measurable (fun ω ↦ |L ω| ^ (2 * q)) := by
    fun_prop
  have hbound := lintegral_abs_limit_const_le hG s c hc q hq i j
  have hfin : ∫⁻ ω, ENNReal.ofReal (|L ω| ^ (2 * q)) ∂P < ∞ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hEven : Integrable (fun ω ↦ |L ω| ^ (2 * q)) P := by
    refine ⟨hpowMeas.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ by positivity)).2 hfin
  refine (hEven.add (integrable_const 1)).mono'
    (show AEStronglyMeasurable (fun ω ↦ |L ω| ^ p) P by fun_prop)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  simpa [add_comm] using abs_rpow_le_one_add_abs_pow (L ω) hp hpq

end Kallenberg.Internal.Exchangeability
