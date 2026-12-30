/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LimitTheorems.Attraction
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Kallenberg.Internal.Exchangeability.RotatableGaussianVectors
public import Kallenberg.Internal.Exchangeability.RotatableJointSums
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Characteristic functions of quadratic forms in Gaussian variables

* `formChar`: the characteristic function of a centered quadratic form `∑ K_st (x_s x_t - δ_st)` in
  independent standard Gaussian variables, and its bounds;
* `tensorMatrix`: the forms whose matrix is a tensor product `T ⊗ B`;
* `IsReducedMatrix`: the matrices `B` for which `B Bᵗ + Bᵗ B` is diagonal with decreasing entries,
  and the limits of the characteristic functions of the forms `T ⊗ B` for such matrices.

Used for the representation of jointly rotatable arrays ([kallenberg2021], Theorem 28.19 (ii)). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-! ### The characteristic function of a centered quadratic form -/

section QuadraticForms

/-- The characteristic function of `g² - 1`, for a standard Gaussian variable `g`. -/
private noncomputable def sqFactor (l : ℝ) : ℂ := ∫ y, Complex.exp (((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1

private lemma norm_sqFactor_le_one (l : ℝ) : ‖sqFactor l‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)).trans (by simp)

private lemma norm_sqFactor_pow_four (l : ℝ) : ‖sqFactor l‖ ^ 4 = (1 + 4 * l ^ 2)⁻¹ := by
  have hb : 0 < ((1 / 2 : ℂ) - l * Complex.I).re := by simp
  have h1 : sqFactor l = ((√(2 * Real.pi))⁻¹ : ℝ) * Complex.exp (((-l : ℝ) : ℂ) * Complex.I) * (Real.pi / ((1 / 2 : ℂ) - l * Complex.I)) ^ (1 / 2 : ℂ) := by
    rw [← integral_gaussian_complex hb, sqFactor, integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul]
    push_cast
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have h2 : ‖(1 / 2 : ℂ) - l * Complex.I‖ ^ 2 = 1 / 4 + l ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hne : (Real.pi : ℂ) / ((1 / 2 : ℂ) - l * Complex.I) ≠ 0 := by
    refine div_ne_zero (by exact_mod_cast Real.pi_ne_zero) fun h ↦ ?_
    rw [h] at hb
    simp at hb
  have h3 : ‖((Real.pi : ℂ) / ((1 / 2 : ℂ) - l * Complex.I)) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖(Real.pi : ℂ) / ((1 / 2 : ℂ) - l * Complex.I)‖ := by
    rw [← norm_pow, ← Complex.cpow_nat_mul]
    norm_num
  rw [h1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, mul_pow, show 4 = 2 * 2 from rfl, pow_mul ‖_ ^ _‖, h3,
    norm_div, div_pow, h2, Real.norm_eq_abs, pow_mul, sq_abs, inv_pow, Real.sq_sqrt (by positivity), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The factor is a Gaussian up to an error of the third order. -/
private lemma exists_norm_sqFactor_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, ‖sqFactor l - ((Real.exp (-l ^ 2) : ℝ) : ℂ)‖ ≤ (C * |l| + l ^ 2 / 2) * l ^ 2 := by
  have hpow : ∀ k : ℕ, MemLp (fun y : ℝ ↦ y ^ 2 - 1) k (gaussianReal 0 1) := fun k ↦ by
    have h1 : MemLp (fun y : ℝ ↦ y) ((2 * k : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (μ := 0) (v := 1) _ (ENNReal.natCast_ne_top _)
    have h2 : MemLp (fun y : ℝ ↦ y * y) k (gaussianReal 0 1) := h1.fun_mul h1 (hpqr := ⟨by
      push_cast
      rw [ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩)
    refine (h2.sub (memLp_const (1 : ℝ))).ae_eq (.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, sq]
  have hint : ∀ k : ℕ, Integrable (fun y : ℝ ↦ (y ^ 2 - 1) ^ k) (gaussianReal 0 1) := fun k ↦ by
    rcases k with _ | k
    · simp
    · refine ((hpow (k + 1)).integrable_norm_pow (by simp)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y ↦ ?_)
      rw [norm_pow]
  have hint3 : Integrable (fun y : ℝ ↦ |y ^ 2 - 1| ^ 3) (gaussianReal 0 1) := (hpow 3).integrable_norm_pow (by simp)
  have i1 : Integrable (fun y : ℝ ↦ y ^ 2 - 1) (gaussianReal 0 1) := by simpa using hint 1
  have i2 : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    refine (i1.add (integrable_const (1 : ℝ))).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have i4 : Integrable (fun y : ℝ ↦ y ^ 4) (gaussianReal 0 1) := by
    refine (((hint 2).add (i2.const_mul 2)).sub (integrable_const 1)).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have e2 : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h1
    simpa using h1
  have m1 : ∫ y, (y ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub i2 (integrable_const _), e2]
    simp
  have m2 : ∫ y, (y ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have : ∀ y : ℝ, (y ^ 2 - 1) ^ 2 = y ^ 4 - 2 * y ^ 2 + 1 := fun y ↦ by ring
    simp_rw [this]
    have i5 : Integrable (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2) (gaussianReal 0 1) := i4.sub (i2.const_mul 2)
    rw [integral_add i5 (integrable_const _), integral_sub i4 (i2.const_mul 2), integral_const_mul, e2,
      integral_pow_four_gaussianReal]
    norm_num
  refine ⟨(∫ y, |y ^ 2 - 1| ^ 3 ∂gaussianReal 0 1) / 6, div_nonneg (integral_nonneg fun _ ↦ by positivity) (by norm_num), fun l ↦ ?_⟩
  have h1 : ‖sqFactor l - ((1 - l ^ 2 : ℝ) : ℂ)‖ ≤ (∫ y, |y ^ 2 - 1| ^ 3 ∂gaussianReal 0 1) / 6 * |l| * l ^ 2 := by
    have j0 : Integrable (fun y : ℝ ↦ Complex.exp (((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have j1 : Integrable (fun y : ℝ ↦ ((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I) (gaussianReal 0 1) := (i1.const_mul l).ofReal.mul_const _
    have j2 : Integrable (fun y : ℝ ↦ (((l * (y ^ 2 - 1)) ^ 2 / 2 : ℝ) : ℂ)) (gaussianReal 0 1) := by
      have h3 : ∀ y : ℝ, (l * (y ^ 2 - 1)) ^ 2 / 2 = l ^ 2 / 2 * (y ^ 2 - 1) ^ 2 := fun y ↦ by ring
      simp_rw [h3]
      exact ((hint 2).const_mul (l ^ 2 / 2)).ofReal
    have h2 : sqFactor l - ((1 - l ^ 2 : ℝ) : ℂ) = ∫ y, (Complex.exp (((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I) - 1 -
        ((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I + (((l * (y ^ 2 - 1)) ^ 2 / 2 : ℝ) : ℂ)) ∂gaussianReal 0 1 := by
      have j3 : Integrable (fun y : ℝ ↦ Complex.exp (((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I) - 1) (gaussianReal 0 1) := j0.sub (integrable_const _)
      have j4 : Integrable (fun y : ℝ ↦ Complex.exp (((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I) - 1 - ((l * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I)
        (gaussianReal 0 1) := j3.sub j1
      rw [integral_add j4 j2, integral_sub j3 j1,
        integral_sub j0 (integrable_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_const_mul, m1]
      have : ∫ y, (l * (y ^ 2 - 1)) ^ 2 / 2 ∂gaussianReal 0 1 = l ^ 2 := by
        have h3 : ∀ y : ℝ, (l * (y ^ 2 - 1)) ^ 2 / 2 = l ^ 2 / 2 * (y ^ 2 - 1) ^ 2 := fun y ↦ by ring
        simp_rw [h3]
        rw [integral_const_mul, m2]
        ring
      rw [this, sqFactor]
      simp
      ring
    rw [h2]
    have h4 : (∫ y, |y ^ 2 - 1| ^ 3 ∂gaussianReal 0 1) / 6 * |l| * l ^ 2 = ∫ y, |l| ^ 3 / 6 * |y ^ 2 - 1| ^ 3 ∂gaussianReal 0 1 := by
      rw [integral_const_mul, ← sq_abs l]
      ring
    rw [h4]
    refine norm_integral_le_of_norm_le (hint3.const_mul _) (.of_forall fun y ↦ ?_)
    refine (Kallenberg.Internal.LimitTheorems.norm_exp_sub_one_sub_add_le _).trans (le_of_eq ?_)
    rw [abs_mul]
    ring
  have h5 : |Real.exp (-l ^ 2) - (1 - l ^ 2)| ≤ l ^ 2 / 2 * l ^ 2 := by
    have hu := sq_nonneg l
    have h1 := Real.add_one_le_exp (-l ^ 2)
    have h2 := Real.quadratic_le_exp_of_nonneg hu
    have h3 : Real.exp (-l ^ 2) * Real.exp (l ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-l ^ 2)
    have h5 : Real.exp (-l ^ 2) * (1 + l ^ 2 + (l ^ 2) ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
    rw [abs_of_nonneg (by linarith)]
    by_contra h
    push Not at h
    have h6 : (1 - l ^ 2 + (l ^ 2) ^ 2 / 2) * (1 + l ^ 2 + (l ^ 2) ^ 2 / 2) < Real.exp (-l ^ 2) * (1 + l ^ 2 + (l ^ 2) ^ 2 / 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    nlinarith [sq_nonneg ((l ^ 2) ^ 2)]
  calc ‖sqFactor l - ((Real.exp (-l ^ 2) : ℝ) : ℂ)‖
      = ‖(sqFactor l - ((1 - l ^ 2 : ℝ) : ℂ)) - ((Real.exp (-l ^ 2) - (1 - l ^ 2) : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ (∫ y, |y ^ 2 - 1| ^ 3 ∂gaussianReal 0 1) / 6 * |l| * l ^ 2 + l ^ 2 / 2 * l ^ 2 := by
        refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
        rw [Complex.norm_real]
        exact h5
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι]

/-- The centered quadratic form `∑ K_st (x_s x_t - δ_st)`, over a finite set of indices. -/
def centeredForm (S : Finset ι) (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t - if s = t then 1 else 0)

/-- The characteristic function of a centered quadratic form of a standard Gaussian vector. -/
noncomputable def formChar (S : Finset ι) (K : ι → ι → ℝ) : ℂ := ∫ x, Complex.exp ((centeredForm S K x : ℂ) * Complex.I) ∂stdGaussianInfinitePi ι

/-- The square norm of the symmetric part of a finite matrix. -/
noncomputable def symmNorm (S : Finset ι) (K : ι → ι → ℝ) : ℝ := ∑ s ∈ S, ∑ t ∈ S, ((K s t + K t s) / 2) ^ 2

/-- A centered quadratic form is measurable. -/
@[local fun_prop]
lemma measurable_centeredForm (S : Finset ι) (K : ι → ι → ℝ) : Measurable (centeredForm S K) := by
  unfold centeredForm
  fun_prop

/-- The diagonalization of a centered quadratic form. -/
private lemma exists_formChar_eq_prod (S : Finset ι) (K : ι → ι → ℝ) :
    ∃ l : S → ℝ, formChar S K = ∏ k, sqFactor (l k) ∧ ∑ k, l k ^ 2 = symmNorm S K ∧
      ∀ ε : ℝ, (∀ x : ι → ℝ, |∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t)| ≤ ε * ∑ s ∈ S, x s ^ 2) → ∀ k, |l k| ≤ ε := by
  let H : Matrix S S ℝ := Matrix.of fun s t ↦ (K s t + K t s) / 2
  have hH : H.IsHermitian := by
    ext s t
    simp [H, add_comm]
  let W : Matrix S S ℝ := hH.eigenvectorUnitary
  let l := hH.eigenvalues
  have hW : W.transpose * W = 1 := (Matrix.mem_orthogonalGroup_iff' S ℝ).1 hH.eigenvectorUnitary.2
  have hW' : W * W.transpose = 1 := (Matrix.mem_orthogonalGroup_iff S ℝ).1 hH.eigenvectorUnitary.2
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hs' : H = W * Matrix.diagonal l * W.transpose := hs
  have hHe : ∀ s t, H s t = ∑ k, W s k * l k * W t k := fun s t ↦ by
    have h1 := congrFun (congrFun hs' s) t
    rw [Matrix.mul_apply] at h1
    simpa only [Matrix.mul_diagonal, Matrix.transpose_apply] using h1
  have hWc : ∀ k k', ∑ s, W s k * W s k' = if k = k' then 1 else 0 := fun k k' ↦ by
    have := congrFun (congrFun hW k) k'
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this
  have hsym : ∀ x : ι → ℝ, ∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t) = ∑ s : S, ∑ t : S, H s t * (x s * x t) := fun x ↦ by
    have h1 : ∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t) = ∑ s ∈ S, ∑ t ∈ S, K t s * (x s * x t) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have h2 : ∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t) = ∑ s ∈ S, ∑ t ∈ S, (K s t + K t s) / 2 * (x s * x t) := by
      have h3 : ∑ s ∈ S, ∑ t ∈ S, (K s t + K t s) / 2 * (x s * x t) =
          (∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t) + ∑ s ∈ S, ∑ t ∈ S, K t s * (x s * x t)) / 2 := by
        simp only [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      rw [h3, ← h1]
      ring
    rw [h2, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_coe_sort S fun t ↦ (K s t + K t s) / 2 * (x s * x t)).symm
  have hdiag : ∀ x : S → ℝ, ∑ s : S, ∑ t : S, H s t * (x s * x t) = ∑ k, l k * (∑ s, W s k * x s) ^ 2 := fun x ↦ by
    have e1 : ∑ s : S, ∑ t : S, H s t * (x s * x t) = Matrix.vecMul x (W * Matrix.diagonal l * W.transpose) ⬝ᵥ x := by
      rw [← hs']
      simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    rw [e1, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.vecMul_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.vecMul, dotProduct, mul_comm (W _ k)]
      ring
  have htr : ∑ s, H s s = ∑ k, l k := by
    have h1 : H.trace = (Matrix.diagonal l).trace := by rw [hs', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq] using h1
  have hsq : ∑ k, l k ^ 2 = symmNorm S K := by
    have h1 : (H * H).trace = (Matrix.diagonal fun k ↦ l k ^ 2).trace := by
      have h2 : H * H = W * (Matrix.diagonal fun k ↦ l k ^ 2) * W.transpose := by
        calc H * H = (W * Matrix.diagonal l * W.transpose) * (W * Matrix.diagonal l * W.transpose) := by rw [← hs']
          _ = W * Matrix.diagonal l * (W.transpose * W) * Matrix.diagonal l * W.transpose := by simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hW, Matrix.mul_one, Matrix.mul_assoc W, Matrix.diagonal_mul_diagonal]
              simp only [sq]
      rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply] at h1
    rw [← h1, symmNorm, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [H, Matrix.of_apply]
    ring
  refine ⟨l, ?_, hsq, fun ε hε k ↦ ?_⟩
  · have hform : ∀ x : ι → ℝ, centeredForm S K x = ∑ k, l k * ((∑ s : S, W s k * x s) ^ 2 - 1) := fun x ↦ by
      have h1 : centeredForm S K x = ∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t) - ∑ s ∈ S, K s s := by
        rw [centeredForm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hs, ite_true]
      have h2 : ∑ s ∈ S, K s s = ∑ k, l k := by
        rw [← htr, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [H]
      rw [h1, h2, hsym, hdiag fun s ↦ x s, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    let G : (S → ℝ) → ℂ := fun y ↦ ∏ k, Complex.exp (((l k * (y k ^ 2 - 1) : ℝ) : ℂ) * Complex.I)
    have hG : Measurable G := by fun_prop
    have hm : Measurable fun (y : S → ℝ) (k : S) ↦ ∑ s, W.transpose k s * y s := by fun_prop
    have h3 : formChar S K = ∫ x, G (fun k ↦ ∑ s : S, W.transpose k s * x s) ∂stdGaussianInfinitePi ι := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [hform, G, Matrix.transpose_apply]
      rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
    refine h3.trans ((integral_stdGaussianInfinitePi_comp (p := fun s : S ↦ (s : ι)) Subtype.val_injective (hG.comp hm)).trans ?_)
    have h4 := integral_map (μ := stdGaussianPi S) hm.aemeasurable (f := G) hG.aestronglyMeasurable
    rw [stdGaussianPi_map_orthogonal W.transpose (by rw [Matrix.transpose_transpose]; exact hW)] at h4
    refine h4.symm.trans ?_
    exact integral_fintype_prod_eq_prod (μ := fun _ : S ↦ gaussianReal 0 1) fun (k : S) (y : ℝ) ↦
      Complex.exp (((l k * (y ^ 2 - 1) : ℝ) : ℂ) * Complex.I)
  · let x : ι → ℝ := fun s ↦ if h : s ∈ S then W ⟨s, h⟩ k else 0
    have hx : ∀ s : S, x s = W s k := fun s ↦ by simp [x]
    have h1 := hε x
    have h2 : ∑ s ∈ S, x s ^ 2 = 1 := by
      rw [← Finset.sum_coe_sort S]
      simp only [hx]
      simpa [sq] using hWc k k
    rw [hsym, hdiag fun s ↦ x s, h2, mul_one] at h1
    simp only [hx, hWc] at h1
    simpa using h1

/-- The characteristic function of a centered quadratic form is bounded by one. -/
lemma norm_formChar_le_one (S : Finset ι) (K : ι → ι → ℝ) : ‖formChar S K‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)).trans (by simp)

/-- The characteristic function of a centered form is small if the form is large. -/
lemma norm_formChar_pow_four_le (S : Finset ι) (K : ι → ι → ℝ) : ‖formChar S K‖ ^ 4 ≤ (1 + 4 * symmNorm S K)⁻¹ := by
  obtain ⟨l, h1, h2, -⟩ := exists_formChar_eq_prod S K
  have h3 : ∀ s : Finset S, 1 + 4 * ∑ k ∈ s, l k ^ 2 ≤ ∏ k ∈ s, (1 + 4 * l k ^ 2) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h4 : 0 ≤ ∑ k ∈ s, l k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (l a), mul_nonneg (sq_nonneg (l a)) h4]
  rw [h1, norm_prod, ← Finset.prod_pow]
  simp_rw [norm_sqFactor_pow_four]
  rw [Finset.prod_inv_distrib, ← h2]
  exact inv_anti₀ (by have := h3 ∅; positivity) (h3 _)

/-- The characteristic function of a centered form of small operator norm is almost Gaussian. -/
private lemma exists_norm_formChar_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ι) (K : ι → ι → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ x : ι → ℝ, |∑ s ∈ S, ∑ t ∈ S, K s t * (x s * x t)| ≤ ε * ∑ s ∈ S, x s ^ 2) →
      ‖formChar S K - ((Real.exp (-symmNorm S K) : ℝ) : ℂ)‖ ≤ (C * ε + ε ^ 2 / 2) * symmNorm S K := by
  obtain ⟨C, hC, h⟩ := exists_norm_sqFactor_sub_le
  refine ⟨C, hC, fun S K ε hε hK ↦ ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := exists_formChar_eq_prod S K
  have h4 : ((Real.exp (-symmNorm S K) : ℝ) : ℂ) = ∏ k, ((Real.exp (-l k ^ 2) : ℝ) : ℂ) := by
    rw [← h2, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  rw [h1, h4]
  refine (Kallenberg.norm_prod_sub_prod_le_sum_norm_sub _ _ _ (fun k _ ↦ norm_sqFactor_le_one _) fun k _ ↦ ?_).trans ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (sq_nonneg _)
  · rw [← h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ (h (l k)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h5 := h3 ε hK k
    have h6 : l k ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    have h7 := mul_le_mul_of_nonneg_left h5 hC
    linarith

/-- The centered forms over disjoint sets of indices are independent. -/
private lemma formChar_mul (S S' : Finset ι) (hS : Disjoint S S') (K K' : ι → ι → ℝ) :
    ∫ x, Complex.exp (((centeredForm S K x + centeredForm S' K' x : ℝ) : ℂ) * Complex.I) ∂stdGaussianInfinitePi ι = formChar S K * formChar S' K' := by
  have hind := (isStandardGaussianFamily_stdGaussianInfinitePi ι).iIndepFun.indepFun_finset S S' hS fun i ↦ measurable_pi_apply i
  let F : (S : Finset ι) → (ι → ι → ℝ) → (S → ℝ) → ℂ := fun S K y ↦
    Complex.exp (((∑ s : S, ∑ t : S, K s t * (y s * y t - if s = t then 1 else 0) : ℝ) : ℂ) * Complex.I)
  have hF : ∀ S K, Measurable (F S K) := fun S K ↦ by fun_prop
  have hFe : ∀ S K x, F S K (fun s ↦ x s) = Complex.exp ((centeredForm S K x : ℂ) * Complex.I) := fun S K x ↦ by
    simp only [F, centeredForm]
    rw [← Finset.sum_coe_sort S]
    congr 3
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [Subtype.ext_iff]
  have h1 := (hind.comp (hF S K) (hF S' K')).integral_fun_mul_eq_mul_integral
    ((hF S K).comp (by fun_prop)).aestronglyMeasurable ((hF S' K').comp (by fun_prop)).aestronglyMeasurable
  simp only [Function.comp_def, hFe] at h1
  rw [formChar, formChar, ← h1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

end QuadraticForms

/-! ### Forms with a tensor product as matrix -/

section Tensor

attribute [local fun_prop] measurable_centeredForm

/-- The square norm of a finite block of a matrix. -/
def frobeniusSq (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ S, ∑ b ∈ S, B a b ^ 2

/-- The trace of the square of a finite block of a matrix. -/
def traceSq (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ S, ∑ b ∈ S, B a b * B b a

/-- The sum of the absolute values of the entries of a finite block of a matrix. -/
private def absSum (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ S, ∑ b ∈ S, |B a b|

/-- The matrix `T ⊗ B`, where the first index is the one of `B`. -/
def tensorMatrix (T B : ℕ → ℕ → ℝ) (s t : ℕ × ℕ) : ℝ := T s.2 t.2 * B s.1 t.1

/-- The square norm of a finite block of a matrix is nonnegative. -/
lemma frobeniusSq_nonneg (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : 0 ≤ frobeniusSq S B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma absSum_nonneg (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : 0 ≤ absSum S B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma sum_tens (S R : Finset ℕ) (F G : ℕ → ℕ → ℝ) :
    ∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, F s.2 t.2 * G s.1 t.1 = (∑ i ∈ R, ∑ j ∈ R, F i j) * ∑ a ∈ S, ∑ b ∈ S, G a b := by
  simp only [Finset.sum_product]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul_sum]

/-- The square norm of the symmetric part of a tensor product. -/
lemma symmNorm_tensorMatrix (S R : Finset ℕ) (T B : ℕ → ℕ → ℝ) :
    symmNorm (S ×ˢ R) (tensorMatrix T B) = (frobeniusSq R T * frobeniusSq S B + traceSq R T * traceSq S B) / 2 := by
  have h1 := sum_tens S R (fun i j ↦ T i j ^ 2) fun a b ↦ B a b ^ 2
  have h2 := sum_tens S R (fun i j ↦ T j i ^ 2) fun a b ↦ B b a ^ 2
  have h3 := sum_tens S R (fun i j ↦ T i j * T j i) fun a b ↦ B a b * B b a
  rw [Finset.sum_comm (s := R), Finset.sum_comm (s := S) (t := S)] at h2
  rw [frobeniusSq, frobeniusSq, traceSq, traceSq, ← h3]
  have h4 : ∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, ((tensorMatrix T B s t + tensorMatrix T B t s) / 2) ^ 2 =
      (∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, T s.2 t.2 ^ 2 * B s.1 t.1 ^ 2 + ∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, T t.2 s.2 ^ 2 * B t.1 s.1 ^ 2) / 4 +
        (∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, T s.2 t.2 * T t.2 s.2 * (B s.1 t.1 * B t.1 s.1)) / 2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp only [tensorMatrix]; ring
  rw [symmNorm, h4, h1, h2]
  ring

private lemma sum_tens_mul (S R : Finset ℕ) (T B : ℕ → ℕ → ℝ) (y : ℕ × ℕ → ℕ × ℕ → ℝ) :
    ∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, tensorMatrix T B s t * y s t = ∑ i ∈ R, ∑ j ∈ R, T i j * ∑ a ∈ S, ∑ b ∈ S, B a b * y (a, i) (b, j) := by
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [tensorMatrix]; ring

/-- The centered quadratic form of a tensor product `T ⊗ B` is a linear combination of centered
double sums with coefficients `T`. -/
lemma centeredForm_tensorMatrix (S R : Finset ℕ) (T B : ℕ → ℕ → ℝ) (x : ℕ × ℕ → ℝ) :
    centeredForm (S ×ˢ R) (tensorMatrix T B) x =
      ∑ i ∈ R, ∑ j ∈ R, T i j * ∑ a ∈ S, ∑ b ∈ S, B a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0) := by
  rw [centeredForm, sum_tens_mul S R T B fun s t ↦ x s * x t - if s = t then 1 else 0]
  simp only [Prod.mk.injEq, and_comm]

/-- A finite centered double sum with coefficients `D` is square-integrable, with second moment at
most `4 ∑ D_ab²`. -/
lemma memLp_and_integral_sq_centered_double_sum_le (N : ℕ) (D : ℕ → ℕ → ℝ) (i j : ℕ) :
    MemLp (fun x : ℕ × ℕ → ℝ ↦ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, D a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0)) 2
      (stdGaussianInfinitePi (ℕ × ℕ)) ∧
    ∫ x, (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, D a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0)) ^ 2 ∂stdGaussianInfinitePi (ℕ × ℕ) ≤
      4 * frobeniusSq (Finset.range N) D := by
  let c : ℕ → ℕ → ℝ := fun a b ↦ if a < N ∧ b < N then D a b else 0
  have hc0 : ∀ t : ℕ × ℕ, t ∉ Finset.range N ×ˢ Finset.range N → c t.1 t.2 ^ 2 = 0 := fun t ht ↦ by
    have : ¬ (t.1 < N ∧ t.2 < N) := by simpa using ht
    simp [c, this]
  have hc : Summable fun t : ℕ × ℕ ↦ c t.1 t.2 ^ 2 := summable_of_ne_finset_zero hc0
  obtain ⟨L, hL, hL2, hLt⟩ := exists_limit_and_tail_sq_joint_sum_of_summable_sq (ξ := fun h k (x : ℕ × ℕ → ℝ) ↦ x (h, k))
    (isStandardGaussianFamily_stdGaussianInfinitePi (ℕ × ℕ)) hc i j
  have hsum : ∀ n, N ≤ n → ∀ x : ℕ × ℕ → ℝ, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, D a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0) := fun n hn x ↦ by
    symm
    refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans (Finset.sum_subset (Finset.range_mono hn) fun a _ ha ↦ ?_)
    · refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans (Finset.sum_subset (Finset.range_mono hn) fun b _ hb ↦ ?_)
      · simp only [c, Finset.mem_range.1 ha, Finset.mem_range.1 hb, and_self, ite_true]
      · simp only [c, show ¬ b < N by simpa using hb, and_false, ite_false, zero_mul]
    · simp only [c, show ¬ a < N by simpa using ha, false_and, ite_false, zero_mul, Finset.sum_const_zero]
  have hae : L =ᵐ[stdGaussianInfinitePi (ℕ × ℕ)] fun x ↦ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, D a b * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0) := by
    filter_upwards [hL] with x hx
    refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hsum n hn x).symm
  refine ⟨hL2.ae_eq hae, ?_⟩
  have h1 := hLt 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_le, ite_true] at h1
  rw [tsum_eq_sum hc0, Finset.sum_product] at h1
  have h2 : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, c a b ^ 2 = frobeniusSq (Finset.range N) D :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      simp only [c, Finset.mem_range.1 ha, Finset.mem_range.1 hb, and_self, ite_true]
  rw [h2] at h1
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
  filter_upwards [hae] with x hx
  rw [hx]

/-- Comparison of the characteristic functions of two centered forms. -/
private lemma norm_formChar_tens_sub_le (N m : ℕ) (T B B' : ℕ → ℕ → ℝ) :
    ‖formChar (Finset.range N ×ˢ Finset.range m) (tensorMatrix T B) - formChar (Finset.range N ×ˢ Finset.range m) (tensorMatrix T B')‖ ≤
      absSum (Finset.range m) T * (2 * √(frobeniusSq (Finset.range N) fun a b ↦ B a b - B' a b)) := by
  let q : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun i j x ↦
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (B a b - B' a b) * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0)
  set F := frobeniusSq (Finset.range N) fun a b ↦ B a b - B' a b with hF
  have hF0 : 0 ≤ F := frobeniusSq_nonneg _ _
  have hq : ∀ i j, MemLp (q i j) 2 (stdGaussianInfinitePi (ℕ × ℕ)) := fun i j ↦ (memLp_and_integral_sq_centered_double_sum_le N (fun a b ↦ B a b - B' a b) i j).1
  have hq1 : ∀ i j, Integrable (fun x ↦ |q i j x|) (stdGaussianInfinitePi (ℕ × ℕ)) := fun i j ↦ ((hq i j).integrable one_le_two).abs
  have hqi : ∀ i j, ∫ x, |q i j x| ∂stdGaussianInfinitePi (ℕ × ℕ) ≤ 2 * √F := fun i j ↦ by
    have h1 : MemLp (fun x ↦ |q i j x|) 2 (stdGaussianInfinitePi (ℕ × ℕ)) := (hq i j).abs
    have h2 := variance_nonneg (fun x ↦ |q i j x|) (stdGaussianInfinitePi (ℕ × ℕ))
    rw [variance_eq_sub h1] at h2
    have h3 : ∫ x, ((fun x ↦ |q i j x|) ^ 2) x ∂stdGaussianInfinitePi (ℕ × ℕ) ≤ 4 * F := by
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x ↦ ?_))) (memLp_and_integral_sq_centered_double_sum_le N (fun a b ↦ B a b - B' a b) i j).2
      simp only [Pi.pow_apply, sq_abs]
      rfl
    have h4 : (∫ x, |q i j x| ∂stdGaussianInfinitePi (ℕ × ℕ)) ^ 2 ≤ (2 * √F) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF0]
      linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))
  have hdiff : ∀ x, centeredForm (Finset.range N ×ˢ Finset.range m) (tensorMatrix T B) x - centeredForm (Finset.range N ×ˢ Finset.range m) (tensorMatrix T B') x =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * q i j x := fun x ↦ by
    simp only [centeredForm_tensorMatrix, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_mul]
    rfl
  have hint : ∀ K : ℕ × ℕ → ℕ × ℕ → ℝ, Integrable (fun x ↦ Complex.exp ((centeredForm (Finset.range N ×ˢ Finset.range m) K x : ℂ) * Complex.I))
      (stdGaussianInfinitePi (ℕ × ℕ)) := fun K ↦
    (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [formChar, formChar, ← integral_sub (hint _) (hint _)]
  have hbi : Integrable (fun x ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, |T i j| * |q i j x|) (stdGaussianInfinitePi (ℕ × ℕ)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hq1 i j).const_mul _
  refine (norm_integral_le_of_norm_le hbi (.of_forall fun x ↦ ?_)).trans ?_
  · have h1 : ∀ u v : ℝ, ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I)‖ ≤ |u - v| := fun u v ↦ by
      have e : Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I) =
          Complex.exp ((v : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (h1 _ _).trans ?_
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [abs_mul]
  · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hq1 i j).const_mul _, absSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hq1 i j).const_mul _, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hqi i j) (abs_nonneg _)

/-- The operator bound for a tensor product. -/
private lemma abs_form_tens_le (S R : Finset ℕ) (T B : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v : ℕ → ℝ, |∑ a ∈ S, ∑ b ∈ S, B a b * (u a * v b)| ≤ ε * ((∑ a ∈ S, u a ^ 2 + ∑ a ∈ S, v a ^ 2) / 2)) (x : ℕ × ℕ → ℝ) :
    |∑ s ∈ S ×ˢ R, ∑ t ∈ S ×ˢ R, tensorMatrix T B s t * (x s * x t)| ≤ absSum R T * ε * ∑ s ∈ S ×ˢ R, x s ^ 2 := by
  have h2 : ∀ i ∈ R, ∑ a ∈ S, x (a, i) ^ 2 ≤ ∑ s ∈ S ×ˢ R, x s ^ 2 := fun i hi ↦ by
    rw [Finset.sum_product_right]
    exact Finset.single_le_sum (f := fun i ↦ ∑ a ∈ S, x (a, i) ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi
  rw [sum_tens_mul S R T B fun s t ↦ x s * x t, absSum, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((h (fun a ↦ x (a, i)) fun b ↦ x (b, j)).trans (mul_le_mul_of_nonneg_left ?_ hε)) (abs_nonneg _)
  linarith [h2 i hi, h2 j hj]

/-- The splitting of a sum over a square of indices. -/
private lemma sum_range_split {M N : ℕ} (hMN : M ≤ N) (G : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, G a b = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, G a b +
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico M N, (G a b + G b a) + ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, G a b := by
  have h1 : ∀ g : ℕ → ℝ, ∑ b ∈ Finset.range N, g b = ∑ b ∈ Finset.range M, g b + ∑ b ∈ Finset.Ico M N, g b := fun g ↦
    (Finset.sum_range_add_sum_Ico g hMN).symm
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.Ico M N) (t := Finset.range M)]
  ring

/-- The matrix with a square block and a complementary square block. -/
private def blockMat (M : ℕ) (A B : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := if a < M ∧ b < M then A a b else if M ≤ a ∧ M ≤ b then B a b else 0

private lemma sum_blockMat {M N : ℕ} (hMN : M ≤ N) (A B : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ → ℝ) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, G a b (blockMat M A B a b) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, G a b (A a b) +
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico M N, (G a b 0 + G b a 0) + ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, G a b (B a b) := by
  rw [sum_range_split hMN]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [blockMat, ite_eq_left ⟨Finset.mem_range.1 ha, Finset.mem_range.1 hb⟩]
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Ico] at hb
      rw [blockMat, blockMat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ico] at ha hb
    rw [blockMat, ite_eq_right (by omega), ite_eq_left ⟨ha.1, hb.1⟩]

/-- The product formula for a block matrix. -/
private lemma formChar_tens_block {M N : ℕ} (hMN : M ≤ N) (R : Finset ℕ) (T A B : ℕ → ℕ → ℝ) :
    formChar (Finset.range N ×ˢ R) (tensorMatrix T (blockMat M A B)) =
      formChar (Finset.range M ×ˢ R) (tensorMatrix T A) * formChar (Finset.Ico M N ×ˢ R) (tensorMatrix T B) := by
  rw [← formChar_mul]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    congr 3
    simp only [centeredForm_tensorMatrix, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [sum_blockMat hMN A B fun a b y ↦ y * (x (a, i) * x (b, j) - if i = j ∧ a = b then 1 else 0)]
    simp
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

end Tensor

/-! ### Reduced matrices -/

section Reduced

/-- The diagonal entries of `B Bᵗ + Bᵗ B`, for a matrix `B` of order `N`. -/
def rowColNorm (N : ℕ) (B : ℕ → ℕ → ℝ) (a : ℕ) : ℝ := ∑ c ∈ Finset.range N, (B a c ^ 2 + B c a ^ 2)

/-- The matrix `B Bᵗ + Bᵗ B` is diagonal with decreasing entries, for the block of order `N` of `B`.
-/
structure IsReducedMatrix (N : ℕ) (B : ℕ → ℕ → ℝ) : Prop where
  off_diag : ∀ a < N, ∀ b < N, a ≠ b → ∑ c ∈ Finset.range N, (B a c * B b c + B c a * B c b) = 0
  anti : ∀ a b, a ≤ b → b < N → rowColNorm N B b ≤ rowColNorm N B a

variable {N : ℕ} {B : ℕ → ℕ → ℝ}

private lemma rowColNorm_nonneg (N : ℕ) (B : ℕ → ℕ → ℝ) (a : ℕ) : 0 ≤ rowColNorm N B a := Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma IsReducedMatrix.rowColNorm_le (h : IsReducedMatrix N B) {M : ℕ} (hM : M < N) : rowColNorm N B M ≤ 2 * frobeniusSq (Finset.range N) B / (M + 1) := by
  have h1 : ∑ a ∈ Finset.range N, rowColNorm N B a = 2 * frobeniusSq (Finset.range N) B := by
    simp only [rowColNorm, Finset.sum_add_distrib, frobeniusSq]
    rw [Finset.sum_comm (f := fun a c ↦ B c a ^ 2)]
    ring
  rw [le_div_iff₀ (by positivity), ← h1, mul_comm]
  calc ((M : ℝ) + 1) * rowColNorm N B M = ∑ a ∈ Finset.range (M + 1), rowColNorm N B M := by simp
    _ ≤ ∑ a ∈ Finset.range (M + 1), rowColNorm N B a := Finset.sum_le_sum fun a ha ↦ h.anti a M (by simpa [Nat.lt_succ_iff] using ha) hM
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun a _ _ ↦ rowColNorm_nonneg N B a

/-- The operator bound outside a square of indices. -/
private lemma IsReducedMatrix.sum_sq_add_sum_sq_le (h : IsReducedMatrix N B) (M : ℕ) (v : ℕ → ℝ) :
    ∑ c ∈ Finset.range N, (∑ b ∈ Finset.Ico M N, B c b * v b) ^ 2 + ∑ c ∈ Finset.range N, (∑ b ∈ Finset.Ico M N, B b c * v b) ^ 2 ≤
      rowColNorm N B M * ∑ b ∈ Finset.Ico M N, v b ^ 2 := by
  have h1 : ∑ c ∈ Finset.range N, (∑ b ∈ Finset.Ico M N, B c b * v b) ^ 2 + ∑ c ∈ Finset.range N, (∑ b ∈ Finset.Ico M N, B b c * v b) ^ 2 =
      ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, v a * v b * ∑ c ∈ Finset.range N, (B a c * B b c + B c a * B c b) := by
    have e : ∀ f : ℕ → ℝ, (∑ b ∈ Finset.Ico M N, f b) ^ 2 = ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, f a * f b := fun f ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp only [e, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have ha' := Finset.mem_Ico.1 ha
  rw [Finset.sum_eq_single a (fun b hb hba ↦ by rw [h.off_diag a ha'.2 b (Finset.mem_Ico.1 hb).2 hba.symm, mul_zero]) (fun h ↦ absurd ha h)]
  have h2 : ∑ c ∈ Finset.range N, (B a c * B a c + B c a * B c a) = rowColNorm N B a := Finset.sum_congr rfl fun c _ ↦ by ring
  rw [h2, ← sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.anti M a ha'.1 ha'.2) (sq_nonneg _)

private lemma IsReducedMatrix.abs_form_le (h : IsReducedMatrix N B) (M : ℕ) (u v : ℕ → ℝ) :
    |∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, B a b * (u a * v b)| ≤
      √(rowColNorm N B M) * ((∑ a ∈ Finset.Ico M N, u a ^ 2 + ∑ a ∈ Finset.Ico M N, v a ^ 2) / 2) := by
  set U := ∑ a ∈ Finset.Ico M N, u a ^ 2
  set V := ∑ a ∈ Finset.Ico M N, v a ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he := rowColNorm_nonneg N B M
  have h1 : ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, B a b * (u a * v b) = ∑ a ∈ Finset.Ico M N, u a * ∑ b ∈ Finset.Ico M N, B a b * v b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ∑ a ∈ Finset.Ico M N, (∑ b ∈ Finset.Ico M N, B a b * v b) ^ 2 ≤ rowColNorm N B M * V := by
    refine le_trans ?_ (h.sum_sq_add_sum_sq_le M v)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ Finset.mem_range.2 (Finset.mem_Ico.1 ha).2) fun _ _ _ ↦ sq_nonneg _) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [h1]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul_of_nonneg_left h2 hU).trans ?_)
  rw [mul_pow, Real.sq_sqrt he]
  nlinarith [mul_nonneg he (sq_nonneg (U - V))]

/-- The rows and columns of a reduced matrix have uniformly small tails. -/
private lemma IsReducedMatrix.sum_tail_le (h : IsReducedMatrix N B) (M : ℕ) {a : ℕ} (ha : a < N) :
    ∑ b ∈ Finset.Ico M N, B a b ^ 2 ≤ rowColNorm N B M ∧ ∑ b ∈ Finset.Ico M N, B b a ^ 2 ≤ rowColNorm N B M := by
  have key : ∀ w e : ℝ, 0 ≤ w → 0 ≤ e → w ^ 2 ≤ e * w → w ≤ e := fun w e hw he hwe ↦ by
    rcases hw.eq_or_lt with rfl | hw'
    · exact he
    · exact le_of_mul_le_mul_right (by rwa [sq] at hwe) hw'
  constructor
  · refine key _ _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (rowColNorm_nonneg _ _ _) (le_trans ?_ (h.sum_sq_add_sum_sq_le M fun b ↦ B a b))
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun c _ ↦ sq_nonneg (∑ b ∈ Finset.Ico M N, B c b * B a b)) (Finset.mem_range.2 ha))
    simp only [sq]
  · refine key _ _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (rowColNorm_nonneg _ _ _) (le_trans ?_ (h.sum_sq_add_sum_sq_le M fun b ↦ B b a))
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun c _ ↦ sq_nonneg (∑ b ∈ Finset.Ico M N, B b c * B b a)) (Finset.mem_range.2 ha))
    simp only [sq]

/-- The square norm of the two blocks outside the diagonal. -/
private def crossSum (M N : ℕ) (B : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico M N, (B a b ^ 2 + B b a ^ 2)

private lemma crossSum_nonneg (M N : ℕ) (B : ℕ → ℕ → ℝ) : 0 ≤ crossSum M N B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma frob_split {M : ℕ} (hM : M ≤ N) (B : ℕ → ℕ → ℝ) :
    frobeniusSq (Finset.range N) B = frobeniusSq (Finset.range M) B + crossSum M N B + frobeniusSq (Finset.Ico M N) B := sum_range_split hM _

private lemma IsReducedMatrix.crossSum_le (h : IsReducedMatrix N B) {M Q : ℕ} (hMQ : M ≤ Q) (hQ : Q < N) :
    crossSum M N B ≤ frobeniusSq (Finset.range Q) B - frobeniusSq (Finset.range M) B + M * (2 * rowColNorm N B Q) := by
  have h1 : crossSum M N B = crossSum M Q B + ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico Q N, (B a b ^ 2 + B b a ^ 2) := by
    rw [crossSum, crossSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_Ico_consecutive _ hMQ hQ.le).symm
  have h2 : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico Q N, (B a b ^ 2 + B b a ^ 2) ≤ ∑ a ∈ Finset.range M, 2 * rowColNorm N B Q := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have h3 := h.sum_tail_le Q (a := a) (by have := Finset.mem_range.1 ha; omega)
    rw [Finset.sum_add_distrib]
    linarith [h3.1, h3.2]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  linarith [frob_split hMQ B, frobeniusSq_nonneg (Finset.Ico M Q) B]

private lemma abs_twist_split_le {M : ℕ} (hM : M ≤ N) (B : ℕ → ℕ → ℝ) :
    |traceSq (Finset.range N) B - traceSq (Finset.range M) B - traceSq (Finset.Ico M N) B| ≤ crossSum M N B := by
  have h1 : traceSq (Finset.range N) B - traceSq (Finset.range M) B - traceSq (Finset.Ico M N) B =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico M N, (B a b * B b a + B b a * B a b) := by
    have : traceSq (Finset.range N) B = _ := sum_range_split hM fun a b ↦ B a b * B b a
    rw [this, traceSq, traceSq]
    ring
  rw [h1, crossSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (B a b - B b a), sq_nonneg (B a b + B b a)]

private lemma frob_add_twist (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : frobeniusSq S B + traceSq S B = ∑ a ∈ S, ∑ b ∈ S, (B a b + B b a) ^ 2 / 2 := by
  have h1 : frobeniusSq S B = ∑ a ∈ S, ∑ b ∈ S, B b a ^ 2 := Finset.sum_comm
  have h2 : frobeniusSq S B = (∑ a ∈ S, ∑ b ∈ S, B a b ^ 2 + ∑ a ∈ S, ∑ b ∈ S, B b a ^ 2) / 2 := by
    rw [← h1, frobeniusSq]
    ring
  rw [h2, traceSq]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma frob_sub_twist (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : frobeniusSq S B - traceSq S B = ∑ a ∈ S, ∑ b ∈ S, (B a b - B b a) ^ 2 / 2 := by
  have h1 : frobeniusSq S B = ∑ a ∈ S, ∑ b ∈ S, B b a ^ 2 := Finset.sum_comm
  have h2 : frobeniusSq S B = (∑ a ∈ S, ∑ b ∈ S, B a b ^ 2 + ∑ a ∈ S, ∑ b ∈ S, B b a ^ 2) / 2 := by
    rw [← h1, frobeniusSq]
    ring
  rw [h2, traceSq]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The trace of the square of a finite block of a matrix is bounded by its square norm. -/
lemma abs_traceSq_le (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : |traceSq S B| ≤ frobeniusSq S B := by
  have h1 := frob_add_twist S B
  have h2 := frob_sub_twist S B
  have h3 : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (B a b + B b a) ^ 2 / 2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have h4 : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (B a b - B b a) ^ 2 / 2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The sums of a nonnegative array over the squares `a, b < N` increase with `N`. -/
lemma monotone_sum_range_square {G : ℕ → ℕ → ℝ} (hG : ∀ a b, 0 ≤ G a b) : Monotone fun N ↦ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, G a b := by
  intro M N hMN
  dsimp only
  rw [sum_range_split hMN]
  have h1 : 0 ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.Ico M N, (G a b + G b a) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (hG _ _) (hG _ _)
  have h2 : 0 ≤ ∑ a ∈ Finset.Ico M N, ∑ b ∈ Finset.Ico M N, G a b := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hG _ _
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := fun a b ha hab ↦ by
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (-(b - a))
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
    nlinarith
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a]
    exact key b a hb h

/-- Comparison of the characteristic function of a reduced form with the one of its first block and
a Gaussian factor. -/
private lemma exists_norm_formChar_sub_mul_exp_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M m : ℕ) (T A B : ℕ → ℕ → ℝ) (K s₀ t₀ : ℝ), IsReducedMatrix N B → M < N →
    frobeniusSq (Finset.range N) B ≤ K → |t₀| ≤ s₀ →
      ‖formChar (Finset.range N ×ˢ Finset.range m) (tensorMatrix T B) - formChar (Finset.range M ×ˢ Finset.range m) (tensorMatrix T A) *
        ((Real.exp (-((frobeniusSq (Finset.range m) T * s₀ + traceSq (Finset.range m) T * t₀) / 2)) : ℝ) : ℂ)‖ ≤
          absSum (Finset.range m) T * (2 * √((frobeniusSq (Finset.range M) fun a b ↦ B a b - A a b) + crossSum M N B)) +
            (C * (absSum (Finset.range m) T * √(2 * K / (M + 1))) + (absSum (Finset.range m) T * √(2 * K / (M + 1))) ^ 2 / 2) *
              (frobeniusSq (Finset.range m) T * K) +
                (frobeniusSq (Finset.range m) T * |frobeniusSq (Finset.Ico M N) B - s₀| + |traceSq (Finset.range m) T| * |traceSq (Finset.Ico M N) B - t₀|) / 2 := by
  obtain ⟨C, hC, hform⟩ := exists_norm_formChar_sub_le (ι := ℕ × ℕ)
  refine ⟨C, hC, fun N M m T A B K s₀ t₀ hB hMN hK hst ↦ ?_⟩
  set R := Finset.range m
  set ab := absSum R T
  have hab : 0 ≤ ab := absSum_nonneg _ _
  have hτ : 0 ≤ frobeniusSq R T := frobeniusSq_nonneg _ _
  have hτ' := abs_traceSq_le R T
  set F := frobeniusSq (Finset.Ico M N) B with hF
  set W := traceSq (Finset.Ico M N) B with hW
  have hF0 : 0 ≤ F := frobeniusSq_nonneg _ _
  have hFK : F ≤ K := by linarith [frob_split hMN.le B, frobeniusSq_nonneg (Finset.range M) B, crossSum_nonneg M N B]
  have hWF : |W| ≤ F := abs_traceSq_le _ _
  have hprod : ∀ x y a b : ℝ, |y| ≤ x → |b| ≤ a → 0 ≤ x * a + y * b := fun x y a b h1 h2 ↦ by
    have h3 : |y * b| ≤ x * a := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    linarith [(abs_le.1 h3).1]
  have h1 : ‖formChar (Finset.range N ×ˢ R) (tensorMatrix T B) - formChar (Finset.range N ×ˢ R) (tensorMatrix T (blockMat M A B))‖ ≤
      ab * (2 * √((frobeniusSq (Finset.range M) fun a b ↦ B a b - A a b) + crossSum M N B)) := by
    refine (norm_formChar_tens_sub_le N m T B (blockMat M A B)).trans (le_of_eq ?_)
    congr 3
    have h2 := sum_blockMat hMN.le A B fun a b y ↦ (B a b - y) ^ 2
    rw [frobeniusSq, h2, frobeniusSq, crossSum]
    simp
  set ε := ab * √(2 * K / (M + 1)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h2 : ‖formChar (Finset.Ico M N ×ˢ R) (tensorMatrix T B) - ((Real.exp (-((frobeniusSq R T * F + traceSq R T * W) / 2)) : ℝ) : ℂ)‖ ≤
      (C * ε + ε ^ 2 / 2) * (frobeniusSq R T * K) := by
    have h3 := hform (Finset.Ico M N ×ˢ R) (tensorMatrix T B) ε hε0 fun x ↦ by
      refine (abs_form_tens_le (Finset.Ico M N) R T B (Real.sqrt_nonneg _) (hB.abs_form_le M) x).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hab) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine (hB.rowColNorm_le hMN).trans ?_
      gcongr
    rw [symmNorm_tensorMatrix] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h4 : |traceSq R T * W| ≤ frobeniusSq R T * F := by
      rw [abs_mul]
      exact mul_le_mul hτ' hWF (abs_nonneg _) hτ
    have h5 : frobeniusSq R T * F ≤ frobeniusSq R T * K := mul_le_mul_of_nonneg_left hFK hτ
    linarith [(abs_le.1 h4).2]
  have h3 : ‖((Real.exp (-((frobeniusSq R T * F + traceSq R T * W) / 2)) : ℝ) : ℂ) - ((Real.exp (-((frobeniusSq R T * s₀ + traceSq R T * t₀) / 2)) : ℝ) : ℂ)‖ ≤
      (frobeniusSq R T * |F - s₀| + |traceSq R T| * |W - t₀|) / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    refine (abs_exp_neg_sub_exp_neg_le (by linarith [hprod _ _ _ _ hτ' hWF]) (by linarith [hprod _ _ _ _ hτ' hst])).trans ?_
    have h4 : (frobeniusSq R T * F + traceSq R T * W) / 2 - (frobeniusSq R T * s₀ + traceSq R T * t₀) / 2 =
        (frobeniusSq R T * (F - s₀) + traceSq R T * (W - t₀)) / 2 := by ring
    rw [h4, abs_div, abs_two]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) zero_le_two
    rw [abs_mul, abs_mul, abs_of_nonneg hτ]
  rw [formChar_tens_block hMN.le] at h1
  set u := formChar (Finset.range N ×ˢ R) (tensorMatrix T B)
  set v := formChar (Finset.range M ×ˢ R) (tensorMatrix T A)
  set w := formChar (Finset.Ico M N ×ˢ R) (tensorMatrix T B)
  set e1 := ((Real.exp (-((frobeniusSq R T * F + traceSq R T * W) / 2)) : ℝ) : ℂ)
  set e2 := ((Real.exp (-((frobeniusSq R T * s₀ + traceSq R T * t₀) / 2)) : ℝ) : ℂ)
  have hv : ‖v‖ ≤ 1 := norm_formChar_le_one _ _
  have hmul : ∀ z : ℂ, ‖v * z‖ ≤ ‖z‖ := fun z ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hv
  calc ‖u - v * e2‖ = ‖(u - v * w) + v * (w - e1) + v * (e1 - e2)‖ := by congr 1; ring
    _ ≤ ‖u - v * w‖ + ‖v * (w - e1)‖ + ‖v * (e1 - e2)‖ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add h1 ((hmul _).trans h2)) ((hmul _).trans h3)

/-- An abstract double limit. -/
private lemma exists_tendsto_of_eventually_norm_sub_le {u v : ℕ → ℂ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ M, ∀ᶠ n in atTop, ‖u n - v M‖ ≤ e M) : ∃ Λ : ℂ, Tendsto v atTop (𝓝 Λ) ∧ Tendsto u atTop (𝓝 Λ) := by
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨n, h1, h2⟩ := ((h M).and (h M₀)).exists
    rw [dist_eq_norm]
    calc ‖v M - v M₀‖ = ‖(u n - v M₀) - (u n - v M)‖ := by congr 1; ring
      _ ≤ e M₀ + e M := (norm_sub_le _ _).trans (add_le_add h2 h1)
      _ < ε := by linarith [hM₀ M hM, hM₀ M₀ le_rfl]
  obtain ⟨Λ, hΛ⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨Λ, hΛ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, h1, h2⟩ := ((he.eventually (gt_mem_nhds (half_pos hε))).and (Metric.tendsto_nhds.1 hΛ (ε / 2) (half_pos hε))).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h M)
  refine ⟨n₀, fun n hn ↦ (dist_triangle _ (v M) _).trans_lt ?_⟩
  have h3 := hn₀ n hn
  rw [← dist_eq_norm] at h3
  linarith

/-- The limit of the characteristic functions of reduced forms whose entries, square norms and
traces converge. -/
lemma tendsto_formChar_of_isReducedMatrix {B : ℕ → ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hB : ∀ n, IsReducedMatrix (N n) (B n))
    {A : ℕ → ℕ → ℝ} (hA : ∀ a b, Tendsto (fun n ↦ B n a b) atTop (𝓝 (A a b))) {s t : ℝ}
    (hs : Tendsto (fun n ↦ frobeniusSq (Finset.range (N n)) (B n)) atTop (𝓝 s)) (ht : Tendsto (fun n ↦ traceSq (Finset.range (N n)) (B n)) atTop (𝓝 t)) :
    ∃ sA tA : ℝ, Tendsto (fun M ↦ frobeniusSq (Finset.range M) A) atTop (𝓝 sA) ∧ Tendsto (fun M ↦ traceSq (Finset.range M) A) atTop (𝓝 tA) ∧
      |t - tA| ≤ s - sA ∧ ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), ∃ Λ : ℂ,
        Tendsto (fun M ↦ formChar (Finset.range M ×ˢ Finset.range m) (tensorMatrix T A) *
          ((Real.exp (-((frobeniusSq (Finset.range m) T * (s - sA) + traceSq (Finset.range m) T * (t - tA)) / 2)) : ℝ) : ℂ)) atTop (𝓝 Λ) ∧
            Tendsto (fun n ↦ formChar (Finset.range (N n) ×ˢ Finset.range m) (tensorMatrix T (B n))) atTop (𝓝 Λ) := by
  have hfM : ∀ M, Tendsto (fun n ↦ frobeniusSq (Finset.range M) (B n)) atTop (𝓝 (frobeniusSq (Finset.range M) A)) := fun M ↦
    tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ (hA a b).pow 2
  have htM : ∀ M, Tendsto (fun n ↦ traceSq (Finset.range M) (B n)) atTop (𝓝 (traceSq (Finset.range M) A)) := fun M ↦
    tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ (hA a b).mul (hA b a)
  have hmp : ∀ B : ℕ → ℕ → ℝ, Monotone fun M ↦ frobeniusSq (Finset.range M) B + traceSq (Finset.range M) B := fun B ↦ by
    simp only [frob_add_twist]
    exact monotone_sum_range_square fun a b ↦ by positivity
  have hmm : ∀ B : ℕ → ℕ → ℝ, Monotone fun M ↦ frobeniusSq (Finset.range M) B - traceSq (Finset.range M) B := fun B ↦ by
    simp only [frob_sub_twist]
    exact monotone_sum_range_square fun a b ↦ by positivity
  have hbp : ∀ M, frobeniusSq (Finset.range M) A + traceSq (Finset.range M) A ≤ s + t := fun M ↦ by
    refine le_of_tendsto_of_tendsto ((hfM M).add (htM M)) (hs.add ht) ?_
    filter_upwards [hN.eventually_ge_atTop M] with n hn using hmp (B n) hn
  have hbm : ∀ M, frobeniusSq (Finset.range M) A - traceSq (Finset.range M) A ≤ s - t := fun M ↦ by
    refine le_of_tendsto_of_tendsto ((hfM M).sub (htM M)) (hs.sub ht) ?_
    filter_upwards [hN.eventually_ge_atTop M] with n hn using hmm (B n) hn
  have hlp := tendsto_atTop_ciSup (hmp A) ⟨s + t, by rintro _ ⟨M, rfl⟩; exact hbp M⟩
  have hlm := tendsto_atTop_ciSup (hmm A) ⟨s - t, by rintro _ ⟨M, rfl⟩; exact hbm M⟩
  set p := ⨆ M, (frobeniusSq (Finset.range M) A + traceSq (Finset.range M) A)
  set q := ⨆ M, (frobeniusSq (Finset.range M) A - traceSq (Finset.range M) A)
  have hsA : Tendsto (fun M ↦ frobeniusSq (Finset.range M) A) atTop (𝓝 ((p + q) / 2)) :=
    ((hlp.add hlm).div_const 2).congr fun M ↦ by ring
  have htA : Tendsto (fun M ↦ traceSq (Finset.range M) A) atTop (𝓝 ((p - q) / 2)) :=
    ((hlp.sub hlm).div_const 2).congr fun M ↦ by ring
  have hp : p ≤ s + t := le_of_tendsto' hlp hbp
  have hq : q ≤ s - t := le_of_tendsto' hlm hbm
  have hst : |t - (p - q) / 2| ≤ s - (p + q) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  refine ⟨(p + q) / 2, (p - q) / 2, hsA, htA, hst, fun m T ↦ ?_⟩
  set sA := (p + q) / 2
  set tA := (p - q) / 2
  obtain ⟨C, hC, hest⟩ := exists_norm_formChar_sub_mul_exp_le
  have hs0 : 0 ≤ s := ge_of_tendsto' hs fun n ↦ frobeniusSq_nonneg _ _
  let η : ℕ → ℝ := fun M ↦ 1 / ((M : ℝ) + 1)
  let w : ℕ → ℝ := fun M ↦ frobeniusSq (Finset.range (M * M + M)) A - frobeniusSq (Finset.range M) A + 2 * η M + 4 * (s + 1) * η M
  let d1 : ℕ → ℝ := fun M ↦ 2 * η M + |frobeniusSq (Finset.range M) A - sA| + w M
  let d2 : ℕ → ℝ := fun M ↦ 2 * η M + |traceSq (Finset.range M) A - tA| + w M
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦ absSum (Finset.range m) T * (2 * √(z.1 + z.2.1)) +
    (C * (absSum (Finset.range m) T * √(2 * (s + 1) * z.1)) + (absSum (Finset.range m) T * √(2 * (s + 1) * z.1)) ^ 2 / 2) *
      (frobeniusSq (Finset.range m) T * (s + 1)) + (frobeniusSq (Finset.range m) T * z.2.2.1 + |traceSq (Finset.range m) T| * z.2.2.2) / 2
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hQ : Tendsto (fun M : ℕ ↦ M * M + M) atTop atTop := tendsto_atTop_mono (fun M ↦ Nat.le_add_left M (M * M)) tendsto_id
  have hw : Tendsto w atTop (𝓝 0) := by
    have := (((hsA.comp hQ).sub hsA).add (hη.const_mul 2)).add (hη.const_mul (4 * (s + 1)))
    simpa [w, Function.comp_def] using this
  have hd1 : Tendsto d1 atTop (𝓝 0) := by
    have := ((hη.const_mul 2).add (hsA.sub_const sA).abs).add hw
    simpa [d1] using this
  have hd2 : Tendsto d2 atTop (𝓝 0) := by
    have := ((hη.const_mul 2).add (htA.sub_const tA).abs).add hw
    simpa [d2] using this
  have hF : Continuous F := by fun_prop
  have hF0 : Tendsto (fun M ↦ F (η M, w M, d1 M, d2 M)) atTop (𝓝 0) := by
    have h1 := (hF.tendsto (0, 0, 0, 0)).comp (hη.prodMk_nhds (hw.prodMk_nhds (hd1.prodMk_nhds hd2)))
    have h2 : F (0, 0, 0, 0) = 0 := by simp [F]
    rw [h2] at h1
    exact h1
  refine exists_tendsto_of_eventually_norm_sub_le hF0 fun M ↦ ?_
  have hηM : 0 < η M := by positivity
  have hdiff : Tendsto (fun n ↦ frobeniusSq (Finset.range M) fun a b ↦ B n a b - A a b) atTop (𝓝 0) := by
    have : Tendsto (fun n ↦ frobeniusSq (Finset.range M) fun a b ↦ B n a b - A a b) atTop (𝓝 (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (A a b - A a b) ^ 2)) :=
      tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ((hA a b).sub_const _).pow 2
    simpa using this
  have close : ∀ {f : ℕ → ℝ} {l δ : ℝ}, 0 < δ → Tendsto f atTop (𝓝 l) → ∀ᶠ n in atTop, |f n - l| < δ := fun hδ h ↦ by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 h _ hδ
  filter_upwards [hN.eventually_gt_atTop (M * M + M), close hηM hdiff, close hηM (hfM M), close hηM (htM M), close hηM (hfM (M * M + M)), close hηM hs,
    close hηM ht, close one_pos hs] with n g0 g1 g2 g3 g4 g5 g6 g7
  have hMQ : M ≤ M * M + M := by nlinarith
  have hMN : M < N n := lt_of_le_of_lt hMQ g0
  have hK : frobeniusSq (Finset.range (N n)) (B n) ≤ s + 1 := by linarith [(abs_lt.1 g7).2]
  have hcross : crossSum M (N n) (B n) ≤ w M := by
    have h1 := (hB n).crossSum_le hMQ g0
    have h2 := (hB n).rowColNorm_le g0
    have h3 : (M : ℝ) * (2 * rowColNorm (N n) (B n) (M * M + M)) ≤ 4 * (s + 1) * η M := by
      have h4 : rowColNorm (N n) (B n) (M * M + M) ≤ 2 * (s + 1) / (((M * M + M : ℕ) : ℝ) + 1) := h2.trans (by gcongr)
      calc (M : ℝ) * (2 * rowColNorm (N n) (B n) (M * M + M)) ≤ M * (2 * (2 * (s + 1) / (((M * M + M : ℕ) : ℝ) + 1))) := by gcongr
        _ = 4 * (s + 1) * (M / (((M * M + M : ℕ) : ℝ) + 1)) := by ring
        _ ≤ 4 * (s + 1) * η M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
    have h5 := (abs_lt.1 g2).1
    have h6 := (abs_lt.1 g4).2
    simp only [w]
    linarith
  have hfr := frob_split hMN.le (B n)
  have htw := abs_le.1 (abs_twist_split_le hMN.le (B n))
  have hcr0 := crossSum_nonneg M (N n) (B n)
  have b1 : |frobeniusSq (Finset.Ico M (N n)) (B n) - (s - sA)| ≤ d1 M := by
    have k1 := abs_lt.1 g2
    have k2 := abs_lt.1 g5
    have k3 := abs_le.1 (le_refl |frobeniusSq (Finset.range M) A - sA|)
    simp only [d1]
    rw [abs_le]
    constructor <;> linarith [k3.1, k3.2]
  have b2 : |traceSq (Finset.Ico M (N n)) (B n) - (t - tA)| ≤ d2 M := by
    have k1 := abs_lt.1 g3
    have k2 := abs_lt.1 g6
    have k3 := abs_le.1 (le_refl |traceSq (Finset.range M) A - tA|)
    simp only [d2]
    rw [abs_le]
    constructor <;> linarith [k3.1, k3.2, htw.1, htw.2]
  refine (hest (N n) M m T A (B n) (s + 1) (s - sA) (t - tA) (hB n) hMN hK hst).trans ?_
  have hx : (frobeniusSq (Finset.range M) fun a b ↦ B n a b - A a b) ≤ η M := by linarith [(abs_lt.1 g1).2]
  have he : 2 * (s + 1) / ((M : ℝ) + 1) = 2 * (s + 1) * η M := by simp only [η]; ring
  have hab := absSum_nonneg (Finset.range m) T
  have hτ := frobeniusSq_nonneg (Finset.range m) T
  simp only [F, he]
  gcongr

end Reduced

end Kallenberg.Internal.Exchangeability
