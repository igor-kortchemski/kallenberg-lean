/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Auxiliary results: Pointwise convergence of all partials

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`.

A differentiable function on `ℝⁿ` with bounded partial derivatives is approximated by `C¹`
functions, with uniform bounds, in such a way that the values and all first partial derivatives
converge at every point. -/

@[expose] public section

open Filter MeasureTheory
open scoped Convolution NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus.Mollification

noncomputable section

variable {n : ℕ}

/-- The average of `f` around `x` with weight `κ` at scale `t⁻¹`. -/
private def avg (κ f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, κ y * f (x - t⁻¹ • y)

private lemma avg_eq_convolution (κ f : (Fin n → ℝ) → ℝ) {t : ℝ} (ht : 0 < t) :
    avg κ f t = fun x ↦ (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z ↦ f (t⁻¹ • z)) (t • x) := by
  funext x
  simp only [avg, convolution_def, ContinuousLinearMap.mul_apply', smul_sub, inv_smul_smul₀ ht.ne']

private lemma contDiff_avg {κ f : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ) (hκ : ContDiff ℝ 1 κ)
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) : ContDiff ℝ 1 (avg κ f t) := by
  rw [avg_eq_convolution κ f ht]
  have hF : LocallyIntegrable (fun z : Fin n → ℝ ↦ f (t⁻¹ • z)) volume :=
    (hf.comp (continuous_const_smul t⁻¹)).locallyIntegrable
  have h : ContDiff ℝ 1 (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z ↦ f (t⁻¹ • z)) :=
    hκc.contDiff_convolution_left (n := 1) (ContinuousLinearMap.mul ℝ ℝ) hκ hF
  exact h.comp (contDiff_const_smul t)

private lemma continuous_fderiv_apply {κ : (Fin n → ℝ) → ℝ} (hκ : ContDiff ℝ 1 κ) (v : Fin n → ℝ) :
    Continuous fun y ↦ fderiv ℝ κ y v :=
  (hκ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_fderiv_apply {κ : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (v : Fin n → ℝ) : HasCompactSupport fun y ↦ fderiv ℝ κ y v :=
  (hκc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : (Fin n → ℝ) →L[ℝ] ℝ ↦ A v) rfl

private lemma fderiv_avg {κ f : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ) (hκ : ContDiff ℝ 1 κ)
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) (x v : Fin n → ℝ) :
    fderiv ℝ (avg κ f t) x v = ∫ y, fderiv ℝ κ y v * (t * f (x - t⁻¹ • y)) := by
  have hFc : Continuous fun z : Fin n → ℝ ↦ f (t⁻¹ • z) := hf.comp (continuous_const_smul t⁻¹)
  have h := hκc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hκ
    (hFc.locallyIntegrable (μ := volume)) (t • x)
  have h2 := h.comp x ((hasFDerivAt_id x).const_smul t)
  rw [avg_eq_convolution κ f ht]
  have h3 := h2.fderiv
  simp only [Function.comp_def] at h3
  rw [h3, ContinuousLinearMap.comp_apply, convolution_def]
  have hint : Integrable (fun y ↦ ((ContinuousLinearMap.mul ℝ ℝ).precompL (Fin n → ℝ) (fderiv ℝ κ y))
      (f (t⁻¹ • (t • x - y)))) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((ContinuousLinearMap.mul ℝ ℝ).precompL (Fin n → ℝ)).continuous.comp
        (hκ.continuous_fderiv one_ne_zero)).clm_apply (hFc.comp (continuous_const.sub continuous_id))
    · refine (hκc.fderiv (𝕜 := ℝ)).mono fun y hy h0 ↦ hy ?_
      simp only [h0, map_zero, zero_apply]
  rw [ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.mul_apply', smul_sub,
    inv_smul_smul₀ ht.ne', smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]
  ring

/-- The derivative of a kernel has integral zero and first moment minus the identity. -/
private lemma integral_fderiv_mul_clm {κ : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (hκ : ContDiff ℝ 1 κ) (h1 : ∫ y, κ y = 1) (A : (Fin n → ℝ) →L[ℝ] ℝ) (c : ℝ) (v : Fin n → ℝ) :
    ∫ y, fderiv ℝ κ y v * (c - A y) = A v := by
  have hd : ∀ y, HasFDerivAt (fun y ↦ c - A y) (-A) y := fun y ↦ A.hasFDerivAt.const_sub c
  have hd' : ∀ y, fderiv ℝ (fun y ↦ c - A y) y v = -A v := fun y ↦ by
    rw [(hd y).fderiv]; rfl
  have hc : Continuous fun y ↦ c - A y := continuous_const.sub A.continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin n → ℝ)))
    (f := κ) (g := fun y ↦ c - A y) (v := v)
    (((continuous_fderiv_apply hκ v).mul hc).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hκc v).mul_right)
    (by simpa only [hd'] using (hκ.continuous.integrable_of_hasCompactSupport hκc).mul_const _)
    ((hκ.continuous.mul hc).integrable_of_hasCompactSupport hκc.mul_right)
    (fun y _ ↦ (hκ.differentiable one_ne_zero) y) (fun y _ ↦ (hd y).differentiableAt)
  simp only [hd', integral_mul_const, h1] at h
  linarith

private lemma tendsto_fderiv_avg {κ f : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (hκ : ContDiff ℝ 1 κ) (h1 : ∫ y, κ y = 1) (hf : Differentiable ℝ f) {L : ℝ≥0}
    (hL : LipschitzWith L f) (x v : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ fderiv ℝ (avg κ f (k + 1)) x v) atTop (𝓝 (fderiv ℝ f x v)) := by
  have ht : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  -- subtracting the constant `(k + 1) * f x` does not change the integral
  have hrepr : ∀ k : ℕ, fderiv ℝ (avg κ f (k + 1)) x v =
      ∫ y, fderiv ℝ κ y v * (((k : ℝ) + 1) * (f (x - ((k : ℝ) + 1)⁻¹ • y) - f x)) := by
    intro k
    have h0 := integral_fderiv_mul_clm hκc hκ h1 0 (((k : ℝ) + 1) * f x) v
    simp only [zero_apply, sub_zero] at h0
    rw [fderiv_avg hκc hκ hf.continuous (ht k), ← sub_zero (∫ y, _), ← h0, ← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    · refine Continuous.integrable_of_hasCompactSupport ?_ (hasCompactSupport_fderiv_apply hκc v).mul_right
      have := hf.continuous
      exact (continuous_fderiv_apply hκ v).mul (by fun_prop)
    · exact ((continuous_fderiv_apply hκ v).mul continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hκc v).mul_right
  have hlim : ∫ y, fderiv ℝ κ y v * (0 - fderiv ℝ f x y) = fderiv ℝ f x v :=
    integral_fderiv_mul_clm hκc hκ h1 (fderiv ℝ f x) 0 v
  simp only [hrepr]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖fderiv ℝ κ y v‖ * (L * ‖y‖)) ?_ ?_ ?_ ?_
  · intro k
    have := hf.continuous
    exact ((continuous_fderiv_apply hκ v).mul (by fun_prop)).aestronglyMeasurable
  · exact ((continuous_fderiv_apply hκ v).norm.mul
      (continuous_const.mul continuous_norm)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hκc v).norm.mul_right
  · refine fun k ↦ Eventually.of_forall fun y ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h := hL.norm_sub_le (x - ((k : ℝ) + 1)⁻¹ • y) x
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (ht k).le] at h
    rw [norm_mul, Real.norm_of_nonneg (ht k).le]
    calc ((k : ℝ) + 1) * ‖f (x - ((k : ℝ) + 1)⁻¹ • y) - f x‖
        ≤ ((k : ℝ) + 1) * (L * (((k : ℝ) + 1)⁻¹ * ‖y‖)) := mul_le_mul_of_nonneg_left h (ht k).le
      _ = L * ‖y‖ := by field_simp
  · refine Eventually.of_forall fun y ↦ Tendsto.const_mul _ ?_
    have hs : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ inv_pos.2 (ht k)⟩
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := (((hf x).hasFDerivAt.hasLineDerivAt (-y)).tendsto_slope_zero_right).comp hs
    simpa only [Function.comp_def, inv_inv, smul_eq_mul, smul_neg, ← sub_eq_add_neg, map_neg,
      zero_sub] using h

private lemma integrable_mul {κ g : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (hκ : Continuous κ) (hg : Continuous g) : Integrable (fun y ↦ κ y * g y) :=
  (hκ.mul hg).integrable_of_hasCompactSupport hκc.mul_right

private lemma lipschitzWith_avg {κ f : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (hκ : Continuous κ) (h0 : ∀ y, 0 ≤ κ y) (h1 : ∫ y, κ y = 1) {L : ℝ≥0}
    (hL : LipschitzWith L f) (t : ℝ) : LipschitzWith L (avg κ f t) := by
  have hf := hL.continuous
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  rw [dist_eq_norm, avg, avg, ← integral_sub (integrable_mul hκc hκ (by fun_prop))
    (integrable_mul hκc hκ (by fun_prop))]
  calc ‖∫ y, (κ y * f (x - t⁻¹ • y) - κ y * f (z - t⁻¹ • y))‖
      ≤ ∫ y, κ y * (L * dist x z) := by
        refine norm_integral_le_of_norm_le ((hκ.integrable_of_hasCompactSupport hκc).mul_const _)
          (Eventually.of_forall fun y ↦ ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (h0 y)]
        refine mul_le_mul_of_nonneg_left ?_ (h0 y)
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using
          hL.dist_le_mul (x - t⁻¹ • y) (z - t⁻¹ • y)
    _ = L * dist x z := by rw [integral_mul_const, h1, one_mul]

private lemma norm_avg_sub_le {κ f : (Fin n → ℝ) → ℝ} (hκc : HasCompactSupport κ)
    (hκ : Continuous κ) (h0 : ∀ y, 0 ≤ κ y) (h1 : ∫ y, κ y = 1) {L : ℝ≥0}
    (hL : LipschitzWith L f) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    ‖avg κ f t x - f x‖ ≤ t⁻¹ * ∫ y, κ y * (L * ‖y‖) := by
  have hf := hL.continuous
  have hx : f x = ∫ y, κ y * f x := by rw [integral_mul_const, h1, one_mul]
  rw [avg, ← integral_const_mul]
  rw [hx]
  rw [← integral_sub (integrable_mul hκc hκ (by fun_prop)) (integrable_mul hκc hκ (by fun_prop))]
  refine norm_integral_le_of_norm_le ((integrable_mul hκc hκ (by fun_prop)).const_mul _)
    (Eventually.of_forall fun y ↦ ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (h0 y), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (h0 y)
  have h := hL.norm_sub_le (x - t⁻¹ • y) x
  rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ht.le] at h
  linarith

/-- A differentiable function on a finite real coordinate space with bounded partial derivatives is
a pointwise limit of `C¹` functions whose partial derivatives, and whose distances to the function,
have a common bound, and whose partial derivatives converge at every point to those of the function.
The derivative of the function need not be continuous, and the dimension may be zero. -/
theorem smooth {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) :
    ∃ (g : ℕ → (Fin n → ℝ) → ℝ) (B : ℝ),
      (∀ k, ContDiff ℝ 1 (g k)) ∧
      (∀ k i x, ‖partialDeriv i (g k) x‖ ≤ B) ∧
      (∀ k x, ‖g k x - f x‖ ≤ B) ∧
      (∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x))) ∧
      ∀ i x, Tendsto (fun k ↦ partialDeriv i (g k) x) atTop (𝓝 (partialDeriv i f x)) := by
  obtain ⟨L, hL, -⟩ := CylinderComposition.bound hf hb
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let κ : (Fin n → ℝ) → ℝ := φ.normed volume
  have hκc : HasCompactSupport κ := φ.hasCompactSupport_normed
  have hκ : ContDiff ℝ 1 κ := φ.contDiff_normed (n := 1)
  have h0 : ∀ y, 0 ≤ κ y := fun y ↦ φ.nonneg_normed y
  have h1 : ∫ y, κ y = 1 := φ.integral_normed
  have ht : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  set A : ℝ := ∫ y, κ y * (L * ‖y‖) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y ↦ mul_nonneg (h0 y) (by positivity)
  have hle : ∀ (k : ℕ) x, ‖avg κ f (k + 1) x - f x‖ ≤ ((k : ℝ) + 1)⁻¹ * A := fun k x ↦
    norm_avg_sub_le hκc hκ.continuous h0 h1 hL (ht k) x
  refine ⟨fun k ↦ avg κ f (k + 1), L + A, fun k ↦ contDiff_avg hκc hκ hf.continuous (ht k),
    fun k i x ↦ ?_, fun k x ↦ ?_, fun x ↦ ?_, fun i x ↦ ?_⟩
  · rw [partialDeriv]
    calc ‖fderiv ℝ (avg κ f (k + 1)) x (Pi.single i 1)‖
        ≤ ‖fderiv ℝ (avg κ f (k + 1)) x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (avg κ f (k + 1)) x‖ := by simp [Pi.norm_single]
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_avg hκc hκ.continuous h0 h1 hL _)
      _ ≤ L + A := le_add_of_nonneg_right hA0
  · refine (hle k x).trans ?_
    have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
    exact (mul_le_of_le_one_left hA0 h2).trans (le_add_of_nonneg_left L.coe_nonneg)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hle k x) ?_
    simpa only [one_div, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const A
  · exact tendsto_fderiv_avg hκc hκ h1 hf hL x (Pi.single i 1)

end

end Kallenberg.Internal.MalliavinCalculus.Mollification
