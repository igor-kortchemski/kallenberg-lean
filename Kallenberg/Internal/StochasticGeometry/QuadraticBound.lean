/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws

/-! # Auxiliary results: Glaeser bound in every direction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace QuadraticBound

private lemma entry_hasCompactSupport {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hk : HasCompactSupport A) (i j : Fin d) :
    HasCompactSupport (fun x ↦ A x i j) := by
  refine hk.mono ?_
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  intro hAx
  apply hx
  simp [hAx]

private lemma entry_fderiv_lipschitz {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hk : HasCompactSupport A) (i j : Fin d) :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (fun x ↦ A x i j)) := by
  have hcs : HasCompactSupport (fun x ↦ A x i j) := entry_hasCompactSupport hk i j
  refine ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ∞) (hcs.fderiv ℝ) ?_ ?_
  · exact (ha i j).fderiv_right (m := ∞) (by simp)
  · simp

private noncomputable def qfun {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    (Fin d → ℝ) → ℝ :=
  fun x ↦ dotProduct w ((A x).mulVec w)

private lemma qfun_eq_sum {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (w x : Fin d → ℝ) :
    qfun A w x = ∑ i, ∑ j, w i * w j * A x i j := by
  simp only [qfun, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma qfun_contDiff {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (w : Fin d → ℝ) :
    ContDiff ℝ ∞ (qfun A w) := by
  have hq : qfun A w = fun x ↦ ∑ i, ∑ j, w i * w j * A x i j := by
    funext x
    exact qfun_eq_sum A w x
  rw [hq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul (ha i j)

private lemma qfun_fderiv_apply {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (w x h : Fin d → ℝ) :
    fderiv ℝ (qfun A w) x h =
      ∑ i, ∑ j, w i * w j * fderiv ℝ (fun z ↦ A z i j) x h := by
  have hq : qfun A w = fun z ↦ ∑ i, ∑ j, w i * w j * A z i j := by
    funext z
    exact qfun_eq_sum A w z
  have hA_diff : ∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) x := fun i j ↦
    ((ha i j).differentiable (by simp)) x
  rw [hq]
  have hinner : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun z ↦ ∑ j, w i * w j * A z i j) x := by
    intro i _
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (hA_diff i j).const_mul (w i * w j)
  rw [fderiv_fun_sum hinner]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hinner_i : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun z ↦ w i * w j * A z i j) x := fun j _ ↦
    (hA_diff i j).const_mul (w i * w j)
  rw [fderiv_fun_sum hinner_i]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_const_mul (hA_diff i j) (w i * w j)]
  simp [mul_assoc]

private lemma qfun_fderiv_diff_apply_le {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (K : Fin d → Fin d → ℝ≥0)
    (hK : ∀ i j x y,
      ‖fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y‖ ≤
        (K i j : ℝ) * ‖x - y‖)
    (w x y h : Fin d → ℝ) :
    ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
      (∑ i, ∑ j, (K i j : ℝ)) * (‖w‖ ^ 2 * ‖x - y‖ * ‖h‖) := by
  rw [qfun_fderiv_apply A ha, qfun_fderiv_apply A ha]
  have hsub :
      (∑ i, ∑ j, w i * w j * fderiv ℝ (fun z ↦ A z i j) x h) -
          (∑ i, ∑ j, w i * w j * fderiv ℝ (fun z ↦ A z i j) y h) =
        ∑ i, ∑ j, w i * w j *
          (fderiv ℝ (fun z ↦ A z i j) x h - fderiv ℝ (fun z ↦ A z i j) y h) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_
  have hterm : ∀ i j,
      ‖w i * w j *
          (fderiv ℝ (fun z ↦ A z i j) x h - fderiv ℝ (fun z ↦ A z i j) y h)‖ ≤
        (K i j : ℝ) * (‖w‖ ^ 2 * ‖x - y‖ * ‖h‖) := by
    intro i j
    rw [norm_mul, norm_mul]
    have h1 : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
    have h2 : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
    have hop : ‖(fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y) h‖ ≤
        ‖fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y‖ * ‖h‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hdiff : ‖fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y‖ ≤
        (K i j : ℝ) * ‖x - y‖ := hK i j x y
    have hdelta : ‖(fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y) h‖ ≤
        (K i j : ℝ) * ‖x - y‖ * ‖h‖ :=
      hop.trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg h))
    calc
      ‖w i‖ * ‖w j‖ *
          ‖(fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y) h‖
          ≤ ‖w‖ * ‖w‖ * ((K i j : ℝ) * ‖x - y‖ * ‖h‖) := by
            gcongr
      _ = (K i j : ℝ) * (‖w‖ ^ 2 * ‖x - y‖ * ‖h‖) := by ring
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans ?_
  have hsum :
      (∑ i, ∑ j, (K i j : ℝ) * (‖w‖ ^ 2 * ‖x - y‖ * ‖h‖)) =
        (∑ i, ∑ j, (K i j : ℝ)) * (‖w‖ ^ 2 * ‖x - y‖ * ‖h‖) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  exact hsum.le

private lemma exists_quadratic_deriv_bound {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hk : HasCompactSupport A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (w x y h : Fin d → ℝ),
      ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
        L * ‖w‖ ^ 2 * ‖x - y‖ * ‖h‖ := by
  choose K hK using fun i j ↦ entry_fderiv_lipschitz ha hk i j
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, (K i j : ℝ)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  refine ⟨1 + S, by linarith, ?_⟩
  intro w x y h
  have hK' : ∀ i j x y,
      ‖fderiv ℝ (fun z ↦ A z i j) x - fderiv ℝ (fun z ↦ A z i j) y‖ ≤
        (K i j : ℝ) * ‖x - y‖ := fun i j x y => (hK i j).norm_sub_le x y
  have hbound := qfun_fderiv_diff_apply_le A ha K hK' w x y h
  have hCnonneg : 0 ≤ ‖w‖ ^ 2 * ‖x - y‖ * ‖h‖ := by positivity
  refine hbound.trans ?_
  have hSle : S ≤ 1 + S := by linarith
  have hmul := mul_le_mul_of_nonneg_right hSle hCnonneg
  dsimp [S] at hmul ⊢
  refine hmul.trans_eq ?_
  ring

private lemma scalar_taylor_upper {d : ℕ} {q : (Fin d → ℝ) → ℝ}
    (hq : Differentiable ℝ q) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x y h : Fin d → ℝ,
      ‖fderiv ℝ q x h - fderiv ℝ q y h‖ ≤ M * ‖x - y‖ * ‖h‖)
    (x h : Fin d → ℝ) :
    ‖q (x + h) - q x - fderiv ℝ q x h‖ ≤ M * ‖h‖ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ q (x + t • h) - q x - t * fderiv ℝ q x h
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s • h) ((1 : ℝ) • h) t :=
      (hasDerivAt_id' t).smul_const h
    have hx : HasDerivAt (fun s : ℝ ↦ x) 0 t := hasDerivAt_const t x
    have hsum : HasDerivAt (fun s : ℝ ↦ x + s • h) (0 + (1 : ℝ) • h) t := hx.add h1
    simpa using hsum
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F
        (fderiv ℝ q (x + t • h) h - fderiv ℝ q x h) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hq_line : HasDerivAt (fun s : ℝ ↦ q (x + s • h))
        (fderiv ℝ q (x + t • h) h) t :=
      (hq (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ q x h)
        (fderiv ℝ q x h) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ q x h)
    have hFderiv : HasDerivAt F
        (fderiv ℝ q (x + t • h) h - fderiv ℝ q x h) t :=
      (hq_line.sub_const (q x)).sub hlin
    exact hFderiv.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ q (x + t • h) h - fderiv ℝ q x h‖ ≤ M * ‖h‖ ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hnorm : ‖(x + t • h) - x‖ ≤ ‖h‖ := by
      have h1 : x + t • h - x = t • h := by abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg h]
    have hstep := hd (x + t • h) x h
    calc
      ‖fderiv ℝ q (x + t • h) h - fderiv ℝ q x h‖
          ≤ M * ‖(x + t • h) - x‖ * ‖h‖ := hstep
      _ ≤ M * ‖h‖ * ‖h‖ := by gcongr
      _ = M * ‖h‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hF hbound
  have hF1 : F 1 = q (x + h) - q x - fderiv ℝ q x h := by
    simp [F]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero] at hmvt
  exact hmvt

private lemma scalar_fderiv_le {d : ℕ} {q : (Fin d → ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hq_nonneg : ∀ z, 0 ≤ q z)
    {M : ℝ} (hM : 0 < M)
    (hd : ∀ x y h : Fin d → ℝ,
      ‖fderiv ℝ q x h - fderiv ℝ q y h‖ ≤ M * ‖x - y‖ * ‖h‖)
    (x h : Fin d → ℝ) (hh : h ≠ 0) :
    ‖fderiv ℝ q x h‖ ≤ 2 * Real.sqrt M * ‖h‖ * Real.sqrt (q x) := by
  let d0 : ℝ := fderiv ℝ q x h
  let r : ℝ := ‖h‖
  have hrpos : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr hh
  have hdenpos : 0 < 2 * M * r ^ 2 := by positivity
  have hdenne : 2 * M * r ^ 2 ≠ 0 := ne_of_gt hdenpos
  let t : ℝ := -d0 / (2 * M * r ^ 2)
  have hTaylor := scalar_taylor_upper hq hM.le hd x (t • h)
  rw [Real.norm_eq_abs] at hTaylor
  have hUpper : q (x + t • h) - q x - fderiv ℝ q x (t • h) ≤ M * ‖t • h‖ ^ 2 :=
    (abs_le.mp hTaylor).2
  have hlin : fderiv ℝ q x (t • h) = t * d0 := by
    rw [map_smul]
    simp [d0]
  have hnorm_th : ‖t • h‖ ^ 2 = t ^ 2 * r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hkey : 0 ≤ q x + t * d0 + M * (t ^ 2 * r ^ 2) := by
    have hnonneg := hq_nonneg (x + t • h)
    rw [hlin, hnorm_th] at hUpper
    linarith
  have hkey_t : 0 ≤ q x + (-d0 / (2 * M * r ^ 2)) * d0 +
      M * ((-d0 / (2 * M * r ^ 2)) ^ 2 * r ^ 2) := by
    simpa [t] using hkey
  have hkey_mul := mul_nonneg hdenpos.le hkey_t
  have hpoly : 2 * M * r ^ 2 * (q x + (-d0 / (2 * M * r ^ 2)) * d0 +
      M * ((-d0 / (2 * M * r ^ 2)) ^ 2 * r ^ 2)) =
      2 * M * r ^ 2 * q x - d0 ^ 2 / 2 := by
    field_simp [hdenne]
    ring
  rw [hpoly] at hkey_mul
  have hd2 : d0 ^ 2 ≤ 4 * M * r ^ 2 * q x := by linarith
  have htarget : d0 ^ 2 ≤ (2 * Real.sqrt M * r * Real.sqrt (q x)) ^ 2 := by
    calc
      d0 ^ 2 ≤ 4 * M * r ^ 2 * q x := hd2
      _ = (2 * Real.sqrt M * r * Real.sqrt (q x)) ^ 2 := by
        rw [show (2 * Real.sqrt M * r * Real.sqrt (q x)) ^ 2 =
            4 * (Real.sqrt M) ^ 2 * r ^ 2 * (Real.sqrt (q x)) ^ 2 by ring]
        rw [Real.sq_sqrt hM.le, Real.sq_sqrt (hq_nonneg x)]
  have hRnonneg : 0 ≤ 2 * Real.sqrt M * r * Real.sqrt (q x) := by positivity
  calc
    ‖d0‖ = Real.sqrt (d0 ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.sqrt ((2 * Real.sqrt M * r * Real.sqrt (q x)) ^ 2) :=
      Real.sqrt_le_sqrt htarget
    _ = 2 * Real.sqrt M * r * Real.sqrt (q x) := Real.sqrt_sq hRnonneg

private lemma scalar_sqrt_shift_le {d : ℕ} {q : (Fin d → ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hq_nonneg : ∀ z, 0 ≤ q z)
    {M : ℝ} (hM : 0 < M)
    (hd : ∀ x y h : Fin d → ℝ,
      ‖fderiv ℝ q x h - fderiv ℝ q y h‖ ≤ M * ‖x - y‖ * ‖h‖)
    (x h : Fin d → ℝ) :
    Real.sqrt (q (x + h)) ≤ Real.sqrt (q x) + Real.sqrt M * ‖h‖ := by
  by_cases hh : h = 0
  · subst h
    simp
  · have hTaylor := scalar_taylor_upper hq hM.le hd x h
    rw [Real.norm_eq_abs] at hTaylor
    have hUpper : q (x + h) - q x - fderiv ℝ q x h ≤ M * ‖h‖ ^ 2 :=
      (abs_le.mp hTaylor).2
    have hDeriv := scalar_fderiv_le hq hq_nonneg hM hd x h hh
    have hDeriv_le : fderiv ℝ q x h ≤ 2 * Real.sqrt M * ‖h‖ * Real.sqrt (q x) := by
      have h1 : fderiv ℝ q x h ≤ |fderiv ℝ q x h| := le_abs_self _
      rw [← Real.norm_eq_abs] at h1
      exact h1.trans hDeriv
    have hqy : q (x + h) ≤ (Real.sqrt (q x) + Real.sqrt M * ‖h‖) ^ 2 := by
      have hqx_sq : (Real.sqrt (q x)) ^ 2 = q x := Real.sq_sqrt (hq_nonneg x)
      have hM_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM.le
      nlinarith [norm_nonneg h, hUpper, hDeriv_le, hqx_sq, hM_sq]
    have hRnonneg : 0 ≤ Real.sqrt (q x) + Real.sqrt M * ‖h‖ := by positivity
    calc
      Real.sqrt (q (x + h))
          ≤ Real.sqrt ((Real.sqrt (q x) + Real.sqrt M * ‖h‖) ^ 2) :=
            Real.sqrt_le_sqrt hqy
      _ = Real.sqrt (q x) + Real.sqrt M * ‖h‖ := Real.sqrt_sq hRnonneg

private lemma scalar_sqrt_sub_le {d : ℕ} {q : (Fin d → ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hq_nonneg : ∀ z, 0 ≤ q z)
    {M : ℝ} (hM : 0 < M)
    (hd : ∀ x y h : Fin d → ℝ,
      ‖fderiv ℝ q x h - fderiv ℝ q y h‖ ≤ M * ‖x - y‖ * ‖h‖)
    (x y : Fin d → ℝ) :
    |Real.sqrt (q x) - Real.sqrt (q y)| ≤ Real.sqrt M * ‖x - y‖ := by
  have h1 := scalar_sqrt_shift_le hq hq_nonneg hM hd x (y - x)
  have h2 := scalar_sqrt_shift_le hq hq_nonneg hM hd y (x - y)
  have hxy : x + (y - x) = y := by abel
  have hyx : y + (x - y) = x := by abel
  rw [hxy] at h1
  rw [hyx] at h2
  rw [norm_sub_rev y x] at h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma qfun_sqrt_sub_le {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hp : ∀ x, (A x).PosSemidef)
    {L : ℝ} (hL : 1 ≤ L)
    (hderiv : ∀ (w x y h : Fin d → ℝ),
      ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
        L * ‖w‖ ^ 2 * ‖x - y‖ * ‖h‖)
    (w x y : Fin d → ℝ) (hw1 : ‖w‖ ≤ 1) :
    |Real.sqrt (qfun A w x) - Real.sqrt (qfun A w y)| ≤
      Real.sqrt L * ‖x - y‖ := by
  by_cases hw : w = 0
  · subst w
    simpa [qfun] using (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg (x - y)))
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let M : ℝ := L * ‖w‖ ^ 2
    have hMpos : 0 < M := by
      dsimp [M]
      nlinarith [Real.sqrt_nonneg L, hL]
    have hMderiv : ∀ x y h : Fin d → ℝ,
        ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
          M * ‖x - y‖ * ‖h‖ := by
      intro x y h
      simpa [M] using hderiv w x y h
    have hqdiff : Differentiable ℝ (qfun A w) :=
      (qfun_contDiff A ha w).differentiable (by simp)
    have hqnonneg : ∀ z, 0 ≤ qfun A w z := by
      intro z
      have h := (hp z).dotProduct_mulVec_nonneg w
      simpa [qfun] using h
    have hsqrt := scalar_sqrt_sub_le hqdiff hqnonneg hMpos hMderiv x y
    have hsqrtM : Real.sqrt M = Real.sqrt L * ‖w‖ := by
      dsimp [M]
      rw [Real.sqrt_mul (by linarith : 0 ≤ L), Real.sqrt_sq (norm_nonneg w)]
    rw [hsqrtM] at hsqrt
    calc
      |Real.sqrt (qfun A w x) - Real.sqrt (qfun A w y)|
          ≤ Real.sqrt L * ‖w‖ * ‖x - y‖ := hsqrt
      _ ≤ Real.sqrt L * 1 * ‖x - y‖ := by
            gcongr
      _ = Real.sqrt L * ‖x - y‖ := by ring

private lemma qfun_scalar_diff_le {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hp : ∀ x, (A x).PosSemidef)
    {L : ℝ} (hL : 1 ≤ L)
    (hderiv : ∀ (w x y h : Fin d → ℝ),
      ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
        L * ‖w‖ ^ 2 * ‖x - y‖ * ‖h‖)
    (w x y : Fin d → ℝ) (hw2 : ‖w‖ ≤ 2) :
    |qfun A w x - qfun A w y| ≤
      2 * Real.sqrt L * ‖x - y‖ *
        (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by
  by_cases hw : w = 0
  · subst w
    simp [qfun]
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let M : ℝ := L * ‖w‖ ^ 2
    have hMpos : 0 < M := by
      dsimp [M]
      nlinarith [Real.sqrt_nonneg L, hL]
    have hMderiv : ∀ x y h : Fin d → ℝ,
        ‖fderiv ℝ (qfun A w) x h - fderiv ℝ (qfun A w) y h‖ ≤
          M * ‖x - y‖ * ‖h‖ := by
      intro x y h
      simpa [M] using hderiv w x y h
    have hqdiff : Differentiable ℝ (qfun A w) :=
      (qfun_contDiff A ha w).differentiable (by simp)
    have hqnonneg : ∀ z, 0 ≤ qfun A w z := by
      intro z
      have h := (hp z).dotProduct_mulVec_nonneg w
      simpa [qfun] using h
    have hsqrt := scalar_sqrt_sub_le hqdiff hqnonneg hMpos hMderiv x y
    have hsqrtM : Real.sqrt M = Real.sqrt L * ‖w‖ := by
      dsimp [M]
      rw [Real.sqrt_mul (by linarith : 0 ≤ L), Real.sqrt_sq (norm_nonneg w)]
    rw [hsqrtM] at hsqrt
    have hqx_sq : (Real.sqrt (qfun A w x)) ^ 2 = qfun A w x :=
      Real.sq_sqrt (hqnonneg x)
    have hqy_sq : (Real.sqrt (qfun A w y)) ^ 2 = qfun A w y :=
      Real.sq_sqrt (hqnonneg y)
    have hsum_nonneg : 0 ≤ Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y) := by
      positivity
    have hprod : qfun A w x - qfun A w y =
        (Real.sqrt (qfun A w x) - Real.sqrt (qfun A w y)) *
          (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by
      calc
        qfun A w x - qfun A w y =
            (Real.sqrt (qfun A w x)) ^ 2 - (Real.sqrt (qfun A w y)) ^ 2 := by
          rw [hqx_sq, hqy_sq]
        _ = (Real.sqrt (qfun A w x) - Real.sqrt (qfun A w y)) *
              (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by ring
    rw [hprod, abs_mul, abs_of_nonneg hsum_nonneg]
    calc
      |Real.sqrt (qfun A w x) - Real.sqrt (qfun A w y)| *
          (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y))
          ≤ (Real.sqrt L * ‖w‖ * ‖x - y‖) *
              (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by
            gcongr
      _ ≤ (Real.sqrt L * 2 * ‖x - y‖) *
              (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by
            gcongr
      _ = 2 * Real.sqrt L * ‖x - y‖ *
              (Real.sqrt (qfun A w x) + Real.sqrt (qfun A w y)) := by ring

private lemma quad_polarization {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : Fin d → ℝ) :
    dotProduct (u + v) (M.mulVec (u + v)) -
        dotProduct (u - v) (M.mulVec (u - v)) =
      4 * dotProduct u (M.mulVec v) := by
  have hsym : dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
    have h := hM.star_dotProduct_mulVec_comm u v
    simpa using h.symm
  have hplus : dotProduct (u + v) (M.mulVec (u + v)) =
      dotProduct u (M.mulVec u) + dotProduct u (M.mulVec v) +
        dotProduct v (M.mulVec u) + dotProduct v (M.mulVec v) := by
    rw [Matrix.mulVec_add, add_dotProduct]
    simp only [dotProduct_add]
    abel
  have hminus : dotProduct (u - v) (M.mulVec (u - v)) =
      dotProduct u (M.mulVec u) - dotProduct u (M.mulVec v) -
        dotProduct v (M.mulVec u) + dotProduct v (M.mulVec v) := by
    rw [Matrix.mulVec_sub, sub_dotProduct]
    simp only [dotProduct_sub]
    abel
  rw [hplus, hminus, hsym]
  ring

private lemma polarization {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) (hpx : (A x).PosSemidef) (hpy : (A y).PosSemidef)
    (u v : Fin d → ℝ) :
    dotProduct u ((A x - A y).mulVec v) =
      (1 / 4 : ℝ) *
        ((qfun A (u + v) x - qfun A (u - v) x) -
          (qfun A (u + v) y - qfun A (u - v) y)) := by
  have h1 : qfun A (u + v) x - qfun A (u - v) x =
      4 * dotProduct u ((A x).mulVec v) := by
    simpa [qfun] using quad_polarization hpx.isHermitian u v
  have h2 : qfun A (u + v) y - qfun A (u - v) y =
      4 * dotProduct u ((A y).mulVec v) := by
    simpa [qfun] using quad_polarization hpy.isHermitian u v
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  ring

private lemma sqrt_add_le_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b = 2 * c + 2 * d) :
    Real.sqrt a + Real.sqrt b ≤ 2 * (Real.sqrt c + Real.sqrt d) := by
  have hnonnegL : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hnonnegR : 0 ≤ 2 * (Real.sqrt c + Real.sqrt d) := by positivity
  have hamgm : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
    have h1 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
    have h2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤
      (2 * (Real.sqrt c + Real.sqrt d)) ^ 2 := by
    have hL : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 * (c + d) := by
      calc
        (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt a * Real.sqrt b := by
          rw [show (Real.sqrt a + Real.sqrt b) ^ 2 =
              (Real.sqrt a) ^ 2 + 2 * Real.sqrt a * Real.sqrt b + (Real.sqrt b) ^ 2 by ring,
            Real.sq_sqrt ha, Real.sq_sqrt hb]
          ring
        _ ≤ a + b + (a + b) := by linarith [hamgm]
        _ = 4 * (c + d) := by linarith [hsum]
    have hR : 4 * (c + d) ≤ (2 * (Real.sqrt c + Real.sqrt d)) ^ 2 := by
      have hc2 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
      have hd2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
      have hcd : 0 ≤ 2 * Real.sqrt c * Real.sqrt d := by positivity
      calc
        4 * (c + d) ≤ 4 * (c + 2 * Real.sqrt c * Real.sqrt d + d) := by
          nlinarith
        _ = 4 * ((Real.sqrt c) ^ 2 + 2 * Real.sqrt c * Real.sqrt d +
              (Real.sqrt d) ^ 2) := by rw [hc2, hd2]
        _ = (2 * (Real.sqrt c + Real.sqrt d)) ^ 2 := by ring
    exact hL.trans hR
  exact (sq_le_sq₀ hnonnegL hnonnegR).mp hsq

/-- Mixed quadratic-form estimate with a smooth, compactly supported, positive semidefinite
coefficient matrix. -/
theorem mixed {d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hk : HasCompactSupport A) (hp : ∀ x, (A x).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y u v : Fin d → ℝ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |dotProduct u ((A x - A y).mulVec v)| ≤
        C * ‖x - y‖ *
          (Real.sqrt (dotProduct u ((A x).mulVec u)) +
            Real.sqrt (dotProduct v ((A y).mulVec v)) + ‖x - y‖) := by
  obtain ⟨L, hL1, hderiv⟩ := exists_quadratic_deriv_bound A ha hk
  have hL0 : 0 ≤ L := by linarith
  refine ⟨2 * L, by linarith, ?_⟩
  intro x y u v hu hv
  have hqnonneg : ∀ (w z : Fin d → ℝ), 0 ≤ qfun A w z := by
    intro w z
    have h := (hp z).dotProduct_mulVec_nonneg w
    simpa [qfun] using h
  have hw_plus : ‖u + v‖ ≤ 2 := by
    calc
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ 1 + 1 := add_le_add hu hv
      _ = 2 := by norm_num
  have hw_minus : ‖u - v‖ ≤ 2 := by
    calc
      ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ 1 + 1 := add_le_add hu hv
      _ = 2 := by norm_num
  have hplus := qfun_scalar_diff_le A ha hp hL1 hderiv (u + v) x y hw_plus
  have hminus := qfun_scalar_diff_le A ha hp hL1 hderiv (u - v) x y hw_minus
  have hpar_x : qfun A (u + v) x + qfun A (u - v) x =
      2 * qfun A u x + 2 * qfun A v x := by
    simp only [qfun, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  have hpar_y : qfun A (u + v) y + qfun A (u - v) y =
      2 * qfun A u y + 2 * qfun A v y := by
    simp only [qfun, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  have hsqrt_x := sqrt_add_le_two (hqnonneg (u + v) x) (hqnonneg (u - v) x)
    (hqnonneg u x) (hqnonneg v x) hpar_x
  have hsqrt_y := sqrt_add_le_two (hqnonneg (u + v) y) (hqnonneg (u - v) y)
    (hqnonneg u y) (hqnonneg v y) hpar_y
  have hu_sqrt := qfun_sqrt_sub_le A ha hp hL1 hderiv u x y hu
  have hv_sqrt := qfun_sqrt_sub_le A ha hp hL1 hderiv v x y hv
  have hqvx_le : Real.sqrt (qfun A v x) ≤
      Real.sqrt (qfun A v y) + Real.sqrt L * ‖x - y‖ := by
    have h := (abs_le.mp hv_sqrt).2
    linarith
  have hquy_le : Real.sqrt (qfun A u y) ≤
      Real.sqrt (qfun A u x) + Real.sqrt L * ‖x - y‖ := by
    have h := (abs_le.mp hu_sqrt).1
    linarith
  have hsqrt_le : Real.sqrt L ≤ L := by
    nlinarith [Real.sq_sqrt hL0, Real.sqrt_nonneg L, hL1, sq_nonneg (Real.sqrt L - L)]
  have hstep1 : |dotProduct u ((A x - A y).mulVec v)| ≤
      (1 / 4 : ℝ) *
        (|qfun A (u + v) x - qfun A (u + v) y| +
         |qfun A (u - v) x - qfun A (u - v) y|) := by
    rw [polarization A x y (hp x) (hp y) u v]
    have hrearr :
        (1 / 4 : ℝ) * ((qfun A (u + v) x - qfun A (u - v) x) -
            (qfun A (u + v) y - qfun A (u - v) y)) =
          (1 / 4 : ℝ) *
            ((qfun A (u + v) x - qfun A (u + v) y) -
              (qfun A (u - v) x - qfun A (u - v) y)) := by ring
    rw [hrearr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hstep2 : (1 / 4 : ℝ) *
        (|qfun A (u + v) x - qfun A (u + v) y| +
         |qfun A (u - v) x - qfun A (u - v) y|) ≤
      (1 / 2) * Real.sqrt L * ‖x - y‖ *
        ((Real.sqrt (qfun A (u + v) x) + Real.sqrt (qfun A (u + v) y)) +
         (Real.sqrt (qfun A (u - v) x) + Real.sqrt (qfun A (u - v) y))) := by
    have hsum := add_le_add hplus hminus
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine hmul.trans_eq ?_
    ring
  have hstep3 : (1 / 2) * Real.sqrt L * ‖x - y‖ *
        ((Real.sqrt (qfun A (u + v) x) + Real.sqrt (qfun A (u + v) y)) +
         (Real.sqrt (qfun A (u - v) x) + Real.sqrt (qfun A (u - v) y))) ≤
      Real.sqrt L * ‖x - y‖ *
        (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v x) +
          Real.sqrt (qfun A u y) + Real.sqrt (qfun A v y)) := by
    calc
      (1 / 2) * Real.sqrt L * ‖x - y‖ *
          ((Real.sqrt (qfun A (u + v) x) + Real.sqrt (qfun A (u + v) y)) +
            (Real.sqrt (qfun A (u - v) x) + Real.sqrt (qfun A (u - v) y)))
          ≤ (1 / 2) * Real.sqrt L * ‖x - y‖ *
              (2 * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v x)) +
                2 * (Real.sqrt (qfun A u y) + Real.sqrt (qfun A v y))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hsqrt_x, hsqrt_y]
      _ = Real.sqrt L * ‖x - y‖ *
            (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v x) +
              Real.sqrt (qfun A u y) + Real.sqrt (qfun A v y)) := by ring
  have hstep4 : Real.sqrt L * ‖x - y‖ *
        (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v x) +
          Real.sqrt (qfun A u y) + Real.sqrt (qfun A v y)) ≤
      Real.sqrt L * ‖x - y‖ *
        (2 * Real.sqrt (qfun A u x) + 2 * Real.sqrt (qfun A v y) +
          2 * Real.sqrt L * ‖x - y‖) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hqvx_le, hquy_le]
  have hstep5 : Real.sqrt L * ‖x - y‖ *
        (2 * Real.sqrt (qfun A u x) + 2 * Real.sqrt (qfun A v y) +
          2 * Real.sqrt L * ‖x - y‖) ≤
      2 * L * ‖x - y‖ *
        (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y) + ‖x - y‖) := by
    have hcoef : 2 * Real.sqrt L ≤ 2 * L := by linarith
    have hprod : 2 * Real.sqrt L *
          (‖x - y‖ * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y))) ≤
        2 * L * (‖x - y‖ * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y))) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    calc
      Real.sqrt L * ‖x - y‖ *
          (2 * Real.sqrt (qfun A u x) + 2 * Real.sqrt (qfun A v y) +
            2 * Real.sqrt L * ‖x - y‖)
          = 2 * Real.sqrt L *
              (‖x - y‖ * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y))) +
            2 * (Real.sqrt L) ^ 2 * ‖x - y‖ ^ 2 := by ring
      _ = 2 * Real.sqrt L *
              (‖x - y‖ * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y))) +
            2 * L * ‖x - y‖ ^ 2 := by
            rw [Real.sq_sqrt hL0]
      _ ≤ 2 * L * (‖x - y‖ * (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y))) +
            2 * L * ‖x - y‖ ^ 2 := by gcongr
      _ = 2 * L * ‖x - y‖ *
            (Real.sqrt (qfun A u x) + Real.sqrt (qfun A v y) + ‖x - y‖) := by ring
  have answer := hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  simpa [qfun] using answer

end QuadraticBound

end Kallenberg.Internal.StochasticGeometry
