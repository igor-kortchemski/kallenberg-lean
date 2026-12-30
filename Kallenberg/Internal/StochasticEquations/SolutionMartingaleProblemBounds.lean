/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration

/-! # The processes of a martingale problem with bounded coefficients

For coefficients bounded by a constant, the processes `M^f` of the martingale problem have an
explicit bound, and they converge when the coefficients and the path converge. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

variable {d : ℕ}

/-- For `f` of class `C²` with compact support, the numbers `½ ∑ A_ij ∂²_ij f(y) + ∑ β_i ∂_i f(y)`
are bounded, uniformly in `y` and in the coefficients `A` and `β` with entries bounded by `K`. -/
theorem abs_secondOrderOperator_le_of_bound {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : Matrix (Fin d) (Fin d) ℝ) (β y : Fin d → ℝ),
      (∀ i j, |A i j| ≤ K) → (∀ i, |β i| ≤ K) → |secondOrderOperator A β f y| ≤ B := by
  obtain ⟨Kf, hKf⟩ := exists_enorm_secondOrderOperator_le hf hfc
  refine ⟨Kf * (∑ _i : Fin d, ∑ _j : Fin d, K + ∑ _i : Fin d, K), by positivity, fun A β y hA hβ ↦ ?_⟩
  have h := hKf A β y
  simp only [enorm_eq_nnnorm] at h
  have h1 : ‖secondOrderOperator A β f y‖₊ ≤ Kf * (∑ i, ∑ j, ‖A i j‖₊ + ∑ i, ‖β i‖₊) := by exact_mod_cast h
  have h2 : |secondOrderOperator A β f y| ≤ Kf * (∑ i, ∑ j, |A i j| + ∑ i, |β i|) := by
    simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using NNReal.coe_le_coe.2 h1
  refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) Kf.2)
  · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA i j
  · exact Finset.sum_le_sum fun i _ ↦ hβ i

/-- If `|f| ≤ F` and `|A_s f(x)| ≤ B` for all coefficients bounded by `K`, then
`|M^f_t| ≤ (2 F⁺ + B) (1 + t)`. -/
theorem abs_martingaleProblemProcess_le_of_bound {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {K : ℝ} (hKbdd : ∀ t x, (∀ i j, |a t x i j| ≤ K) ∧ ∀ i, |b t x i| ≤ K)
    {f : C₀(Fin d → ℝ, ℝ)} {F B : ℝ} (hF : ∀ y : Fin d → ℝ, ‖f y‖ ≤ F) (hB0 : 0 ≤ B)
    (hBbound : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (β y : Fin d → ℝ),
      (∀ i j, |A i j| ≤ K) → (∀ i, |β i| ≤ K) → |secondOrderOperator A β f y| ≤ B) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    |martingaleProblemProcess a b f t x| ≤ (2 * max F 0 + B) * (1 + (t : ℝ)) := by
  have hint : |∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) f (x s) ∂lebesgueNNReal| ≤ B * (t : ℝ) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
      (f := fun s : ℝ≥0 ↦ secondOrderOperator (a s x) (b s x) f (x s)) (C := B)
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness) fun s _ ↦ hBbound _ _ _ (hKbdd s x).1 (hKbdd s x).2
    simpa [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] using h
  have hf (y : Fin d → ℝ) : |f y| ≤ max F 0 := (hF y).trans (le_max_left F 0)
  have h1 := abs_sub (f (x t) - f (x 0)) (∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) f (x s) ∂lebesgueNNReal)
  have h2 := abs_sub (f (x t)) (f (x 0))
  rw [martingaleProblemProcess]
  nlinarith [hf (x t), hf (x 0), le_max_right F 0, NNReal.coe_nonneg t, mul_nonneg (le_max_right F 0) (NNReal.coe_nonneg t)]

/-- Convergence of the processes `M^f` for uniformly bounded coefficients: if `x_n → x` and the
coefficients at `(s, x_n)` converge for every `s` to those at `(s, x)`, then
`M^f_t(x_n) → M^f_t(x)`. -/
theorem tendsto_martingaleProblemProcess {a : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {a₀ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b₀ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (han : ∀ n, IsProgressiveFunctional (a n)) (hbn : ∀ n, IsProgressiveFunctional (b n))
    {K : ℝ} (hK0 : 0 ≤ K) (hbdds : ∀ n t x, (∀ i j, |a n t x i j| ≤ K) ∧ ∀ i, |b n t x i| ≤ K)
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) {t : ℝ≥0} {xn : ℕ → C(ℝ≥0, Fin d → ℝ)} {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : Tendsto xn atTop (𝓝 x))
    (hcoef : ∀ s : ℝ≥0, Tendsto (fun n ↦ a n s (xn n)) atTop (𝓝 (a₀ s x)) ∧ Tendsto (fun n ↦ b n s (xn n)) atTop (𝓝 (b₀ s x))) :
    Tendsto (fun n ↦ martingaleProblemProcess (a n) (b n) f t (xn n)) atTop (𝓝 (martingaleProblemProcess a₀ b₀ f t x)) := by
  have hf2 := contDiff_two_of_mem_smoothCompactSupport hf
  obtain ⟨B, -, hB⟩ := abs_secondOrderOperator_le_of_bound hf2 hf.2 hK0
  have hx_eval (s : ℝ≥0) : Tendsto (fun n ↦ xn n s) atTop (𝓝 (x s)) := ((continuous_eval_const s).tendsto x).comp hx
  have hf_eval (s : ℝ≥0) : Tendsto (fun n ↦ f (xn n s)) atTop (𝓝 (f (x s))) := (f.continuous.tendsto (x s)).comp (hx_eval s)
  have hlim (s : ℝ≥0) : Tendsto (fun n ↦ secondOrderOperator (a n s (xn n)) (b n s (xn n)) f (xn n s)) atTop
      (𝓝 (secondOrderOperator (a₀ s x) (b₀ s x) f (x s))) := by
    have h : Tendsto (fun n ↦ (a n s (xn n), b n s (xn n), xn n s)) atTop (𝓝 (a₀ s x, b₀ s x, x s)) :=
      (hcoef s).1.prodMk_nhds ((hcoef s).2.prodMk_nhds (hx_eval s))
    have hc := continuous_secondOrderOperator hf2
    have h1 := (hc.tendsto (a₀ s x, b₀ s x, x s)).comp h
    simpa only [Function.comp_def] using h1
  simp only [martingaleProblemProcess]
  refine ((hf_eval t).sub (hf_eval 0)).sub ?_
  have hfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_) (integrable_const B)
    (fun n ↦ ae_of_all _ fun s ↦ hB _ _ _ (hbdds n s (xn n)).1 (hbdds n s (xn n)).2) (ae_of_all _ hlim)
  exact (measurable_path_of_isProgressive (isStronglyProgressive_secondOrderOperator (han n) (hbn n) hf2).isProgressive
    (xn n)).aestronglyMeasurable

end Kallenberg.Internal.StochasticEquations
