/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.InfinitelyDivisible.Iid
-- `import all` for the private `eq_one_of_convex_of_continuousOn_of_pow_eq_one`
import all Kallenberg.Internal.InfinitelyDivisible.Iid

/-! # Auxiliary results: Recovering fractional powers on compact balls

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.FunctionalConvergence.BlockPowers

/-- On a convex set, a continuous function `φ` with `φ 0 = 1` whose `N`-th power stays within
relative distance `1` of `exp g` is the exponential of the continuous branch
`(g + log (φ ^ N / exp g)) / N`. -/
private lemma eq_exp_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) (h0 : (0 : E) ∈ U) {φ g : E → ℂ}
    (hφ : Continuous φ) (hφ0 : φ 0 = 1) (hg : Continuous g) (hg0 : g 0 = 0)
    {N : ℕ} (hN : N ≠ 0)
    (hq : ∀ y ∈ U, ‖φ y ^ N / Complex.exp (g y) - 1‖ < 1) {x : E} (hx : x ∈ U) :
    φ x = Complex.exp ((g x + Complex.log (φ x ^ N / Complex.exp (g x))) / N) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hslit : ∀ y ∈ U, φ y ^ N / Complex.exp (g y) ∈ Complex.slitPlane := fun y hy ↦ by
    simpa using Complex.mem_slitPlane_of_norm_lt_one (hq y hy)
  have hquot : Continuous fun y ↦ φ y ^ N / Complex.exp (g y) :=
    (hφ.pow N).div (Complex.continuous_exp.comp hg) fun y ↦ Complex.exp_ne_zero _
  have hlog : ContinuousOn (fun y ↦ Complex.log (φ y ^ N / Complex.exp (g y))) U :=
    hquot.continuousOn.clog hslit
  have hcont : ContinuousOn
      (fun y ↦ φ y / Complex.exp
        ((g y + Complex.log (φ y ^ N / Complex.exp (g y))) / N)) U :=
    hφ.continuousOn.div
      (Complex.continuous_exp.comp_continuousOn ((hg.continuousOn.add hlog).div_const _))
      fun y _ ↦ Complex.exp_ne_zero _
  have hpow : ∀ y ∈ U, (φ y / Complex.exp
      ((g y + Complex.log (φ y ^ N / Complex.exp (g y))) / N)) ^ N = 1 := fun y hy ↦ by
    have hne := Complex.slitPlane_ne_zero (hslit y hy)
    have hφN : φ y ^ N ≠ 0 := fun h ↦ hne (by rw [h, zero_div])
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hNC, Complex.exp_add,
      Complex.exp_log hne, mul_div_cancel₀ _ (Complex.exp_ne_zero _), div_self hφN]
  have hone := Kallenberg.Internal.InfinitelyDivisible.eq_one_of_convex_of_continuousOn_of_pow_eq_one
    hU hcont hN hpow h0 (by simp [hφ0, hg0]) x hx
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hone

/-- If the powers `f n ^ m n` of continuous functions with value `1` at `0` converge to `exp g`
uniformly on closed balls, with `g` continuous and `g 0 = 0`, and if `k n / m n → t`, then the
powers `f n ^ k n` converge pointwise to `exp (t * g)`. -/
theorem tendsto_pow_of_tendsto_div {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ n, Continuous (f n)) (hf0 : ∀ n, f n 0 = 1)
    (hg : Continuous g) (hg0 : g 0 = 0) {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hu : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn (fun n x => f n x ^ (m n))
      (fun x => Complex.exp (g x)) atTop (Metric.closedBall 0 R))
    {t : ℝ} (hk : Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 t))
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => f n x ^ (k n)) atTop (𝓝 (Complex.exp ((t : ℂ) * g x))) := by
  have hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖ := by simp
  have h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 ‖x‖ := by simp
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖).exists_isMinOn
    ⟨x, hxK⟩ (Complex.continuous_exp.comp hg).norm.continuousOn
  have hzpos : 0 < ‖Complex.exp (g z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖,
      ‖f n y ^ m n / Complex.exp (g y) - 1‖ < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu ‖x‖ (norm_nonneg x)) _ hzpos] with n hn y hy
    have hy0 : Complex.exp (g y) ≠ 0 := Complex.exp_ne_zero _
    rw [div_sub_one hy0, norm_div, div_lt_one (norm_pos_iff.mpr hy0), ← dist_eq_norm, dist_comm]
    exact (hn y hy).trans_le (hz hy)
  have hEq : ∀ᶠ n in atTop, Complex.exp ((((k n : ℝ) / m n : ℝ) : ℂ) *
      (g x + Complex.log (f n x ^ m n / Complex.exp (g x)))) = f n x ^ k n := by
    filter_upwards [hev, hm.eventually_ne_atTop 0] with n hn hmn
    conv_rhs => rw [eq_exp_branch (convex_closedBall _ _) h0K (hf n) (hf0 n) hg hg0 hmn hn hxK]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine Tendsto.congr' hEq ?_
  have hquot : Tendsto (fun n ↦ f n x ^ m n / Complex.exp (g x)) atTop (𝓝 1) := by
    have h := ((hu ‖x‖ (norm_nonneg x)).tendsto_at hxK).div_const (Complex.exp (g x))
    rwa [div_self (Complex.exp_ne_zero _)] at h
  have hlog : Tendsto (fun n ↦ Complex.log (f n x ^ m n / Complex.exp (g x))) atTop (𝓝 0) := by
    simpa using hquot.clog Complex.one_mem_slitPlane
  have hsum : Tendsto (fun n ↦ g x + Complex.log (f n x ^ m n / Complex.exp (g x))) atTop
      (𝓝 (g x)) := by
    simpa using hlog.const_add (g x)
  exact (Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto t).comp hk).mul hsum)

end Kallenberg.Internal.FunctionalConvergence.BlockPowers
