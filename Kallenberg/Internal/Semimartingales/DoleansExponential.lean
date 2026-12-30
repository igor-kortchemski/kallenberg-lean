/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ItoFormulaJumps
public import Kallenberg.Internal.Semimartingales.DoleansProductConvergence
public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Discounted.PointCompensator
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # The Doléans exponential is the unique solution (Theorem 20.8)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Left limits and jumps of regular paths -/

section Paths

/-- The left limits of a continuous function of two regular paths. -/
private lemma leftLim_comp₂_of_isCadlag {E : Type*} [TopologicalSpace E] [T2Space E] {x y : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hy : IsCadlag y) {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) (t : ℝ≥0) :
    Function.leftLim (fun s ↦ F (x s) (y s)) t = F (Function.leftLim x t) (Function.leftLim y t) := by
  by_cases h : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h)
      ((hF.tendsto (Function.leftLim x t, Function.leftLim y t)).comp
        ((hx.tendsto_nhdsLT_leftLim t).prodMk_nhds (hy.tendsto_nhdsLT_leftLim t)))

/-- Adding a constant to a regular path does not change its jumps. -/
private lemma pathJump_eq_of_eq_const_add {x y : ℝ≥0 → ℝ} {c : ℝ} (hy : IsCadlag y) (h : ∀ t, x t = c + y t) (t : ℝ≥0) :
    pathJump x t = pathJump y t := by
  obtain rfl : x = fun t ↦ c + y t := funext h
  have h1 := leftLim_comp₂_of_isCadlag hy hy (F := fun a _ ↦ c + a) (by fun_prop) t
  simp only [pathJump]
  rw [h1]
  ring

/-- The left limits of a regular path are integrable on `(0, t]` for `|dα|`. -/
private lemma integrableOn_leftLim {w α : ℝ≥0 → ℝ} (hw : IsCadlag w) (hα : LocallyBoundedVariationOn α Set.univ)
    (hαc : IsRightContinuous α) (t : ℝ≥0) :
    IntegrableOn (Function.leftLim w) (Set.Ioc 0 t) (pathVariationMeasure α) := by
  obtain ⟨C, -, -, hC⟩ := exists_bound_leftLim_of_isCadlag hw t
  exact integrableOn_pathVariationMeasure_of_bound hα hαc (Kallenberg.Internal.Discounted.measurable_leftLim_of_isCadlag hw)
    fun s _ hs ↦ hC s hs

/-! ### Uniqueness for a linear equation -/

/-- Step for [kallenberg2021], Theorem 20.8, uniqueness: a regular path `w` with
`w_t = ∫_{(0, t]} w_{s-} dα_s` for all `t`, where `α` is right-continuous and of locally finite
variation, is `0`. -/
theorem eq_zero_of_eq_pathIntegral_leftLim {w α : ℝ≥0 → ℝ} (hw : IsCadlag w)
    (hα : LocallyBoundedVariationOn α Set.univ) (hαc : IsRightContinuous α)
    (h : ∀ t, w t = pathIntegral (fun s ↦ Function.leftLim w s) α t) (t : ℝ≥0) : w t = 0 := by
  by_contra hne
  set A : Set ℝ≥0 := {t | w t ≠ 0} with hA
  have hAne : A.Nonempty := ⟨t, hne⟩
  set T : ℝ≥0 := sInf A with hT
  have hlt : ∀ s < T, w s = 0 := fun s hs ↦ by
    by_contra h1
    exact absurd (csInf_le' (show s ∈ A from h1)) (not_le.2 hs)
  have hleft : ∀ s, 0 < s → s ≤ T → Function.leftLim w s = 0 := fun s hs hsT ↦ by
    have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hlt r (lt_of_lt_of_le hr hsT)).symm
  have hv := isRightContinuous_pathVariation hα hαc
  have hvm := monotone_pathVariation hα
  obtain ⟨u, huT, hu⟩ : ∃ u, T < u ∧ pathVariation α u < pathVariation α T + 1 / 2 := by
    have h1 : ∀ᶠ u in 𝓝[>] T, pathVariation α u < pathVariation α T + 1 / 2 :=
      (hv T).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨u, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨u, h3, h2⟩
  -- a bound `C` on `[0, u]` can be replaced by `C / 2`
  have hhalf : ∀ C : ℝ, 0 ≤ C → (∀ s ≤ u, |w s| ≤ C) → ∀ s ≤ u, |w s| ≤ C / 2 := by
    intro C hC0 hC s hs
    have hCl : ∀ r, 0 < r → r ≤ u → |Function.leftLim w r| ≤ C := fun r hr hru ↦ by
      have hnb : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
      refine le_of_tendsto (hw.tendsto_nhdsLT_leftLim r).abs ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hC q ((le_of_lt hq).trans hru)
    have h1 : ‖w s‖ₑ ≤ ∫⁻ r in Set.Ioc 0 s, ‖Function.leftLim w r‖ₑ ∂pathVariationMeasure α := by
      rw [h s]
      exact (pathIntegral_spec hα hαc).2.2.1 _ s (integrableOn_leftLim hw hα hαc s)
    have h2 : ∫⁻ r in Set.Ioc 0 s, ‖Function.leftLim w r‖ₑ ∂pathVariationMeasure α ≤
        ∫⁻ r in Set.Ioc 0 s, (Set.Ioc T u).indicator (fun _ ↦ ENNReal.ofReal C) r ∂pathVariationMeasure α := by
      refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
      by_cases hrT : r ≤ T
      · rw [hleft r hr.1 hrT, enorm_zero]
        exact zero_le
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioc T u from ⟨not_le.1 hrT, hr.2.trans hs⟩), Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hCl r hr.1 (hr.2.trans hs))
    have h3 : ∫⁻ r in Set.Ioc 0 s, (Set.Ioc T u).indicator (fun _ ↦ ENNReal.ofReal C) r ∂pathVariationMeasure α ≤
        ENNReal.ofReal (C / 2) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, pathVariationMeasure,
        (Kallenberg.Internal.Compensator.pathMeasure_spec hvm hv).1, ← ENNReal.ofReal_mul hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
    have h4 := (h1.trans h2).trans h3
    rw [Real.enorm_eq_ofReal_abs] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h4
  obtain ⟨C, hC0, hC, -⟩ := exists_bound_leftLim_of_isCadlag hw u
  have hpow : ∀ n : ℕ, ∀ s ≤ u, |w s| ≤ C * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro s hs
      have h1 := hhalf _ (by positivity) ih s hs
      rw [pow_succ]
      linarith
  have hzero : ∀ s ≤ u, w s = 0 := fun s hs ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at h1
    exact abs_nonpos_iff.1 (ge_of_tendsto' h1 fun n ↦ hpow n s hs)
  have h1 : u ≤ T := le_csInf hAne fun s hs ↦ by
    by_contra h2
    exact hs (hzero s (not_le.1 h2).le)
  exact absurd huT (not_lt.2 h1)

/-! ### Sums over the times before `t` -/

/-- Two regular paths `w` with `w_t = 1 + ∑_{s ≤ t} w_{s-} a_s` are equal. -/
private lemma eq_of_eq_one_add_tsum_leftLim {a v w : ℝ≥0 → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) (hv : IsCadlag v) (hw : IsCadlag w)
    (hve : ∀ t, v t = 1 + ∑' s : Set.Iic t, Function.leftLim v (s : ℝ≥0) * a (s : ℝ≥0))
    (hwe : ∀ t, w t = 1 + ∑' s : Set.Iic t, Function.leftLim w (s : ℝ≥0) * a (s : ℝ≥0)) (t : ℝ≥0) : w t = v t := by
  have hbv := locallyBoundedVariationOn_tsum_Iic ha
  have hrc := (isCadlag_tsum_Iic ha).isRightContinuous
  have hint {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
      pathIntegral (fun s ↦ Function.leftLim x s) (fun t ↦ ∑' s : Set.Iic t, a (s : ℝ≥0)) t =
        pathIntegral (fun s ↦ Function.leftLim x s) (fun s ↦ finiteVariationContinuousPart
          (fun t (_ : Unit) ↦ ∑' s : Set.Iic t, a (s : ℝ≥0)) s ()) t +
          ∑' s : Set.Iic t, Function.leftLim x (s : ℝ≥0) * a (s : ℝ≥0) := by
    have h1 := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      (A := fun t (_ : Unit) ↦ ∑' s : Set.Iic t, a (s : ℝ≥0)) (ω := ()) hbv hrc).2.2.2.2 _ t (integrableOn_leftLim hx hbv hrc t)
    simpa only [pathJump_tsum_Iic ha0 ha] using h1
  have hc : (fun s ↦ finiteVariationContinuousPart (fun t (_ : Unit) ↦ ∑' s : Set.Iic t, a (s : ℝ≥0)) s ()) = fun _ ↦ 0 := by
    funext s
    simp only [finiteVariationContinuousPart, pathJump_tsum_Iic ha0 ha, sub_self]
  have hz (x : ℝ≥0 → ℝ) (t : ℝ≥0) : pathIntegral x (fun _ ↦ 0) t = 0 :=
    finiteVariationIntegral_zero_right (fun s (_ : Unit) ↦ x s) t ()
  have hd : IsCadlag fun t ↦ w t - v t := hw.fun_sub hv
  have h := eq_zero_of_eq_pathIntegral_leftLim hd hbv hrc (fun t ↦ ?_) t
  · linarith
  · have hl : (fun s ↦ Function.leftLim (fun t ↦ w t - v t) s) = fun s ↦ Function.leftLim w s - Function.leftLim v s :=
      funext fun s ↦ leftLim_comp₂_of_isCadlag hw hv (F := fun a b ↦ a - b) (by fun_prop) s
    rw [hl, pathIntegral_sub hbv hrc (integrableOn_leftLim hw hbv hrc t) (integrableOn_leftLim hv hbv hrc t),
      hint hw, hint hv, hc, hz, hz, hve t, hwe t]
    ring

/-! ### The product of the factors `(1 + Δx) exp (-Δx)` -/

/-- The path `v_t = ∏_{s ≤ t} (1 + Δx_s) exp (-Δx_s)` is regular, starts at `1`, has locally finite
variation, solves `v_t = 1 + ∑_{s ≤ t} v_{s-} a_s` with `a_s = (1 + Δx_s) exp (-Δx_s) - 1`, and has
the jumps `v_- a`. -/
private lemma doleansProduct_spec {x : ℝ≥0 → ℝ} (hsum : ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦
      |(1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1|)
    {v : ℝ≥0 → ℝ} (hv : v = fun t ↦ ∏' s : Set.Iic t, (1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0))) :
    IsCadlag v ∧ v 0 = 1 ∧ LocallyBoundedVariationOn v Set.univ ∧
      (∀ t, v t = 1 + ∑' s : Set.Iic t, Function.leftLim v (s : ℝ≥0) *
        ((1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1)) ∧
      (∀ t, pathJump v t = Function.leftLim v t * ((1 + pathJump x t) * Real.exp (-pathJump x t) - 1)) ∧
      ∀ (u : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn u (Set.Ioc 0 t) (pathVariationMeasure v) →
        pathIntegral u v t = ∑' s : Set.Iic t, u s * pathJump v (s : ℝ≥0) := by
  let a : ℝ≥0 → ℝ := fun s ↦ (1 + pathJump x s) * Real.exp (-pathJump x s) - 1
  have ha0 : a 0 = 0 := by simp [a, Kallenberg.Internal.Compensator.pathJump_zero]
  have hva : v = fun t ↦ ∏' s : Set.Iic t, (1 + a s) := by
    rw [hv]
    funext t
    exact tprod_congr fun s ↦ by simp only [a]; ring
  obtain ⟨h1, -, h3, h4, h5⟩ := tprod_one_add_eq_one_add_tsum ha0 hsum
  rw [← hva] at h1 h4 h5
  have hcad : IsCadlag v := by
    refine ⟨h1, fun t ↦ ?_⟩
    obtain ⟨p, q, hp, hq, h⟩ := h4.exists_monotoneOn_sub_monotoneOn
    rw [h]
    exact ⟨_, ((monotoneOn_univ.1 hp).tendsto_leftLim t).sub ((monotoneOn_univ.1 hq).tendsto_leftLim t)⟩
  have heq : ∀ t, v t = 1 + ∑' s : Set.Iic t, Function.leftLim v (s : ℝ≥0) * a s := fun t ↦ by
    rw [← h5 t, hva]
  have hb (t : ℝ≥0) : Summable fun s : Set.Iic t ↦ |Function.leftLim v (s : ℝ≥0) * a s| := by
    obtain ⟨C, -, -, hC⟩ := exists_bound_leftLim_of_isCadlag hcad t
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun s ↦ ?_) ((hsum t).mul_left C)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC s s.2) (abs_nonneg _)
  have hjump (t : ℝ≥0) : pathJump v t = Function.leftLim v t * a t := by
    have h6 := pathJump_tsum_Iic (a := fun s ↦ Function.leftLim v s * a s) (by simp [ha0]) hb t
    have h7 : IsCadlag fun t : ℝ≥0 ↦ ∑' s : Set.Iic t, (fun s ↦ Function.leftLim v s * a s) (s : ℝ≥0) :=
      isCadlag_tsum_Iic (a := fun s ↦ Function.leftLim v s * a s) hb
    have h8 := pathJump_eq_of_eq_const_add (x := v) (c := 1) h7 heq t
    exact h8.trans h6
  refine ⟨hcad, ?_, h4, heq, hjump, fun u t hu ↦ ?_⟩
  · rw [hva]
    exact h3
  · have h6 := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      (A := fun t (_ : Unit) ↦ v t) (ω := ()) h4 h1).2.2.2.2 u t hu
    have h7 : (fun s ↦ finiteVariationContinuousPart (fun t (_ : Unit) ↦ v t) s ()) = fun _ ↦ 1 := by
      funext s
      simp only [finiteVariationContinuousPart, hjump]
      rw [heq s]
      ring
    rw [h7, pathIntegral_const_integrator, zero_add] at h6
    exact h6

/-! ### A perturbation of the factors with values in the domain of the logarithm -/

/-- A continuous cut-off: it is `0` on `[-1 / (n + 1), 1 / (n + 1)]`, and tends to `1` off `0`. -/
private noncomputable def factorCutoff (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (((n : ℝ) + 1) * |x| - 1))

private lemma factorCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ factorCutoff n x := le_min zero_le_one (le_max_left _ _)

private lemma factorCutoff_le_one (n : ℕ) (x : ℝ) : factorCutoff n x ≤ 1 := min_le_left _ _

private lemma factorCutoff_eq_zero {n : ℕ} {x : ℝ} (h : |x| ≤ 1 / ((n : ℝ) + 1)) : factorCutoff n x = 0 := by
  have h1 : ((n : ℝ) + 1) * |x| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  rw [factorCutoff, max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma tendsto_factorCutoff {x : ℝ} (hx : x ≠ 0) : Tendsto (fun n ↦ factorCutoff n x) atTop (𝓝 1) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / |x|)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 ≤ ((n : ℝ) + 1) * |x| := by
    rw [div_le_iff₀ hx'] at hN
    nlinarith
  rw [factorCutoff, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- The factor `(1 + x) exp (-x)`, cut off near `0`, with a small imaginary part, so that it has a
continuous logarithm. -/
private noncomputable def perturbedFactor (n : ℕ) (x : ℝ) : ℂ :=
  1 + (factorCutoff n x : ℂ) * ((((1 + x) * Real.exp (-x) - 1 : ℝ) : ℂ) + ((x ^ 2 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)

private lemma perturbedFactor_mem_slitPlane (n : ℕ) (x : ℝ) : perturbedFactor n x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : factorCutoff n x = 0
  · left
    simp [perturbedFactor, h]
  · right
    have hx : x ≠ 0 := by
      rintro rfl
      exact h (factorCutoff_eq_zero (by rw [abs_zero]; positivity))
    have h1 : (perturbedFactor n x).im = factorCutoff n x * (x ^ 2 / ((n : ℝ) + 1)) := by
      simp [perturbedFactor, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_mul, -Complex.ofReal_sub]
    rw [h1]
    exact mul_ne_zero h (by positivity)

private lemma continuous_log_perturbedFactor (n : ℕ) : Continuous fun x ↦ Complex.log (perturbedFactor n x) := by
  have h1 : Continuous (perturbedFactor n) := by
    unfold perturbedFactor factorCutoff
    fun_prop
  exact continuous_iff_continuousAt.2 fun x ↦ (continuousAt_clog (perturbedFactor_mem_slitPlane n x)).comp h1.continuousAt

private lemma log_perturbedFactor_eq_zero {n : ℕ} {x : ℝ} (h : |x| ≤ 1 / ((n : ℝ) + 1)) :
    Complex.log (perturbedFactor n x) = 0 := by
  simp [perturbedFactor, factorCutoff_eq_zero h]

private lemma eventually_log_perturbedFactor_eq_zero (n : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), Complex.log (perturbedFactor n x) = 0 := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 1 / ((n : ℝ) + 1) :=
    continuous_abs.tendsto' 0 0 abs_zero |>.eventually (Iio_mem_nhds (by positivity))
  exact h.mono fun x hx ↦ log_perturbedFactor_eq_zero hx.le

/-- The perturbed products are the exponentials of sums over the jumps, and converge to the product
of the factors `(1 + Δx) exp (-Δx)`. -/
private lemma tendsto_exp_mul_cos_doleansProduct {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0)
    (hsq : Summable fun s : Set.Iic t ↦ pathJump x (s : ℝ≥0) ^ 2)
    (hsum : Summable fun s : Set.Iic t ↦ |(1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1|) :
    Tendsto (fun n ↦ Real.exp (∑' s : Set.Iic t, (Complex.log (perturbedFactor n (pathJump x (s : ℝ≥0)))).re) *
        Real.cos (∑' s : Set.Iic t, (Complex.log (perturbedFactor n (pathJump x (s : ℝ≥0)))).im)) atTop
      (𝓝 (∏' s : Set.Iic t, (1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)))) := by
  let y : Set.Iic t → ℝ := fun s ↦ pathJump x (s : ℝ≥0)
  let a : Set.Iic t → ℝ := fun s ↦ (1 + y s) * Real.exp (-y s) - 1
  have hfin (n : ℕ) : Summable fun s : Set.Iic t ↦ Complex.log (perturbedFactor n (y s)) := by
    refine summable_of_hasFiniteSupport ?_
    refine ((finite_setOf_lt_abs_pathJump hx (t := t) (ε := 1 / ((n : ℝ) + 1)) (by positivity)).preimage
      Subtype.val_injective.injOn).subset fun s hs ↦ ⟨s.2, ?_⟩
    by_contra h
    exact hs (log_perturbedFactor_eq_zero (not_lt.1 h))
  have hexp (n : ℕ) : Real.exp (∑' s, (Complex.log (perturbedFactor n (y s))).re) *
      Real.cos (∑' s, (Complex.log (perturbedFactor n (y s))).im) = (∏' s, perturbedFactor n (y s)).re := by
    have h1 := (hfin n).hasSum.cexp.tprod_eq
    have h2 : (∏' s, perturbedFactor n (y s)) = Complex.exp (∑' s, Complex.log (perturbedFactor n (y s))) := by
      rw [← h1]
      exact tprod_congr fun s ↦ (Complex.exp_log (Complex.slitPlane_ne_zero (perturbedFactor_mem_slitPlane n _))).symm
    rw [h2, Complex.exp_re, Complex.re_tsum (hfin n), Complex.im_tsum (hfin n)]
  have hlim : Tendsto (fun n ↦ ∏' s, perturbedFactor n (y s)) atTop (𝓝 (∏' s, (1 + (a s : ℂ)))) := by
    refine tendsto_tprod_one_add_of_dominated_convergence (bound := fun s ↦ |a s| + y s ^ 2) (hsum.add hsq) (fun s ↦ ?_)
      (.of_forall fun n s ↦ ?_)
    · by_cases h : y s = 0
      · have h1 : a s = 0 := by simp [a, h]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        simp [h1, h]
      · have h1 : Tendsto (fun n : ℕ ↦ y s ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_factorCutoff h)).mul
          ((tendsto_const_nhds (x := (a s : ℂ))).add (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const Complex.I))
        have h3 : ((1 : ℝ) : ℂ) * ((a s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = a s := by simp
        rw [h3] at h2
        exact h2
    · have h1 : y s ^ 2 / ((n : ℝ) + 1) ≤ y s ^ 2 := div_le_self (sq_nonneg _) (by linarith [n.cast_nonneg (α := ℝ)])
      have h2 : 0 ≤ y s ^ 2 / ((n : ℝ) + 1) := by positivity
      have h3 : ‖(a s : ℂ) + ((y s ^ 2 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ ≤ |a s| + y s ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h2]
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (factorCutoff_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (factorCutoff_le_one _ _)).trans h3
  have hreal : (∏' s, (1 + (a s : ℂ))) = ((∏' s : Set.Iic t, (1 + y s) * Real.exp (-y s) : ℝ) : ℂ) := by
    have hM : Multipliable fun s ↦ 1 + a s := Real.multipliable_one_add_of_summable (Summable.of_abs hsum)
    have h1 := (hM.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    have h2 : (∏' s : Set.Iic t, (1 + y s) * Real.exp (-y s)) = ∏' s, (1 + a s) :=
      tprod_congr fun s ↦ by simp only [a]; ring
    rw [h2]
    refine Eq.trans (tprod_congr fun s ↦ ?_) h1
    simp
  rw [hreal] at hlim
  have h := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at h
  exact h.congr fun n ↦ (hexp n).symm

end Paths

/-! ### The product as a process -/

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a complete filtration, a process indistinguishable from an adapted process is adapted. -/
private lemma adapted_congr (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (h : Indistinguishable P X Y) : Adapted 𝓕 Y :=
  fun t ↦ (stronglyAdapted_of_indistinguishable h𝓕 (fun s ↦ (hX s).stronglyMeasurable) h t).measurable

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The product `∏_{s ≤ t} (1 + ΔX_s) exp (-ΔX_s)` is adapted. It is a limit of real parts of
exponentials of adapted sums over the jumps. -/
private lemma adapted_doleansProduct (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    Adapted 𝓕 fun (t : ℝ≥0) (ω : Ω) ↦ ∏' s : Set.Iic t,
      (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  intro t
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).1
  have hXa := adapted_of_isSemimartingale hX
  have hXc := ae_isCadlag_of_isSemimartingale hX
  let G : ℕ → Ω → ℝ := fun n ω ↦
    Real.exp (∑' s : Set.Iic t, (Complex.log (perturbedFactor n (pathJump (fun r ↦ X r ω) (s : ℝ≥0)))).re) *
      Real.cos (∑' s : Set.Iic t, (Complex.log (perturbedFactor n (pathJump (fun r ↦ X r ω) (s : ℝ≥0)))).im)
  have hG (n : ℕ) : Measurable[𝓕 t] (G n) := by
    have h1 := (adapted_tsum_comp_pathJump h𝓕 hXa hXc (Complex.continuous_re.comp (continuous_log_perturbedFactor n))
      ((eventually_log_perturbedFactor_eq_zero n).mono fun x hx ↦ by simp [hx])).1 t
    have h2 := (adapted_tsum_comp_pathJump h𝓕 hXa hXc (Complex.continuous_im.comp (continuous_log_perturbedFactor n))
      ((eventually_log_perturbedFactor_eq_zero n).mono fun x hx ↦ by simp [hx])).1 t
    exact (Real.measurable_exp.comp h1).mul (Real.measurable_cos.comp h2)
  have hlim : Measurable[𝓕 t] fun ω ↦ liminf (fun n ↦ G n ω) atTop := Measurable.liminf hG
  have hae : (fun ω ↦ liminf (fun n ↦ G n ω) atTop) =ᵐ[P] fun ω ↦ ∏' s : Set.Iic t,
      (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
    filter_upwards [hXc, ae_tsum_sq_pathJump_le h𝓕 hQ, ae_multipliable_doleansExponential h𝓕 hX] with ω h1 h2 h3
    exact (tendsto_exp_mul_cos_doleansProduct h1 t (h2 t).1 (h3 t).1).liminf_eq
  exact measurable_of_ae_eq_of_measurable h𝓕 hlim hae.symm

/-! ### Itô's formula for `exp (c Y) U` -/

private lemma hasFDerivAt_const_mul_exp (c k : ℝ) (p : Fin 2 → ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ k * Real.exp (c * p 0))
      (k • (Real.exp (c * p 0) • (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) p :=
  (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).const_mul c).exp).const_mul k

private lemma partialDeriv_zero_exp (c k : ℝ) :
    partialDeriv 0 (fun p : Fin 2 → ℝ ↦ k * Real.exp (c * p 0)) = fun p ↦ c * k * Real.exp (c * p 0) := by
  funext p
  rw [partialDeriv, (hasFDerivAt_const_mul_exp c k p).fderiv]
  simp
  ring

private lemma partialDeriv_one_exp (c k : ℝ) :
    partialDeriv 1 (fun p : Fin 2 → ℝ ↦ k * Real.exp (c * p 0)) = fun _ ↦ 0 := by
  funext p
  rw [partialDeriv, (hasFDerivAt_const_mul_exp c k p).fderiv]
  simp

private lemma partialDeriv_zero_exp_mul (c k : ℝ) :
    partialDeriv 0 (fun p : Fin 2 → ℝ ↦ k * Real.exp (c * p 0) * p 1) = fun p ↦ c * k * Real.exp (c * p 0) * p 1 := by
  funext p
  rw [partialDeriv, ((hasFDerivAt_const_mul_exp c k p).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p)).fderiv]
  simp
  ring

private lemma partialDeriv_one_exp_mul (c k : ℝ) :
    partialDeriv 1 (fun p : Fin 2 → ℝ ↦ k * Real.exp (c * p 0) * p 1) = fun p ↦ k * Real.exp (c * p 0) := by
  funext p
  rw [partialDeriv, ((hasFDerivAt_const_mul_exp c k p).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p)).fderiv]
  simp

/-- Itô's formula for the product `exp (c Y) U`. -/
private lemma ito_exp_mul (h𝓕 : 𝓕.IsCompleteFor P) {Y U I₀ I₁ B C : ℝ≥0 → Ω → ℝ} (c : ℝ)
    (hY : IsSemimartingale 𝓕 P Y) (hU : IsSemimartingale 𝓕 P U)
    (hI₀ : IsPredictableIntegral 𝓕 P Y
      (fun t ω ↦ c * (Real.exp (c * leftLimProcess Y t ω) * leftLimProcess U t ω)) I₀)
    (hI₁ : IsPredictableIntegral 𝓕 P U (fun t ω ↦ Real.exp (c * leftLimProcess Y t ω)) I₁)
    (hB : IsOptionalCovariation 𝓕 P Y Y B) (hC : IsOptionalCovariation 𝓕 P Y U C) :
    ∀ᵐ ω ∂P, ∀ t, Real.exp (c * Y t ω) * U t ω = Real.exp (c * Y 0 ω) * U 0 ω + I₀ t ω + I₁ t ω +
      c ^ 2 / 2 * pathIntegral (fun s ↦ Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω)
        (fun s ↦ finiteVariationContinuousPart B s ω) t +
      c * pathIntegral (fun s ↦ Real.exp (c * leftLimProcess Y s ω)) (fun s ↦ finiteVariationContinuousPart C s ω) t +
      ∑' s : Set.Iic t, (Real.exp (c * Y s ω) * U s ω - Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω -
        c * (Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0) -
        Real.exp (c * leftLimProcess Y s ω) * pathJump (fun r ↦ U r ω) (s : ℝ≥0)) := by
  obtain ⟨D, hD⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hU hU).1
  let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 1 * Real.exp (c * p 0) * p 1
  have hf : ContDiff ℝ 2 f := by
    simp only [f]
    fun_prop
  let X : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω ↦ ![Y t ω, U t ω]
  have hX : IsVectorSemimartingale 𝓕 P X := by
    intro i
    fin_cases i
    exacts [hY, hU]
  have hL : ∀ᵐ ω ∂P, ∀ t, leftLimProcess X t ω = ![leftLimProcess Y t ω, leftLimProcess U t ω] := by
    filter_upwards [ae_isCadlag_of_isSemimartingale hY, ae_isCadlag_of_isSemimartingale hU] with ω h1 h2 t
    refine leftLim_comp₂_of_isCadlag h1 h2 (F := fun a b ↦ ![a, b]) (continuous_pi fun i ↦ ?_) t
    fin_cases i
    exacts [continuous_fst, continuous_snd]
  have hp0 : partialDeriv 0 f = fun p ↦ c * 1 * Real.exp (c * p 0) * p 1 := partialDeriv_zero_exp_mul c 1
  have hp1 : partialDeriv 1 f = fun p ↦ 1 * Real.exp (c * p 0) := partialDeriv_one_exp_mul c 1
  have hI : ∀ i, IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω))
      ((![I₀, I₁] : Fin 2 → ℝ≥0 → Ω → ℝ) i) := by
    intro i
    fin_cases i
    · refine IsPredictableIntegral.congr_indistinguishable h𝓕 hI₀ (.refl P Y) ?_ (.refl P I₀)
      filter_upwards [hL] with ω h t
      simp only [Fin.zero_eta, hp0, h t, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine IsPredictableIntegral.congr_indistinguishable h𝓕 hI₁ (.refl P U) ?_ (.refl P I₁)
      filter_upwards [hL] with ω h t
      simp only [Fin.mk_one, hp1, h t, Matrix.cons_val_zero]
      ring
  have hCC : ∀ i j, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j)
      ((![![B, C], ![C, D]] : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ) i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [hB, hC, isOptionalCovariation_comm.1 hC, hD]
  have key {g : (Fin 2 → ℝ) → ℝ} {w : ℝ≥0 → ℝ} (k : ℝ) (R : ℝ≥0 → Ω → ℝ) {ω : Ω}
      (h : ∀ s, g (leftLimProcess X s ω) = k * w s) (t : ℝ≥0) :
      finiteVariationIntegral (fun s ω ↦ g (leftLimProcess X s ω)) (finiteVariationContinuousPart R) t ω =
        k * pathIntegral w (fun s ↦ finiteVariationContinuousPart R s ω) t := by
    rw [finiteVariationIntegral, funext h, pathIntegral_const_mul]
  filter_upwards [ito_formula_of_isSemimartingale h𝓕 hX hf hI hCC, hL] with ω h1 h2 t
  have h3 := h1 t
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  rw [key (w := fun s ↦ Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω) (c ^ 2) B (fun s ↦ by
      rw [hp0, partialDeriv_zero_exp_mul, h2 s]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring),
    key (w := fun s ↦ Real.exp (c * leftLimProcess Y s ω)) c C (fun s ↦ by
      rw [hp1, partialDeriv_zero_exp, h2 s]
      simp only [Matrix.cons_val_zero]
      ring),
    key (w := fun s ↦ Real.exp (c * leftLimProcess Y s ω)) c C (fun s ↦ by
      rw [hp0, partialDeriv_one_exp_mul, h2 s]
      simp only [Matrix.cons_val_zero]
      ring),
    key (w := fun _ ↦ 0) 0 D (fun s ↦ by rw [hp1, partialDeriv_one_exp, mul_zero])] at h3
  have h4 : f (X t ω) = Real.exp (c * Y t ω) * U t ω := by simp [f, X]
  have h5 : f (X 0 ω) = Real.exp (c * Y 0 ω) * U 0 ω := by simp [f, X]
  rw [← h4, h3, h5]
  have h6 : (∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
      (partialDeriv 0 f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω 0) (s : ℝ≥0) +
        partialDeriv 1 f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω 1) (s : ℝ≥0)))) =
      ∑' s : Set.Iic t, (Real.exp (c * Y s ω) * U s ω - Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω -
        c * (Real.exp (c * leftLimProcess Y s ω) * leftLimProcess U s ω) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0) -
        Real.exp (c * leftLimProcess Y s ω) * pathJump (fun r ↦ U r ω) (s : ℝ≥0)) := by
    refine tsum_congr fun s ↦ ?_
    rw [hp0, hp1, h2 s]
    simp only [f, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h6]
  ring

/-! ### The process `Y = X - [X]^c / 2` -/

/-- The continuous part `[X]^c` is adapted, continuous, of locally finite variation, and `0` at time
`0`. -/
private lemma continuousPart_spec (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    Adapted 𝓕 (finiteVariationContinuousPart Q) ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ finiteVariationContinuousPart Q t ω) ∧
      HasLocallyFiniteVariation P (finiteVariationContinuousPart Q) ∧ ∀ᵐ ω ∂P, finiteVariationContinuousPart Q 0 ω = 0 := by
  have hX := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQa, hQc, hQ0, hQv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ
  have hall : ∀ᵐ ω ∂P, (Continuous fun t ↦ finiteVariationContinuousPart Q t ω) ∧ finiteVariationContinuousPart Q 0 ω = Q 0 ω ∧
      LocallyBoundedVariationOn (fun t ↦ finiteVariationContinuousPart Q t ω) Set.univ := by
    filter_upwards [hQc, hQv] with ω h1 h2
    obtain ⟨-, h3, h4, h5, -⟩ := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum h2 h1.isRightContinuous
    exact ⟨h3, h4, h5⟩
  refine ⟨?_, hall.mono fun ω h ↦ h.1, hall.mono fun ω h ↦ h.2.2, ?_⟩
  · have hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ X r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
      filter_upwards [ae_tsum_sq_pathJump_le h𝓕 hQ] with ω h t
      have h1 : (fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ X r ω) (s : ℝ≥0)‖ₑ ^ 2) =
          fun s : Set.Iic t ↦ ENNReal.ofReal (pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2) := by
        funext s
        rw [enorm_sq_eq_ofReal_sq]
      rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (h t).1]
      exact ENNReal.ofReal_lt_top
    have h1 := (adapted_tsum_sq_pathJump h𝓕 (adapted_of_isSemimartingale hX) (ae_isCadlag_of_isSemimartingale hX) hfin).1
    refine adapted_congr h𝓕 (fun t ↦ (hQa t).sub (h1 t)) ?_
    filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQ] with ω h t
    simp only [finiteVariationContinuousPart, h, Pi.sub_apply, sq]
  · filter_upwards [hall, hQ0] with ω h1 h2
    rw [h1.2.1, h2]

/-- Subtracting a continuous adapted process of locally finite variation keeps semi-martingales,
their jumps, and their covariations. -/
private lemma sub_continuous_spec (h𝓕 : 𝓕.IsCompleteFor P) {X R : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hRa : Adapted 𝓕 R) (hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω) (hRv : HasLocallyFiniteVariation P R) :
    IsSemimartingale 𝓕 P (fun t ω ↦ X t ω - R t ω / 2) ∧
      (∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω - R s ω / 2) t = pathJump (fun s ↦ X s ω) t) ∧
      (∀ Z C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Z C → IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - R t ω / 2) Z C) ∧
      ∀ V K : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V K →
        IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω - R t ω / 2) V fun t ω ↦ K t ω - finiteVariationIntegral V R t ω / 2 := by
  have hRcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := hRc.mono fun ω h ↦ h.isCadlag
  obtain ⟨-, hfv, hlin⟩ := isSemimartingale_of_isLocalMartingale_and_linear h𝓕 (P := P)
  have hR := hfv R hRa hRcad hRv
  have hfun : (fun (t : ℝ≥0) (ω : Ω) ↦ 1 * X t ω + -1 / 2 * R t ω) = fun t ω ↦ X t ω - R t ω / 2 := by
    funext t ω
    ring
  have hRj : ∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ R s ω) t = R t ω :=
    hRc.mono fun ω h t ↦ (h.continuousWithinAt (s := Set.Iic t)).leftLim_eq
  refine ⟨hfun ▸ hlin X R hX hR 1 (-1 / 2), ?_, fun Z C hC ↦ ?_, fun V K hK ↦ ?_⟩
  · filter_upwards [ae_isCadlag_of_isSemimartingale hX, hRcad, hRj] with ω h1 h2 h3 t
    have h4 := leftLim_comp₂_of_isCadlag h1 h2 (F := fun a b ↦ a - b / 2) (by fun_prop) t
    simp only [pathJump]
    rw [h4, h3]
    ring
  · have hZ := (isSemimartingale_of_isOptionalCovariation hC).2
    obtain ⟨D, hD⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hZ hR).1
    have hD0 : ∀ᵐ ω ∂P, ∀ t, D t ω = 0 := by
      filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 hRv hD, hRj] with ω h1 h2 t
      rw [(h1 t).2]
      simp [pathJump, h2]
    have h1 := isOptionalCovariation_linear h𝓕 hC (isOptionalCovariation_comm.1 hD) 1 (-1 / 2)
    rw [hfun] at h1
    refine IsOptionalCovariation.congr h𝓕 h1 (.refl P _) (.refl P Z) ?_
    filter_upwards [hD0] with ω h t
    rw [h t]
    ring
  · have h1 := ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hK.1).2 R
      (finiteVariationIntegral V R) hRa hRcad hRv).2 (.refl P _)
    have h2 := (isPredictableIntegral_linear h𝓕 hK hK h1 1 (-1 / 2)).2
    rw [hfun] at h2
    refine IsPredictableIntegral.congr_indistinguishable h𝓕 h2 (.refl P _) (.refl P V) (.of_forall fun ω t ↦ ?_)
    ring

omit [IsProbabilityMeasure P] in
/-- The process `exp (c Y_-)` is locally bounded and predictable. -/
private lemma isLocallyBoundedPredictable_exp_leftLim (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsSemimartingale 𝓕 P Y)
    (c : ℝ) : IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ Real.exp (c * leftLimProcess Y t ω) := by
  have hc := ae_isCadlag_of_isSemimartingale hY
  have hE : Continuous fun a : ℝ ↦ Real.exp (c * a) := by fun_prop
  have h1 := isLocallyBoundedPredictable_leftLimProcess h𝓕 (X := fun t ω ↦ Real.exp (c * Y t ω))
    (fun t ↦ hE.measurable.comp (adapted_of_isSemimartingale hY t)) (hc.mono fun ω h ↦ h.continuous_comp hE)
  have h2 : Indistinguishable P (leftLimProcess fun t ω ↦ Real.exp (c * Y t ω)) fun t ω ↦ Real.exp (c * leftLimProcess Y t ω) := by
    filter_upwards [hc] with ω h t
    exact leftLim_comp₂_of_isCadlag h h (F := fun a _ ↦ Real.exp (c * a)) (by fun_prop) t
  obtain ⟨W, hW, hW'⟩ := h1.isPredictableProcess
  exact IsLocallyBoundedPredictable.congr h1 ⟨W, hW, h2.symm.trans hW'⟩ (h2.mono fun ω h t _ ↦ h t)

/-! ### Existence and uniqueness -/

/-- Step for [kallenberg2021], Theorem 20.8, existence: the Doléans exponential is a solution of
`Z = 1 + Z_- · X`. -/
private lemma isDoleansSolution_doleansExponential (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsDoleansSolution 𝓕 P X (doleansExponential X Q) := by
  obtain ⟨hRa, hRc, hRv, hR0⟩ := continuousPart_spec h𝓕 hQ
  obtain ⟨hY, hYj, hYcov, hYint⟩ := sub_continuous_spec h𝓕 hX hRa hRc hRv
  set R := finiteVariationContinuousPart Q with hR
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - R t ω / 2 with hYdef
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∏' s : Set.Iic t,
    (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0))
  have hE : doleansExponential X Q = fun t ω ↦ Real.exp (Y t ω) * V t ω := rfl
  have hVs := (ae_multipliable_doleansExponential h𝓕 hX).mono fun ω h ↦
    doleansProduct_spec (fun t ↦ (h t).1) (v := fun t ↦ V t ω) rfl
  have hVa : Adapted 𝓕 V := adapted_doleansProduct h𝓕 hX
  have hVc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ V t ω := hVs.mono fun ω h ↦ h.1
  have hVv : HasLocallyFiniteVariation P V := hVs.mono fun ω h ↦ h.2.2.1
  have hV : IsSemimartingale 𝓕 P V := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 V hVa hVc hVv
  have hYc := ae_isCadlag_of_isSemimartingale hY
  -- the left limits of the exponential
  have hEa : Adapted 𝓕 (doleansExponential X Q) := fun t ↦
    (Real.measurable_exp.comp (adapted_of_isSemimartingale hY t)).mul (hVa t)
  have hEc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ doleansExponential X Q t ω := by
    filter_upwards [hYc, hVc] with ω h1 h2
    exact (h1.continuous_comp Real.continuous_exp).fun_mul h2
  have hEl : ∀ᵐ ω ∂P, ∀ t, leftLimProcess (doleansExponential X Q) t ω =
      Real.exp (1 * leftLimProcess Y t ω) * leftLimProcess V t ω := by
    filter_upwards [hYc, hVc] with ω h1 h2 t
    rw [one_mul]
    exact leftLim_comp₂_of_isCadlag h1 h2 (F := fun a b ↦ Real.exp a * b) (by fun_prop) t
  -- the integrals
  obtain ⟨K, hK⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX (isLocallyBoundedPredictable_leftLimProcess h𝓕 hEa hEc)).1
  have he := isLocallyBoundedPredictable_exp_leftLim h𝓕 hY 1
  have hI₀ := IsPredictableIntegral.congr_indistinguishable h𝓕 (hYint _ K hK) (.refl P Y)
    (V' := fun t ω ↦ 1 * (Real.exp (1 * leftLimProcess Y t ω) * leftLimProcess V t ω))
    (hEl.mono fun ω h t ↦ (h t).trans (one_mul _).symm) (.refl P _)
  have hI₁ := ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 he).2 V _ hVa hVc hVv).2 (.refl P _)
  have hYY : IsOptionalCovariation 𝓕 P Y Y Q := hYcov Y Q (isOptionalCovariation_comm.1 (hYcov X Q hQ))
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hY hV).1
  refine ⟨K, hK, ?_⟩
  filter_upwards [ito_exp_mul h𝓕 1 hY hV hI₀ hI₁ hYY hC, ae_optionalCovariation_eq_tsum h𝓕 hVv hC,
    ae_pathJump_optionalCovariation h𝓕 hC, hVs, hYj, hEl, hR0, hX₀,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable he, hYc] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t
  obtain ⟨hv1, hv2, hv3, -, hv5, hv6⟩ := h4
  have e1 : (fun s ↦ finiteVariationContinuousPart C s ω) = fun _ ↦ 0 := by
    funext s
    simp only [finiteVariationContinuousPart, h3, (h2 s).2, sub_self]
  have e2 : finiteVariationIntegral (leftLimProcess (doleansExponential X Q)) R t ω =
      pathIntegral (fun s ↦ Real.exp (1 * leftLimProcess Y s ω) * leftLimProcess V s ω) (fun s ↦ R s ω) t := by
    rw [finiteVariationIntegral, funext h6]
  have e3 : finiteVariationIntegral (fun t ω ↦ Real.exp (1 * leftLimProcess Y t ω)) V t ω =
      ∑' s : Set.Iic t, Real.exp (1 * leftLimProcess Y s ω) * pathJump (fun r ↦ V r ω) (s : ℝ≥0) :=
    hv6 _ t (h9 _ hv3 hv1.isRightContinuous t)
  have e4 : Y 0 ω = 0 := by simp only [hYdef, h7, h8]; norm_num
  have e5 : V 0 ω = 1 := hv2
  have e6 : (∑' s : Set.Iic t, (Real.exp (1 * Y s ω) * V s ω - Real.exp (1 * leftLimProcess Y s ω) * leftLimProcess V s ω -
        1 * (Real.exp (1 * leftLimProcess Y s ω) * leftLimProcess V s ω) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0) -
        Real.exp (1 * leftLimProcess Y s ω) * pathJump (fun r ↦ V r ω) (s : ℝ≥0))) =
      -∑' s : Set.Iic t, Real.exp (1 * leftLimProcess Y s ω) * pathJump (fun r ↦ V r ω) (s : ℝ≥0) := by
    rw [← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    have j1 : Y s ω = leftLimProcess Y s ω + pathJump (fun r ↦ X r ω) (s : ℝ≥0) := by
      rw [← h5 s]
      exact (tendsto_leftLimProcess_and_eq_add_pathJump h10).2.2 s
    have j2 : V s ω = leftLimProcess V s ω *
        ((1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0))) := by
      have j3 := (tendsto_leftLimProcess_and_eq_add_pathJump (X := V) hv1).2.2 s
      rw [hv5 s] at j3
      rw [j3]
      simp only [leftLimProcess]
      ring
    have j4 : Real.exp (1 * Y s ω) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) = Real.exp (1 * leftLimProcess Y s ω) := by
      rw [← Real.exp_add, j1]
      ring_nf
    have j5 : Real.exp (1 * Y s ω) * V s ω = Real.exp (1 * leftLimProcess Y s ω) * leftLimProcess V s ω *
        (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
      rw [j2, ← j4]
      ring
    rw [j5, show pathJump (fun r ↦ Y r ω) (s : ℝ≥0) = pathJump (fun r ↦ X r ω) (s : ℝ≥0) from h5 s]
    ring
  have h11 := h1 t
  rw [e6, e1, pathIntegral_const_integrator, e2, e3, e4, e5, mul_zero, Real.exp_zero] at h11
  have h12 : doleansExponential X Q t ω = Real.exp (1 * Y t ω) * V t ω := by rw [hE, one_mul]
  rw [h12, h11]
  ring

/-- Step for [kallenberg2021], Theorem 20.8, uniqueness: every solution of `Z = 1 + Z_- · X` is the
Doléans exponential. -/
private lemma indistinguishable_doleansExponential_of_isDoleansSolution (h𝓕 : 𝓕.IsCompleteFor P) {X Q Z : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P X X Q)
    (hZ : IsDoleansSolution 𝓕 P X Z) : Indistinguishable P Z (doleansExponential X Q) := by
  obtain ⟨hRa, hRc, hRv, hR0⟩ := continuousPart_spec h𝓕 hQ
  obtain ⟨hY, hYj, hYcov, hYint⟩ := sub_continuous_spec h𝓕 hX hRa hRc hRv
  have hE : doleansExponential X Q = fun t ω ↦ Real.exp (X t ω - finiteVariationContinuousPart Q t ω / 2) *
    ∏' s : Set.Iic t, (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := rfl
  have hQs := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ
  set R := finiteVariationContinuousPart Q with hR
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - R t ω / 2 with hYdef
  obtain ⟨I, hI, hZI⟩ := hZ
  obtain ⟨hIs, hI0⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hI.1).2.2 I hI
  obtain ⟨-, hfv, hlin⟩ := isSemimartingale_of_isLocalMartingale_and_linear h𝓕 (P := P)
  let O : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  have hOa : Adapted 𝓕 O := fun _ ↦ measurable_const
  have hOc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ O t ω := .of_forall fun _ ↦ IsCadlag.const
  have hOv : HasLocallyFiniteVariation P O := .of_forall fun _ ↦ locallyBoundedVariationOn_of_monotone monotone_const
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + I t ω
  have hfun : (fun (t : ℝ≥0) (ω : Ω) ↦ 1 * O t ω + 1 * I t ω) = U := by
    funext t ω
    simp only [O, U, one_mul]
  have hU : IsSemimartingale 𝓕 P U := hfun ▸ hlin O I (hfv O hOa hOc hOv) hIs 1 1
  have hZU : Indistinguishable P (leftLimProcess Z) (leftLimProcess U) := indistinguishable_leftLimProcess hZI
  have hI' : IsPredictableIntegral 𝓕 P X (leftLimProcess U) I := IsPredictableIntegral.congr_indistinguishable h𝓕 hI (.refl P X) hZU (.refl P I)
  have hYc := ae_isCadlag_of_isSemimartingale hY
  -- the integrals
  have he := isLocallyBoundedPredictable_exp_leftLim h𝓕 hY (-1)
  have heU := IsLocallyBoundedPredictable.mul he hI'.1
  obtain ⟨K, hK⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX heU).1
  have hK1 := (isPredictableIntegral_chain_rule h𝓕 he hI' K).2 hK
  have hO := ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 he).2 O _ hOa hOc hOv).2 (.refl P _)
  have hI₁ := (isPredictableIntegral_linear h𝓕 hO hO hK1 1 1).2
  rw [hfun] at hI₁
  have hK2 := hYint _ K hK
  have hI₀ := IsPredictableIntegral.congr_indistinguishable h𝓕 (isPredictableIntegral_linear h𝓕 hK2 hK2 hK2 (-1) 0).1 (.refl P Y)
    (V' := fun t ω ↦ -1 * (Real.exp (-1 * leftLimProcess Y t ω) * leftLimProcess U t ω))
    (.of_forall fun ω t ↦ by ring) (.refl P _)
  -- the covariations
  have hYY : IsOptionalCovariation 𝓕 P Y Y Q := hYcov Y Q (isOptionalCovariation_comm.1 (hYcov X Q hQ))
  have hIY : IsOptionalCovariation 𝓕 P I Y (finiteVariationIntegral (leftLimProcess U) Q) :=
    isOptionalCovariation_predictableIntegral h𝓕 hI' (isOptionalCovariation_comm.1 (hYcov X Q hQ))
  have hUY : IsOptionalCovariation 𝓕 P U Y (finiteVariationIntegral (leftLimProcess U) Q) := by
    refine (isOptionalCovariation_sub_initial_iff h𝓕 hU hY _).2 (IsOptionalCovariation.congr h𝓕 hIY ?_ (.refl P Y) (.refl P _))
    filter_upwards [hI0] with ω h t
    simp only [U, h]
    ring
  filter_upwards [ito_exp_mul h𝓕 (-1) hY hU hI₀ hI₁ hYY (isOptionalCovariation_comm.1 hUY), hZI,
    ae_multipliable_doleansExponential h𝓕 hX, ae_pathJump_predictableIntegral h𝓕 hI', hYj, hR0.and hX₀, hYc,
    ae_isCadlag_of_isSemimartingale hU, ae_isCadlag_of_isSemimartingale hIs, hI0, hQs.2.1.and hQs.2.2.2, hRc.and hRv,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hI'.1,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable heU]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 t
  obtain ⟨hv1, hv2, -, hv4, -, -⟩ := doleansProduct_spec (fun t ↦ (h3 t).1) rfl
  have hQr := h11.1.isRightContinuous
  have hRr := h12.1.isRightContinuous
  have hUj (s : ℝ≥0) : pathJump (fun r ↦ U r ω) s = leftLimProcess U s ω * pathJump (fun r ↦ X r ω) s :=
    (pathJump_eq_of_eq_const_add h9 (fun _ ↦ rfl) s).trans (h4 s)
  -- the continuous part of `[Y, U]`
  have e1 : (fun s ↦ finiteVariationContinuousPart (finiteVariationIntegral (leftLimProcess U) Q) s ω) =
      pathIntegral (fun s ↦ leftLimProcess U s ω) (fun s ↦ R s ω) := by
    funext s
    have j1 := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum h11.2 hQr).2.2.2.2 _ s (h13 _ h11.2 hQr s)
    have j2 (r : ℝ≥0) : pathJump (fun r ↦ finiteVariationIntegral (leftLimProcess U) Q r ω) r =
        leftLimProcess U r ω * pathJump (fun r ↦ Q r ω) r := pathJump_pathIntegral h11.2 hQr (h13 _ h11.2 hQr r)
    simp only [finiteVariationContinuousPart, j2]
    rw [finiteVariationIntegral, j1]
    ring
  have e2 : pathIntegral (fun s ↦ Real.exp (-1 * leftLimProcess Y s ω))
      (pathIntegral (fun s ↦ leftLimProcess U s ω) (fun s ↦ R s ω)) = pathIntegral
        (fun s ↦ Real.exp (-1 * leftLimProcess Y s ω) * leftLimProcess U s ω) (fun s ↦ R s ω) := by
    funext s
    exact pathIntegral_pathIntegral h12.2 hRr (h13 _ h12.2 hRr) (h14 _ h12.2 hRr s)
  have e3 (s : ℝ≥0) : finiteVariationIntegral (fun t ω ↦ Real.exp (-1 * leftLimProcess Y t ω)) O s ω = 0 :=
    pathIntegral_const_integrator _ 1 s
  have e4 : Y 0 ω = 0 := by simp only [hYdef, h6.1, h6.2]; norm_num
  have e5 : U 0 ω = 1 := by simp only [U, h10, add_zero]
  have e6 (s : ℝ≥0) : Real.exp (-1 * Y s ω) * U s ω - Real.exp (-1 * leftLimProcess Y s ω) * leftLimProcess U s ω -
        -1 * (Real.exp (-1 * leftLimProcess Y s ω) * leftLimProcess U s ω) * pathJump (fun r ↦ Y r ω) s -
        Real.exp (-1 * leftLimProcess Y s ω) * pathJump (fun r ↦ U r ω) s =
      Real.exp (-1 * leftLimProcess Y s ω) * leftLimProcess U s ω *
        ((1 + pathJump (fun r ↦ X r ω) s) * Real.exp (-pathJump (fun r ↦ X r ω) s) - 1) := by
    have j1 : Y s ω = leftLimProcess Y s ω + pathJump (fun r ↦ X r ω) s := by
      rw [← h5 s]
      exact (tendsto_leftLimProcess_and_eq_add_pathJump h7).2.2 s
    have j2 : U s ω = leftLimProcess U s ω * (1 + pathJump (fun r ↦ X r ω) s) := by
      have j3 := (tendsto_leftLimProcess_and_eq_add_pathJump h8).2.2 s
      rw [hUj s] at j3
      rw [j3]
      ring
    have j4 : Real.exp (-1 * Y s ω) = Real.exp (-1 * leftLimProcess Y s ω) * Real.exp (-pathJump (fun r ↦ X r ω) s) := by
      rw [← Real.exp_add, j1]
      ring_nf
    rw [j4, j2, hUj s, show pathJump (fun r ↦ Y r ω) s = pathJump (fun r ↦ X r ω) s from h5 s]
    ring
  -- the pure jump equation for `W = exp (-Y) U`
  have hWc : IsCadlag fun t ↦ Real.exp (-1 * Y t ω) * U t ω :=
    (h7.continuous_comp (g := fun a ↦ Real.exp (-1 * a)) (by fun_prop)).fun_mul h8
  have hWl (s : ℝ≥0) : Function.leftLim (fun t ↦ Real.exp (-1 * Y t ω) * U t ω) s =
      Real.exp (-1 * leftLimProcess Y s ω) * leftLimProcess U s ω :=
    leftLim_comp₂_of_isCadlag h7 h8 (F := fun a b ↦ Real.exp (-1 * a) * b) (by fun_prop) s
  have hW (t : ℝ≥0) : Real.exp (-1 * Y t ω) * U t ω = 1 + ∑' s : Set.Iic t,
      Function.leftLim (fun t ↦ Real.exp (-1 * Y t ω) * U t ω) (s : ℝ≥0) *
        ((1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) - 1) := by
    have h15 := h1 t
    simp only [e6] at h15
    rw [e1, e2, e3, e4, e5, mul_zero, Real.exp_zero, finiteVariationIntegral] at h15
    simp only [hWl]
    rw [h15]
    ring
  have h16 := eq_of_eq_one_add_tsum_leftLim
    (a := fun s ↦ (1 + pathJump (fun r ↦ X r ω) s) * Real.exp (-pathJump (fun r ↦ X r ω) s) - 1)
    (by simp [Kallenberg.Internal.Compensator.pathJump_zero]) (fun t ↦ (h3 t).1) hv1 hWc hv4 hW t
  rw [h2 t, hE]
  change U t ω = Real.exp (Y t ω) * _
  rw [← h16, ← mul_assoc, ← Real.exp_add]
  simp

/-- [kallenberg2021], Theorem 20.8: for a semi-martingale `X` with `X_0 = 0`, the Doléans
exponential is a solution of `Z = 1 + Z_- · X`, and every solution is almost surely equal to it at
all times. Here `Q = [X]`. -/
theorem isDoleansSolution_doleansExponential_and_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsDoleansSolution 𝓕 P X (doleansExponential X Q) ∧
      ∀ Z : ℝ≥0 → Ω → ℝ, IsDoleansSolution 𝓕 P X Z ↔ Indistinguishable P Z (doleansExponential X Q) := by
  have hE := isDoleansSolution_doleansExponential h𝓕 hX hX₀ hQ
  refine ⟨hE, fun Z ↦ ⟨indistinguishable_doleansExponential_of_isDoleansSolution h𝓕 hX hX₀ hQ, fun hZ ↦ ?_⟩⟩
  obtain ⟨I, hI, hEI⟩ := hE
  exact ⟨I, IsPredictableIntegral.congr_indistinguishable h𝓕 hI (.refl P X) (indistinguishable_leftLimProcess hZ.symm) (.refl P I), hZ.trans hEI⟩

end Processes

end Kallenberg.Internal.Semimartingales
