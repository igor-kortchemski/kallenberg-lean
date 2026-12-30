/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # The normalizing function of the law of the iterated logarithm

The function `lilNorm t = √(2 t log log t)`: monotonicity, positivity and limit at infinity, and its
behavior under equivalence. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The normalizing function `√(2 t log log t)` of the law of the iterated logarithm. -/
noncomputable def lilNorm (t : ℝ) : ℝ := √(2 * t * Real.log (Real.log t))

/-- The normalizing function is nonnegative. -/
theorem lilNorm_nonneg (t : ℝ) : 0 ≤ lilNorm t := Real.sqrt_nonneg _

/-- The normalizing function is nondecreasing on `[e, ∞)`. -/
theorem lilNorm_mono {s t : ℝ} (hs : 0 < s) (hs1 : 1 ≤ Real.log s) (hst : s ≤ t) :
    lilNorm s ≤ lilNorm t := by
  have h1 : Real.log s ≤ Real.log t := Real.log_le_log hs hst
  have h2 : Real.log (Real.log s) ≤ Real.log (Real.log t) := Real.log_le_log (by linarith) h1
  have h3 : 0 ≤ Real.log (Real.log s) := Real.log_nonneg hs1
  exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) h2 h3 (by linarith))

/-- On `[e, ∞)`, the square of the normalizing function is `2 t log log t`. -/
theorem lilNorm_sq {t : ℝ} (ht : 0 ≤ t) (ht1 : 1 ≤ Real.log t) :
    lilNorm t ^ 2 = 2 * t * Real.log (Real.log t) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg ht1))

/-- The normalizing function is positive on `(e, ∞)`. -/
theorem lilNorm_pos {t : ℝ} (ht : 0 < t) (ht1 : 1 < Real.log t) : 0 < lilNorm t := by
  rw [lilNorm, Real.sqrt_pos]
  exact mul_pos (by linarith) (Real.log_pos ht1)

/-- The normalizing function is eventually positive. -/
theorem eventually_lilNorm_pos : ∀ᶠ t : ℝ in atTop, 0 < lilNorm t := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ)] with t ht hlog
  exact lilNorm_pos ht hlog

/-- The normalizing function is eventually positive along the nonnegative reals. -/
theorem eventually_lilNorm_coe_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < lilNorm (t : ℝ) :=
  (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually eventually_lilNorm_pos

/-- The normalizing function tends to infinity. -/
theorem tendsto_lilNorm_atTop : Tendsto lilNorm atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_id.const_mul_atTop two_pos).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

/-- The normalizing function tends to infinity along the nonnegative reals. -/
theorem tendsto_lilNorm_coe_atTop : Tendsto (fun t : ℝ≥0 ↦ lilNorm (t : ℝ)) atTop atTop :=
  tendsto_lilNorm_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- If `a / b → 1` and `b → ∞`, with `a` and `b` eventually positive, then the ratio of the
normalizing functions at `a` and `b` tends to `1`. -/
lemma tendsto_lilNorm_div_of_tendsto_div {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (hb : Tendsto b l atTop) (hdiv : Tendsto (fun x ↦ a x / b x) l (𝓝 1))
    (ha0 : ∀ᶠ x in l, 0 < a x) (hb0 : ∀ᶠ x in l, 0 < b x) :
    Tendsto (fun x ↦ lilNorm (a x) / lilNorm (b x)) l (𝓝 1) := by
  have hlogb_top : Tendsto (fun x ↦ Real.log (b x)) l atTop :=
    Real.tendsto_log_atTop.comp hb
  have hlogb_pos : ∀ᶠ x in l, 0 < Real.log (b x) :=
    hlogb_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hlogdiff : Tendsto (fun x ↦ Real.log (a x) - Real.log (b x)) l (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ Real.log (a x / b x)) l (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      simpa [Function.comp_def] using h
    refine h1.congr' ?_
    filter_upwards [ha0, hb0] with x hax hbx
    exact Real.log_div hax.ne' hbx.ne'
  have ha_top : Tendsto a l atTop :=
    Filter.Tendsto.num hb one_pos hdiv
  have hloga_top : Tendsto (fun x ↦ Real.log (a x)) l atTop :=
    Real.tendsto_log_atTop.comp ha_top
  have hloga_pos : ∀ᶠ x in l, 0 < Real.log (a x) :=
    hloga_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hlogratio : Tendsto (fun x ↦ Real.log (a x) / Real.log (b x)) l (𝓝 1) := by
    have h0 : Tendsto (fun x ↦ (Real.log (a x) - Real.log (b x)) / Real.log (b x)) l (𝓝 0) :=
      hlogdiff.div_atTop hlogb_top
    have h1 : Tendsto (fun x ↦ (1 : ℝ) +
        (Real.log (a x) - Real.log (b x)) / Real.log (b x)) l (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℝ)) l (𝓝 1)).add h0
    refine h1.congr' ?_
    filter_upwards [hlogb_pos] with x hbx
    field_simp [hbx.ne']
    ring
  have hloglog_b_top : Tendsto (fun x ↦ Real.log (Real.log (b x))) l atTop :=
    Real.tendsto_log_atTop.comp hlogb_top
  have hloglog_b_pos : ∀ᶠ x in l, 0 < Real.log (Real.log (b x)) :=
    hloglog_b_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hloglogdiff :
      Tendsto (fun x ↦ Real.log (Real.log (a x)) - Real.log (Real.log (b x))) l (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ Real.log (Real.log (a x) / Real.log (b x))) l (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hlogratio
      simpa [Function.comp_def] using h
    refine h1.congr' ?_
    filter_upwards [hloga_pos, hlogb_pos] with x hla hlb
    exact Real.log_div hla.ne' hlb.ne'
  have hloglogratio :
      Tendsto (fun x ↦ Real.log (Real.log (a x)) / Real.log (Real.log (b x))) l (𝓝 1) := by
    have h0 : Tendsto (fun x ↦
        (Real.log (Real.log (a x)) - Real.log (Real.log (b x))) /
          Real.log (Real.log (b x))) l (𝓝 0) :=
      hloglogdiff.div_atTop hloglog_b_top
    have h1 : Tendsto (fun x ↦ (1 : ℝ) +
        (Real.log (Real.log (a x)) - Real.log (Real.log (b x))) /
          Real.log (Real.log (b x))) l (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℝ)) l (𝓝 1)).add h0
    refine h1.congr' ?_
    filter_upwards [hloglog_b_pos] with x hb
    field_simp [hb.ne']
    ring
  have hradratio : Tendsto (fun x ↦
      (2 * a x * Real.log (Real.log (a x))) / (2 * b x * Real.log (Real.log (b x))))
      l (𝓝 1) := by
    have h := hdiv.mul hloglogratio
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hb0, hloglog_b_pos] with x hbx hloglb
    field_simp [hbx.ne', hloglb.ne']
  have hradB_nonneg : ∀ᶠ x in l, 0 ≤ 2 * b x * Real.log (Real.log (b x)) := by
    filter_upwards [hb0, hloglog_b_pos] with x hbx hloglb
    positivity
  have hsqrt : Tendsto (fun x ↦
      √((2 * a x * Real.log (Real.log (a x))) / (2 * b x * Real.log (Real.log (b x)))))
      l (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hradratio
    simpa [Function.comp_def] using h
  refine hsqrt.congr' ?_
  filter_upwards [hradB_nonneg] with x hbrad
  exact Real.sqrt_div' _ hbrad

end Kallenberg.Internal.FunctionalConvergence
