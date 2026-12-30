/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
import Mathlib.Analysis.ODE.ExistUnique

/-! # Auxiliary results: The cubic and quadratic integral curves

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DeterministicDiffusions`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.ScalarFlows

/-- This is the integral curve of the vector field `x ↦ -x³` starting from `x`. It is used in the
counterexample for the reading of [kallenberg2021], Corollary 35.18 (ii), in which the solution laws
form a Feller family. -/
noncomputable def cub (x : ℝ) (t : ℝ≥0) : ℝ :=
  x / Real.sqrt (1 + 2 * (t : ℝ) * x ^ 2)

/-- The same formula for `cub`, with the time variable in `ℝ`. -/
private noncomputable def cubReal (x r : ℝ) : ℝ :=
  x / Real.sqrt (1 + 2 * r * x ^ 2)

/-- On the line, the differential of a function is its derivative times the tangent vector. -/
private lemma mvfderiv_real_apply (f : ℝ → ℝ) (x u : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) f x u = deriv f x * u := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ f x u = deriv f x * u
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The derivative of the explicit cubic integral curve. -/
private lemma cubReal_hasDerivAt (x r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (fun s : ℝ => cubReal x s) (-(cubReal x r) ^ 3) r := by
  simp only [cubReal]
  have hApos : 0 < 1 + 2 * r * x ^ 2 := by
    have hprod : 0 ≤ 2 * r * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    linarith
  have hAne : 1 + 2 * r * x ^ 2 ≠ 0 := ne_of_gt hApos
  have hDne : Real.sqrt (1 + 2 * r * x ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hApos)
  have hAder : HasDerivAt (fun s : ℝ => 1 + 2 * s * x ^ 2) (2 * x ^ 2) r := by
    have h := ((hasDerivAt_id r).const_mul (2 * x ^ 2)).const_add 1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hsq := hAder.sqrt hAne
  have hquot := (hasDerivAt_const r x).div hsq hDne
  convert hquot using 1
  field_simp [hDne]
  ring

/-- Continuity of the extended cubic formula on a nonnegative interval. -/
private lemma cubReal_continuousOn (x b : ℝ) :
    ContinuousOn (fun r : ℝ => cubReal x r) (Set.Icc 0 b) := by
  simp only [cubReal]
  have hsqrt : Continuous (fun r : ℝ => Real.sqrt (1 + 2 * r * x ^ 2)) := by
    fun_prop
  refine (continuous_const.continuousOn).div hsqrt.continuousOn ?_
  intro r hr
  have hprod : 0 ≤ 2 * r * x ^ 2 := mul_nonneg (by linarith [hr.1]) (sq_nonneg x)
  have hApos : 0 < 1 + 2 * r * x ^ 2 := by linarith
  exact ne_of_gt (Real.sqrt_pos.mpr hApos)

/-- An integral equation gives the right derivative of the extended curve at every nonnegative time.
-/
private lemma hasDerivWithinAt_of_integral_eq
    {y : ℝ≥0 → ℝ} (hy : Continuous y) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t : ℝ≥0, y t = y 0 + ∫ s in Set.Ioc 0 t, φ (y s) ∂lebesgueNNReal)
    (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun u : ℝ => y u.toNNReal) (φ (y r.toNNReal)) (Set.Ici r) r := by
  let Y : ℝ → ℝ := fun u => y u.toNNReal
  let Φ : ℝ → ℝ := fun u => φ (Y u)
  have hΦ : Continuous Φ := hφ.comp (hy.comp continuous_real_toNNReal)
  have hYint : ∀ u : ℝ, 0 ≤ u → Y u = y 0 + ∫ x in (0 : ℝ)..u, Φ x := by
    intro u hu
    have hh := h u.toNNReal
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq
      (g := fun s : ℝ≥0 => φ (y s)) (a := (0 : ℝ≥0)) (b := u.toNNReal) zero_le] at hh
    simp only [NNReal.coe_zero, Real.coe_toNNReal u hu] at hh
    simpa [Y, Φ] using hh
  have hint : IntervalIntegrable Φ volume 0 r := hΦ.intervalIntegrable 0 r
  have hGder : HasDerivWithinAt (fun u : ℝ => ∫ x in (0 : ℝ)..u, Φ x) (Φ r) (Set.Ici r) r := by
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (a := (0 : ℝ)) (b := r) (s := Set.Ici r) (t := Set.Ioi r)
      hint (hΦ.stronglyMeasurableAtFilter volume _) hΦ.continuousWithinAt
  have hAdd : HasDerivWithinAt (fun u : ℝ => y 0 + ∫ x in (0 : ℝ)..u, Φ x)
      (Φ r) (Set.Ici r) r :=
    hGder.const_add (y 0)
  have hev : Y =ᶠ[𝓝[Set.Ici r] r] (fun u : ℝ => y 0 + ∫ x in (0 : ℝ)..u, Φ x) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hYint u (hr.trans hu)
  have hYder : HasDerivWithinAt Y (Φ r) (Set.Ici r) r :=
    hAdd.congr_of_eventuallyEq hev (hYint r hr)
  simpa [Y, Φ] using hYder

/-- Uniqueness for a scalar autonomous ODE with a `C¹` vector field on a half-line starting at `0`.
-/
private lemma eqOn_of_smooth_ode
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {Y C : ℝ → ℝ} {b : ℝ}
    (hYc : ContinuousOn Y (Set.Icc 0 b))
    (hCc : ContinuousOn C (Set.Icc 0 b))
    (hYd : ∀ r ∈ Set.Ico 0 b, HasDerivWithinAt Y (v (Y r)) (Set.Ici r) r)
    (hCd : ∀ r ∈ Set.Ico 0 b, HasDerivWithinAt C (v (C r)) (Set.Ici r) r)
    (h0 : Y 0 = C 0) :
    Set.EqOn Y C (Set.Icc 0 b) := by
  obtain ⟨M1, hM1⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hYc
  obtain ⟨M2, hM2⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hCc
  let M : ℝ := max (max M1 M2) 0
  have hM1le : M1 ≤ M := le_trans (le_max_left M1 M2) (le_max_left _ _)
  have hM2le : M2 ≤ M := le_trans (le_max_right M1 M2) (le_max_left _ _)
  have hYmem : ∀ r ∈ Set.Ico 0 b, Y r ∈ Set.Icc (-M) M := by
    intro r hr
    have hbound : ‖Y r‖ ≤ M := (hM1 r ⟨hr.1, hr.2.le⟩).trans hM1le
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hbound)
  have hCmem : ∀ r ∈ Set.Ico 0 b, C r ∈ Set.Icc (-M) M := by
    intro r hr
    have hbound : ‖C r‖ ≤ M := (hM2 r ⟨hr.1, hr.2.le⟩).trans hM2le
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hbound)
  have hlip : ∃ K : ℝ≥0, LipschitzOnWith K v (Set.Icc (-M) M) := by
    simpa using hv.contDiffOn.exists_lipschitzOnWith (s := Set.Icc (-M) M)
      (by decide) (convex_Icc _ _) isCompact_Icc
  obtain ⟨K, hK⟩ := hlip
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun _ x => v x) (s := fun _ => Set.Icc (-M) M) (K := K)
    (f := Y) (g := C) (a := (0 : ℝ)) (b := b) ?_ hYc ?_ hYmem hCc ?_ hCmem h0
  · intro r _
    exact hK
  · intro r hr
    exact hYd r hr
  · intro r hr
    exact hCd r hr

/-- The explicit cubic curve is continuous in time and integrates its smooth differential along the
line. -/
theorem path (x : ℝ) :
    Continuous (cub x) ∧ ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (t : ℝ≥0),
      f (cub x t) = f x + ∫ s in Set.Ioc 0 t,
        mvfderiv 𝓘(ℝ, ℝ) f (cub x s) (-(cub x s) ^ 3) ∂lebesgueNNReal := by
  constructor
  · unfold cub
    have hsqrt : Continuous (fun t : ℝ≥0 => Real.sqrt (1 + 2 * (t : ℝ) * x ^ 2)) := by
      fun_prop
    refine continuous_const.div hsqrt ?_
    intro t
    have hprod : 0 ≤ 2 * (t : ℝ) * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
    have hApos : 0 < 1 + 2 * (t : ℝ) * x ^ 2 := by linarith
    exact ne_of_gt (Real.sqrt_pos.mpr hApos)
  · intro f t
    let F : ℝ → ℝ := fun r =>
      deriv (f : ℝ → ℝ) (cubReal x r) * (-(cubReal x r) ^ 3)
    have hfun : (fun s : ℝ≥0 => mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (cub x s) (-(cub x s) ^ 3))
        = fun s : ℝ≥0 => F (s : ℝ) := by
      funext s
      exact mvfderiv_real_apply (f : ℝ → ℝ) (cub x s) (-(cub x s) ^ 3)
    have hchange :
        (∫ s in Set.Ioc 0 t,
          mvfderiv 𝓘(ℝ, ℝ) f (cub x s) (-(cub x s) ^ 3) ∂lebesgueNNReal)
          = ∫ r in (0 : ℝ)..(t : ℝ), F r := by
      rw [hfun]
      exact Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq (F := F)
        (a := (0 : ℝ≥0)) (b := t) zero_le
    have hcontCub : ContinuousOn (fun r : ℝ => cubReal x r) (Set.Icc 0 (t : ℝ)) :=
      cubReal_continuousOn x (t : ℝ)
    have hcont : ContinuousOn (fun r : ℝ => (f : ℝ → ℝ) (cubReal x r))
        (Set.Icc 0 (t : ℝ)) :=
      f.contMDiff.continuous.comp_continuousOn hcontCub
    have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) (t : ℝ),
        HasDerivAt (fun r : ℝ => (f : ℝ → ℝ) (cubReal x r)) (F r) r := by
      intro r hr
      have hfr : HasDerivAt (f : ℝ → ℝ) (deriv (f : ℝ → ℝ) (cubReal x r))
          (cubReal x r) :=
        ((contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).1 (cubReal x r)).hasDerivAt
      have hcr := cubReal_hasDerivAt x r hr.1.le
      exact hfr.comp r hcr
    have hF_cont : ContinuousOn F (Set.Icc 0 (t : ℝ)) := by
      have hdf : Continuous (deriv (f : ℝ → ℝ)) :=
        (contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).2.continuous
      have hcube : ContinuousOn (fun r : ℝ => -(cubReal x r) ^ 3) (Set.Icc 0 (t : ℝ)) :=
        (hcontCub.pow 3).neg
      exact (hdf.comp_continuousOn hcontCub).mul hcube
    have hFTC :
        (∫ r in (0 : ℝ)..(t : ℝ), F r)
          = (f : ℝ → ℝ) (cubReal x (t : ℝ)) - (f : ℝ → ℝ) (cubReal x 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hcont hderiv
        (hF_cont.intervalIntegrable_of_Icc t.coe_nonneg)
    have hcub0 : cubReal x 0 = x := by simp [cubReal]
    have hcubt : cubReal x (t : ℝ) = cub x t := rfl
    rw [hchange, hFTC, hcub0, ← hcubt]
    ring

/-- Any continuous integral curve for `x ↦ -x³` with initial value `y 0` is `cub (y 0)`. -/
theorem cubic (y : ℝ≥0 → ℝ) (hy : Continuous y)
    (h : ∀ t, y t = y 0 + ∫ s in Set.Ioc 0 t, -(y s) ^ 3 ∂lebesgueNNReal) :
    y = cub (y 0) := by
  funext t
  let Y : ℝ → ℝ := fun r => y r.toNNReal
  let C : ℝ → ℝ := fun r => cubReal (y 0) r
  have hYc : ContinuousOn Y (Set.Icc 0 (t : ℝ)) :=
    (hy.comp continuous_real_toNNReal).continuousOn
  have hCc : ContinuousOn C (Set.Icc 0 (t : ℝ)) :=
    cubReal_continuousOn (y 0) (t : ℝ)
  have hYd : ∀ r ∈ Set.Ico 0 (t : ℝ),
      HasDerivWithinAt Y (-(Y r) ^ 3) (Set.Ici r) r := by
    intro r hr
    have hd := hasDerivWithinAt_of_integral_eq (y := y) hy (φ := fun x => -x ^ 3)
      (by fun_prop) h r hr.1
    simpa [Y] using hd
  have hCd : ∀ r ∈ Set.Ico 0 (t : ℝ),
      HasDerivWithinAt C (-(C r) ^ 3) (Set.Ici r) r := by
    intro r hr
    simpa [C] using (cubReal_hasDerivAt (y 0) r hr.1).hasDerivWithinAt
  have h0 : Y 0 = C 0 := by simp [Y, C, cubReal]
  have hEq : Set.EqOn Y C (Set.Icc 0 (t : ℝ)) :=
    eqOn_of_smooth_ode (v := fun x => -x ^ 3) (by fun_prop)
      hYc hCc hYd hCd h0
  have htmem : (t : ℝ) ∈ Set.Icc 0 (t : ℝ) := ⟨t.coe_nonneg, le_rfl⟩
  have hval := hEq htmem
  simpa [Y, C, cubReal, cub] using hval

/-- A continuous integral curve for `x ↦ x²` starting at `1` cannot exist for all times. -/
theorem escape (y : ℝ≥0 → ℝ) (hy : Continuous y) (h0 : y 0 = 1)
    (h : ∀ t, y t = y 0 + ∫ s in Set.Ioc 0 t, (y s) ^ 2 ∂lebesgueNNReal) : False := by
  let Y : ℝ → ℝ := fun r => y r.toNNReal
  have hYc : Continuous Y := hy.comp continuous_real_toNNReal
  have hYd_int : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt Y (Y r ^ 2) (Set.Ici r) r := by
    intro r hr
    have hd := hasDerivWithinAt_of_integral_eq (y := y) hy (φ := fun x => x ^ 2)
      (by fun_prop) h r hr
    simpa [Y] using hd
  have hYval : ∀ b : ℝ, 0 ≤ b → b < 1 → y b.toNNReal = (1 - b)⁻¹ := by
    intro b hb0 hb1
    let C : ℝ → ℝ := fun r => (1 - r)⁻¹
    have hCc : ContinuousOn C (Set.Icc 0 b) := by
      refine (continuous_const.continuousOn.sub continuous_id.continuousOn).inv₀ ?_
      intro r hr
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hb1
      change (1 : ℝ) - r ≠ 0
      linarith
    have hCd : ∀ r ∈ Set.Ico 0 b, HasDerivWithinAt C (C r ^ 2) (Set.Ici r) r := by
      intro r hr
      have hr1 : r < 1 := lt_trans hr.2 hb1
      have hne : (1 - r) ≠ 0 := by linarith
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
      have hinv := hlin.inv hne
      have hder : HasDerivAt C (C r ^ 2) r := by
        simp only [C]
        convert hinv using 1
        field_simp [hne]
      exact hder.hasDerivWithinAt
    have hYdc : ∀ r ∈ Set.Ico 0 b, HasDerivWithinAt Y (Y r ^ 2) (Set.Ici r) r :=
      fun r hr => hYd_int r hr.1
    have hEq : Set.EqOn Y C (Set.Icc 0 b) :=
      eqOn_of_smooth_ode (v := fun x => x ^ 2) (by fun_prop)
        hYc.continuousOn hCc hYdc hCd (by simp [Y, C, h0])
    have hb_mem : b ∈ Set.Icc 0 b := ⟨hb0, le_rfl⟩
    have hval := hEq hb_mem
    simpa [Y, C] using hval
  let Z : ℝ → ℝ := fun r => (1 - r) * Y r
  have hZ_cont : Continuous Z :=
    (continuous_const.sub continuous_id).mul hYc
  have hev : Z =ᶠ[𝓝[<] (1 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hne : (1 - r) ≠ 0 := by linarith [hr.2]
    change (1 - r) * y r.toNNReal = 1
    rw [hYval r hr.1.le hr.2]
    field_simp [hne]
  have h0tend : Tendsto Z (𝓝[<] (1 : ℝ)) (𝓝 (Z 1)) :=
    hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1tend : Tendsto Z (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' hev.symm
  have hZ1 : Z 1 = 1 := tendsto_nhds_unique h0tend h1tend
  simp [Z] at hZ1

end Kallenberg.Internal.StochasticGeometry.ScalarFlows
