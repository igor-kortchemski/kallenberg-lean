/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialSphereUniform
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial mollifiers

A smooth radial probability density `radialMollifier h` with support in the ball of radius `h`.
Convolution with it keeps the value of a bounded function at a point where the function equals its
means over small spheres, and does not increase the value where the means are at most the value of
the function. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Kallenberg.Internal.PotentialTheory

/-! ### Radial mollifiers -/

/-- The normalization constant of the radial mollifier at scale `h`. -/
noncomputable def radialMollifierConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : ℝ) : ℝ :=
  (∫ y : E, Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) ∂volume)⁻¹

/-- The radial mollifier at scale `h`: `C_h · smoothTransition (1 - |y|² / h²)`. -/
noncomputable def radialMollifier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : ℝ) (y : E) : ℝ :=
  radialMollifierConst (E := E) h * Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2)

/-- The unnormalized radial profile of the mollifier at scale `h` vanishes at the radii at least
`h`. -/
private lemma radialMollifier_profile_eq_zero_of_le {h r : ℝ} (hh : 0 < h) (hr : h ≤ r) :
    Real.smoothTransition (1 - r ^ 2 / h ^ 2) = 0 := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hr2 : h ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg r]
  have hdiv : 1 ≤ r ^ 2 / h ^ 2 := (one_le_div hh2).mpr hr2
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The unnormalized mollifier is continuous. -/
private lemma continuous_radialMollifier_profile {E : Type*} [NormedAddCommGroup E] (h : ℝ) :
    Continuous fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) := by
  have hpoly : Continuous fun y : E ↦ 1 - ‖y‖ ^ 2 / h ^ 2 := by fun_prop
  exact Real.smoothTransition.continuous.comp hpoly

/-- The integral of the unnormalized mollifier is positive. -/
private lemma integral_radialMollifier_profile_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) :
    0 < ∫ y : E, Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) ∂volume := by
  have hcont : Continuous fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) :=
    continuous_radialMollifier_profile h
  have hsupp_sub : Function.support (fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2)) ⊆
      Metric.closedBall (0 : E) h := by
    intro y hy
    by_contra hmem
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
    exact hy (radialMollifier_profile_eq_zero_of_le hh hmem.le)
  have hsupp : HasCompactSupport fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall (0 : E) h) hsupp_sub
  have h_int : Integrable (fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have h_nonneg : 0 ≤ fun y : E ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) :=
    fun y ↦ Real.smoothTransition.nonneg _
  exact integral_pos_of_integrable_nonneg_nonzero (x := (0 : E)) hcont h_int h_nonneg
    (by simp)

/-- The normalization constant of the mollifier is positive. -/
private lemma radialMollifierConst_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h : ℝ} (hh : 0 < h) :
    0 < radialMollifierConst (E := E) h :=
  inv_pos.mpr (integral_radialMollifier_profile_pos hh)

/-- The radial mollifier is even. -/
lemma radialMollifier_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : ℝ) (y : E) :
    radialMollifier (E := E) h (-y) = radialMollifier (E := E) h y := by
  simp [radialMollifier, norm_neg]

/-- The radial mollifier is nonnegative. -/
lemma radialMollifier_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h : ℝ} (hh : 0 < h) (y : E) :
    0 ≤ radialMollifier (E := E) h y :=
  mul_nonneg (radialMollifierConst_pos (E := E) hh).le (Real.smoothTransition.nonneg _)

/-- The radial mollifier vanishes when `|y| ≥ h`. -/
lemma radialMollifier_eq_zero_of_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) {y : E} (hy : h ≤ ‖y‖) :
    radialMollifier (E := E) h y = 0 := by
  have hz : Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) = 0 :=
    radialMollifier_profile_eq_zero_of_le hh hy
  simp [radialMollifier, radialMollifierConst, hz]

/-- The radial mollifier is smooth. -/
lemma contDiff_radialMollifier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier (E := E) h) := by
  have hprofile : ContDiff ℝ (⊤ : ℕ∞) fun y : E ↦
      Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) := by
    have hpoly : ContDiff ℝ (⊤ : ℕ∞) fun y : E ↦ 1 - ‖y‖ ^ 2 / h ^ 2 := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : E ↦ ‖y‖ ^ 2 := _root_.contDiff_norm_sq ℝ
      have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : E ↦ 1 - ‖y‖ ^ 2 * (h ^ 2)⁻¹ :=
        contDiff_const.sub (h1.mul contDiff_const)
      convert h2 using 2
      rw [div_eq_mul_inv]
    have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := by
      simpa using Real.smoothTransition.contDiff (n := ⊤)
    exact hst.comp hpoly
  have hmul := hprofile.const_smul (radialMollifierConst (E := E) h)
  have hfun : (fun y : E ↦ radialMollifierConst (E := E) h •
      Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2)) = radialMollifier (E := E) h := by
    funext y
    simp [radialMollifier, smul_eq_mul]
  rwa [hfun] at hmul

/-- The radial mollifier has compact support. -/
lemma hasCompactSupport_radialMollifier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) : HasCompactSupport (radialMollifier (E := E) h) := by
  refine HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall (0 : E) h) ?_
  intro y hy
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  exact hy (radialMollifier_eq_zero_of_le_norm hh hmem.le)

/-- The radial mollifier is integrable. -/
lemma integrable_radialMollifier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h : ℝ} (hh : 0 < h) :
    Integrable (radialMollifier (E := E) h) volume :=
  (contDiff_radialMollifier (E := E) h).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_radialMollifier hh)

/-- The radial mollifier has integral `1`. -/
lemma integral_radialMollifier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) :
    ∫ y : E, radialMollifier (E := E) h y ∂volume = 1 := by
  have hpos := integral_radialMollifier_profile_pos (E := E) hh
  have h_eq : (∫ y : E, radialMollifier (E := E) h y ∂volume) =
      radialMollifierConst (E := E) h *
        ∫ y : E, Real.smoothTransition (1 - ‖y‖ ^ 2 / h ^ 2) ∂volume := by
    simp only [radialMollifier]
    exact integral_const_mul _ _
  rw [h_eq]
  exact inv_mul_cancel₀ hpos.ne'

/-- The radial profile of the mollifier is measurable. -/
private lemma measurable_radialMollifier_profile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : ℝ) :
    Measurable fun r : ℝ ↦ radialMollifierConst (E := E) h *
      Real.smoothTransition (1 - r ^ 2 / h ^ 2) :=
  measurable_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)).measurable

/-- The radial profile of the mollifier is nonnegative. -/
private lemma radialMollifier_profile_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) (r : ℝ) :
    0 ≤ radialMollifierConst (E := E) h * Real.smoothTransition (1 - r ^ 2 / h ^ 2) :=
  mul_nonneg (radialMollifierConst_pos (E := E) hh).le (Real.smoothTransition.nonneg _)

/-- The radial density `r ^ (d - 1) φ(r)`, with `φ` the profile of the mollifier, has a finite
integral. -/
private lemma lintegral_radialMollifier_profile_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {h : ℝ} (hh : 0 < h) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (radialMollifierConst (E := E) h *
          Real.smoothTransition (1 - r ^ 2 / h ^ 2)) ∂volume < ⊤ := by
  let φr : ℝ → ℝ := fun r ↦ radialMollifierConst (E := E) h *
    Real.smoothTransition (1 - r ^ 2 / h ^ 2)
  have hφ_meas : Measurable φr := measurable_radialMollifier_profile h
  have hφ0 : ∀ r, 0 ≤ φr r := radialMollifier_profile_nonneg hh
  have hpol := lintegral_polar_sphereUniform (0 : E) (g := fun _ ↦ 1) measurable_const
    hφ_meas.ennreal_ofReal
  have hleft : ∫⁻ y : E, (1 : ℝ≥0∞) * ENNReal.ofReal (φr ‖y‖) ∂volume = 1 := by
    calc ∫⁻ y : E, (1 : ℝ≥0∞) * ENNReal.ofReal (φr ‖y‖) ∂volume
        = ∫⁻ y : E, ENNReal.ofReal (radialMollifier (E := E) h y) ∂volume := by
          apply lintegral_congr_ae
          filter_upwards with y
          simp [φr, radialMollifier]
      _ = 1 := by
          have h_int := integrable_radialMollifier (E := E) hh
          have h_nonneg : 0 ≤ᵐ[volume] radialMollifier (E := E) h :=
            ae_of_all _ (radialMollifier_nonneg hh)
          rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg,
            integral_radialMollifier hh]
          simp
  rw [hleft] at hpol
  have hinner : ∀ r : Set.Ioi (0 : ℝ),
      ∫⁻ y : E, (1 : ℝ≥0∞) ∂sphereUniform (0 : E) (r : ℝ) = 1 := by
    intro r
    rw [lintegral_const]
    have hprob : IsProbabilityMeasure (sphereUniform (0 : E) (r : ℝ)) :=
      isProbabilityMeasure_sphereUniform 0 (r : ℝ)
    rw [measure_univ, mul_one]
  have hcongr : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φr r) *
        (∫⁻ y : E, (1 : ℝ≥0∞) ∂sphereUniform (0 : E) r) =
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φr r) * 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact congrArg _ (hinner ⟨r, hr⟩)
  rw [lintegral_congr_ae hcongr] at hpol
  rw [show (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
      ENNReal.ofReal (φr r) * 1) =
      fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (φr r) by funext r; simp] at hpol
  have hκ0 : (volume : Measure E).toSphere Set.univ ≠ 0 := volume_toSphere_univ_ne_zero
  by_contra htop
  have htop_eq : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (φr r) ∂volume) = ⊤ :=
    top_le_iff.mp (le_of_not_gt htop)
  rw [htop_eq, ENNReal.mul_top hκ0] at hpol
  simp at hpol

/-- The integral of the mollifier in polar coordinates: the area of the unit sphere times the radial
integral is `1`. -/
private lemma toReal_toSphere_univ_mul_radial_integral_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {h : ℝ} (hh : 0 < h) :
    ((volume : Measure E).toSphere Set.univ).toReal *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
        (radialMollifierConst (E := E) h * Real.smoothTransition (1 - r ^ 2 / h ^ 2)) ∂volume = 1 := by
  let φr : ℝ → ℝ := fun r ↦ radialMollifierConst (E := E) h *
    Real.smoothTransition (1 - r ^ 2 / h ^ 2)
  have hφ_meas : Measurable φr := measurable_radialMollifier_profile h
  have hφ0 : ∀ r, 0 ≤ φr r := radialMollifier_profile_nonneg hh
  have hφ_int := lintegral_radialMollifier_profile_lt_top (E := E) hh
  have hpol := integral_polar_sphereUniform (0 : E) (g := fun _ : E ↦ (1 : ℝ))
    (C := 1) measurable_const (by intro y; norm_num) hφ_meas hφ0 hφ_int
  have hleft : ∫ y : E, (1 : ℝ) * φr ‖y‖ ∂volume = 1 := by
    have h_eq : (fun y : E ↦ (1 : ℝ) * φr ‖y‖) =
        fun y : E ↦ radialMollifier (E := E) h y := by
      funext y
      simp [φr, radialMollifier]
    rw [h_eq, integral_radialMollifier hh]
  have hinner : ∀ r : Set.Ioi (0 : ℝ),
      ∫ y : E, (1 : ℝ) ∂sphereUniform (0 : E) (r : ℝ) = 1 := by
    intro r
    rw [integral_const]
    have hprob : IsProbabilityMeasure (sphereUniform (0 : E) (r : ℝ)) :=
      isProbabilityMeasure_sphereUniform 0 (r : ℝ)
    simp [Measure.real, measure_univ]
  have hcongr : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      r ^ (Module.finrank ℝ E - 1) * φr r *
        (∫ y : E, (1 : ℝ) ∂sphereUniform (0 : E) r) =
      r ^ (Module.finrank ℝ E - 1) * φr r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [hinner ⟨r, hr⟩, mul_one]
  have hcongr_int : (∫ r in Set.Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) * φr r *
          (∫ y : E, (1 : ℝ) ∂sphereUniform (0 : E) r) ∂volume) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φr r ∂volume :=
    integral_congr_ae hcongr
  rw [hleft, hcongr_int] at hpol
  simpa [φr] using hpol.symm

/-- The radial mollifier reproduces the value of a bounded measurable function whose spherical
averages equal its value at the centre on all spheres of radius below `h`. -/
theorem integral_mul_radialMollifier_eq_of_forall_sphereUniform {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {h : ℝ} (hh : 0 < h)
    {g : E → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ y, |g y| ≤ C)
    (hmean : ∀ r, 0 < r → r < h → ∫ y, g y ∂sphereUniform x r = g x) :
    ∫ y : E, g (x + y) * radialMollifier (E := E) h y ∂volume = g x := by
  let n : ℕ := Module.finrank ℝ E - 1
  let φr : ℝ → ℝ := fun r ↦ radialMollifierConst (E := E) h *
    Real.smoothTransition (1 - r ^ 2 / h ^ 2)
  have hφ_meas : Measurable φr := measurable_radialMollifier_profile h
  have hφ0 : ∀ r, 0 ≤ φr r := radialMollifier_profile_nonneg hh
  have hφ_int := lintegral_radialMollifier_profile_lt_top (E := E) hh
  have hpol := integral_polar_sphereUniform x hg_meas hg_bdd hφ_meas hφ0 hφ_int
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ n * φr r * (∫ y, g y ∂sphereUniform x r) = r ^ n * φr r * g x := by
    intro r hr
    by_cases hrh : r < h
    · rw [hmean r hr hrh]
    · have hge : h ≤ r := le_of_not_gt hrh
      have hz : Real.smoothTransition (1 - r ^ 2 / h ^ 2) = 0 :=
        radialMollifier_profile_eq_zero_of_le hh hge
      have hφz : φr r = 0 := by simp [φr, hz]
      simp [hφz]
  calc ∫ y : E, g (x + y) * radialMollifier (E := E) h y ∂volume
      = ∫ y : E, g (x + y) * φr ‖y‖ ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          simp [φr, radialMollifier]
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r *
            (∫ y, g y ∂sphereUniform x r) ∂volume := by
          simpa [n] using hpol
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r * g x ∂volume := by
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ((∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r ∂volume) * g x) := by
          congr 1
          exact integral_mul_const (g x) _
    _ = g x * (((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r ∂volume) := by ring
    _ = g x := by
          rw [toReal_toSphere_univ_mul_radial_integral_eq_one (E := E) hh, mul_one]

/-- The radial mollifier preserves the upper bound `g(x)` when the spherical averages are at most
`g(x)` on all spheres of radius below `h`. -/
theorem integral_mul_radialMollifier_le_of_forall_sphereUniform_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {h : ℝ} (hh : 0 < h)
    {g : E → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ y, |g y| ≤ C)
    (hmean : ∀ r, 0 < r → r < h → ∫ y, g y ∂sphereUniform x r ≤ g x) :
    ∫ y : E, g (x + y) * radialMollifier (E := E) h y ∂volume ≤ g x := by
  let n : ℕ := Module.finrank ℝ E - 1
  let φr : ℝ → ℝ := fun r ↦ radialMollifierConst (E := E) h *
    Real.smoothTransition (1 - r ^ 2 / h ^ 2)
  have hφ_meas : Measurable φr := measurable_radialMollifier_profile h
  have hφ0 : ∀ r, 0 ≤ φr r := radialMollifier_profile_nonneg hh
  have hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (φr r) ∂volume < ⊤ :=
    lintegral_radialMollifier_profile_lt_top (E := E) hh
  have hpoint : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ n * φr r * (∫ y, g y ∂sphereUniform x r) ≤ r ^ n * φr r * g x := by
    intro r hr
    by_cases hrh : r < h
    · exact mul_le_mul_of_nonneg_left (hmean r hr hrh)
        (mul_nonneg (pow_nonneg hr.le n) (hφ0 r))
    · have hge : h ≤ r := le_of_not_gt hrh
      have hz : Real.smoothTransition (1 - r ^ 2 / h ^ 2) = 0 :=
        radialMollifier_profile_eq_zero_of_le hh hge
      have hφz : φr r = 0 := by simp [φr, hz]
      simp [hφz]
  have hA_int : Integrable (fun r : ℝ ↦ r ^ n * φr r *
      (∫ y, g y ∂sphereUniform x r)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simpa [n, φr] using
      integrable_pow_mul_integral_sphereUniform_of_bound x hg_meas hg_bdd hφ_meas hφ0 hφ_int
  have hB_int : Integrable (fun r : ℝ ↦ r ^ n * φr r * g x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simpa [n, φr] using
      (integrable_pow_mul_of_lintegral_lt_top hφ_meas hφ0 hφ_int).mul_const (g x)
  calc ∫ y : E, g (x + y) * radialMollifier (E := E) h y ∂volume
      = ∫ y : E, g (x + y) * φr ‖y‖ ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          simp [φr, radialMollifier]
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r *
            (∫ y, g y ∂sphereUniform x r) ∂volume := by
          exact integral_polar_sphereUniform x hg_meas hg_bdd hφ_meas hφ0 hφ_int
    _ ≤ ((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r * g x ∂volume := by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact setIntegral_mono_on hA_int hB_int measurableSet_Ioi hpoint
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ((∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r ∂volume) * g x) := by
          congr 1
          exact integral_mul_const (g x) _
    _ = g x * (((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ n * φr r ∂volume) := by ring
    _ = g x := by
          rw [toReal_toSphere_univ_mul_radial_integral_eq_one (E := E) hh, mul_one]

end Kallenberg.Internal.PotentialTheory
