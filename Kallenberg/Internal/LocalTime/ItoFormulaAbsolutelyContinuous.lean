/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.LevelRegularLocalTimes
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Itô's formula for a locally integrable second derivative

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ItoTanaka`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-- An affine function on `ℝ` is convex. -/
private lemma convexOn_const_add_mul (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c + d * x) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : a * (c + d * x) + b * (c + d * y) = c + d * (a * x + b * y) := by
    have hac : a * c + b * c = c := by
      rw [← add_mul, hab, one_mul]
    linear_combination hac
  exact le_of_eq h.symm

/-- A nonnegative locally integrable function `ψ` on `ℝ` is the density of the measure `μ_G` of a
convex function `G` of class `C¹`, with `G 0 = 0` and `G' x = ∫_0^x ψ`. -/
theorem exists_convexOn_secondDerivMeasure_eq_withDensity {ψ : ℝ → ℝ}
    (hψ_li : LocallyIntegrable ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x) :
    ∃ (G : ℝ → ℝ) (hG : ConvexOn ℝ Set.univ G), ContDiff ℝ 1 G ∧ G 0 = 0 ∧
      (∀ x, HasDerivAt G (∫ y in (0 : ℝ)..x, ψ y) x) ∧
        hG.secondDerivMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (ψ x) := by
  let H : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, ψ y
  have hInt (a b : ℝ) : IntervalIntegrable ψ volume a b :=
    (hψ_li.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hH_cont : Continuous H := intervalIntegral.continuous_primitive hInt 0
  have hH_diff (x y : ℝ) : H y - H x = ∫ z in x..y, ψ z := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt x 0) (hInt 0 y)
    have hsymm : (∫ z in x..0, ψ z) = -H x := intervalIntegral.integral_symm (0 : ℝ) x
    change (∫ z in (0 : ℝ)..y, ψ z) - (∫ z in (0 : ℝ)..x, ψ z) = _
    linarith
  have hH_mono : Monotone H := by
    intro x y hxy
    have hnn : 0 ≤ ∫ z in x..y, ψ z :=
      intervalIntegral.integral_nonneg hxy fun z _ ↦ hψ_nonneg z
    linarith [hH_diff x y]
  let G : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, H y
  have hG_deriv (x : ℝ) : HasDerivAt G (H x) x :=
    intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 x)
      (hH_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hH_cont.continuousAt
  have hG_diff : Differentiable ℝ G := fun x ↦ (hG_deriv x).differentiableAt
  have hderivG : deriv G = H := funext fun x ↦ (hG_deriv x).deriv
  have hG_convex : ConvexOn ℝ Set.univ G :=
    Monotone.convexOn_univ_of_deriv hG_diff (by rw [hderivG]; exact hH_mono)
  have hG_c1 : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.2 ⟨hG_diff, by rw [hderivG]; exact hH_cont⟩
  have hG_zero : G 0 = 0 := by simp [G]
  refine ⟨G, hG_convex, hG_c1, hG_zero, fun x ↦ by simpa [H] using hG_deriv x, ?_⟩
  refine ((secondDerivMeasure_Ico hG_convex).2
    (volume.withDensity fun x ↦ ENNReal.ofReal (ψ x)) ?_).symm
  intro x y hxy
  have hderivWithin (z : ℝ) : derivWithin G (Set.Iio z) z = H z :=
    (hG_deriv z).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio z)
  rw [withDensity_apply _ measurableSet_Ico, hderivWithin y, hderivWithin x, hH_diff x y]
  have hintIco : IntegrableOn ψ (Set.Ico x y) volume :=
    (hψ_li.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hlin : ∫⁻ z in Set.Ico x y, ENNReal.ofReal (ψ z) ∂volume =
      ENNReal.ofReal (∫ z in Set.Ico x y, ψ z) :=
    (ofReal_integral_eq_lintegral_ofReal hintIco (ae_of_all _ hψ_nonneg)).symm
  rw [hlin]
  congr 1
  rw [setIntegral_congr_set (MeasureTheory.Ico_ae_eq_Ioc (μ := volume) (a := x) (b := y)),
    intervalIntegral.integral_of_le hxy]

/-- Adding an affine function to a convex function does not change its second-derivative measure. -/
private lemma secondDerivMeasure_add_affine_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c d : ℝ) :
    ((convexOn_const_add_mul c d).add hf).secondDerivMeasure = hf.secondDerivMeasure := by
  let g : ℝ → ℝ := fun x ↦ c + d * x + f x
  have hg : ConvexOn ℝ Set.univ g := (convexOn_const_add_mul c d).add hf
  have hD (z : ℝ) : derivWithin g (Set.Iio z) z = d + derivWithin f (Set.Iio z) z := by
    have hA : HasDerivWithinAt (fun x : ℝ ↦ c + d * x) d (Set.Iio z) z := by
      have h1 : HasDerivWithinAt (fun _ : ℝ => c) 0 (Set.Iio z) z :=
        hasDerivWithinAt_const z (Set.Iio z) c
      have h2 : HasDerivWithinAt (fun x : ℝ => d * x) d (Set.Iio z) z := by
        have h := (hasDerivWithinAt_id z (Set.Iio z)).const_mul d
        rw [mul_one] at h
        simpa [id] using h
      have hsum := h1.add h2
      convert hsum using 1
      rw [zero_add]
    have hfD : HasDerivWithinAt f (derivWithin f (Set.Iio z) z) (Set.Iio z) z :=
      hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
    exact (hA.add hfD).derivWithin (uniqueDiffWithinAt_Iio z)
  refine ((secondDerivMeasure_Ico hg).2 hf.secondDerivMeasure ?_).symm
  intro x y hxy
  rw [(secondDerivMeasure_Ico hf).1 x y, hD y, hD x]
  congr 1
  ring

/-- A locally integrable function on `ℝ` equals a Borel measurable locally integrable function
outside a Borel Lebesgue-null set. -/
theorem exists_measurable_eq_of_locallyIntegrable {g : ℝ → ℝ} (hg : LocallyIntegrable g) :
    ∃ (φ : ℝ → ℝ) (K : Set ℝ), Measurable φ ∧ LocallyIntegrable φ ∧ MeasurableSet K ∧
      volume K = 0 ∧ (∀ x, x ∉ K → g x = φ x) ∧ g =ᵐ[volume] φ := by
  let φ : ℝ → ℝ := hg.aestronglyMeasurable.mk g
  have hφ_ae : g =ᵐ[volume] φ := hg.aestronglyMeasurable.ae_eq_mk
  have hφ_meas : Measurable φ := hg.aestronglyMeasurable.measurable_mk
  have hφ_li : LocallyIntegrable φ volume := hg.congr hφ_ae
  have hnull : volume {x | ¬ g x = φ x} = 0 := ae_iff.1 hφ_ae
  obtain ⟨K, hK_sub, hK_meas, hK_vol⟩ := exists_measurable_superset_of_null hnull
  exact ⟨φ, K, hφ_meas, hφ_li, hK_meas, hK_vol,
    fun x hx ↦ by by_contra h; exact hx (hK_sub h), hφ_ae⟩

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 29.5, last assertion: Itô's formula
`f (X_t) = f (X_0) + ∫_0^t f'(X) dX + (1/2) ∫_0^t f''(X) d[X]` holds for `f` of class `C¹` on `ℝ`
whose derivative is absolutely continuous on bounded intervals, with any density `f''`. The density
is only determined almost everywhere, and it need not be locally bounded. By part (i) the last
integral is almost surely finite and does not depend on its choice. -/
theorem ito_formula_of_absolutelyContinuous_deriv (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f f'' : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf'' : LocallyIntegrable f'') (hac : ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, f'' x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ deriv f (X t ω)) I) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦
      f (X 0 ω) + I t ω + 1 / 2 * finiteVariationIntegral (fun s ω' ↦ f'' (X s ω')) Q t ω := by
  obtain ⟨φ, K, hφ_meas, hφ_li, hK_meas, hK_vol, hK_eq, hφ_ae⟩ :=
    exists_measurable_eq_of_locallyIntegrable hf''
  have hacφ : ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, φ x := by
    intro a b
    rw [hac a b]
    exact intervalIntegral.integral_congr_ae (hφ_ae.mono fun x hx _ ↦ hx)
  let ψp : ℝ → ℝ := fun x ↦ max (φ x) 0
  let ψm : ℝ → ℝ := fun x ↦ max (-φ x) 0
  have hψp_meas : Measurable ψp := hφ_meas.max measurable_const
  have hψm_meas : Measurable ψm := hφ_meas.neg.max measurable_const
  have hψp_nonneg : ∀ x, 0 ≤ ψp x := fun x ↦ le_max_right _ _
  have hψm_nonneg : ∀ x, 0 ≤ ψm x := fun x ↦ le_max_right _ _
  have hψp_li : LocallyIntegrable ψp volume := by
    refine hφ_li.mono hψp_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    calc ‖ψp x‖ = ψp x := Real.norm_of_nonneg (hψp_nonneg x)
      _ ≤ |φ x| := by
        unfold ψp
        rcases le_total (φ x) 0 with h | h
        · rw [max_eq_right h]; exact abs_nonneg _
        · rw [max_eq_left h]; exact le_abs_self _
      _ = ‖φ x‖ := (Real.norm_eq_abs _).symm
  have hψm_li : LocallyIntegrable ψm volume := by
    refine hφ_li.mono hψm_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    calc ‖ψm x‖ = ψm x := Real.norm_of_nonneg (hψm_nonneg x)
      _ ≤ |-φ x| := by
        unfold ψm
        rcases le_total (-φ x) 0 with h | h
        · rw [max_eq_right h]; exact abs_nonneg _
        · rw [max_eq_left h]; exact le_abs_self _
      _ = ‖φ x‖ := by rw [abs_neg, Real.norm_eq_abs]
  have hψdiff : ∀ x, ψp x - ψm x = φ x := by
    intro x
    unfold ψp ψm
    rcases le_total (φ x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  obtain ⟨G₀, hG₀_convex, hG₀_c1, hG₀_zero, hG₀_deriv, hG₀_meas⟩ :=
    exists_convexOn_secondDerivMeasure_eq_withDensity hψp_li hψp_nonneg
  obtain ⟨K₀, hK₀_convex, hK₀_c1, hK₀_zero, hK₀_deriv, hK₀_meas⟩ :=
    exists_convexOn_secondDerivMeasure_eq_withDensity hψm_li hψm_nonneg
  let g : ℝ → ℝ := fun x ↦ f 0 + deriv f 0 * x + G₀ x
  let k : ℝ → ℝ := K₀
  have hg : ConvexOn ℝ Set.univ g := (convexOn_const_add_mul (f 0) (deriv f 0)).add hG₀_convex
  have hk : ConvexOn ℝ Set.univ k := hK₀_convex
  have hg_meas : hg.secondDerivMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (ψp x)) := by
    calc hg.secondDerivMeasure = hG₀_convex.secondDerivMeasure :=
          secondDerivMeasure_add_affine_eq hG₀_convex (f 0) (deriv f 0)
      _ = volume.withDensity (fun x ↦ ENNReal.ofReal (ψp x)) := hG₀_meas
  have hk_meas : hk.secondDerivMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (ψm x)) := hK₀_meas
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hG₀_diff : Differentiable ℝ G₀ := fun x ↦ (hG₀_deriv x).differentiableAt
  have hK₀_diff : Differentiable ℝ K₀ := fun x ↦ (hK₀_deriv x).differentiableAt
  have hA_deriv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ f 0 + deriv f 0 * y) (deriv f 0) x := by
    have h2 : HasDerivAt (fun y : ℝ => deriv f 0 * y) (deriv f 0) x := by
      have h := (hasDerivAt_id x).const_mul (deriv f 0)
      rw [mul_one] at h
      simpa [id] using h
    have h := h2.const_add (f 0)
    simpa [add_comm] using h
  have hF_deriv (x : ℝ) : HasDerivAt (fun y ↦ g y - k y) (deriv f x) x := by
    have hA := hA_deriv x
    have hG := hG₀_deriv x
    have hK := hK₀_deriv x
    have hsum : HasDerivAt (fun y : ℝ ↦ (f 0 + deriv f 0 * y + G₀ y) - K₀ y)
        (deriv f 0 + (∫ y in (0 : ℝ)..x, ψp y) - ∫ y in (0 : ℝ)..x, ψm y) x :=
      (hA.add hG).sub hK
    have hderiv_eq : deriv f 0 + (∫ y in (0 : ℝ)..x, ψp y) - ∫ y in (0 : ℝ)..x, ψm y = deriv f x := by
      have hsub : (∫ y in (0 : ℝ)..x, ψp y) - (∫ y in (0 : ℝ)..x, ψm y) = ∫ y in (0 : ℝ)..x, φ y := by
        have hintp : IntervalIntegrable ψp volume 0 x :=
          (hψp_li.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        have hintm : IntervalIntegrable ψm volume 0 x :=
          (hψm_li.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        rw [← intervalIntegral.integral_sub hintp hintm]
        exact intervalIntegral.integral_congr fun y _ ↦ hψdiff y
      have h0 := hacφ 0 x
      linarith
    rwa [hderiv_eq] at hsum
  have hF_diff : Differentiable ℝ (fun y ↦ g y - k y) := fun x ↦ (hF_deriv x).differentiableAt
  have hderiv_sub (x : ℝ) : deriv ((fun y ↦ g y - k y) - f) x = 0 := by
    have h := (hF_deriv x).sub (hf_diff x).hasDerivAt
    rw [h.deriv]
    ring
  have hconst := is_const_of_deriv_eq_zero (hF_diff.sub hf_diff) hderiv_sub
  have hf_eq : ∀ x, f x = g x - k x := by
    intro x
    have h0 : (g 0 - k 0) - f 0 = 0 := by
      simp [g, k, hG₀_zero, hK₀_zero]
    have hx : ((g x - k x) - f x) = ((g 0 - k 0) - f 0) := hconst x 0
    linarith
  have hI' : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Iio (X t ω)) (X t ω)) I :=
    IsSemimartingaleIntegral.congr_integrand_ae_all hI (ae_of_all _ fun ω s ↦
      ((hf_diff (X s ω)).derivWithin (uniqueDiffWithinAt_Iio _)).symm)
  have hX : IsContinuousSemimartingale 𝓕 P X := by
    obtain ⟨M, A, -, -, hX, -, -⟩ := hQ
    exact ⟨M, A, hX⟩
  obtain ⟨L, hL⟩ := exists_isSemimartingaleLocalTimeField h𝓕 hX
  have htan := ito_tanaka_formula h𝓕 hL hg hk hf_eq hI'
  filter_upwards [htan,
    ae_monotone_continuous_of_isSemimartingaleCovariation_self h𝓕 hQ,
    ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_measurable_level_of_isSemimartingaleLocalTimeField hL,
    ae_increasingIntegral_comp_eq_lintegral_mul_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_forall_pathMeasure_preimage_eq_zero_of_volume_eq_zero h𝓕 hQ]
    with ω htan hQω hXω hmeasL hocc hLint hLprop hKpre
  intro t
  let μQ : Measure ℝ≥0 := pathMeasure (fun s ↦ Q s ω)
  have hmono : Monotone (fun s ↦ Q s ω) := hQω.1
  have hcont : Continuous (fun s ↦ Q s ω) := hQω.2
  have hXcont : Continuous (fun s ↦ X s ω) := hXω
  have hLt_meas : Measurable fun x : ℝ ↦ L x t ω := hmeasL t
  have hL_nonneg (x : ℝ) : 0 ≤ L x t ω := by
    have h := hLprop.1 x
    rw [← h.1]
    exact h.2.1 (zero_le : (0 : ℝ≥0) ≤ t)
  have hLt_int_g : Integrable (fun x ↦ L x t ω) hg.secondDerivMeasure :=
    (@hLint hg.secondDerivMeasure (isLocallyFiniteMeasure_secondDerivMeasure hg)).1 t
  have hLt_int_k : Integrable (fun x ↦ L x t ω) hk.secondDerivMeasure :=
    (@hLint hk.secondDerivMeasure (isLocallyFiniteMeasure_secondDerivMeasure hk)).1 t
  have hocc_p : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψp (X s ω)) ∂μQ
      = ∫⁻ x, ENNReal.ofReal (ψp x) * ENNReal.ofReal (L x t ω) ∂volume := by
    simpa [increasingIntegral, μQ] using hocc (fun x ↦ ENNReal.ofReal (ψp x)) hψp_meas.ennreal_ofReal t
  have hocc_m : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψm (X s ω)) ∂μQ
      = ∫⁻ x, ENNReal.ofReal (ψm x) * ENNReal.ofReal (L x t ω) ∂volume := by
    simpa [increasingIntegral, μQ] using hocc (fun x ↦ ENNReal.ofReal (ψm x)) hψm_meas.ennreal_ofReal t
  have hlint_p : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψp (X s ω)) ∂μQ
      = ∫⁻ x, ENNReal.ofReal (L x t ω) ∂hg.secondDerivMeasure := by
    have hwd := lintegral_withDensity_eq_lintegral_mul (μ := volume)
      (f := fun x ↦ ENNReal.ofReal (ψp x)) (g := fun x ↦ ENNReal.ofReal (L x t ω))
      hψp_meas.ennreal_ofReal hLt_meas.ennreal_ofReal
    simp only [Pi.mul_apply] at hwd
    rw [hocc_p, ← hwd, ← hg_meas]
  have hlint_m : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψm (X s ω)) ∂μQ
      = ∫⁻ x, ENNReal.ofReal (L x t ω) ∂hk.secondDerivMeasure := by
    have hwd := lintegral_withDensity_eq_lintegral_mul (μ := volume)
      (f := fun x ↦ ENNReal.ofReal (ψm x)) (g := fun x ↦ ENNReal.ofReal (L x t ω))
      hψm_meas.ennreal_ofReal hLt_meas.ennreal_ofReal
    simp only [Pi.mul_apply] at hwd
    rw [hocc_m, ← hwd, ← hk_meas]
  have hfin_p : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψp (X s ω)) ∂μQ < ∞ := by
    rw [hlint_p, ← ofReal_integral_eq_lintegral_ofReal hLt_int_g (ae_of_all _ fun x ↦ hL_nonneg x)]
    exact ENNReal.ofReal_lt_top
  have hfin_m : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψm (X s ω)) ∂μQ < ∞ := by
    rw [hlint_m, ← ofReal_integral_eq_lintegral_ofReal hLt_int_k (ae_of_all _ fun x ↦ hL_nonneg x)]
    exact ENNReal.ofReal_lt_top
  have hψpX_meas : Measurable fun s : ℝ≥0 ↦ ψp (X s ω) := hψp_meas.comp hXcont.measurable
  have hψmX_meas : Measurable fun s : ℝ≥0 ↦ ψm (X s ω) := hψm_meas.comp hXcont.measurable
  have hint_p : IntegrableOn (fun s : ℝ≥0 ↦ ψp (X s ω)) (Set.Ioc 0 t) μQ :=
    ⟨hψpX_meas.aestronglyMeasurable.restrict,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ hψp_nonneg (X s ω))).2 hfin_p⟩
  have hint_m : IntegrableOn (fun s : ℝ≥0 ↦ ψm (X s ω)) (Set.Ioc 0 t) μQ :=
    ⟨hψmX_meas.aestronglyMeasurable.restrict,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ hψm_nonneg (X s ω))).2 hfin_m⟩
  have hint_p_eq : ∫ s in Set.Ioc 0 t, ψp (X s ω) ∂μQ = ∫ x, L x t ω ∂hg.secondDerivMeasure := by
    calc
      ∫ s in Set.Ioc 0 t, ψp (X s ω) ∂μQ
          = (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψp (X s ω)) ∂μQ).toReal :=
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun s ↦ hψp_nonneg (X s ω))
              (hψpX_meas.aestronglyMeasurable.restrict)
      _ = (∫⁻ x, ENNReal.ofReal (L x t ω) ∂hg.secondDerivMeasure).toReal := by rw [hlint_p]
      _ = ∫ x, L x t ω ∂hg.secondDerivMeasure :=
            (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hL_nonneg x)
              hLt_int_g.aestronglyMeasurable).symm
  have hint_m_eq : ∫ s in Set.Ioc 0 t, ψm (X s ω) ∂μQ = ∫ x, L x t ω ∂hk.secondDerivMeasure := by
    calc
      ∫ s in Set.Ioc 0 t, ψm (X s ω) ∂μQ
          = (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (ψm (X s ω)) ∂μQ).toReal :=
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun s ↦ hψm_nonneg (X s ω))
              (hψmX_meas.aestronglyMeasurable.restrict)
      _ = (∫⁻ x, ENNReal.ofReal (L x t ω) ∂hk.secondDerivMeasure).toReal := by rw [hlint_m]
      _ = ∫ x, L x t ω ∂hk.secondDerivMeasure :=
            (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hL_nonneg x)
              hLt_int_k.aestronglyMeasurable).symm
  have hdiff_eq : (∫ x, L x t ω ∂hg.secondDerivMeasure) - (∫ x, L x t ω ∂hk.secondDerivMeasure)
      = ∫ s in Set.Ioc 0 t, φ (X s ω) ∂μQ := by
    rw [← hint_p_eq, ← hint_m_eq, ← integral_sub hint_p hint_m]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hψdiff (X s ω)
  have hKpath : μQ {s | X s ω ∈ K} = 0 := hKpre K hK_vol
  have hφf''_ae : ∀ᵐ s ∂μQ, φ (X s ω) = f'' (X s ω) := by
    rw [ae_iff]
    refine measure_mono_null (t := {s | X s ω ∈ K}) ?_ hKpath
    intro s hs
    by_contra hnotK
    exact hs (hK_eq (X s ω) hnotK).symm
  have hcongr : ∫ s in Set.Ioc 0 t, φ (X s ω) ∂μQ = ∫ s in Set.Ioc 0 t, f'' (X s ω) ∂μQ :=
    setIntegral_congr_ae measurableSet_Ioc (hφf''_ae.mono fun s hs _ ↦ hs)
  have hQvar : LocallyBoundedVariationOn (fun s ↦ Q s ω) Set.univ :=
    locallyBoundedVariationOn_of_monotone hmono
  have hpi := (pathIntegral_spec hQvar hcont.isRightContinuous).2.2.2 hmono
  have hfin_eq : finiteVariationIntegral (fun s ω' ↦ f'' (X s ω')) Q t ω
      = ∫ s in Set.Ioc 0 t, f'' (X s ω) ∂μQ := by
    unfold finiteVariationIntegral
    exact hpi.2 (fun s ↦ f'' (X s ω)) t
  rw [hfin_eq, ← hcongr, ← hdiff_eq]
  linarith [htan t]

end Stochastic

end Kallenberg.Internal.LocalTime
