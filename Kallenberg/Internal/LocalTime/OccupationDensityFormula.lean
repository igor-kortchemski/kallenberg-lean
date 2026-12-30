/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.LevelRegularLocalTimes
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Occupation density

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.OccupationDensity`.

For one continuous function `φ ≥ 0`, the formula of Itô and the formula of Itô and Tanaka are
compared for a convex function with second derivative `φ`. The occupation measure and the measure
with density `L` then have the same integral of `φ`. This is used for the constant `1` and for a
countable family of ramps that increase to the indicator functions of the half-lines `(q, ∞)`, `q`
rational. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### Convex functions with a given second derivative -/

/-- Every continuous function `φ ≥ 0` on `ℝ` is the second derivative of a convex function of class
`C²`. -/
theorem exists_convexOn_contDiff_deriv_deriv_eq {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    ∃ F : ℝ → ℝ, ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 2 F ∧ deriv (deriv F) = φ := by
  let G : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, φ y
  have hG (x : ℝ) : HasDerivAt G (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _) (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hGd : Differentiable ℝ G := fun x ↦ (hG x).differentiableAt
  have hGc : Continuous G := hGd.continuous
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, G y
  have hF (x : ℝ) : HasDerivAt F (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _) (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  have hFd : Differentiable ℝ F := fun x ↦ (hF x).differentiableAt
  have hF' : deriv F = G := funext fun x ↦ (hF x).deriv
  have hG' : deriv G = φ := funext fun x ↦ (hG x).deriv
  refine ⟨F, ?_, ?_, by rw [hF', hG']⟩
  · refine Monotone.convexOn_univ_of_deriv hFd ?_
    rw [hF']
    exact monotone_of_deriv_nonneg hGd fun x ↦ by rw [hG']; exact h0 x
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hF']
    refine ⟨hFd, by simp, contDiff_one_iff_deriv.2 ⟨hGd, ?_⟩⟩
    rw [hG']
    exact hφ

/-! ### Finite measures on the line and ramps -/

/-- The ramp of slope `n` that starts at `q` and stops at the height `1`. -/
private noncomputable def ramp (q : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (n * max (x - q) 0)

private lemma continuous_ramp (q : ℝ) (n : ℕ) : Continuous (ramp q n) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (q : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ ramp q n x :=
  le_min zero_le_one (mul_nonneg n.cast_nonneg (le_max_right _ _))

private lemma monotone_ramp (q x : ℝ) : Monotone fun n ↦ ramp q n x := fun a b hab ↦
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (le_max_right _ _))

private lemma tendsto_ramp (q x : ℝ) :
    Tendsto (fun n ↦ ENNReal.ofReal (ramp q n x)) atTop (𝓝 ((Set.Ioi q).indicator 1 x)) := by
  by_cases hx : q < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - q))
    have hpos : 0 < x - q := sub_pos.2 hx
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 / (x - q) < n := hN.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ hpos] at h1
    rw [ramp, max_eq_left hpos.le, min_eq_left h1.le, ENNReal.ofReal_one, Pi.one_apply]
  · rw [Set.indicator_of_notMem (by simpa using hx)]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [ramp, max_eq_right (sub_nonpos.2 (not_lt.1 hx)), mul_zero, min_eq_right zero_le_one, ENNReal.ofReal_zero]

private lemma tendsto_lintegral_ramp (μ : Measure ℝ) (q : ℝ) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (ramp q n x) ∂μ) atTop (𝓝 (μ (Set.Ioi q))) := by
  rw [← lintegral_indicator_one measurableSet_Ioi]
  exact lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (continuous_ramp q n).measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x _ _ hab ↦ ENNReal.ofReal_le_ofReal (monotone_ramp q x hab)) (ae_of_all _ (tendsto_ramp q))

/-- Two measures on `ℝ`, the first one finite, are equal if they have the same mass and the same
integrals of all ramps that start at rational points. -/
private lemma ext_of_ramp {μ ν : Measure ℝ} [IsFiniteMeasure μ] (hu : μ Set.univ = ν Set.univ)
    (h : ∀ (q : ℚ) (n : ℕ), ∫⁻ x, ENNReal.ofReal (ramp q n x) ∂μ = ∫⁻ x, ENNReal.ofReal (ramp q n x) ∂ν) : μ = ν := by
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioi_rat) Real.isPiSystem_Ioi_rat ?_ hu
  intro s hs
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hs
  rw [Set.mem_singleton_iff.1 hq]
  exact tendsto_nhds_unique (tendsto_lintegral_ramp μ q) ((tendsto_lintegral_ramp ν q).congr fun n ↦ (h q n).symm)

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### The quadratic variation as a clock -/

/-- The occupation measure of a path for a clock is finite. -/
theorem isFiniteMeasure_clockOccupationMeasure {Ω E : Type*} [MeasurableSpace E] (X : ℝ≥0 → Ω → E) (Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : IsFiniteMeasure (clockOccupationMeasure X Q t ω) := by
  have hloc := isLocallyFiniteMeasure_pathMeasure fun s ↦ Q s ω
  have hfin : IsFiniteMeasure ((pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  unfold clockOccupationMeasure
  infer_instance

/-! ### Occupation density -/

/-- Step for Theorem 29.5 (i) of [kallenberg2021], for one continuous function `φ ≥ 0`: almost
surely, for all times together, the occupation measure and the measure with density `x ↦ L_t^x` give
the same integral of `φ`. -/
theorem ae_lintegral_clockOccupationMeasure_eq_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x, 0 ≤ φ x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ x, ENNReal.ofReal (φ x) ∂clockOccupationMeasure X Q t ω =
      ∫⁻ x, ENNReal.ofReal (φ x) ∂volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω) := by
  obtain ⟨F, hFc, hF2, hF''⟩ := exists_convexOn_contDiff_deriv_deriv_eq hφ h0
  have hX : IsContinuousSemimartingale 𝓕 P X := by
    obtain ⟨M, A, -, -, hX, -, -⟩ := hQ
    exact ⟨M, A, hX⟩
  have hFd : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have hF'c : Continuous (deriv F) := hF2.differentiable_deriv_two.continuous
  obtain ⟨I, hI⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX hF'c.measurable fun r ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hF'c.continuousOn
    exact ⟨C, fun x hx ↦ hC x (abs_le.1 hx)⟩
  have hI' : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin F (Set.Iio (X t ω)) (X t ω)) I := by
    have hD (x : ℝ) : derivWithin F (Set.Iio x) x = deriv F x :=
      (hFd x).derivWithin (uniqueDiffWithinAt_Iio x)
    simpa only [hD] using hI
  have hfin := isLocallyFiniteMeasure_secondDerivMeasure hFc
  filter_upwards [ito_formula_real h𝓕 hF2 hI hQ, ito_tanaka_formula_of_convexOn h𝓕 hL hFc hI',
    ae_monotone_continuous_of_isSemimartingaleCovariation_self h𝓕 hQ, ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_measurable_level_of_isSemimartingaleLocalTimeField hL,
    ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField h𝓕 hL]
    with ω hito htan hQω hXω hprop hmeas hint t
  have hL0 (x : ℝ) : 0 ≤ L x t ω := by
    obtain ⟨hz, hm, -⟩ := hprop.1 x
    exact hz ▸ hm (zero_le : (0 : ℝ≥0) ≤ t)
  have hφm : Measurable fun x ↦ ENNReal.ofReal (φ x) := hφ.measurable.ennreal_ofReal
  have hLm : Measurable fun x ↦ ENNReal.ofReal (L x t ω) := (hmeas t).ennreal_ofReal
  have hloc := isLocallyFiniteMeasure_pathMeasure fun s ↦ Q s ω
  -- the two formulas give the same correction term
  have heq : ∫ s in Set.Ioc 0 t, φ (X s ω) ∂pathMeasure (fun s ↦ Q s ω) = ∫ x, L x t ω ∂hFc.secondDerivMeasure := by
    have h1 := hito t
    have h2 := htan t
    have h3 := ((Kallenberg.Internal.StochasticCalculus.pathIntegral_spec (locallyBoundedVariationOn_of_monotone hQω.1)
      hQω.2.isRightContinuous).2.2.2 hQω.1).2 (fun s ↦ φ (X s ω)) t
    simp only [finiteVariationIntegral, hF''] at h1
    rw [h3] at h1
    linarith
  have hintφ : IntegrableOn (fun s ↦ φ (X s ω)) (Set.Ioc 0 t) (pathMeasure fun s ↦ Q s ω) :=
    ((hφ.comp hXω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫⁻ x, ENNReal.ofReal (φ x) ∂clockOccupationMeasure X Q t ω
      = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (φ (X s ω)) ∂pathMeasure (fun s ↦ Q s ω) :=
        (clockOccupationMeasure_apply_and_lintegral hXω.measurable t).2 _ hφm
    _ = ENNReal.ofReal (∫ s in Set.Ioc 0 t, φ (X s ω) ∂pathMeasure (fun s ↦ Q s ω)) :=
        (ofReal_integral_eq_lintegral_ofReal hintφ (ae_of_all _ fun s ↦ h0 _)).symm
    _ = ENNReal.ofReal (∫ x, L x t ω ∂hFc.secondDerivMeasure) := by rw [heq]
    _ = ∫⁻ x, ENNReal.ofReal (L x t ω) ∂hFc.secondDerivMeasure :=
        ofReal_integral_eq_lintegral_ofReal ((hint _).1 t) (ae_of_all _ hL0)
    _ = ∫⁻ x, ENNReal.ofReal (φ x) * ENNReal.ofReal (L x t ω) := by
        rw [secondDerivMeasure_eq_withDensity hFc hF2, hF'', lintegral_withDensity_eq_lintegral_mul _ hφm hLm]
        rfl
    _ = ∫⁻ x, ENNReal.ofReal (φ x) ∂volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hLm hφm]
        exact lintegral_congr fun x ↦ mul_comm _ _

/-- [kallenberg2021], after Theorem 29.5: outside one null set, for every `t`, the occupation
measure `η_t` of `X` for the clock `[X]` is absolutely continuous, with density `x ↦ L_t^x`. -/
theorem ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, clockOccupationMeasure X Q t ω ≪ volume ∧
      clockOccupationMeasure X Q t ω = volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω) := by
  have h1 := ae_lintegral_clockOccupationMeasure_eq_of_continuous h𝓕 hL hQ (φ := fun _ ↦ 1) continuous_const fun _ ↦ zero_le_one
  have h2 := ae_all_iff.2 fun q : ℚ ↦ ae_all_iff.2 fun n : ℕ ↦
    ae_lintegral_clockOccupationMeasure_eq_of_continuous h𝓕 hL hQ (continuous_ramp q n) (ramp_nonneg q n)
  filter_upwards [h1, h2] with ω h1 h2 t
  have hfin := isFiniteMeasure_clockOccupationMeasure X Q t ω
  have heq : clockOccupationMeasure X Q t ω = volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω) :=
    ext_of_ramp (by simpa using h1 t) fun q n ↦ h2 q n t
  exact ⟨heq ▸ withDensity_absolutelyContinuous _ _, heq⟩

/-- [kallenberg2021], Theorem 29.5 (i) (Meyer, Wang): outside one null set,
`∫_0^t f (X_s) d[X]_s = ∫ f (x) L_t^x dx` for every measurable `f ≥ 0` and every `t`. Both sides are
in `[0, ∞]`, and `f` may take the value `∞`. Almost surely `L ≥ 0`, so that `ENNReal.ofReal` loses
nothing. -/
theorem ae_increasingIntegral_comp_eq_lintegral_mul_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P)
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ≥0∞, Measurable f → ∀ t : ℝ≥0,
      increasingIntegral (fun s ω' ↦ f (X s ω')) Q t ω = ∫⁻ x, f x * ENNReal.ofReal (L x t ω) := by
  filter_upwards [ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL, ae_measurable_level_of_isSemimartingaleLocalTimeField hL]
    with ω hη hX hm f hf t
  rw [← (clockOccupationMeasure_apply_and_lintegral hX.measurable t).2 f hf, (hη t).2,
    lintegral_withDensity_eq_lintegral_mul _ (hm t).ennreal_ofReal hf]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-! ### Lebesgue-null sets of levels -/

/-- A consequence of [kallenberg2021], Theorem 29.5 (i): a continuous semi-martingale `X` spends no
time in Lebesgue-null sets, for the clock `[X]`. The exceptional event is the same for all null sets
`N`, which need not be Borel. -/
theorem ae_forall_pathMeasure_preimage_eq_zero_of_volume_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ N : Set ℝ, volume N = 0 → pathMeasure (fun s ↦ Q s ω) {s | X s ω ∈ N} = 0 := by
  have hX : IsContinuousSemimartingale 𝓕 P X := by
    obtain ⟨M, A, -, -, hX, -, -⟩ := hQ
    exact ⟨M, A, hX⟩
  obtain ⟨L, hL⟩ := exists_isSemimartingaleLocalTimeField h𝓕 hX
  filter_upwards [ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL, ae_monotone_continuous_of_isSemimartingaleCovariation_self h𝓕 hQ]
    with ω hη hXω hQω N hN
  obtain ⟨B, hNB, hB, hB0⟩ := exists_measurable_superset_of_null hN
  have hpre : MeasurableSet ((fun s ↦ X s ω) ⁻¹' B) := hXω.measurable hB
  have hn (n : ℕ) : pathMeasure (fun s ↦ Q s ω) ((fun s ↦ X s ω) ⁻¹' B ∩ Set.Ioc 0 (n : ℝ≥0)) = 0 := by
    have h := (hη n).1 hB0
    rwa [clockOccupationMeasure, Measure.map_apply hXω.measurable hB, Measure.restrict_apply hpre] at h
  refine measure_mono_null (t := {0} ∪ ⋃ n : ℕ, (fun s ↦ X s ω) ⁻¹' B ∩ Set.Ioc 0 (n : ℝ≥0)) (fun s hs ↦ ?_)
    (measure_union_null (pathMeasure_singleton_zero_of_continuous hQω.2 0) (measure_iUnion_null hn))
  rcases eq_or_ne s 0 with rfl | hs0
  · exact Or.inl rfl
  · obtain ⟨n, hsn⟩ := exists_nat_ge s
    exact Or.inr (Set.mem_iUnion.2 ⟨n, hNB hs, pos_iff_ne_zero.2 hs0, hsn⟩)

/-- The form of `ae_forall_pathMeasure_preimage_eq_zero_of_volume_eq_zero` for the martingale part
of the integrator measure: if `X = M + A` is the canonical decomposition, then almost surely the
measure `d[M]` of `{s | X_s ∈ N}` is `0` for every Lebesgue-null set `N`, Borel or not. The other
part `|dA|` of `integratorMeasure 𝓕 P M A` may charge such a set. -/
theorem ae_forall_pathMeasure_covariation_preimage_eq_zero_of_volume_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    ∀ᵐ ω ∂P, ∀ N : Set ℝ, volume N = 0 → pathMeasure (fun s ↦ covariation 𝓕 P M M s ω) {s | X s ω ∈ N} = 0 :=
  ae_forall_pathMeasure_preimage_eq_zero_of_volume_eq_zero h𝓕 ⟨M, A, M, A, hX, hX,
    (isCovariation_covariation h𝓕 hX.isContinuousLocalMartingale hX.isContinuousLocalMartingale).1⟩

end Stochastic

end Kallenberg.Internal.LocalTime
