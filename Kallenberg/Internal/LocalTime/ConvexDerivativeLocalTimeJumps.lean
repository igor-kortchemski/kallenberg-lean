/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.LocalTime.LocalTimeLevelJumps
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: The formula with the right derivative and the left limit

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ItoTanaka`.

For one convex function `g`, the right derivative minus the left derivative at `x` is the mass
`μ_g {x}`, which is `0` outside a countable set. So the integral of `μ_g {X}` with respect to
`X = M + A` has no martingale part. By the theorem of Fubini and the formula for the jumps of the
local time in the level, it is half of the integral of these jumps for `μ_g`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### The right derivative of a convex function -/

/-- The right derivative of a convex function on `ℝ` is nondecreasing. -/
theorem monotone_rightDeriv_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Monotone fun x ↦ derivWithin f (Set.Ioi x) x :=
  fun _ _ hxy ↦ hf.monotoneOn_rightDeriv (by simp) (by simp) hxy

/-- The right limits of the left derivative of a convex function on `ℝ` are its right derivatives.
-/
theorem tendsto_leftDeriv_nhdsGT_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    Tendsto (fun z ↦ derivWithin f (Set.Iio z) z) (𝓝[>] x) (𝓝 (derivWithin f (Set.Ioi x) x)) := by
  have hfcont : Continuous f := by simpa using hf.continuousOn isOpen_univ
  have hderiv : HasDerivWithinAt f (derivWithin f (Set.Ioi x) x) (Set.Ioi x) x :=
    hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hslope : Tendsto (slope f x) (𝓝[>] x) (𝓝 (derivWithin f (Set.Ioi x) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hderiv
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hb.trans_le ((hf.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ z) hz).trans
      (hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x) (by simp) hz))
  · obtain ⟨y, hby, hxy⟩ := (((tendsto_order.1 hslope).2 b hb).and self_mem_nhdsWithin).exists
    have hxy : x < y := hxy
    have hcont : ContinuousAt (slope f y) x := by
      simp only [slope_fun_def_field]
      exact (hfcont.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hxy.ne)
    have h1 : ∀ᶠ z in 𝓝 x, slope f y z < b := (tendsto_order.1 hcont.tendsto).2 b (by rwa [slope_comm])
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (eventually_lt_nhds hxy)] with z hbz hzy
    rw [slope_comm] at hbz
    exact ((hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans
      (hf.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ y) hzy)).trans_lt hbz

/-- [kallenberg2021], before Theorem 29.5: the mass of a point `x` for the measure `μ_f` of a convex
function `f` is the right derivative of `f` at `x` minus the left derivative. -/
theorem secondDerivMeasure_real_singleton {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    hf.secondDerivMeasure.real {x} = derivWithin f (Set.Ioi x) x - derivWithin f (Set.Iio x) x := by
  have h2 : Function.rightLim (fun z ↦ derivWithin f (Set.Iio z) z) x = derivWithin f (Set.Ioi x) x :=
    rightLim_eq_of_tendsto (tendsto_leftDeriv_nhdsGT_of_convexOn hf x)
  have h3 : hf.secondDerivMeasure {x} = ENNReal.ofReal (derivWithin f (Set.Ioi x) x - derivWithin f (Set.Iio x) x) := by
    change hf.monotone_leftDeriv_of_univ.stieltjesFunction.measure {x} = _
    rw [StieltjesFunction.measure_singleton]
    change ENNReal.ofReal (Function.rightLim (fun z ↦ derivWithin f (Set.Iio z) z) x -
      Function.leftLim (Function.rightLim fun z ↦ derivWithin f (Set.Iio z) z) x) = _
    rw [leftLim_rightLim_leftDeriv_eq hf, h2]
  rw [Measure.real, h3, ENNReal.toReal_ofReal (sub_nonneg.2 (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)))]

/-- The right derivative of a convex function on `ℝ` is bounded on bounded sets. -/
theorem exists_abs_rightDeriv_le_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (r : ℝ) :
    ∃ C : ℝ, ∀ x, |x| ≤ r → |derivWithin g (Set.Ioi x) x| ≤ C :=
  exists_abs_le_of_monotone (monotone_rightDeriv_of_convexOn hg) r

/-- The masses of the points for the measure of a convex function are a Borel function of the point.
-/
theorem measurable_secondDerivMeasure_real_singleton {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Measurable fun x ↦ hf.secondDerivMeasure.real {x} := by
  simp only [secondDerivMeasure_real_singleton hf]
  exact (monotone_rightDeriv_of_convexOn hf).measurable.sub hf.monotone_leftDeriv_of_univ.measurable

/-- The masses of the points for the measure of a convex function are bounded on bounded sets. -/
theorem exists_abs_secondDerivMeasure_real_singleton_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (r : ℝ) :
    ∃ C : ℝ, ∀ x, |x| ≤ r → |hf.secondDerivMeasure.real {x}| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_rightDeriv_le_of_convexOn hf r
  obtain ⟨C', hC'⟩ := exists_abs_leftDeriv_le_of_convexOn hf r
  refine ⟨C + C', fun x hx ↦ ?_⟩
  rw [secondDerivMeasure_real_singleton hf]
  exact (abs_sub _ _).trans (add_le_add (hC x hx) (hC' x hx))

/-- The measure of a convex function has at most countably many atoms, so they form a Lebesgue-null
set. -/
theorem volume_setOf_secondDerivMeasure_real_singleton_ne_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    volume {x | hf.secondDerivMeasure.real {x} ≠ 0} = 0 := by
  have hsub : {x | hf.secondDerivMeasure.real {x} ≠ 0} ⊆ {x | ¬ContinuousAt (fun z ↦ derivWithin f (Set.Iio z) z) x} := by
    intro x hx hc
    have h := tendsto_nhds_unique (tendsto_leftDeriv_nhdsGT_of_convexOn hf x) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact hx (by rw [secondDerivMeasure_real_singleton hf, h, sub_self])
  exact (hf.monotone_leftDeriv_of_univ.countable_not_continuousAt.mono hsub).measure_zero volume

/-! ### Fubini for the time spent at the levels -/

/-- The theorem of Fubini for a continuous path `x` and a path `a` of locally finite variation: the
function `y ↦ ∫_0^t 1 {x_s = y} da_s` is integrable for every locally finite measure `μ` on the
levels, and its integral is `∫_0^t μ {x_s} da_s`. -/
theorem integrable_and_integral_pathIntegral_indicator_eq {x a : ℝ≥0 → ℝ} (hx : Continuous x)
    (ha : LocallyBoundedVariationOn a Set.univ) (hac : IsRightContinuous a) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hμ : Measurable fun y ↦ μ.real {y}) (t : ℝ≥0) :
    Integrable (fun y ↦ pathIntegral (fun s ↦ if x s = y then 1 else 0) a t) μ ∧
      ∫ y, pathIntegral (fun s ↦ if x s = y then 1 else 0) a t ∂μ = pathIntegral (fun s ↦ μ.real {x s}) a t := by
  obtain ⟨h, hh, hh1, hh2⟩ := exists_sign_density ha hac
  obtain ⟨K, hK⟩ := exists_abs_le_of_continuous hx t
  have hloc := isLocallyFiniteMeasure_pathVariationMeasure a
  have hfin : IsFiniteMeasure ((pathVariationMeasure a).restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hfinμ : IsFiniteMeasure (μ.restrict (Set.Icc (-K) K)) := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have habs (s : ℝ≥0) : ‖h s‖ = 1 := by rcases hh1 s with h1 | h1 <;> simp [h1]
  have hS : MeasurableSet {p : ℝ × ℝ≥0 | x p.2 = p.1} :=
    (isClosed_eq (hx.comp continuous_snd) continuous_fst).measurableSet
  let F : ℝ → ℝ≥0 → ℝ := fun y s ↦ (if x s = y then 1 else 0) * h s
  have hFm : Measurable (Function.uncurry F) :=
    (Measurable.ite hS measurable_const measurable_const).mul (hh.comp measurable_snd)
  have hFint : Integrable (Function.uncurry F)
      ((μ.restrict (Set.Icc (-K) K)).prod ((pathVariationMeasure a).restrict (Set.Ioc 0 t))) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F]
    rw [norm_mul, habs, mul_one]
    split_ifs <;> simp
  have hpath (y : ℝ) : pathIntegral (fun s ↦ if x s = y then 1 else 0) a t =
      ∫ s in Set.Ioc 0 t, F y s ∂pathVariationMeasure a := by
    refine hh2 _ t (Integrable.of_bound ?_ 1 (ae_of_all _ fun s ↦ ?_))
    · exact (Measurable.ite (isClosed_eq hx continuous_const).measurableSet measurable_const
        measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hzero (y : ℝ) (hy : y ∉ Set.Icc (-K) K) : pathIntegral (fun s ↦ if x s = y then 1 else 0) a t = 0 := by
    rw [hpath]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hne : x s ≠ y := fun hsy ↦ hy (abs_le.1 (hsy ▸ hK s hs.2))
    simp [F, hne]
  have hin (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t) : ∫ y in Set.Icc (-K) K, F y s ∂μ = μ.real {x s} * h s := by
    have hsub : {x s} ⊆ Set.Icc (-K) K := Set.singleton_subset_iff.2 (abs_le.1 (hK s hs.2))
    simp only [F]
    rw [integral_mul_const]
    congr 1
    have hfun : (fun y ↦ if x s = y then (1 : ℝ) else 0) = ({x s} : Set ℝ).indicator fun _ ↦ 1 := by
      funext y
      simp [Set.indicator, eq_comm]
    rw [hfun, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one, Measure.real, Measure.real,
      Measure.restrict_apply (measurableSet_singleton _), Set.inter_eq_left.2 hsub]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (-K) K) fun y hy ↦ ?_).1 ?_
    · by_contra h
      exact hy (hzero y h)
    · simp only [hpath]
      exact hFint.integral_prod_left
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-K) K) hzero]
    simp only [hpath]
    rw [integral_integral_swap hFint, setIntegral_congr_fun measurableSet_Ioc hin]
    refine (hh2 _ t (Integrable.of_bound (hμ.comp hx.measurable).aestronglyMeasurable (μ.real (Set.Icc (-K) K)) ?_)).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : {x s} ⊆ Set.Icc (-K) K := Set.singleton_subset_iff.2 (abs_le.1 (hK s hs.2))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono hsub isCompact_Icc.measure_lt_top.ne

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Let `j` be a Borel function that is bounded on bounded sets and `0` outside a Lebesgue-null set,
and let `X = M + A` be the canonical decomposition of a continuous semi-martingale. Then the
integral `j (X) · X` has no martingale part: it is the Stieltjes integral `j (X) · A`. -/
theorem indistinguishable_finiteVariationIntegral_of_ae_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {X M A J : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) {j : ℝ → ℝ} (hj : Measurable j)
    (hb : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |j x| ≤ C) (h0 : volume {x | j x ≠ 0} = 0)
    (hJ : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ j (X t ω)) J) :
    Indistinguishable P J (finiteVariationIntegral (fun t ω ↦ j (X t ω)) A) := by
  have hXs : IsContinuousSemimartingale 𝓕 P X := ⟨M, A, hX⟩
  obtain ⟨X', hX'ad, hX'c, hXX'⟩ := exists_continuous_indistinguishable h𝓕
    (IsContinuousSemimartingale.adapted hXs).stronglyAdapted (IsContinuousSemimartingale.continuous hXs)
  have hM := hX.isContinuousLocalMartingale
  obtain ⟨hVM, hVA⟩ := ((isSemimartingaleIntegrand_iff h𝓕 hX (isCovariation_covariation h𝓕 hM hM).1
    (isStronglyProgressive_comp_of_continuous hX'ad hX'c hj)).1).1
    (isSemimartingaleIntegrand_comp_of_continuous h𝓕 hXs hX'ad hX'c hj hb)
  obtain ⟨K, hK, -⟩ := exists_isStochasticIntegral h𝓕 hM hVM
  have hK0 := isStochasticIntegral_linear_integrand h𝓕 hK hK 0 0
  have hzero : IsStochasticIntegral 𝓕 P M (fun t ω ↦ j (X' t ω)) fun t ω ↦ 0 * K t ω + 0 * K t ω := by
    refine (isStochasticIntegral_congr_ae h𝓕 hK0.integrand hVM ?_).1 hK0
    filter_upwards [ae_forall_pathMeasure_covariation_preimage_eq_zero_of_volume_eq_zero h𝓕 hX, hXX'] with ω hω hXω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hω _ h0)] with s hs
    have hs' : j (X s ω) = 0 := by simpa using hs
    rw [← hXω s, hs']
    ring
  have h := (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hzero hVA
    (hXX'.mono fun ω hω ↦ ae_of_all _ fun s ↦ by rw [hω s])).1 hJ
  filter_upwards [h, hXX'] with ω hω hXω t
  rw [hω t, zero_mul, zero_add, zero_add]
  simp only [finiteVariationIntegral, hXω _]

/-- Step for `ito_tanaka_formula_rightDeriv`, for one convex function `g`: the formula of Itô and
Tanaka with the right derivative of `g` and the left-continuous version `L_t^{x-}` of the local
times, for any version `I` of the integral. -/
theorem ito_tanaka_formula_rightDeriv_of_convexOn (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin g (Set.Ioi (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, g (X t ω) - g (X 0 ω) =
      I t ω + 1 / 2 * ∫ x, Function.leftLim (fun y ↦ L y t ω) x ∂hg.secondDerivMeasure := by
  have hXs : IsContinuousSemimartingale 𝓕 P X := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨M, A, hX⟩ := id hXs
  have hfin := isLocallyFiniteMeasure_secondDerivMeasure hg
  have hjm := measurable_secondDerivMeasure_real_singleton hg
  obtain ⟨G, hG⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hXs hg.monotone_leftDeriv_of_univ.measurable
    (exists_abs_leftDeriv_le_of_convexOn hg)
  have hJ : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ hg.secondDerivMeasure.real {X t ω}) fun t ω ↦ 1 * I t ω + -1 * G t ω :=
    IsSemimartingaleIntegral.congr_integrand_ae_all (IsSemimartingaleIntegral.linear_integrand h𝓕 hI hG 1 (-1))
      (ae_of_all _ fun ω s ↦ by rw [secondDerivMeasure_real_singleton hg]; ring)
  filter_upwards [indistinguishable_finiteVariationIntegral_of_ae_eq_zero h𝓕 hX hjm
      (exists_abs_secondDerivMeasure_real_singleton_le hg) (volume_setOf_secondDerivMeasure_real_singleton_ne_zero hg) hJ,
    ito_tanaka_formula_of_convexOn h𝓕 hL hg hG, ae_sub_leftLim_eq_of_isSemimartingaleLocalTimeField h𝓕 hX hL,
    ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField h𝓕 hL,
    IsContinuousSemimartingale.continuous hXs, hX.continuous_variation, hX.hasLocallyFiniteVariation]
    with ω h1 h2 h3 h4 hXω hAω hAv t
  obtain ⟨h5, h6⟩ := integrable_and_integral_pathIntegral_indicator_eq hXω hAv hAω.isRightContinuous hg.secondDerivMeasure hjm t
  have hlim (x : ℝ) : Function.leftLim (fun y ↦ L y t ω) x =
      L x t ω - 2 * pathIntegral (fun s ↦ if X s ω = x then 1 else 0) (fun s ↦ A s ω) t := by
    have h := h3 x t
    have hind : finiteVariationIntegral (fun s ω' ↦ {ω'' | X s ω'' = x}.indicator 1 ω') A t ω =
        pathIntegral (fun s ↦ if X s ω = x then 1 else 0) (fun s ↦ A s ω) t := by
      simp only [finiteVariationIntegral, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [hind] at h
    linarith
  have h7 := h1 t
  simp only [finiteVariationIntegral] at h7
  simp only [hlim]
  rw [integral_sub ((h4 _).1 t) (h5.const_mul 2), integral_const_mul, h6]
  linarith [h2 t]

/-- [kallenberg2021], after Theorem 29.5: the formula of part (ii) also holds with the right
derivative of `f` and the left-continuous version `L_t^{x-}` of the local times. The measures `μ_g`
and `μ_k` are the same. The null set may depend on `f`, since `I` is any version of the integral. -/
theorem ito_tanaka_formula_rightDeriv (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {f g k : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hf : ∀ x, f x = g x - k x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Ioi (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      I t ω + 1 / 2 * (∫ x, Function.leftLim (fun y ↦ L y t ω) x ∂hg.secondDerivMeasure -
        ∫ x, Function.leftLim (fun y ↦ L y t ω) x ∂hk.secondDerivMeasure) := by
  have hX : IsContinuousSemimartingale 𝓕 P X := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨G, hG⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX (monotone_rightDeriv_of_convexOn hg).measurable
    (exists_abs_rightDeriv_le_of_convexOn hg)
  obtain ⟨H, hH⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX (monotone_rightDeriv_of_convexOn hk).measurable
    (exists_abs_rightDeriv_le_of_convexOn hk)
  have hD (x : ℝ) : 1 * derivWithin g (Set.Ioi x) x + -1 * derivWithin k (Set.Ioi x) x = derivWithin f (Set.Ioi x) x := by
    have h1 : HasDerivWithinAt g (derivWithin g (Set.Ioi x) x) (Set.Ioi x) x :=
      hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    have h2 : HasDerivWithinAt k (derivWithin k (Set.Ioi x) x) (Set.Ioi x) x :=
      hk.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    rw [show f = fun y ↦ g y - k y from funext hf, (h1.fun_sub h2).derivWithin (uniqueDiffWithinAt_Ioi x)]
    ring
  have hGH := IsSemimartingaleIntegral.congr_integrand_ae_all
    (IsSemimartingaleIntegral.linear_integrand h𝓕 hG hH 1 (-1)) (ae_of_all _ fun ω s ↦ hD (X s ω))
  filter_upwards [isSemimartingaleIntegral_unique h𝓕 hI hGH, ito_tanaka_formula_rightDeriv_of_convexOn h𝓕 hL hg hG,
    ito_tanaka_formula_rightDeriv_of_convexOn h𝓕 hL hk hH] with ω h1 h2 h3 t
  rw [h1 t, hf, hf]
  linarith [h2 t, h3 t]

end Stochastic

end Kallenberg.Internal.LocalTime
