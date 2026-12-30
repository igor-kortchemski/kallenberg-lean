/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.StationaryOccupation
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.Internal.Renewal.UniformIntegrability
public import Kallenberg.Internal.Renewal.LadderHeights
public import Kallenberg.Internal.Renewal.Overshoot
public import Kallenberg.LimitTheorems.StrongLaws

/-! # Auxiliary results ([kallenberg2021], 12.21 for a mean in (0, inf))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false

universe u

namespace Kallenberg.Internal.Renewal

section RenewalTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {μ ν : Measure ℝ}

/-- [kallenberg2021], Theorem 12.21 (ii), the equality `E ξ̃ = (m⁻¹ ∨ 0) λ`: for a mean
`m ∈ (0, ∞)`, the limit in the convergence of the intensities is the intensity of the stationary
occupation measure of 12.20. In the other cases `ξ̃ = 0`, and `m⁻¹ ∨ 0 = 0`. -/
theorem occupationIntensity_stationary_eq :
    (Integrable (fun x : ℝ ↦ x) μ → 0 < ∫ x, x ∂μ → IsRandomWalkFrom X μ μ.ladderHeightLaw.equilibriumDelay P →
      (occupationIntensity X P).futureFrom 0 = (max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) ∧
      (μ.extMean < 0 ∨ μ.extMean = ⊤ → (max μ.extMean⁻¹ 0).toENNReal = 0) := by
  constructor
  · intro hint hpos hX
    have hstat := isStationaryOnHalfLine_occupationMeasure hX hint hpos
    rw [hstat.2]
    have hspec := (extMean_spec μ).1 hint
    rw [hspec]
    have hinv_pos : 0 < (∫ x, x ∂μ)⁻¹ := inv_pos.mpr hpos
    rw [← EReal.coe_inv (∫ x, x ∂μ)]
    have hmax : max (((∫ x, x ∂μ)⁻¹ : ℝ) : EReal) 0 = (((∫ x, x ∂μ)⁻¹ : ℝ) : EReal) :=
      max_eq_left (EReal.coe_nonneg.mpr hinv_pos.le)
    rw [hmax, EReal.real_coe_toENNReal]
    exact congrArg (fun c => c • lebesgueNNReal) (ENNReal.ofReal_inv_of_pos hpos).symm
  · intro h
    rcases h with hneg | htop
    · match hE : μ.extMean with
      | ⊥ =>
          simp
      | ⊤ =>
          simp
      | (x : ℝ) =>
          rw [hE] at hneg
          have hinv : ((x : ℝ) : EReal)⁻¹ ≤ 0 := EReal.inv_nonpos_of_nonpos (le_of_lt hneg)
          rw [max_eq_right hinv]
          simp
    · rw [htop]
      simp

/-! ### Auxiliary lemmas for the convergence in distribution -/

/- Inclusion of `[0, ∞)` shifted by `t` into `ℝ` is a measurable embedding. -/
/-- The measure seen from `t` of an occupation measure is the sum of the measures seen from `t`
of the Dirac masses at the visited points. -/
private lemma futureFrom_occupationMeasure_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    (occupationMeasure X ω).futureFrom t =
      Measure.sum (fun n : ℕ => (Measure.dirac (X n ω)).futureFrom t) := by
  ext B hB
  have hS : MeasurableSet ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) :=
    (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [(futureFrom_apply _ t hB).1, occupationMeasure, Measure.sum_apply _ hS,
    Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  rw [(futureFrom_apply _ t hB).1, Measure.dirac_apply' _ hS]

/-- The integral of a measurable nonnegative function against the occupation measure seen from `t`
is the sum over the visits after `t`. -/
private lemma lintegral_futureFrom_occupationMeasure {Ω : Type*} (X : ℕ → Ω → ℝ)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (t : ℝ) (ω : Ω) :
    ∫⁻ x : ℝ≥0, F (x : ℝ) ∂(occupationMeasure X ω).futureFrom t
      = ∑' n : ℕ, if t ≤ X n ω then F (X n ω - t) else 0 := by
  rw [futureFrom_occupationMeasure_eq_sum, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  have hFc : Measurable (fun x : ℝ≥0 => F (x : ℝ)) :=
    hF.comp (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable
  by_cases h : t ≤ X n ω
  · rw [ite_eq_left h, (futureFrom_dirac (X n ω) t).1 h, lintegral_dirac' _ hFc]
    congr 1
    exact Real.coe_toNNReal _ (sub_nonneg.mpr h)
  · rw [ite_eq_right h, (futureFrom_dirac (X n ω) t).2 (not_le.mp h)]
    simp

/-- The extension of a function on `[0, ∞)` by zero to `ℝ`. -/
private noncomputable def extendToReal (f : ℝ≥0 → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then f y.toNNReal else 0

private lemma extendToReal_of_nonneg {f : ℝ≥0 → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    extendToReal f y = f y.toNNReal := by
  simp [extendToReal, hy]

private lemma extendToReal_of_neg {f : ℝ≥0 → ℝ} {y : ℝ} (hy : y < 0) :
    extendToReal f y = 0 := by
  simp [extendToReal, not_le.mpr hy]

private lemma extendToReal_nonneg {f : ℝ≥0 → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (y : ℝ) :
    0 ≤ extendToReal f y := by
  rw [extendToReal]
  split_ifs with hy
  · exact hf_nn _
  · exact le_rfl

private lemma extendToReal_measurable {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Measurable (extendToReal f) := by
  have h1 : Measurable (fun y : ℝ => f y.toNNReal) :=
    hf.measurable.comp continuous_real_toNNReal.measurable
  exact Measurable.ite measurableSet_Ici h1 measurable_const

private lemma extendToReal_continuousAt_of_ne_zero {f : ℝ≥0 → ℝ} (hf : Continuous f) {y : ℝ}
    (hy : y ≠ 0) : ContinuousAt (extendToReal f) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : extendToReal f =ᶠ[𝓝 y] fun _ : ℝ => (0 : ℝ) :=
      (eventually_lt_nhds hlt).mono fun z hz => extendToReal_of_neg hz
    exact continuousAt_const.congr hev.symm
  · have hev : extendToReal f =ᶠ[𝓝 y] fun z : ℝ => f z.toNNReal :=
      (eventually_gt_nhds hgt).mono fun z hz => extendToReal_of_nonneg (le_of_lt hz)
    have hcont : ContinuousAt (fun z : ℝ => f z.toNNReal) y :=
      hf.continuousAt.comp continuous_real_toNNReal.continuousAt
    exact hcont.congr hev.symm

private lemma extendToReal_exists_bound_zero {f : ℝ≥0 → ℝ}
    (hf_supp : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : ℝ, R < y → extendToReal f y = 0 := by
  have hbdd : Bornology.IsBounded (tsupport f) := hf_supp.isCompact.isBounded
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)).1 hbdd
  refine ⟨max r 0, le_max_right _ _, fun y hy => ?_⟩
  have hypos : 0 ≤ y := le_trans (le_max_right r 0) (le_of_lt hy)
  have hnot : y.toNNReal ∉ tsupport f := by
    intro hmem
    have hle : y ≤ r := by
      have h := hr hmem
      rw [Metric.mem_closedBall, NNReal.dist_eq] at h
      simp only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal y hypos] at h
      simpa [abs_of_nonneg hypos] using h
    linarith [hle, le_max_left r 0]
  have hf0 : f y.toNNReal = 0 := by
    have hnot' : y.toNNReal ∉ Function.support f := fun h => hnot (subset_tsupport f h)
    simpa [Function.mem_support] using hnot'
  rw [extendToReal_of_nonneg hypos, hf0]

/-- The integral of a nonnegative continuous function against the occupation measure seen from `t`
equals the (extended) sum over the visits after `t`. -/
private lemma integral_occupationMeasure_futureFrom_eq_tsum {Ω : Type*} {X : ℕ → Ω → ℝ}
    (f : ℝ≥0 → ℝ) (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (t : ℝ) (ω : Ω) :
    ∫ x : ℝ≥0, f x ∂(occupationMeasure X ω).futureFrom t
      = (∑' n : ℕ, ENNReal.ofReal (extendToReal f (X n ω - t))).toReal := by
  have hf_aesm : AEStronglyMeasurable f ((occupationMeasure X ω).futureFrom t) :=
    hf_cont.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_aesm]
  congr 1
  let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (extendToReal f y)
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (extendToReal_measurable hf_cont)
  have hcongr : (∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂(occupationMeasure X ω).futureFrom t)
      = ∫⁻ x : ℝ≥0, F (x : ℝ) ∂(occupationMeasure X ω).futureFrom t := by
    refine lintegral_congr fun x => ?_
    change ENNReal.ofReal (f x) = ENNReal.ofReal (extendToReal f (x : ℝ))
    rw [extendToReal_of_nonneg x.coe_nonneg]
    congr 2
    exact Real.toNNReal_coe.symm
  rw [hcongr, lintegral_futureFrom_occupationMeasure X F hF t ω]
  refine tsum_congr fun n => ?_
  by_cases h : t ≤ X n ω
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, extendToReal_of_neg (by linarith : X n ω - t < 0), ENNReal.ofReal_zero]

/-- Subtracting the initial value from a walk based on `μ` and `ρ` gives a walk based on `μ` and
`δ₀`. -/
private lemma isRandomWalkFrom_sub_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ ρ : Measure ℝ}
    (hZ : IsRandomWalkFrom Z μ ρ P) :
    IsRandomWalkFrom (fun n ω => Z n ω - Z 0 ω) μ (Measure.dirac 0) P := by
  let W : ℕ → Ω → ℝ := fun n ω => Z n ω - Z 0 ω
  have hW : IsRandomWalk W P := by simpa [W] using hZ.isRandomWalk_sub
  have hlaw : HasLaw (W 1) μ P := by simpa [W] using hZ.hasLaw_step
  have hfrom := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := W) (P := P)).1 hW
  rwa [hlaw.map_eq] at hfrom

/-- For a walk `Z` based on `μ` and `ρ`, the pair `(Z 0, path ↦ Z n - Z 0)` has product law. -/
private lemma map_pair_sub_zero {Ω Ω₀ : Type*} {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {Wc : ℕ → Ω₀ → ℝ} {μ ρ : Measure ℝ}
    (hZ : IsRandomWalkFrom Z μ ρ P) (hWc : IsRandomWalkFrom Wc μ (Measure.dirac 0) P₀) :
    P.map (fun ω => (Z 0 ω, fun n => Z n ω - Z 0 ω))
      = ρ.prod (P₀.map (fun ω₀ n => Wc n ω₀)) := by
  let nodeRhoProbability : IsProbabilityMeasure ρ :=
    hZ.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let W : ℕ → Ω → ℝ := fun n ω => Z n ω - Z 0 ω
  have hWfrom : IsRandomWalkFrom W μ (Measure.dirac 0) P := isRandomWalkFrom_sub_zero hZ
  have hpath : IdentDistrib (fun ω n => W n ω) (fun ω₀ n => Wc n ω₀) P P₀ :=
    identDistrib_path_of_isRandomWalkFrom hWfrom hWc
  have hind : IndepFun (Z 0) (fun ω n => W n ω) P := by simpa [W] using hZ.indepFun
  have hZ0aem : AEMeasurable (Z 0) P := hZ.hasLaw_zero.aemeasurable
  have hWaem : AEMeasurable (fun ω n => W n ω) P :=
    aemeasurable_pi_iff.2 fun n => aemeasurable_of_isRandomWalkFrom hWfrom n
  have hprod := hind.map_prod_eq_prod_map_map hZ0aem hWaem
  rw [show (fun ω => (Z 0 ω, fun n => W n ω)) =
      (fun ω => (Z 0 ω, fun n => Z n ω - Z 0 ω)) from rfl,
    hprod, hZ.hasLaw_zero.map_eq, hpath.map_eq]

/-- For a bounded measurable function of a path, its expectation for a walk based on `μ` and `ρ`
is the iterated integral against `ρ` and a canonical walk based on `μ` and `δ₀`. -/
private lemma integral_path_eq_iterated {Ω Ω₀ : Type*} {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {Wc : ℕ → Ω₀ → ℝ} {μ ρ : Measure ℝ}
    (hZ : IsRandomWalkFrom Z μ ρ P) (hWc : IsRandomWalkFrom Wc μ (Measure.dirac 0) P₀)
    (Φ : (ℕ → ℝ) → ℝ) (hΦ : Measurable Φ) {C : ℝ} (hΦ_bdd : ∀ x, |Φ x| ≤ C) :
    ∫ ω, Φ (fun n => Z n ω) ∂P
      = ∫ a, ∫ ω₀, Φ (fun n => a + Wc n ω₀) ∂P₀ ∂ρ := by
  let nodeRhoProbability : IsProbabilityMeasure ρ :=
    hZ.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let Wcpath : Ω₀ → ℕ → ℝ := fun ω₀ n => Wc n ω₀
  let Ψ : ℝ × (ℕ → ℝ) → ℝ := fun p => Φ (fun n => p.1 + p.2 n)
  have hΨ : Measurable Ψ :=
    hΦ.comp (Measurable.of_eval fun n =>
      measurable_fst.add ((measurable_pi_apply n).comp measurable_snd))
  have hpair_meas : AEMeasurable (fun ω => (Z 0 ω, fun n => Z n ω - Z 0 ω)) P := by
    have hWfrom : IsRandomWalkFrom (fun n ω => Z n ω - Z 0 ω) μ (Measure.dirac 0) P :=
      isRandomWalkFrom_sub_zero hZ
    exact hZ.hasLaw_zero.aemeasurable.prodMk
      (aemeasurable_pi_iff.2 fun n => aemeasurable_of_isRandomWalkFrom hWfrom n)
  have hΨcomp : (fun ω => Φ (fun n => Z n ω)) =
      fun ω => Ψ (Z 0 ω, fun n => Z n ω - Z 0 ω) := by
    funext ω; simp [Ψ]
  rw [hΨcomp]
  have hprodlaw := map_pair_sub_zero hZ hWc
  have hΨ_bdd : ∀ p, |Ψ p| ≤ C := fun p => hΦ_bdd _
  have hΨ_meas : AEStronglyMeasurable Ψ
      (P.map (fun ω => (Z 0 ω, fun n => Z n ω - Z 0 ω))) :=
    hΨ.aestronglyMeasurable
  have h1 : ∫ ω, Ψ (Z 0 ω, fun n => Z n ω - Z 0 ω) ∂P
      = ∫ p, Ψ p ∂(P.map (fun ω => (Z 0 ω, fun n => Z n ω - Z 0 ω))) :=
    (integral_map hpair_meas hΨ_meas).symm
  rw [h1, hprodlaw]
  have hWc_meas : AEMeasurable Wcpath P₀ :=
    aemeasurable_pi_iff.2 fun n => aemeasurable_of_isRandomWalkFrom hWc n
  have hinteg : Integrable Ψ (ρ.prod (P₀.map Wcpath)) :=
    Integrable.mono' (integrable_const C) hΨ.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hΨ_bdd p)
  rw [integral_prod Ψ hinteg]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hinner_meas : AEStronglyMeasurable (fun path : ℕ → ℝ => Ψ (a, path)) (P₀.map Wcpath) :=
    (hΨ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact integral_map hWc_meas hinner_meas

/-- For a random walk `Z` based on `μ` and `ρ`, the expectation of `ψ` applied to the integral of
`f` against the occupation measure seen from `0` is the iterated integral against `ρ` and the
corresponding functional of a canonical walk based on `μ` and `δ₀`. -/
private lemma integral_comp_occupationMeasure_eq {Ω Ω₀ : Type*} {m : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω₀} {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {Z : ℕ → Ω → ℝ} {Wc : ℕ → Ω₀ → ℝ} {μ ρ : Measure ℝ}
    (hZ : IsRandomWalkFrom Z μ ρ P) (hWc : IsRandomWalkFrom Wc μ (Measure.dirac 0) P₀)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) {C : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ C) :
    ∫ ω, ψ (∫ x : ℝ≥0, f x ∂(occupationMeasure Z ω).futureFrom 0) ∂P
      = ∫ a, ∫ ω₀,
          ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (a + Wc n ω₀))).toReal) ∂P₀ ∂ρ := by
  let Ψpath : (ℕ → ℝ) → ℝ := fun x => (∑' n : ℕ, ENNReal.ofReal (extendToReal f (x n))).toReal
  have hΨpath : Measurable Ψpath := by
    have hterm : ∀ n : ℕ, Measurable
        (fun x : ℕ → ℝ => ENNReal.ofReal (extendToReal f (x n))) := fun n =>
      ENNReal.measurable_ofReal.comp ((extendToReal_measurable hf).comp (measurable_pi_apply n))
    exact ENNReal.measurable_toReal.comp (Measurable.tsum hterm)
  let Φ : (ℕ → ℝ) → ℝ := fun x => ψ (Ψpath x)
  have hΦ : Measurable Φ := hψ.measurable.comp hΨpath
  have hΦ_bdd : ∀ x, |Φ x| ≤ C := fun x => hψ_bdd _
  have hEq1 : (fun ω => ψ (∫ x : ℝ≥0, f x ∂(occupationMeasure Z ω).futureFrom 0))
      = fun ω => Φ (fun n => Z n ω) := by
    funext ω
    simp only [Φ, Ψpath]
    congr 1
    have h := integral_occupationMeasure_futureFrom_eq_tsum (X := Z) f hf hf_nn 0 ω
    simpa using h
  rw [hEq1]
  rw [integral_path_eq_iterated hZ hWc Φ hΦ hΦ_bdd]

/-- The equilibrium delay law has no atoms: it is a scaled measure with density with respect to
Lebesgue measure on `[0, ∞)`. -/
private lemma equilibriumDelay_singleton_eq_zero (μ : Measure ℝ) (a : ℝ) :
    μ.equilibriumDelay {a} = 0 := by
  unfold Measure.equilibriumDelay
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton a)]
  have hvol : (volume.restrict (Set.Ici (0 : ℝ))) {a} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (Real.volume_singleton (a := a))
  rw [lintegral_singleton, hvol, mul_zero, mul_zero]

local instance nodeEquilibriumDelayNullSingleton (μ : Measure ℝ) :
    NullSingletonClass μ.equilibriumDelay :=
  ⟨equilibriumDelay_singleton_eq_zero μ⟩

/-- A path whose occupation measure is locally finite visits a bounded set only finitely many
times. -/
private lemma finite_visits_of_isBoundedlyFinite {x : ℕ → ℝ}
    (hfin : (occupationMeasure (fun n (_ : Unit) => x n) ()).IsBoundedlyFinite)
    {I : Set ℝ} (hImeas : MeasurableSet I) (hIbdd : Bornology.IsBounded I) :
    {n : ℕ | x n ∈ I}.Finite := by
  classical
  have hlt : (occupationMeasure (fun n (_ : Unit) => x n) ()) I < ⊤ :=
    hfin.measure_lt_top_of_isBounded hIbdd
  have hsum : (occupationMeasure (fun n (_ : Unit) => x n) ()) I =
      ∑' n : ℕ, (if x n ∈ I then (1 : ℝ≥0∞) else 0) := by
    rw [occupationMeasure, Measure.sum_apply _ hImeas]
    refine tsum_congr fun n => ?_
    rw [Measure.dirac_apply' _ hImeas]
    by_cases h : x n ∈ I <;> simp [h]
  rw [hsum] at hlt
  have hSet := ENNReal.finite_const_le_of_tsum_ne_top (ne_of_lt hlt) (ε := 1) one_ne_zero
  convert hSet using 1
  ext n
  by_cases h : x n ∈ I <;> simp [h]

/-- For a path that visits bounded sets finitely often, the extended sum of `f` along the path
shifted by `b`, seen as a real number, is continuous in `b` at any point `a` where the shifted
path avoids `0`. -/
private lemma continuousAt_tsum_extendToReal (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : HasCompactSupport f) {x : ℕ → ℝ}
    (hfin : (occupationMeasure (fun n (_ : Unit) => x n) ()).IsBoundedlyFinite)
    {a : ℝ} (hne : ∀ n, a + x n ≠ 0) :
    ContinuousAt (fun b : ℝ =>
      (∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + x n))).toReal) a := by
  obtain ⟨R, _hRpos, hRzero⟩ := extendToReal_exists_bound_zero hf_supp
  let I : Set ℝ := Set.Icc (-(a + 1)) (R - a + 1)
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIbdd : Bornology.IsBounded I := Metric.isBounded_Icc _ _
  have hvis := finite_visits_of_isBoundedlyFinite hfin hImeas hIbdd
  let S : Finset ℕ := hvis.toFinset
  have hmemS : ∀ n : ℕ, n ∈ S ↔ x n ∈ I := fun n => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsum_cont : ContinuousAt (fun b : ℝ => ∑ n ∈ S, extendToReal f (b + x n)) a := by
    classical
    refine Finset.induction_on S ?_ ?_
    · simp only [Finset.sum_empty]
      exact continuousAt_const
    · intro n s hn ih
      have hterm : ContinuousAt (fun b : ℝ => extendToReal f (b + x n)) a := by
        have harg : ContinuousAt (fun b : ℝ => b + x n) a :=
          continuousAt_id.add (continuousAt_const (x := a) (y := x n))
        exact ContinuousAt.comp (f := fun b : ℝ => b + x n) (x := a)
          (g := extendToReal f) (extendToReal_continuousAt_of_ne_zero hf (hne n)) harg
      have hsum' : ContinuousAt
          (fun b : ℝ => extendToReal f (b + x n) + ∑ m ∈ s, extendToReal f (b + x m)) a :=
        hterm.add ih
      have heq : (fun b : ℝ => ∑ m ∈ insert n s, extendToReal f (b + x m)) =
          fun b : ℝ => extendToReal f (b + x n) + ∑ m ∈ s, extendToReal f (b + x m) := by
        funext b; rw [Finset.sum_insert hn]
      rw [heq]
      exact hsum'
  have hev : (fun b : ℝ =>
      (∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + x n))).toReal)
      =ᶠ[𝓝 a] fun b : ℝ => ∑ n ∈ S, extendToReal f (b + x n) := by
    have hnb : Set.Ioo (a - 1) (a + 1) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
    refine Filter.mem_of_superset hnb fun b hb => ?_
    have hb1 : a - 1 < b := hb.1
    have hb2 : b < a + 1 := hb.2
    change (∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + x n))).toReal =
      ∑ n ∈ S, extendToReal f (b + x n)
    have hzero_out : ∀ n, n ∉ S → extendToReal f (b + x n) = 0 := by
      intro n hn
      have hxnotI : x n ∉ I := fun hxI => hn ((hmemS n).mpr hxI)
      by_contra hne0
      have hnonneg : 0 ≤ b + x n := by
        by_contra hneg
        exact hne0 (extendToReal_of_neg (lt_of_not_ge hneg))
      have hleR : b + x n ≤ R := by
        by_contra hgt
        exact hne0 (hRzero (b + x n) (lt_of_not_ge hgt))
      exact hxnotI ⟨by linarith, by linarith⟩
    have htsum : (∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + x n)))
        = ∑ n ∈ S, ENNReal.ofReal (extendToReal f (b + x n)) := by
      refine tsum_eq_sum fun n hn => ?_
      rw [hzero_out n hn, ENNReal.ofReal_zero]
    rw [htsum, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      exact ENNReal.toReal_ofReal (extendToReal_nonneg hf_nn _)
    · intro n hn
      exact ENNReal.ofReal_ne_top
  exact hsum_cont.congr hev.symm

/-- For a canonical walk `Wc` that visits bounded sets finitely often almost surely, the function
`a ↦ ∫ ψ (∑' n, f (a + Wc n)) dP₀` is continuous at almost every `a` with respect to any measure
without atoms. -/
private lemma continuousAt_integral_shift_of_path_sum
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Wc : ℕ → Ω₀ → ℝ}
    (hWc_meas : ∀ n, Measurable (Wc n))
    (hWc_bf : ∀ᵐ ω₀ ∂P₀, (occupationMeasure Wc ω₀).IsBoundedlyFinite)
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : HasCompactSupport f)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) {C : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ C)
    (ν : Measure ℝ) [NullSingletonClass ν] :
    ∀ᵐ a ∂ν, ContinuousAt (fun b : ℝ => ∫ ω₀,
      ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + Wc n ω₀))).toReal) ∂P₀) a := by
  classical
  let F : ℝ → Ω₀ → ℝ := fun b ω₀ =>
    ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + Wc n ω₀))).toReal)
  let B : Set ℝ := {a | ∃ n : ℕ, 0 < (P₀.map (fun ω₀ => Wc n ω₀)) {(-a)}}
  have hB_count : B.Countable := by
    have hAn : ∀ n : ℕ, ({x : ℝ | 0 < (P₀.map (fun ω₀ => Wc n ω₀)) {x}}).Countable := by
      intro n
      exact Measure.countable_meas_pos_of_disjoint_iUnion
        (μ := P₀.map (fun ω₀ => Wc n ω₀)) (As := fun x : ℝ => {x})
        (fun x => measurableSet_singleton x) (fun x y hxy => Set.disjoint_singleton.mpr hxy)
    have hU : (⋃ n : ℕ, {x : ℝ | 0 < (P₀.map (fun ω₀ => Wc n ω₀)) {x}}).Countable :=
      Set.countable_iUnion hAn
    have hpre : B = (fun a : ℝ => -a) ⁻¹'
        (⋃ n : ℕ, {x : ℝ | 0 < (P₀.map (fun ω₀ => Wc n ω₀)) {x}}) := by
      ext a
      simp [B]
    rw [hpre]
    exact hU.preimage (fun x y hxy => neg_injective hxy)
  filter_upwards [hB_count.ae_notMem ν] with a ha
  have hmapzero : ∀ n : ℕ, (P₀.map (fun ω₀ => Wc n ω₀)) {(-a)} = 0 := by
    intro n
    have hnot : ¬ 0 < (P₀.map (fun ω₀ => Wc n ω₀)) {(-a)} := fun hpos => ha ⟨n, hpos⟩
    exact le_antisymm (le_of_not_gt hnot) bot_le
  have hE_atom : P₀ (⋃ n : ℕ, {ω₀ : Ω₀ | Wc n ω₀ = -a}) = 0 := by
    apply measure_iUnion_null
    intro n
    have hmeas : MeasurableSet ({(-a)} : Set ℝ) := measurableSet_singleton _
    have hpre : (fun ω₀ => Wc n ω₀) ⁻¹' {(-a)} = {ω₀ : Ω₀ | Wc n ω₀ = -a} :=
      Set.preimage_singleton _ _
    rw [← hpre, ← Measure.map_apply (hWc_meas n) hmeas]
    exact hmapzero n
  have hae_good : ∀ᵐ ω₀ ∂P₀,
      (occupationMeasure Wc ω₀).IsBoundedlyFinite ∧
        ω₀ ∉ ⋃ n : ℕ, {ω₀' : Ω₀ | Wc n ω₀' = -a} := by
    have hae_atom : ∀ᵐ ω₀ ∂P₀, ω₀ ∉ ⋃ n : ℕ, {ω₀' : Ω₀ | Wc n ω₀' = -a} := by
      rw [ae_iff]
      have hset : {ω₀ : Ω₀ | ¬ ω₀ ∉ ⋃ n : ℕ, {ω₀' : Ω₀ | Wc n ω₀' = -a}} =
          ⋃ n : ℕ, {ω₀' : Ω₀ | Wc n ω₀' = -a} := by
        ext ω₀; simp
      rw [hset]
      exact hE_atom
    filter_upwards [hWc_bf, hae_atom] with ω₀ hbf hnot
    exact ⟨hbf, hnot⟩
  have hF_meas : ∀ b : ℝ, Measurable (F b) := by
    intro b
    have hterm : ∀ n : ℕ, Measurable (fun ω₀ : Ω₀ =>
        ENNReal.ofReal (extendToReal f (b + Wc n ω₀))) := fun n =>
      ENNReal.measurable_ofReal.comp
        ((extendToReal_measurable hf).comp (measurable_const.add (hWc_meas n)))
    exact hψ.measurable.comp (ENNReal.measurable_toReal.comp (Measurable.tsum hterm))
  have hcont_ae : ∀ᵐ ω₀ ∂P₀, ContinuousAt (fun b : ℝ => F b ω₀) a := by
    filter_upwards [hae_good] with ω₀ hgood
    rcases hgood with ⟨hbf, hnot⟩
    have hne : ∀ n : ℕ, a + Wc n ω₀ ≠ 0 := by
      intro n heq
      have hmem : ω₀ ∈ ⋃ n : ℕ, {ω₀' : Ω₀ | Wc n ω₀' = -a} :=
        Set.mem_iUnion.mpr ⟨n, eq_neg_of_add_eq_zero_right heq⟩
      exact hnot hmem
    have hbf' : (occupationMeasure (fun n (_ : Unit) => Wc n ω₀) ()).IsBoundedlyFinite := by
      simpa [occupationMeasure] using hbf
    have htsum_cont := continuousAt_tsum_extendToReal f hf hf_nn hf_supp hbf' hne
    exact hψ.continuousAt.comp htsum_cont
  have hbdd : ∀ b ω₀, ‖F b ω₀‖ ≤ C := by
    intro b ω₀
    simpa only [F, Real.norm_eq_abs] using
      hψ_bdd ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (b + Wc n ω₀))).toReal)
  have hF_aesm : ∀ b : ℝ, AEStronglyMeasurable (F b) P₀ := fun b =>
    (hF_meas b).aestronglyMeasurable
  have hlim_int : Tendsto (fun b : ℝ => ∫ ω₀, F b ω₀ ∂P₀) (𝓝 a)
      (𝓝 (∫ ω₀, F a ω₀ ∂P₀)) :=
    tendsto_integral_filter_of_dominated_convergence (F := fun b : ℝ => F b) (f := F a)
      (bound := fun _ : Ω₀ => C) (l := 𝓝 a)
      (Eventually.of_forall hF_aesm)
      (Eventually.of_forall fun b => Eventually.of_forall fun ω₀ => hbdd b ω₀)
      (integrable_const C)
      hcont_ae
  change ContinuousAt (fun b : ℝ => ∫ ω₀, F b ω₀ ∂P₀) a
  exact hlim_int

/-- If random variables with uniformly bounded support converge in distribution, their
expectations converge. -/
private lemma integral_tendsto_of_tendstoInDistribution_of_bounded
    {ι Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {l : Filter ι} {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hTID : TendstoInDistribution X l Z P P') {C : ℝ}
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P i, |X i ω| ≤ C)
    (hZ_bdd : ∀ᵐ ω ∂P', |Z ω| ≤ C) :
    Tendsto (fun i => ∫ ω, X i ω ∂P i) l (𝓝 (∫ ω', Z ω' ∂P')) := by
  let C1 : ℝ := |C| + 1
  have hC1_nonneg : 0 ≤ C1 := by positivity
  have hC_lt : C < C1 := by
    have := le_abs_self C
    linarith
  let cl : ℝ → ℝ := fun y => max (-C1) (min C1 y)
  have hcl_cont : Continuous cl :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcl_bound : ∀ y : ℝ, ‖cl y‖ ≤ C1 := by
    intro y
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact max_le (by linarith) (min_le_left _ _)
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup cl hcl_cont C1 hcl_bound
  have hg_self : ∀ y : ℝ, |y| ≤ C → g y = y := by
    intro y hy
    have hy_ub : y ≤ C1 := by linarith [le_abs_self y]
    have hy_lb : -C1 ≤ y := by
      have h1 : -C ≤ |C| := by
        simpa using neg_le_abs C
      have h2 : -y ≤ |y| := by simpa using neg_le_abs y
      have h3 : |y| ≤ C := hy
      linarith
    have hgcl : g y = cl y := rfl
    rw [hgcl]
    dsimp [cl]
    rw [min_eq_right hy_ub, max_eq_right hy_lb]
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hTID.tendsto) g
  simp only [ProbabilityMeasure.coe_mk] at hconv
  have hgsm : AEStronglyMeasurable (g : ℝ → ℝ) (P'.map Z) :=
    g.continuous.measurable.aestronglyMeasurable
  have hlim_map : ∫ y, g y ∂(P'.map Z) = ∫ ω', g (Z ω') ∂P' :=
    integral_map hTID.aemeasurable_limit hgsm
  have hlim_bdd : ∫ ω', g (Z ω') ∂P' = ∫ ω', Z ω' ∂P' := by
    refine integral_congr_ae ?_
    filter_upwards [hZ_bdd] with ω' hω'
    exact hg_self (Z ω') hω'
  have hi_map (i : ι) : ∫ y, g y ∂((P i).map (X i)) = ∫ ω, g (X i ω) ∂P i :=
    integral_map (hTID.forall_aemeasurable i)
      (g.continuous.measurable.aestronglyMeasurable)
  have hi_bdd (i : ι) : ∫ ω, g (X i ω) ∂P i = ∫ ω, X i ω ∂P i := by
    refine integral_congr_ae ?_
    filter_upwards [hX_bdd i] with ω hω
    exact hg_self (X i ω) hω
  rw [hlim_map, hlim_bdd] at hconv
  simp_rw [hi_map, hi_bdd] at hconv
  exact hconv

/-- The Bochner integral of a continuous nonnegative function against a random measure is
almost everywhere measurable. -/
private lemma aemeasurable_integral_of_continuous_nonneg {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℝ≥0 → ℝ} (hf : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {ξ : Ω → Measure ℝ≥0} (hξ : AEMeasurable ξ P) :
    AEMeasurable (fun ω => ∫ x : ℝ≥0, f x ∂ξ ω) P := by
  have hF : Measurable (fun x : ℝ≥0 => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have hlin : AEMeasurable (fun ω => ∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂ξ ω) P :=
    (Measure.measurable_lintegral hF).comp_aemeasurable hξ
  have heq : (fun ω => ∫ x : ℝ≥0, f x ∂ξ ω) =
      fun ω => (∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂ξ ω).toReal := by
    funext ω
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
      hf.aestronglyMeasurable
  rw [heq]
  exact ENNReal.measurable_toReal.comp_aemeasurable hlin

/-- The function `a ↦ ∫ ψ (∑' n, f (a + Wc n)) dP₀` is measurable. -/
private lemma measurable_integral_shift_of_path_sum
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Wc : ℕ → Ω₀ → ℝ} (hWc_meas : ∀ n, Measurable (Wc n))
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Measurable (fun a : ℝ => ∫ ω₀,
      ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (a + Wc n ω₀))).toReal) ∂P₀) := by
  let F : ℝ → Ω₀ → ℝ := fun a ω₀ =>
    ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal f (a + Wc n ω₀))).toReal)
  have hF : Measurable (Function.uncurry F) := by
    have hterm : ∀ n : ℕ, Measurable (fun p : ℝ × Ω₀ =>
        ENNReal.ofReal (extendToReal f (p.1 + Wc n p.2))) := fun n =>
      ENNReal.measurable_ofReal.comp ((extendToReal_measurable hf).comp
        (measurable_fst.add ((hWc_meas n).comp measurable_snd)))
    have htsum : Measurable (fun p : ℝ × Ω₀ =>
        ∑' n : ℕ, ENNReal.ofReal (extendToReal f (p.1 + Wc n p.2))) :=
      Measurable.tsum hterm
    exact hψ.measurable.comp (ENNReal.measurable_toReal.comp htsum)
  have hstrong : StronglyMeasurable (Function.uncurry F) := hF.stronglyMeasurable
  exact (hstrong.integral_prod_right (ν := P₀)).measurable

/-- If the overshoots of `X` converge in distribution to `ν̃`, then integrals of a bounded
measurable function continuous `ν̃`-almost everywhere against the laws of the overshoots converge
to its integral against `ν̃`. -/
private lemma tendsto_integral_shift_overshoot {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hconvA : TendstoInDistribution (fun (t : ℝ) ω => overshoot (fun n => X n ω) t) atTop
      (fun x : ℝ => x) (fun _ => P) ν)
    (h : ℝ → ℝ) (hh_meas : Measurable h) {C : ℝ} (hh_bdd : ∀ a, |h a| ≤ C)
    (hh_cont : ∀ᵐ a ∂ν, ContinuousAt h a) :
    Tendsto (fun t : ℝ => ∫ a, h a ∂(P.map (fun ω => overshoot (fun n => X n ω) t))) atTop
      (𝓝 (∫ a, h a ∂ν)) := by
  classical
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx
  let Xseq : ℕ → Ω → ℝ := fun n ω => overshoot (fun k => X k ω) (x n)
  have hseq_conv : TendstoInDistribution Xseq atTop (fun a : ℝ => a) (fun _ => P) ν := by
    refine ⟨fun n => hconvA.forall_aemeasurable (x n), aemeasurable_id, ?_⟩
    have hcomp := hconvA.tendsto.comp hx
    change Tendsto (fun n : ℕ =>
      (P.map (fun ω => overshoot (fun k => X k ω) (x n))).toProbabilityMeasure)
      atTop (𝓝 ((Measure.map id ν).toProbabilityMeasure)) at hcomp
    simpa only [Xseq, Measure.toProbabilityMeasure, Measure.map_id, Measure.map_id'] using hcomp
  have hXseq_aem : ∀ n, AEMeasurable (Xseq n) P := fun n => hseq_conv.forall_aemeasurable n
  let Yseq : ℕ → Ω → ℝ := fun n => (hXseq_aem n).mk (Xseq n)
  have hYseq_meas : ∀ n, Measurable (Yseq n) := fun n => (hXseq_aem n).measurable_mk
  have hXY : ∀ n, Xseq n =ᵐ[P] Yseq n := fun n => (hXseq_aem n).ae_eq_mk
  have hseq_conv_meas : TendstoInDistribution Yseq atTop (fun a : ℝ => a) (fun _ => P) ν :=
    hseq_conv.congr hXY (EventuallyEq.refl _ _)
  have hTID_hY : TendstoInDistribution (fun n ω => h (Yseq n ω)) atTop (fun a => h a)
      (fun _ => P) ν :=
    Kallenberg.continuousMapping_ae Yseq (fun a : ℝ => a) hYseq_meas measurable_id
      h hh_meas hh_cont hseq_conv_meas
  have hY_eq_X : ∀ n, (fun ω => h (Yseq n ω)) =ᵐ[P] fun ω => h (Xseq n ω) := by
    intro n
    filter_upwards [hXY n] with ω hω
    rw [hω]
  have hTID_hX : TendstoInDistribution (fun n ω => h (Xseq n ω)) atTop (fun a => h a)
      (fun _ => P) ν :=
    hTID_hY.congr hY_eq_X (EventuallyEq.refl _ _)
  have hint_conv : Tendsto (fun n => ∫ ω, h (Xseq n ω) ∂P) atTop (𝓝 (∫ a, h a ∂ν)) :=
    integral_tendsto_of_tendstoInDistribution_of_bounded hTID_hX
      (C := C)
      (hX_bdd := fun n => Eventually.of_forall fun ω => hh_bdd (Xseq n ω))
      (hZ_bdd := Eventually.of_forall fun a => hh_bdd a)
  have hmap_int (n : ℕ) : ∫ ω, h (Xseq n ω) ∂P =
      ∫ a, h a ∂(P.map (fun ω => overshoot (fun k => X k ω) (x n))) := by
    exact (integral_map (hXseq_aem n) hh_meas.aestronglyMeasurable).symm
  change Tendsto (fun n => ∫ a, h a ∂(P.map (fun ω => overshoot (fun k => X k ω) (x n))))
    atTop (𝓝 (∫ a, h a ∂ν))
  simp_rw [← hmap_int]
  exact hint_conv

/-- [kallenberg2021], Theorem 12.21 (i), for a mean in `(0, ∞)`: seen from `t`, the occupation
measure of a non-arithmetic walk converges vaguely in distribution to the stationary one. The
overshoots converge in law by Lemma 12.22. -/
theorem tendstoVaguelyInDistribution_occupationMeasure (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → ℝ}
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P') :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' := by
  classical
  have hover := (tendstoInDistribution_overshoot hX hna hint hpos).2
  let nodeMuProbability : IsProbabilityMeasure μ :=
    hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  let nodeNuProbability : IsProbabilityMeasure ν :=
    hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  rcases hover with ⟨hNuTildeProb, hconvA⟩
  let nodeNuTildeProbability : IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay :=
    hNuTildeProb
  obtain ⟨Ω₀, m₀, P₀, Wc, hP₀, hWc_meas, hWc⟩ :=
    exists_isRandomWalkFrom (E := ℝ) μ (Measure.dirac 0)
  let nodeP₀Probability : IsProbabilityMeasure P₀ := hP₀
  have hX_mean : (∀ t : ℝ, ∀ᵐ ω ∂P, ∃ n, t ≤ X n ω) ∧ IsTransientWalk X P :=
    ⟨ae_exists_ge_of_isRandomWalkFrom_of_integral_pos hX hint hpos,
      isTransientWalk_of_ae_tendsto_atTop (ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hX hint hpos)⟩
  have hWc_mean : (∀ t : ℝ, ∀ᵐ ω ∂P₀, ∃ n, t ≤ Wc n ω) ∧ IsTransientWalk Wc P₀ :=
    ⟨ae_exists_ge_of_isRandomWalkFrom_of_integral_pos hWc hint hpos,
      isTransientWalk_of_ae_tendsto_atTop (ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hWc hint hpos)⟩
  have hWc_bf : ∀ᵐ ω₀ ∂P₀, (occupationMeasure Wc ω₀).IsBoundedlyFinite :=
    (Kallenberg.isTransientWalk_iff_ae_isBoundedlyFinite (X := Wc) (P := P₀)).1 hWc_mean.2
  intro ftest hft_cont hft_supp hft_nn
  let Ztfun : ℝ → Ω → ℝ := fun t ω =>
    ∫ x : ℝ≥0, ftest x ∂(occupationMeasure X ω).futureFrom t
  let Zinf : Ω' → ℝ := fun ω' =>
    ∫ x : ℝ≥0, ftest x ∂(occupationMeasure Y ω').futureFrom 0
  have hX_ae : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  have hY_ae : ∀ n, AEMeasurable (Y n) P' := aemeasurable_of_isRandomWalkFrom hY
  have hX_occ : AEMeasurable (occupationMeasure X) P := by
    have hpath : AEMeasurable (fun ω n => X n ω) P := aemeasurable_pi_iff.2 hX_ae
    have hcomp := measurable_path_occupationMeasure.comp_aemeasurable hpath
    exact hcomp
  have hY_occ : AEMeasurable (occupationMeasure Y) P' := by
    have hpath : AEMeasurable (fun ω' n => Y n ω') P' := aemeasurable_pi_iff.2 hY_ae
    have hcomp := measurable_path_occupationMeasure.comp_aemeasurable hpath
    exact hcomp
  have hZt_aem : ∀ t : ℝ, AEMeasurable (Ztfun t) P := by
    intro t
    have hξ : AEMeasurable (fun ω => (occupationMeasure X ω).futureFrom t) P :=
      (measurable_futureFrom t).comp_aemeasurable hX_occ
    exact aemeasurable_integral_of_continuous_nonneg hft_cont hft_nn hξ
  have hZinf_aem : AEMeasurable Zinf P' := by
    have hξ : AEMeasurable (fun ω' => (occupationMeasure Y ω').futureFrom 0) P' :=
      (measurable_futureFrom 0).comp_aemeasurable hY_occ
    exact aemeasurable_integral_of_continuous_nonneg hft_cont hft_nn hξ
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℝ) hZt_aem hZinf_aem]
  intro φ
  let ψ : ℝ → ℝ := fun y => φ y
  have hψ_cont : Continuous ψ := φ.continuous
  have hψ_bdd : ∀ y, |ψ y| ≤ ‖φ‖ := fun y => by
    simpa [ψ, Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm φ y
  let h : ℝ → ℝ := fun a => ∫ ω₀, ψ ((∑' n : ℕ,
    ENNReal.ofReal (extendToReal ftest (a + Wc n ω₀))).toReal) ∂P₀
  have hh_meas : Measurable h :=
    measurable_integral_shift_of_path_sum hWc_meas ftest hft_cont ψ hψ_cont
  have hh_bdd : ∀ a, |h a| ≤ ‖φ‖ := by
    intro a
    have hbound : ∀ᵐ ω₀ ∂P₀,
        ‖ψ ((∑' n : ℕ, ENNReal.ofReal (extendToReal ftest (a + Wc n ω₀))).toReal)‖ ≤ ‖φ‖ :=
      Eventually.of_forall fun ω₀ => by
        simpa [Real.norm_eq_abs] using hψ_bdd _
    have hnorm := norm_integral_le_of_norm_le_const (μ := P₀)
      (f := fun ω₀ => ψ ((∑' n : ℕ,
        ENNReal.ofReal (extendToReal ftest (a + Wc n ω₀))).toReal)) (C := ‖φ‖) hbound
    rw [Real.norm_eq_abs] at hnorm
    simpa [h, Measure.real, probReal_univ] using hnorm
  have hh_cont : ∀ᵐ a ∂μ.ladderHeightLaw.equilibriumDelay, ContinuousAt h a := by
    have hc := continuousAt_integral_shift_of_path_sum hWc_meas hWc_bf
      ftest hft_cont hft_nn hft_supp ψ hψ_cont hψ_bdd
      (ν := μ.ladderHeightLaw.equilibriumDelay)
    simpa [h] using hc
  have hconv_h : Tendsto (fun t : ℝ =>
      ∫ a, h a ∂(P.map (fun ω => overshoot (fun n => X n ω) t))) atTop
      (𝓝 (∫ a, h a ∂μ.ladderHeightLaw.equilibriumDelay)) :=
    tendsto_integral_shift_overshoot (ν := μ.ladderHeightLaw.equilibriumDelay)
      hconvA h hh_meas hh_bdd hh_cont
  have hX_int_eq : ∀ t : ℝ,
      ∫ ω, φ (Ztfun t ω) ∂P =
        ∫ a, h a ∂(P.map (fun ω => overshoot (fun n => X n ω) t)) := by
    intro t
    let Zt : ℕ → Ω → ℝ := fun n ω => X (sInf {k | t ≤ X k ω} + n) ω - t
    let At : Ω → ℝ := fun ω => overshoot (fun n => X n ω) t
    have hZt : IsRandomWalkFrom Zt μ (P.map At) P :=
      isRandomWalkFrom_overshoot hX (hX_mean.1 t)
    have hEq_fut : ∀ᵐ ω ∂P,
        ∫ x : ℝ≥0, ftest x ∂(occupationMeasure X ω).futureFrom t =
        ∫ x : ℝ≥0, ftest x ∂(occupationMeasure Zt ω).futureFrom 0 := by
      filter_upwards [hX_mean.1 t] with ω hω
      have hfuture := futureFrom_occupationMeasure_eq (X := X) (ω := ω) (t := t) hω
      have hint_eq := congrArg (fun ν : Measure ℝ≥0 => ∫ x : ℝ≥0, ftest x ∂ν) hfuture
      simpa [Zt] using hint_eq
    have h1 : ∫ ω, φ (Ztfun t ω) ∂P =
        ∫ ω, φ (∫ x : ℝ≥0, ftest x ∂(occupationMeasure Zt ω).futureFrom 0) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hEq_fut] with ω hω
      rw [show Ztfun t ω = ∫ x : ℝ≥0, ftest x ∂(occupationMeasure X ω).futureFrom t from rfl]
      rw [hω]
    rw [h1]
    have h2 := integral_comp_occupationMeasure_eq (Z := Zt) (Wc := Wc)
      (hZ := hZt) (hWc := hWc) (f := ftest) (hf := hft_cont) (hf_nn := hft_nn)
      (ψ := ψ) (hψ := hψ_cont) (C := ‖φ‖) (hψ_bdd := hψ_bdd)
    simpa [h, At, Ztfun, ψ] using h2
  have hY_eq : ∫ ω', φ (Zinf ω') ∂P' =
      ∫ a, h a ∂μ.ladderHeightLaw.equilibriumDelay := by
    have h2 := integral_comp_occupationMeasure_eq (Z := Y) (Wc := Wc)
      (hZ := hY) (hWc := hWc) (f := ftest) (hf := hft_cont) (hf_nn := hft_nn)
      (ψ := ψ) (hψ := hψ_cont) (C := ‖φ‖) (hψ_bdd := hψ_bdd)
    simpa [h, Zinf, ψ] using h2
  have hfun_eq : (fun t : ℝ => ∫ ω, φ (Ztfun t ω) ∂P) =
      fun t => ∫ a, h a ∂(P.map (fun ω => overshoot (fun n => X n ω) t)) :=
    funext hX_int_eq
  rw [hfun_eq, hY_eq]
  exact hconv_h

end RenewalTheorem

end Kallenberg.Internal.Renewal
