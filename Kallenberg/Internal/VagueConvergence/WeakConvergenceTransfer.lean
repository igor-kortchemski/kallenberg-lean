/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.VagueTightness
public import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
public import Kallenberg.Internal.VagueConvergence.WeakTightness
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: from the vague to the weak convergence in distribution

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.RandomMeasureConvergence`.

The convergence of the total masses bounds the expected truncated mass far from a point, by an
inequality between Laplace transforms (`exists_eventually_integral_one_sub_expNeg_lt`). This bound
gives the weak tightness (`isWeaklyTight_of_isVaguelyTight`), and the vague limit identifies the
weak limits (`tendstoInLawWeak_of_isWeaklyTight`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Versions in the space of the finite measures -/

section Version

private lemma mass_finiteVersion {S : Type*} [MeasurableSpace S] {μ : Measure S} (h : IsFiniteMeasure μ) :
    (μ.finiteVersion.mass : ℝ≥0∞) = μ Set.univ := by
  rw [FiniteMeasure.ennreal_mass, coe_finiteVersion_of_isFiniteMeasure h]

/-- Two laws on the space of the finite measures are equal if their images in `𝓜_S` are equal. -/
theorem eq_of_map_boundedlyFiniteOfFinite_eq {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {Q R : Measure (FiniteMeasure S)} (h : Q.map boundedlyFiniteOfFinite = R.map boundedlyFiniteOfFinite) : Q = R := by
  have hmeas : MeasurableEmbedding (fun μ : FiniteMeasure S ↦ (μ : Measure S)) :=
    MeasurableEmbedding.subtype_coe (FiniteMeasure.measurableSet_isFiniteMeasure (Ω := S))
  refine hmeas.map_injective ?_
  have hcomp : ∀ T : Measure (FiniteMeasure S), T.map (fun μ : FiniteMeasure S ↦ (μ : Measure S)) =
      (T.map boundedlyFiniteOfFinite).map (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) := fun T ↦
    (Measure.map_map BoundedlyFiniteMeasure.measurableEmbedding_val.measurable measurable_boundedlyFiniteOfFinite).symm
  change Q.map (fun μ : FiniteMeasure S ↦ (μ : Measure S)) = R.map (fun μ : FiniteMeasure S ↦ (μ : Measure S))
  rw [hcomp, hcomp, h]

end Version

/-! ### Mass far from a point -/

section Tail

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The mass outside a ball is at most the integral of `1 - χ`, where `χ` is the radial cutoff. -/
private lemma measure_compl_ball_le (x₀ : S) (k : ℕ) (μ : Measure S) :
    μ (Metric.ball x₀ (k + 1))ᶜ ≤ ∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂μ := by
  rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet.compl]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s ∈ (Metric.ball x₀ ((k : ℝ) + 1))ᶜ
  · rw [Set.indicator_of_mem hs, radialCutoff_eq_zero hs]
    simp
  · rw [Set.indicator_of_notMem hs]
    exact zero_le

private lemma lintegral_radialCutoff_add (x₀ : S) (k : ℕ) (μ : Measure S) :
    ∫⁻ s, radialCutoff x₀ k s ∂μ + ∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂μ = μ Set.univ := by
  rw [← lintegral_add_left (continuous_radialCutoff x₀ k).measurable.coe_nnreal_ennreal, ← lintegral_one]
  refine lintegral_congr fun s ↦ ?_
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (radialCutoff_le_one x₀ k s), ENNReal.coe_one]

private lemma tendsto_lintegral_radialCutoff (x₀ : S) (μ : Measure S) :
    Tendsto (fun k ↦ ∫⁻ s, radialCutoff x₀ k s ∂μ) atTop (𝓝 (μ Set.univ)) := by
  have hmono : ∀ s, Monotone fun k ↦ (radialCutoff x₀ k s : ℝ≥0∞) := fun s _ _ h ↦
    ENNReal.coe_le_coe.2 (monotone_radialCutoff x₀ h s)
  rw [← lintegral_one]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun k ↦ (continuous_radialCutoff x₀ k).measurable.coe_nnreal_ennreal.aemeasurable) (Eventually.of_forall hmono)
    (Eventually.of_forall fun s ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (dist s x₀)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hs : s ∈ Metric.closedBall x₀ (k : ℝ) := hN.trans (by exact_mod_cast hk)
  rw [radialCutoff_eq_one hs, ENNReal.coe_one]

end Tail

/-! ### From the convergence of the masses to the bound of the mass far from a point -/

section Mass

/-- The inequality `1 - e^{-y} ≤ R (e^{-x} - e^{-(x + y)}) + max (1 - R e^{-(x + y)}) 0` for
`R ≥ 0`. -/
private lemma one_sub_expNeg_le {R : ℝ} (hR : 0 ≤ R) (x y : ℝ≥0∞) :
    1 - ENNReal.expNeg y ≤ R * (ENNReal.expNeg x - ENNReal.expNeg (x + y)) + max (1 - R * ENNReal.expNeg (x + y)) 0 := by
  rw [Kallenberg.Internal.PointProcesses.expNeg_add]
  have hx0 := Kallenberg.Internal.PointProcesses.expNeg_nonneg x
  have hy0 := Kallenberg.Internal.PointProcesses.expNeg_nonneg y
  have hy1 := Kallenberg.Internal.PointProcesses.expNeg_le_one y
  set a := ENNReal.expNeg x
  set b := ENNReal.expNeg y
  have h1 : (1 - b) * (1 - R * (a * b)) ≤ max (1 - R * (a * b)) 0 :=
    calc (1 - b) * (1 - R * (a * b)) ≤ (1 - b) * max (1 - R * (a * b)) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      _ ≤ 1 * max (1 - R * (a * b)) 0 := mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
      _ = _ := one_mul _
  have h2 : 0 ≤ R * a * (1 - b) * (1 - b) := by
    have := sub_nonneg.2 hy1
    positivity
  nlinarith

/-- The function `max (1 - R e^{-x}) 0` on `[0, ∞]`, as a bounded continuous function. -/
private noncomputable def massExcess (R : ℝ) (hR : 0 ≤ R) : ℝ≥0∞ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (1 - R * ENNReal.expNeg x) 0,
      (continuous_const.sub (continuous_const.mul Kallenberg.Internal.PointProcesses.continuous_expNeg)).max continuous_const⟩ 1 fun x y ↦ by
    have h : ∀ z, 0 ≤ max (1 - R * ENNReal.expNeg z) 0 ∧ max (1 - R * ENNReal.expNeg z) 0 ≤ 1 := fun z ↦
      ⟨le_max_right _ _, max_le (by linarith [mul_nonneg hR (Kallenberg.Internal.PointProcesses.expNeg_nonneg z)]) zero_le_one⟩
    change |max (1 - R * ENNReal.expNeg x) 0 - max (1 - R * ENNReal.expNeg y) 0| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(h x).1, (h x).2, (h y).1, (h y).2]

private lemma massExcess_apply {R : ℝ} (hR : 0 ≤ R) (x : ℝ≥0∞) : massExcess R hR x = max (1 - R * ENNReal.expNeg x) 0 := rfl

private lemma integrable_massExcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {R : ℝ} (hR : 0 ≤ R) : Integrable (fun ω ↦ massExcess R hR (X ω)) P :=
  Integrable.of_bound ((massExcess R hR).continuous.measurable.comp hX).aestronglyMeasurable ‖massExcess R hR‖
    (Eventually.of_forall fun _ ↦ (massExcess R hR).norm_coe_le_norm _)

private lemma tendsto_integral_expNeg_of_ae_tendsto {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k)) (h : ∀ ω, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun k ↦ ∫ ω, ENNReal.expNeg (X k ω) ∂P) atTop (𝓝 (∫ ω, ENNReal.expNeg (Y ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (hX k)).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ (Kallenberg.Internal.PointProcesses.continuous_expNeg.tendsto _).comp (h ω))
  rw [Real.norm_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
  exact Kallenberg.Internal.PointProcesses.expNeg_le_one _

private lemma tendsto_integral_massExcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (hfin : ∀ᵐ ω ∂P, Y ω ≠ ∞) :
    Tendsto (fun k : ℕ ↦ ∫ ω, massExcess k k.cast_nonneg (Y ω) ∂P) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ ∫ ω, massExcess k k.cast_nonneg (Y ω) ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ ((massExcess k k.cast_nonneg).continuous.measurable.comp hY).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun ω ↦ ?_) (hfin.mono fun ω hω ↦ ?_)
    · rw [massExcess_apply, Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [mul_nonneg (k.cast_nonneg (α := ℝ)) (Kallenberg.Internal.PointProcesses.expNeg_nonneg (Y ω))]) zero_le_one
    · have hpos := (Kallenberg.Internal.PointProcesses.expNeg_pos_iff _).2 hω
      obtain ⟨N, hN⟩ := exists_nat_ge (ENNReal.expNeg (Y ω))⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have h1 : (ENNReal.expNeg (Y ω))⁻¹ ≤ k := hN.trans (by exact_mod_cast hk)
      have h2 : 1 ≤ (k : ℝ) * ENNReal.expNeg (Y ω) := (inv_le_iff_one_le_mul₀ hpos).1 h1
      rw [massExcess_apply, max_eq_right (by linarith)]
  simpa using h

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- If `ξ_n → ζ` in law for the vague topology and the total masses converge in law to the finite
total mass of `ζ`, then the mass of `ξ_n` far from a point `x₀` is small for all large `n`, in the
sense of the variables `1 - e^{-ξ_n (1 - χ)}`, where `χ` is a radial cutoff. The space need not be
separable or complete. -/
theorem exists_eventually_integral_one_sub_expNeg_lt (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω)) (h : TendstoInLawVague ξ atTop ζ P P')
    (hmass : TendstoInLaw (fun n ω ↦ ξ n ω Set.univ) atTop (fun ω ↦ ζ ω Set.univ) P P') (x₀ : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∫ ω, (1 - ENNReal.expNeg (∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω)) ∂P n < ε := by
  have hmζ : Measurable fun ω ↦ ζ ω Set.univ := (Measure.measurable_coe MeasurableSet.univ).comp hζ.measurable
  have hmξ : ∀ n, Measurable fun ω ↦ ξ n ω Set.univ := fun n ↦ (Measure.measurable_coe MeasurableSet.univ).comp (hξ n).measurable
  have hχ : ∀ k, Continuous (radialCutoff x₀ k) := continuous_radialCutoff x₀
  obtain ⟨R, hR⟩ := ((tendsto_integral_massExcess hmζ (hζb.mono fun ω _ ↦ measure_ne_top _ _)).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hlim : Tendsto (fun k ↦ (R : ℝ) * (∫ ω, ENNReal.expNeg (∫⁻ s, radialCutoff x₀ k s ∂ζ ω) ∂P' -
      ∫ ω, ENNReal.expNeg (ζ ω Set.univ) ∂P')) atTop (𝓝 0) := by
    have h1 := tendsto_integral_expNeg_of_ae_tendsto (P := P') (fun k ↦ measurable_lintegral_of_isRandomMeasure hζ (hχ k))
      fun ω ↦ tendsto_lintegral_radialCutoff x₀ (ζ ω)
    simpa using (h1.sub_const (∫ ω, ENNReal.expNeg (ζ ω Set.univ) ∂P')).const_mul (R : ℝ)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  have hn : Tendsto (fun n ↦ (R : ℝ) * (∫ ω, ENNReal.expNeg (∫⁻ s, radialCutoff x₀ k s ∂ξ n ω) ∂P n -
      ∫ ω, ENNReal.expNeg (ξ n ω Set.univ) ∂P n) + ∫ ω, massExcess R R.cast_nonneg (ξ n ω Set.univ) ∂P n) atTop
      (𝓝 ((R : ℝ) * (∫ ω, ENNReal.expNeg (∫⁻ s, radialCutoff x₀ k s ∂ζ ω) ∂P' - ∫ ω, ENNReal.expNeg (ζ ω Set.univ) ∂P') +
        ∫ ω, massExcess R R.cast_nonneg (ζ ω Set.univ) ∂P')) :=
    (((tendsto_integral_expNeg_of_tendstoInLaw
      (tendstoInLaw_lintegral_of_tendstoInLawVague hξ hζ h (isVagueTestFunction_radialCutoff x₀ k))).sub
        (tendsto_integral_expNeg_of_tendstoInLaw hmass)).const_mul _).add (hmass _)
  refine ⟨k, (hn.eventually (gt_mem_nhds (by linarith))).mono fun n hlt ↦ lt_of_le_of_lt ?_ hlt⟩
  have hi1 := integrable_expNeg_comp (P := P n) (measurable_lintegral_of_isRandomMeasure (hξ n) (hχ k))
  have hi2 := integrable_expNeg_comp (P := P n) (hmξ n)
  have hY : Measurable fun ω ↦ ∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω :=
    measurable_lintegral_of_isRandomMeasure (hξ n) (continuous_const.sub (hχ k))
  have hi3 := integrable_expNeg_comp (P := P n) hY
  have hi4 := integrable_massExcess (P := P n) (hmξ n) (R.cast_nonneg (α := ℝ))
  have hi5 : Integrable (fun ω ↦ (R : ℝ) * (ENNReal.expNeg (∫⁻ s, radialCutoff x₀ k s ∂ξ n ω) - ENNReal.expNeg (ξ n ω Set.univ)))
      (P n) := (hi1.sub hi2).const_mul _
  rw [← integral_sub hi1 hi2, ← integral_const_mul, ← integral_add hi5 hi4]
  refine integral_mono ((integrable_const _).sub hi3) (hi5.add hi4) fun ω ↦ ?_
  have key := one_sub_expNeg_le (R.cast_nonneg (α := ℝ)) (∫⁻ s, radialCutoff x₀ k s ∂ξ n ω)
    (∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω)
  rw [lintegral_radialCutoff_add] at key
  exact key

/-- If `ξ_n → ζ` in law for the vague topology and the total masses converge in law to the finite
total mass of `ζ`, then `inf_B limsup_n E (ξ_n Bᶜ ∧ 1) = 0`, where `B` runs through the bounded
measurable sets. The space need not be separable or complete. -/
theorem iInf_limsup_lintegral_min_compl_eq_zero (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω)) (h : TendstoInLawVague ξ atTop ζ P P')
    (hmass : TendstoInLaw (fun n ω ↦ ξ n ω Set.univ) atTop (fun ω ↦ ζ ω Set.univ) P P') :
    ⨅ (B : Set S) (_ : MeasurableSet B) (_ : Bornology.IsBounded B),
      limsup (fun n ↦ ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n) atTop = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · refine iInf_le_of_le ∅ (iInf_le_of_le MeasurableSet.empty (iInf_le_of_le Bornology.isBounded_empty ?_))
    have h0 : ∀ (μ : Measure S) (B : Set S), μ B = 0 := fun μ B ↦ Measure.apply_eq_zero_of_isEmpty _ _
    simp [h0]
  obtain ⟨k, hk⟩ := exists_eventually_integral_one_sub_expNeg_lt hξ hζ hζb h hmass x₀ (half_pos (NNReal.coe_pos.2 hε))
  refine iInf_le_of_le (Metric.ball x₀ (k + 1)) (iInf_le_of_le Metric.isOpen_ball.measurableSet
    (iInf_le_of_le Metric.isBounded_ball (limsup_le_of_le (by isBoundedDefault) (hk.mono fun n hn ↦ ?_))))
  have hY : Measurable fun ω ↦ ∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω :=
    measurable_lintegral_of_isRandomMeasure (hξ n) (continuous_const.sub (continuous_radialCutoff x₀ k))
  calc ∫⁻ ω, min (ξ n ω (Metric.ball x₀ (k + 1))ᶜ) 1 ∂P n
      ≤ ∫⁻ ω, 2 * ENNReal.oneSubExpNeg (∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω) ∂P n :=
        lintegral_mono fun ω ↦ (min_le_min (measure_compl_ball_le x₀ k _) le_rfl).trans
          (Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg _)
    _ = 2 * ENNReal.ofReal (∫ ω, (1 - ENNReal.expNeg (∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω)) ∂P n) := by
        have hm : Measurable fun ω ↦ ENNReal.oneSubExpNeg (∫⁻ s, (1 - radialCutoff x₀ k s : ℝ≥0) ∂ξ n ω) :=
          Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hY
        rw [lintegral_const_mul _ hm, lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral hY,
          integral_sub (integrable_const _) (integrable_expNeg_comp hY)]
        simp
    _ ≤ 2 * ENNReal.ofReal (ε / 2) := by gcongr
    _ = ε := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num), ENNReal.ofReal_coe_nnreal]

end Mass

/-! ### Weak tightness and weak convergence -/

section Weak

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*}
  {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

omit [SecondCountableTopology S] in
/-- For almost surely bounded random measures `ξ_n` with `inf_B limsup_n E (ξ_n Bᶜ ∧ 1) = 0`, the
smallness is uniform in `n`: for every `ε > 0`, there is a bounded measurable set `B` with
`E (ξ_n Bᶜ ∧ 1) ≤ ε` for all `n`. The space need not be separable or complete. -/
theorem exists_isBounded_forall_lintegral_min_compl_le (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω))
    (h : ⨅ (B : Set S) (_ : MeasurableSet B) (_ : Bornology.IsBounded B),
      limsup (fun n ↦ ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n) atTop = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set S, MeasurableSet B ∧ Bornology.IsBounded B ∧ ∀ n, ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n ≤ ε := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have h0 : ∀ (μ : Measure S) (B : Set S), μ B = 0 := fun μ B ↦ Measure.apply_eq_zero_of_isEmpty _ _
    exact ⟨∅, MeasurableSet.empty, Bornology.isBounded_empty, fun n ↦ by simp [h0]⟩
  rw [← h] at hε
  obtain ⟨B, hB⟩ := iInf_lt_iff.1 hε
  obtain ⟨-, hB⟩ := iInf_lt_iff.1 hB
  obtain ⟨hb, hB⟩ := iInf_lt_iff.1 hB
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hB)
  have hmeasB : ∀ k : ℕ, MeasurableSet (Metric.closedBall x₀ (k : ℝ))ᶜ := fun k ↦ Metric.isClosed_closedBall.measurableSet.compl
  have hlim : ∀ n, Tendsto (fun k : ℕ ↦ ∫⁻ ω, min (ξ n ω (Metric.closedBall x₀ (k : ℝ))ᶜ) 1 ∂P n) atTop (𝓝 0) := by
    intro n
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := P n)
      (F := fun (k : ℕ) ω ↦ min (ξ n ω (Metric.closedBall x₀ (k : ℝ))ᶜ) 1) (f := fun _ ↦ 0) (fun _ ↦ 1)
      (fun k ↦ ((Measure.measurable_coe (hmeasB k)).comp (hξ n).measurable).min measurable_const)
      (fun k ↦ Eventually.of_forall fun ω ↦ min_le_right _ _) (by simp) ((hξb n).mono fun ω hω ↦ ?_)
    · simpa using h1
    have hanti : Antitone fun k : ℕ ↦ (Metric.closedBall x₀ (k : ℝ))ᶜ := fun i j hij ↦
      Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
    have h2 := tendsto_measure_iInter_atTop (μ := ξ n ω) (fun k ↦ (hmeasB k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [← Set.compl_iUnion, Metric.iUnion_closedBall_nat, Set.compl_univ, measure_empty] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) fun _ ↦ min_le_left _ _
  rw [h] at hε
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨k, hk, hkN⟩ := (((Finset.eventually_all (Finset.range n₀)).2 fun n _ ↦
    (hlim n).eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
  refine ⟨Metric.closedBall x₀ (k : ℝ), Metric.isClosed_closedBall.measurableSet, Metric.isBounded_closedBall, fun n ↦ ?_⟩
  by_cases hn : n < n₀
  · exact (hk n (Finset.mem_range.2 hn)).le
  · have hsub : B ⊆ Metric.closedBall x₀ (k : ℝ) :=
      hR.trans (Metric.closedBall_subset_closedBall (hN.trans (by exact_mod_cast hkN)))
    exact (lintegral_mono fun ω ↦ min_le_min (measure_mono (Set.compl_subset_compl.2 hsub)) le_rfl).trans (hn₀ n (not_lt.1 hn)).le

/-- A vaguely tight sequence of almost surely bounded random measures, with uniformly small
truncated mass outside bounded sets, is weakly tight. -/
theorem isWeaklyTight_of_isVaguelyTight [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω)) (ht : IsVaguelyTight ξ P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : Set S, MeasurableSet B ∧ Bornology.IsBounded B ∧ ∀ n, ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n ≤ ε) :
    IsWeaklyTight ξ P := by
  obtain ⟨h1, h2⟩ := (isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ).1 ht
  refine (isWeaklyTight_iff_tendsto_measure_univ_and_iInf_lintegral hξ hξb).2 ⟨ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨B, hB, hb, hBε⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h1 B hB hb) (ε / 2) (ENNReal.half_pos hε.ne'))
    filter_upwards [eventually_ge_atTop (r₀ + 1)] with r hr
    refine iSup_le fun n ↦ ?_
    have hP : P n {ω | 1 < ξ n ω Bᶜ} ≤ ε / 2 :=
      measure_lt_le_of_lintegral_min_one_le ((Measure.measurable_coe hB.compl).comp (hξ n).measurable).aemeasurable one_ne_zero
        le_rfl (by rw [one_mul]; exact hBε n)
    have hsub : {ω | (r : ℝ≥0∞) < ξ n ω Set.univ} ⊆ {ω | (r₀ : ℝ≥0∞) < ξ n ω B} ∪ {ω | 1 < ξ n ω Bᶜ} := by
      intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      have hle : ξ n ω Set.univ ≤ r := by
        rw [← measure_add_measure_compl hB]
        refine (add_le_add (not_lt.1 hcon.1) (not_lt.1 hcon.2)).trans ?_
        exact_mod_cast hr
      exact absurd hω (not_lt.2 hle)
    calc P n {ω | (r : ℝ≥0∞) < ξ n ω Set.univ} ≤ P n {ω | (r₀ : ℝ≥0∞) < ξ n ω B} + P n {ω | 1 < ξ n ω Bᶜ} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ε / 2 + ε / 2 := add_le_add ((le_iSup (fun n ↦ P n {ω | (r₀ : ℝ≥0∞) < ξ n ω B}) n).trans (hr₀ r₀ le_rfl)) hP
      _ = ε := ENNReal.add_halves ε
  · refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨B, hB, hb, hBε⟩ := h (ε / 2) hε2
    rw [← h2 B hB hb] at hε2
    obtain ⟨K, hK'⟩ := iInf_lt_iff.1 hε2
    obtain ⟨hK, hKε⟩ := iInf_lt_iff.1 hK'
    refine iInf₂_le_of_le K hK (iSup_le fun n ↦ ?_)
    have hpt : ∀ ω, min (ξ n ω Kᶜ) 1 ≤ min (ξ n ω Bᶜ) 1 + min (ξ n ω (B \ K)) 1 := by
      intro ω
      have hle : ξ n ω Kᶜ ≤ ξ n ω Bᶜ + ξ n ω (B \ K) := by
        refine (measure_mono fun s hs ↦ ?_).trans (measure_union_le _ _)
        by_cases hsB : s ∈ B
        · exact Or.inr ⟨hsB, hs⟩
        · exact Or.inl hsB
      rcases le_total (ξ n ω Bᶜ) 1 with h3 | h3
      · rcases le_total (ξ n ω (B \ K)) 1 with h4 | h4
        · rw [min_eq_left h3, min_eq_left h4]
          exact (min_le_left _ _).trans hle
        · rw [min_eq_right h4]
          exact (min_le_right _ _).trans le_add_self
      · rw [min_eq_right h3]
        exact (min_le_right _ _).trans le_self_add
    calc ∫⁻ ω, min (ξ n ω Kᶜ) 1 ∂P n ≤ ∫⁻ ω, (min (ξ n ω Bᶜ) 1 + min (ξ n ω (B \ K)) 1) ∂P n := lintegral_mono hpt
      _ = ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n + ∫⁻ ω, min (ξ n ω (B \ K)) 1 ∂P n :=
          lintegral_add_left (((Measure.measurable_coe hB.compl).comp (hξ n).measurable).min measurable_const) _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hBε n) ((le_iSup (fun n ↦ ∫⁻ ω, min (ξ n ω (B \ K)) 1 ∂P n) n).trans hKε.le)
      _ = ε := ENNReal.add_halves ε

/-- If almost surely bounded random measures converge in law for the vague topology to an almost
surely bounded one, and if the sequence is weakly tight, then the convergence holds for the weak
topology. The space need not be complete. -/
theorem tendstoInLawWeak_of_isWeaklyTight (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω)) (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω))
    (h : TendstoInLawVague ξ atTop ζ P P') (ht : IsWeaklyTight ξ P) : TendstoInLawWeak ξ atTop ζ P P' := by
  have := metrizableSpace_boundedlyFiniteMeasure (S := S)
  have := borelSpace_boundedlyFiniteMeasure (S := S)
  have := metrizableSpace_finiteMeasure (S := S)
  have := secondCountableTopology_finiteMeasure (S := S)
  have := borelSpace_finiteMeasure (S := S)
  have hXm : ∀ n, Measurable fun ω ↦ (ξ n ω).finiteVersion := fun n ↦ measurable_finiteVersion.comp (hξ n).measurable
  have hZm : Measurable fun ω ↦ (ζ ω).finiteVersion := measurable_finiteVersion.comp hζ.measurable
  refine tendstoInLaw_of_tight_of_subseq_unique (fun n ↦ (hXm n).aemeasurable) hZm.aemeasurable ht fun Q φ hφ hQ ↦ ?_
  have h1 : TendstoInLaw (fun k ω ↦ (ξ (φ k) ω).finiteVersion) atTop (fun μ : FiniteMeasure S ↦ μ) (fun k ↦ P (φ k))
      (Q : Measure (FiniteMeasure S)) := by
    intro F
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).1 hQ F).congr fun k ↦ ?_
    exact integral_map (hXm (φ k)).aemeasurable F.continuous.measurable.aestronglyMeasurable
  have h2 : TendstoInLaw (fun k ω ↦ (ξ (φ k) ω).boundedlyFiniteVersion) atTop (boundedlyFiniteOfFinite (S := S)) (fun k ↦ P (φ k))
      (Q : Measure (FiniteMeasure S)) :=
    (tendstoInLaw_congr_ae (fun k ↦ (hξb (φ k)).mono fun ω hω ↦ boundedlyFiniteOfFinite_finiteVersion hω) (ae_eq_refl _)).1
      (tendstoInLaw_comp continuous_boundedlyFiniteOfFinite h1)
  have h3 : TendstoInLaw (fun k ω ↦ (ξ (φ k) ω).boundedlyFiniteVersion) atTop (fun ω ↦ (ζ ω).boundedlyFiniteVersion)
      (fun k ↦ P (φ k)) P' := fun F ↦ (h F).comp hφ
  have h4 := tendstoInLaw_unique measurable_boundedlyFiniteOfFinite.aemeasurable
    (measurable_boundedlyFiniteVersion.comp hζ.measurable).aemeasurable h2 h3
  refine Subtype.ext (eq_of_map_boundedlyFiniteOfFinite_eq ?_)
  change (Q : Measure (FiniteMeasure S)).map boundedlyFiniteOfFinite =
    (P'.map fun ω ↦ (ζ ω).finiteVersion).map boundedlyFiniteOfFinite
  rw [h4, Measure.map_map measurable_boundedlyFiniteOfFinite hZm]
  exact Measure.map_congr (hζb.mono fun ω hω ↦ (boundedlyFiniteOfFinite_finiteVersion hω).symm)

omit [SecondCountableTopology S] [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] in
/-- If almost surely bounded random measures converge in law for the weak topology, then their total
masses converge in law. -/
theorem tendstoInLaw_measure_univ_of_tendstoInLawWeak (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω))
    (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω)) (h : TendstoInLawWeak ξ atTop ζ P P') :
    TendstoInLaw (fun n ω ↦ ξ n ω Set.univ) atTop (fun ω ↦ ζ ω Set.univ) P P' :=
  (tendstoInLaw_congr_ae (fun n ↦ (hξb n).mono fun _ hω ↦ mass_finiteVersion hω) (hζb.mono fun _ hω ↦ mass_finiteVersion hω)).1
    (tendstoInLaw_comp (ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass) h)

/-- [kallenberg2021], Theorem 23.20: let `ζ, ξ_1, ξ_2, …` be almost surely bounded random measures
with `ξ_n → ζ` in distribution for the vague topology. Then the convergence holds for the weak
topology iff the total masses converge in distribution, and iff `inf_B limsup_n E (ξ_n Bᶜ ∧ 1) = 0`,
where `B` runs through the bounded measurable sets. -/
theorem tendstoInLawWeak_tfae [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω)) (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω))
    (h : TendstoInLawVague ξ atTop ζ P P') :
    List.TFAE [
      TendstoInLawWeak ξ atTop ζ P P',
      TendstoInDistribution (fun n ω ↦ ξ n ω Set.univ) atTop (fun ω ↦ ζ ω Set.univ) P P',
      ⨅ (B : Set S) (_ : MeasurableSet B) (_ : Bornology.IsBounded B),
        limsup (fun n ↦ ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n) atTop = 0] := by
  have hiff := tendstoInLaw_iff_tendstoInDistribution (P := P) (P' := P') (l := atTop) (X := fun n ω ↦ ξ n ω Set.univ)
    (Z := fun ω ↦ ζ ω Set.univ) (fun n ↦ ((Measure.measurable_coe MeasurableSet.univ).comp (hξ n).measurable).aemeasurable)
    ((Measure.measurable_coe MeasurableSet.univ).comp hζ.measurable).aemeasurable
  tfae_have 1 → 2 := fun h1 ↦ hiff.1 (tendstoInLaw_measure_univ_of_tendstoInLawWeak hξb hζb h1)
  tfae_have 2 → 3 := fun h2 ↦ iInf_limsup_lintegral_min_compl_eq_zero hξ hζ hζb h (hiff.2 h2)
  tfae_have 3 → 1 := fun h3 ↦ tendstoInLawWeak_of_isWeaklyTight hξ hζ hξb hζb h
    (isWeaklyTight_of_isVaguelyTight hξ hξb (isVaguelyTight_of_tendstoInLawVague hξ hζ h) fun _ hε ↦
      exists_isBounded_forall_lintegral_min_compl_le hξ hξb h3 hε)
  tfae_finish

end Weak

end Kallenberg.Internal.VagueConvergence
