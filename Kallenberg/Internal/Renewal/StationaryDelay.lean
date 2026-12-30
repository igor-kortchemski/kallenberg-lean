/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.Internal.Renewal.RenewalEquation
public import Kallenberg.Internal.Renewal.RiemannIntegrability
public import Kallenberg.Internal.Renewal.Shift
public import Kallenberg.RandomWalk.RecurrenceCriteria

/-! # Auxiliary results ([kallenberg2021], 12.19 (i), (ii))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.StationaryRenewal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace Kallenberg.Internal.Renewal

/-! ### Basic measurability and support facts -/

/-- The occupation intensity of a walk with laws on `[0, ∞)` has no mass on `(-∞, 0)`. -/
private lemma occupationIntensity_Iio_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    (occupationIntensity X P) (Set.Iio 0) = 0 := by
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  rw [(Kallenberg.lintegral_occupationIntensity hXm).2, Measure.sum_apply _ measurableSet_Iio]
  have hzero (n : ℕ) : P (X n ⁻¹' Set.Iio 0) = 0 := by
    have hnonneg := ae_nonneg_of_isRandomWalkFrom hX hμ hν
    have hmem : ∀ᵐ ω ∂P, ω ∉ X n ⁻¹' Set.Iio 0 := by
      filter_upwards [hnonneg] with ω hω hmem
      exact (not_lt_of_ge (hω n)) hmem
    have h := (MeasureTheory.ae_iff).mp hmem
    convert h using 2
    ext ω
    simp
  have hm : ∀ n, P.map (X n) (Set.Iio 0) = 0 := fun n => by
    rw [Measure.map_apply_of_aemeasurable (hXm n) measurableSet_Iio]
    exact hzero n
  simp_rw [hm]
  simp

/-- The occupation intensity of a walk with a step law on `[0, ∞)` of positive mean is finite on
bounded sets. -/
private lemma occupationIntensity_isBoundedlyFinite {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) :
    (occupationIntensity X P).IsBoundedlyFinite :=
  (isTransientWalk_iff_sub_and_isBoundedlyFinite hX).2
    (isTransientWalk_of_isRandomWalkFrom_of_lintegral_pos hX hμ hpos)

/-! ### The renewal equation for the occupation intensity -/

/-- The occupation intensity of a delayed renewal process satisfies `E = ν + μ ∗ E`. -/
private lemma occupationIntensity_eq_add_conv_self {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) :
    occupationIntensity X P = ν + μ.conv (occupationIntensity X P) := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  haveI : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  rw [occupationIntensity_eq_conv_renewalMeasure hX]
  calc
    ν.conv μ.renewalMeasure = ν.conv (Measure.dirac 0 + μ.conv μ.renewalMeasure) :=
      congrArg (fun ρ => ν.conv ρ) (renewalMeasure_eq_dirac_add_conv μ)
    _ = ν.conv (Measure.dirac 0) + ν.conv (μ.conv μ.renewalMeasure) := by
      rw [Measure.conv_add]
    _ = ν + (ν.conv μ).conv μ.renewalMeasure := by
      rw [Measure.conv_dirac_zero, ← Measure.conv_assoc]
    _ = ν + μ.conv (ν.conv μ.renewalMeasure) := by
      rw [Measure.conv_comm ν μ, Measure.conv_assoc]

/-- Convolution against a measure on `[0, ∞)`: the mass of `[0, t]` is the half-line integral of the
cumulative masses. -/
private lemma conv_apply_Icc_of_Iio_zero {μ E : Measure ℝ} [SFinite μ] [SFinite E]
    (hμ : μ (Set.Iio 0) = 0) (hE : E (Set.Iio 0) = 0) (t : ℝ≥0) :
    (μ.conv E) (Set.Icc 0 (t : ℝ)) =
      ∫⁻ s in Set.Icc 0 (t : ℝ),
        E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc]
  rw [Measure.prod_apply (measurable_add measurableSet_Icc)]
  have hae : ∀ᵐ s ∂μ, 0 ≤ s := ae_nonneg_of_measure_Iio_eq_zero hμ
  have hpt (s : ℝ) (hs : 0 ≤ s) :
      E {u : ℝ | s + u ∈ Set.Icc 0 (t : ℝ)} =
        if s ≤ (t : ℝ) then E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) else 0 := by
    have hbase : E {u : ℝ | s + u ∈ Set.Icc 0 (t : ℝ)} =
        E ({u : ℝ | s + u ∈ Set.Icc 0 (t : ℝ)} ∩ Set.Ici 0) := by
      symm
      apply measure_eq_measure_of_null_sdiff Set.inter_subset_left
      refine measure_mono_null ?_ hE
      intro u hu
      exact lt_of_not_ge (fun h0 : (0 : ℝ) ≤ u => hu.2 ⟨hu.1, Set.mem_Ici.mpr h0⟩)
    have hset : ({u : ℝ | s + u ∈ Set.Icc 0 (t : ℝ)} ∩ Set.Ici (0 : ℝ)) =
        if s ≤ (t : ℝ) then Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ) else ∅ := by
      split_ifs with hle
      · have hle_nn : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hle
        have hcoe : ((t - s.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - s := by
          rw [NNReal.coe_sub hle_nn, Real.coe_toNNReal s hs]
        rw [hcoe]
        ext u
        constructor
        · intro hu
          rcases hu with ⟨hp, h0⟩
          have h2 : s + u ≤ (t : ℝ) := (Set.mem_Icc.mp hp).2
          exact ⟨h0, by linarith⟩
        · rintro ⟨h0, h2⟩
          exact ⟨Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, h0⟩
      · ext u
        constructor
        · intro hu
          rcases hu with ⟨hp, h0⟩
          have h0' : (0 : ℝ) ≤ u := Set.mem_Ici.mp h0
          have h2 : s + u ≤ (t : ℝ) := (Set.mem_Icc.mp hp).2
          exact (hle (by linarith)).elim
        · intro hu
          exact (Set.notMem_empty u hu).elim
    rw [hbase, hset]
    split_ifs <;> simp
  rw [lintegral_congr_ae (by filter_upwards [hae] with s hs; exact hpt s hs)]
  rw [← lintegral_indicator measurableSet_Icc (f := fun s : ℝ =>
    E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)))]
  apply lintegral_congr_ae
  filter_upwards [hae] with s hs
  by_cases hle : s ≤ (t : ℝ)
  · have hmem : s ∈ Set.Icc 0 (t : ℝ) := ⟨hs, hle⟩
    simp [hle, Set.indicator, hmem]
  · have hnot : s ∉ Set.Icc 0 (t : ℝ) := fun h => hle h.2
    simp [hle, Set.indicator, hnot]

/-- `u ↦ E [0, u]` is measurable for a measure `E` on `ℝ`. -/
private lemma measurable_measure_Icc_zero (E : Measure ℝ) :
    Measurable (fun u : ℝ≥0 => E (Set.Icc 0 (u : ℝ))) := by
  apply Monotone.measurable
  intro a b hab
  exact measure_mono (Set.Icc_subset_Icc_right (by exact_mod_cast hab))

/-- The cumulative occupation intensity of a delayed renewal process solves the renewal equation in
real form. -/
private lemma cdf_renewalEquation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hE_fin : (occupationIntensity X P).IsBoundedlyFinite) :
    let E := occupationIntensity X P
    let F : ℝ≥0 → ℝ := fun u => (E (Set.Icc 0 (u : ℝ))).toReal
    Measurable F ∧ IsLocallyBoundedFun F ∧
      ∀ t : ℝ≥0, F t = (ν (Set.Icc 0 (t : ℝ))).toReal + halfLineConv F μ t := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  haveI : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  haveI : SFinite (occupationIntensity X P) := by
    rw [occupationIntensity_eq_conv_renewalMeasure hX]
    infer_instance
  let E := occupationIntensity X P
  let F : ℝ≥0 → ℝ := fun u => (E (Set.Icc 0 (u : ℝ))).toReal
  have hEmeas : Measurable (fun u : ℝ≥0 => E (Set.Icc 0 (u : ℝ))) := measurable_measure_Icc_zero E
  have hFmeas : Measurable F := ENNReal.measurable_toReal.comp hEmeas
  have hFLocal : IsLocallyBoundedFun F := by
    intro T
    let R : ℝ := max (T : ℝ) 0
    have hR0 : 0 ≤ R := le_max_right _ _
    have hlt : E (Metric.closedBall (0 : ℝ) R) < ∞ :=
      hE_fin.measure_lt_top_of_isBounded Metric.isBounded_closedBall
    refine ⟨(E (Metric.closedBall (0 : ℝ) R)).toReal, fun s hs => ?_⟩
    have hs' : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs
    have hsR : (s : ℝ) ≤ R := hs'.trans (le_max_left _ _)
    have hsub : Set.Icc 0 (s : ℝ) ⊆ Metric.closedBall (0 : ℝ) R := by
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hx0 : 0 ≤ x := hx.1
      have hxle : x ≤ R := hx.2.trans hsR
      rw [abs_of_nonneg hx0]
      exact hxle
    have hle : E (Set.Icc 0 (s : ℝ)) ≤ E (Metric.closedBall (0 : ℝ) R) := measure_mono hsub
    have hleR : (E (Set.Icc 0 (s : ℝ))).toReal ≤ (E (Metric.closedBall (0 : ℝ) R)).toReal :=
      ENNReal.toReal_mono (ne_of_lt hlt) hle
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact hleR
  refine ⟨hFmeas, hFLocal, fun t => ?_⟩
  have hE0 : E (Set.Iio 0) = 0 := occupationIntensity_Iio_zero hX hμ hν
  have hdecomp : E = ν + μ.conv E := occupationIntensity_eq_add_conv_self hX
  have hE_lt : E (Set.Icc 0 (t : ℝ)) < ∞ :=
    hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) (t : ℝ))
  have hν_lt : ν (Set.Icc 0 (t : ℝ)) < ∞ := measure_lt_top _ _
  have happ : E (Set.Icc 0 (t : ℝ)) =
      ν (Set.Icc 0 (t : ℝ)) + (μ.conv E) (Set.Icc 0 (t : ℝ)) := by
    have h := congrArg (fun ρ : Measure ℝ => ρ (Set.Icc 0 (t : ℝ))) hdecomp
    simpa [Measure.add_apply] using h
  have hconv_le : (μ.conv E) (Set.Icc 0 (t : ℝ)) ≤ E (Set.Icc 0 (t : ℝ)) := by
    rw [happ]
    exact le_add_self
  have hconv_lt : (μ.conv E) (Set.Icc 0 (t : ℝ)) < ∞ := lt_of_le_of_lt hconv_le hE_lt
  have hconv : (μ.conv E) (Set.Icc 0 (t : ℝ)) =
      ∫⁻ s in Set.Icc 0 (t : ℝ), E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) ∂μ :=
    conv_apply_Icc_of_Iio_zero hμ hE0 t
  have hlin : (∫⁻ s in Set.Icc 0 (t : ℝ),
      E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) ∂μ).toReal = halfLineConv F μ t := by
    have hgmeas : Measurable (fun s : ℝ =>
        E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ))) :=
      hEmeas.comp ((continuous_const.sub continuous_real_toNNReal).measurable)
    have hgfin : ∀ s ∈ Set.Icc 0 (t : ℝ),
        E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) ≠ ⊤ := by
      intro s _
      have hu_le : (t - s.toNNReal : ℝ≥0) ≤ t := tsub_le_self
      have hle : E (Set.Icc 0 ((t - s.toNNReal : ℝ≥0) : ℝ)) ≤ E (Set.Icc 0 (t : ℝ)) :=
        measure_mono (Set.Icc_subset_Icc_right (by exact_mod_cast hu_le))
      exact ne_of_lt (lt_of_le_of_lt hle hE_lt)
    rw [← integral_toReal hgmeas.aemeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hgfin s hs).lt_top)]
    rfl
  calc
    F t = (E (Set.Icc 0 (t : ℝ))).toReal := rfl
    _ = (ν (Set.Icc 0 (t : ℝ)) + (μ.conv E) (Set.Icc 0 (t : ℝ))).toReal := by rw [happ]
    _ = (ν (Set.Icc 0 (t : ℝ))).toReal + ((μ.conv E) (Set.Icc 0 (t : ℝ))).toReal :=
      ENNReal.toReal_add (ne_of_lt hν_lt) (ne_of_lt hconv_lt)
    _ = (ν (Set.Icc 0 (t : ℝ))).toReal + halfLineConv F μ t := by
      rw [hconv, hlin]

/-- Two delayed renewal processes with the same step law and the same occupation intensity (seen on
the half-line) have the same delay law. -/
lemma delay_eq_of_intensity_futureFrom_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) (hνprob : IsProbabilityMeasure ν)
    (hX_fin : (occupationIntensity X P).IsBoundedlyFinite)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω' → ℝ} {ν' : Measure ℝ} (hZ : IsRandomWalkFrom Z μ ν' P')
    (hν' : ν' (Set.Iio 0) = 0) (hν'prob : IsProbabilityMeasure ν')
    (hZ_fin : (occupationIntensity Z P').IsBoundedlyFinite)
    (hI : (occupationIntensity X P).futureFrom 0 = (occupationIntensity Z P').futureFrom 0) :
    ν = ν' := by
  have hFX := cdf_renewalEquation hX hμ hν hX_fin
  have hFZ := cdf_renewalEquation hZ hμ hν' hZ_fin
  let EX := occupationIntensity X P
  let EZ := occupationIntensity Z P'
  let FX : ℝ≥0 → ℝ := fun u => (EX (Set.Icc 0 (u : ℝ))).toReal
  let FZ : ℝ≥0 → ℝ := fun u => (EZ (Set.Icc 0 (u : ℝ))).toReal
  have hF_eq : FX = FZ := by
    funext t
    have h := congrArg (fun ρ : Measure ℝ≥0 => ρ (Set.Icc 0 t)) hI
    rw [(futureFrom_apply _ _ measurableSet_Icc).1, (futureFrom_apply _ _ measurableSet_Icc).1] at h
    have himg : ((fun x : ℝ≥0 => (x : ℝ) + 0) '' (Set.Icc (0 : ℝ≥0) t)) =
        (Set.Icc (0 : ℝ) (t : ℝ)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simp [x.coe_nonneg], by simpa using NNReal.coe_le_coe.mpr hx.2⟩
      · intro hy
        refine ⟨⟨y, hy.1⟩, ⟨hy.1, hy.2⟩, ?_⟩
        change y + 0 = y
        ring
    rw [himg] at h
    simp [FX, FZ, EX, EZ, h]
  have hCDF (t : ℝ≥0) : ν (Set.Icc 0 (t : ℝ)) = ν' (Set.Icc 0 (t : ℝ)) := by
    have hx := hFX.2.2 t
    have hz := hFZ.2.2 t
    have hF : FX t = FZ t := congrFun hF_eq t
    change FX t = (ν (Set.Icc 0 (t : ℝ))).toReal + halfLineConv FX μ t at hx
    change FZ t = (ν' (Set.Icc 0 (t : ℝ))).toReal + halfLineConv FZ μ t at hz
    have hreal : (ν (Set.Icc 0 (t : ℝ))).toReal = (ν' (Set.Icc 0 (t : ℝ))).toReal := by
      have e1 : (ν (Set.Icc 0 (t : ℝ))).toReal = FX t - halfLineConv FX μ t := by linarith
      have e2 : (ν' (Set.Icc 0 (t : ℝ))).toReal = FZ t - halfLineConv FZ μ t := by linarith
      rw [e1, e2, hF_eq]
    have hνlt : ν (Set.Icc 0 (t : ℝ)) ≠ ⊤ := ne_of_lt (measure_lt_top _ _)
    have hν'lt : ν' (Set.Icc 0 (t : ℝ)) ≠ ⊤ := ne_of_lt (measure_lt_top _ _)
    exact (ENNReal.toReal_eq_toReal_iff' hνlt hν'lt).mp hreal
  apply Measure.ext_of_Iic
  intro a
  by_cases ha : a < 0
  · have hsub : Set.Iic a ⊆ Set.Iio (0 : ℝ) := fun x hx => lt_of_le_of_lt hx ha
    rw [measure_mono_null hsub hν, measure_mono_null hsub hν']
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    let t : ℝ≥0 := ⟨a, ha0⟩
    have hunion : Set.Iic a = Set.Iio (0 : ℝ) ∪ Set.Icc 0 a := by
      ext x
      constructor
      · intro hx
        rcases lt_or_ge x 0 with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr ⟨hge, hx⟩
      · rintro (hlt | hx)
        · exact le_of_lt (lt_of_lt_of_le hlt ha0)
        · exact hx.2
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 a) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt.mpr hx2.1) hx1
    rw [hunion, measure_union hdisj measurableSet_Icc, hν, zero_add,
      measure_union hdisj measurableSet_Icc, hν', zero_add]
    exact hCDF t

/-- Finite layer-cake identity on `[0, ∞)`: the tail integral plus the truncated first moment equals
`t`. -/
private lemma layerCake_finite {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (t : ℝ≥0) :
    (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) +
        (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) =
      ENNReal.ofReal (t : ℝ) := by
  let f : ℝ → ℝ := fun x => min (max x 0) (t : ℝ)
  have hfcont : Continuous f := (continuous_id.max continuous_const).min continuous_const
  have hfmeas : Measurable f := hfcont.measurable
  have h1 : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    let ν₀ : Measure ℝ := volume.restrict (Set.Icc 0 (t : ℝ))
    have hstep : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) =
        ∫⁻ s, ∫⁻ x, (Set.Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ ∂ν₀ := by
      apply lintegral_congr
      intro s
      rw [← lintegral_indicator_one measurableSet_Ioi]
      rfl
    have hswap_meas : AEMeasurable
        (Function.uncurry fun s : ℝ => (Set.Ioi s).indicator (fun _ => (1 : ℝ≥0∞)))
        (ν₀.prod μ) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hite : (fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℝ≥0∞) else 0) =
          Function.uncurry (fun s : ℝ => (Set.Ioi s).indicator (fun _ => (1 : ℝ≥0∞))) := by
        funext p
        simp [Function.uncurry, Set.indicator, Set.mem_Ioi]
      rw [← hite]
      exact (Measurable.ite hset measurable_const measurable_const).aemeasurable
    rw [hstep, lintegral_lintegral_swap hswap_meas]
    apply lintegral_congr
    intro x
    have hinner : (∫⁻ s, (Set.Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν₀) =
        volume (Set.Icc 0 (t : ℝ) ∩ Set.Iio x) := by
      have hν : volume (Set.Icc 0 (t : ℝ) ∩ Set.Iio x) = ν₀ (Set.Iio x) := by
        rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm]
      rw [hν, ← lintegral_indicator_one measurableSet_Iio (μ := ν₀)]
      apply lintegral_congr
      intro s
      by_cases h : s < x
      · simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, h]
      · simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, h]
    rw [hinner]
    by_cases hx0 : x ≤ 0
    · have hempty : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Iio x = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h0 hu
        linarith
      rw [hempty, measure_empty]
      have hfx : f x = 0 := by simp [f, max_eq_right hx0, t.coe_nonneg]
      simp [hfx]
    · have hxpos : 0 ≤ x := by linarith
      by_cases hxt : x ≤ (t : ℝ)
      · have hset : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Iio x = Set.Ico 0 x := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
          constructor
          · rintro ⟨⟨h0, _⟩, hux⟩
            exact ⟨h0, hux⟩
          · rintro ⟨h0, hux⟩
            exact ⟨⟨h0, le_trans (le_of_lt hux) hxt⟩, hux⟩
        rw [hset, Real.volume_Ico]
        have hfx : f x = x := by simp [f, max_eq_left hxpos, min_eq_left hxt]
        simp [hfx]
      · have hxt' : (t : ℝ) ≤ x := by linarith
        have hset : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Iio x = Set.Icc 0 (t : ℝ) := by
          apply Set.inter_eq_left.mpr
          intro u hu
          exact lt_of_le_of_lt hu.2 (by linarith)
        rw [hset, Real.volume_Icc]
        have hfx : f x = (t : ℝ) := by simp [f, max_eq_left hxpos, min_eq_right hxt']
        simp [hfx]
  have h2 : (∫⁻ x, ENNReal.ofReal ((t : ℝ) - f x) ∂μ) =
      ∫⁻ s in Set.Icc 0 (t : ℝ), ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ := by
    rw [← lintegral_indicator measurableSet_Icc
      (f := fun s : ℝ => ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ))]
    apply lintegral_congr_ae
    filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ] with s hs
    by_cases hle : s ≤ (t : ℝ)
    · have hmem : s ∈ Set.Icc 0 (t : ℝ) := ⟨hs, hle⟩
      have hfs : f s = s := by simp [f, max_eq_left hs, min_eq_left hle]
      have hst : s.toNNReal = ⟨s, hs⟩ := Real.toNNReal_of_nonneg hs
      have hle_nn : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hle
      have hcoe : ((t - s.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - s := by
        rw [NNReal.coe_sub hle_nn, hst]
        rfl
      simp [Set.indicator, hmem, hfs, hcoe]
    · have hnot : s ∉ Set.Icc 0 (t : ℝ) := fun h => hle h.2
      have hge : (t : ℝ) ≤ s := by linarith
      have hfs : f s = (t : ℝ) := by simp [f, max_eq_left hs, min_eq_right hge]
      simp [Set.indicator, hnot, hfs]
  have hsum : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) +
      (∫⁻ x, ENNReal.ofReal ((t : ℝ) - f x) ∂μ) = ENNReal.ofReal (t : ℝ) := by
    rw [← lintegral_add_left (f := fun x => ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp hfmeas)]
    have hcongr : (fun x => ENNReal.ofReal (f x) + ENNReal.ofReal ((t : ℝ) - f x)) =
        fun _ => ENNReal.ofReal (t : ℝ) := by
      funext x
      have hfx0 : 0 ≤ f x := le_min (le_max_right _ _) t.coe_nonneg
      have hfxt : f x ≤ (t : ℝ) := min_le_right _ _
      rw [← ENNReal.ofReal_add hfx0 (by linarith), add_tsub_cancel_of_le hfxt]
    rw [hcongr]
    simp
  rw [h1, ← h2]
  exact hsum
/-- If the delay law is the equilibrium delay of a law with finite mean, the cumulative occupation
intensity is linear with slope the inverse mean. -/
private lemma cdf_eq_linear_of_eq_equilibriumDelay {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) (hν_eq : ν = μ.equilibriumDelay) :
    let E := occupationIntensity X P
    let F : ℝ≥0 → ℝ := fun u => (E (Set.Icc 0 (u : ℝ))).toReal
    F = fun u : ℝ≥0 => (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal * (u : ℝ) := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let c : ℝ := M⁻¹.toReal
  let E := occupationIntensity X P
  let F : ℝ≥0 → ℝ := fun u => (E (Set.Icc 0 (u : ℝ))).toReal
  let f : ℝ≥0 → ℝ := fun u => (ν (Set.Icc 0 (u : ℝ))).toReal
  have hE_fin : E.IsBoundedlyFinite := by
    simpa [E, M] using occupationIntensity_isBoundedlyFinite hX hμ hpos
  have hFdata := cdf_renewalEquation hX hμ hν hE_fin
  have hFmeas : Measurable F := hFdata.1
  have hFlocal : IsLocallyBoundedFun F := hFdata.2.1
  have hFeq_F : ∀ t, F t = f t + halfLineConv F μ t := hFdata.2.2
  have hμne : μ ≠ Measure.dirac 0 := by
    intro hd
    have hm0 : M = 0 := by simp [M, hd]
    exact (ne_of_gt hpos) hm0
  have hfmeas : Measurable f :=
    ENNReal.measurable_toReal.comp (measurable_measure_Icc_zero ν)
  have hflocal : IsLocallyBoundedFun f := by
    intro T
    refine ⟨1, fun s _ => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : ν (Set.Icc 0 (s : ℝ)) ≤ 1 := by
      have := measure_mono (Set.subset_univ (Set.Icc 0 (s : ℝ))) (μ := ν)
      simpa using this
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  let G : ℝ≥0 → ℝ := fun u => c * (u : ℝ)
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hGlocal : IsLocallyBoundedFun G := by
    intro T
    refine ⟨c * (T : ℝ), fun s hs => ?_⟩
    have hs' : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs
    have hnonneg : 0 ≤ c * (s : ℝ) := mul_nonneg hc0 s.coe_nonneg
    rw [show G s = c * (s : ℝ) from rfl, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left hs' hc0
  have hGmeas : Measurable G := by
    exact measurable_const.mul (NNReal.continuous_coe.measurable)
  have hGint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => G (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ := by
    intro t
    have hmeas : Measurable (fun s : ℝ => G (t - s.toNNReal)) :=
      hGmeas.comp (continuous_const.sub continuous_real_toNNReal).measurable
    refine IntegrableOn.of_bound (measure_lt_top _ _) hmeas.aestronglyMeasurable (c * (t : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsub : ((t - s.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - s := by
      rw [NNReal.coe_sub hsle, Real.coe_toNNReal s hs.1]
    have hnonneg : 0 ≤ c * ((t : ℝ) - s) := mul_nonneg hc0 (by linarith [hs.2])
    rw [Real.norm_eq_abs, show G (t - s.toNNReal) = c * ((t : ℝ) - s) by simp [G, hsub],
      abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hc0
  have hFint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => F (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ := by
    intro t
    have hmeas : Measurable (fun s : ℝ => F (t - s.toNNReal)) :=
      hFmeas.comp (continuous_const.sub continuous_real_toNNReal).measurable
    obtain ⟨C, hC⟩ := hFlocal t
    refine IntegrableOn.of_bound (measure_lt_top _ _) hmeas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [Real.norm_eq_abs]
    exact hC (t - s.toNNReal) tsub_le_self
  have hνcdf : ∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
      M⁻¹ * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume := by
    have hspec := (equilibriumDelay_spec hμ (by simpa [M] using hpos)
      (by simpa [M] using hfin)).2.2 ν hν
    intro t
    have := hspec.mpr hν_eq t
    simpa [M] using this
  have hTL (t : ℝ≥0) :
      (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume).toReal +
        (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal = (t : ℝ) := by
    have hsum := layerCake_finite hμ t
    have hTle : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≤ ENNReal.ofReal (t : ℝ) :=
      calc
        (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≤
            (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) +
              (∫⁻ s in Set.Icc 0 (t : ℝ),
                ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) := le_self_add
        _ = ENNReal.ofReal (t : ℝ) := hsum
    have hLle : (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≤ ENNReal.ofReal (t : ℝ) :=
      calc
        (∫⁻ s in Set.Icc 0 (t : ℝ),
              ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≤
            (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) +
              (∫⁻ s in Set.Icc 0 (t : ℝ),
                ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) := le_add_self
        _ = ENNReal.ofReal (t : ℝ) := hsum
    have hTne : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hTle ENNReal.ofReal_lt_top)
    have hLne : (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hLle ENNReal.ofReal_lt_top)
    have hto := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hTne hLne, ENNReal.toReal_ofReal t.coe_nonneg] at hto
    exact hto
  have hLreal (t : ℝ≥0) :
      (∫⁻ s in Set.Icc 0 (t : ℝ),
        ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal =
        ∫ s in Set.Icc 0 (t : ℝ), ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ := by
    have h := integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict (Set.Icc 0 (t : ℝ)))
      (f := fun s : ℝ => ((t - s.toNNReal : ℝ≥0) : ℝ))
      (ae_of_all _ fun _ => NNReal.coe_nonneg _)
      ((NNReal.continuous_coe.comp
        (continuous_const.sub continuous_real_toNNReal)).measurable).aestronglyMeasurable
    exact h.symm
  have hFeq_G : ∀ t : ℝ≥0, G t = f t + halfLineConv G μ t := by
    intro t
    have hto := hTL t
    have hL := hLreal t
    have hνt := hνcdf t
    have hhalf : halfLineConv G μ t =
        c * (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal := by
      unfold halfLineConv
      change (∫ s in Set.Icc 0 (t : ℝ), c * ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) =
        c * (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal
      rw [MeasureTheory.integral_const_mul, ← hL]
    calc
      G t = c * (t : ℝ) := rfl
      _ = c * ((∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume).toReal +
            (∫⁻ s in Set.Icc 0 (t : ℝ),
              ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal) := by rw [hto]
      _ = c * (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume).toReal +
            c * (∫⁻ s in Set.Icc 0 (t : ℝ),
              ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal := by ring
      _ = f t + halfLineConv G μ t := by
        rw [hhalf]
        unfold f
        rw [hνt, ENNReal.toReal_mul]
  have hfunique := (renewalEquation_existsUnique hμ hμne hfmeas hflocal).2
  have hFsol : F = halfLineConv f μ.renewalMeasure := hfunique F hFlocal hFint hFeq_F
  have hGsol : G = halfLineConv f μ.renewalMeasure := hfunique G hGlocal hGint hFeq_G
  exact hFsol.trans hGsol.symm

/-- A measure on `ℝ` supported on `[0, ∞)` with linear cumulative masses is a multiple of Lebesgue
measure. -/
private lemma eq_smul_volume_of_cdf_linear {E : Measure ℝ} [SFinite E] (hE_fin : E.IsBoundedlyFinite)
    (hE0 : E (Set.Iio 0) = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hCDF : ∀ t : ℝ≥0, E (Set.Icc 0 (t : ℝ)) = ENNReal.ofReal (c * (t : ℝ))) :
    E = ENNReal.ofReal c • volume.restrict (Set.Ici 0) := by
  have hCDFr (x : ℝ) (hx : 0 ≤ x) : E (Set.Icc 0 x) = ENNReal.ofReal (c * x) := by
    exact hCDF ⟨x, hx⟩
  have hEzero : E {0} = 0 := by
    have h := hCDFr 0 le_rfl
    simpa [Set.Icc_self] using h
  have hIoc_zero (x : ℝ) (hx : x ≤ 0) : E (Set.Ioc x 0) = 0 := by
    have hsub : Set.Ioc x 0 ⊆ Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr rfl
    have hnull : E (Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ)) = 0 := by
      rw [measure_union_null hE0 hEzero]
    exact measure_mono_null hsub hnull
  have hvol_zero (a b : ℝ) (hb : b ≤ 0) :
      volume (Set.Ioc a b ∩ Set.Ici (0 : ℝ)) = 0 := by
    have hsub : Set.Ioc a b ∩ Set.Ici (0 : ℝ) ⊆ ({0} : Set ℝ) := by
      intro u hu
      rcases hu with ⟨hu1, hu2⟩
      have hu0 : u = 0 := le_antisymm (le_trans hu1.2 hb) hu2
      simpa using hu0
    refine measure_mono_null hsub ?_
    simp
  have hE_Ioc_nonneg (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      E (Set.Ioc a b) = ENNReal.ofReal (c * (b - a)) := by
    have hdiff : Set.Ioc a b = Set.Icc 0 b \ Set.Icc 0 a := by
      ext u
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc]
      constructor
      · intro hu
        refine ⟨⟨le_trans ha (le_of_lt hu.1), hu.2⟩, ?_⟩
        rintro ⟨_, hua⟩
        linarith [hu.1]
      · rintro ⟨⟨h0, hub⟩, hnot⟩
        have hua : a < u := by
          by_contra hge
          have hle : u ≤ a := le_of_not_gt hge
          exact hnot ⟨h0, hle⟩
        exact ⟨hua, hub⟩
    have hsl : Set.Icc 0 a ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right hab.le
    have halt : E (Set.Icc 0 a) < ∞ :=
      hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) a)
    rw [hdiff, measure_sdiff hsl measurableSet_Icc.nullMeasurableSet (ne_of_lt halt),
      hCDFr b (le_trans ha hab.le), hCDFr a ha]
    rw [← ENNReal.ofReal_sub (c * b) (mul_nonneg hc0 ha)]
    congr 1
    ring
  refine Measure.ext_of_Ioc' E (ENNReal.ofReal c • volume.restrict (Set.Ici 0)) ?_ ?_
  · intro a b hab
    exact ne_of_lt (hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Ioc a b))
  · intro a b hab
    by_cases hb : b ≤ 0
    · have hE1 : E (Set.Ioc a b) = 0 := by
        have hsub : Set.Ioc a b ⊆ Set.Ioc a 0 := fun u hu => ⟨hu.1, le_trans hu.2 hb⟩
        exact measure_mono_null hsub (hIoc_zero a (by linarith [hab, hb]))
      have hR1 : (ENNReal.ofReal c • volume.restrict (Set.Ici 0)) (Set.Ioc a b) = 0 := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
          hvol_zero a b hb, mul_zero]
      rw [hE1, hR1]
    · have hb0 : 0 < b := lt_of_not_ge hb
      by_cases ha : a < 0
      · have hunion : Set.Ioc a b = Set.Ioc a 0 ∪ Set.Ioc 0 b := by
          ext u
          constructor
          · intro hu
            by_cases hu0 : u ≤ 0
            · exact Or.inl ⟨hu.1, hu0⟩
            · exact Or.inr ⟨lt_of_not_ge hu0, hu.2⟩
          · rintro (h | h)
            · exact ⟨h.1, le_trans h.2 hb0.le⟩
            · exact ⟨lt_trans ha h.1, h.2⟩
        have hdisj : Disjoint (Set.Ioc a 0) (Set.Ioc 0 b) := by
          rw [Set.disjoint_left]
          intro u h1 h2
          linarith [h1.2, h2.1]
        have hE1 : E (Set.Ioc a b) = ENNReal.ofReal (c * b) := by
          rw [hunion, measure_union hdisj measurableSet_Ioc, hIoc_zero a ha.le,
            hE_Ioc_nonneg 0 b le_rfl hb0, zero_add]
          simp
        have hset : Set.Ioc a b ∩ Set.Ici (0 : ℝ) = Set.Icc 0 b := by
          ext u
          constructor
          · rintro ⟨hu, h0⟩
            exact ⟨h0, hu.2⟩
          · rintro ⟨h0, hub⟩
            exact ⟨⟨lt_of_lt_of_le ha h0, hub⟩, h0⟩
        have hR1 : (ENNReal.ofReal c • volume.restrict (Set.Ici 0)) (Set.Ioc a b) =
            ENNReal.ofReal (c * b) := by
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
            hset, Real.volume_Icc, sub_zero]
          rw [← ENNReal.ofReal_mul hc0]
        rw [hE1, hR1]
      · have ha0 : 0 ≤ a := le_of_not_gt ha
        have hE1 := hE_Ioc_nonneg a b ha0 hab
        have hIoc_sub : Set.Ioc a b ⊆ Set.Ici (0 : ℝ) := fun u hu =>
          le_trans ha0 (le_of_lt hu.1)
        have hR1 : (ENNReal.ofReal c • volume.restrict (Set.Ici 0)) (Set.Ioc a b) =
            ENNReal.ofReal (c * (b - a)) := by
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr hIoc_sub, Real.volume_Ioc]
          rw [← ENNReal.ofReal_mul hc0]
        rw [hE1, hR1]

/-- If the delay is the equilibrium delay with finite mean, the occupation intensity seen from `0`
is the inverse mean times Lebesgue measure. -/
private lemma futureFrom_occupationIntensity_eq_of_eq_equilibriumDelay {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) (hν_eq : ν = μ.equilibriumDelay) :
    (occupationIntensity X P).futureFrom 0 =
      (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal := by
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let c : ℝ := M⁻¹.toReal
  let E := occupationIntensity X P
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  haveI : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  haveI : SFinite E := by
    change SFinite (occupationIntensity X P)
    rw [occupationIntensity_eq_conv_renewalMeasure hX]
    infer_instance
  have hE_fin : E.IsBoundedlyFinite := by
    simpa [E, M] using occupationIntensity_isBoundedlyFinite hX hμ hpos
  have hE0 : E (Set.Iio 0) = 0 := by
    simpa [E] using occupationIntensity_Iio_zero hX hμ hν
  have hF := cdf_eq_linear_of_eq_equilibriumDelay hX hμ hν hpos hfin hν_eq
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hMinv_ne_top : M⁻¹ ≠ ⊤ := ne_of_lt (ENNReal.inv_lt_top.mpr (by simpa [M] using hpos))
  have hofc : ENNReal.ofReal c = M⁻¹ := ENNReal.ofReal_toReal hMinv_ne_top
  have hCDF (t : ℝ≥0) : E (Set.Icc 0 (t : ℝ)) = ENNReal.ofReal (c * (t : ℝ)) := by
    have hlt : E (Set.Icc 0 (t : ℝ)) < ∞ :=
      hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) (t : ℝ))
    have ht : (E (Set.Icc 0 (t : ℝ))).toReal = c * (t : ℝ) := by
      have := congrFun hF t
      simpa [E, M, c] using this
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt), ht]
  have hEq : E = ENNReal.ofReal c • volume.restrict (Set.Ici 0) :=
    eq_smul_volume_of_cdf_linear hE_fin hE0 hc0 hCDF
  apply Measure.ext
  intro B hB
  have hBimg : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ) + 0) '' B) :=
    (measurableEmbedding_coe_nnreal_add_const 0).measurableSet_image.mpr hB
  rw [(futureFrom_apply E 0 hB).1, hEq, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hBimg]
  have hsub : ((fun x : ℝ≥0 => (x : ℝ) + 0) '' B) ⊆ Set.Ici (0 : ℝ) := by
    rintro y ⟨x, -, rfl⟩
    simp [x.coe_nonneg]
  rw [Set.inter_eq_left.mpr hsub, hofc]
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [← futureFrom_volume 0, (futureFrom_apply _ 0 hB).1]
/-- The mass of the occupation intensity seen from `t` is the integral of the random masses seen
from `t`. -/
lemma futureFrom_occupationIntensity_eq_lintegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXm : ∀ n, AEMeasurable (X n) P) (t : ℝ) {B : Set ℝ≥0}
    (hB : MeasurableSet B) :
    (occupationIntensity X P).futureFrom t B =
      ∫⁻ ω, (occupationMeasure X ω).futureFrom t B ∂P := by
  have hocc := aemeasurable_occupationMeasure hXm
  have hBimg : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ) + t) '' B) :=
    (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [(futureFrom_apply _ t hB).1, occupationIntensity, Measure.bind_apply hBimg hocc]
  congr 1
  funext ω
  exact (futureFrom_apply _ t hB).1.symm

/-- A measure on `ℝ` with no mass on `(-∞, 0)` whose restriction to `[0, ∞)` is `c` times Lebesgue
measure is `c` times Lebesgue measure restricted to `[0, ∞)`. -/
private lemma eq_smul_restrict_Ici_of_futureFrom_zero {E : Measure ℝ} {c : ℝ≥0∞}
    (hE : E (Set.Iio 0) = 0) (h0 : E.futureFrom 0 = c • lebesgueNNReal) :
    E = c • volume.restrict (Set.Ici (0 : ℝ)) := by
  apply Measure.ext
  intro A hA
  have hAsub : A \ (A ∩ Set.Ici (0 : ℝ)) ⊆ Set.Iio (0 : ℝ) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ici, not_and, not_le] at hx
    exact hx.2 hx.1
  have hEA : E A = E (A ∩ Set.Ici (0 : ℝ)) := by
    symm
    apply measure_eq_measure_of_null_sdiff Set.inter_subset_left
    exact measure_mono_null hAsub hE
  let B : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' (A ∩ Set.Ici (0 : ℝ))
  have hB : MeasurableSet B :=
    measurableEmbedding_coe_nnreal_real.measurable (hA.inter measurableSet_Ici)
  have himg : (fun x : ℝ≥0 => (x : ℝ) + 0) '' B = A ∩ Set.Ici (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : ℝ) ∈ A ∩ Set.Ici (0 : ℝ) := hx
      simpa using hx'
    · intro hy
      have hy0 : (0 : ℝ) ≤ y := Set.mem_Ici.mp hy.2
      refine ⟨(⟨y, hy0⟩ : ℝ≥0), ?_, ?_⟩
      · change (y : ℝ) ∈ A ∩ Set.Ici (0 : ℝ)
        exact hy
      · change (y : ℝ) + 0 = y
        ring
  have himg' : ((↑) : ℝ≥0 → ℝ) '' B = A ∩ Set.Ici (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hy0 : (0 : ℝ) ≤ y := Set.mem_Ici.mp hy.2
      refine ⟨(⟨y, hy0⟩ : ℝ≥0), ?_, ?_⟩
      · change (y : ℝ) ∈ A ∩ Set.Ici (0 : ℝ)
        exact hy
      · change (y : ℝ) = y
        rfl
  have hval : E (A ∩ Set.Ici (0 : ℝ)) = c * volume (A ∩ Set.Ici (0 : ℝ)) := by
    have h := congrArg (fun ρ : Measure ℝ≥0 => ρ B) h0
    rw [(futureFrom_apply E 0 hB).1, himg] at h
    rw [Measure.smul_apply, smul_eq_mul, lebesgueNNReal] at h
    have hcoe : ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) B =
        volume (((↑) : ℝ≥0 → ℝ) '' B) := by
      rw [Measure.comap_apply ((↑) : ℝ≥0 → ℝ) measurableEmbedding_coe_nnreal_real.injective
        (fun s hs => measurableEmbedding_coe_nnreal_real.measurableSet_image.mpr hs) volume hB]
    rw [hcoe, himg'] at h
    exact h
  rw [hEA, hval, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]

/-- Shifting `c` times Lebesgue measure restricted to `[0, ∞)` by a nonnegative time gives `c` times
Lebesgue measure on `[0, ∞)`. -/
private lemma futureFrom_eq_smul_lebesgueNNReal {E : Measure ℝ} {c : ℝ≥0∞}
    (hE : E = c • volume.restrict (Set.Ici (0 : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    E.futureFrom t = c • lebesgueNNReal := by
  rw [hE]
  apply Measure.ext
  intro B hB
  have hBimg : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ) + t) '' B) :=
    (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [(futureFrom_apply _ t hB).1, Measure.smul_apply, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hBimg]
  have hsub : (fun x : ℝ≥0 => (x : ℝ) + t) '' B ⊆ Set.Ici (0 : ℝ) := by
    rintro y ⟨x, -, rfl⟩
    exact Set.mem_Ici.mpr (by have := x.coe_nonneg; linarith)
  rw [Set.inter_eq_left.mpr hsub]
  congr 1
  calc volume ((fun x : ℝ≥0 => (x : ℝ) + t) '' B)
      = (volume : Measure ℝ).futureFrom t B := (futureFrom_apply volume t hB).1.symm
    _ = lebesgueNNReal B := by rw [futureFrom_volume t]

/-- The occupation intensity seen from `0` of a walk seen from the first entrance in `[t, ∞)` equals
the occupation intensity of the original walk seen from `t`. -/
private lemma futureFrom_occupationIntensity_eq_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ}
    (hXm : ∀ n, AEMeasurable (X n) P) (hZm : ∀ n, AEMeasurable (Z n) P) {t : ℝ}
    (hZ : ∀ᵐ ω ∂P, (occupationMeasure X ω).futureFrom t = (occupationMeasure Z ω).futureFrom 0) :
    (occupationIntensity Z P).futureFrom 0 = (occupationIntensity X P).futureFrom t := by
  apply Measure.ext
  intro B hB
  rw [futureFrom_occupationIntensity_eq_lintegral hZm 0 hB,
    futureFrom_occupationIntensity_eq_lintegral hXm t hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hZ] with ω hω
  exact congrArg (fun ρ : Measure ℝ≥0 => ρ B) hω.symm

/-- If the delay is the equilibrium delay with finite mean, the occupation intensity seen from any
nonnegative time is the inverse mean times Lebesgue measure. -/
private lemma futureFrom_occupationIntensity_eq_inv_smul_of_eq_equilibriumDelay {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) (hν_eq : ν = μ.equilibriumDelay) (t : ℝ≥0) :
    (occupationIntensity X P).futureFrom (t : ℝ) =
      (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal := by
  have hE0 := futureFrom_occupationIntensity_eq_of_eq_equilibriumDelay hX hμ hν hpos hfin hν_eq
  have hE_Iio := occupationIntensity_Iio_zero hX hμ hν
  have hEeq := eq_smul_restrict_Ici_of_futureFrom_zero hE_Iio hE0
  exact futureFrom_eq_smul_lebesgueNNReal hEeq t.coe_nonneg

/-- The intensity seen from a time does not depend on the time for a stationary occupation measure.
-/
private lemma intensity_futureFrom_eq_of_stationary {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    ∀ t : ℝ≥0, (occupationIntensity X P).futureFrom (t : ℝ) =
      (occupationIntensity X P).futureFrom 0 := by
  have hXm := aemeasurable_of_isRandomWalkFrom hX
  intro t
  apply Measure.ext
  intro B hB
  rw [futureFrom_occupationIntensity_eq_lintegral hXm (t : ℝ) hB,
    futureFrom_occupationIntensity_eq_lintegral hXm 0 hB]
  have hmeasB : Measurable (fun ρ : Measure ℝ≥0 => ρ B) := Measure.measurable_coe hB
  have hmap := (hst t).map_eq
  calc
    ∫⁻ ω, (occupationMeasure X ω).futureFrom (t : ℝ) B ∂P
        = ∫⁻ ρ, ρ B ∂(P.map (fun ω => (occupationMeasure X ω).futureFrom (t : ℝ))) :=
          (lintegral_map' hmeasB.aemeasurable
            (aemeasurable_occupationMeasure_futureFrom hXm (t : ℝ))).symm
    _ = ∫⁻ ρ, ρ B ∂(P.map (fun ω => (occupationMeasure X ω).futureFrom (0 : ℝ))) := by rw [hmap]
    _ = ∫⁻ ω, (occupationMeasure X ω).futureFrom (0 : ℝ) B ∂P :=
          lintegral_map' hmeasB.aemeasurable (aemeasurable_occupationMeasure_futureFrom hXm 0)

/-- A monotone additive map on `[0, ∞)` is linear. -/
private lemma additive_monotone_eq_mul {f : ℝ≥0 → ℝ}
    (hadd : ∀ a b : ℝ≥0, f (a + b) = f a + f b) (hmono : Monotone f) :
    ∀ u : ℝ≥0, f u = f 1 * (u : ℝ) := by
  have h0 : f 0 = 0 := by
    have h := hadd 0 0
    simp only [zero_add] at h
    linarith
  let F : ℝ →+ ℝ :=
    { toFun := fun x => if hx : 0 ≤ x then f x.toNNReal else -f (-x).toNNReal
      map_zero' := by
        have hz : (0 : ℝ).toNNReal = 0 := by
          rw [Real.toNNReal_of_nonneg le_rfl]
          ext
          simp
        simp only [le_refl, ↓reduceDIte, hz, h0]
      map_add' := by
        intro x y
        by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hxy : 0 ≤ x + y
        · have hnn : (x + y).toNNReal = x.toNNReal + y.toNNReal :=
            Real.toNNReal_add hx hy
          simp only [hx, hy, hxy, ↓reduceDIte]
          rw [hnn, hadd]
        · linarith
        · have hnn : x.toNNReal = (x + y).toNNReal + (-y).toNNReal := by
            rw [← Real.toNNReal_add hxy (by linarith)]
            congr 1
            ring
          simp only [hx, hy, hxy, ↓reduceDIte]
          have h := hadd (x + y).toNNReal (-y).toNNReal
          rw [← hnn] at h
          linarith
        · have hnn : (-y).toNNReal = (-(x + y)).toNNReal + x.toNNReal := by
            rw [← Real.toNNReal_add (by linarith) hx]
            congr 1
            ring
          simp only [hx, hy, hxy, ↓reduceDIte]
          have h := hadd (-(x + y)).toNNReal x.toNNReal
          rw [← hnn] at h
          linarith
        · have hnn : y.toNNReal = (x + y).toNNReal + (-x).toNNReal := by
            rw [← Real.toNNReal_add hxy (by linarith)]
            congr 1
            ring
          simp only [hx, hy, hxy, ↓reduceDIte]
          have h := hadd (x + y).toNNReal (-x).toNNReal
          rw [← hnn] at h
          linarith
        · have hnn : (-x).toNNReal = (-(x + y)).toNNReal + y.toNNReal := by
            rw [← Real.toNNReal_add (by linarith) hy]
            congr 1
            ring
          simp only [hx, hy, hxy, ↓reduceDIte]
          have h := hadd (-(x + y)).toNNReal y.toNNReal
          rw [← hnn] at h
          linarith
        · linarith
        · have hnn : (-(x + y)).toNNReal = (-x).toNNReal + (-y).toNNReal := by
            rw [← Real.toNNReal_add (by linarith) (by linarith)]
            congr 1
            ring
          simp only [hx, hy, hxy, ↓reduceDIte]
          have h := hadd (-x).toNNReal (-y).toNNReal
          rw [← hnn] at h
          linarith }
  have hF_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := by
    have hval : F t = f t.toNNReal := by
      change (if hx : 0 ≤ t then f t.toNNReal else -f (-t).toNNReal) = f t.toNNReal
      simp only [ht, ↓reduceDIte]
    rw [hval]
    have hle : (0 : ℝ≥0) ≤ t.toNNReal := by
      rw [← NNReal.coe_le_coe]
      simpa [Real.coe_toNNReal t ht] using ht
    have h := hmono hle
    rwa [h0] at h
  have hF_mono : Monotone F := by
    intro x y hxy
    have hnonneg := hF_nonneg (y - x) (sub_nonneg.mpr hxy)
    have hsum : F x + F (y - x) = F y := by
      rw [← F.map_add]
      congr 1
      ring
    linarith
  have h1nn : (1 : ℝ).toNNReal = 1 := by
    rw [Real.toNNReal_of_nonneg zero_le_one]
    ext
    simp
  have hF1 : F 1 = f 1 := by
    change (if hx : 0 ≤ (1 : ℝ) then f ((1 : ℝ).toNNReal) else -f ((-1 : ℝ).toNNReal)) = f 1
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceDIte]
    rw [h1nn]
  have hFm1 : F (-1) = -f 1 := by
    change (if hx : 0 ≤ (-1 : ℝ) then f ((-1 : ℝ).toNNReal) else -f (-(-1 : ℝ)).toNNReal) = -f 1
    simp only [show ¬ ((0 : ℝ) ≤ -1) by norm_num, ↓reduceDIte]
    rw [show (-(-1 : ℝ)) = 1 by norm_num, h1nn]
  have hF_bdd : Bornology.IsBounded (F '' Set.Icc (-1 : ℝ) 1) := by
    refine (Metric.isBounded_Icc (-f 1) (f 1)).subset ?_
    rintro y ⟨x, hx, rfl⟩
    have h1 := hF_mono hx.1
    have h2 := hF_mono hx.2
    rw [hFm1] at h1
    rw [hF1] at h2
    exact ⟨h1, h2⟩
  have hcont : Continuous F := by
    refine AddMonoidHom.continuous_of_isBounded_nhds_zero F ?_ hF_bdd
    refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro u
  have hsm := map_real_smul F hcont (u : ℝ) (1 : ℝ)
  have hu : F (u : ℝ) = (u : ℝ) * f 1 := by
    simpa [hF1, mul_comm] using hsm
  have hFu : F (u : ℝ) = f u := by
    have hnonneg : 0 ≤ (u : ℝ) := u.coe_nonneg
    have hval : F (u : ℝ) = f (u : ℝ).toNNReal := by
      change (if hx : 0 ≤ (u : ℝ) then f (u : ℝ).toNNReal else -f (-(u : ℝ)).toNNReal) =
        f (u : ℝ).toNNReal
      simp only [hnonneg, ↓reduceDIte]
    rw [hval]
    congr 1
    rw [Real.toNNReal_of_nonneg hnonneg]
    ext
    simp
  rw [← hFu, hu, mul_comm]

/-- The image of `[a, b)` in `ℝ≥0` under inclusion into `ℝ` (zero shift). -/
private lemma image_nnreal_add_zero_Ico (a b : ℝ≥0) :
    ((fun x : ℝ≥0 => (x : ℝ) + 0) '' Set.Ico a b) = Set.Ico (a : ℝ) (b : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have hx1 : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
      simpa using hx1
    · have hx2 : (x : ℝ) < (b : ℝ) := by exact_mod_cast hx.2
      simpa using hx2
  · intro hy
    have hy0 : 0 ≤ y := le_trans a.coe_nonneg hy.1
    refine ⟨⟨y, hy0⟩, ⟨hy.1, hy.2⟩, ?_⟩
    change y + 0 = y
    ring

/-- The image of `[0, b)` in `ℝ≥0` under `x ↦ x + a`. -/
private lemma image_nnreal_add_Ico (a b : ℝ≥0) :
    ((fun x : ℝ≥0 => (x : ℝ) + (a : ℝ)) '' Set.Ico 0 b) =
      Set.Ico (a : ℝ) ((a : ℝ) + (b : ℝ)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · linarith [x.coe_nonneg]
    · have hx2 : (x : ℝ) < (b : ℝ) := by exact_mod_cast hx.2
      linarith
  · intro hy
    have hx0 : 0 ≤ y - (a : ℝ) := by linarith [hy.1]
    refine ⟨⟨y - (a : ℝ), hx0⟩, ?_, ?_⟩
    · refine ⟨hx0, ?_⟩
      change y - (a : ℝ) < (b : ℝ)
      linarith [hy.2]
    · change (y - (a : ℝ)) + (a : ℝ) = y
      ring

/-- If an occupation measure is stationary, its intensity seen from `0` is a multiple of Lebesgue
measure on `[0, ∞)`, with finite multiplier. -/
private lemma stationary_intensity_eq_smul_lebesgue {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (_hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (occupationIntensity X P).futureFrom 0 = c • lebesgueNNReal := by
  let E := occupationIntensity X P
  have hE_fin : E.IsBoundedlyFinite := by
    simpa [E] using occupationIntensity_isBoundedlyFinite hX hμ hpos
  have hfin_Ico (u : ℝ≥0) : E (Set.Ico 0 (u : ℝ)) < ∞ := by
    have hsub : Set.Ico 0 (u : ℝ) ⊆ Set.Icc 0 (u : ℝ) := fun x hx => ⟨hx.1, le_of_lt hx.2⟩
    exact lt_of_le_of_lt (measure_mono hsub)
      (hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) (u : ℝ)))
  let H : ℝ≥0 → ℝ := fun u => (E (Set.Ico 0 (u : ℝ))).toReal
  have hH0 : H 0 = 0 := by simp [H]
  have hHadd : ∀ a b : ℝ≥0, H (a + b) = H a + H b := by
    intro a b
    have hunion : Set.Ico (0 : ℝ) ((a : ℝ) + (b : ℝ)) =
        Set.Ico 0 (a : ℝ) ∪ Set.Ico (a : ℝ) ((a : ℝ) + (b : ℝ)) := by
      ext u
      constructor
      · intro hu
        rcases lt_or_ge u (a : ℝ) with h | h
        · exact Or.inl ⟨hu.1, h⟩
        · exact Or.inr ⟨h, hu.2⟩
      · rintro (h | h)
        · exact ⟨h.1, lt_of_lt_of_le h.2 (by linarith [b.coe_nonneg])⟩
        · exact ⟨le_trans a.coe_nonneg h.1, h.2⟩
    have hdisj : Disjoint (Set.Ico 0 (a : ℝ)) (Set.Ico (a : ℝ) ((a : ℝ) + (b : ℝ))) := by
      rw [Set.disjoint_left]
      intro u h1 h2
      linarith [h1.2, h2.1]
    have hshift : E (Set.Ico (a : ℝ) ((a : ℝ) + (b : ℝ))) =
        E.futureFrom (a : ℝ) (Set.Ico 0 b) := by
      rw [(futureFrom_apply _ _ measurableSet_Ico).1]
      congr 1
      exact (image_nnreal_add_Ico a b).symm
    have hcast : ((a + b : ℝ≥0) : ℝ) = (a : ℝ) + (b : ℝ) := by simp
    have hEeq : E (Set.Ico 0 ((a + b : ℝ≥0) : ℝ)) =
        E (Set.Ico 0 (a : ℝ)) + E.futureFrom (a : ℝ) (Set.Ico 0 b) := by
      have h := congrArg E hunion
      simpa only [hcast, measure_union hdisj measurableSet_Ico, hshift] using h
    have hshift_st : E.futureFrom (a : ℝ) (Set.Ico 0 b) = E (Set.Ico 0 (b : ℝ)) := by
      rw [intensity_futureFrom_eq_of_stationary hX hst a,
        (futureFrom_apply _ 0 measurableSet_Ico).1, image_nnreal_add_zero_Ico]
      rfl
    have hEeq' : E (Set.Ico 0 ((a + b : ℝ≥0) : ℝ)) =
        E (Set.Ico 0 (a : ℝ)) + E (Set.Ico 0 (b : ℝ)) := by
      rw [hEeq, hshift_st]
    have hfin_ab := hfin_Ico (a + b)
    have hfin_a := hfin_Ico a
    have hfin_b := hfin_Ico b
    have hto := congrArg ENNReal.toReal hEeq'
    rw [ENNReal.toReal_add (ne_of_lt hfin_a) (ne_of_lt hfin_b)] at hto
    simpa [H] using hto
  have hHmono : Monotone H := by
    intro a b hab
    have hle : E (Set.Ico 0 (a : ℝ)) ≤ E (Set.Ico 0 (b : ℝ)) :=
      measure_mono (Set.Ico_subset_Ico_right (by exact_mod_cast hab))
    exact ENNReal.toReal_mono (ne_of_lt (hfin_Ico b)) hle
  have hHlin := additive_monotone_eq_mul hHadd hHmono
  have hH1_nonneg : 0 ≤ H 1 := by
    have := hHmono (zero_le_one)
    simpa [hH0] using this
  have hIco_cdf (u : ℝ≥0) : E (Set.Ico 0 (u : ℝ)) = ENNReal.ofReal (H 1 * (u : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (hfin_Ico u))]
    change ENNReal.ofReal (H u) = ENNReal.ofReal (H 1 * (u : ℝ))
    rw [hHlin u]
  have hIco_diff (a b : ℝ≥0) (hab : a < b) :
      E (Set.Ico (a : ℝ) (b : ℝ)) = ENNReal.ofReal (H 1 * ((b : ℝ) - (a : ℝ))) := by
    have hsub : Set.Ico (0 : ℝ) (a : ℝ) ⊆ Set.Ico (0 : ℝ) (b : ℝ) :=
      Set.Ico_subset_Ico_right (by exact_mod_cast le_of_lt hab)
    have hdiff : Set.Ico (a : ℝ) (b : ℝ) =
        Set.Ico (0 : ℝ) (b : ℝ) \ Set.Ico (0 : ℝ) (a : ℝ) := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨le_trans a.coe_nonneg h1, h2⟩, fun h => by linarith [h.2, h1]⟩
      · rintro ⟨⟨h0, h2⟩, hnot⟩
        have ha_le : (a : ℝ) ≤ u := le_of_not_gt (fun hua => hnot ⟨h0, hua⟩)
        exact ⟨ha_le, h2⟩
    rw [hdiff, measure_sdiff hsub measurableSet_Ico.nullMeasurableSet
      (ne_of_lt (hfin_Ico a)), hIco_cdf b, hIco_cdf a]
    rw [← ENNReal.ofReal_sub (H 1 * (b : ℝ)) (mul_nonneg hH1_nonneg a.coe_nonneg)]
    congr 1
    ring
  refine ⟨ENNReal.ofReal (H 1), ENNReal.ofReal_lt_top.ne, ?_⟩
  refine Measure.ext_of_Ico' (E.futureFrom 0) (ENNReal.ofReal (H 1) • lebesgueNNReal) ?_ ?_
  · intro a b hab
    rw [(futureFrom_apply _ 0 measurableSet_Ico).1, image_nnreal_add_zero_Ico]
    have hle : E (Set.Ico (a : ℝ) (b : ℝ)) ≤ E (Set.Icc 0 (b : ℝ)) := by
      apply measure_mono
      intro x hx
      exact ⟨le_trans a.coe_nonneg hx.1, le_of_lt hx.2⟩
    have hlt : E (Set.Icc 0 (b : ℝ)) < ∞ :=
      hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) (b : ℝ))
    exact ne_of_lt (lt_of_le_of_lt hle hlt)
  · intro a b hab
    rw [(futureFrom_apply _ 0 measurableSet_Ico).1, image_nnreal_add_zero_Ico,
      Measure.smul_apply, smul_eq_mul, lebesgueNNReal_apply_Ico, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hab.le,
      hIco_diff a b hab,
      ← ENNReal.ofReal_mul hH1_nonneg]

/-- The image of `[0, t]` in `ℝ≥0` under inclusion into `ℝ` (zero shift). -/
private lemma image_nnreal_add_zero_Icc (t : ℝ≥0) :
    ((fun x : ℝ≥0 => (x : ℝ) + 0) '' Set.Icc 0 t) = Set.Icc (0 : ℝ) (t : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · linarith [x.coe_nonneg]
    · have hx2 : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx.2
      linarith
  · intro hy
    have hy0 : 0 ≤ y := hy.1
    refine ⟨⟨y, hy0⟩, ⟨hy.1, hy.2⟩, ?_⟩
    change y + 0 = y
    ring

/-- Consequences of stationarity: the occupation intensity is a multiple of Lebesgue measure, the
delay cumulative masses equal the tail integrals, and the multiplier is the inverse mean. -/
private lemma stationary_delay_and_intensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (occupationIntensity X P).futureFrom 0 = c • lebesgueNNReal ∧
      (∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
        c * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ∧
      c * (∫⁻ x, ENNReal.ofReal x ∂μ) = 1 ∧
      ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let E := occupationIntensity X P
  obtain ⟨c, hc_top, hI⟩ := stationary_intensity_eq_smul_lebesgue hX hμ hν hpos hst
  have hE_fin : E.IsBoundedlyFinite := by
    simpa [E] using occupationIntensity_isBoundedlyFinite hX hμ hpos
  have hE0 : E (Set.Iio 0) = 0 := by
    simpa [E] using occupationIntensity_Iio_zero hX hμ hν
  have hFdata := cdf_renewalEquation hX hμ hν hE_fin
  let F : ℝ≥0 → ℝ := fun u => (E (Set.Icc 0 (u : ℝ))).toReal
  have hFmeas : Measurable F := hFdata.1
  have hFlocal : IsLocallyBoundedFun F := hFdata.2.1
  have hFeq : ∀ t : ℝ≥0, F t = (ν (Set.Icc 0 (t : ℝ))).toReal + halfLineConv F μ t := hFdata.2.2
  have hofc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top
  have hCDF_E (t : ℝ≥0) : E (Set.Icc 0 (t : ℝ)) = c * ENNReal.ofReal (t : ℝ) := by
    have h := congrArg (fun ρ : Measure ℝ≥0 => ρ (Set.Icc 0 t)) hI
    rw [(futureFrom_apply _ 0 measurableSet_Icc).1, image_nnreal_add_zero_Icc] at h
    rw [Measure.smul_apply, smul_eq_mul, lebesgueNNReal_apply_Icc, tsub_zero, ← ENNReal.ofReal_coe_nnreal] at h
    simpa [E] using h
  have hFlin : F = fun u : ℝ≥0 => c.toReal * (u : ℝ) := by
    funext u
    have hlt : E (Set.Icc 0 (u : ℝ)) < ∞ :=
      hE_fin.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ) (u : ℝ))
    change (E (Set.Icc 0 (u : ℝ))).toReal = c.toReal * (u : ℝ)
    rw [hCDF_E u, ENNReal.toReal_mul, ENNReal.toReal_ofReal u.coe_nonneg]
  have hLreal (t : ℝ≥0) :
      (∫⁻ s in Set.Icc 0 (t : ℝ),
        ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal =
        ∫ s in Set.Icc 0 (t : ℝ), ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ := by
    have h := integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict (Set.Icc 0 (t : ℝ)))
      (f := fun s : ℝ => ((t - s.toNNReal : ℝ≥0) : ℝ))
      (ae_of_all _ fun _ => NNReal.coe_nonneg _)
      ((NNReal.continuous_coe.comp
        (continuous_const.sub continuous_real_toNNReal)).measurable).aestronglyMeasurable
    exact h.symm
  have hhalf_lin (t : ℝ≥0) :
      halfLineConv (fun u : ℝ≥0 => c.toReal * (u : ℝ)) μ t =
        c.toReal * (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal := by
    unfold halfLineConv
    change (∫ s in Set.Icc 0 (t : ℝ), c.toReal * ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) =
      c.toReal * (∫⁻ s in Set.Icc 0 (t : ℝ),
        ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal
    rw [MeasureTheory.integral_const_mul, ← hLreal t]
  have hTL (t : ℝ≥0) :
      (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume).toReal +
        (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ).toReal = (t : ℝ) := by
    have hsum := layerCake_finite hμ t
    have hTle : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≤ ENNReal.ofReal (t : ℝ) :=
      calc
        (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≤
            (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) +
              (∫⁻ s in Set.Icc 0 (t : ℝ),
                ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) := le_self_add
        _ = ENNReal.ofReal (t : ℝ) := hsum
    have hLle : (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≤ ENNReal.ofReal (t : ℝ) :=
      calc
        (∫⁻ s in Set.Icc 0 (t : ℝ),
              ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≤
            (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) +
              (∫⁻ s in Set.Icc 0 (t : ℝ),
                ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) := le_add_self
        _ = ENNReal.ofReal (t : ℝ) := hsum
    have hTne : (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hTle ENNReal.ofReal_lt_top)
    have hLne : (∫⁻ s in Set.Icc 0 (t : ℝ),
          ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hLle ENNReal.ofReal_lt_top)
    have hto := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hTne hLne, ENNReal.toReal_ofReal t.coe_nonneg] at hto
    exact hto
  have hν_cdf_real (t : ℝ≥0) :
      (ν (Set.Icc 0 (t : ℝ))).toReal =
        c.toReal * (∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume).toReal := by
    have hz := hFeq t
    rw [hFlin, hhalf_lin] at hz
    have hto := hTL t
    have h := congrArg (fun x : ℝ => c.toReal * x) hto
    rw [mul_add] at h
    linarith
  have hν_cdf (t : ℝ≥0) :
      ν (Set.Icc 0 (t : ℝ)) =
        c * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume := by
    let Tt : ℝ≥0∞ := ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume
    have hTle : Tt ≤ ENNReal.ofReal (t : ℝ) := by
      have hsum := layerCake_finite hμ t
      calc Tt ≤ Tt + (∫⁻ s in Set.Icc 0 (t : ℝ),
            ENNReal.ofReal ((t - s.toNNReal : ℝ≥0) : ℝ) ∂μ) := le_self_add
        _ = ENNReal.ofReal (t : ℝ) := hsum
    have hTne : Tt ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hTle ENNReal.ofReal_lt_top)
    have hνne : ν (Set.Icc 0 (t : ℝ)) ≠ ⊤ := ne_of_lt (measure_lt_top _ _)
    have hcTne : c * Tt ≠ ⊤ := ENNReal.mul_ne_top hc_top hTne
    have hto : (ν (Set.Icc 0 (t : ℝ))).toReal = (c * Tt).toReal := by
      rw [ENNReal.toReal_mul]
      simpa [Tt] using hν_cdf_real t
    exact (ENNReal.toReal_eq_toReal_iff' hνne hcTne).mp hto
  -- limits as `t → ∞`
  let Tn : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume
  have hmono_T : Monotone Tn := by
    intro m n hmn
    exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hmn))
  have hTend_T : Tendsto Tn atTop (𝓝 M) := by
    simpa [Tn, M] using tendsto_lintegral_Icc_measure_Ioi hμ
  have hsupT : (⨆ n : ℕ, Tn n) = M :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono_T) hTend_T
  have hν_tend : Tendsto (fun n : ℕ => ν (Set.Icc 0 (n : ℝ))) atTop (𝓝 1) := by
    have hmono : Monotone (fun n : ℕ => Set.Icc (0 : ℝ) (n : ℝ)) := by
      intro m n hmn x hx
      exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hmn)⟩
    have hunion : (⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ)) = Set.Ici 0 := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        exact hn.1
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [hunion] at ht
    have hci : ν (Set.Ici (0 : ℝ)) = 1 := by
      have h := measure_add_measure_compl (μ := ν) (s := Set.Iio (0 : ℝ)) measurableSet_Iio
      rw [hν, zero_add, measure_univ] at h
      have hc : (Set.Iio (0 : ℝ))ᶜ = Set.Ici 0 := by ext x; simp
      rwa [hc] at h
    rwa [hci] at ht
  have hmono_ν : Monotone (fun n : ℕ => ν (Set.Icc 0 (n : ℝ))) := by
    intro m n hmn
    apply measure_mono
    exact Set.Icc_subset_Icc le_rfl (by exact_mod_cast hmn)
  have hsupν : (⨆ n : ℕ, ν (Set.Icc 0 (n : ℝ))) = 1 :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono_ν) hν_tend
  have hprod : c * M = 1 := by
    calc
      c * M = c * (⨆ n : ℕ, Tn n) := by rw [hsupT]
      _ = ⨆ n : ℕ, c * Tn n := ENNReal.mul_iSup c Tn
      _ = ⨆ n : ℕ, ν (Set.Icc 0 (n : ℝ)) := by
        apply iSup_congr
        intro n
        let tn : ℝ≥0 := ⟨n, Nat.cast_nonneg n⟩
        have h := hν_cdf tn
        have htcast : ((tn : ℝ≥0) : ℝ) = (n : ℝ) := by
          change ((n : ℝ≥0) : ℝ) = (n : ℝ)
          rfl
        simpa [Tn, htcast] using h.symm
      _ = 1 := hsupν
  have hc_ne0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  have hMfin : M < ∞ := by
    by_contra hnot
    have hMtop : M = ⊤ := top_unique (le_of_not_gt hnot)
    rw [hMtop, ENNReal.mul_top hc_ne0] at hprod
    exact ENNReal.one_ne_top hprod.symm
  exact ⟨c, hc_top, hI, hν_cdf, hprod, by simpa [M] using hMfin⟩

/-- [kallenberg2021], Theorem 12.19 (ii): a stationary renewal process with spacing law `μ` of mean
`m` has intensity `m⁻¹ λ`, and its delay law `ν` satisfies `ν [0, t] = m⁻¹ ∫_0^t μ (s, ∞) ds` for
`t ≥ 0`. -/
theorem occupationIntensity_and_delay_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    (occupationIntensity X P).futureFrom 0 = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal ∧
      ∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
        (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) := by
  obtain ⟨c, _hc_top, hI, hνcdf, hprod, _hfin⟩ :=
    stationary_delay_and_intensity hX hμ hν hpos hst
  have hc_eq : c = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left hprod
  refine ⟨?_, fun t => ?_⟩
  · rw [← hc_eq]
    exact hI
  · rw [← hc_eq]
    exact hνcdf t

/-- A stationary renewal process has finite mean and equilibrium delay. -/
private lemma stationary_implies_eq_equilibriumDelay {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ ∧ ν = μ.equilibriumDelay := by
  obtain ⟨c, _hc_top, _hI, hνcdf, hprod, hfin⟩ :=
    stationary_delay_and_intensity hX hμ hν hpos hst
  have hc_eq : c = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left hprod
  refine ⟨hfin, ?_⟩
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hspec := (equilibriumDelay_spec hμ hpos hfin).2.2 ν hν
  apply hspec.mp
  intro t
  rw [← hc_eq]
  exact hνcdf t

/-- The occupation measure as a measurable function of the path. -/
lemma measurable_path_occupationMeasure :
    Measurable (fun x : ℕ → ℝ => occupationMeasure (fun n y => y n) x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [occupationMeasure, Measure.sum_apply _ hB]
  exact Measurable.tsum fun n =>
    (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (measurable_pi_apply n))

/-- Two processes with the same path law have identically distributed occupation measures. -/
lemma identDistrib_occupationMeasure_of_identDistrib_path {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {X : ℕ → Ω → ℝ} {X' : ℕ → Ω' → ℝ}
    (h : IdentDistrib (fun ω n => X n ω) (fun ω' n => X' n ω') P P') :
    IdentDistrib (occupationMeasure X) (occupationMeasure X') P P' :=
  h.comp measurable_path_occupationMeasure

/-- Two walks based on the same laws have identically distributed paths. -/
lemma identDistrib_path_of_isRandomWalkFrom {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {X' : ℕ → Ω' → ℝ}
    {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hX' : IsRandomWalkFrom X' μ ν P') :
    IdentDistrib (fun ω n => X n ω) (fun ω' n => X' n ω') P P' := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  rcases (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ) (X := X) (P := P) (μ := μ) (ν := ν)).1 hX with
    ⟨_h0, ξ, hξi, hξlaw, hξind, hξsum⟩
  rcases (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ) (X := X') (P := P') (μ := μ) (ν := ν)).1 hX' with
    ⟨_h0', ξ', hξ'i, hξ'law, hξ'ind, hξ'sum⟩
  let ξseq : Ω → ℕ → ℝ := fun ω n => ξ n ω
  let ξseq' : Ω' → ℕ → ℝ := fun ω n => ξ' n ω
  have hξseqm : AEMeasurable ξseq P :=
    aemeasurable_pi_iff.2 fun n => (hξlaw n).aemeasurable
  have hξseq'm : AEMeasurable ξseq' P' :=
    aemeasurable_pi_iff.2 fun n => (hξ'law n).aemeasurable
  have hTXm : AEMeasurable (fun ω => (X 0 ω, ξseq ω)) P :=
    hX.hasLaw_zero.aemeasurable.prodMk hξseqm
  have hTX'm : AEMeasurable (fun ω => (X' 0 ω, ξseq' ω)) P' :=
    hX'.hasLaw_zero.aemeasurable.prodMk hξseq'm
  have hTX : P.map (fun ω => (X 0 ω, ξseq ω)) =
      ν.prod (Measure.infinitePi fun _ : ℕ => μ) := by
    rw [hξind.map_prod_eq_prod_map_map hX.hasLaw_zero.aemeasurable hξseqm, hX.hasLaw_zero.map_eq]
    congr 1
    rw [hξi.map_fun_eq_infinitePi_map₀' (fun n => (hξlaw n).aemeasurable)]
    simp_rw [fun n => (hξlaw n).map_eq]
  have hTX' : P'.map (fun ω => (X' 0 ω, ξseq' ω)) =
      ν.prod (Measure.infinitePi fun _ : ℕ => μ) := by
    rw [hξ'ind.map_prod_eq_prod_map_map hX'.hasLaw_zero.aemeasurable hξseq'm, hX'.hasLaw_zero.map_eq]
    congr 1
    rw [hξ'i.map_fun_eq_infinitePi_map₀' (fun n => (hξ'law n).aemeasurable)]
    simp_rw [fun n => (hξ'law n).map_eq]
  let Φ : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p n => p.1 + ∑ k ∈ Finset.range n, p.2 k
  have hΦm : Measurable Φ := Measurable.of_eval fun n =>
    measurable_fst.add (Finset.measurable_sum _ fun k _ =>
      (measurable_pi_apply k).comp measurable_snd)
  have hpathX_ae : (fun ω n => X n ω) =ᵐ[P] (Φ ∘ fun ω => (X 0 ω, ξseq ω)) := by
    filter_upwards [hξsum] with ω hω
    funext n
    simp only [Function.comp_apply, Φ, ξseq]
    exact hω n
  have hpathX'_ae : (fun ω n => X' n ω) =ᵐ[P'] (Φ ∘ fun ω => (X' 0 ω, ξseq' ω)) := by
    filter_upwards [hξ'sum] with ω hω
    funext n
    simp only [Function.comp_apply, Φ, ξseq']
    exact hω n
  have hmapX : P.map (fun ω n => X n ω) =
      (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map Φ := by
    rw [Measure.map_congr hpathX_ae]
    rw [← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hTXm, hTX]
  have hmapX' : P'.map (fun ω' n => X' n ω') =
      (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map Φ := by
    rw [Measure.map_congr hpathX'_ae]
    rw [← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hTX'm, hTX']
  have hpathXm : AEMeasurable (fun ω n => X n ω) P :=
    aemeasurable_pi_iff.2 fun n => aemeasurable_of_isRandomWalkFrom hX n
  have hpathX'm : AEMeasurable (fun ω' n => X' n ω') P' :=
    aemeasurable_pi_iff.2 fun n => aemeasurable_of_isRandomWalkFrom hX' n
  exact ⟨hpathXm, hpathX'm, hmapX.trans hmapX'.symm⟩

/-- [kallenberg2021], Theorem 12.19 (i) and (ii), for a given renewal process: the renewal process
based on laws `μ`, `ν` on `[0, ∞)`, where `μ` has positive mean, is stationary on `[0, ∞)` iff the
mean is finite and `ν` is the equilibrium delay of `μ`. -/
theorem isStationaryOnHalfLine_iff_eq_equilibriumDelay {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure X) P ↔
      ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ ∧ ν = μ.equilibriumDelay := by
  constructor
  · intro hst
    exact stationary_implies_eq_equilibriumDelay hX hμ hν hpos hst
  · rintro ⟨hfin, hν_eq⟩
    haveI hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
    haveI hνprob : IsProbabilityMeasure ν := by
      rw [hν_eq]
      exact (equilibriumDelay_spec hμ hpos hfin).1
    have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
    have hX_fin : (occupationIntensity X P).IsBoundedlyFinite :=
      occupationIntensity_isBoundedlyFinite hX hμ hpos
    have hX0 : (occupationIntensity X P).futureFrom 0 =
        (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal :=
      futureFrom_occupationIntensity_eq_of_eq_equilibriumDelay hX hμ hν hpos hfin hν_eq
    intro t
    let κ : Ω → ℕ := fun ω => sInf {k | (t : ℝ) ≤ X k ω}
    let Z : ℕ → Ω → ℝ := fun n ω => X (κ ω + n) ω - (t : ℝ)
    let νt : Measure ℝ := P.map fun ω => overshoot (fun n => X n ω) (t : ℝ)
    have hhit : ∀ᵐ ω ∂P, ∃ n, (t : ℝ) ≤ X n ω :=
      ae_exists_le_of_nonneg_step hX hμ hpos (t : ℝ)
    have hZ : IsRandomWalkFrom Z μ νt P := by
      dsimp only [Z, νt, κ]
      exact isRandomWalkFrom_overshoot hX (t := (t : ℝ)) hhit
    have hZm : ∀ n, AEMeasurable (Z n) P := aemeasurable_of_isRandomWalkFrom hZ
    have hZ0_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z 0 ω := by
      filter_upwards [hhit] with ω hω
      have hmem : (t : ℝ) ≤ X (sInf {k | (t : ℝ) ≤ X k ω}) ω := Nat.sInf_mem hω
      simp only [Z, κ, Nat.add_zero]
      linarith
    have hνt_Iio : νt (Set.Iio 0) = 0 := by
      have h1 : νt (Set.Iio (0 : ℝ)) = P (Z 0 ⁻¹' Set.Iio (0 : ℝ)) := by
        rw [← hZ.hasLaw_zero.map_eq]
        exact Measure.map_apply_of_aemeasurable hZ.hasLaw_zero.aemeasurable measurableSet_Iio
      rw [h1]
      have h2 := (MeasureTheory.ae_iff).mp hZ0_nonneg
      convert h2 using 2
      ext ω
      simp
    haveI hνtprob : IsProbabilityMeasure νt := by
      dsimp [νt]
      infer_instance
    have hZ_fin : (occupationIntensity Z P).IsBoundedlyFinite :=
      occupationIntensity_isBoundedlyFinite hZ hμ hpos
    have hZ_ae : ∀ᵐ ω ∂P, (occupationMeasure X ω).futureFrom (t : ℝ) =
        (occupationMeasure Z ω).futureFrom 0 := by
      filter_upwards [hhit] with ω hω
      simpa only [Z, κ] using futureFrom_occupationMeasure_eq (X := X) (ω := ω) (t := (t : ℝ)) hω
    have hZt : (occupationIntensity Z P).futureFrom 0 =
        (occupationIntensity X P).futureFrom (t : ℝ) :=
      futureFrom_occupationIntensity_eq_of_ae_eq hXm hZm hZ_ae
    have hXt : (occupationIntensity X P).futureFrom (t : ℝ) =
        (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal :=
      futureFrom_occupationIntensity_eq_inv_smul_of_eq_equilibriumDelay hX hμ hν hpos hfin hν_eq t
    have hIeq : (occupationIntensity X P).futureFrom 0 =
        (occupationIntensity Z P).futureFrom 0 := by
      rw [hZt, hXt, hX0]
    have hdelay : ν = νt :=
      delay_eq_of_intensity_futureFrom_eq hX hμ hν hνprob hX_fin hZ hνt_Iio hνtprob hZ_fin hIeq
    have hZ' : IsRandomWalkFrom Z μ ν P := by
      simpa [hdelay] using hZ
    have hpath : IdentDistrib (fun ω n => Z n ω) (fun ω n => X n ω) P P :=
      identDistrib_path_of_isRandomWalkFrom hZ' hX
    have hocc : IdentDistrib (occupationMeasure Z) (occupationMeasure X) P P :=
      identDistrib_occupationMeasure_of_identDistrib_path hpath
    have hocc0 : IdentDistrib (fun ω => (occupationMeasure Z ω).futureFrom 0)
        (fun ω => (occupationMeasure X ω).futureFrom 0) P P :=
      hocc.comp (measurable_futureFrom 0)
    have hcongr : IdentDistrib (fun ω => (occupationMeasure X ω).futureFrom (t : ℝ))
        (fun ω => (occupationMeasure Z ω).futureFrom 0) P P :=
      { aemeasurable_fst := aemeasurable_occupationMeasure_futureFrom hXm (t : ℝ)
        aemeasurable_snd := aemeasurable_occupationMeasure_futureFrom hZm 0
        map_eq := Measure.map_congr hZ_ae }
    exact hcongr.trans hocc0

/-- [kallenberg2021], Theorem 12.19 (ii), uniqueness: two stationary renewal processes with the same
spacing law `μ` have the same law, as random measures. The delays are any variables with values in
`[0, ∞)`, independent of the spacings. -/
theorem identDistrib_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X' : ℕ → Ω' → ℝ} {ν' : Measure ℝ}
    (hX' : IsRandomWalkFrom X' μ ν' P') (hν' : ν' (Set.Iio 0) = 0)
    (hst' : IsStationaryOnHalfLine (occupationMeasure X') P') :
    IdentDistrib (occupationMeasure X) (occupationMeasure X') P P' := by
  have hν_eq := (stationary_implies_eq_equilibriumDelay hX hμ hν hpos hst).2
  have hν'_eq := (stationary_implies_eq_equilibriumDelay hX' hμ hν' hpos hst').2
  have hνν' : ν = ν' := hν_eq.trans hν'_eq.symm
  have hX'' : IsRandomWalkFrom X' μ ν P' := by
    have := hX'
    rwa [← hνν'] at this
  exact identDistrib_occupationMeasure_of_identDistrib_path
    (identDistrib_path_of_isRandomWalkFrom hX hX'')

/-- A random walk becomes a walk based on `μ` and the Dirac mass at `0`. -/
private lemma isRandomWalkFrom_dirac_zero_of_isRandomWalk {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsRandomWalk X P) (hlaw : HasLaw (X 1) μ P) :
    IsRandomWalkFrom X μ (Measure.dirac 0) P := by
  have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := X) (P := P)).1 hX
  rwa [hlaw.map_eq] at h

/-- Composing a walk with a measure-preserving map preserves the law of its path. -/
private lemma identDistrib_path_comp_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {X : ℕ → Ω → ℝ}
    (hXm : ∀ n, AEMeasurable (X n) P) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    IdentDistrib (fun ω' n => X n (π ω')) (fun ω n => X n ω) P' P := by
  have hpath_m_P : AEMeasurable (fun ω n => X n ω) P := aemeasurable_pi_iff.2 hXm
  have hpath_m_P' : AEMeasurable (fun ω' n => X n (π ω')) P' :=
    hpath_m_P.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving
  refine ⟨hpath_m_P', hpath_m_P, ?_⟩
  have hg : AEMeasurable (fun ω n => X n ω) (P'.map π) := by rwa [hπ.map_eq]
  calc
    P'.map (fun ω' n => X n (π ω'))
        = P'.map ((fun ω n => X n ω) ∘ π) := rfl
    _ = (P'.map π).map (fun ω n => X n ω) :=
      (AEMeasurable.map_map_of_aemeasurable hg hπ.aemeasurable).symm
    _ = P.map (fun ω n => X n ω) := by rw [hπ.map_eq]

/-- Adding an independent initial variable to a walk starting at `0` gives a walk with initial law
the law of that variable. -/
private lemma isRandomWalkFrom_add_of_indep {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {αf : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hY : IsRandomWalkFrom Y μ (Measure.dirac 0) P)
    (hαm : AEMeasurable αf P) (hind : IndepFun αf (fun ω n => Y n ω) P) :
    IsRandomWalkFrom (fun n ω => αf ω + Y n ω) μ (P.map αf) P := by
  let X' : ℕ → Ω → ℝ := fun n ω => αf ω + Y n ω
  have hY0 : Y 0 =ᵐ[P] fun _ => (0 : ℝ) :=
    (hasLaw_dirac_iff).1 hY.hasLaw_zero
  rcases (isRandomWalkFrom_iff_exists_iid_sum (X := Y) (P := P) (μ := μ)
      (ν := Measure.dirac 0)).1 hY with
    ⟨_h0, ξ, hξi, hξlaw, _hξind0, hsumY⟩
  have hYsum : ∀ᵐ ω ∂P, ∀ n, Y n ω = ∑ k ∈ Finset.range n, ξ k ω := by
    filter_upwards [hY0, hsumY] with ω h0 hs n
    rw [hs n, h0]
    ring
  let D : (ℕ → ℝ) → (ℕ → ℝ) := fun y n => y (n + 1) - y n
  have hD : Measurable D :=
    Measurable.of_eval fun n => (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  have hinc : IndepFun αf (fun ω n => Y (n + 1) ω - Y n ω) P := by
    have := hind.comp measurable_id hD
    simpa [Function.comp_def, D] using this
  have hξeq : (fun ω n => Y (n + 1) ω - Y n ω) =ᵐ[P] (fun ω n => ξ n ω) := by
    filter_upwards [hYsum] with ω hω
    funext n
    rw [hω (n + 1), hω n, Finset.sum_range_succ]
    ring
  have hindξ : IndepFun αf (fun ω n => ξ n ω) P :=
    hinc.congr (EventuallyEq.refl _ _) hξeq
  have hαlaw : HasLaw αf (P.map αf) P := ⟨hαm, rfl⟩
  have hX'0eq : X' 0 =ᵐ[P] αf := by
    filter_upwards [hY0] with ω hω
    simp [X', hω]
  have hX'0law : HasLaw (X' 0) (P.map αf) P := hαlaw.congr hX'0eq
  have hindX' : IndepFun (X' 0) (fun ω n => ξ n ω) P :=
    hindξ.congr hX'0eq.symm (EventuallyEq.refl _ _)
  have hsumX' : ∀ᵐ ω ∂P, ∀ n, X' n ω = X' 0 ω + ∑ k ∈ Finset.range n, ξ k ω := by
    filter_upwards [hY0, hYsum] with ω h0 hω n
    simp only [X']
    rw [hω n, h0]
    ring
  exact (isRandomWalkFrom_iff_exists_iid_sum (X := X') (P := P) (μ := μ)
    (ν := P.map αf)).2 ⟨hX'0law, ξ, hξi, hξlaw, hindX', hsumX'⟩

/-- Adding a constant to every coordinate of a process adds a Dirac mass to its occupation measure.
-/
private lemma occupationMeasure_add_const {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (a : ℝ) :
    occupationMeasure (fun n ω' => a + X n ω') ω =
      (Measure.dirac a).conv (occupationMeasure X ω) := by
  haveI : SFinite (occupationMeasure X ω) := by
    change SFinite (Measure.sum fun n => Measure.dirac (X n ω))
    infer_instance
  rw [Measure.dirac_conv]
  rw [occupationMeasure, occupationMeasure, Measure.map_sum (measurable_const_add a).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_dirac' (measurable_const_add a)]

/-- [kallenberg2021], Theorem 12.19 (i): on an extension of the probability space there is a delay
`α ≥ 0`, independent of the walk `X` started at `0` with step law `μ` on `[0, ∞)`, such that the
delayed occupation measure is stationary on `[0, ∞)`, iff `μ` has finite mean. -/
theorem exists_stationary_delay_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsRandomWalk X P) (hlaw : HasLaw (X 1) μ P) (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
        (∀ᵐ ω ∂P', 0 ≤ α ω) ∧ IndepFun α (fun ω n ↦ X n (π ω)) P' ∧
        IsStationaryOnHalfLine (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P') ↔
      ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ := by
  constructor
  · rintro ⟨Ω', m', P', π, α, hP', hmp, _hsurj, hαm, hαnn, hind, hstat⟩
    haveI hμprob : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.1 inferInstance
    have hXm : ∀ n, AEMeasurable (X n) P :=
      Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
    have hXfrom0 : IsRandomWalkFrom X μ (Measure.dirac 0) P :=
      isRandomWalkFrom_dirac_zero_of_isRandomWalk hX hlaw
    let Y : ℕ → Ω' → ℝ := fun n ω => X n (π ω)
    have hYpath : IdentDistrib (fun ω n => Y n ω) (fun ω n => X n ω) P' P :=
      identDistrib_path_comp_measurePreserving hXm hmp
    have hYfrom0 : IsRandomWalkFrom Y μ (Measure.dirac 0) P' :=
      isRandomWalkFrom_of_identDistrib_path hYpath hXfrom0
    let X' : ℕ → Ω' → ℝ := fun n ω => α ω + Y n ω
    have hX'from : IsRandomWalkFrom X' μ (P'.map α) P' :=
      isRandomWalkFrom_add_of_indep hYfrom0 hαm hind
    have hst' : IsStationaryOnHalfLine (occupationMeasure X') P' := by
      have hfun : occupationMeasure X' =
          fun ω => (Measure.dirac (α ω)).conv (occupationMeasure X (π ω)) := by
        funext ω
        have h := occupationMeasure_add_const (fun n ω' => X n (π ω')) ω (α ω)
        simp only [X', Y, occupationMeasure] at h ⊢
        exact h
      rw [hfun]
      exact hstat
    have hν0 : (P'.map α) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hαm measurableSet_Iio]
      have h2 := (MeasureTheory.ae_iff).mp hαnn
      convert h2 using 2
      ext ω
      simp
    exact (stationary_implies_eq_equilibriumDelay hX'from hμ hν0 hpos hst').1
  · intro hfin
    haveI hμprob : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.1 inferInstance
    let ν : Measure ℝ := μ.equilibriumDelay
    have hνspec := equilibriumDelay_spec hμ hpos hfin
    haveI hνprob : IsProbabilityMeasure ν := by dsimp [ν]; exact hνspec.1
    have hν0 : ν (Set.Iio 0) = 0 := by dsimp [ν]; exact hνspec.2.1
    let P' : Measure (Ω × ℝ) := P.prod ν
    let π : Ω × ℝ → Ω := Prod.fst
    let α : Ω × ℝ → ℝ := Prod.snd
    haveI hP'prob : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
    have hmp : MeasurePreserving π P' P := by
      dsimp [π, P']
      exact measurePreserving_fst
    have hsurj : Function.Surjective π := by
      dsimp [π]
      exact Prod.fst_surjective
    have hαm : AEMeasurable α P' := by
      dsimp [α]
      exact measurable_snd.aemeasurable
    have hαnn : ∀ᵐ ω ∂P', 0 ≤ α ω := by
      have hbadν : ν {y : ℝ | ¬ 0 ≤ y} = 0 :=
        (MeasureTheory.ae_iff).mp (ae_nonneg_of_measure_Iio_eq_zero hν0)
      have hset : {p : Ω × ℝ | ¬ 0 ≤ α p} = Set.univ ×ˢ {y : ℝ | ¬ 0 ≤ y} := by
        ext p
        simp [α]
      have hbad : P' {p : Ω × ℝ | ¬ 0 ≤ α p} = 0 := by
        rw [hset]
        change (P.prod ν) (Set.univ ×ˢ {y : ℝ | ¬ 0 ≤ y}) = 0
        rw [Measure.prod_prod, measure_univ, one_mul, hbadν]
      exact (MeasureTheory.ae_iff).mpr hbad
    have hXm : ∀ n, AEMeasurable (X n) P :=
      Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
    have hXfrom0 : IsRandomWalkFrom X μ (Measure.dirac 0) P :=
      isRandomWalkFrom_dirac_zero_of_isRandomWalk hX hlaw
    let Y : ℕ → Ω × ℝ → ℝ := fun n ω => X n (π ω)
    have hYpath : IdentDistrib (fun ω n => Y n ω) (fun ω n => X n ω) P' P :=
      identDistrib_path_comp_measurePreserving hXm hmp
    have hYfrom0 : IsRandomWalkFrom Y μ (Measure.dirac 0) P' :=
      isRandomWalkFrom_of_identDistrib_path hYpath hXfrom0
    have hind : IndepFun α (fun ω n => Y n ω) P' := by
      have hY : AEMeasurable (fun ω n => X n ω) P := aemeasurable_pi_iff.2 hXm
      have hind0 : IndepFun (fun p : Ω × ℝ => (fun ω n => X n ω) p.1)
          (fun p : Ω × ℝ => p.2) (P.prod ν) := by
        simpa using (indepFun_prod₀ (μ := P) (ν := ν) (X := fun ω n => X n ω)
          (Y := id) hY measurable_id.aemeasurable)
      simpa [α, Y, π, P'] using hind0.symm
    let X' : ℕ → Ω × ℝ → ℝ := fun n ω => α ω + Y n ω
    have hX'from : IsRandomWalkFrom X' μ (P'.map α) P' :=
      isRandomWalkFrom_add_of_indep hYfrom0 hαm hind
    have hmapα : P'.map α = ν := by
      dsimp [P', α]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hX'fromν : IsRandomWalkFrom X' μ ν P' := by
      rwa [hmapα] at hX'from
    have hst' : IsStationaryOnHalfLine (occupationMeasure X') P' :=
      (isStationaryOnHalfLine_iff_eq_equilibriumDelay hX'fromν hμ hν0 hpos).2
        ⟨hfin, by dsimp [ν]⟩
    refine ⟨Ω × ℝ, inferInstance, P', π, α, ?_, hmp, hsurj, hαm, hαnn, hind, ?_⟩
    · exact hP'prob
    · have hfun : occupationMeasure X' =
          fun ω => (Measure.dirac (α ω)).conv (occupationMeasure X (π ω)) := by
        funext ω
        have h := occupationMeasure_add_const (fun n ω' => X n (π ω')) ω (α ω)
        simp only [X', Y, occupationMeasure] at h ⊢
        exact h
      rw [← hfun]
      exact hst'

end Kallenberg.Internal.Renewal
