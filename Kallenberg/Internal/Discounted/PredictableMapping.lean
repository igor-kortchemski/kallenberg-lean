/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.Integrand
public import Kallenberg.Internal.Discounted.Existence
public import Kallenberg.Internal.Discounted.FundamentalMartingale
public import Kallenberg.Internal.Discounted.Products
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results ([kallenberg2021], 10.27)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

set_option linter.style.longFile 0
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section C10MapHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The centered indicator process `1 {Y ∈ B} - μ B` used in the proof of
[kallenberg2021], Theorem 10.27. -/
noncomputable def mapNode_centeredIndicator {K S : Type*} [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) (B : Set S) : ℝ≥0 → Ω → K → ℝ :=
  fun t ω x ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) (Y t ω x) - (μ B).toReal

/-- The centered indicator process is bounded by `1` for a probability measure `μ`. -/
private lemma mapNode_centeredIndicator_abs_le_one {K S : Type*} [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ] (B : Set S)
    (t : ℝ≥0) (ω : Ω) (x : K) :
    |mapNode_centeredIndicator Y μ B t ω x| ≤ 1 := by
  classical
  have hμB : 0 ≤ (μ B).toReal ∧ (μ B).toReal ≤ 1 := by
    constructor
    · exact ENNReal.toReal_nonneg
    · rw [← ENNReal.toReal_one]
      refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
      simpa using measure_mono (μ := μ) (Set.subset_univ B)
  simp only [mapNode_centeredIndicator]
  by_cases hx : Y t ω x ∈ B
  · rw [Set.indicator_of_mem hx]
    rw [abs_le]
    constructor <;> linarith [hμB.1, hμB.2]
  · rw [Set.indicator_of_notMem hx]
    rw [abs_le]
    constructor <;> linarith [hμB.1, hμB.2]

/-- The centered indicator process is predictable on marks. -/
private lemma mapNode_centeredIndicator_isPredictableOnMarks {K S : Type*} [MeasurableSpace K] [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hB : MeasurableSet B) :
    IsPredictableOnMarks 𝓕 (mapNode_centeredIndicator Y μ B) := by
  classical
  have hind : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × K ↦
        B.indicator (fun _ : S ↦ (1 : ℝ)) (Y p.1.1 p.1.2 p.2) :=
    measurable_const.indicator (hB.preimage hY)
  exact hind.sub measurable_const

/-- The pathwise bound behind [kallenberg2021], Theorem 10.27: if the image of a measure `ν` under
a map `Y` is dominated by the probability measure `μ`, then the centered indicator integral over
`(0, t]` is bounded in absolute value by the remaining mass `Z_t`. -/
private lemma mapNode_centeredIndicator_markedIntegral_abs_le
    {K S : Type*} [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ]
    (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω} {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ)
    (hνle : ζ ω Set.univ ≤ 1) (t : ℝ≥0) :
    |markedIntegral (mapNode_centeredIndicator Y μ B) ζ t ω| ≤ survivalProcess ζ t ω := by
  classical
  let ν : Measure (ℝ≥0 × K) := ζ ω
  let φ : ℝ≥0 × K → S := fun q ↦ Y q.1 ω q.2
  let Bpre : Set (ℝ≥0 × K) := φ ⁻¹' B
  let T : Set (ℝ≥0 × K) := Set.Ioc 0 t ×ˢ Set.univ
  let c : ℝ := (μ B).toReal
  let Z : ℝ := survivalProcess ζ t ω
  have hT : MeasurableSet T := measurableSet_Ioc.prod MeasurableSet.univ
  have hBpre : MeasurableSet Bpre := hB.preimage hφ
  have hνfin : ν Set.univ < ∞ := hνle.trans_lt ENNReal.one_lt_top
  letI instFinite : IsFiniteMeasure ν := ⟨hνfin⟩
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c ≤ 1 := by
    rw [show c = (μ B).toReal from rfl, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
    simpa using measure_mono (μ := μ) (Set.subset_univ B)
  have hZdef : Z = 1 - ν.real T := by
    simp [Z, ν, T, survivalProcess, markProcess, Measure.real]
  have hνrealS_le1 : ν.real T ≤ 1 := by
    have h1 : ν.real T ≤ ν.real Set.univ := measureReal_mono (μ := ν) (Set.subset_univ T)
    have h2 : ν.real Set.univ = (ν Set.univ).toReal := rfl
    have h3 : (ν Set.univ).toReal ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top hνle
    simpa using h1.trans (h2.trans_le h3)
  have hνrealS_nonneg : 0 ≤ ν.real T := measureReal_nonneg
  have hZnonneg : 0 ≤ Z := by linarith [hZdef, hνrealS_le1]
  have hZle1 : Z ≤ 1 := by linarith [hZdef, hνrealS_nonneg]
  have hcomp : (fun q : ℝ≥0 × K ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) (φ q)) =
      Bpre.indicator (fun _ : ℝ≥0 × K ↦ (1 : ℝ)) := by
    funext q
    rw [← Set.indicator_comp_right φ (g := fun _ : S ↦ (1 : ℝ)) (x := q)]
    simp [Bpre, Function.comp_def]
  have hmain : markedIntegral (mapNode_centeredIndicator Y μ B) ζ t ω =
      ν.real (T ∩ Bpre) - ν.real T * c := by
    unfold markedIntegral
    change ∫ q in T, mapNode_centeredIndicator Y μ B q.1 ω q.2 ∂ν =
      ν.real (T ∩ Bpre) - ν.real T * c
    have hfun : (fun q : ℝ≥0 × K ↦ mapNode_centeredIndicator Y μ B q.1 ω q.2) =
        fun q : ℝ≥0 × K ↦ Bpre.indicator (fun _ : ℝ≥0 × K ↦ (1 : ℝ)) q - c := by
      funext q
      simp only [mapNode_centeredIndicator, c]
      exact congrArg (· - c) (congrFun hcomp q)
    rw [hfun, integral_sub ((integrable_const (1 : ℝ)).indicator hBpre).restrict
      (integrable_const c).restrict]
    rw [setIntegral_indicator hBpre, setIntegral_one_eq_measureReal, setIntegral_const, smul_eq_mul]
  have hνBpre : ν Bpre ≤ μ B := by
    calc ν Bpre = (ν.map φ) B := (Measure.map_apply hφ hB).symm
      _ ≤ μ B := (Measure.le_iff.mp hmap) B hB
  have hq_le : ν.real (T ∩ Bpre) ≤ c := by
    have h₁ : ν (T ∩ Bpre) ≤ μ B := (measure_mono (Set.inter_subset_right)).trans hνBpre
    exact ENNReal.toReal_mono (measure_ne_top μ B) h₁
  have hBprec_le : ν Bpreᶜ ≤ μ Bᶜ := by
    have hpre : Bpreᶜ = φ ⁻¹' Bᶜ := Set.preimage_compl
    rw [hpre]
    calc ν (φ ⁻¹' Bᶜ) = (ν.map φ) Bᶜ := (Measure.map_apply hφ hB.compl).symm
      _ ≤ μ Bᶜ := (Measure.le_iff.mp hmap) Bᶜ hB.compl
  have hBprec_real : ν.real Bpreᶜ ≤ 1 - c := by
    have h1 : ν.real Bpreᶜ ≤ (μ Bᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ Bᶜ) hBprec_le
    have h2 : (μ Bᶜ).toReal = 1 - c := by
      change μ.real Bᶜ = 1 - c
      rw [measureReal_compl (μ := μ) hB, probReal_univ]
      rfl
    linarith
  have hq_ge : ν.real T - (1 - c) ≤ ν.real (T ∩ Bpre) := by
    have hsum : ν.real (Bpre ∩ T) + ν.real (Bpreᶜ ∩ T) = ν.real T := by
      have h := measureReal_add_measureReal_compl (μ := ν.restrict T) hBpre
      rw [measureReal_restrict_apply (μ := ν) (s := T) (t := Bpre) hBpre,
        measureReal_restrict_apply (μ := ν) (s := T) (t := Bpreᶜ) hBpre.compl,
        measureReal_restrict_apply_univ] at h
      exact h
    have hcomm : ν.real (T ∩ Bpre) = ν.real (Bpre ∩ T) := by rw [Set.inter_comm]
    have hle : ν.real (Bpreᶜ ∩ T) ≤ 1 - c :=
      (measureReal_mono (μ := ν) (s₁ := Bpreᶜ ∩ T) (s₂ := Bpreᶜ)
        Set.inter_subset_left (by finiteness)).trans hBprec_real
    linarith
  rw [hmain]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [hq_ge, hZdef, hc0, hc1, hZnonneg]
  · nlinarith [hq_le, hZdef, hc0, hc1, hZnonneg]

/-- The discounted integrand of a centered indicator is bounded by `2` where the image of `ζ` is
dominated by `μ`. -/
private lemma mapNode_centeredIndicator_discountedIntegrand_abs_le
    {K S : Type*} [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ]
    (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω} {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ)
    (hνle : ζ ω Set.univ ≤ 1) (t : ℝ≥0) (x : K) :
    |discountedIntegrand (mapNode_centeredIndicator Y μ B) ζ t ω x| ≤ 2 := by
  let Z : ℝ := survivalProcess ζ t ω
  let m : ℝ := markedIntegral (mapNode_centeredIndicator Y μ B) ζ t ω
  have hm : |m| ≤ Z :=
    mapNode_centeredIndicator_markedIntegral_abs_le (Y := Y) (μ := μ) (ζ := ζ) (ω := ω)
      (B := B) hB hφ hmap hνle t
  have hZnonneg : 0 ≤ Z := survivalProcess_nonneg_of_measure_univ_le_one (ζ := ζ) ω hνle t
  have hV : |mapNode_centeredIndicator Y μ B t ω x| ≤ 1 :=
    mapNode_centeredIndicator_abs_le_one (Y := Y) (μ := μ) B t ω x
  have hprod : |Z⁻¹ * m| ≤ 1 := by
    by_cases hZ0 : Z = 0
    · rw [hZ0, inv_zero, zero_mul, abs_zero]
      norm_num
    · have hZpos : 0 < Z := lt_of_le_of_ne hZnonneg (Ne.symm hZ0)
      rw [abs_mul, abs_inv, abs_of_pos hZpos]
      calc Z⁻¹ * |m| ≤ Z⁻¹ * Z := by gcongr
        _ = 1 := inv_mul_cancel₀ hZ0
  change |mapNode_centeredIndicator Y μ B t ω x + Z⁻¹ * m| ≤ 2
  calc |mapNode_centeredIndicator Y μ B t ω x + Z⁻¹ * m|
      ≤ |mapNode_centeredIndicator Y μ B t ω x| + |Z⁻¹ * m| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hV hprod
    _ = 2 := by norm_num

/-- If `Z_∞ = 0`, the full integral of a centered indicator against `ζ` vanishes. -/
private lemma mapNode_centeredIndicator_integral_eq_zero_of_terminalSurvival_eq_zero
    {K S : Type*} [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ]
    (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω} {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ)
    (hνle : ζ ω Set.univ ≤ 1)
    (hνzero : ζ ω ({0} ×ˢ Set.univ) = 0)
    (hterm : terminalSurvival ζ ω = 0) :
    ∫ p : ℝ≥0 × K, mapNode_centeredIndicator Y μ B p.1 ω p.2 ∂ζ ω = 0 := by
  classical
  let ν : Measure (ℝ≥0 × K) := ζ ω
  let V : ℝ≥0 × K → ℝ := fun p ↦ mapNode_centeredIndicator Y μ B p.1 ω p.2
  have hνfin : ν Set.univ < ∞ := hνle.trans_lt ENNReal.one_lt_top
  letI instFinite : IsFiniteMeasure ν := ⟨hνfin⟩
  have hV_meas : Measurable V := by
    have hBi : Measurable (fun x : S ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) x) :=
      measurable_const.indicator hB
    exact (hBi.comp hφ).sub measurable_const
  have hVint : Integrable V ν := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable 1 ?_
    filter_upwards with p
    simpa [V, Real.norm_eq_abs] using
      mapNode_centeredIndicator_abs_le_one (Y := Y) (μ := μ) B p.1 ω p.2
  have hνuniv : ν Set.univ = 1 := by
    have hto : (ν Set.univ).toReal = 1 := by
      have h : (1 : ℝ) - (ζ ω Set.univ).toReal = 0 := by
        simpa [terminalSurvival] using hterm
      change (ζ ω Set.univ).toReal = 1
      linarith
    calc ν Set.univ = ENNReal.ofReal ((ν Set.univ).toReal) :=
          (ENNReal.ofReal_toReal (ne_of_lt hνfin)).symm
      _ = 1 := by rw [hto]; simp
  have hbound : ∀ t : ℝ≥0, |∫ p, V p ∂ν| ≤ 2 * survivalProcess ζ t ω := by
    intro t
    let T : Set (ℝ≥0 × K) := Set.Ioc 0 t ×ˢ Set.univ
    have hT : MeasurableSet T := measurableSet_Ioc.prod MeasurableSet.univ
    have hVabs_bound : |∫ p in T, V p ∂ν| ≤ survivalProcess ζ t ω := by
      simpa only [markedIntegral, V, ν, T] using
        mapNode_centeredIndicator_markedIntegral_abs_le (Y := Y) (μ := μ) (ζ := ζ) (ω := ω)
          (B := B) hB hφ hmap hνle t
    have hTreal : ν.real Tᶜ = survivalProcess ζ t ω := by
      have hZdef : survivalProcess ζ t ω = 1 - ν.real T := by
        simp [ν, T, survivalProcess, markProcess, Measure.real]
      have hcomp := measureReal_compl (μ := ν) hT
      have hνreal_univ : ν.real Set.univ = 1 := by
        change (ν Set.univ).toReal = 1
        rw [hνuniv]
        simp
      linarith
    have hInt_compl : |∫ p in Tᶜ, V p ∂ν| ≤ survivalProcess ζ t ω := by
      have h1 : |∫ p in Tᶜ, V p ∂ν| ≤ ∫ p in Tᶜ, |V p| ∂ν := abs_integral_le_integral_abs
      have h2 : ∫ p in Tᶜ, |V p| ∂ν ≤ ∫ p in Tᶜ, (1 : ℝ) ∂ν := by
        refine setIntegral_mono_on hVint.norm.restrict (integrable_const 1).restrict hT.compl ?_
        intro p _
        simpa [V, Real.norm_eq_abs] using
          mapNode_centeredIndicator_abs_le_one (Y := Y) (μ := μ) B p.1 ω p.2
      rw [setIntegral_one_eq_measureReal, hTreal] at h2
      exact h1.trans h2
    have hsplit := integral_add_compl (μ := ν) (s := T) (f := V) hT hVint
    calc |∫ p, V p ∂ν| = |∫ p in T, V p ∂ν + ∫ p in Tᶜ, V p ∂ν| := by rw [← hsplit]
      _ ≤ |∫ p in T, V p ∂ν| + |∫ p in Tᶜ, V p ∂ν| := abs_add_le _ _
      _ ≤ survivalProcess ζ t ω + survivalProcess ζ t ω := add_le_add hVabs_bound hInt_compl
      _ = 2 * survivalProcess ζ t ω := by ring
  have hZtend : Tendsto (fun t : ℝ≥0 ↦ survivalProcess ζ t ω) atTop (𝓝 0) := by
    have hcad := isCadlag_survivalProcess (τ := fun _ : Ω ↦ (⊤ : WithTop ℝ≥0))
      (ζ := ζ) (ω := ω) hνfin hνzero
    simpa [hterm] using hcad.2.2.1
  have h2Z : Tendsto (fun t : ℝ≥0 ↦ 2 * survivalProcess ζ t ω) atTop (𝓝 0) := by
    have h := hZtend.const_mul 2
    simpa using h
  have hlim : |∫ p, V p ∂ν| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h2Z hbound
  have hzero : |∫ p, V p ∂ν| = 0 := le_antisymm hlim (abs_nonneg _)
  simpa [V, ν] using abs_eq_zero.mp hzero

section C10MapHypotheses

variable {K S : Type*} [MeasurableSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → K} {η ζ : Ω → Measure (ℝ≥0 × K)}

/-- The centered indicator process is integrable against `ζ` almost surely. -/
private lemma mapNode_centeredIndicator_integrable_zeta
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × K ↦ mapNode_centeredIndicator Y μ B q.1 ω q.2) (ζ ω) := by
  filter_upwards [hζ.measure_univ_le_one] with ω hνle
  letI instFinite : IsFiniteMeasure (ζ ω) := ⟨hνle.trans_lt ENNReal.one_lt_top⟩
  have hVpred := mapNode_centeredIndicator_isPredictableOnMarks (𝓕 := 𝓕) Y μ hY hB
  have hmeas := measurable_prodMk_of_isPredictableOnMarks hVpred ω
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with q
  simpa [Real.norm_eq_abs] using
    mapNode_centeredIndicator_abs_le_one (Y := Y) (μ := μ) B q.1 ω q.2

/-- The full centered indicator integral vanishes when `Z_∞ = 0`, almost surely. -/
private lemma mapNode_centeredIndicator_terminal_zero
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ) :
    ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 →
      ∫ p : ℝ≥0 × K, mapNode_centeredIndicator Y μ B p.1 ω p.2 ∂ζ ω = 0 := by
  filter_upwards [hζ.measure_univ_le_one, hle] with ω hνle hmap
  intro hterm
  have hφ := measurable_prodMk_of_isPredictableOnMarks hY ω
  have hνzero := hζ.isMarkedRandomMeasure.measure_zero ω
  exact mapNode_centeredIndicator_integral_eq_zero_of_terminalSurvival_eq_zero
    (Y := Y) (μ := μ) (ζ := ζ) (ω := ω) (B := B) hB hφ hmap hνle hνzero hterm

/-- The discounted integrand evaluated at `(τ, χ)` is integrable when the image of `ζ` is
dominated by `μ`. -/
private lemma mapNode_centeredIndicator_discountedIntegrand_integrable
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ) :
    Integrable (valueAtPair (discountedIntegrand (mapNode_centeredIndicator Y μ B) ζ) τ χ) P := by
  let V : ℝ≥0 → Ω → K → ℝ := mapNode_centeredIndicator Y μ B
  have hVpred : IsPredictableOnMarks 𝓕 V :=
    mapNode_centeredIndicator_isPredictableOnMarks (𝓕 := 𝓕) Y μ hY hB
  have hpredU : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) hζ hVpred
  have hMeasPred : Measurable (valueAtPair (predictableDiscountedIntegrand V ζ) τ χ) :=
    measurable_valueAtPair_of_isPredictableOnMarks h𝓕 hη hpredU hfin
  have hIntV : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × K ↦ V p.1 ω p.2) (ζ ω) :=
    mapNode_centeredIndicator_integrable_zeta hζ Y μ hY hB
  have hEq : valueAtPair (predictableDiscountedIntegrand V ζ) τ χ =ᵐ[P]
      valueAtPair (discountedIntegrand V ζ) τ χ := by
    filter_upwards [hIntV] with ω hω
    unfold valueAtPair
    exact predictableDiscountedIntegrand_eq_discountedIntegrand hVpred hω ((τ ω).untopD 0) (χ ω)
  have hASM : AEStronglyMeasurable (valueAtPair (discountedIntegrand V ζ) τ χ) P :=
    hMeasPred.aestronglyMeasurable.congr hEq
  have hBound : ∀ᵐ ω ∂P, ‖valueAtPair (discountedIntegrand V ζ) τ χ ω‖ ≤ 2 := by
    filter_upwards [hle, hζ.measure_univ_le_one] with ω hmap hνle
    have hφ := measurable_prodMk_of_isPredictableOnMarks hY ω
    have h := mapNode_centeredIndicator_discountedIntegrand_abs_le (Y := Y) (μ := μ) (ζ := ζ)
      (ω := ω) (B := B) hB hφ hmap hνle ((τ ω).untopD 0) (χ ω)
    simpa [V, valueAtPair, Real.norm_eq_abs] using h
  exact Integrable.of_bound hASM 2 hBound

/-- The moment of a centered indicator at `(τ, χ)` is finite for every nonnegative exponent. -/
private lemma mapNode_centeredIndicator_moment
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S}
    (p : ℝ) (hp : 0 ≤ p) :
    ∫⁻ ω, ‖valueAtPair (mapNode_centeredIndicator Y μ B) τ χ ω‖ₑ ^ p ∂P < ∞ := by
  have h1 : ∀ᵐ ω ∂P, ‖valueAtPair (mapNode_centeredIndicator Y μ B) τ χ ω‖ₑ ^ p ≤ 1 := by
    filter_upwards with ω
    have hnorm : ‖valueAtPair (mapNode_centeredIndicator Y μ B) τ χ ω‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [valueAtPair] using
        mapNode_centeredIndicator_abs_le_one (Y := Y) (μ := μ) B ((τ ω).untopD 0) ω (χ ω)
    exact ENNReal.rpow_le_one hnorm hp
  have hle : ∫⁻ ω, ‖valueAtPair (mapNode_centeredIndicator Y μ B) τ χ ω‖ₑ ^ p ∂P ≤
      ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae h1
  have hpi : ∫⁻ _, (1 : ℝ≥0∞) ∂P = 1 := by simp
  rw [hpi] at hle
  exact hle.trans_lt ENNReal.one_lt_top

/-- Restricting orthogonal times to a subfamily preserves orthogonality. -/
private lemma isOrthogonalTimes_subtype {J : Type*} {τ : J → Ω → WithTop ℝ≥0}
    {η : J → Ω → Measure ℝ≥0} (horth : IsOrthogonalTimes P τ η) (s : Finset J) :
    IsOrthogonalTimes P (fun j : s => τ j) (fun j ω => η j ω) := by
  constructor
  · intro i j hij
    have hij' : (i : J) ≠ (j : J) := fun h => hij (Subtype.ext h)
    exact horth.ae_ne hij'
  · intro i j hij
    have hij' : (i : J) ≠ (j : J) := fun h => hij (Subtype.ext h)
    exact horth.ae_disjoint_atoms hij'

end C10MapHypotheses

section C10MapProductHypotheses

variable {J : Type*} {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
  [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → K j}
  {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
  {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Measure (S j)} [∀ j, IsProbabilityMeasure (μ j)]

/-- All hypotheses of [kallenberg2021], Corollary 10.26, for the centered indicator integrands of
Theorem 10.27 restricted to a nonempty finite set of indices, with the exponent `p_j = |s|`. -/
private theorem mapNode_hypotheses_for_integral_prod
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j))
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j)
    (s : Finset J) (hs : s.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j)) :
    (∀ j : s, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j)) ∧
    (∀ j : s, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) ∧
    (∀ j : s, ∀ᵐ ω ∂P, τ j ω < ⊤) ∧
    IsOrthogonalTimes P (fun j : s => τ j) (fun j ω => (η j ω).fst) ∧
    (∀ j : s, IsPredictableOnMarks 𝓕 (mapNode_centeredIndicator (Y j) (μ j) (B j))) ∧
    (∀ j : s, ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × K j =>
      mapNode_centeredIndicator (Y j) (μ j) (B j) q.1 ω q.2) (ζ j ω)) ∧
    (∀ j : s, ∀ᵐ ω ∂P, terminalSurvival (ζ j) ω = 0 →
      ∫ q : ℝ≥0 × K j, mapNode_centeredIndicator (Y j) (μ j) (B j) q.1 ω q.2 ∂ζ j ω = 0) ∧
    (∀ j : s, Integrable (valueAtPair (discountedIntegrand (mapNode_centeredIndicator (Y j) (μ j) (B j)) (ζ j))
      (τ j) (χ j)) P) ∧
    (∀ j : s, 0 < (s.card : ℝ)) ∧
    (∑ j : s, ((s.card : ℝ))⁻¹ ≤ 1) ∧
    (∀ j : s, ∫⁻ ω, ‖valueAtPair (mapNode_centeredIndicator (Y j) (μ j) (B j)) (τ j) (χ j) ω‖ₑ ^
      (s.card : ℝ) ∂P < ∞) := by
  have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsum : (∑ j : s, ((s.card : ℝ))⁻¹) = 1 := by
    have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hη j
  · intro j; exact hζ j
  · intro j; exact hfin j
  · exact isOrthogonalTimes_subtype horth s
  · intro j
    exact mapNode_centeredIndicator_isPredictableOnMarks (𝓕 := 𝓕) (Y j) (μ j) (hY j) (hB j)
  · intro j
    exact mapNode_centeredIndicator_integrable_zeta (K := K j) (S := S j) (𝓕 := 𝓕)
      (P := P) (τ := τ j) (η := η j) (ζ := ζ j) (hζ := hζ j)
      (Y := Y j) (μ := μ j) (B := B j) (hY := hY j) (hB := hB j)
  · intro j
    exact mapNode_centeredIndicator_terminal_zero (K := K j) (S := S j) (𝓕 := 𝓕)
      (P := P) (τ := τ j) (η := η j) (ζ := ζ j) (hζ := hζ j)
      (Y := Y j) (μ := μ j) (B := B j) (hY := hY j) (hB := hB j) (hle := hle j)
  · intro j
    exact mapNode_centeredIndicator_discountedIntegrand_integrable (K := K j) (S := S j)
      (𝓕 := 𝓕) (P := P) (τ := τ j) (χ := χ j) (η := η j) (ζ := ζ j)
      (h𝓕 := h𝓕) (hη := hη j) (hζ := hζ j) (hfin := hfin j)
      (Y := Y j) (μ := μ j) (B := B j) (hY := hY j) (hB := hB j) (hle := hle j)
  · intro j; exact hcard_pos
  · rw [hsum]
  · intro j
    exact mapNode_centeredIndicator_moment (K := K j) (S := S j) (P := P)
      (τ := τ j) (χ := χ j) (Y := Y j) (μ := μ j) (B := B j)
      (p := (s.card : ℝ)) (hp := hcard_pos.le)

end C10MapProductHypotheses

/-- From vanishing centered mixed moments of indicator variables, the measures of intersections
factorize. -/
private lemma real_measure_biInter_eq_prod_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Type*} {A : J → Set Ω} {c : J → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hc : ∀ j, 0 ≤ c j)
    (hcent : ∀ s : Finset J, s.Nonempty →
      Integrable (fun ω => ∏ j : s, (Set.indicator (A j) (fun _ => (1 : ℝ)) ω - c j)) P ∧
      ∫ ω, (∏ j : s, (Set.indicator (A j) (fun _ => (1 : ℝ)) ω - c j)) ∂P = 0) :
    ∀ s : Finset J, P.real (⋂ j ∈ s, A j) = ∏ j ∈ s, c j := by
  classical
  have key : ∀ n : ℕ, ∀ s : Finset J, s.card = n →
      P.real (⋂ j ∈ s, A j) = ∏ j ∈ s, c j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs_card
      by_cases hs : s.Nonempty
      · let I : J → Ω → ℝ := fun j ω => Set.indicator (A j) (fun _ => (1 : ℝ)) ω
        let F : Finset J → ℝ := fun t =>
          ((-1 : ℝ) ^ t.card * ∏ j ∈ t, c j) * P.real (⋂ j ∈ s \ t, A j)
        have hint_term : ∀ t : Finset J, Integrable (fun ω =>
            ((-1 : ℝ) ^ t.card * ∏ j ∈ t, c j) *
              Set.indicator (⋂ j ∈ s \ t, A j) (fun _ => (1 : ℝ)) ω) P := by
          intro t
          have hmeas : MeasurableSet (⋂ j ∈ s \ t, A j) :=
            Finset.measurableSet_biInter (s \ t) (fun j _ => hA j)
          exact ((integrable_const (1 : ℝ)).indicator hmeas).const_mul _
        have hInt_exp : ∫ ω, (∏ j ∈ s, (I j ω - c j)) ∂P =
            ∑ t ∈ s.powerset, F t := by
          have hfun : (fun ω => ∏ j ∈ s, (I j ω - c j)) =
              fun ω => ∑ t ∈ s.powerset, ((-1 : ℝ) ^ t.card * ∏ j ∈ t, c j) *
                Set.indicator (⋂ j ∈ s \ t, A j) (fun _ => (1 : ℝ)) ω := by
            funext ω
            rw [Finset.prod_sub (fun j => I j ω) c s]
            apply Finset.sum_congr rfl
            intro t ht
            have hprod : (∏ j ∈ s \ t, I j ω) =
                Set.indicator (⋂ j ∈ s \ t, A j) (fun _ => (1 : ℝ)) ω := by
              by_cases hmem : ω ∈ ⋂ j ∈ s \ t, A j
              · rw [Set.indicator_of_mem hmem]
                have hone : ∀ j ∈ s \ t, I j ω = (1 : ℝ) := by
                  intro j hj
                  have hAj : ω ∈ A j :=
                    Set.mem_iInter.mp (Set.mem_iInter.mp hmem j) hj
                  simp [I, Set.indicator_of_mem hAj]
                rw [Finset.prod_eq_one hone]
              · rw [Set.indicator_of_notMem hmem]
                have hnot : ¬ ∀ j ∈ s \ t, ω ∈ A j := by
                  intro h
                  exact hmem (Set.mem_iInter.mpr fun j =>
                    Set.mem_iInter.mpr fun hj => h j hj)
                push Not at hnot
                obtain ⟨j, hj, hnotj⟩ := hnot
                exact Finset.prod_eq_zero hj (by simp [I, Set.indicator_of_notMem hnotj])
            rw [hprod]
            ring
          rw [hfun, integral_finsetSum s.powerset (fun t _ => hint_term t)]
          apply Finset.sum_congr rfl
          intro t ht
          rw [integral_const_mul]
          congr 1
          exact integral_indicator_one (Finset.measurableSet_biInter (s \ t) (fun j _ => hA j))
        have hcent_s := hcent s hs
        have hzero : ∫ ω, (∏ j ∈ s, (I j ω - c j)) ∂P = 0 := by
          have h := hcent_s.2
          have hfun : (fun ω => ∏ j : s,
              (Set.indicator (A j) (fun _ => (1 : ℝ)) ω - c j)) =
              fun ω => ∏ j ∈ s, (I j ω - c j) := by
            funext ω
            exact Finset.prod_coe_sort s (fun j => I j ω - c j)
          rw [hfun] at h
          exact h
        have hsum_zero : ∑ t ∈ s.powerset, F t = 0 := by
          rw [← hInt_exp]
          exact hzero
        have hpow_nonempty : ∑ t ∈ s.powerset.filter (fun t : Finset J => t.Nonempty),
            (-1 : ℝ) ^ t.card = -1 := by
          have htot : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = 0 := by
            have h := Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 s
            rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h
            have h0 : (0 : ℝ) ^ s.card = 0 := zero_pow (Finset.card_pos.mpr hs).ne'
            rw [h0] at h
            simpa using h
          have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset
            (fun t : Finset J => t.Nonempty) (fun t => (-1 : ℝ) ^ t.card)
          have hnot : s.powerset.filter (fun t : Finset J => ¬ t.Nonempty) = {∅} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
              Finset.not_nonempty_iff_eq_empty]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro rfl; exact ⟨Finset.empty_subset s, by simp⟩
          rw [hnot] at hsplit
          simp only [Finset.sum_singleton, Finset.card_empty, pow_zero] at hsplit
          linarith
        have hsum_nonempty : ∑ t ∈ s.powerset.filter (fun t : Finset J => t.Nonempty), F t =
            (-1) * ∏ j ∈ s, c j := by
          calc ∑ t ∈ s.powerset.filter (fun t : Finset J => t.Nonempty), F t
              = ∑ t ∈ s.powerset.filter (fun t : Finset J => t.Nonempty),
                  (-1 : ℝ) ^ t.card * (∏ j ∈ s, c j) := by
                apply Finset.sum_congr rfl
                intro t ht
                have ht_mem : t ∈ s.powerset := (Finset.mem_filter.mp ht).1
                have ht_ne : t.Nonempty := (Finset.mem_filter.mp ht).2
                have ht_sub : t ⊆ s := Finset.mem_powerset.mp ht_mem
                have hssub : s \ t ⊂ s := Finset.sdiff_ssubset ht_sub ht_ne
                have hcard_lt : (s \ t).card < n := by
                  rw [← hs_card]
                  exact Finset.card_lt_card hssub
                have hIH : P.real (⋂ j ∈ s \ t, A j) = ∏ j ∈ s \ t, c j :=
                  ih (s \ t).card hcard_lt (s \ t) rfl
                simp only [F]
                rw [hIH]
                rw [← Finset.prod_sdiff ht_sub]
                ring
            _ = (∑ t ∈ s.powerset.filter (fun t : Finset J => t.Nonempty),
                  (-1 : ℝ) ^ t.card) * ∏ j ∈ s, c j := by
                rw [Finset.sum_mul]
            _ = (-1) * ∏ j ∈ s, c j := by rw [hpow_nonempty]
        have hF_empty : F ∅ = P.real (⋂ j ∈ s, A j) := by
          simp [F]
        have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset
          (fun t : Finset J => t.Nonempty) F
        rw [hsum_nonempty] at hsplit
        have hnot : s.powerset.filter (fun t : Finset J => ¬ t.Nonempty) = {∅} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
            Finset.not_nonempty_iff_eq_empty]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro rfl; exact ⟨Finset.empty_subset s, by simp⟩
        rw [hnot, Finset.sum_singleton, hF_empty] at hsplit
        linarith
      · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_empty
        simp
  intro s
  exact key s.card s rfl

section C10MapTarget

variable {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {τ : J → Ω → WithTop ℝ≥0}

/-- The centered indicator evaluated at the random pair `(τ, χ)` is the centered indicator of the
preimage event. -/
private lemma valueAtPair_mapNode_centeredIndicator {K S : Type*} [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Measure S) (B : Set S)
    (τ : Ω → WithTop ℝ≥0) (χ : Ω → K) (ω : Ω) :
    valueAtPair (mapNode_centeredIndicator Y μ B) τ χ ω =
      Set.indicator {ω' | Y ((τ ω').untopD 0) ω' (χ ω') ∈ B} (fun _ => (1 : ℝ)) ω -
        (μ B).toReal := by
  simp only [valueAtPair, mapNode_centeredIndicator]
  rfl

/-- [kallenberg2021], Theorem 10.27 (predictable mapping), conditional on the conclusion of
Corollary 10.26 for the centered indicator integrands. -/
private theorem iIndepFun_and_hasLaw_valueAtPair_of_product {K S : J → Type*} [∀ j, MeasurableSpace (K j)]
    [∀ j, Bornology (K j)] [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
    (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → K j}
    {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)} {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Measure (S j)}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j)
    (hprod : ∀ (s : Finset J), s.Nonempty → ∀ (B : ∀ j, Set (S j)),
      (∀ j, MeasurableSet (B j)) →
      Integrable (fun ω => ∏ j : s,
        valueAtPair (mapNode_centeredIndicator (Y j) (μ j) (B j)) (τ j) (χ j) ω) P ∧
      ∫ ω, (∏ j : s,
        valueAtPair (mapNode_centeredIndicator (Y j) (μ j) (B j)) (τ j) (χ j) ω) ∂P = 0) :
    iIndepFun (fun j ↦ valueAtPair (Y j) (τ j) (χ j)) P ∧
      ∀ j, HasLaw (valueAtPair (Y j) (τ j) (χ j)) (μ j) P := by
  let X : ∀ j, Ω → S j := fun j => valueAtPair (Y j) (τ j) (χ j)
  have hX : ∀ j, Measurable (X j) := fun j =>
    measurable_valueAtPair_of_isPredictableOnMarks (S := K j) (E := S j) (𝓕 := 𝓕) (P := P)
      (τ := τ j) (χ := χ j) (η := η j) h𝓕 (hη j) (hY j) (hfin j)
  have hcent : ∀ (s : Finset J), s.Nonempty → ∀ (B : ∀ j, Set (S j)),
      (∀ j, MeasurableSet (B j)) →
      Integrable (fun ω => ∏ j : s,
        (Set.indicator (X j ⁻¹' B j) (fun _ => (1 : ℝ)) ω - (μ j (B j)).toReal)) P ∧
      ∫ ω, (∏ j : s,
        (Set.indicator (X j ⁻¹' B j) (fun _ => (1 : ℝ)) ω - (μ j (B j)).toReal)) ∂P = 0 := by
    intro s hs B hB
    have h := hprod s hs B hB
    have hfun : (fun ω => ∏ j : s,
        (Set.indicator (X j ⁻¹' B j) (fun _ => (1 : ℝ)) ω - (μ j (B j)).toReal)) =
        fun ω => ∏ j : s,
          valueAtPair (mapNode_centeredIndicator (Y j) (μ j) (B j)) (τ j) (χ j) ω := by
      funext ω
      apply Finset.prod_congr rfl
      intro j hj
      exact (valueAtPair_mapNode_centeredIndicator (Y j) (μ j) (B j) (τ j) (χ j) ω).symm
    rw [hfun]
    exact h
  have hreal : ∀ (s : Finset J) (B : ∀ j, Set (S j)), (∀ j, MeasurableSet (B j)) →
      P.real (⋂ j ∈ s, X j ⁻¹' B j) = ∏ j ∈ s, (μ j (B j)).toReal := by
    intro s B hB
    exact real_measure_biInter_eq_prod_of_centered
      (A := fun j => X j ⁻¹' B j) (c := fun j => (μ j (B j)).toReal)
      (fun j => (hX j) (hB j)) (fun j => ENNReal.toReal_nonneg)
      (fun t ht => hcent t ht B hB) s
  have hrect : ∀ (s : Finset J) (B : ∀ j, Set (S j)), (∀ j, MeasurableSet (B j)) →
      P (⋂ j ∈ s, X j ⁻¹' B j) = ∏ j ∈ s, μ j (B j) := by
    intro s B hB
    have h1 := hreal s B hB
    have hPfin : P (⋂ j ∈ s, X j ⁻¹' B j) ≠ ∞ := measure_ne_top P _
    calc P (⋂ j ∈ s, X j ⁻¹' B j)
        = ENNReal.ofReal (P.real (⋂ j ∈ s, X j ⁻¹' B j)) :=
          (MeasureTheory.ofReal_measureReal hPfin).symm
      _ = ENNReal.ofReal (∏ j ∈ s, (μ j (B j)).toReal) := by rw [h1]
      _ = ∏ j ∈ s, ENNReal.ofReal ((μ j (B j)).toReal) :=
          ENNReal.ofReal_prod_of_nonneg (fun j _ => ENNReal.toReal_nonneg)
      _ = ∏ j ∈ s, μ j (B j) := by
          apply Finset.prod_congr rfl
          intro j hj
          exact MeasureTheory.ofReal_measureReal (measure_ne_top (μ j) (B j))
  have hlaw : ∀ j, HasLaw (X j) (μ j) P := by
    classical
    intro j
    refine ⟨(hX j).aemeasurable, ?_⟩
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply (hX j) hB]
    let B' : ∀ i, Set (S i) := fun i =>
      if h : i = j then h ▸ B else Set.univ
    have hB' : ∀ i, MeasurableSet (B' i) := by
      intro i
      dsimp [B']
      split_ifs with h
      · subst h
        exact hB
      · exact MeasurableSet.univ
    have h := hrect {j} B' hB'
    simpa [B', X] using h
  have hind : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B hB
    classical
    let B' : ∀ i, Set (S i) := fun i => if i ∈ s then B i else Set.univ
    have hB' : ∀ i, MeasurableSet (B' i) := by
      intro i
      by_cases hi : i ∈ s
      · simp [B', hi, hB i hi]
      · simp [B', hi]
    have h := hrect s B' hB'
    have hset : (⋂ i ∈ s, X i ⁻¹' B' i) = (⋂ i ∈ s, X i ⁻¹' B i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hω i hi
        simpa [B', hi] using hω i hi
      · intro hω i hi
        simpa [B', hi] using hω i hi
    have hprod' : (∏ i ∈ s, μ i (B' i)) = (∏ i ∈ s, μ i (B i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [B', hi]
    rw [hset, hprod'] at h
    rw [h]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← (hlaw j).map_eq]
    exact Measure.map_apply (hX j) (hB j hj)
  exact ⟨hind, hlaw⟩

/-- [kallenberg2021], Theorem 10.27 (predictable mapping): let `(τ j, χ j)` be adapted pairs in
`(0, ∞) × K j` with orthogonal times and discounted compensators `ζ j`, and let `Y j` be a
predictable map from `ℝ₊ × K j` to a probability space `(S j, μ j)`, such that almost surely the
image of `ζ j` by `Y j` is at most `μ j`. Then the variables `Y_j (τ_j, χ_j)` are independent with
laws `μ j`. The index set need not be finite: independence only involves finitely many indices. -/
theorem iIndepFun_and_hasLaw_valueAtPair {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
    [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)] (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → K j}
    {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)} {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Measure (S j)}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j) :
    iIndepFun (fun j ↦ valueAtPair (Y j) (τ j) (χ j)) P ∧ ∀ j, HasLaw (valueAtPair (Y j) (τ j) (χ j)) (μ j) P := by
  refine iIndepFun_and_hasLaw_valueAtPair_of_product h𝓕 hη hζ hfin hY horth hle fun s hs B hB ↦ ?_
  have : Nonempty s := hs.to_subtype
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    mapNode_hypotheses_for_integral_prod h𝓕 hη hζ hfin hY horth hle s hs B hB
  exact integral_prod_valueAtPair_eq_zero (p := fun _ ↦ (s.card : ℝ)) h𝓕 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

end C10MapTarget

end C10MapHelpers

end Kallenberg.Internal.Discounted
