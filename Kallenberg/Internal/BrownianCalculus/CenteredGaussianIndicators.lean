/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Compensator.Discounted
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.OperatorNorm

/-! # Centered Gaussian indicators

Random centered indicators, product formulas, conditional moments, and conditional laws for marked
processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.BrownianCalculus

section CenteredIndicator

variable {Ω K S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

/-- The centered indicator `1_B (Y t ω x) - μ ω B` used in the proof of [kallenberg2021],
Proposition 19.15, for an `𝓕 0`-measurable random probability measure `μ`. -/
noncomputable def randCenteredIndicator [MeasurableSpace S]
    (μ : Ω → Measure S) (Y : ℝ≥0 → Ω → K → S) (B : Set S) : ℝ≥0 → Ω → K → ℝ :=
  fun t ω x ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) (Y t ω x) - (μ ω B).toReal

/-- The centered indicator for a random probability measure is bounded by `1`. -/
lemma randCenteredIndicator_abs_le_one [MeasurableSpace S]
    (μ : Ω → Measure S) (Y : ℝ≥0 → Ω → K → S) {B : Set S} {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) (t : ℝ≥0) (x : K) :
    |randCenteredIndicator μ Y B t ω x| ≤ 1 := by
  classical
  let : IsProbabilityMeasure (μ ω) := hμprob
  have hμB : 0 ≤ (μ ω B).toReal ∧ (μ ω B).toReal ≤ 1 := by
    constructor
    · exact ENNReal.toReal_nonneg
    · rw [← ENNReal.toReal_one]
      refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
      simpa using measure_mono (μ := μ ω) (Set.subset_univ B)
  simp only [randCenteredIndicator]
  by_cases hx : Y t ω x ∈ B
  · rw [Set.indicator_of_mem hx]
    rw [abs_le]
    constructor <;> linarith [hμB.1, hμB.2]
  · rw [Set.indicator_of_notMem hx]
    rw [abs_le]
    constructor <;> linarith [hμB.1, hμB.2]

/-- The centered indicator for an `𝓕 0`-measurable random measure is predictable on marks. -/
lemma randCenteredIndicator_isPredictableOnMarks [MeasurableSpace K] [MeasurableSpace S]
    (μ : Ω → Measure S) (Y : ℝ≥0 → Ω → K → S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ) (hB : MeasurableSet B) :
    IsPredictableOnMarks 𝓕 (randCenteredIndicator μ Y B) := by
  classical
  have hind : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × K ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) (Y p.1.1 p.1.2 p.2) :=
    measurable_const.indicator (hB.preimage hY)
  have hμB : Measurable[𝓕 0] fun ω ↦ (μ ω B).toReal :=
    (Measure.measurable_coe hB).ennreal_toReal.comp hμ
  have hsnd : Measurable[𝓕.predictable, 𝓕 0] fun p : ℝ≥0 × Ω ↦ p.2 := by
    intro A hA
    change MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | p.2 ∈ A}
    have hset : {p : ℝ≥0 × Ω | p.2 ∈ A} = {0} ×ˢ A ∪ Set.Ioi 0 ×ˢ A := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · intro hp
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ p.1) with h | h
        · exact Or.inl ⟨h.symm, hp⟩
        · exact Or.inr ⟨h, hp⟩
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    rw [hset]
    exact (measurableSet_predictable_singleton_bot_prod hA).union (measurableSet_predictable_Ioi_prod hA)
  have hpred : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × K ↦ (μ p.1.2 B).toReal :=
    (hμB.comp hsnd).comp measurable_fst
  exact hind.sub hpred

/-- If the image of `ζ` under `Y` is dominated by a probability measure `μ ω`, then the centered
indicator integral over `(0, t]` is bounded in absolute value by `Z_t`. -/
lemma randCenteredIndicator_markedIntegral_abs_le
    [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ ω)
    (hνle : ζ ω Set.univ ≤ 1) (t : ℝ≥0) :
    |markedIntegral (randCenteredIndicator μ Y B) ζ t ω| ≤ survivalProcess ζ t ω := by
  classical
  let : IsProbabilityMeasure (μ ω) := hμprob
  let ν : Measure (ℝ≥0 × K) := ζ ω
  let φ : ℝ≥0 × K → S := fun q ↦ Y q.1 ω q.2
  let Bpre : Set (ℝ≥0 × K) := φ ⁻¹' B
  let T : Set (ℝ≥0 × K) := Set.Ioc 0 t ×ˢ Set.univ
  let c : ℝ := (μ ω B).toReal
  let Z : ℝ := survivalProcess ζ t ω
  have hT : MeasurableSet T := measurableSet_Ioc.prod MeasurableSet.univ
  have hBpre : MeasurableSet Bpre := hB.preimage hφ
  have hνfin : ν Set.univ < ∞ := hνle.trans_lt ENNReal.one_lt_top
  let instFinite : IsFiniteMeasure ν := ⟨hνfin⟩
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c ≤ 1 := by
    rw [show c = (μ ω B).toReal from rfl, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
    simpa using measure_mono (μ := μ ω) (Set.subset_univ B)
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
  have hmain : markedIntegral (randCenteredIndicator μ Y B) ζ t ω =
      ν.real (T ∩ Bpre) - ν.real T * c := by
    unfold markedIntegral
    change ∫ q in T, randCenteredIndicator μ Y B q.1 ω q.2 ∂ν =
      ν.real (T ∩ Bpre) - ν.real T * c
    have hfun : (fun q : ℝ≥0 × K ↦ randCenteredIndicator μ Y B q.1 ω q.2) =
        fun q : ℝ≥0 × K ↦ Bpre.indicator (fun _ : ℝ≥0 × K ↦ (1 : ℝ)) q - c := by
      funext q
      simp only [randCenteredIndicator, c]
      exact congrArg (· - c) (congrFun hcomp q)
    rw [hfun, integral_sub ((integrable_const (1 : ℝ)).indicator hBpre).restrict
      (integrable_const c).restrict]
    rw [setIntegral_indicator hBpre, setIntegral_one_eq_measureReal, setIntegral_const, smul_eq_mul]
  have hνBpre : ν Bpre ≤ μ ω B := by
    calc ν Bpre = (ν.map φ) B := (Measure.map_apply hφ hB).symm
      _ ≤ μ ω B := (Measure.le_iff.mp hmap) B hB
  have hq_le : ν.real (T ∩ Bpre) ≤ c := by
    have h₁ : ν (T ∩ Bpre) ≤ μ ω B := (measure_mono (Set.inter_subset_right)).trans hνBpre
    exact ENNReal.toReal_mono (measure_ne_top (μ ω) B) h₁
  have hBprec_le : ν Bpreᶜ ≤ μ ω Bᶜ := by
    have hpre : Bpreᶜ = φ ⁻¹' Bᶜ := Set.preimage_compl
    rw [hpre]
    calc ν (φ ⁻¹' Bᶜ) = (ν.map φ) Bᶜ := (Measure.map_apply hφ hB.compl).symm
      _ ≤ μ ω Bᶜ := (Measure.le_iff.mp hmap) Bᶜ hB.compl
  have hBprec_real : ν.real Bpreᶜ ≤ 1 - c := by
    have h1 : ν.real Bpreᶜ ≤ (μ ω Bᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top (μ ω) Bᶜ) hBprec_le
    have h2 : (μ ω Bᶜ).toReal = 1 - c := by
      change (μ ω).real Bᶜ = 1 - c
      rw [measureReal_compl (μ := μ ω) hB, probReal_univ]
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
dominated by `μ ω`. -/
lemma randCenteredIndicator_discountedIntegrand_abs_le
    [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ ω)
    (hνle : ζ ω Set.univ ≤ 1) (t : ℝ≥0) (x : K) :
    |discountedIntegrand (randCenteredIndicator μ Y B) ζ t ω x| ≤ 2 := by
  let Z : ℝ := survivalProcess ζ t ω
  let m : ℝ := markedIntegral (randCenteredIndicator μ Y B) ζ t ω
  have hm : |m| ≤ Z :=
    randCenteredIndicator_markedIntegral_abs_le (Y := Y) (μ := μ) (ζ := ζ) (ω := ω)
      (B := B) hμprob hB hφ hmap hνle t
  have hZnonneg : 0 ≤ Z := Kallenberg.Internal.Discounted.survivalProcess_nonneg_of_measure_univ_le_one (ζ := ζ) ω hνle t
  have hV : |randCenteredIndicator μ Y B t ω x| ≤ 1 :=
    randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob t x
  have hprod : |Z⁻¹ * m| ≤ 1 := by
    by_cases hZ0 : Z = 0
    · rw [hZ0, inv_zero, zero_mul, abs_zero]
      norm_num
    · have hZpos : 0 < Z := lt_of_le_of_ne hZnonneg (Ne.symm hZ0)
      rw [abs_mul, abs_inv, abs_of_pos hZpos]
      calc Z⁻¹ * |m| ≤ Z⁻¹ * Z := by gcongr
        _ = 1 := inv_mul_cancel₀ hZ0
  change |randCenteredIndicator μ Y B t ω x + Z⁻¹ * m| ≤ 2
  calc |randCenteredIndicator μ Y B t ω x + Z⁻¹ * m|
      ≤ |randCenteredIndicator μ Y B t ω x| + |Z⁻¹ * m| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hV hprod
    _ = 2 := by norm_num

/-- If `Z_∞ = 0`, the full integral of a centered indicator against `ζ` vanishes. -/
lemma randCenteredIndicator_integral_eq_zero_of_terminalSurvival_eq_zero
    [MeasurableSpace K] [MeasurableSpace S]
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ ω)
    (hνle : ζ ω Set.univ ≤ 1)
    (hνzero : ζ ω ({0} ×ˢ Set.univ) = 0)
    (hterm : terminalSurvival ζ ω = 0) :
    ∫ p : ℝ≥0 × K, randCenteredIndicator μ Y B p.1 ω p.2 ∂ζ ω = 0 := by
  classical
  let : IsProbabilityMeasure (μ ω) := hμprob
  let ν : Measure (ℝ≥0 × K) := ζ ω
  let V : ℝ≥0 × K → ℝ := fun p ↦ randCenteredIndicator μ Y B p.1 ω p.2
  have hνfin : ν Set.univ < ∞ := hνle.trans_lt ENNReal.one_lt_top
  let instFinite : IsFiniteMeasure ν := ⟨hνfin⟩
  have hV_meas : Measurable V := by
    have hBi : Measurable (fun x : S ↦ B.indicator (fun _ : S ↦ (1 : ℝ)) x) :=
      measurable_const.indicator hB
    exact (hBi.comp hφ).sub measurable_const
  have hVint : Integrable V ν := by
    refine Integrable.of_bound hV_meas.aestronglyMeasurable 1 ?_
    filter_upwards with p
    simpa [V, Real.norm_eq_abs] using
      randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob p.1 p.2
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
        randCenteredIndicator_markedIntegral_abs_le (Y := Y) (μ := μ) (ζ := ζ) (ω := ω)
          (B := B) hμprob hB hφ hmap hνle t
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
          randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob p.1 p.2
      rw [setIntegral_one_eq_measureReal, hTreal] at h2
      exact h1.trans h2
    have hsplit := integral_add_compl (μ := ν) (s := T) (f := V) hT hVint
    calc |∫ p, V p ∂ν| = |∫ p in T, V p ∂ν + ∫ p in Tᶜ, V p ∂ν| := by rw [← hsplit]
      _ ≤ |∫ p in T, V p ∂ν| + |∫ p in Tᶜ, V p ∂ν| := abs_add_le _ _
      _ ≤ survivalProcess ζ t ω + survivalProcess ζ t ω := add_le_add hVabs_bound hInt_compl
      _ = 2 * survivalProcess ζ t ω := by ring
  have hZtend : Tendsto (fun t : ℝ≥0 ↦ survivalProcess ζ t ω) atTop (𝓝 0) := by
    have hcad := Kallenberg.Internal.Discounted.isCadlag_survivalProcess (τ := fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) (ζ := ζ) (ω := ω) hνfin hνzero
    simpa [hterm] using hcad.2.2.1
  have h2Z : Tendsto (fun t : ℝ≥0 ↦ 2 * survivalProcess ζ t ω) atTop (𝓝 0) := by
    have h := hZtend.const_mul 2
    simpa using h
  have hlim : |∫ p, V p ∂ν| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h2Z hbound
  have hzero : |∫ p, V p ∂ν| = 0 := le_antisymm hlim (abs_nonneg _)
  simpa [V, ν] using abs_eq_zero.mp hzero

end CenteredIndicator

section ProductFormula

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}
  {K S : Type*} [MeasurableSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → K} {η ζ : Ω → Measure (ℝ≥0 × K)}

set_option linter.unusedSectionVars false in
/-- The centered indicator for a random probability measure is integrable against `ζ` almost surely.
-/
lemma randCenteredIndicator_integrable_zeta
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ)
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × K ↦ randCenteredIndicator μ Y B q.1 ω q.2) (ζ ω) := by
  filter_upwards [hζ.measure_univ_le_one, hμ1] with ω hνle hμprob
  let : IsProbabilityMeasure (μ ω) := hμprob
  let instFinite : IsFiniteMeasure (ζ ω) := ⟨hνle.trans_lt ENNReal.one_lt_top⟩
  have hVpred := randCenteredIndicator_isPredictableOnMarks (𝓕 := 𝓕) μ Y hY hμ hB
  have hmeas := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hVpred ω
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with q
  simpa [Real.norm_eq_abs] using
    randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob q.1 q.2

set_option linter.unusedSectionVars false in
/-- The full centered indicator integral vanishes when `Z_∞ = 0`, almost surely. -/
lemma randCenteredIndicator_terminal_zero
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (_hμ : Measurable[𝓕 0] μ)
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ ω) :
    ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 →
      ∫ p : ℝ≥0 × K, randCenteredIndicator μ Y B p.1 ω p.2 ∂ζ ω = 0 := by
  filter_upwards [hζ.measure_univ_le_one, hle, hμ1] with ω hνle hmap hμprob
  intro hterm
  have hφ := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
  have hνzero := hζ.isMarkedRandomMeasure.measure_zero ω
  exact randCenteredIndicator_integral_eq_zero_of_terminalSurvival_eq_zero
    (Y := Y) (μ := μ) (ζ := ζ) (ω := ω) (B := B) hμprob hB hφ hmap hνle hνzero hterm

/-- The discounted integrand of a centered indicator is integrable at the pair when the image of `ζ`
is dominated by `μ`. -/
lemma randCenteredIndicator_discountedIntegrand_integrable
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ)
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ ω) :
    Integrable (valueAtPair (discountedIntegrand (randCenteredIndicator μ Y B) ζ) τ χ) P := by
  let V : ℝ≥0 → Ω → K → ℝ := randCenteredIndicator μ Y B
  have hVpred : IsPredictableOnMarks 𝓕 V :=
    randCenteredIndicator_isPredictableOnMarks (𝓕 := 𝓕) μ Y hY hμ hB
  have hpredU : IsPredictableOnMarks 𝓕 (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) :=
    Kallenberg.Internal.Discounted.isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) hζ hVpred
  have hMeasPred : Measurable (valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) τ χ) :=
    Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks h𝓕 hη hpredU hfin
  have hIntV : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × K ↦ V p.1 ω p.2) (ζ ω) :=
    randCenteredIndicator_integrable_zeta hζ Y μ hY hμ hμ1 hB
  have hEq : valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) τ χ =ᵐ[P]
      valueAtPair (discountedIntegrand V ζ) τ χ := by
    filter_upwards [hIntV] with ω hω
    unfold valueAtPair
    exact Kallenberg.Internal.Discounted.predictableDiscountedIntegrand_eq_discountedIntegrand hVpred hω
      ((τ ω).untopD 0) (χ ω)
  have hASM : AEStronglyMeasurable (valueAtPair (discountedIntegrand V ζ) τ χ) P :=
    hMeasPred.aestronglyMeasurable.congr hEq
  have hBound : ∀ᵐ ω ∂P, ‖valueAtPair (discountedIntegrand V ζ) τ χ ω‖ ≤ 2 := by
    filter_upwards [hle, hζ.measure_univ_le_one, hμ1] with ω hmap hνle hμprob
    have hφ := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
    have h := randCenteredIndicator_discountedIntegrand_abs_le (Y := Y) (μ := μ) (ζ := ζ)
      (ω := ω) (B := B) hμprob hB hφ hmap hνle ((τ ω).untopD 0) (χ ω)
    simpa [V, valueAtPair, Real.norm_eq_abs] using h
  exact Integrable.of_bound hASM 2 hBound

set_option linter.unusedSectionVars false in
/-- The moment of a centered indicator at `(τ, χ)` is finite for every nonnegative exponent. -/
lemma randCenteredIndicator_moment
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (p : ℝ) (hp : 0 ≤ p) :
    ∫⁻ ω, ‖valueAtPair (randCenteredIndicator μ Y B) τ χ ω‖ₑ ^ p ∂P < ∞ := by
  have h1 : ∀ᵐ ω ∂P, ‖valueAtPair (randCenteredIndicator μ Y B) τ χ ω‖ₑ ^ p ≤ 1 := by
    filter_upwards [hμ1] with ω hμprob
    have hnorm : ‖valueAtPair (randCenteredIndicator μ Y B) τ χ ω‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [valueAtPair] using
        randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob ((τ ω).untopD 0) (χ ω)
    exact ENNReal.rpow_le_one hnorm hp
  have hle : ∫⁻ ω, ‖valueAtPair (randCenteredIndicator μ Y B) τ χ ω‖ₑ ^ p ∂P ≤
      ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae h1
  have hpi : ∫⁻ _, (1 : ℝ≥0∞) ∂P = 1 := by simp
  rw [hpi] at hle
  exact hle.trans_lt ENNReal.one_lt_top

set_option linter.unusedSectionVars false in
/-- Restricting orthogonal times to a subfamily preserves orthogonality. -/
lemma isOrthogonalTimes_subtype {J : Type*} {τ : J → Ω → WithTop ℝ≥0}
    {η : J → Ω → Measure ℝ≥0} (horth : IsOrthogonalTimes P τ η) (s : Finset J) :
    IsOrthogonalTimes P (fun j : s => τ j) (fun j ω => η j ω) := by
  constructor
  · intro i j hij
    have hij' : (i : J) ≠ (j : J) := fun h => hij (Subtype.ext h)
    exact horth.ae_ne hij'
  · intro i j hij
    have hij' : (i : J) ≠ (j : J) := fun h => hij (Subtype.ext h)
    exact horth.ae_disjoint_atoms hij'

set_option linter.unusedSectionVars false in
/-- Multiplying a centered indicator by an `𝓕 0`-measurable variable is predictable on marks. -/
lemma randCenteredIndicator_mul_isPredictableOnMarks
    (μ : Ω → Measure S) (Y : ℝ≥0 → Ω → K → S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ) (hB : MeasurableSet B)
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) :
    IsPredictableOnMarks 𝓕 (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) := by
  classical
  have hV := randCenteredIndicator_isPredictableOnMarks (𝓕 := 𝓕) μ Y hY hμ hB
  have hZp : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × K ↦ Z p.1.2 :=
    (measurable_predictable_of_measurable_zero (𝓕 := 𝓕) hZ).comp measurable_fst
  have hprod : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × K ↦ Z p.1.2 * randCenteredIndicator μ Y B p.1.1 p.1.2 p.2 :=
    hZp.mul hV
  simpa [IsPredictableOnMarks] using hprod

set_option linter.unusedSectionVars false in
/-- The product of an `𝓕 0`-measurable variable and a centered indicator is bounded by the bound of
the variable. -/
lemma randCenteredIndicator_mul_abs_le
    (μ : Ω → Measure S) (Y : ℝ≥0 → Ω → K → S) {B : Set S} {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) {Z : Ω → ℝ} {C : ℝ}
    (hZC : |Z ω| ≤ C) (hC0 : 0 ≤ C) (t : ℝ≥0) (x : K) :
    |Z ω * randCenteredIndicator μ Y B t ω x| ≤ C := by
  rw [abs_mul]
  calc |Z ω| * |randCenteredIndicator μ Y B t ω x|
      ≤ C * 1 := mul_le_mul hZC
        (randCenteredIndicator_abs_le_one (μ := μ) (Y := Y) (B := B) hμprob t x) (abs_nonneg _) hC0
    _ = C := by ring

set_option linter.unusedSectionVars false in
/-- The product of an `𝓕 0`-measurable variable and a centered indicator is integrable against `ζ`
almost surely. -/
lemma randCenteredIndicator_mul_integrable_zeta
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ)
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B)
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × K ↦ Z ω * randCenteredIndicator μ Y B q.1 ω q.2) (ζ ω) := by
  filter_upwards [hζ.measure_univ_le_one, hμ1, hZC] with ω hνle hμprob hZCω
  let : IsProbabilityMeasure (μ ω) := hμprob
  let instFinite : IsFiniteMeasure (ζ ω) := ⟨hνle.trans_lt ENNReal.one_lt_top⟩
  have hWpred := randCenteredIndicator_mul_isPredictableOnMarks (𝓕 := 𝓕) μ Y hY hμ hB hZ
  have hmeas := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hWpred ω
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards with q
  simpa [Real.norm_eq_abs] using
    randCenteredIndicator_mul_abs_le (μ := μ) (Y := Y) (B := B) hμprob hZCω hC0 q.1 q.2

set_option linter.unusedSectionVars false in
/-- If `Z_∞ = 0`, the full integral of an `𝓕 0`-measurable multiple of a centered indicator against
`ζ` vanishes. -/
lemma randCenteredIndicator_mul_terminal_zero
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ ω) (Z : Ω → ℝ) :
    ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 →
      ∫ p : ℝ≥0 × K, Z ω * randCenteredIndicator μ Y B p.1 ω p.2 ∂ζ ω = 0 := by
  filter_upwards [hζ.measure_univ_le_one, hle, hμ1] with ω hνle hmap hμprob
  intro hterm
  have hφ := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
  have hνzero := hζ.isMarkedRandomMeasure.measure_zero ω
  have hzero := randCenteredIndicator_integral_eq_zero_of_terminalSurvival_eq_zero
    (Y := Y) (μ := μ) (ζ := ζ) (ω := ω) (B := B) hμprob hB hφ hmap hνle hνzero hterm
  rw [integral_const_mul, hzero, mul_zero]

set_option linter.unusedSectionVars false in
/-- A pointwise scalar multiple commutes with the discounted integrand. -/
lemma discountedIntegrand_mul_of_pointwise
    (Z : Ω → ℝ) (V : ℝ≥0 → Ω → K → ℝ) (ζ : Ω → Measure (ℝ≥0 × K))
    (t : ℝ≥0) (ω : Ω) (x : K) :
    discountedIntegrand (fun t ω x ↦ Z ω * V t ω x) ζ t ω x =
      Z ω * discountedIntegrand V ζ t ω x := by
  unfold discountedIntegrand markedIntegral
  rw [integral_const_mul]
  ring

/-- The discounted integrand of a scalar multiple of a centered indicator is bounded by `2 C`. -/
lemma randCenteredIndicator_mul_discountedIntegrand_abs_le
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) (ζ : Ω → Measure (ℝ≥0 × K)) {ω : Ω}
    (hμprob : IsProbabilityMeasure (μ ω)) {B : Set S} (hB : MeasurableSet B)
    (hφ : Measurable fun q : ℝ≥0 × K ↦ Y q.1 ω q.2)
    (hmap : (ζ ω).map (fun q : ℝ≥0 × K ↦ Y q.1 ω q.2) ≤ μ ω)
    (hνle : ζ ω Set.univ ≤ 1) {Z : Ω → ℝ} {C : ℝ}
    (hZC : |Z ω| ≤ C) (hC0 : 0 ≤ C) (t : ℝ≥0) (x : K) :
    |discountedIntegrand (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) ζ t ω x| ≤ 2 * C := by
  rw [discountedIntegrand_mul_of_pointwise, abs_mul]
  have h1 : |randCenteredIndicator μ Y B t ω x + _| = |discountedIntegrand (randCenteredIndicator μ Y B) ζ t ω x| := rfl
  calc |Z ω| * |discountedIntegrand (randCenteredIndicator μ Y B) ζ t ω x|
      ≤ C * 2 := mul_le_mul hZC
        (randCenteredIndicator_discountedIntegrand_abs_le (Y := Y) (μ := μ) (ζ := ζ) (ω := ω)
          (B := B) hμprob hB hφ hmap hνle t x) (abs_nonneg _) hC0
    _ = 2 * C := by ring

/-- The discounted integrand of a scalar multiple of a centered indicator is integrable at the pair.
-/
lemma randCenteredIndicator_mul_discountedIntegrand_integrable
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hY : IsPredictableOnMarks 𝓕 Y) (hμ : Measurable[𝓕 0] μ)
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) (hB : MeasurableSet B)
    (hle : ∀ᵐ ω ∂P, (ζ ω).map (fun q ↦ Y q.1 ω q.2) ≤ μ ω)
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    Integrable (valueAtPair (discountedIntegrand (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) ζ) τ χ) P := by
  let V : ℝ≥0 → Ω → K → ℝ := fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x
  have hVpred : IsPredictableOnMarks 𝓕 V :=
    randCenteredIndicator_mul_isPredictableOnMarks (𝓕 := 𝓕) μ Y hY hμ hB hZ
  have hpredU : IsPredictableOnMarks 𝓕 (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) :=
    Kallenberg.Internal.Discounted.isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) hζ hVpred
  have hMeasPred : Measurable (valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) τ χ) :=
    Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks h𝓕 hη hpredU hfin
  have hIntV : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × K ↦ V p.1 ω p.2) (ζ ω) :=
    randCenteredIndicator_mul_integrable_zeta hζ Y μ hY hμ hμ1 hB hZ hC0 hZC
  have hEq : valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand V ζ) τ χ =ᵐ[P]
      valueAtPair (discountedIntegrand V ζ) τ χ := by
    filter_upwards [hIntV] with ω hω
    unfold valueAtPair
    exact Kallenberg.Internal.Discounted.predictableDiscountedIntegrand_eq_discountedIntegrand hVpred hω
      ((τ ω).untopD 0) (χ ω)
  have hASM : AEStronglyMeasurable (valueAtPair (discountedIntegrand V ζ) τ χ) P :=
    hMeasPred.aestronglyMeasurable.congr hEq
  have hBound : ∀ᵐ ω ∂P, ‖valueAtPair (discountedIntegrand V ζ) τ χ ω‖ ≤ 2 * C := by
    filter_upwards [hle, hζ.measure_univ_le_one, hμ1, hZC] with ω hmap hνle hμprob hZCω
    have hφ := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
    have h := randCenteredIndicator_mul_discountedIntegrand_abs_le (Y := Y) (μ := μ) (ζ := ζ)
      (ω := ω) (B := B) hμprob hB hφ hmap hνle hZCω hC0 ((τ ω).untopD 0) (χ ω)
    simpa [V, valueAtPair, Real.norm_eq_abs] using h
  exact Integrable.of_bound hASM (2 * C) hBound

/-- The moment of a scalar multiple of a centered indicator at `(τ, χ)` is finite for every
nonnegative exponent. -/
lemma randCenteredIndicator_mul_moment
    (Y : ℝ≥0 → Ω → K → S) (μ : Ω → Measure S) {B : Set S}
    (hμ1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) {Z : Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) (p : ℝ) (hp : 0 ≤ p) :
    ∫⁻ ω, ‖valueAtPair (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) τ χ ω‖ₑ ^ p ∂P < ∞ := by
  have h1 : ∀ᵐ ω ∂P,
      ‖valueAtPair (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) τ χ ω‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p) := by
    filter_upwards [hμ1, hZC] with ω hμprob hZCω
    have hnorm : |valueAtPair (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) τ χ ω| ≤ C := by
      simpa [valueAtPair] using
        randCenteredIndicator_mul_abs_le (μ := μ) (Y := Y) (B := B) hμprob hZCω hC0
          ((τ ω).untopD 0) (χ ω)
    have hpow : |valueAtPair (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) τ χ ω| ^ p ≤ C ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hnorm hp
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
    exact ENNReal.ofReal_le_ofReal hpow
  have hle : ∫⁻ ω, ‖valueAtPair (fun t ω x ↦ Z ω * randCenteredIndicator μ Y B t ω x) τ χ ω‖ₑ ^ p ∂P ≤
      ∫⁻ _, ENNReal.ofReal (C ^ p) ∂P := lintegral_mono_ae h1
  have hpi : ∫⁻ _, ENNReal.ofReal (C ^ p) ∂P = ENNReal.ofReal (C ^ p) := by simp
  rw [hpi] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

end ProductFormula

section OrthogonalProduct

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {J : Type*} {K S : J → Type*}
  [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)] [∀ j, LocalizedSpace (K j)]
  [∀ j, MeasurableSpace (S j)]
  {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → K j}
  {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
  {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Ω → Measure (S j)}

/-- Project helper: a bounded `𝓕 0`-measurable factor in one coordinate preserves
integrability and mean zero for a product of centered indicators. -/
theorem integral_prod_rand_centeredIndicator_mul_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (s : Finset J) (hs : s.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    Integrable (fun ω ↦ Z ω * ∏ j : s,
      valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω) P ∧
      ∫ ω, Z ω * ∏ j : s,
        valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω ∂P = 0 := by
  classical
  have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsum : (∑ j : s, ((s.card : ℝ))⁻¹) ≤ 1 := by
    have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
    have hsum1 : (∑ j : s, ((s.card : ℝ))⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard_ne
    rw [hsum1]
  have : Nonempty s := hs.to_subtype
  obtain ⟨j0, hj0⟩ := hs
  let V0 : ∀ j : J, ℝ≥0 → Ω → K j → ℝ := fun j ↦ randCenteredIndicator (μ j) (Y j) (B j)
  let W : ∀ j : s, ℝ≥0 → Ω → K (j : J) → ℝ := fun j ↦
    if (j : J) = j0 then fun t ω x ↦ Z ω * V0 (j : J) t ω x else V0 (j : J)
  have hη' : ∀ j : s, IsCompensatorMeasure 𝓕 P
      (singlePointMeasure (τ (j : J)) (χ (j : J))) (η (j : J)) := fun j ↦ hη (j : J)
  have hζ' : ∀ j : s, IsDiscountedCompensator 𝓕 P (τ (j : J)) (η (j : J)) (ζ (j : J)) :=
    fun j ↦ hζ (j : J)
  have hfin' : ∀ j : s, ∀ᵐ ω ∂P, τ (j : J) ω < ⊤ := fun j ↦ hfin (j : J)
  have horth' : IsOrthogonalTimes P (fun j : s ↦ τ (j : J))
      (fun j ω ↦ ((η (j : J)) ω).fst) :=
    isOrthogonalTimes_subtype (η := fun j ω ↦ (η j ω).fst) horth s
  have hV : ∀ j : s, IsPredictableOnMarks 𝓕 (W j) := by
    intro j
    by_cases h : (j : J) = j0
    · simp only [W, ite_eq_left h]
      exact randCenteredIndicator_mul_isPredictableOnMarks (μ := μ (j : J)) (Y := Y (j : J))
        (B := B (j : J)) (hY (j : J)) (hμ (j : J)) (hB (j : J)) hZ
    · simp only [W, ite_eq_right h, V0]
      exact randCenteredIndicator_isPredictableOnMarks (μ := μ (j : J)) (Y := Y (j : J))
        (B := B (j : J)) (hY (j : J)) (hμ (j : J)) (hB (j : J))
  have hint : ∀ j : s, ∀ᵐ ω ∂P,
      Integrable (fun q : ℝ≥0 × K (j : J) ↦ W j q.1 ω q.2) (ζ (j : J) ω) := by
    intro j
    by_cases h : (j : J) = j0
    · simp only [W, ite_eq_left h]
      exact randCenteredIndicator_mul_integrable_zeta (hζ (j : J)) (Y (j : J)) (μ (j : J))
        (hY (j : J)) (hμ (j : J)) (hμ1 (j : J)) (hB (j : J)) hZ hC0 hZC
    · simp only [W, ite_eq_right h, V0]
      exact randCenteredIndicator_integrable_zeta (hζ (j : J)) (Y (j : J)) (μ (j : J))
        (hY (j : J)) (hμ (j : J)) (hμ1 (j : J)) (hB (j : J))
  have hzero : ∀ j : s, ∀ᵐ ω ∂P, terminalSurvival (ζ (j : J)) ω = 0 →
      ∫ q : ℝ≥0 × K (j : J), W j q.1 ω q.2 ∂ζ (j : J) ω = 0 := by
    intro j
    by_cases h : (j : J) = j0
    · simp only [W, ite_eq_left h]
      exact randCenteredIndicator_mul_terminal_zero (hζ (j : J)) (Y (j : J)) (μ (j : J))
        (hY (j : J)) (hμ1 (j : J)) (hB (j : J)) (hle (j : J)) Z
    · simp only [W, ite_eq_right h, V0]
      exact randCenteredIndicator_terminal_zero (hζ (j : J)) (Y (j : J)) (μ (j : J))
        (hY (j : J)) (hμ (j : J)) (hμ1 (j : J)) (hB (j : J)) (hle (j : J))
  have hU : ∀ j : s, Integrable (valueAtPair (discountedIntegrand (W j) (ζ (j : J)))
      (τ (j : J)) (χ (j : J))) P := by
    intro j
    by_cases h : (j : J) = j0
    · simp only [W, ite_eq_left h]
      exact randCenteredIndicator_mul_discountedIntegrand_integrable (h𝓕 := h𝓕) (hη := hη (j : J))
        (hζ := hζ (j : J)) (hfin := hfin (j : J)) (Y := Y (j : J)) (μ := μ (j : J))
        (B := B (j : J)) (hY := hY (j : J)) (hμ := hμ (j : J)) (hμ1 := hμ1 (j : J))
        (hB := hB (j : J)) (hle := hle (j : J)) (hZ := hZ) (hC0 := hC0) (hZC := hZC)
    · simp only [W, ite_eq_right h, V0]
      exact randCenteredIndicator_discountedIntegrand_integrable (h𝓕 := h𝓕) (hη := hη (j : J))
        (hζ := hζ (j : J)) (hfin := hfin (j : J)) (Y := Y (j : J)) (μ := μ (j : J))
        (B := B (j : J)) (hY := hY (j : J)) (hμ := hμ (j : J)) (hμ1 := hμ1 (j : J))
        (hB := hB (j : J)) (hle := hle (j : J))
  have hmoment : ∀ j : s, ∫⁻ ω,
      ‖valueAtPair (W j) (τ (j : J)) (χ (j : J)) ω‖ₑ ^ (s.card : ℝ) ∂P < ∞ := by
    intro j
    by_cases h : (j : J) = j0
    · simp only [W, ite_eq_left h]
      exact randCenteredIndicator_mul_moment (Y := Y (j : J)) (μ := μ (j : J))
        (B := B (j : J)) (hμ1 := hμ1 (j : J)) (hC0 := hC0) (hZC := hZC)
        (p := (s.card : ℝ)) hcard_pos.le
    · simp only [W, ite_eq_right h, V0]
      exact randCenteredIndicator_moment (Y := Y (j : J)) (μ := μ (j : J))
        (B := B (j : J)) (hμ1 := hμ1 (j : J)) (p := (s.card : ℝ)) hcard_pos.le
  have hres := Kallenberg.Internal.Discounted.integral_prod_valueAtPair_eq_zero
    (τ := fun j : s ↦ τ (j : J)) (χ := fun j : s ↦ χ (j : J))
    (η := fun j : s ↦ η (j : J)) (ζ := fun j : s ↦ ζ (j : J))
    (V := W) (p := fun _ : s ↦ (s.card : ℝ)) h𝓕 hη' hζ' hfin' horth' hV hint hzero hU
    (fun _ : s => hcard_pos) hsum hmoment
  let f : ∀ j : s, Ω → ℝ := fun j ω ↦
    valueAtPair (randCenteredIndicator (μ (j : J)) (Y (j : J)) (B (j : J))) (τ (j : J)) (χ (j : J)) ω
  have hWprod : ∀ ω, (∏ j : s, valueAtPair (W j) (τ j) (χ j) ω) = Z ω * ∏ j : s, f j ω := by
    intro ω
    let j0s : s := ⟨j0, hj0⟩
    have hv : ∀ j : s, valueAtPair (W j) (τ j) (χ j) ω =
        if j = j0s then Z ω * f j ω else f j ω := by
      intro j
      by_cases h : (j : J) = j0
      · have hjeq : j = j0s := Subtype.ext h
        rw [ite_eq_left hjeq]
        simp [W, h, valueAtPair, V0, f]
      · have hne : j ≠ j0s := fun heq ↦ h (congrArg Subtype.val heq)
        rw [ite_eq_right hne]
        simp [W, h, valueAtPair, V0, f]
    calc (∏ j : s, valueAtPair (W j) (τ j) (χ j) ω)
        = ∏ j : s, (if j = j0s then Z ω * f j ω else f j ω) :=
          Finset.prod_congr rfl fun j _ ↦ hv j
      _ = Z ω * ∏ j : s, f j ω := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j : s ↦ if j = j0s then Z ω * f j ω else f j ω) (Finset.mem_univ j0s)]
          rw [ite_eq_left rfl]
          have hrest : (∏ j ∈ Finset.univ.erase j0s,
              (if j = j0s then Z ω * f j ω else f j ω)) =
              ∏ j ∈ Finset.univ.erase j0s, f j ω := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            exact ite_eq_right ((Finset.mem_erase.mp hj).1)
          rw [hrest]
          rw [← Finset.mul_prod_erase Finset.univ (fun j : s ↦ f j ω) (Finset.mem_univ j0s)]
          ring
  have hWprod' : ∀ ω, (∏ j : s, valueAtPair (W j) (τ j) (χ j) ω) =
      Z ω * ∏ j : s,
        valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω := by
    intro ω
    simpa only [f] using hWprod ω
  refine ⟨hres.1.congr (Filter.Eventually.of_forall hWprod'), ?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hWprod')]
  exact hres.2

/-- The indicator of the event `Y_j (τ_j, χ_j) ∈ B_j`. -/
noncomputable def valueIndicator (Y : ∀ j, ℝ≥0 → Ω → K j → S j)
    (τ : J → Ω → WithTop ℝ≥0) (χ : ∀ j, Ω → K j) (B : ∀ j, Set (S j)) (j : J) (ω : Ω) : ℝ :=
  (B j).indicator (fun _ : S j ↦ (1 : ℝ)) (valueAtPair (Y j) (τ j) (χ j) ω)

set_option linter.unusedSectionVars false in
/-- The centered indicator evaluated at the pair is the indicator minus the random measure of the
set. -/
lemma valueAtPair_randCenteredIndicator_eq
    (Y : ∀ j, ℝ≥0 → Ω → K j → S j) (τ : J → Ω → WithTop ℝ≥0) (χ : ∀ j, Ω → K j)
    (μ : ∀ j, Ω → Measure (S j)) (B : ∀ j, Set (S j)) (j : J) (ω : Ω) :
    valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω =
      valueIndicator Y τ χ B j ω - (μ j ω).real (B j) := by
  simp only [valueAtPair, randCenteredIndicator, valueIndicator, Set.indicator, Measure.real]
  by_cases h : Y j ((τ j ω).untopD 0) ω (χ j ω) ∈ B j <;> simp [h]

set_option linter.unusedSectionVars false in
/-- Measurability of `ω ↦ μ ω B` when `μ` is `𝓕 0`-measurable. -/
lemma measurable_measureReal_zero {S₀ : Type*} [MeasurableSpace S₀]
    {μ : Ω → Measure S₀} (hμ : Measurable[𝓕 0] μ) {B : Set S₀} (hB : MeasurableSet B) :
    Measurable[𝓕 0] fun ω ↦ (μ ω).real B := by
  exact (Measure.measurable_coe hB).ennreal_toReal.comp hμ

/-- The zero-mean product formula for a nonempty finite set of indices, stated with a Finset
product and random centered indicators. -/
lemma integrable_integral_mul_prod_centered_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (T : Finset J) (hT : T.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    Integrable (fun ω ↦ Z ω * ∏ j ∈ T,
      (valueIndicator Y τ χ B j ω - (μ j ω).real (B j))) P ∧
      ∫ ω, Z ω * ∏ j ∈ T,
        (valueIndicator Y τ χ B j ω - (μ j ω).real (B j)) ∂P = 0 := by
  classical
  have hres := integral_prod_rand_centeredIndicator_mul_eq_zero (h𝓕 := h𝓕) (hη := hη) (hζ := hζ)
    (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
    (s := T) (hs := hT) (B := B) (hB := hB) (Z := Z) (hZ := hZ) (hC0 := hC0) (hZC := hZC)
  have hfun : ∀ ω, (Z ω * ∏ j : T,
        valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω) =
      Z ω * ∏ j ∈ T, (valueIndicator Y τ χ B j ω - (μ j ω).real (B j)) := by
    intro ω
    congr 1
    rw [Finset.prod_coe_sort (s := T) (f := fun j : J =>
      valueAtPair (randCenteredIndicator (μ j) (Y j) (B j)) (τ j) (χ j) ω)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact valueAtPair_randCenteredIndicator_eq Y τ χ μ B j ω
  refine ⟨hres.1.congr (Filter.Eventually.of_forall hfun), ?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hfun)]
  exact hres.2

/-- Expanding the product of indicators of a finite family of events: only the term without
centered factors survives in the integral against a bounded `𝓕 0`-measurable factor. -/
theorem integral_prod_valueIndicator_eq
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (I : Finset J) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C)
    (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, Z ω * ∏ j ∈ I, valueIndicator Y τ χ B j ω ∂P =
      ∫ ω, Z ω * ∏ j ∈ I, (μ j ω).real (B j) ∂P := by
  classical
  let v : J → Ω → ℝ := fun j ω ↦ valueIndicator Y τ χ B j ω - (μ j ω).real (B j)
  let m : J → Ω → ℝ := fun j ω ↦ (μ j ω).real (B j)
  have hmeas_m : ∀ j, Measurable[𝓕 0] (m j) := fun j =>
    measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)
  have hprod_eq : ∀ ω, Z ω * ∏ j ∈ I, valueIndicator Y τ χ B j ω =
      ∑ T ∈ I.powerset, Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω)) := by
    intro ω
    rw [← Finset.mul_sum]
    congr 1
    have h := Finset.prod_add (fun j => v j ω) (fun j => m j ω) I
    rw [← h]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [v, m, sub_add_cancel]
  have hterm : ∀ T ∈ I.powerset,
      Integrable (fun ω ↦ Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω))) P ∧
      ∫ ω, Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω)) ∂P =
        if T = ∅ then ∫ ω, Z ω * ∏ j ∈ I, m j ω ∂P else 0 := by
    intro T hT_pow
    let Z' : Ω → ℝ := fun ω ↦ Z ω * ∏ j ∈ I \ T, m j ω
    have hZ' : Measurable[𝓕 0] Z' := by
      refine hZ.mul (Finset.measurable_fun_prod _ fun j _ => hmeas_m j)
    have hZC' : ∀ᵐ ω ∂P, |Z' ω| ≤ C := by
      have hb : ∀ᵐ ω ∂P, ∀ j ∈ I \ T, 0 ≤ m j ω ∧ m j ω ≤ 1 :=
        (Finset.eventually_all (I \ T)).2 fun j _ => by
          filter_upwards [hμ1 j] with ω hprob
          let : IsProbabilityMeasure (μ j ω) := hprob
          exact ⟨measureReal_nonneg, measureReal_le_one⟩
      filter_upwards [hZC, hb] with ω hZCω hmb
      have hprod_le : |∏ j ∈ I \ T, m j ω| ≤ 1 := by
        have hnonneg : ∀ j ∈ I \ T, 0 ≤ m j ω := fun j hj => (hmb j hj).1
        have hle1 : ∀ j ∈ I \ T, m j ω ≤ 1 := fun j hj => (hmb j hj).2
        calc |∏ j ∈ I \ T, m j ω| = ∏ j ∈ I \ T, m j ω :=
              abs_of_nonneg (Finset.prod_nonneg hnonneg)
          _ ≤ 1 := Finset.prod_le_one₀ hnonneg hle1
      calc |Z' ω| = |Z ω| * |∏ j ∈ I \ T, m j ω| := by simp [Z', abs_mul]
        _ ≤ C * 1 := mul_le_mul hZCω hprod_le (abs_nonneg _) hC0
        _ = C := by ring
    by_cases hTempty : T = ∅
    · subst hTempty
      have hint : Integrable (fun ω ↦ Z ω * ((∏ j ∈ ∅, v j ω) * (∏ j ∈ I \ ∅, m j ω))) P := by
        have hfun : (fun ω ↦ Z ω * ((∏ j ∈ ∅, v j ω) * (∏ j ∈ I \ ∅, m j ω))) =
            fun ω ↦ Z' ω := by
          funext ω; simp [Z']
        rw [hfun]
        refine Integrable.of_bound (hZ'.mono (𝓕.le 0) le_rfl).aestronglyMeasurable C ?_
        filter_upwards [hZC'] with ω hω
        simpa [Real.norm_eq_abs] using hω
      refine ⟨hint, ?_⟩
      rw [ite_eq_left rfl]
      congr 1
      funext ω
      simp
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTempty
      have hres := integrable_integral_mul_prod_centered_eq_zero (h𝓕 := h𝓕) (hη := hη)
        (hζ := hζ) (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1)
        (hle := hle) (T := T) (hT := hTne) (B := B) (hB := hB) (Z := Z')
        (hZ := hZ') (hC0 := hC0) (hZC := hZC')
      have hfun : (fun ω ↦ Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω))) =
          fun ω ↦ Z' ω * ∏ j ∈ T, v j ω := by
        funext ω; simp only [Z']; ring
      refine ⟨by rw [hfun]; exact hres.1, ?_⟩
      rw [ite_eq_right hTempty, hfun]
      exact hres.2
  have hint_sum : ∀ T ∈ I.powerset,
      Integrable (fun ω ↦ Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω))) P :=
    fun T hT => (hterm T hT).1
  calc ∫ ω, Z ω * ∏ j ∈ I, valueIndicator Y τ χ B j ω ∂P
      = ∫ ω, (∑ T ∈ I.powerset, Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω))) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => hprod_eq ω)
    _ = ∑ T ∈ I.powerset, ∫ ω, Z ω * ((∏ j ∈ T, v j ω) * (∏ j ∈ I \ T, m j ω)) ∂P :=
        integral_finsetSum _ (fun T hT => hint_sum T hT)
    _ = ∑ T ∈ I.powerset, if T = ∅ then ∫ ω, Z ω * ∏ j ∈ I, m j ω ∂P else 0 :=
        Finset.sum_congr rfl fun T hT => (hterm T hT).2
    _ = ∫ ω, Z ω * ∏ j ∈ I, m j ω ∂P := by
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro T _ hTne
          exact ite_eq_right hTne
        · intro h
          exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset I)) h

set_option linter.unusedSectionVars false in
/-- The indicator of `γ_j ∈ B_j` is measurable when `γ_j` is measurable. -/
lemma measurable_valueIndicator
    (h𝓕 : 𝓕.IsCompleteFor P) (j : J)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hfin : ∀ᵐ ω ∂P, τ j ω < ⊤) (hY : IsPredictableOnMarks 𝓕 (Y j))
    {B : Set (S j)} (hB : MeasurableSet B) :
    Measurable (fun ω ↦ (B.indicator (fun _ : S j ↦ (1 : ℝ))
      (valueAtPair (Y j) (τ j) (χ j) ω))) := by
  have hγ : Measurable (valueAtPair (Y j) (τ j) (χ j)) :=
    Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks (E := S j) h𝓕 hη hY hfin
  exact measurable_const.indicator hB |>.comp hγ

set_option linter.unusedSectionVars false in
/-- The indicator process is the indicator of the preimage event. -/
lemma valueIndicator_eq_indicator_preimage
    (Y : ∀ j, ℝ≥0 → Ω → K j → S j) (τ : J → Ω → WithTop ℝ≥0) (χ : ∀ j, Ω → K j)
    (B : ∀ j, Set (S j)) (j : J) (ω : Ω) :
    valueIndicator Y τ χ B j ω =
      ({ω' | valueAtPair (Y j) (τ j) (χ j) ω' ∈ B j}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω := by
  by_cases h : valueAtPair (Y j) (τ j) (χ j) ω ∈ B j <;>
    simp [valueIndicator, Set.indicator, h]

set_option linter.unusedSectionVars false in
/-- The product of the indicator processes is the indicator of the intersection. -/
lemma prod_valueIndicator_eq_indicator_iInter
    (Y : ∀ j, ℝ≥0 → Ω → K j → S j) (τ : J → Ω → WithTop ℝ≥0) (χ : ∀ j, Ω → K j)
    (B : ∀ j, Set (S j)) (I : Finset J) (ω : Ω) :
    (∏ j ∈ I, valueIndicator Y τ χ B j ω) =
      (⋂ j ∈ I, {ω' | valueAtPair (Y j) (τ j) (χ j) ω' ∈ B j}).indicator
        (fun _ : Ω ↦ (1 : ℝ)) ω := by
  classical
  have hfun : ∀ j ∈ I, valueIndicator Y τ χ B j ω =
      if valueAtPair (Y j) (τ j) (χ j) ω ∈ B j then (1 : ℝ) else 0 := by
    intro j _
    simp only [valueIndicator, Set.indicator]
  rw [Finset.prod_congr rfl hfun, Finset.prod_boole]
  by_cases h : ∀ j ∈ I, valueAtPair (Y j) (τ j) (χ j) ω ∈ B j
  · rw [ite_eq_left h]
    have hmem : ω ∈ ⋂ j ∈ I, {ω' | valueAtPair (Y j) (τ j) (χ j) ω' ∈ B j} := by
      simp only [Set.mem_iInter]
      exact h
    rw [Set.indicator_of_mem hmem]
  · rw [ite_eq_right h]
    have hnot : ω ∉ ⋂ j ∈ I, {ω' | valueAtPair (Y j) (τ j) (χ j) ω' ∈ B j} := by
      simp only [Set.mem_iInter]
      exact h
    rw [Set.indicator_of_notMem hnot]

/-- Project helper: the conditional expectation given `𝓕 0` of a product of
transformed-mark indicators factorizes. -/
theorem condExp_prod_valueIndicator
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (I : Finset J) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j)) :
    P[fun ω ↦ ∏ j ∈ I, valueIndicator Y τ χ B j ω | 𝓕 0] =ᵐ[P]
      fun ω ↦ ∏ j ∈ I, (μ j ω).real (B j) := by
  classical
  let f : Ω → ℝ := fun ω ↦ ∏ j ∈ I, valueIndicator Y τ χ B j ω
  let g : Ω → ℝ := fun ω ↦ ∏ j ∈ I, (μ j ω).real (B j)
  have hfm : Measurable f := by
    refine Finset.measurable_fun_prod _ fun j _ => ?_
    exact (measurable_valueIndicator (h𝓕 := h𝓕) j (hη := hη j) (hfin := hfin j)
      (hY := hY j) (hB := hB j))
  have hf_bound : ∀ ω, |f ω| ≤ 1 := by
    intro ω
    simp only [f]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => ?_
    have : valueIndicator Y τ χ B j ω = (if valueAtPair (Y j) (τ j) (χ j) ω ∈ B j then (1 : ℝ) else 0) := by
      simp only [valueIndicator, Set.indicator]
    rw [this]
    split_ifs <;> simp
  have hf_int : Integrable f P :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hf_bound ω)
  have hg0 : Measurable[𝓕 0] g := by
    refine Finset.measurable_fun_prod _ fun j _ => ?_
    exact measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)
  have hg : Measurable g := hg0.mono (𝓕.le 0) le_rfl
  have hg_bound : ∀ᵐ ω ∂P, |g ω| ≤ 1 := by
    have hb : ∀ᵐ ω ∂P, ∀ j ∈ I, 0 ≤ (μ j ω).real (B j) ∧ (μ j ω).real (B j) ≤ 1 :=
      (Finset.eventually_all I).2 fun j _ => by
        filter_upwards [hμ1 j] with ω hprob
        let : IsProbabilityMeasure (μ j ω) := hprob
        exact ⟨measureReal_nonneg, measureReal_le_one⟩
    filter_upwards [hb] with ω hmb
    simp only [g]
    rw [Finset.abs_prod]
    calc ∏ j ∈ I, |(μ j ω).real (B j)| = ∏ j ∈ I, (μ j ω).real (B j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          exact abs_of_nonneg (hmb j hj).1
      _ ≤ 1 := Finset.prod_le_one₀ (fun j hj => (hmb j hj).1) (fun j hj => (hmb j hj).2)
  have hg_int : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (by
      filter_upwards [hg_bound] with ω hω
      simpa [Real.norm_eq_abs] using hω)
  have hce := ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 0) (m₀ := m) (𝓕.le 0)
    hf_int (fun s _ _ => hg_int.integrableOn) ?_ hg0.aestronglyMeasurable
  · exact hce.symm
  · intro s hs _
    let Z : Ω → ℝ := s.indicator (fun _ : Ω => (1 : ℝ))
    have hZ : Measurable[𝓕 0] Z := measurable_const.indicator hs
    have hZC : ∀ᵐ ω ∂P, |Z ω| ≤ 1 := Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ s <;> simp [Z, hω]
    have h := integral_prod_valueIndicator_eq (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
      (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (I := I)
      (B := B) (hB := hB) (Z := Z) (hZ := hZ) (hC0 := zero_le_one) (hZC := hZC)
    have hL : (fun ω => Z ω * f ω) = s.indicator f := by
      funext ω; by_cases hω : ω ∈ s <;> simp [Z, hω]
    have hR : (fun ω => Z ω * g ω) = s.indicator g := by
      funext ω; by_cases hω : ω ∈ s <;> simp [Z, hω]
    have hsm : MeasurableSet s := (𝓕.le 0) s hs
    calc ∫ x in s, g x ∂P = ∫ x, s.indicator g x ∂P := (integral_indicator hsm).symm
      _ = ∫ x, Z x * g x ∂P := by rw [hR]
      _ = ∫ x, Z x * f x ∂P := h.symm
      _ = ∫ x, s.indicator f x ∂P := by rw [hL]
      _ = ∫ x in s, f x ∂P := integral_indicator hsm

/-- The conditional law of `Y_j (τ_j, χ_j)` given `𝓕 0` is `μ_j`. -/
theorem hasConditionalLaw_valueAtPair
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (j : J) :
    HasConditionalLaw (𝓕 0) (valueAtPair (Y j) (τ j) (χ j)) (μ j) P := by
  classical
  refine ⟨(Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks (E := S j)
    h𝓕 (hη j) (hY j) (hfin j)).aemeasurable, ?_⟩
  intro B hB
  let B' : ∀ i, Set (S i) := fun i => if h : i = j then h ▸ B else Set.univ
  have hB' : ∀ i, MeasurableSet (B' i) := by
    intro i; dsimp [B']; split_ifs with h
    · subst h; exact hB
    · exact MeasurableSet.univ
  have h := condExp_prod_valueIndicator (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
    (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
    (I := {j}) (B := B') (hB := hB')
  have hBj : B' j = B := by simp [B']
  have hfun : (fun ω => ∏ i ∈ ({j} : Finset J), valueIndicator Y τ χ B' i ω) =ᵐ[P]
      ({ω | valueAtPair (Y j) (τ j) (χ j) ω ∈ B}).indicator (fun _ : Ω => (1 : ℝ)) := by
    filter_upwards with ω
    rw [Finset.prod_singleton]
    have hvw := valueIndicator_eq_indicator_preimage Y τ χ B' j ω
    rwa [hBj] at hvw
  have hrhs : (fun ω => ∏ i ∈ ({j} : Finset J), (μ i ω).real (B' i)) =
      fun ω => (μ j ω).real B := by
    funext ω
    rw [Finset.prod_singleton, hBj]
  rw [hrhs] at h
  exact (condExp_congr_ae hfun).symm.trans h

end OrthogonalProduct

end Kallenberg.Internal.BrownianCalculus
