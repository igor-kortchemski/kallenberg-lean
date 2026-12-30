/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PathwiseProduct
public import Kallenberg.Internal.Discounted.Integrand
public import Kallenberg.Internal.Discounted.FundamentalMartingale
public import Kallenberg.Internal.Discounted.OrthogonalTimes
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Auxiliary results ([kallenberg2021], 10.26)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Discounted

set_option linter.unusedSectionVars false
section NodeHelpers

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-! ### A predictable version of the discounted integrand -/

section PredDiscount

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {V : ℝ≥0 → Ω → S → ℝ}

/-- The explicit signed vector measure on time whose cumulative function is the fundamental
process: a weighted point mass at `τ` minus the time pushforward of `U · η`. -/
private noncomputable def nodePathMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} (U : ℝ≥0 → Ω → S → ℝ) (ω : Ω) : VectorMeasure ℝ≥0 ℝ :=
  VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω) -
    ((η ω).withDensityᵥ (fun p : ℝ≥0 × S => U p.1 ω p.2)).map Prod.fst

omit [IsProbabilityMeasure P] in
/-- The time pushforward of the weighted measure has no mass at time `0`. -/
private lemma nodeWeightedPushforward_singleton_zero {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : IsMarkedRandomMeasure η) {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω}
    (hU : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω)) :
    (((η ω).withDensityᵥ (fun p : ℝ≥0 × S => U p.1 ω p.2)).map Prod.fst) {0} = 0 := by
  rw [VectorMeasure.map_apply (v := (η ω).withDensityᵥ (fun p : ℝ≥0 × S => U p.1 ω p.2)) measurable_fst (measurableSet_singleton 0)]
  have hpre : Prod.fst ⁻¹' ({0} : Set ℝ≥0) = ({0} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
    ext p
    simp
  rw [hpre, withDensityᵥ_apply hU (measurableSet_singleton 0 |>.prod MeasurableSet.univ)]
  have hzero : (η ω).restrict ({0} ×ˢ (Set.univ : Set S)) = 0 :=
    Measure.restrict_eq_zero.mpr (hη_marked.measure_zero ω)
  change ∫ x, (fun p : ℝ≥0 × S => U p.1 ω p.2) x ∂((η ω).restrict ({0} ×ˢ Set.univ)) = 0
  rw [hzero]
  simp

omit [IsProbabilityMeasure P] in
/-- The explicit time measure has no mass at `0` when the pair time is strictly positive. -/
private lemma nodePathMeasure_singleton_zero {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} (hη_marked : IsMarkedRandomMeasure η) {ω : Ω}
    (hpos : 0 < τ ω) (hfin : τ ω < ⊤) {U : ℝ≥0 → Ω → S → ℝ}
    (hU : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω)) :
    nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω {0} = 0 := by
  unfold nodePathMeasure
  rw [sub_apply]
  have hdirac : VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω) {0} = 0 := by
    apply VectorMeasure.dirac_apply_of_notMem
    intro hmem
    have hun : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h (ne_of_lt hfin)
      | coe r => rw [WithTop.untopD_coe]
    have : τ ω ≤ (0 : WithTop ℝ≥0) := by
      rw [← hun]
      exact WithTop.coe_le_coe.mpr (le_of_eq (by simpa [Set.mem_singleton_iff] using hmem))
    exact (not_lt_of_ge this) hpos
  rw [hdirac, zero_sub, neg_eq_zero]
  exact nodeWeightedPushforward_singleton_zero hη_marked hU

omit [IsProbabilityMeasure P] in
/-- The cumulative function of `nodePathMeasure` is the fundamental process. -/
private lemma nodePathMeasure_apply_Ioc {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} (_hη_marked : IsMarkedRandomMeasure η) {ω : Ω}
    (hpos : 0 < τ ω) (hfin : τ ω < ⊤) {U : ℝ≥0 → Ω → S → ℝ}
    (hU : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω)) (t : ℝ≥0) :
    nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω (Set.Ioc 0 t) =
      fundamentalProcess τ χ η U t ω := by
  unfold nodePathMeasure fundamentalProcess
  rw [sub_apply]
  have hdirac : VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω) (Set.Ioc 0 t) =
      ({ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ) ω) := by
    have hun : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h (ne_of_lt hfin)
      | coe r => rw [WithTop.untopD_coe]
    have hposr : 0 < (τ ω).untopD 0 := by
      have : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := hpos
      rw [← hun] at this
      exact WithTop.coe_lt_coe.mp this
    by_cases ht : τ ω ≤ (t : WithTop ℝ≥0)
    · have hmem' : (τ ω).untopD 0 ∈ Set.Ioc 0 t := by
        refine ⟨hposr, ?_⟩
        have : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
          rwa [hun]
        exact WithTop.coe_le_coe.mp this
      rw [VectorMeasure.dirac_apply_of_mem measurableSet_Ioc hmem',
        Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from ht)]
    · have hnot : (τ ω).untopD 0 ∉ Set.Ioc 0 t := by
        intro hmem
        have hle : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr hmem.2
        exact ht (by rwa [hun] at hle)
      rw [VectorMeasure.dirac_apply_of_notMem hnot,
        Set.indicator_of_notMem (show ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from ht)]
  have hpush : (((η ω).withDensityᵥ (fun p : ℝ≥0 × S => U p.1 ω p.2)).map Prod.fst)
      (Set.Ioc 0 t) = markedIntegral U η t ω := by
    rw [VectorMeasure.map_apply (v := (η ω).withDensityᵥ (fun p : ℝ≥0 × S => U p.1 ω p.2))
      measurable_fst measurableSet_Ioc]
    have hpre : Prod.fst ⁻¹' (Set.Ioc 0 t : Set ℝ≥0) =
        (Set.Ioc 0 t ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
      ext p
      simp
    rw [hpre, withDensityᵥ_apply hU (measurableSet_Ioc.prod MeasurableSet.univ)]
    rfl
  rw [hdirac, hpush]

end PredDiscount

/-! ### Basic facts about single point measures -/

/-! ### Integration against the explicit time measure -/

section PathMeasureIntegral

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

omit [IsProbabilityMeasure P] in
/-- The explicit time measure of a path has finite total variation when the integrand is
integrable. -/
private lemma nodePathMeasure_finiteVariation {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω}
    (hU : Integrable (fun p : ℝ≥0 × S ↦ U p.1 ω p.2) (η ω)) :
    IsFiniteMeasure (nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω).variation := by
  unfold nodePathMeasure
  have hvar : ((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).variation =
      (η ω).withDensity (fun p : ℝ≥0 × S ↦ ‖U p.1 ω p.2‖ₑ) :=
    Measure.variation_withDensityᵥ hU
  have hPow : IsFiniteMeasure
      ((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).variation := by
    rw [hvar]
    exact isFiniteMeasure_withDensity (ne_of_lt hU.2)
  have hMap : IsFiniteMeasure
      (((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).map Prod.fst).variation :=
    inferInstance
  have hDirac : IsFiniteMeasure
      (VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω)).variation := inferInstance
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_sub_le (μ := _) (ν := _))

omit [IsProbabilityMeasure P] in
/-- Integration of a bounded measurable process against the explicit time measure over all
times. -/
private lemma nodeIntegral_univ_nodePathMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω}
    (hU : Integrable (fun p : ℝ≥0 × S ↦ U p.1 ω p.2) (η ω))
    (hUm : Measurable fun p : ℝ≥0 × S ↦ U p.1 ω p.2)
    {H : ℝ≥0 → ℝ} (hHm : Measurable H)
    (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |H s| ≤ C) :
    ∫ᵛ s, H s ∂• nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω =
      H ((τ ω).untopD 0) * valueAtPair U τ χ ω -
        ∫ p : ℝ≥0 × S, H p.1 * U p.1 ω p.2 ∂η ω := by
  classical
  obtain ⟨C, hC0, hC⟩ := hHb
  unfold nodePathMeasure
  have : IsFiniteMeasure
      ((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).variation := by
    have hvar : ((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).variation =
        (η ω).withDensity (fun p : ℝ≥0 × S ↦ ‖U p.1 ω p.2‖ₑ) :=
      Measure.variation_withDensityᵥ hU
    rw [hvar]
    exact isFiniteMeasure_withDensity (ne_of_lt hU.2)
  have : IsFiniteMeasure
      (((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).map Prod.fst).variation :=
    inferInstance
  have : IsFiniteMeasure
      (VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω)).variation := inferInstance
  have hH_int_dirac : (VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω)).Integrable H :=
    Integrable.of_bound hHm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hH_int_map : (((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).map Prod.fst).Integrable H :=
    Integrable.of_bound hHm.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [VectorMeasure.integral_sub_vectorMeasure hH_int_dirac hH_int_map]
  have hdirac : ∫ᵛ s, H s ∂• VectorMeasure.dirac ((τ ω).untopD 0) (valueAtPair U τ χ ω) =
      H ((τ ω).untopD 0) * valueAtPair U τ χ ω := by
    rw [VectorMeasure.integral_dirac]
    simp
  have hmap : ∫ᵛ s, H s ∂•
      (((η ω).withDensityᵥ (fun p : ℝ≥0 × S ↦ U p.1 ω p.2)).map Prod.fst) =
      ∫ p : ℝ≥0 × S, H p.1 * U p.1 ω p.2 ∂η ω := by
    rw [VectorMeasure.integral_map measurable_fst hHm.aestronglyMeasurable]
    · exact integral_withDensityᵥ_eq_integral_mul hU hUm (hHm.comp measurable_fst) ⟨C, hC0, fun p => hC p.1⟩
    · exact Integrable.of_bound (hHm.comp measurable_fst).aestronglyMeasurable C
        (Eventually.of_forall fun p => hC p.1)
  rw [hdirac, hmap]

omit [IsProbabilityMeasure P] in
/-- Integration of a bounded measurable process against the explicit time measure over `(0, t]`. -/
private lemma nodeIntegral_Ioc_nodePathMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω}
    (hU : Integrable (fun p : ℝ≥0 × S ↦ U p.1 ω p.2) (η ω))
    (hUm : Measurable fun p : ℝ≥0 × S ↦ U p.1 ω p.2)
    {H : ℝ≥0 → ℝ} (hHm : Measurable H)
    (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |H s| ≤ C) (t : ℝ≥0) :
    ∫ᵛ s in Set.Ioc 0 t, H s ∂• nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω =
      (if (τ ω).untopD 0 ∈ Set.Ioc 0 t then H ((τ ω).untopD 0) * valueAtPair U τ χ ω else 0) -
        ∫ p : ℝ≥0 × S, (if p.1 ∈ Set.Ioc 0 t then H p.1 else 0) * U p.1 ω p.2 ∂η ω := by
  classical
  rw [← VectorMeasure.integral_indicator (μ := nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω)
    measurableSet_Ioc]
  have hK_meas : Measurable ((Set.Ioc 0 t).indicator H) := hHm.indicator measurableSet_Ioc
  have hK_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |(Set.Ioc 0 t).indicator H s| ≤ C := by
    obtain ⟨C, hC0, hC⟩ := hHb
    refine ⟨C, hC0, fun s => ?_⟩
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hs]
      exact hC s
    · rw [Set.indicator_of_notMem hs]
      simpa using hC0
  have h := nodeIntegral_univ_nodePathMeasure (τ := τ) (χ := χ) (η := η) (U := U) (ω := ω)
    hU hUm hK_meas hK_bd
  rw [h]
  simp only [Set.indicator_apply]
  split_ifs <;> simp

end PathMeasureIntegral

/-! ### Maximal rational bound and bounded left-limit processes -/

section MaximalBound

variable {Ω J : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A sequence of nonnegative rationals approaching a positive time from below. -/
private lemma exists_ratBelow_seq (t : ℝ≥0) (ht : 0 < t) :
    ∃ q : ℕ → ℚ≥0, (∀ k, (q k : ℝ≥0) < t) ∧
      Tendsto (fun k => (q k : ℝ≥0)) atTop (𝓝[<] t) := by
  have hlt : ∀ k : ℕ, (t - (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) < t := by
    intro k
    have hpos : (0 : ℝ≥0) < (1 : ℝ≥0) / ((k : ℝ≥0) + 1) := by positivity
    by_cases hc : (1 : ℝ≥0) / ((k : ℝ≥0) + 1) ≤ t
    · rw [tsub_lt_iff_left hc]
      simp [add_comm]
    · rw [tsub_eq_zero_of_le (le_of_not_ge hc)]
      exact ht
  have hex : ∀ k : ℕ, ∃ r : ℚ,
      ((t - (1 : ℝ≥0) / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) < (r : ℝ) ∧ (r : ℝ) < (t : ℝ) :=
    fun k => exists_rat_btwn (by exact_mod_cast hlt k)
  choose r hr1 hr2 using hex
  have hrnn : ∀ k, (0 : ℚ) ≤ r k := by
    intro k
    have h0r : (0 : ℝ) ≤ ((t - (1 : ℝ≥0) / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    exact_mod_cast le_of_lt (lt_of_le_of_lt h0r (hr1 k))
  let q : ℕ → ℚ≥0 := fun k => ⟨r k, hrnn k⟩
  have hq_lt : ∀ k : ℕ, (q k : ℝ≥0) < t := fun k => by exact_mod_cast hr2 k
  have hq_between : ∀ k : ℕ, (t - (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) ≤ (q k : ℝ≥0) := fun k => by
    exact_mod_cast le_of_lt (hr1 k)
  have htend : Tendsto (fun k : ℕ => (q k : ℝ≥0)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hq_between
      (fun k => le_of_lt (hq_lt k))
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    have h2 : Tendsto (fun k : ℕ => t - (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) atTop (𝓝 (t - 0)) :=
      tendsto_const_nhds.sub h1
    simpa using h2
  exact ⟨q, hq_lt, tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hq_lt⟩⟩

/-- The predictable set where all rational prior values of a finite family of processes are at
most `n`. -/
private noncomputable def nodeMaxCeilSet [Fintype J] (F : J → ℝ≥0 → Ω → ℝ) (n : ℕ) :
    Set (ℝ≥0 × Ω) :=
  {p | ∀ (i : J) (q : ℚ≥0), (q : ℝ≥0) < p.1 → |F i (q : ℝ≥0) p.2| ≤ (n : ℝ)}

/-- Indicator of `nodeMaxCeilSet` times the product of the left limits of the other processes. -/
private noncomputable def nodeBoundedLeftLim [Fintype J] [DecidableEq J]
    (F : J → ℝ≥0 → Ω → ℝ) (n : ℕ) (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (nodeMaxCeilSet F n).indicator
    (fun p : ℝ≥0 × Ω ↦ ∏ i ∈ Finset.univ.erase j, Function.leftLim (fun s => F i s p.2) p.1)
    (t, ω)

/-- `nodeMaxCeilSet` is predictable when the family is strongly adapted. -/
private lemma nodeMeasurableSet_maxCeilSet [Fintype J] {F : J → ℝ≥0 → Ω → ℝ}
    (hF : ∀ j, StronglyAdapted 𝓕 (F j)) (n : ℕ) :
    MeasurableSet[𝓕.predictable] (nodeMaxCeilSet F n) := by
  have hcomp : nodeMaxCeilSet F n =
      (⋃ (i : J) (q : ℚ≥0), Set.Ioi (q : ℝ≥0) ×ˢ
        {ω : Ω | (n : ℝ) < |F i (q : ℝ≥0) ω|})ᶜ := by
    ext p
    simp only [nodeMaxCeilSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_prod, Set.mem_Ioi, not_exists, not_and, not_lt]
  rw [hcomp]
  apply MeasurableSet.compl
  refine MeasurableSet.iUnion fun i => ?_
  refine MeasurableSet.iUnion fun q => ?_
  have hmeas : MeasurableSet[𝓕 (q : ℝ≥0)] {ω : Ω | (n : ℝ) < |F i (q : ℝ≥0) ω|} := by
    have hMeas : Measurable[𝓕 (q : ℝ≥0)] (fun ω => |F i (q : ℝ≥0) ω|) :=
      continuous_abs.measurable.comp (hF i (q : ℝ≥0)).measurable
    exact hMeas measurableSet_Ioi
  exact measurableSet_predictable_Ioi_prod hmeas

/-- `nodeBoundedLeftLim` is predictable. -/
private lemma nodeMeasurable_nodeBoundedLeftLim [Fintype J] [DecidableEq J]
    {F : J → ℝ≥0 → Ω → ℝ} (hF : ∀ j, StronglyAdapted 𝓕 (F j))
    (hL : ∀ j, IsStronglyPredictable 𝓕 (fun t ω => Function.leftLim (fun s => F j s ω) t))
    (n : ℕ) (j : J) :
    Measurable[𝓕.predictable] (Function.uncurry (nodeBoundedLeftLim F n j)) := by
  classical
  have hprod : Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω =>
      ∏ i ∈ Finset.univ.erase j, Function.leftLim (fun s => F i s p.2) p.1) := by
    refine Finset.measurable_prod (Finset.univ.erase j) fun i _ => ?_
    exact (hL i).measurable
  have hset : MeasurableSet[𝓕.predictable] (nodeMaxCeilSet F n) :=
    nodeMeasurableSet_maxCeilSet (F := F) hF n
  change Measurable[𝓕.predictable] ((nodeMaxCeilSet F n).indicator
    (fun p : ℝ≥0 × Ω ↦ ∏ i ∈ Finset.univ.erase j, Function.leftLim (fun s => F i s p.2) p.1))
  exact hprod.indicator hset

/-- On `nodeMaxCeilSet`, the left limits of a càdlàg family vanishing at `0` are bounded by `n`. -/
private lemma nodeAbs_leftLim_le_of_mem_maxCeilSet [Fintype J] {F : J → ℝ≥0 → Ω → ℝ}
    (hCad : ∀ j ω, IsCadlag fun t => F j t ω) (h0 : ∀ j ω, F j 0 ω = 0)
    {n : ℕ} {ω : Ω} {i : J} {t : ℝ≥0} (hC : (t, ω) ∈ nodeMaxCeilSet F n) :
    |Function.leftLim (fun s => F i s ω) t| ≤ (n : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot, h0 i ω]
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    obtain ⟨q, hq_lt, hq_tend⟩ := exists_ratBelow_seq t htpos
    have hbound : ∀ k, |F i (q k) ω| ≤ (n : ℝ) := fun k => hC i (q k) (hq_lt k)
    have htend : Tendsto (fun k => |F i (q k) ω|) atTop
        (𝓝 |Function.leftLim (fun s => F i s ω) t|) :=
      (continuous_abs.tendsto _).comp ((hCad i ω).tendsto_nhdsLT_leftLim t |>.comp hq_tend)
    exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- `nodeBoundedLeftLim` is bounded by `n` to the power `|J| - 1`. -/
private lemma nodeAbs_nodeBoundedLeftLim_le [Fintype J] [DecidableEq J]
    {F : J → ℝ≥0 → Ω → ℝ} (hCad : ∀ j ω, IsCadlag fun t => F j t ω)
    (h0 : ∀ j ω, F j 0 ω = 0) (n : ℕ) (j : J) (t : ℝ≥0) (ω : Ω) :
    |nodeBoundedLeftLim F n j t ω| ≤ (n : ℝ) ^ (Fintype.card J - 1) := by
  classical
  unfold nodeBoundedLeftLim
  by_cases hmem : (t, ω) ∈ nodeMaxCeilSet F n
  · rw [Set.indicator_of_mem hmem]
    calc |∏ i ∈ Finset.univ.erase j, Function.leftLim (fun s => F i s ω) t|
        = ∏ i ∈ Finset.univ.erase j, |Function.leftLim (fun s => F i s ω) t| :=
          Finset.abs_prod _ _
      _ ≤ ∏ _i ∈ Finset.univ.erase j, (n : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          exact nodeAbs_leftLim_le_of_mem_maxCeilSet hCad h0 hmem
      _ = (n : ℝ) ^ (Fintype.card J - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  · rw [Set.indicator_of_notMem hmem]
    simp only [abs_zero]
    positivity

end MaximalBound

/-! ### Compensation formula with a bounded predictable factor -/

section BoundedCompensation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The compensation formula for a bounded predictable factor times the discounted integrand. -/
private lemma nodeCompensationFormula_bounded (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}
    {V : ℝ≥0 → Ω → S → ℝ}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable (valueAtPair (discountedIntegrand V ζ) τ χ) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : Measurable[𝓕.predictable] (Function.uncurry H))
    {C : ℝ} (hC0 : 0 ≤ C) (hHb : ∀ t ω, |H t ω| ≤ C) :
    (∫ ω, H ((τ ω).untopD 0) ω * valueAtPair (discountedIntegrand V ζ) τ χ ω ∂P =
      ∫ ω, ∫ p : ℝ≥0 × S, H p.1 ω * discountedIntegrand V ζ p.1 ω p.2 ∂η ω ∂P) ∧
    Integrable (fun ω ↦ H ((τ ω).untopD 0) ω * valueAtPair (discountedIntegrand V ζ) τ χ ω) P ∧
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S,
      H p.1 ω * discountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := by
  let Up := predictableDiscountedIntegrand V ζ
  have hUp_pred : IsPredictableOnMarks 𝓕 Up :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  let W : ℝ≥0 → Ω → S → ℝ := fun t ω x => H t ω * Up t ω x
  have hHmarks : IsPredictableOnMarks 𝓕 (fun t ω (_x : S) => H t ω) :=
    hH.comp measurable_fst
  have hW_pred : IsPredictableOnMarks 𝓕 W := hHmarks.mul hUp_pred
  have hWint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) (η ω) := by
    have hgood := ae_tendsto_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
      (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hη hζ hfin hV hint hzero
    filter_upwards [hgood, hint] with ω hω hInt
    obtain ⟨hzeroPath, hUint, htend, hident⟩ := hω
    have hW_eq : ∀ p : ℝ≥0 × S, W p.1 ω p.2 =
        H p.1 ω * discountedIntegrand V ζ p.1 ω p.2 := by
      intro p
      simp only [W, Up]
      rw [predictableDiscountedIntegrand_eq_discountedIntegrand (𝓕 := 𝓕) (V := V) hV hInt p.1 p.2]
    have hmeasW : AEStronglyMeasurable (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) (η ω) :=
      (measurable_prodMk_of_isPredictableOnMarks hW_pred ω).aestronglyMeasurable
    refine Integrable.mono' (hUint.norm.const_mul C) hmeasW (Eventually.of_forall fun p => ?_)
    rw [hW_eq p, Real.norm_eq_abs, abs_mul]
    calc |H p.1 ω| * |discountedIntegrand V ζ p.1 ω p.2|
        ≤ C * |discountedIntegrand V ζ p.1 ω p.2| :=
          mul_le_mul_of_nonneg_right (hHb p.1 ω) (abs_nonneg _)
      _ = C * ‖discountedIntegrand V ζ p.1 ω p.2‖ := by rw [Real.norm_eq_abs]
  have hUp_fin := lintegral_norm_predictableDiscountedIntegrand_lt_top (P := P)
    h𝓕 hη hζ hV hint (hU.congr (by
      filter_upwards [hfin] with ω hω
      exact (Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hω) _).symm))
  have hUp_norm_pred : IsPredictableOnMarks 𝓕 (fun t ω x => ENNReal.ofReal ‖Up t ω x‖) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_id)).comp hUp_pred
  have hmeasInner : Measurable fun ω => ∫⁻ p : ℝ≥0 × S,
      ENNReal.ofReal ‖Up p.1 ω p.2‖ ∂η ω :=
    measurable_markedLIntegral (𝓕 := 𝓕) hη.isMarkedRandomMeasure hUp_norm_pred
  have hW_fin_le : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖W p.1 ω p.2‖ ∂η ω ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖Up p.1 ω p.2‖ ∂η ω ∂P := by
    calc ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖W p.1 ω p.2‖ ∂η ω ∂P
        ≤ ∫⁻ ω, ∫⁻ p : ℝ≥0 × S,
            ENNReal.ofReal C * ENNReal.ofReal ‖Up p.1 ω p.2‖ ∂η ω ∂P := by
          refine lintegral_mono fun ω => lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul hC0]
          apply ENNReal.ofReal_le_ofReal
          simp only [W]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hHb p.1 ω) (abs_nonneg _)
      _ = ∫⁻ ω, ENNReal.ofReal C * (∫⁻ p : ℝ≥0 × S,
            ENNReal.ofReal ‖Up p.1 ω p.2‖ ∂η ω) ∂P := by
          apply lintegral_congr
          intro ω
          have hmeasP : Measurable fun p : ℝ≥0 × S =>
              ENNReal.ofReal ‖Up p.1 ω p.2‖ :=
            ENNReal.measurable_ofReal.comp
              (continuous_norm.measurable.comp (measurable_prodMk_of_isPredictableOnMarks hUp_pred ω))
          exact lintegral_const_mul _ hmeasP
      _ = ENNReal.ofReal C * ∫⁻ ω, ∫⁻ p : ℝ≥0 × S,
            ENNReal.ofReal ‖Up p.1 ω p.2‖ ∂η ω ∂P := by
          exact lintegral_const_mul _ hmeasInner
  have hW_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖W p.1 ω p.2‖ ∂η ω ∂P < ∞ :=
    lt_of_le_of_lt hW_fin_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUp_fin)
  have hcomp_signed := integral_singlePointMeasure_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hη hW_pred hWint hW_fin
  have hLHS_ae : (fun ω ↦ ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) =ᵐ[P]
      fun ω ↦ H ((τ ω).untopD 0) ω * valueAtPair (discountedIntegrand V ζ) τ χ ω := by
    filter_upwards [hfin, hint] with ω hlt hInt
    have hsp : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
      unfold singlePointMeasure
      rw [ite_eq_right (ne_of_lt hlt)]
    have hW_meas : StronglyMeasurable fun p : ℝ≥0 × S => W p.1 ω p.2 :=
      (measurable_prodMk_of_isPredictableOnMarks hW_pred ω).stronglyMeasurable
    rw [hsp, integral_dirac' _ _ hW_meas]
    simp only [W, Up, valueAtPair]
    rw [predictableDiscountedIntegrand_eq_discountedIntegrand (𝓕 := 𝓕) (V := V) hV hInt
      ((τ ω).untopD 0) (χ ω)]
  have hRHS_ae : (fun ω ↦ ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) =ᵐ[P]
      fun ω ↦ ∫ p : ℝ≥0 × S, H p.1 ω * discountedIntegrand V ζ p.1 ω p.2 ∂η ω := by
    filter_upwards [hint] with ω hInt
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [W, Up]
    rw [predictableDiscountedIntegrand_eq_discountedIntegrand (𝓕 := 𝓕) (V := V) hV hInt p.1 p.2]
  have hLHS_eq := integral_congr_ae hLHS_ae
  have hRHS_eq := integral_congr_ae hRHS_ae
  refine ⟨?_, ?_, ?_⟩
  · calc
      ∫ ω, H ((τ ω).untopD 0) ω * valueAtPair (discountedIntegrand V ζ) τ χ ω ∂P
          = ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P := hLHS_eq.symm
      _ = ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) ∂P := hcomp_signed.2
      _ = ∫ ω, ∫ p : ℝ≥0 × S, H p.1 ω * discountedIntegrand V ζ p.1 ω p.2 ∂η ω ∂P := hRHS_eq
  · exact hcomp_signed.1.1.congr hLHS_ae
  · exact hcomp_signed.1.2.congr hRHS_ae

end BoundedCompensation

/-- A uniform limit of the cumulative integrals `∫_{(0, t]}` against the explicit time measure as
`t → ∞`. -/
private lemma nodeTendsto_integral_Ioc_nodePathMeasure {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    {η : Ω → Measure (ℝ≥0 × S)} {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω}
    (hηm : IsMarkedRandomMeasure η) (hpos : 0 < τ ω) (hfin : τ ω < ⊤)
    (hU : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω))
    {H : ℝ≥0 → ℝ} (hHm : Measurable H)
    (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |H s| ≤ C) :
    Tendsto (fun t : ℝ≥0 => ∫ᵛ s in Set.Ioc 0 t, H s ∂•
        nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω) atTop
      (𝓝 (∫ᵛ s, H s ∂• nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω)) := by
  classical
  let ν := nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω
  have hνfin : IsFiniteMeasure ν.variation := nodePathMeasure_finiteVariation hU
  obtain ⟨C, hC0, hC⟩ := hHb
  have h_expr_eq : (fun t : ℝ≥0 => ∫ᵛ s in Set.Ioc 0 t, H s ∂•
        nodePathMeasure (τ := τ) (χ := χ) (η := η) U ω) =
      (fun t : ℝ≥0 => ∫ᵛ s, (Set.Ioc 0 t).indicator H s ∂• ν) := by
    funext t
    exact (VectorMeasure.integral_indicator (μ := ν) measurableSet_Ioc).symm
  rw [h_expr_eq]
  have hν0 : ν {0} = 0 := nodePathMeasure_singleton_zero hηm hpos hfin hU
  have hvar0 : ν.variation {0} = 0 := by
    rw [VectorMeasure.variation_apply_singleton, hν0, enorm_zero]
  have hae : ∀ᵐ s ∂ν.variation, s ≠ 0 := by
    rw [ae_iff]
    have hset : {s : ℝ≥0 | ¬ s ≠ 0} = {0} := by ext s; simp
    rw [hset, hvar0]
  have h_meas : ∀ᶠ t in atTop,
      AEStronglyMeasurable ((Set.Ioc 0 t).indicator H) ν.variation :=
    Eventually.of_forall fun t => (hHm.indicator measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∃ C, ∀ᶠ t in atTop,
      ∀ᵐ s ∂ν.variation, ‖(Set.Ioc 0 t).indicator H s‖ ≤ C := by
    refine ⟨C, Eventually.of_forall fun t => Eventually.of_forall fun s => ?_⟩
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hs, Real.norm_eq_abs]
      exact hC s
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact hC0
  have h_lim : ∀ᵐ s ∂ν.variation,
      Tendsto (fun t : ℝ≥0 => (Set.Ioc 0 t).indicator H s) atTop (𝓝 (H s)) := by
    filter_upwards [hae] with s hs
    have hs0 : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨hs0, ht⟩)]
  exact VectorMeasure.tendsto_integral_filter_of_norm_le_const (μ := ν) (f := H)
    h_meas h_bound h_lim

/-! ### Maximal initial intervals and the pathwise product identity -/

section PathwiseIdentity

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J] [DecidableEq J]
  {S : J → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, Bornology (S j)] [∀ j, LocalizedSpace (S j)]
  {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → S j}
  {η : ∀ j, Ω → Measure (ℝ≥0 × S j)}
  {U : ∀ j, ℝ≥0 → Ω → S j → ℝ}

/-- For fixed `ω`, the set `nodeMaxCeilSet F n` is an initial interval in time; its supremum
`σ` gives the cutoff. -/
private lemma nodeMaxCeilSet_sigma {F : J → ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) :
    ∃ σ : WithTop ℝ≥0,
      (∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n ↔ (t : WithTop ℝ≥0) ≤ σ) ∧
      (σ < ⊤ → (σ.untopD 0, ω) ∈ nodeMaxCeilSet F n) ∧
      (σ = ⊤ → ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n) := by
  classical
  let Sset : Set ℝ≥0 := {t | (t, ω) ∈ nodeMaxCeilSet F n}
  let S' : Set (WithTop ℝ≥0) := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' Sset
  let σ : WithTop ℝ≥0 := sSup S'
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro ht
      exact le_sSup ⟨t, ht, rfl⟩
    · intro hle i q hq
      have hlt : ((q : ℝ≥0) : WithTop ℝ≥0) < σ :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hle
      obtain ⟨a, ha, hqa⟩ := lt_sSup_iff.mp hlt
      rcases ha with ⟨r, hr, rfl⟩
      exact hr i q (WithTop.coe_lt_coe.mp hqa)
  · intro htop i q hq
    have hlt : ((q : ℝ≥0) : WithTop ℝ≥0) < σ := by
      rw [← coe_untopD_of_lt_top htop]
      exact WithTop.coe_lt_coe.mpr hq
    obtain ⟨a, ha, hqa⟩ := lt_sSup_iff.mp hlt
    rcases ha with ⟨r, hr, rfl⟩
    exact hr i q (WithTop.coe_lt_coe.mp hqa)
  · intro htop t i q hq
    have hlt : ((q : ℝ≥0) : WithTop ℝ≥0) < σ := by
      rw [htop]
      exact WithTop.coe_lt_top (q : ℝ≥0)
    obtain ⟨a, ha, hqa⟩ := lt_sSup_iff.mp hlt
    rcases ha with ⟨r, hr, rfl⟩
    exact hr i q (WithTop.coe_lt_coe.mp hqa)

/-- The value of `nodeBoundedLeftLim` at a fixed sample point is measurable. -/
private lemma nodeMeasurable_nodeBoundedLeftLim_slice {m' : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m'} {F : J → ℝ≥0 → Ω → ℝ}
    (hF : ∀ j, StronglyAdapted 𝓕 (F j))
    (hL : ∀ j, IsStronglyPredictable 𝓕 (fun t ω => Function.leftLim (fun s => F j s ω) t))
    (n : ℕ) (j : J) (ω : Ω) :
    Measurable (fun t : ℝ≥0 => nodeBoundedLeftLim F n j t ω) :=
  measurable_apply_of_measurable_predictable (nodeMeasurable_nodeBoundedLeftLim hF hL n j) ω

/-- The bound for `nodeBoundedLeftLim` at a single sample point. -/
private lemma nodeAbs_nodeBoundedLeftLim_le_fixed {F : J → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hCad : ∀ j, IsCadlag (fun t => F j t ω)) (h0 : ∀ j, F j 0 ω = 0)
    (n : ℕ) (j : J) (t : ℝ≥0) :
    |nodeBoundedLeftLim F n j t ω| ≤ (n : ℝ) ^ (Fintype.card J - 1) := by
  let F' : J → ℝ≥0 → Ω → ℝ := fun j s _ => F j s ω
  have hF' : nodeBoundedLeftLim F' n j t ω = nodeBoundedLeftLim F n j t ω := rfl
  rw [← hF']
  exact nodeAbs_nodeBoundedLeftLim_le (F := F') (fun j _ => hCad j) (fun j _ => h0 j) n j t ω

/-- The pathwise product identity at a finite cutoff `σ`, written in terms of the explicit time
measure and the bounded process `nodeBoundedLeftLim`. -/
private lemma nodeProd_eq_phi_finite {F : J → ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) (σ : ℝ≥0)
    (hCad : ∀ j, IsCadlag (fun t => F j t ω))
    (hBV : ∀ j, BoundedVariationOn (fun t => F j t ω) Set.univ)
    (h0 : ∀ j, F j 0 ω = 0)
    (hno : ∀ i j, i ≠ j → ∀ t, pathJump (fun s => F i s ω) t ≠ 0 →
      pathJump (fun s => F j s ω) t = 0)
    (hFdef : ∀ j t, F j t ω = fundamentalProcess (τ j) (χ j) (η j) (U j) t ω)
    (hpos : ∀ j, 0 < τ j ω) (hfin : ∀ j, τ j ω < ⊤)
    (hηm : ∀ j, IsMarkedRandomMeasure (η j))
    (hUint : ∀ j, Integrable (fun p : ℝ≥0 × S j => U j p.1 ω p.2) (η j ω))
    (hUm : ∀ j, Measurable fun p : ℝ≥0 × S j => U j p.1 ω p.2)
    (hHm : ∀ j, Measurable fun t : ℝ≥0 => nodeBoundedLeftLim F n j t ω)
    (hCσ : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n ↔ t ≤ σ) :
    ∏ j, F j σ ω =
      ∑ j, (nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω) := by
  classical
  let G : J → ℝ≥0 → ℝ := fun j t => F j t ω
  let ν : J → VectorMeasure ℝ≥0 ℝ := fun j =>
    nodePathMeasure (τ := τ j) (χ := χ j) (η := η j) (U j) ω
  have hνfin : ∀ j, IsFiniteMeasure (ν j).variation := fun j =>
    nodePathMeasure_finiteVariation (hUint j)
  have hν0 : ∀ j, ν j {0} = 0 := fun j =>
    nodePathMeasure_singleton_zero (hηm j) (hpos j) (hfin j) (hUint j)
  have hνcum : ∀ j t, G j t = ν j (Set.Ioc 0 t) := by
    intro j t
    change F j t ω = ν j (Set.Ioc 0 t)
    rw [hFdef j t]
    exact (nodePathMeasure_apply_Ioc (hηm j) (hpos j) (hfin j) (hUint j) t).symm
  have hprod := finset_prod_eq_sum_setIntegral_leftLim (F := G) (Finset.univ) Finset.univ_nonempty
    hBV hCad h0 hno σ
  have hstep : ∀ j, ∫ᵛ s in Set.Ioc 0 σ,
        (∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s) ∂• (hBV j).vectorMeasure =
      ∫ᵛ s in Set.Ioc 0 σ, nodeBoundedLeftLim F n j s ω ∂• ν j := by
    intro j
    have hvec : (hBV j).vectorMeasure = ν j :=
      vectorMeasure_eq_of_eq_apply_Ioc_zero (ν := ν j) (hF := hνcum j)
        (hBV := hBV j) (hCad := hCad j) (hν0 := hν0 j)
    rw [hvec]
    exact VectorMeasure.setIntegral_congr_fun (s := Set.Ioc 0 σ) (f := fun s =>
        ∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s)
      (g := fun s => nodeBoundedLeftLim F n j s ω) (by
        intro s hs
        have hsσ : s ≤ σ := hs.2
        have hmem : (s, ω) ∈ nodeMaxCeilSet F n := (hCσ s).mpr hsσ
        change (∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s) =
          (nodeMaxCeilSet F n).indicator
            (fun p : ℝ≥0 × Ω =>
              ∏ i ∈ Finset.univ.erase j, Function.leftLim (fun r => F i r p.2) p.1) (s, ω)
        rw [Set.indicator_of_mem hmem])
  rw [Finset.sum_congr rfl (fun j _ => hstep j)] at hprod
  let C : ℝ := (n : ℝ) ^ (Fintype.card J - 1)
  have hC0 : 0 ≤ C := by positivity
  have hHb : ∀ j s, |nodeBoundedLeftLim F n j s ω| ≤ C := fun j s =>
    nodeAbs_nodeBoundedLeftLim_le_fixed hCad h0 n j s
  have hsum_eval : ∀ j, ∫ᵛ s in Set.Ioc 0 σ, nodeBoundedLeftLim F n j s ω ∂• ν j =
      nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω := by
    intro j
    let H : ℝ≥0 → ℝ := fun s => nodeBoundedLeftLim F n j s ω
    have hHm_j : Measurable H := hHm j
    have hHb_j : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s, |H s| ≤ C' := ⟨C, hC0, hHb j⟩
    have hIoc := nodeIntegral_Ioc_nodePathMeasure (τ := τ j) (χ := χ j) (η := η j)
      (U := U j) (ω := ω) (hUint j) (hUm j) hHm_j hHb_j σ
    have hrpos : 0 < (τ j ω).untopD 0 := by
      have h : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ j ω := hpos j
      rw [← coe_untopD_of_lt_top (hfin j)] at h
      exact WithTop.coe_lt_coe.mp h
    have hdirac : (if (τ j ω).untopD 0 ∈ Set.Ioc 0 σ then
          H ((τ j ω).untopD 0) * valueAtPair (U j) (τ j) (χ j) ω else 0) =
        H ((τ j ω).untopD 0) * valueAtPair (U j) (τ j) (χ j) ω := by
      by_cases hmem : (τ j ω).untopD 0 ∈ Set.Ioc 0 σ
      · simp [hmem]
      · have hgt : σ < (τ j ω).untopD 0 := by
          have hle : ¬ (τ j ω).untopD 0 ≤ σ := fun hle => hmem ⟨hrpos, hle⟩
          exact lt_of_not_ge hle
        have hnotC : ((τ j ω).untopD 0, ω) ∉ nodeMaxCeilSet F n :=
          fun h => not_lt_of_ge ((hCσ _).mp h) hgt
        have hHzero : H ((τ j ω).untopD 0) = 0 := by
          simp [H, nodeBoundedLeftLim, Set.indicator_of_notMem hnotC]
        simp [hmem, hHzero]
    have heta : ∫ p : ℝ≥0 × S j,
          (if p.1 ∈ Set.Ioc 0 σ then H p.1 else 0) * U j p.1 ω p.2 ∂η j ω =
        ∫ p : ℝ≥0 × S j, H p.1 * U j p.1 ω p.2 ∂η j ω := by
      have hae : ∀ᵐ p ∂η j ω, p.1 ≠ 0 := by
        rw [ae_iff]
        have hset : {p : ℝ≥0 × S j | ¬ p.1 ≠ 0} = ({0} ×ˢ (Set.univ : Set (S j))) := by
          ext p; simp
        rw [hset]
        exact (hηm j).measure_zero ω
      refine integral_congr_ae ?_
      filter_upwards [hae] with p hp0
      have hp0' : 0 < p.1 := lt_of_le_of_ne zero_le (Ne.symm hp0)
      by_cases hle : p.1 ≤ σ
      · simp [show p.1 ∈ Set.Ioc 0 σ from ⟨hp0', hle⟩]
      · have hgt : σ < p.1 := lt_of_not_ge hle
        have hnotC : (p.1, ω) ∉ nodeMaxCeilSet F n :=
          fun h => not_lt_of_ge ((hCσ p.1).mp h) hgt
        have hHzero : H p.1 = 0 := by
          simp [H, nodeBoundedLeftLim, Set.indicator_of_notMem hnotC]
        have hnot : p.1 ∉ Set.Ioc 0 σ := fun h => hle h.2
        simp [hnot, hHzero]
    rw [hIoc, hdirac, heta]
  rw [Finset.sum_congr rfl (fun j _ => hsum_eval j)] at hprod
  exact hprod

/-- The pathwise product identity in the case where the maximal bound holds at all times. -/
private lemma nodeProd_eq_phi_infty {F : J → ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω)
    (hCad : ∀ j, IsCadlag (fun t => F j t ω))
    (hBV : ∀ j, BoundedVariationOn (fun t => F j t ω) Set.univ)
    (h0 : ∀ j, F j 0 ω = 0)
    (hno : ∀ i j, i ≠ j → ∀ t, pathJump (fun s => F i s ω) t ≠ 0 →
      pathJump (fun s => F j s ω) t = 0)
    (hFdef : ∀ j t, F j t ω = fundamentalProcess (τ j) (χ j) (η j) (U j) t ω)
    (hpos : ∀ j, 0 < τ j ω) (hfin : ∀ j, τ j ω < ⊤)
    (hηm : ∀ j, IsMarkedRandomMeasure (η j))
    (hUint : ∀ j, Integrable (fun p : ℝ≥0 × S j => U j p.1 ω p.2) (η j ω))
    (hUm : ∀ j, Measurable fun p : ℝ≥0 × S j => U j p.1 ω p.2)
    (hHm : ∀ j, Measurable fun t : ℝ≥0 => nodeBoundedLeftLim F n j t ω)
    (hCtop : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n)
    {vlim : J → ℝ} (hTend : ∀ j, Tendsto (fun t => F j t ω) atTop (𝓝 (vlim j))) :
    ∏ j, vlim j =
      ∑ j, (nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω) := by
  classical
  let G : J → ℝ≥0 → ℝ := fun j t => F j t ω
  let ν : J → VectorMeasure ℝ≥0 ℝ := fun j =>
    nodePathMeasure (τ := τ j) (χ := χ j) (η := η j) (U j) ω
  have hνfin : ∀ j, IsFiniteMeasure (ν j).variation := fun j =>
    nodePathMeasure_finiteVariation (hUint j)
  have hν0 : ∀ j, ν j {0} = 0 := fun j =>
    nodePathMeasure_singleton_zero (hηm j) (hpos j) (hfin j) (hUint j)
  have hνcum : ∀ j t, G j t = ν j (Set.Ioc 0 t) := by
    intro j t
    change F j t ω = ν j (Set.Ioc 0 t)
    rw [hFdef j t]
    exact (nodePathMeasure_apply_Ioc (hηm j) (hpos j) (hfin j) (hUint j) t).symm
  have hprod : ∀ t : ℝ≥0, ∏ j, G j t =
      ∑ j, ∫ᵛ s in Set.Ioc 0 t, nodeBoundedLeftLim F n j s ω ∂• ν j := by
    intro t
    have hprod := finset_prod_eq_sum_setIntegral_leftLim (F := G) (Finset.univ)
      Finset.univ_nonempty hBV hCad h0 hno t
    have hstep : ∀ j, ∫ᵛ s in Set.Ioc 0 t,
        (∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s) ∂• (hBV j).vectorMeasure =
      ∫ᵛ s in Set.Ioc 0 t, nodeBoundedLeftLim F n j s ω ∂• ν j := by
      intro j
      have hvec : (hBV j).vectorMeasure = ν j :=
        vectorMeasure_eq_of_eq_apply_Ioc_zero (ν := ν j) (hF := hνcum j)
          (hBV := hBV j) (hCad := hCad j) (hν0 := hν0 j)
      rw [hvec]
      exact VectorMeasure.setIntegral_congr_fun (s := Set.Ioc 0 t) (f := fun s =>
          ∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s)
        (g := fun s => nodeBoundedLeftLim F n j s ω) (by
          intro s hs
          have hmem : (s, ω) ∈ nodeMaxCeilSet F n := hCtop s
          change (∏ i ∈ Finset.univ.erase j, Function.leftLim (G i) s) =
            (nodeMaxCeilSet F n).indicator
              (fun p : ℝ≥0 × Ω =>
                ∏ i ∈ Finset.univ.erase j, Function.leftLim (fun r => F i r p.2) p.1) (s, ω)
          rw [Set.indicator_of_mem hmem])
    rw [Finset.sum_congr rfl (fun j _ => hstep j)] at hprod
    exact hprod
  have hLHS_tend : Tendsto (fun t : ℝ≥0 => ∏ j, G j t) atTop (𝓝 (∏ j, vlim j)) := by
    have := tendsto_finsetProd (s := Finset.univ) (f := G) (a := vlim) (fun j _ => hTend j)
    simpa using this
  let C : ℝ := (n : ℝ) ^ (Fintype.card J - 1)
  have hC0 : 0 ≤ C := by positivity
  have hHb : ∀ j s, |nodeBoundedLeftLim F n j s ω| ≤ C := fun j s =>
    nodeAbs_nodeBoundedLeftLim_le_fixed hCad h0 n j s
  have hRHS_term : ∀ j, Tendsto (fun t : ℝ≥0 =>
        ∫ᵛ s in Set.Ioc 0 t, nodeBoundedLeftLim F n j s ω ∂• ν j) atTop
      (𝓝 (nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω)) := by
    intro j
    have h_Htend := nodeTendsto_integral_Ioc_nodePathMeasure (τ := τ j) (χ := χ j) (η := η j)
      (U := U j) (ω := ω) (hηm j) (hpos j) (hfin j) (hUint j) (hHm j)
      ⟨C, hC0, hHb j⟩
    have h_univ := nodeIntegral_univ_nodePathMeasure (τ := τ j) (χ := χ j) (η := η j)
      (U := U j) (ω := ω) (hUint j) (hUm j) (hHm j) ⟨C, hC0, hHb j⟩
    rwa [h_univ] at h_Htend
  have hRHS_tend : Tendsto (fun t : ℝ≥0 =>
        ∑ j, ∫ᵛ s in Set.Ioc 0 t, nodeBoundedLeftLim F n j s ω ∂• ν j) atTop
      (𝓝 (∑ j, (nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω))) :=
    tendsto_finsetSum Finset.univ (fun j _ => hRHS_term j)
  have hEq : (fun t : ℝ≥0 => ∏ j, G j t) = (fun t : ℝ≥0 =>
      ∑ j, ∫ᵛ s in Set.Ioc 0 t, nodeBoundedLeftLim F n j s ω ∂• ν j) := funext hprod
  rw [hEq] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

end PathwiseIdentity

/-! ### Hölder's inequality and the maximal process -/

section HolderAndMaximal

/-- Generalized Hölder's inequality for finite products of nonnegative functions with exponents
whose reciprocals sum to at most one, on a probability space. -/
private lemma nodeLintegral_prod_lt_top_of_holder {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [Fintype ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, (p i)⁻¹ ≤ 1)
    (hfin : ∀ i, ∫⁻ a, f i a ^ p i ∂μ < ∞) :
    ∫⁻ a, ∏ i, f i a ∂μ < ∞ := by
  classical
  let s : ℝ := ∑ i, (p i)⁻¹
  have hs1 : s ≤ 1 := hsum
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i).le
  by_cases heq : s = 1
  · have hHolder := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (s := Finset.univ)
      (f := fun i a => f i a ^ p i) (by intro i _; exact ((hf i).pow_const (p i)).aemeasurable)
      (p := fun i => (p i)⁻¹) (by simpa [s] using heq) (by intro i _; exact inv_nonneg.mpr (hp i).le)
    have hLHS_eq : (fun a => ∏ i, (f i a ^ p i) ^ (p i)⁻¹) = fun a => ∏ i, f i a := by
      funext a
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← ENNReal.rpow_mul]
      have hpi : p i ≠ 0 := ne_of_gt (hp i)
      rw [mul_inv_cancel₀ hpi, ENNReal.rpow_one]
    have hRHS_lt : ∏ i, (∫⁻ a, f i a ^ p i ∂μ) ^ (p i)⁻¹ < ∞ := by
      refine ENNReal.prod_lt_top fun i _ => ?_
      exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr (hp i).le) (ne_of_lt (hfin i))
    rw [hLHS_eq] at hHolder
    exact lt_of_le_of_lt hHolder hRHS_lt
  · have hs_lt : s < 1 := lt_of_le_of_ne hs1 heq
    have hq0 : 0 < 1 - s := sub_pos.mpr hs_lt
    let Q : Option ι → ℝ := fun o =>
      match o with
      | none => 1 - s
      | some i => (p i)⁻¹
    let F : Option ι → α → ℝ≥0∞ := fun o =>
      match o with
      | none => fun _ => 1
      | some i => fun a => f i a ^ p i
    have hQsum : ∑ o : Option ι, Q o = 1 := by
      rw [Fintype.sum_option]
      simp only [Q]
      change (1 - s) + s = 1
      ring
    have hQnn : ∀ o : Option ι, 0 ≤ Q o := by
      intro o
      cases o with
      | none => exact hq0.le
      | some i => exact inv_nonneg.mpr (hp i).le
    have hF_meas : ∀ o, Measurable (F o) := by
      intro o
      cases o with
      | none => exact measurable_const
      | some i => exact (hf i).pow_const (p i)
    have hHolder := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (s := Finset.univ)
      (f := F) (by intro o _; exact (hF_meas o).aemeasurable)
      (p := Q) (by simpa using hQsum) (by intro o _; exact hQnn o)
    have hLHS_eq : (fun a => ∏ o : Option ι, F o a ^ Q o) = fun a => ∏ i, f i a := by
      funext a
      rw [Fintype.prod_option]
      simp only [F, Q]
      have hone : (1 : ℝ≥0∞) ^ (1 - s) = 1 := ENNReal.one_rpow _
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← ENNReal.rpow_mul]
      have hpi : p i ≠ 0 := ne_of_gt (hp i)
      rw [mul_inv_cancel₀ hpi, ENNReal.rpow_one]
    have hRHS_lt : ∏ o : Option ι, (∫⁻ a, F o a ∂μ) ^ Q o < ∞ := by
      rw [Fintype.prod_option]
      refine ENNReal.mul_lt_top ?_ (ENNReal.prod_lt_top fun i _ => ?_)
      · simp only [F, Q]
        simp
      · simp only [F, Q]
        exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr (hp i).le) (ne_of_lt (hfin i))
    rw [hLHS_eq] at hHolder
    exact lt_of_le_of_lt hHolder hRHS_lt

/-- For a single pair satisfying Proposition 10.25 (ii), the supremum of the fundamental process
over rational times has finite `L^p` moment and dominates the path on a full-measure set. -/
private lemma nodeLintegral_iSup_rat_lt_top {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}
    {V : ℝ≥0 → Ω → S → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S => V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable (valueAtPair (discountedIntegrand V ζ) τ χ) P)
    {p : ℝ} (hp : 1 < p)
    (hmoment : ∫⁻ ω, ‖valueAtPair V τ χ ω‖ₑ ^ p ∂P < ∞) :
    let M := fun t ω => fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω
    let g := fun ω : Ω => ⨆ r : ℚ≥0, ‖M (r : ℝ≥0) ω‖ₑ
    Measurable g ∧
      ∫⁻ ω, g ω ^ p ∂P < ∞ ∧
      ∀ᵐ ω ∂P, (∀ t, ‖M t ω‖ₑ ≤ g ω) ∧ ‖valueAtPair V τ χ ω‖ₑ ≤ g ω := by
  classical
  let M : ℝ≥0 → Ω → ℝ := fun t ω => fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω
  let g : Ω → ℝ≥0∞ := fun ω => ⨆ r : ℚ≥0, ‖M (r : ℝ≥0) ω‖ₑ
  have hMart := martingale_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hη hζ hfin hV hint hzero hU
  obtain ⟨⟨hTint, hTmean⟩, hMmart, hUI, hcad, hLp⟩ := hMart
  have htend_ae := ae_tendsto_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hη hζ hfin hV hint hzero
  have hg_meas : Measurable g := by
    refine Measurable.iSup fun r : ℚ≥0 => ?_
    exact ((hMmart.stronglyMeasurable (r : ℝ≥0)).measurable.mono (𝓕.le _) le_rfl).enorm
  have hg_eq_ae : g =ᵐ[P] fun ω => ⨆ t : ℝ≥0, ‖M t ω‖ₑ := by
    filter_upwards [hcad] with ω hω
    apply le_antisymm
    · refine iSup_le fun r : ℚ≥0 => ?_
      exact le_iSup (fun t : ℝ≥0 => ‖M t ω‖ₑ) (r : ℝ≥0)
    · refine iSup_le fun t : ℝ≥0 => ?_
      exact enorm_le_iSup_nnrat_of_isCadlag hω t
  have hterm_eLpNorm_lt_top : eLpNorm (valueAtPair V τ χ) (ENNReal.ofReal p) P < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P)
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top hTint.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith)]
    exact ENNReal.rpow_lt_top_of_nonneg
      (one_div_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp))) (ne_of_lt hmoment)
  have hq_gt1 : 1 < p / (p - 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hpq : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by
    have hp0 : p ≠ 0 := ne_of_gt (by linarith)
    have hp1 : p - 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hp0, hp1]
    ring
  have hDoob := hLp p (p / (p - 1)) hp hq_gt1 hpq
  have hsup_lt_top : eLpNorm (fun ω => ⨆ t : ℝ≥0, ‖M t ω‖ₑ) (ENNReal.ofReal p) P < ∞ :=
    lt_of_le_of_lt hDoob (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hterm_eLpNorm_lt_top)
  have hg_eLpNorm_lt_top : eLpNorm g (ENNReal.ofReal p) P < ∞ := by
    rw [eLpNorm_congr_ae hg_eq_ae]
    exact hsup_lt_top
  have hg_lintegral_lt_top : ∫⁻ ω, g ω ^ p ∂P < ∞ := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P)
      (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp)).ne' ENNReal.ofReal_ne_top
      hg_meas.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal (le_of_lt (lt_trans zero_lt_one hp))] at heq
    rw [heq] at hg_eLpNorm_lt_top
    have hmul : ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P = ∫⁻ ω, g ω ^ p ∂P := by
      apply lintegral_congr
      intro ω
      simp only [enorm_eq_self]
    -- Note: `‖g ω‖ₑ = g ω`, so `heq` has `enorm` on `g`.
    have hlt : (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) < ∞ := by
      simpa [hmul] using hg_eLpNorm_lt_top
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr (lt_trans zero_lt_one hp))).mp hlt
  have hdom_ae : ∀ᵐ ω ∂P, (∀ t, ‖M t ω‖ₑ ≤ g ω) ∧ ‖valueAtPair V τ χ ω‖ₑ ≤ g ω := by
    filter_upwards [hcad, htend_ae] with ω hω hω_tend
    obtain ⟨_, _, htend, _⟩ := hω_tend
    refine ⟨fun t => enorm_le_iSup_nnrat_of_isCadlag hω t, ?_⟩
    have hcont : Tendsto (fun t : ℝ≥0 => ‖M t ω‖ₑ) atTop (𝓝 ‖valueAtPair V τ χ ω‖ₑ) := htend.enorm
    refine le_of_tendsto hcont (Eventually.of_forall fun t => ?_)
    exact enorm_le_iSup_nnrat_of_isCadlag hω t
  exact ⟨hg_meas, hg_lintegral_lt_top, hdom_ae⟩

end HolderAndMaximal

/-! ### The product compensator theorem -/

section ProductTheorem

/-- The fundamental process vanishes at time `0` when the pair time is strictly positive. -/
private lemma nodeFundamentalProcess_zero {Ω S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω} (hpos : 0 < τ ω) :
    fundamentalProcess τ χ η U 0 ω = 0 := by
  unfold fundamentalProcess markedIntegral
  have hnot : ω ∉ {ω' : Ω | τ ω' ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} := by
    simp only [Set.mem_ofPred_eq, not_le]
    exact hpos
  rw [Set.indicator_of_notMem hnot, zero_sub, neg_eq_zero]
  have hempty : Set.Ioc (0 : ℝ≥0) 0 ×ˢ (Set.univ : Set S) = (∅ : Set (ℝ≥0 × S)) := by
    rw [Set.Ioc_eq_empty_of_le (le_refl (0 : ℝ≥0)), Set.empty_prod]
  rw [hempty]
  simp

/-- The pathwise product identity in terms of the maximal cutoff `σ` (finite or infinite). -/
private lemma nodeProd_path_identity {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
    [DecidableEq J] {S : J → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, Bornology (S j)]
    [∀ j, LocalizedSpace (S j)] {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → S j}
    {η : ∀ j, Ω → Measure (ℝ≥0 × S j)} {U : ∀ j, ℝ≥0 → Ω → S j → ℝ}
    {F : J → ℝ≥0 → Ω → ℝ} {ω : Ω} (n : ℕ) (σ : WithTop ℝ≥0)
    {vlim : J → ℝ}
    (hCad : ∀ j, IsCadlag (fun t => F j t ω))
    (hBV : ∀ j, BoundedVariationOn (fun t => F j t ω) Set.univ)
    (h0 : ∀ j, F j 0 ω = 0)
    (hno : ∀ i j, i ≠ j → ∀ t, pathJump (fun s => F i s ω) t ≠ 0 →
      pathJump (fun s => F j s ω) t = 0)
    (hFdef : ∀ j t, F j t ω = fundamentalProcess (τ j) (χ j) (η j) (U j) t ω)
    (hpos : ∀ j, 0 < τ j ω) (hfin : ∀ j, τ j ω < ⊤)
    (hηm : ∀ j, IsMarkedRandomMeasure (η j))
    (hUint : ∀ j, Integrable (fun p : ℝ≥0 × S j => U j p.1 ω p.2) (η j ω))
    (hUm : ∀ j, Measurable fun p : ℝ≥0 × S j => U j p.1 ω p.2)
    (hHm : ∀ j, Measurable fun t : ℝ≥0 => nodeBoundedLeftLim F n j t ω)
    (hσ_iff : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n ↔ (t : WithTop ℝ≥0) ≤ σ)
    (hσ_top : σ = ⊤ → ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n)
    (hTend : ∀ j, Tendsto (fun t => F j t ω) atTop (𝓝 (vlim j))) :
    (∑ j, (nodeBoundedLeftLim F n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
        ∫ p : ℝ≥0 × S j, nodeBoundedLeftLim F n j p.1 ω * U j p.1 ω p.2 ∂η j ω)) =
      ∏ j, (if σ < ⊤ then F j (σ.untopD 0) ω else vlim j) := by
  classical
  let G : J → ℝ≥0 → ℝ := fun j t => F j t ω
  by_cases hσlt : σ < ⊤
  · let s : ℝ≥0 := σ.untopD 0
    have hσeq : (s : WithTop ℝ≥0) = σ := coe_untopD_of_lt_top hσlt
    have hCσ : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n ↔ t ≤ s := by
      intro t
      rw [hσ_iff t, ← hσeq]
      exact WithTop.coe_le_coe
    have hprod := nodeProd_eq_phi_finite (F := F) n ω s hCad hBV h0 hno hFdef
      hpos hfin hηm hUint hUm hHm hCσ
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [hσlt, s]
  · have hσtop : σ = ⊤ := top_unique (le_of_not_gt hσlt)
    have hCtop : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet F n := hσ_top hσtop
    have hprod := nodeProd_eq_phi_infty (F := F) n ω hCad hBV h0 hno hFdef
      hpos hfin hηm hUint hUm hHm hCtop (vlim := vlim) hTend
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [hσlt]

/-- For a good sample point, the maximal cutoff is eventually `⊤`. -/
private lemma nodeEventually_top_of_bounded {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {S : J → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, Bornology (S j)] [∀ j, LocalizedSpace (S j)]
    {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → S j} {η : ∀ j, Ω → Measure (ℝ≥0 × S j)}
    {U : ∀ j, ℝ≥0 → Ω → S j → ℝ} {M' : J → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (σ : ℕ → WithTop ℝ≥0)
    (hσ_iff : ∀ n (t : ℝ≥0), (t, ω) ∈ nodeMaxCeilSet M' n ↔ (t : WithTop ℝ≥0) ≤ σ n)
    (hpos : ∀ j, 0 < τ j ω) (hfin : ∀ j, τ j ω < ⊤)
    (hηm : ∀ j, IsMarkedRandomMeasure (η j))
    (hUint : ∀ j, Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω))
    (hMeq : ∀ j t, M' j t ω = fundamentalProcess (τ j) (χ j) (η j) (U j) t ω) :
    ∃ N : ℕ, ∀ n ≥ N, σ n = ⊤ := by
  classical
  let B : J → ℝ := fun j =>
    ((nodePathMeasure (τ := τ j) (χ := χ j) (η := η j) (U j) ω).variation Set.univ).toReal
  have hB_bound : ∀ j (t : ℝ≥0), |M' j t ω| ≤ B j := by
    intro j t
    let ν := nodePathMeasure (τ := τ j) (χ := χ j) (η := η j) (U j) ω
    have hfinν : IsFiniteMeasure ν.variation := nodePathMeasure_finiteVariation (hUint j)
    have hcum : M' j t ω = ν (Set.Ioc 0 t) := by
      rw [hMeq j t]
      exact (nodePathMeasure_apply_Ioc (hηm j) (hpos j) (hfin j) (hUint j) t).symm
    rw [hcum]
    have h1 : |ν (Set.Ioc 0 t)| = ‖ν (Set.Ioc 0 t)‖ := (Real.norm_eq_abs _).symm
    rw [h1]
    have hle1 : ‖ν (Set.Ioc 0 t)‖ ≤ ν.variation.real (Set.Ioc 0 t) :=
      VectorMeasure.norm_measure_le_variation (μ := ν) (E := Set.Ioc 0 t)
    have hle2 : ν.variation.real (Set.Ioc 0 t) ≤ ν.variation.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    calc ‖ν (Set.Ioc 0 t)‖ ≤ ν.variation.real (Set.Ioc 0 t) := hle1
      _ ≤ ν.variation.real Set.univ := hle2
      _ = B j := by rw [measureReal_def]
  let Bsum : ℝ := ∑ j, B j
  have hBsum_nonneg : 0 ≤ Bsum := Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  refine ⟨Nat.ceil Bsum, fun n hn => ?_⟩
  have hn_ge : Bsum ≤ (n : ℝ) := le_trans (Nat.le_ceil Bsum) (by exact_mod_cast hn)
  have hmem_all : ∀ t : ℝ≥0, (t, ω) ∈ nodeMaxCeilSet M' n := by
    intro t i q hq
    have hBle : B i ≤ Bsum :=
      Finset.single_le_sum (f := B) (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hlt : |M' i (q : ℝ≥0) ω| ≤ Bsum := (hB_bound i (q : ℝ≥0)).trans hBle
    exact hlt.trans hn_ge
  by_contra hnot
  have hlt : σ n < ⊤ := lt_top_iff_ne_top.mpr hnot
  let T : ℝ≥0 := (σ n).untopD 0 + 1
  have hle : (T : WithTop ℝ≥0) ≤ σ n := (hσ_iff n T).mp (hmem_all T)
  have hleR : T ≤ (σ n).untopD 0 := by
    have hle' : (T : WithTop ℝ≥0) ≤ (((σ n).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [coe_untopD_of_lt_top hlt]
      exact hle
    exact WithTop.coe_le_coe.mp hle'
  have hTgtR : (σ n).untopD 0 < T := lt_add_one _
  exact not_lt_of_ge hleR hTgtR

set_option maxHeartbeats 400000 in
-- This assembly combines several long local arguments and finishes the main theorem.
private theorem integral_prod_valueAtPair_eq_zero_of_noCommonJump {Ω J : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {τ : J → Ω → WithTop ℝ≥0} [Fintype J] [Nonempty J] {S : J → Type*}
    [∀ j, MeasurableSpace (S j)] [∀ j, Bornology (S j)] [∀ j, LocalizedSpace (S j)]
    (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → S j} {η ζ : ∀ j, Ω → Measure (ℝ≥0 × S j)}
    {V : ∀ j, ℝ≥0 → Ω → S j → ℝ} {p : J → ℝ}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (hV : ∀ j, IsPredictableOnMarks 𝓕 (V j))
    (hint : ∀ j, ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × S j ↦ V j q.1 ω q.2) (ζ j ω))
    (hzero : ∀ j, ∀ᵐ ω ∂P, terminalSurvival (ζ j) ω = 0 → ∫ q, V j q.1 ω q.2 ∂ζ j ω = 0)
    (hU : ∀ j, Integrable (valueAtPair (discountedIntegrand (V j) (ζ j)) (τ j) (χ j)) P)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, (p j)⁻¹ ≤ 1)
    (hmoment : ∀ j, ∫⁻ ω, ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ^ p j ∂P < ∞)
    (hjump : Pairwise fun i j ↦ ∀ᵐ ω ∂P, ∀ t,
      pathJump (fun s ↦ fundamentalProcess (τ i) (χ i) (η i)
        (discountedIntegrand (V i) (ζ i)) s ω) t ≠ 0 →
      pathJump (fun s ↦ fundamentalProcess (τ j) (χ j) (η j)
        (discountedIntegrand (V j) (ζ j)) s ω) t = 0) :
    Integrable (fun ω ↦ ∏ j, valueAtPair (V j) (τ j) (χ j) ω) P ∧
      ∫ ω, ∏ j, valueAtPair (V j) (τ j) (χ j) ω ∂P = 0 := by
  classical
  let U : ∀ j, ℝ≥0 → Ω → S j → ℝ := fun j => discountedIntegrand (V j) (ζ j)
  let M : ∀ j, ℝ≥0 → Ω → ℝ := fun j t ω =>
    fundamentalProcess (τ j) (χ j) (η j) (U j) t ω
  have hpos : ∀ j ω, 0 < τ j ω := fun j =>
    pos_of_singlePointMeasure_singleton_zero_eq_zero (fun ω => (hη j).source.measure_zero ω)
  -- The single-index case is Proposition 10.25 directly
  by_cases hcard : Fintype.card J = 1
  · obtain ⟨j0, hj0⟩ := Fintype.card_eq_one_iff.mp hcard
    have hprod_eq : (fun ω => ∏ j, valueAtPair (V j) (τ j) (χ j) ω) =
        fun ω => valueAtPair (V j0) (τ j0) (χ j0) ω := by
      funext ω
      have huniv : (Finset.univ : Finset J) = {j0} := by
        ext j; simp [hj0 j]
      show (Finset.univ.prod fun j => valueAtPair (V j) (τ j) (χ j) ω) = _
      rw [huniv, Finset.prod_singleton]
    have hsingle := (martingale_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
      (τ := τ j0) (χ := χ j0) (η := η j0) (ζ := ζ j0) (V := V j0)
      h𝓕 (hη j0) (hζ j0) (hfin j0) (hV j0) (hint j0) (hzero j0) (hU j0)).1
    rw [hprod_eq]
    exact hsingle
  -- From here on, `|J| ≥ 2` and every exponent exceeds `1`
  have hcard_ge2 : 2 ≤ Fintype.card J := by
    have hpos_card : 0 < Fintype.card J := Fintype.card_pos
    omega
  have hp1 : ∀ j, 1 < p j := by
    intro j
    by_contra hnot
    have hle : p j ≤ 1 := le_of_not_gt hnot
    have hge : 1 ≤ (p j)⁻¹ := (one_le_inv₀ (hp j)).2 hle
    obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    have hpos' : 0 < (p j')⁻¹ := inv_pos.mpr (hp j')
    have hpair_le : (p j)⁻¹ + (p j')⁻¹ ≤ ∑ i, (p i)⁻¹ := by
      have hsub : ({j, j'} : Finset J) ⊆ Finset.univ := Finset.subset_univ _
      calc (p j)⁻¹ + (p j')⁻¹ = ∑ i ∈ ({j, j'} : Finset J), (p i)⁻¹ := by
            rw [Finset.sum_pair hj'.symm]
        _ ≤ ∑ i ∈ Finset.univ, (p i)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => inv_nonneg.mpr (hp i).le)
        _ = ∑ i, (p i)⁻¹ := rfl
    linarith
  -- Almost-sure good paths
  have htend_ae : ∀ j, ∀ᵐ ω ∂P,
      (∀ t, survivalProcess (ζ j) t ω = 0 → markedIntegral (V j) (ζ j) t ω = 0) ∧
        Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω) ∧
          Tendsto (fun t => M j t ω) atTop (𝓝 (valueAtPair (V j) (τ j) (χ j) ω)) ∧
            valueAtPair (U j) (τ j) (χ j) ω -
                ∫ q : ℝ≥0 × S j, U j q.1 ω q.2 ∂η j ω =
              valueAtPair (V j) (τ j) (χ j) ω := by
    intro j
    exact ae_tendsto_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
      (τ := τ j) (χ := χ j) (η := η j) (ζ := ζ j) (V := V j)
      h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j)
  have hMart_all : ∀ j, Martingale (M j) 𝓕 P := fun j =>
    (martingale_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
      (τ := τ j) (χ := χ j) (η := η j) (ζ := ζ j) (V := V j)
      h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j) (hU j)).2.1
  have hcad_ae : ∀ j, ∀ᵐ ω ∂P, IsCadlag (fun t => M j t ω) := fun j =>
    (martingale_fundamentalProcess_of_lt_top (𝓕 := 𝓕) (P := P)
      (τ := τ j) (χ := χ j) (η := η j) (ζ := ζ j) (V := V j)
      h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j) (hU j)).2.2.2.1
  have hgood_jump : ∀ᵐ ω ∂P, ∀ i j : J, i ≠ j → ∀ t,
      pathJump (fun s => M i s ω) t ≠ 0 → pathJump (fun s => M j s ω) t = 0 := by
    have hpair : ∀ p : J × J, ∀ᵐ ω ∂P, p.1 ≠ p.2 → ∀ t,
        pathJump (fun s => M p.1 s ω) t ≠ 0 → pathJump (fun s => M p.2 s ω) t = 0 := by
      rintro ⟨i, j⟩
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using hjump hij
    filter_upwards [eventually_all.2 (fun p : J × J => hpair p)] with ω hω i j hij
    exact hω (i, j) hij
  let Good : Ω → Prop := fun ω =>
    (∀ j, τ j ω < ⊤) ∧
    (∀ j, IsCadlag (fun t => M j t ω)) ∧
    (∀ j, Tendsto (fun t => M j t ω) atTop (𝓝 (valueAtPair (V j) (τ j) (χ j) ω))) ∧
    (∀ j, Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω)) ∧
    (∀ j, Integrable (fun q : ℝ≥0 × S j => V j q.1 ω q.2) (ζ j ω)) ∧
    (∀ i j, i ≠ j → ∀ t, pathJump (fun s => M i s ω) t ≠ 0 →
      pathJump (fun s => M j s ω) t = 0)
  have hGood_ae : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [eventually_all.2 (fun j => hfin j),
      eventually_all.2 (fun j => hcad_ae j),
      eventually_all.2 (fun j => (htend_ae j).mono fun ω h => h.2.2.1),
      eventually_all.2 (fun j => (htend_ae j).mono fun ω h => h.2.1),
      eventually_all.2 (fun j => hint j),
      hgood_jump] with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  let N : Set Ω := {ω | ¬ Good ω}
  have hN : P N = 0 := ae_iff.mp hGood_ae
  have hNmeas : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] N := fun t => h𝓕.measurableSet_of_null t N hN
  -- Modify the processes on the null set to make them càdlàg everywhere
  let M' : ∀ j, ℝ≥0 → Ω → ℝ := fun j t ω => if ω ∈ N then 0 else M j t ω
  have hM'_adapted : ∀ j, StronglyAdapted 𝓕 (M' j) := by
    intro j t
    have hMeq : M' j t = (Nᶜ).indicator (M j t) := by
      funext ω
      by_cases hω : ω ∈ N <;> simp [M', hω]
    rw [hMeq]
    exact ((hMart_all j).stronglyAdapted t).indicator ((hNmeas t).compl)
  have hM'_cad : ∀ j ω, IsCadlag (fun t => M' j t ω) := by
    intro j ω
    by_cases hω : ω ∈ N
    · have hzero : (fun t => M' j t ω) = fun _ => (0 : ℝ) := by
        funext t; simp [M', hω]
      rw [hzero]
      exact IsCadlag.const
    · have hgood : Good ω := by simpa [N] using hω
      have hMeq : (fun t => M' j t ω) = fun t => M j t ω := by
        funext t; simp [M', hω]
      rw [hMeq]
      exact hgood.2.1 j
  have hM'_0 : ∀ j ω, M' j 0 ω = 0 := by
    intro j ω
    by_cases hω : ω ∈ N
    · simp [M', hω]
    · have hgood : Good ω := by simpa [N] using hω
      simp only [M', hω, ite_false]
      exact nodeFundamentalProcess_zero (hpos j ω)
  have hM'_left : ∀ j, IsStronglyPredictable 𝓕
      (fun t ω => Function.leftLim (fun s => M' j s ω) t) := fun j =>
    isStronglyPredictable_leftLim_of_adapted (hM'_adapted j).adapted (hM'_cad j)
  have hM'_eq_M : ∀ {ω : Ω}, ω ∉ N → ∀ j t, M' j t ω = M j t ω := by
    intro ω hω j t; simp [M', hω]
  have hM'_BV : ∀ (ω : Ω), ω ∉ N → ∀ j,
      BoundedVariationOn (fun t => M' j t ω) Set.univ := by
    intro ω hωN j
    have hgood : Good ω := by simpa [N] using hωN
    have hUintω : ∀ j, Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω) :=
      fun j => hgood.2.2.2.1 j
    let ν := nodePathMeasure (τ := τ j) (χ := χ j) (η := η j) (U j) ω
    have hcum : ∀ t, M j t ω = ν (Set.Ioc 0 t) := fun t =>
      (nodePathMeasure_apply_Ioc ((hη j).isMarkedRandomMeasure) (hpos j ω)
        (hgood.1 j) (hUintω j) t).symm
    have hBV_M : BoundedVariationOn (fun t => M j t ω) Set.univ := by
      have hfinν : IsFiniteMeasure ν.variation := nodePathMeasure_finiteVariation (hUintω j)
      rw [show (fun t => M j t ω) = fun t => ν (Set.Ioc 0 t) from funext hcum]
      exact boundedVariationOn_apply_Ioc_zero ν
    have hfun : (fun t => M' j t ω) = fun t => M j t ω := by
      funext t; simp [M', hωN]
    rwa [hfun]
  have hM'_jump : ∀ (ω : Ω), ω ∉ N → ∀ i j, i ≠ j → ∀ t,
      pathJump (fun s => M' i s ω) t ≠ 0 →
        pathJump (fun s => M' j s ω) t = 0 := by
    intro ω hωN i j hij t hne
    have hgood : Good ω := by simpa [N] using hωN
    have hfi : (fun s => M' i s ω) = fun s => M i s ω := by funext s; simp [M', hωN]
    have hfj : (fun s => M' j s ω) = fun s => M j s ω := by funext s; simp [M', hωN]
    rw [hfi] at hne
    rw [hfj]
    exact hgood.2.2.2.2.2 i j hij t hne
  -- The predictable bounded processes `H n j`
  let H : ℕ → J → ℝ≥0 → Ω → ℝ := fun n j t ω => nodeBoundedLeftLim M' n j t ω
  have hH_pred : ∀ n j, Measurable[𝓕.predictable] (Function.uncurry (H n j)) := fun n j =>
    nodeMeasurable_nodeBoundedLeftLim (𝓕 := 𝓕) hM'_adapted hM'_left n j
  have hH_bound : ∀ n j t ω, |H n j t ω| ≤ (n : ℝ) ^ (Fintype.card J - 1) := fun n j t ω =>
    nodeAbs_nodeBoundedLeftLim_le hM'_cad hM'_0 n j t ω
  have hH_slice : ∀ n j ω, Measurable (fun t : ℝ≥0 => H n j t ω) := fun n j ω =>
    nodeMeasurable_nodeBoundedLeftLim_slice (𝓕 := 𝓕) hM'_adapted hM'_left n j ω
  -- The compensation formula for each index
  let Phi : ℕ → Ω → ℝ := fun n ω =>
    ∑ j, (H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
      ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω)
  have hcomp_j : ∀ n j,
      (∫ ω, H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω ∂P =
        ∫ ω, ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω ∂P) ∧
      Integrable (fun ω => H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω) P ∧
      Integrable (fun ω => ∫ p : ℝ≥0 × S j,
        H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) P := by
    intro n j
    exact nodeCompensationFormula_bounded (𝓕 := 𝓕) (P := P) (τ := τ j) (χ := χ j)
      (η := η j) (ζ := ζ j) (V := V j) h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j)
      (hU j) (hH_pred n j) (by positivity) (fun t ω => hH_bound n j t ω)
  have hPhi_comp : ∀ n, ∫ ω, Phi n ω ∂P = 0 := by
    intro n
    have hAint : ∀ j, Integrable (fun ω =>
        H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω) P :=
      fun j => (hcomp_j n j).2.1
    have hBint : ∀ j, Integrable (fun ω =>
        ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) P :=
      fun j => (hcomp_j n j).2.2
    have hterm_int : ∀ j, Integrable (fun ω =>
        H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
          ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) P :=
      fun j => (hAint j).sub (hBint j)
    have hterm_zero : ∀ j, ∫ ω,
        (H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
          ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) ∂P = 0 := by
      intro j
      rw [integral_sub (hAint j) (hBint j), (hcomp_j n j).1, sub_self]
    calc
      ∫ ω, Phi n ω ∂P = ∫ ω, ∑ j,
          (H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
            ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) ∂P := rfl
      _ = ∑ j, ∫ ω,
          (H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
            ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) ∂P :=
            integral_finsetSum Finset.univ (fun j _ => hterm_int j)
      _ = ∑ j, (0 : ℝ) := Finset.sum_congr rfl (fun j _ => hterm_zero j)
      _ = 0 := Finset.sum_const_zero
  -- The maximal processes and their integrable product
  let g : J → Ω → ℝ≥0∞ := fun j ω => ⨆ r : ℚ≥0, ‖M j (r : ℝ≥0) ω‖ₑ
  have hg_data : ∀ j, Measurable (g j) ∧
      ∫⁻ ω, g j ω ^ p j ∂P < ∞ ∧
      ∀ᵐ ω ∂P, (∀ t, ‖M j t ω‖ₑ ≤ g j ω) ∧
        ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ≤ g j ω := by
    intro j
    exact nodeLintegral_iSup_rat_lt_top (𝓕 := 𝓕) (P := P) (τ := τ j) (χ := χ j)
      (η := η j) (ζ := ζ j) (V := V j) h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j)
      (hU j) (hp1 j) (hmoment j)
  have hg_meas : ∀ j, Measurable (g j) := fun j => (hg_data j).1
  have hg_moment : ∀ j, ∫⁻ ω, g j ω ^ p j ∂P < ∞ := fun j => (hg_data j).2.1
  have hg_dom : ∀ j, ∀ᵐ ω ∂P, (∀ t, ‖M j t ω‖ₑ ≤ g j ω) ∧
      ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ≤ g j ω := fun j => (hg_data j).2.2
  have hg_dom_all : ∀ᵐ ω ∂P, ∀ j, (∀ t, ‖M j t ω‖ₑ ≤ g j ω) ∧
      ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ≤ g j ω :=
    eventually_all.2 hg_dom
  let Gprod : Ω → ℝ≥0∞ := fun ω => ∏ j, g j ω
  have hGprod_meas : Measurable Gprod := Finset.measurable_fun_prod Finset.univ (fun j _ => hg_meas j)
  have hGprod_fin : ∫⁻ ω, Gprod ω ∂P < ∞ :=
    nodeLintegral_prod_lt_top_of_holder hg_meas hp hsum hg_moment
  have hGprod_lt_top : ∀ᵐ ω ∂P, Gprod ω < ⊤ :=
    ae_lt_top hGprod_meas (ne_of_lt hGprod_fin)
  have hGprod_int : Integrable (fun ω => (Gprod ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGprod_meas.aemeasurable (ne_of_lt hGprod_fin)
  -- The curvature (maximal cutoff) as a function of `n` and `ω`
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
    Classical.choose (nodeMaxCeilSet_sigma (F := M') n ω)
  have hσ_iff : ∀ n ω (t : ℝ≥0),
      (t, ω) ∈ nodeMaxCeilSet M' n ↔ (t : WithTop ℝ≥0) ≤ σ n ω := fun n ω t =>
    (Classical.choose_spec (nodeMaxCeilSet_sigma (F := M') n ω)).1 t
  have hσ_top : ∀ n ω, σ n ω = ⊤ → ∀ t : ℝ≥0,
      (t, ω) ∈ nodeMaxCeilSet M' n := fun n ω =>
    (Classical.choose_spec (nodeMaxCeilSet_sigma (F := M') n ω)).2.2
  -- Pathwise identity for `Phi n`
  have hPhi_path : ∀ n, ∀ᵐ ω ∂P,
      Phi n ω = ∏ j, (if h : σ n ω < ⊤ then M j ((σ n ω).untopD 0) ω
        else valueAtPair (V j) (τ j) (χ j) ω) := by
    intro n
    filter_upwards [hGood_ae] with ω hgood
    have hωN : ω ∉ N := by simpa [N] using hgood
    have hUintω : ∀ j, Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω) :=
      fun j => hgood.2.2.2.1 j
    have hintω : ∀ j, Integrable (fun q : ℝ≥0 × S j => V j q.1 ω q.2) (ζ j ω) :=
      fun j => hgood.2.2.2.2.1 j
    have hUmω : ∀ j, Measurable fun p : ℝ≥0 × S j => U j p.1 ω p.2 := by
      intro j
      have hpred : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand (V j) (ζ j)) :=
        isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ j) (η := η j) (hζ j) (hV j)
      have hmeas_pred : Measurable fun p : ℝ≥0 × S j => predictableDiscountedIntegrand (V j) (ζ j) p.1 ω p.2 :=
        measurable_prodMk_of_isPredictableOnMarks hpred ω
      have heq : (fun p : ℝ≥0 × S j => predictableDiscountedIntegrand (V j) (ζ j) p.1 ω p.2) =
          fun p => U j p.1 ω p.2 := by
        funext p
        exact predictableDiscountedIntegrand_eq_discountedIntegrand (𝓕 := 𝓕) (V := V j) (hV j)
          (hintω j) p.1 p.2
      rw [← heq]
      exact hmeas_pred
    have hTendω : ∀ j, Tendsto (fun t => M' j t ω) atTop
        (𝓝 (valueAtPair (V j) (τ j) (χ j) ω)) := by
      intro j
      have hMeq : (fun t => M' j t ω) = fun t => M j t ω := by
        funext t; simp [M', hωN]
      rw [hMeq]
      exact hgood.2.2.1 j
    have hprod := nodeProd_path_identity (F := M') n (σ n ω)
      (vlim := fun j => valueAtPair (V j) (τ j) (χ j) ω)
      (fun j => hM'_cad j ω) (hM'_BV ω hωN) (fun j => hM'_0 j ω) (hM'_jump ω hωN)
      (fun j t => by rw [hM'_eq_M hωN])
      (fun j => hpos j ω) (fun j => hgood.1 j) (fun j => (hη j).isMarkedRandomMeasure)
      hUintω hUmω (fun j => hH_slice n j ω)
      (hσ_iff n ω) (hσ_top n ω) hTendω
    have hPhi_eq : Phi n ω = ∏ j, (if h : σ n ω < ⊤ then M' j ((σ n ω).untopD 0) ω
        else valueAtPair (V j) (τ j) (χ j) ω) := by
      simpa [Phi, H] using hprod
    rw [hPhi_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hσlt
    · rw [hM'_eq_M hωN]
    · rfl
  -- Domination and eventual constancy of `Phi n ω`
  have hPhi_bound : ∀ n, ∀ᵐ ω ∂P, ‖Phi n ω‖ₑ ≤ Gprod ω := by
    intro n
    filter_upwards [hPhi_path n, hg_dom_all, hGprod_lt_top] with ω hpath hdom hGlt
    rw [hpath]
    have h1 : ‖∏ j, (if h : σ n ω < ⊤ then M j ((σ n ω).untopD 0) ω
          else valueAtPair (V j) (τ j) (χ j) ω)‖ₑ =
        ∏ j, ‖(if h : σ n ω < ⊤ then M j ((σ n ω).untopD 0) ω
          else valueAtPair (V j) (τ j) (χ j) ω)‖ₑ :=
      by simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rw [h1]
    refine Finset.prod_le_prod fun j _ => ?_
    split_ifs with hσlt
    · exact (hdom j).1 ((σ n ω).untopD 0)
    · exact (hdom j).2
  have hPhi_int : ∀ n, Integrable (Phi n) P := by
    intro n
    have hterm_aestrong : ∀ j,
        AEStronglyMeasurable (fun ω =>
          H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
            ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω) P :=
      fun j => ((hcomp_j n j).2.1.sub (hcomp_j n j).2.2).aestronglyMeasurable
    have hsum_aestrong : AEStronglyMeasurable (fun ω => ∑ j,
        (H n j ((τ j ω).untopD 0) ω * valueAtPair (U j) (τ j) (χ j) ω -
          ∫ p : ℝ≥0 × S j, H n j p.1 ω * U j p.1 ω p.2 ∂η j ω)) P :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ => hterm_aestrong j)
    have hPhi_aestrong : AEStronglyMeasurable (Phi n) P := by
      simpa [Phi] using hsum_aestrong
    refine Integrable.mono' hGprod_int hPhi_aestrong ?_
    filter_upwards [hPhi_bound n, hGprod_lt_top] with ω hbound hGlt
    have h3 : ‖Phi n ω‖ = ‖Phi n ω‖ₑ.toReal := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    rw [h3]
    exact ENNReal.toReal_mono (ne_of_lt hGlt) hbound
  -- Eventually `σ n ω = ⊤` for each good `ω`
  have hσ_eventually_top : ∀ᵐ ω ∂P, ∃ Nσ : ℕ, ∀ n ≥ Nσ, σ n ω = ⊤ := by
    filter_upwards [hGood_ae] with ω hgood
    have hωN : ω ∉ N := by simpa [N] using hgood
    have hUintω : ∀ j, Integrable (fun q : ℝ≥0 × S j => U j q.1 ω q.2) (η j ω) :=
      fun j => hgood.2.2.2.1 j
    exact nodeEventually_top_of_bounded (τ := τ) (χ := χ) (η := η) (U := U) (M' := M') (ω := ω)
      (σ := fun n => σ n ω) (fun n t => hσ_iff n ω t)
      (fun j => hpos j ω) (fun j => hgood.1 j) (fun j => (hη j).isMarkedRandomMeasure)
      hUintω (fun j t => by rw [hM'_eq_M hωN])
  have hPhi_tend : ∀ᵐ ω ∂P, Tendsto (fun n => Phi n ω) atTop
      (𝓝 (∏ j, valueAtPair (V j) (τ j) (χ j) ω)) := by
    filter_upwards [ae_all_iff.2 hPhi_path, hσ_eventually_top] with ω hpath hσev
    obtain ⟨Nσ, hNσ⟩ := hσev
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop Nσ] with n hn
    rw [hpath n]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hσtop : σ n ω = ⊤ := hNσ n hn
    simp [hσtop]
  -- Integrability of the target product
  have hProd_aestrong : AEStronglyMeasurable
      (fun ω => ∏ j, valueAtPair (V j) (τ j) (χ j) ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hPhi_int n).aestronglyMeasurable) hPhi_tend
  have hProd_bound : ∀ᵐ ω ∂P, ‖∏ j, valueAtPair (V j) (τ j) (χ j) ω‖ ≤ (Gprod ω).toReal := by
    filter_upwards [hg_dom_all, hGprod_lt_top] with ω hdom hGlt
    have h1 : ‖∏ j, valueAtPair (V j) (τ j) (χ j) ω‖ₑ = ∏ j, ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ :=
      by simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    have h2 : ‖∏ j, valueAtPair (V j) (τ j) (χ j) ω‖ₑ ≤ Gprod ω := by
      rw [h1]
      exact Finset.prod_le_prod fun j _ => (hdom j).2
    have h3 : ‖∏ j, valueAtPair (V j) (τ j) (χ j) ω‖ = ‖∏ j, valueAtPair (V j) (τ j) (χ j) ω‖ₑ.toReal := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    rw [h3]
    exact ENNReal.toReal_mono (ne_of_lt hGlt) h2
  have hProd_int : Integrable (fun ω => ∏ j, valueAtPair (V j) (τ j) (χ j) ω) P :=
    Integrable.mono' hGprod_int hProd_aestrong hProd_bound
  -- Dominated convergence gives the integral
  have hDCT : Tendsto (fun n => ∫ ω, Phi n ω ∂P) atTop
      (𝓝 (∫ ω, ∏ j, valueAtPair (V j) (τ j) (χ j) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (bound := fun ω => (Gprod ω).toReal)
      (F := fun n ω => Phi n ω)
      (f := fun ω => ∏ j, valueAtPair (V j) (τ j) (χ j) ω)
      (fun n => (hPhi_int n).aestronglyMeasurable) hGprod_int
      (fun n => by
        filter_upwards [hPhi_bound n, hGprod_lt_top] with ω hbound hGlt
        have h3 : ‖Phi n ω‖ = ‖Phi n ω‖ₑ.toReal := by
          rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
        rw [h3]
        exact ENNReal.toReal_mono (ne_of_lt hGlt) hbound)
      hPhi_tend
  have hIntegral_zero : ∫ ω, ∏ j, valueAtPair (V j) (τ j) (χ j) ω ∂P = 0 := by
    have hlim_zero : Tendsto (fun n => ∫ ω, Phi n ω ∂P) atTop (𝓝 0) := by
      simp only [hPhi_comp]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hDCT hlim_zero
  exact ⟨hProd_int, hIntegral_zero⟩

end ProductTheorem

end NodeHelpers

section Orthogonal

variable {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {τ : J → Ω → WithTop ℝ≥0}

/-- [kallenberg2021], Corollary 10.26: let `(τ j, χ j)` be adapted pairs in `(0, ∞) × S j`, `j ∈ J`,
where `J` is finite and not empty and the times are orthogonal, with compensators `η j` and
discounted compensators `ζ j`. Let `V j` be predictable, with (i) `ζ_j |V_j| < ∞` almost surely, and
`ζ_j V_j = 0` almost surely on `{Z_j (τ_j) = 0}`; (ii) `E |U_j (τ_j, χ_j)| < ∞` and
`E |V_j (τ_j, χ_j)| ^ p_j < ∞`, where `p_j > 0` and `∑ 1 / p_j ≤ 1`. Then the product of the
`V_j (τ_j, χ_j)` is integrable with mean `0`. For an empty `J` the product is `1`, and the
conclusion fails. -/
theorem integral_prod_valueAtPair_eq_zero [Fintype J] [Nonempty J] {S : J → Type*} [∀ j, MeasurableSpace (S j)]
    [∀ j, Bornology (S j)] [∀ j, LocalizedSpace (S j)] (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → S j}
    {η ζ : ∀ j, Ω → Measure (ℝ≥0 × S j)} {V : ∀ j, ℝ≥0 → Ω → S j → ℝ} {p : J → ℝ}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst) (hV : ∀ j, IsPredictableOnMarks 𝓕 (V j))
    (hint : ∀ j, ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × S j ↦ V j q.1 ω q.2) (ζ j ω))
    (hzero : ∀ j, ∀ᵐ ω ∂P, terminalSurvival (ζ j) ω = 0 → ∫ q, V j q.1 ω q.2 ∂ζ j ω = 0)
    (hU : ∀ j, Integrable (valueAtPair (discountedIntegrand (V j) (ζ j)) (τ j) (χ j)) P)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, (p j)⁻¹ ≤ 1)
    (hmoment : ∀ j, ∫⁻ ω, ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ^ p j ∂P < ∞) :
    Integrable (fun ω ↦ ∏ j, valueAtPair (V j) (τ j) (χ j) ω) P ∧
      ∫ ω, ∏ j, valueAtPair (V j) (τ j) (χ j) ω ∂P = 0 := by
  have hUint : ∀ j, ∀ᵐ ω ∂P,
      Integrable (fun q : ℝ≥0 × S j ↦ discountedIntegrand (V j) (ζ j) q.1 ω q.2) (η j ω) := fun j ↦
    (ae_tendsto_fundamentalProcess_of_lt_top h𝓕 (hη j) (hζ j) (hfin j) (hV j) (hint j) (hzero j)).mono
      fun _ h ↦ h.2.1
  refine integral_prod_valueAtPair_eq_zero_of_noCommonJump h𝓕 hη hζ hfin hV hint hzero hU hp hsum hmoment
    fun i j hij ↦ ?_
  refine ae_pathJump_fundamentalProcess_eq_zero_of_orthogonal h𝓕 (hη i) (hη j) (hfin i) (hfin j) ?_
    (horth.ae_disjoint_atoms hij) (hUint i) (hUint j)
  filter_upwards [horth.ae_ne hij, hfin i] with ω h1 h2 using h1 h2

end Orthogonal

end Kallenberg.Internal.Discounted
