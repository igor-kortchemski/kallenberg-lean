/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.DefinitionChecks
public import Kallenberg.Internal.Discounted.AdaptedPairs
public import Kallenberg.Internal.Discounted.Atoms
public import Kallenberg.Internal.Discounted.Existence
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.RandomMeasures
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Auxiliary results ([kallenberg2021], 10.24, examples)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Kallenberg.Internal.Discounted

section ConstExample

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

private lemma node_singlePointMeasure_const (c : ℝ≥0) (ω : Ω) :
    singlePointMeasure (fun _ : Ω => (c : WithTop ℝ≥0)) (fun _ : Ω => ()) ω =
      Measure.dirac (c, ()) := by
  unfold singlePointMeasure
  rw [ite_eq_right (ne_of_lt (WithTop.coe_lt_top c)), WithTop.untopD_coe]

private lemma node_markProcess_dirac_const {c : ℝ≥0} (hc : 0 < c)
    (t : ℝ≥0) (ω : Ω) :
    markProcess (fun _ : Ω => Measure.dirac ((c, ()) : ℝ≥0 × Unit)) Set.univ t ω =
      if c ≤ t then (1 : ℝ) else 0 := by
  classical
  unfold markProcess
  rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
  by_cases h : c ≤ t
  · have hmem : ((c, ()) : ℝ≥0 × Unit) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) := by
      exact ⟨⟨hc, h⟩, trivial⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left h]
    simp
  · have hmem : ((c, ()) : ℝ≥0 × Unit) ∉ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) := by
      intro hm
      exact h hm.1.2
    rw [Set.indicator_of_notMem hmem, ite_eq_right h]
    simp

private lemma node_leftSurvival_dirac_const {c : ℝ≥0} (ω : Ω) :
    leftSurvival (fun _ : Ω => Measure.dirac ((c, ()) : ℝ≥0 × Unit)) c ω = 1 := by
  unfold leftSurvival
  have hmem : ((c, ()) : ℝ≥0 × Unit) ∉ Set.Iio c ×ˢ (Set.univ : Set Unit) := by
    simp
  have hzero : Measure.dirac ((c, ()) : ℝ≥0 × Unit) (Set.Iio c ×ˢ (Set.univ : Set Unit)) = 0 := by
    rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem hmem _
  rw [hzero]
  simp

/-- Check of Theorem 10.24 for a constant time `c > 0` with one mark, for every filtration: the
compensator and the discounted compensator are both `δ_c`, and `Z_t = 1 {t < c}`. Here `Z_τ = 0`. -/
theorem isDiscountedCompensator_const (𝓕 : Filtration ℝ≥0 m) {c : ℝ≥0} (hc : 0 < c) :
    IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun _ : Ω ↦ (c : WithTop ℝ≥0)) fun _ ↦ ())
        (fun _ ↦ Measure.dirac (c, ())) ∧
      IsDiscountedCompensator 𝓕 P (fun _ : Ω ↦ (c : WithTop ℝ≥0)) (fun _ ↦ Measure.dirac (c, ()))
          (fun _ ↦ Measure.dirac (c, ())) ∧
        ∀ (t : ℝ≥0) (ω : Ω), survivalProcess (fun _ : Ω ↦ Measure.dirac (c, ())) t ω = if t < c then 1 else 0 := by
  classical
  let ξ : Ω → Measure (ℝ≥0 × Unit) :=
    singlePointMeasure (fun _ : Ω => (c : WithTop ℝ≥0)) (fun _ : Ω => ())
  let η : Ω → Measure (ℝ≥0 × Unit) := fun _ => Measure.dirac ((c, ()) : ℝ≥0 × Unit)
  have hξη : ξ = η := by
    funext ω
    exact node_singlePointMeasure_const c ω
  have hpos : ∀ ω, 0 < (fun _ : Ω => (c : WithTop ℝ≥0)) ω :=
    fun _ => WithTop.coe_lt_coe.mpr hc
  have hξm : IsMarkedRandomMeasure ξ :=
    isMarkedRandomMeasure_singlePointMeasure (τ := fun _ : Ω => (c : WithTop ℝ≥0))
      (χ := fun _ : Ω => ()) hpos (measurable_singlePointMeasure measurable_const measurable_const)
  have hηm : IsMarkedRandomMeasure η := hξη ▸ hξm
  have hmark_univ : markProcess ξ Set.univ = fun t _ =>
      (if c ≤ t then (1 : ℝ) else 0) := by
    funext t ω
    exact node_markProcess_dirac_const (Ω := Ω) hc t ω
  have hξ_pred : IsPredictableMeasure 𝓕 ξ := by
    intro B hB hb
    by_cases hmem : () ∈ B
    · have hBuniv : B = Set.univ := by
        ext x; cases x; simp [hmem]
      subst hBuniv
      have hmeas : Measurable fun t : ℝ≥0 => if c ≤ t then (1 : ℝ) else 0 := by
        have hset : MeasurableSet {t : ℝ≥0 | c ≤ t} := measurableSet_Ici
        exact Measurable.ite hset measurable_const measurable_const
      have hsp := isStronglyPredictable_of_measurable_time (𝓕 := 𝓕) hmeas
      rw [hmark_univ]
      exact hsp
    · have hBempty : B = ∅ := by
        ext x; cases x; simp [hmem]
      subst hBempty
      have hzero : markProcess ξ ∅ = fun _ _ => (0 : ℝ) := by
        funext t ω
        unfold markProcess
        simp
      have hmeas : Measurable fun _ : ℝ≥0 => (0 : ℝ) := measurable_const
      have hsp := isStronglyPredictable_of_measurable_time (𝓕 := 𝓕) hmeas
      rw [hzero]
      exact hsp
  have hξ_adapt : IsAdaptedMeasure 𝓕 ξ :=
    fun B hB hb => (hξ_pred B hB hb).stronglyAdapted.adapted
  have hξ_hint : IsLocallyIntegrableMeasure 𝓕 P ξ :=
    isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P)
      (τ := fun _ : Ω => (c : WithTop ℝ≥0)) (χ := fun _ : Ω => ())
  have hcomp : IsCompensatorMeasure 𝓕 P ξ η :=
    { source := hξm
      isMarkedRandomMeasure := hηm
      isCompensator := fun B hB hb => by
        have hinc : IsIncreasingProcess 𝓕 (markProcess ξ B) :=
          isIncreasingProcess_markProcess hξm hξ_adapt hB hb
        have hpred : IsStronglyPredictable 𝓕 (markProcess ξ B) := hξ_pred B hB hb
        have hself : IsCompensator 𝓕 P (markProcess ξ B) (markProcess ξ B) :=
          isCompensator_self hinc (hξ_hint B hB hb) hpred
        simpa [hξη] using hself }
  have hleft : ∀ ω, leftSurvival η c ω = 1 := fun ω => node_leftSurvival_dirac_const (Ω := Ω) ω
  have hdisc : IsDiscountedCompensator 𝓕 P (fun _ : Ω => (c : WithTop ℝ≥0)) η η :=
    { isMarkedRandomMeasure := hηm
      isPredictableMeasure := hξη ▸ hξ_pred
      measure_univ_le_one := Eventually.of_forall fun ω => by
        change Measure.dirac ((c, ()) : ℝ≥0 × Unit) Set.univ ≤ 1
        simp
      measure_gt_eq_zero := Eventually.of_forall fun ω => by
        change Measure.dirac ((c, ()) : ℝ≥0 × Unit) {p : ℝ≥0 × Unit | (c : WithTop ℝ≥0) < p.1} = 0
        have hmem : ((c, ()) : ℝ≥0 × Unit) ∉ {p : ℝ≥0 × Unit | (c : WithTop ℝ≥0) < p.1} := by
          intro hmem
          exact lt_irrefl (c : WithTop ℝ≥0) hmem
        rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]
      ae_eq := Eventually.of_forall fun ω => by
        change η ω = weightedMeasure (fun t _ (_ : Unit) =>
          (ENNReal.ofReal (leftSurvival η t ω))⁻¹) η ω
        have hηω : η ω = Measure.dirac ((c, ()) : ℝ≥0 × Unit) := rfl
        rw [hηω, weightedMeasure, dirac_withDensity]
        have hval : (ENNReal.ofReal (leftSurvival η c ω))⁻¹ = 1 := by
          rw [hleft ω]
          simp
        rw [hval, one_smul] }
  have hsurv : ∀ (t : ℝ≥0) (ω : Ω),
      survivalProcess η t ω = if t < c then 1 else 0 := by
    intro t ω
    unfold survivalProcess
    have hm : markProcess η Set.univ t ω = if c ≤ t then (1 : ℝ) else 0 := by
      show markProcess (fun _ : Ω => Measure.dirac ((c, ()) : ℝ≥0 × Unit)) Set.univ t ω = _
      exact node_markProcess_dirac_const (Ω := Ω) hc t ω
    rw [hm]
    by_cases h : t < c
    · have hnc : ¬ c ≤ t := not_le.mpr h
      rw [ite_eq_left h, ite_eq_right hnc]
      norm_num
    · have hc_le : c ≤ t := le_of_not_gt h
      rw [ite_eq_right h, ite_eq_left hc_le]
      norm_num
  refine ⟨?_, ?_, hsurv⟩
  · simpa [ξ, η] using hcomp
  · simpa [η] using hdisc

end ConstExample

section CounterexampleHelpers

/-- The probability measure on `Bool` giving mass `1 / 2` to each point. -/
noncomputable def twoPointMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- `twoPointMeasure` has total mass one. -/
lemma twoPointMeasure_univ : twoPointMeasure Set.univ = 1 := by
  have h1 : (Measure.dirac (true : Bool)) Set.univ = 1 := by simp
  have h2 : (Measure.dirac (false : Bool)) Set.univ = 1 := by simp
  change (2⁻¹ : ℝ≥0∞) * ((Measure.dirac (true : Bool)) Set.univ +
    (Measure.dirac (false : Bool)) Set.univ) = 1
  rw [h1, h2]
  have h12 : (2 : ℝ≥0∞) = 1 + 1 := by norm_num
  rw [h12, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- `twoPointMeasure` gives mass `1 / 2` to `true`. -/
lemma twoPointMeasure_singleton_true : twoPointMeasure {true} = 2⁻¹ := by
  have h1 : (Measure.dirac (true : Bool)) {true} = 1 := by simp
  have h2 : (Measure.dirac (false : Bool)) {true} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton true)]
    simp
  change (2⁻¹ : ℝ≥0∞) * ((Measure.dirac (true : Bool)) {true} +
    (Measure.dirac (false : Bool)) {true}) = 2⁻¹
  rw [h1, h2, add_zero, mul_one]

/-- `twoPointMeasure` gives mass `1 / 2` to `false`. -/
lemma twoPointMeasure_singleton_false : twoPointMeasure {false} = 2⁻¹ := by
  have h1 : (Measure.dirac (true : Bool)) {false} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton false)]
    simp
  have h2 : (Measure.dirac (false : Bool)) {false} = 1 := by simp
  change (2⁻¹ : ℝ≥0∞) * ((Measure.dirac (true : Bool)) {false} +
    (Measure.dirac (false : Bool)) {false}) = 2⁻¹
  rw [h1, h2, zero_add, mul_one]

/-- Only the empty set is null for `twoPointMeasure`. -/
lemma twoPointMeasure_eq_zero_iff (A : Set Bool) : twoPointMeasure A = 0 ↔ A = ∅ := by
  constructor
  · intro hA
    ext b
    cases b
    · constructor
      · intro hmem
        have hle : twoPointMeasure {false} ≤ twoPointMeasure A := measure_mono (by simpa using hmem)
        rw [twoPointMeasure_singleton_false, hA] at hle
        exact absurd hle (by simp)
      · intro hmem; simp at hmem
    · constructor
      · intro hmem
        have hle : twoPointMeasure {true} ≤ twoPointMeasure A := measure_mono (by simpa using hmem)
        rw [twoPointMeasure_singleton_true, hA] at hle
        exact absurd hle (by simp)
      · intro hmem; simp at hmem
  · rintro rfl
    simp

/-- The filtration on `Bool` which is trivial before time `1` and discrete from time `1` on. -/
noncomputable def twoPointFiltration : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) where
  seq t := if t < 1 then ⊥ else ⊤
  mono' := by
    intro s t hst
    dsimp
    by_cases hs : s < 1
    · by_cases ht : t < 1 <;> simp [hs, ht]
    · by_cases ht : t < 1
      · exfalso
        exact (not_le.mpr ht) (le_trans (le_of_not_gt hs) hst)
      · simp [hs, ht]
  le' := fun _ => le_top

/-- `twoPointFiltration` is right-continuous. -/
lemma isRightContinuous_twoPointFiltration :
    twoPointFiltration.IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  by_cases ht : t < 1
  · have hFt : twoPointFiltration t = (⊥ : MeasurableSpace Bool) := by
      dsimp [twoPointFiltration]
      rw [ite_eq_left ht]
    rw [hFt, Filtration.rightCont_eq]
    obtain ⟨s, hts, hs1⟩ := exists_between ht
    have hs : twoPointFiltration s = (⊥ : MeasurableSpace Bool) := by
      dsimp [twoPointFiltration]
      rw [ite_eq_left hs1]
    calc (⨅ j, ⨅ (_ : j > t), twoPointFiltration j) ≤ twoPointFiltration s :=
          iInf_le_of_le s (iInf_le_of_le hts le_rfl)
      _ = ⊥ := hs
  · have hFt : twoPointFiltration t = (⊤ : MeasurableSpace Bool) := by
      dsimp [twoPointFiltration]
      rw [ite_eq_right ht]
    rw [hFt]
    exact le_top

/-- `twoPointFiltration` is complete for `twoPointMeasure`. -/
lemma isCompleteFor_twoPointFiltration :
    twoPointFiltration.IsCompleteFor twoPointMeasure := by
  refine ⟨⟨fun s _ => trivial⟩, ?_⟩
  intro t A hA
  change MeasurableSet[(if t < 1 then (⊥ : MeasurableSpace Bool) else ⊤)] A
  by_cases ht : t < 1
  · rw [ite_eq_left ht]
    have hAeq : A = ∅ := (twoPointMeasure_eq_zero_iff A).mp hA
    rw [hAeq]
    exact @MeasurableSet.empty Bool (⊥ : MeasurableSpace Bool)
  · rw [ite_eq_right ht]
    exact trivial

private noncomputable def nodeCounterTau : Bool → WithTop ℝ≥0 :=
  fun b => if b then (1 : ℝ≥0) else (2 : ℝ≥0)

private noncomputable def nodeCounterXi : Bool → Measure (ℝ≥0 × Unit) :=
  singlePointMeasure nodeCounterTau fun _ => ()

private noncomputable def nodeCounterEta : Bool → Measure (ℝ≥0 × Unit) := fun b =>
  if b then (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ())
  else (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) + Measure.dirac ((2 : ℝ≥0), ())

private lemma nodeCounterXi_true : nodeCounterXi true = Measure.dirac ((1 : ℝ≥0), ()) := by
  change singlePointMeasure (fun _ : Bool => ((1 : ℝ≥0) : WithTop ℝ≥0)) (fun _ : Bool => ()) true =
    Measure.dirac ((1 : ℝ≥0), ())
  exact node_singlePointMeasure_const (Ω := Bool) (c := (1 : ℝ≥0)) true

private lemma nodeCounterXi_false : nodeCounterXi false = Measure.dirac ((2 : ℝ≥0), ()) := by
  change singlePointMeasure (fun _ : Bool => ((2 : ℝ≥0) : WithTop ℝ≥0)) (fun _ : Bool => ()) false =
    Measure.dirac ((2 : ℝ≥0), ())
  exact node_singlePointMeasure_const (Ω := Bool) (c := (2 : ℝ≥0)) false

private lemma nodeCounterEta_true :
    nodeCounterEta true = (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) := by
  simp [nodeCounterEta]

private lemma nodeCounterEta_false :
    nodeCounterEta false = (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) +
      Measure.dirac ((2 : ℝ≥0), ()) := by
  simp [nodeCounterEta]

private lemma nodeCounterXi_measure_zero (ω : Bool) :
    nodeCounterXi ω ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
  cases ω
  · rw [nodeCounterXi_false, Measure.dirac_apply']
    · simp [Set.indicator]
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
  · rw [nodeCounterXi_true, Measure.dirac_apply']
    · simp [Set.indicator]
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ

private lemma nodeCounterXi_marked : IsMarkedRandomMeasure nodeCounterXi :=
  { measurable := measurable_from_top
    measure_zero := nodeCounterXi_measure_zero
    isBoundedlyFinite := fun ω =>
      ⟨fun B _ => (measure_mono (Set.subset_univ B)).trans_lt
        ((singlePointMeasure_apply_le_one (τ := nodeCounterTau) (χ :=
            fun _ => ()) ω Set.univ).trans_lt
          ENNReal.one_lt_top)⟩ }

private lemma nodeCounterEta_univ_lt_top (ω : Bool) :
    nodeCounterEta ω Set.univ < ∞ := by
  cases ω
  · rw [nodeCounterEta_false, Measure.add_apply, Measure.smul_apply]
    rw [ENNReal.add_lt_top]
    constructor
    · rw [smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    · simp
  · rw [nodeCounterEta_true, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (by simp)

private lemma nodeCounterEta_measure_zero (ω : Bool) :
    nodeCounterEta ω ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
  cases ω
  · rw [nodeCounterEta_false, Measure.add_apply, Measure.smul_apply]
    have h1 : Measure.dirac ((1 : ℝ≥0), ()) ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
      rw [Measure.dirac_apply']
      · simp [Set.indicator]
      · exact (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
    have h2 : Measure.dirac ((2 : ℝ≥0), ()) ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
      rw [Measure.dirac_apply']
      · simp [Set.indicator]
      · exact (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
    rw [h1, h2, smul_zero, add_zero]
  · rw [nodeCounterEta_true, Measure.smul_apply]
    have h1 : Measure.dirac ((1 : ℝ≥0), ()) ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
      rw [Measure.dirac_apply']
      · simp [Set.indicator]
      · exact (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
    rw [h1, smul_zero]

private lemma nodeCounterEta_marked : IsMarkedRandomMeasure nodeCounterEta :=
  { measurable := measurable_from_top
    measure_zero := nodeCounterEta_measure_zero
    isBoundedlyFinite := fun ω =>
      ⟨fun B _ => (measure_mono (Set.subset_univ B)).trans_lt (nodeCounterEta_univ_lt_top ω)⟩ }

/-- The mass of `(0, t]` under the Dirac measure at a positive time `c`. -/
lemma dirac_prodMk_unit_Ioc_prod_univ {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    Measure.dirac ((c, ()) : ℝ≥0 × Unit) (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) =
      if c ≤ t then (1 : ℝ≥0∞) else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
  by_cases h : c ≤ t
  · have hmem : ((c, ()) : ℝ≥0 × Unit) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) :=
      ⟨⟨hc, h⟩, trivial⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left h]
    simp
  · have hmem : ((c, ()) : ℝ≥0 × Unit) ∉ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) := by
      intro hm; exact h hm.1.2
    rw [Set.indicator_of_notMem hmem, ite_eq_right h]

private lemma nodeCounterXi_markProcess_univ (t : ℝ≥0) (ω : Bool) :
    markProcess nodeCounterXi Set.univ t ω =
      if nodeCounterTau ω ≤ t then (1 : ℝ) else 0 := by
  cases ω
  · unfold markProcess
    rw [nodeCounterXi_false, dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 2)]
    change (if (2 : ℝ≥0) ≤ t then (1 : ℝ≥0∞) else 0).toReal =
      if ((2 : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0
    simp only [WithTop.coe_le_coe]
    by_cases h : (2 : ℝ≥0) ≤ t <;> simp [h]
  · unfold markProcess
    rw [nodeCounterXi_true, dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 1)]
    change (if (1 : ℝ≥0) ≤ t then (1 : ℝ≥0∞) else 0).toReal =
      if ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0
    simp only [WithTop.coe_le_coe]
    by_cases h : (1 : ℝ≥0) ≤ t <;> simp [h]

private lemma nodeCounterXi_adapted :
    IsAdaptedMeasure twoPointFiltration nodeCounterXi := by
  intro B hB hb
  by_cases hmem : () ∈ B
  · have hBuniv : B = Set.univ := by
      ext x; cases x; simp [hmem]
    subst hBuniv
    intro t
    by_cases ht : t < 1
    · have hzero : markProcess nodeCounterXi Set.univ t = fun _ : Bool => (0 : ℝ) := by
        funext ω
        cases ω
        · rw [nodeCounterXi_markProcess_univ]
          have h : ¬ nodeCounterTau false ≤ t := by
            rw [show nodeCounterTau false = ((2 : ℝ≥0) : WithTop ℝ≥0) from rfl,
              WithTop.coe_le_coe]
            exact not_le.mpr (lt_of_lt_of_le ht (by norm_num : (1 : ℝ≥0) ≤ 2))
          rw [ite_eq_right h]
        · rw [nodeCounterXi_markProcess_univ]
          have h : ¬ nodeCounterTau true ≤ t := by
            rw [show nodeCounterTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl,
              WithTop.coe_le_coe]
            exact not_le.mpr ht
          rw [ite_eq_right h]
      rw [hzero]
      exact measurable_const
    · have htop : twoPointFiltration t = (⊤ : MeasurableSpace Bool) := by
        dsimp [twoPointFiltration]
        rw [ite_eq_right ht]
      rw [htop]
      exact measurable_from_top
  · have hBempty : B = ∅ := by
      ext x; cases x; simp [hmem]
    subst hBempty
    intro t
    have hzero : markProcess nodeCounterXi ∅ t = fun _ : Bool => (0 : ℝ) := by
      funext ω; unfold markProcess; simp
    rw [hzero]
    exact measurable_const

private lemma nodeCounterEta_markProcess_univ (t : ℝ≥0) (ω : Bool) :
    markProcess nodeCounterEta Set.univ t ω =
      (1 / 2 : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) +
        (if (2 : ℝ≥0) ≤ t ∧ ω = false then (1 : ℝ) else 0) := by
  classical
  cases ω
  · -- false
    unfold markProcess
    rw [nodeCounterEta_false]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 1),
      dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 2)]
    by_cases h1 : (1 : ℝ≥0) ≤ t <;> by_cases h2 : (2 : ℝ≥0) ≤ t
    · simp [h1, h2]
      rw [ENNReal.toReal_add]
      · norm_num
      all_goals simp
    · simp [h1, h2]
    · exfalso
      exact h1 (le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) h2)
    · simp [h1, h2]
  · -- true
    unfold markProcess
    rw [nodeCounterEta_true]
    rw [Measure.smul_apply, smul_eq_mul,
      dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 1)]
    by_cases h1 : (1 : ℝ≥0) ≤ t
    · simp [h1]
    · simp [h1]

/-- A function measurable for the predictable σ-field of `twoPointFiltration` does not depend on the
sample point at time `1`. -/
lemma predictable_twoPointFiltration_apply_one {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {f : ℝ≥0 × Bool → E}
    (hf : Measurable[twoPointFiltration.predictable] f) :
    f ((1 : ℝ≥0), true) = f ((1 : ℝ≥0), false) := by
  let m' : MeasurableSpace (ℝ≥0 × Bool) :=
    { MeasurableSet' := fun S => (((1 : ℝ≥0), true) ∈ S ↔ ((1 : ℝ≥0), false) ∈ S)
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro S hS
        simp only [Set.mem_compl_iff]
        exact not_congr hS
      measurableSet_iUnion := by
        intro S hS
        simp only [Set.mem_iUnion]
        exact exists_congr fun i => hS i }
  have hle : twoPointFiltration.predictable ≤ m' := by
    rw [Filtration.predictable]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · change ((1 : ℝ≥0), true) ∈ (({⊥} : Set ℝ≥0) ×ˢ A) ↔
        ((1 : ℝ≥0), false) ∈ (({⊥} : Set ℝ≥0) ×ˢ A)
      simp
    · change ((1 : ℝ≥0), true) ∈ (Set.Ioi i ×ˢ A) ↔
        ((1 : ℝ≥0), false) ∈ (Set.Ioi i ×ˢ A)
      by_cases hi : i < 1
      · have hFi : twoPointFiltration i = (⊥ : MeasurableSpace Bool) := by
          dsimp [twoPointFiltration]; rw [ite_eq_left hi]
        have hA' : MeasurableSet[⊥] A := by
          rw [← hFi]
          exact hA
        rw [MeasurableSpace.measurableSet_bot_iff] at hA'
        rcases hA' with hAempty | hAuniv
        · simp [hAempty]
        · simp [hi, hAuniv]
      · simp [not_lt.mpr (le_of_not_gt hi)]
  let S : Set (ℝ≥0 × Bool) := f ⁻¹' ({f ((1 : ℝ≥0), true)} : Set E)
  have hS : MeasurableSet[twoPointFiltration.predictable] S :=
    hf (measurableSet_singleton _)
  have hSm : MeasurableSet[m'] S := hle S hS
  change (((1 : ℝ≥0), true) ∈ S ↔ ((1 : ℝ≥0), false) ∈ S) at hSm
  have hmem : ((1 : ℝ≥0), true) ∈ S := rfl
  have hmem' : ((1 : ℝ≥0), false) ∈ S := hSm.mp hmem
  exact hmem'.symm

private lemma node_exists_inv_nat_succ_lt {d : ℝ≥0} (hd : 0 < d) :
    ∃ n : ℕ, (1 : ℝ≥0) / (n + 1) < d := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ)⁻¹)
  have hNm1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_lt : (1 : ℝ) / (d : ℝ) < (N : ℝ) + 1 := by
    rw [one_div]
    exact lt_trans hN (by linarith)
  have hreal : (1 : ℝ) / ((N : ℝ) + 1) < (d : ℝ) := (one_div_lt hdR hNm1).mp hinv_lt
  refine ⟨N, ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  exact hreal

private lemma node_isStronglyPredictable_add' {X Y : ℝ≥0 → Bool → ℝ}
    (hX : IsStronglyPredictable twoPointFiltration X)
    (hY : IsStronglyPredictable twoPointFiltration Y) :
    IsStronglyPredictable twoPointFiltration (fun t ω => X t ω + Y t ω) := by
  change StronglyMeasurable[twoPointFiltration.predictable]
    (fun p : ℝ≥0 × Bool => X p.1 p.2 + Y p.1 p.2)
  exact hX.add hY

private lemma nodeCounter_predictable_eta_univ :
    IsStronglyPredictable twoPointFiltration (markProcess nodeCounterEta Set.univ) := by
  have hpred_false : MeasurableSet[twoPointFiltration.predictable]
      (Set.Ici (2 : ℝ≥0) ×ˢ ({false} : Set Bool)) := by
    have hset : Set.Ici (2 : ℝ≥0) ×ˢ ({false} : Set Bool) =
        ⋂ n : ℕ, Set.Ioi (2 - (1 : ℝ≥0) / (n + 1)) ×ˢ ({false} : Set Bool) := by
      ext p
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioi]
      constructor
      · rintro ⟨hp1, hp2⟩ n
        have hpos : (0 : ℝ≥0) < (1 : ℝ≥0) / (n + 1) := by positivity
        have hlt : 2 - (1 : ℝ≥0) / (n + 1) < 2 := tsub_lt_self (by norm_num) hpos
        exact ⟨lt_of_lt_of_le hlt hp1, hp2⟩
      · intro h
        have h0 := h 0
        refine ⟨?_, h0.2⟩
        by_contra hlt
        have hp1 : p.1 < 2 := lt_of_not_ge hlt
        have hd : 0 < 2 - p.1 := tsub_pos_of_lt hp1
        obtain ⟨n, hn⟩ := node_exists_inv_nat_succ_lt hd
        have hd2 : (1 : ℝ≥0) / (n + 1) ≤ 2 := le_trans (le_of_lt hn) tsub_le_self
        have hle : p.1 ≤ 2 - (1 : ℝ≥0) / (n + 1) := by
          rw [le_tsub_iff_right hd2]
          refine le_of_lt ?_
          calc p.1 + (1 : ℝ≥0) / (n + 1)
              = (1 : ℝ≥0) / (n + 1) + p.1 := add_comm _ _
            _ < (2 - p.1) + p.1 := add_lt_add_left hn p.1
            _ = 2 := by rw [add_comm (2 - p.1), add_tsub_cancel_of_le (le_of_lt hp1)]
        exact (not_lt_of_ge hle) (h n).1
    rw [hset]
    refine MeasurableSet.iInter fun n => ?_
    have hge1 : (1 : ℝ≥0) ≤ 2 - (1 : ℝ≥0) / (n + 1) := by
      have hle : (1 : ℝ≥0) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.le_add_left 1 n
      have hd2 : (1 : ℝ≥0) / (n + 1) ≤ 2 := le_trans hle (by norm_num)
      rw [le_tsub_iff_right hd2]
      calc (1 : ℝ≥0) + (1 : ℝ≥0) / (n + 1) ≤ 1 + 1 := add_le_add_right hle 1
        _ = 2 := by norm_num
    have htop : twoPointFiltration (2 - (1 : ℝ≥0) / (n + 1)) =
        (⊤ : MeasurableSpace Bool) := by
      dsimp [twoPointFiltration]
      rw [ite_eq_right (not_lt.mpr hge1)]
    have hA : MeasurableSet[twoPointFiltration (2 - (1 : ℝ≥0) / (n + 1))]
        ({false} : Set Bool) := by
      rw [htop]
      trivial
    exact measurableSet_predictable_Ioi_prod (𝓕 := twoPointFiltration) hA
  have hsp2 : IsStronglyPredictable twoPointFiltration
      (fun t ω => if (2 : ℝ≥0) ≤ t ∧ ω = false then (1 : ℝ) else 0) := by
    have hmeas : Measurable[twoPointFiltration.predictable]
        (fun q : ℝ≥0 × Bool => if q ∈ (Set.Ici (2 : ℝ≥0) ×ˢ ({false} : Set Bool)) then (1 : ℝ) else 0) :=
      Measurable.ite hpred_false measurable_const measurable_const
    have hsp := hmeas.stronglyMeasurable
    have hfun : (fun (t : ℝ≥0) (ω : Bool) =>
          if (2 : ℝ≥0) ≤ t ∧ ω = false then (1 : ℝ) else 0) =
        fun (t : ℝ≥0) (ω : Bool) =>
          if (t, ω) ∈ (Set.Ici (2 : ℝ≥0) ×ˢ ({false} : Set Bool)) then (1 : ℝ) else 0 := by
      funext t ω
      simp
    rw [hfun]
    show StronglyMeasurable[twoPointFiltration.predictable]
      (fun q : ℝ≥0 × Bool =>
        if q ∈ (Set.Ici (2 : ℝ≥0) ×ˢ ({false} : Set Bool)) then (1 : ℝ) else 0)
    exact hsp
  have hmeas1 : Measurable fun t : ℝ≥0 =>
      (1 / 2 : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) :=
    measurable_const.mul (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hsp1 : IsStronglyPredictable twoPointFiltration
      (fun t _ => (1 / 2 : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0)) :=
    isStronglyPredictable_of_measurable_time hmeas1
  have hsum := node_isStronglyPredictable_add' hsp1 hsp2
  have heq : markProcess nodeCounterEta Set.univ =
      fun t ω => (1 / 2 : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) +
        (if (2 : ℝ≥0) ≤ t ∧ ω = false then (1 : ℝ) else 0) := by
    funext t ω
    exact nodeCounterEta_markProcess_univ t ω
  rw [heq]
  exact hsum

private lemma nodeCounterEta_predictable :
    IsPredictableMeasure twoPointFiltration nodeCounterEta := by
  intro B hB hb
  by_cases hmem : () ∈ B
  · have hBuniv : B = Set.univ := by
      ext x; cases x; simp [hmem]
    subst hBuniv
    exact nodeCounter_predictable_eta_univ
  · have hBempty : B = ∅ := by
      ext x; cases x; simp [hmem]
    subst hBempty
    have hzero : markProcess nodeCounterEta ∅ = fun _ _ => (0 : ℝ) := by
      funext t ω; unfold markProcess; simp
    rw [hzero]
    have hmeas : Measurable fun _ : ℝ≥0 => (0 : ℝ) := measurable_const
    exact isStronglyPredictable_of_measurable_time hmeas

private lemma nodeCounter_markedLIntegral_xi_true (V : ℝ≥0 → Bool → Unit → ℝ≥0∞) :
    markedLIntegral V nodeCounterXi true = V 1 true () := by
  unfold markedLIntegral
  rw [nodeCounterXi_true, lintegral_dirac]

private lemma nodeCounter_markedLIntegral_xi_false (V : ℝ≥0 → Bool → Unit → ℝ≥0∞) :
    markedLIntegral V nodeCounterXi false = V 2 false () := by
  unfold markedLIntegral
  rw [nodeCounterXi_false, lintegral_dirac]

private lemma nodeCounter_markedLIntegral_eta_true (V : ℝ≥0 → Bool → Unit → ℝ≥0∞) :
    markedLIntegral V nodeCounterEta true = 2⁻¹ * V 1 true () := by
  unfold markedLIntegral
  rw [nodeCounterEta_true, lintegral_smul_measure, lintegral_dirac]
  simp [smul_eq_mul]

private lemma nodeCounter_markedLIntegral_eta_false (V : ℝ≥0 → Bool → Unit → ℝ≥0∞) :
    markedLIntegral V nodeCounterEta false = 2⁻¹ * V 1 false () + V 2 false () := by
  unfold markedLIntegral
  rw [nodeCounterEta_false, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  simp [smul_eq_mul]

/-- The integral against `twoPointMeasure` is the mean of the two values. -/
lemma lintegral_twoPointMeasure (f : Bool → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂twoPointMeasure = 2⁻¹ * f true + 2⁻¹ * f false := by
  change ∫⁻ ω, f ω ∂((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) = _
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  simp [smul_eq_mul, mul_add]

private lemma nodeCounter_ENNReal_arith (a b : ℝ≥0∞) :
    (2⁻¹ : ℝ≥0∞) * a + (2⁻¹ : ℝ≥0∞) * b =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a) + (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a + b) := by
  rw [mul_add]
  have htwo : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have h : (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a) + (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a) = (2⁻¹ : ℝ≥0∞) * a := by
    rw [← add_mul, htwo, one_mul]
  rw [← add_assoc, h]

private lemma nodeCounter_isCompensatorMeasure :
    IsCompensatorMeasure twoPointFiltration twoPointMeasure nodeCounterXi nodeCounterEta := by
  haveI nodeC10DiscExP : IsProbabilityMeasure twoPointMeasure := ⟨twoPointMeasure_univ⟩
  haveI nodeC10DiscExRightCont : twoPointFiltration.IsRightContinuous := isRightContinuous_twoPointFiltration
  have hξm := nodeCounterXi_marked
  have hadapted := nodeCounterXi_adapted
  have hint : IsLocallyIntegrableMeasure twoPointFiltration twoPointMeasure nodeCounterXi :=
    isLocallyIntegrableMeasure_singlePointMeasure
  have hηm := nodeCounterEta_marked
  have hηpred := nodeCounterEta_predictable
  refine (isCompensatorMeasure_iff_lintegral_eq (𝓕 := twoPointFiltration) (P := twoPointMeasure)
    (ξ := nodeCounterXi) (η := nodeCounterEta) isCompleteFor_twoPointFiltration hξm hadapted hint
    hηm hηpred).mpr ?_
  intro V hV
  have hpair : V ((1 : ℝ≥0)) true () = V ((1 : ℝ≥0)) false () := by
    let f : ℝ≥0 × Bool → ℝ≥0∞ := fun q => V q.1 q.2 ()
    have hf : Measurable[twoPointFiltration.predictable] f := by
      have hmap : Measurable[twoPointFiltration.predictable,
          (twoPointFiltration.predictable).prod (inferInstance : MeasurableSpace Unit)]
          (fun q : ℝ≥0 × Bool => (q, ())) :=
        measurable_id.prodMk measurable_const
      exact hV.comp hmap
    exact predictable_twoPointFiltration_apply_one hf
  rw [lintegral_twoPointMeasure (fun ω => markedLIntegral V nodeCounterXi ω),
    lintegral_twoPointMeasure (fun ω => markedLIntegral V nodeCounterEta ω),
    nodeCounter_markedLIntegral_xi_true, nodeCounter_markedLIntegral_xi_false,
    nodeCounter_markedLIntegral_eta_true, nodeCounter_markedLIntegral_eta_false]
  rw [hpair]
  exact nodeCounter_ENNReal_arith (V 1 false ()) (V 2 false ())

private lemma nodeCounter_ae_at_true {Q : Bool → Prop}
    (h : ∀ᵐ ω ∂twoPointMeasure, Q ω) : Q true := by
  rw [ae_iff] at h
  by_contra hQ
  have hsub : ({true} : Set Bool) ⊆ {ω | ¬ Q ω} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    exact hQ
  have hle : twoPointMeasure {true} ≤ twoPointMeasure {ω | ¬ Q ω} := measure_mono hsub
  rw [twoPointMeasure_singleton_true, h] at hle
  exact (not_le_of_gt (by simp : (0 : ℝ≥0∞) < 2⁻¹)) hle

end CounterexampleHelpers

/-- [kallenberg2021], Theorem 10.24, literal reading of formula (5) with `μ` replaced by `ζ`, where
the denominator is `ζ ([r, ∞) × S)`: a counterexample. Let `τ` be uniform on `{1, 2}`, with one
mark. Where `τ = 1` the compensator is `δ_1 / 2`, but no measure `ζ` on `(0, 1]` satisfies this
formula, whether predictable or not. -/
theorem exists_not_literal_discounted_compensator :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›)
      (τ : Ω → WithTop ℝ≥0) (η : Ω → Measure (ℝ≥0 × Unit)), 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        P {ω | τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)} = 2⁻¹ ∧ P {ω | τ ω = ((2 : ℝ≥0) : WithTop ℝ≥0)} = 2⁻¹ ∧
          IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
            (∀ᵐ ω ∂P, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0) → η ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
              ∀ ζ : Ω → Measure (ℝ≥0 × Unit), (∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0) →
                ¬ ∀ᵐ ω ∂P, η ω = weightedMeasure (fun r ω _ ↦ (ζ ω (Set.Ici r ×ˢ Set.univ))⁻¹) ζ ω := by
  refine ⟨Bool, (⊤ : MeasurableSpace Bool), twoPointMeasure, ⟨twoPointMeasure_univ⟩, twoPointFiltration,
    nodeCounterTau, nodeCounterEta, isRightContinuous_twoPointFiltration, isCompleteFor_twoPointFiltration,
    ?_, ?_, nodeCounter_isCompensatorMeasure, ?_, ?_⟩
  · have hset : {ω : Bool | nodeCounterTau ω = ((1 : ℝ≥0) : WithTop ℝ≥0)} = {true} := by
      ext b
      cases b <;> simp [nodeCounterTau]
    rw [hset, twoPointMeasure_singleton_true]
  · have hset : {ω : Bool | nodeCounterTau ω = ((2 : ℝ≥0) : WithTop ℝ≥0)} = {false} := by
      ext b
      cases b <;> simp [nodeCounterTau]
    rw [hset, twoPointMeasure_singleton_false]
  · refine Eventually.of_forall fun ω hω => ?_
    cases ω
    · simp [nodeCounterTau] at hω
    · exact nodeCounterEta_true
  · intro ζ hsupp hlit
    have hsupp_true : ζ true {p : ℝ≥0 × Unit | ((1 : ℝ≥0) : WithTop ℝ≥0) < p.1} = 0 := by
      have h := nodeCounter_ae_at_true
        (Q := fun ω => ζ ω {p : ℝ≥0 × Unit | nodeCounterTau ω < p.1} = 0) hsupp
      simpa [nodeCounterTau] using h
    have hlit_true : nodeCounterEta true =
        weightedMeasure (fun r ω _ => (ζ ω (Set.Ici r ×ˢ Set.univ))⁻¹) ζ true := by
      have h := nodeCounter_ae_at_true
        (Q := fun ω => nodeCounterEta ω =
          weightedMeasure (fun r ω' _ => (ζ ω' (Set.Ici r ×ˢ Set.univ))⁻¹) ζ ω) hlit
      simpa using h
    let g : ℝ≥0 → Bool → Unit → ℝ≥0∞ := fun r ω _ => (ζ ω (Set.Ici r ×ˢ Set.univ))⁻¹
    let s : Set (ℝ≥0 × Unit) := (({1} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit))
    have hsm : MeasurableSet s := by
      dsimp [s]
      exact (measurableSet_singleton (1 : ℝ≥0)).prod MeasurableSet.univ
    let a : ℝ≥0∞ := ζ true (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit))
    have ha : a = ζ true s := by
      have hdisj : Disjoint (({1} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit))
          (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) := by
        rw [Set.disjoint_prod]
        simp
      have hunion : Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit) =
          (({1} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) ∪
            (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) := by
        rw [← Set.union_prod]
        congr 1
        ext x
        simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · intro hx
          rcases le_iff_lt_or_eq.mp hx with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl heq.symm
        · rintro (heq | hlt)
          · rw [heq]
          · exact le_of_lt hlt
      have hzero : ζ true (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) = 0 := by
        have hsub : (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) ⊆
            {p : ℝ≥0 × Unit | ((1 : ℝ≥0) : WithTop ℝ≥0) < p.1} := by
          intro p hp
          exact WithTop.coe_lt_coe.mpr hp.1
        exact measure_mono_null hsub hsupp_true
      calc a = ζ true (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) := rfl
        _ = ζ true ((({1} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) ∪
              (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit))) := by rw [hunion]
        _ = ζ true (({1} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) +
              ζ true (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) :=
            measure_union hdisj (measurableSet_Ioi.prod MeasurableSet.univ)
        _ = ζ true s + 0 := by rw [hzero]
        _ = ζ true s := add_zero _
    have hRHS : weightedMeasure g ζ true s = a⁻¹ * a := by
      unfold weightedMeasure
      rw [withDensity_apply _ hsm]
      have hcongr : ∀ p ∈ s, g p.1 true p.2 = a⁻¹ := by
        intro p hp
        have hp1 : p.1 = (1 : ℝ≥0) := by
          have := hp.1
          simpa [s] using this
        simp [g, a, hp1]
      rw [setLIntegral_congr_fun hsm hcongr, setLIntegral_const, ← ha]
    have hs : ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ())) s = 2⁻¹ := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hmem : ((1 : ℝ≥0), ()) ∈ s := by simp [s]
      rw [Measure.dirac_apply_of_mem hmem]
      simp
    have hwm : weightedMeasure g ζ true = (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) := by
      calc weightedMeasure g ζ true = nodeCounterEta true := hlit_true.symm
        _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) := nodeCounterEta_true
    have hEq : a⁻¹ * a = 2⁻¹ := by
      calc a⁻¹ * a = weightedMeasure g ζ true s := hRHS.symm
        _ = ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ())) s := by rw [hwm]
        _ = 2⁻¹ := hs
    have hne : a⁻¹ * a ≠ (2⁻¹ : ℝ≥0∞) := by
      have hhalf : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
      by_cases h0 : a = 0
      · rw [h0]
        simpa using hhalf.symm
      by_cases htop : a = ∞
      · rw [htop]
        simpa using hhalf.symm
      rw [ENNReal.inv_mul_cancel h0 htop]
      intro h
      have h2 : (2 : ℝ≥0∞) = 1 := ENNReal.inv_eq_one.mp h.symm
      norm_num at h2
    exact hne hEq

section ExponentialHelpers

private lemma node_expMeasure_one_eq_withDensity :
    expMeasure 1 = volume.withDensity (fun y : ℝ =>
      if 0 ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) := by
  unfold expMeasure gammaMeasure
  congr 1
  funext y
  rw [gammaPDF_eq]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy, ite_eq_left hy]
    have hval : (1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * y ^ ((1 : ℝ) - 1) * Real.exp (-(1 * y)) =
        Real.exp (-y) := by
      rw [Real.Gamma_one]
      simp
    rw [hval]
  · rw [ite_eq_right hy, ite_eq_right hy]
    simp

private lemma node_expMeasure_singleton_eq_zero (r : ℝ) : expMeasure 1 {r} = 0 := by
  rw [node_expMeasure_one_eq_withDensity, withDensity_apply _ (measurableSet_singleton r)]
  simp

private lemma node_expMeasure_Iic_eq (t : ℝ) :
    expMeasure 1 (Set.Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-t) else 0) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← ofReal_cdf (expMeasure 1) t, cdf_expMeasure_eq one_pos t]
  norm_num

private lemma node_expMeasure_Ioi_eq {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcompl : expMeasure 1 (Set.Ioi t) = 1 - expMeasure 1 (Set.Iic t) := by
    have h := measure_compl (μ := expMeasure 1) (s := Set.Iic t) measurableSet_Iic
      (measure_ne_top (expMeasure 1) _)
    have hset : (Set.Iic t)ᶜ = Set.Ioi t := by
      ext x
      simp
    rwa [hset, measure_univ] at h
  rw [hcompl, node_expMeasure_Iic_eq t, ite_eq_left ht]
  have hq : 0 ≤ 1 - Real.exp (-t) := by
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsub := ENNReal.ofReal_sub (p := (1 : ℝ)) hq
  have hone : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  rw [hone] at hsub
  have hval : (1 : ℝ) - (1 - Real.exp (-t)) = Real.exp (-t) := by ring
  rw [hval] at hsub
  exact hsub.symm

private lemma node_expMeasure_hazard_integral {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ y in Set.Ioc (0 : ℝ) x, (expMeasure 1 (Set.Ioi y))⁻¹ ∂(expMeasure 1) =
      ENNReal.ofReal x := by
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) x) := measurableSet_Ioc
  have hcongr : ∀ y ∈ Set.Ioc (0 : ℝ) x,
      (expMeasure 1 (Set.Ioi y))⁻¹ = ENNReal.ofReal (Real.exp y) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    rw [node_expMeasure_Ioi_eq (le_of_lt hy0),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos (-y))]
    congr 1
    rw [Real.exp_neg, inv_inv]
  rw [setLIntegral_congr_fun hmeas hcongr]
  rw [node_expMeasure_one_eq_withDensity]
  have hdens_meas : Measurable fun y : ℝ =>
      (if 0 ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp continuous_neg).measurable
  have hexp_meas : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp y) :=
    ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hdens_meas hexp_meas hmeas]
  have hcongr2 : ∀ y ∈ Set.Ioc (0 : ℝ) x,
      (if 0 ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) *
        ENNReal.ofReal (Real.exp y) = 1 := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy.1
    rw [ite_eq_left hy0, ← ENNReal.ofReal_mul (Real.exp_pos (-y)).le]
    have hval : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hval]
    simp
  change ∫⁻ y in Set.Ioc (0 : ℝ) x,
      (if 0 ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) *
        ENNReal.ofReal (Real.exp y) ∂volume = ENNReal.ofReal x
  rw [setLIntegral_congr_fun hmeas hcongr2, setLIntegral_one, Real.volume_Ioc]
  simp

private lemma node_expMeasure_Ioc_eq {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Set.Ioc (0 : ℝ) x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  haveI nodeC10DiscExExpProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hdiff : Set.Ioi (0 : ℝ) \ Set.Ioi x = Set.Ioc 0 x := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, hnot⟩
      exact ⟨h0, le_of_not_gt hnot⟩
    · rintro ⟨h0, hle⟩
      exact ⟨h0, not_lt.mpr hle⟩
  rw [← hdiff]
  have hms : MeasurableSet (Set.Ioi (x : ℝ)) := measurableSet_Ioi
  rw [measure_sdiff (Set.Ioi_subset_Ioi hx) hms.nullMeasurableSet (measure_ne_top _ _),
    node_expMeasure_Ioi_eq le_rfl, node_expMeasure_Ioi_eq hx]
  rw [show (-(0 : ℝ)) = 0 by norm_num, Real.exp_zero, ENNReal.ofReal_one]
  exact (by simpa using (ENNReal.ofReal_sub (p := (1 : ℝ))
    (by positivity : 0 ≤ Real.exp (-x))).symm)

end ExponentialHelpers

section ExponentialLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}

private lemma node_law_T_Ici (hT : Measurable T)
    (hlaw : P.map (fun ω => (T ω : ℝ)) = expMeasure 1)
    (hτ_eq : ∀ ω, τ ω = (T ω : WithTop ℝ≥0)) (r : ℝ≥0) :
    (P.map (fun ω => (τ ω, ())) (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)) =
      expMeasure 1 (Set.Ioi (r : ℝ))) := by
  have hτm : Measurable τ := by
    rw [show τ = fun ω => (T ω : WithTop ℝ≥0) from funext hτ_eq]
    exact hT.withTop_coe
  have hg : Measurable (fun ω : Ω => (τ ω, ())) := hτm.prodMk measurable_const
  have hA : MeasurableSet (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  rw [Measure.map_apply hg hA]
  have hpre : (fun ω : Ω => (τ ω, ())) ⁻¹' (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)) =
      (fun ω : Ω => (T ω : ℝ)) ⁻¹' Set.Ici (r : ℝ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, hτ_eq]
    constructor
    · intro h
      exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h)
    · intro h
      exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp h)
  rw [hpre, ← Measure.map_apply hT.coe_nnreal_real measurableSet_Ici, hlaw]
  have hunion : Set.Ici (r : ℝ) = ({(r : ℝ)} : Set ℝ) ∪ Set.Ioi (r : ℝ) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl heq.symm
    · rintro (heq | hlt)
      · exact le_of_eq heq.symm
      · exact le_of_lt hlt
  have hdisj : Disjoint ({(r : ℝ)} : Set ℝ) (Set.Ioi (r : ℝ)) := by
    rw [Set.disjoint_singleton_left]
    exact not_lt.mpr le_rfl
  rw [hunion, measure_union hdisj measurableSet_Ioi,
    node_expMeasure_singleton_eq_zero (r : ℝ), zero_add]

private lemma node_law_T_Ioc (hT : Measurable T)
    (hlaw : P.map (fun ω => (T ω : ℝ)) = expMeasure 1)
    (hpos : ∀ ω, 0 < T ω) (hτ_eq : ∀ ω, τ ω = (T ω : WithTop ℝ≥0))
    (ω : Ω) (t : ℝ≥0) :
    (P.map (fun ω => (τ ω, ()))
        (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit)) =
      ENNReal.ofReal (1 - Real.exp (-(min t (T ω) : ℝ)))) := by
  have hτm : Measurable τ := by
    rw [show τ = fun ω => (T ω : WithTop ℝ≥0) from funext hτ_eq]
    exact hT.withTop_coe
  have hg : Measurable (fun ω : Ω => (τ ω, ())) := hτm.prodMk measurable_const
  have hmin : min (t : WithTop ℝ≥0) (τ ω) = ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hτ_eq ω]
    rcases le_total t (T ω) with h | h
    · rw [min_eq_left (WithTop.coe_le_coe.mpr h), min_eq_left h]
    · rw [min_eq_right (WithTop.coe_le_coe.mpr h), min_eq_right h]
  have hA : MeasurableSet (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [Measure.map_apply hg hA, hmin]
  have hpre : (fun ω' : Ω => (τ ω', ())) ⁻¹'
      (Set.Ioc 0 ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)) =
      (fun ω' : Ω => (T ω' : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) (min t (T ω) : ℝ) := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, hτ_eq ω']
    constructor
    · rintro ⟨_, hle⟩
      refine ⟨by exact_mod_cast hpos ω', ?_⟩
      exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle)
    · rintro ⟨_, hle⟩
      refine ⟨WithTop.coe_lt_coe.mpr (by exact_mod_cast hpos ω'), ?_⟩
      exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hle)
  rw [hpre, ← Measure.map_apply hT.coe_nnreal_real measurableSet_Ioc, hlaw]
  exact node_expMeasure_Ioc_eq (by positivity : (0 : ℝ) ≤ (min t (T ω) : ℝ))

private lemma node_eta0_integral_T (hT : Measurable T)
    (hlaw : P.map (fun ω => (T ω : ℝ)) = expMeasure 1)
    (hpos : ∀ ω, 0 < T ω) (hτ_eq : ∀ ω, τ ω = (T ω : WithTop ℝ≥0))
    (ω : Ω) (t : ℝ≥0) :
    ∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit),
      (P.map (fun ω => (τ ω, ())) (Set.Ici p.1 ×ˢ (Set.univ : Set Unit)))⁻¹
      ∂(P.map (fun ω => (τ ω, ()))) =
    ENNReal.ofReal (min t (T ω) : ℝ) := by
  classical
  let μ : Measure (WithTop ℝ≥0 × Unit) := P.map (fun ω => (τ ω, ()))
  let x : ℝ := (min t (T ω) : ℝ)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ min t (T ω))
  let A : Set (WithTop ℝ≥0 × Unit) :=
    Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit)
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hτm : Measurable τ := by
    rw [show τ = fun ω => (T ω : WithTop ℝ≥0) from funext hτ_eq]
    exact hT.withTop_coe
  have hg : Measurable (fun ω : Ω => (τ ω, ())) := hτm.prodMk measurable_const
  have hHanti : Antitone fun r : WithTop ℝ≥0 => μ (Set.Ici r ×ˢ (Set.univ : Set Unit)) := by
    intro a b hab
    exact measure_mono (Set.prod_mono (Set.Ici_subset_Ici.mpr hab) le_rfl)
  have hHmeas : Measurable fun r : WithTop ℝ≥0 => μ (Set.Ici r ×ˢ (Set.univ : Set Unit)) :=
    Antitone.measurable hHanti
  have hf : Measurable fun p : WithTop ℝ≥0 × Unit =>
      (μ (Set.Ici p.1 ×ˢ (Set.univ : Set Unit)))⁻¹ :=
    (hHmeas.comp measurable_fst).inv
  change ∫⁻ p in A, (μ (Set.Ici p.1 ×ˢ (Set.univ : Set Unit)))⁻¹ ∂μ = ENNReal.ofReal x
  rw [setLIntegral_map hA hf hg]
  have hmin : min (t : WithTop ℝ≥0) (τ ω) = ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hτ_eq ω]
    rcases le_total t (T ω) with h | h
    · rw [min_eq_left (WithTop.coe_le_coe.mpr h), min_eq_left h]
    · rw [min_eq_right (WithTop.coe_le_coe.mpr h), min_eq_right h]
  have hpre : (fun ω' : Ω => (τ ω', ())) ⁻¹' A =
      (fun ω' : Ω => (T ω' : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) x := by
    ext ω'
    change ((τ ω', ()) ∈ Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit)) ↔
      (T ω' : ℝ) ∈ Set.Ioc (0 : ℝ) x
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
    constructor
    · rintro ⟨_, hle⟩
      refine ⟨by exact_mod_cast hpos ω', ?_⟩
      dsimp [x]
      have hle' : τ ω' ≤ ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← hmin]
        exact hle
      have hle_fin : ((T ω' : ℝ≥0) : WithTop ℝ≥0) ≤ ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← hτ_eq ω']
        exact hle'
      exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle_fin)
    · rintro ⟨_, hle⟩
      refine ⟨?_, ?_⟩
      · rw [hτ_eq ω']
        exact WithTop.coe_lt_coe.mpr (hpos ω')
      · rw [hτ_eq ω', hmin]
        exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hle)
  have hIci : ∀ ω' : Ω,
      μ (Set.Ici (τ ω' : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)) =
        expMeasure 1 (Set.Ioi (T ω' : ℝ)) := by
    intro ω'
    have h := node_law_T_Ici hT hlaw hτ_eq (T ω')
    simpa [μ, hτ_eq ω'] using h
  have hFanti : Antitone fun y : ℝ => expMeasure 1 (Set.Ioi y) := by
    intro a b hab
    exact measure_mono (Set.Ioi_subset_Ioi hab)
  have hFmeas : Measurable fun y : ℝ => (expMeasure 1 (Set.Ioi y))⁻¹ :=
    (Antitone.measurable hFanti).inv
  rw [hpre]
  have hcongr : ∀ ω' ∈ (fun ω' : Ω => (T ω' : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) x,
      (μ (Set.Ici (τ ω' : WithTop ℝ≥0) ×ˢ (Set.univ : Set Unit)))⁻¹ =
        (expMeasure 1 (Set.Ioi (T ω' : ℝ)))⁻¹ := by
    intro ω' _
    rw [hIci ω']
  rw [setLIntegral_congr_fun (hT.coe_nnreal_real measurableSet_Ioc) hcongr]
  have hpush : ∫⁻ y in Set.Ioc (0 : ℝ) x, (expMeasure 1 (Set.Ioi y))⁻¹
        ∂(P.map (fun ω' => (T ω' : ℝ))) =
      ∫⁻ ω' in (fun ω' : Ω => (T ω' : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) x,
        (expMeasure 1 (Set.Ioi (T ω' : ℝ)))⁻¹ ∂P :=
    setLIntegral_map measurableSet_Ioc hFmeas hT.coe_nnreal_real
  rw [← hpush, hlaw]
  exact node_expMeasure_hazard_integral hx0

end ExponentialLaw

section InducedAux

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The filtration generated by a random measure is contained in its usual augmentation. -/
private lemma node_le_augmentation (𝓕₀ : Filtration ℝ≥0 m) (P : Measure Ω) :
    ∀ t, 𝓕₀ t ≤ (𝓕₀.augmentation P) t := by
  intro t
  exact le_trans (𝓕₀.le_rightCont t)
    (P.le_completionWithin (𝓕₀.rightCont t) (𝓕₀.rightCont.le t))

/-- The step function `t ↦ 1_{t ≤ c}` with values in `[0, ∞]` is left-continuous. -/
private lemma node_isLeftContinuous_indicator_le_time (c : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 => if (t : WithTop ℝ≥0) ≤ c then (1 : ℝ≥0∞) else 0 := by
  let F : ℝ≥0 → ℝ≥0∞ := fun t => if (t : WithTop ℝ≥0) ≤ c then (1 : ℝ≥0∞) else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  cases c with
  | top =>
    have hfun : F = fun _ => (1 : ℝ≥0∞) := by
      funext t
      simp only [F]
      rw [ite_eq_left le_top]
    rw [hfun]
    exact tendsto_const_nhds
  | coe c =>
    by_cases ha : a = 0
    · subst a
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by simp
      rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
      exact tendsto_bot
    · by_cases hle : a ≤ c
      · have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsle : s ≤ c := (le_of_lt hs).trans hle
          simp only [F]
          rw [ite_eq_left (WithTop.coe_le_coe.2 hsle), ite_eq_left (WithTop.coe_le_coe.2 hle)]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          simp only [F]
          rw [ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.2 hs.1)),
            ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.2 hca))]
        exact tendsto_nhds_of_eventually_eq hev

/-- The single point measure on `(0, t] × S` has mass `1` iff `τ ≤ t`. -/
private lemma node_singlePointMeasure_Ioc_univ_eq_one {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hpos : ∀ ω, 0 < τ ω) (t : ℝ≥0) (ω : Ω) :
    singlePointMeasure τ χ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = 1 ↔
      τ ω ≤ (t : WithTop ℝ≥0) := by
  cases h : τ ω with
  | top =>
    have hzero : singlePointMeasure τ χ ω = 0 := by
      unfold singlePointMeasure
      rw [ite_eq_left h]
    have hnot : ¬ (⊤ : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := WithTop.not_top_le_coe t
    rw [hzero]
    exact iff_of_false (by simp) hnot
  | coe r =>
    have hr : (0 : ℝ≥0) < r := by
      have hω := hpos ω
      rw [h] at hω
      exact WithTop.coe_lt_coe.mp (by simpa using hω)
    have hne : ((r : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top r)
    rw [singlePointMeasure, h, ite_eq_right hne, WithTop.untopD_coe, WithTop.coe_le_coe,
      Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
    by_cases hrt : r ≤ t
    · have hmem : ((r, χ ω) : ℝ≥0 × S) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set S) :=
        ⟨⟨hr, hrt⟩, trivial⟩
      rw [Set.indicator_of_mem hmem]
      simp [hrt]
    · have hmem : ((r, χ ω) : ℝ≥0 × S) ∉ Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
        intro hm; exact hrt hm.1.2
      rw [Set.indicator_of_notMem hmem]
      simp [hrt]

/-- The time of a single point measure is a stopping time for its raw induced filtration. -/
private lemma node_stoppingTime_ofRandomMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hτ : Measurable τ) (hχ : Measurable χ) (hpos : ∀ ω, 0 < τ ω) :
    IsStoppingTime (Filtration.ofRandomMeasure (singlePointMeasure τ χ)
      (measurable_singlePointMeasure hτ hχ)) τ := by
  intro t
  let X : ℝ≥0 → Ω → ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    fun s ω B => singlePointMeasure τ χ ω (Set.Ioc 0 s ×ˢ B.1)
  have hX : ∀ s, Measurable (X s) := fun s => Measurable.of_eval fun B =>
    (Measure.measurable_coe (measurableSet_Ioc.prod B.2)).comp
      (measurable_singlePointMeasure hτ hχ)
  change MeasurableSet[Filtration.induced X hX t] {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  have hle : MeasurableSpace.comap (X t) inferInstance ≤ Filtration.induced X hX t := by
    change MeasurableSpace.comap (X t) inferInstance ≤
      ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance
    exact le_iSup₂_of_le t le_rfl le_rfl
  let evUniv : Set ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    {φ | φ ⟨Set.univ, MeasurableSet.univ⟩ = 1}
  have hev : MeasurableSet evUniv := by
    have hmeas : Measurable fun φ : {B : Set S // MeasurableSet B} → ℝ≥0∞ =>
        φ ⟨Set.univ, MeasurableSet.univ⟩ := measurable_pi_apply _
    exact hmeas (measurableSet_singleton 1)
  have hpre : X t ⁻¹' evUniv = {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_preimage, evUniv, Set.mem_ofPred_eq, X]
    exact node_singlePointMeasure_Ioc_univ_eq_one hpos t ω
  rw [← hpre]
  exact hle _ ⟨evUniv, hev, rfl⟩

/-- The time of a single point measure is a stopping time for the augmented induced filtration. -/
private lemma node_stoppingTime_augmentation_ofRandomMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hτ : Measurable τ) (hχ : Measurable χ) (hpos : ∀ ω, 0 < τ ω) :
    IsStoppingTime ((Filtration.ofRandomMeasure (singlePointMeasure τ χ)
      (measurable_singlePointMeasure hτ hχ)).augmentation P) τ := by
  intro t
  let 𝓕₀ := Filtration.ofRandomMeasure (singlePointMeasure τ χ)
    (measurable_singlePointMeasure hτ hχ)
  have h0 := node_stoppingTime_ofRandomMeasure hτ hχ hpos t
  exact (node_le_augmentation 𝓕₀ P t) _ h0

/-- A measure finite on the slabs `[0, t] × S` is boundedly finite. -/
private lemma node_isBoundedlyFinite_of_Icc_finite {ν : Measure (ℝ≥0 × S)}
    (hfin : ∀ t : ℝ≥0, ν (Set.Icc 0 t ×ˢ (Set.univ : Set S)) < ∞) :
    ν.IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B _hB hb
  have hfst_bdd : Bornology.IsBounded (Prod.fst '' B) := hb.image_fst
  obtain ⟨r, hr⟩ := hfst_bdd.subset_closedBall (0 : ℝ≥0)
  let t : ℝ≥0 := ⟨max r 0, le_max_right _ _⟩
  have hsub : B ⊆ Set.Icc 0 t ×ˢ (Set.univ : Set S) := by
    rintro ⟨x, y⟩ hxy
    have hxmem : x ∈ Prod.fst '' B := ⟨(x, y), hxy, rfl⟩
    have hxdist : dist x 0 ≤ r := Metric.mem_closedBall.mp (hr hxmem)
    have hxle : (x : ℝ) ≤ r := by
      have hdist : dist x 0 = (x : ℝ) := by
        rw [← coe_nndist]
        simp [NNReal.nndist_zero_eq_val']
      rwa [hdist] at hxdist
    have hxle_t : x ≤ t := by
      rw [← NNReal.coe_le_coe]
      exact hxle.trans (le_max_left _ _)
    exact ⟨⟨x.2, hxle_t⟩, trivial⟩
  exact lt_of_le_of_lt (measure_mono hsub) (hfin t)

end InducedAux

section FiniteLaw

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]
  [Bornology S] [LocalizedSpace S]
  {μ : Measure (WithTop ℝ≥0 × S)} [IsProbabilityMeasure μ]

/-- The map from finite times in `WithTop ℝ≥0 × S` to `ℝ≥0 × S`, replacing `⊤` by `0`. -/
private noncomputable def nodeToFin (p : WithTop ℝ≥0 × S) : ℝ≥0 × S :=
  (p.1.untopD 0, p.2)

/-- The map `nodeToFin` is measurable. -/
private lemma nodeToFin_measurable : Measurable (nodeToFin (S := S)) := by
  change Measurable fun p : WithTop ℝ≥0 × S => (p.1.untopD 0, p.2)
  exact (measurable_fst.untopD 0).prodMk measurable_snd

/-- The density defining the finite part of a measure on `WithTop ℝ≥0 × S`. -/
private lemma nodeFiniteLaw_density_measurable :
    Measurable fun p : WithTop ℝ≥0 × S =>
      (if 0 < p.1 ∧ p.1 < ⊤ then (1 : ℝ≥0∞) else 0) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

/-- The finite part of a measure `μ` on `WithTop ℝ≥0 × S`, as a measure on `ℝ≥0 × S`. -/
private noncomputable def nodeFiniteLaw (μ : Measure (WithTop ℝ≥0 × S)) : Measure (ℝ≥0 × S) :=
  (μ.withDensity (fun p : WithTop ℝ≥0 × S =>
    if 0 < p.1 ∧ p.1 < ⊤ then (1 : ℝ≥0∞) else 0)).map nodeToFin

/-- Integrals against `nodeFiniteLaw μ` computed by pullback to `μ`. -/
private lemma nodeFiniteLaw_setLIntegral (μ : Measure (WithTop ℝ≥0 × S))
    {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A) {g : ℝ≥0 × S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in A, g p ∂(nodeFiniteLaw μ) =
      ∫⁻ q in nodeToFin ⁻¹' A,
        g (nodeToFin q) * (if 0 < q.1 ∧ q.1 < ⊤ then (1 : ℝ≥0∞) else 0) ∂μ := by
  unfold nodeFiniteLaw
  rw [setLIntegral_map hA hg nodeToFin_measurable]
  simpa [Pi.mul_apply, mul_comm] using
    (setLIntegral_withDensity_eq_setLIntegral_mul μ
      (nodeFiniteLaw_density_measurable (S := S)) (hg.comp nodeToFin_measurable)
      (hA.preimage nodeToFin_measurable))

/-- The finite part of a probability measure has no mass at time `0`. -/
private lemma nodeFiniteLaw_measure_zero (μ : Measure (WithTop ℝ≥0 × S)) :
    nodeFiniteLaw μ ({0} ×ˢ (Set.univ : Set S)) = 0 := by
  have hA : MeasurableSet ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) :=
    (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
  rw [← setLIntegral_one (μ := nodeFiniteLaw μ) (s := {0} ×ˢ (Set.univ : Set S))]
  rw [nodeFiniteLaw_setLIntegral μ hA measurable_const]
  have hB : MeasurableSet (nodeToFin ⁻¹' ({0} ×ˢ (Set.univ : Set S))) :=
    hA.preimage nodeToFin_measurable
  have hzero : ∀ p ∈ nodeToFin ⁻¹' ({0} ×ˢ (Set.univ : Set S)),
      (1 : ℝ≥0∞) * (if 0 < p.1 ∧ p.1 < ⊤ then (1 : ℝ≥0∞) else 0) = 0 := by
    intro p hp
    have hp0 : p.1.untopD 0 = 0 := hp.1
    have hnot : ¬ (0 < p.1 ∧ p.1 < ⊤) := by
      intro h
      have hne : p.1 ≠ ⊤ := ne_of_lt h.2
      cases h1 : p.1 with
      | top => exact hne h1
      | coe r =>
        have hr : (0 : ℝ≥0) < r := WithTop.coe_lt_coe.mp (by simpa [h1] using h.1)
        rw [h1, WithTop.untopD_coe] at hp0
        exact absurd hp0 (ne_of_gt hr)
    simp [hnot]
  rw [setLIntegral_congr_fun hB hzero]
  simp

/-- The finite part of a probability measure has total mass at most one. -/
private lemma nodeFiniteLaw_univ_le_one (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ] :
    nodeFiniteLaw μ Set.univ ≤ 1 := by
  unfold nodeFiniteLaw
  rw [Measure.map_apply nodeToFin_measurable MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc ∫⁻ p, (if 0 < p.1 ∧ p.1 < ⊤ then (1 : ℝ≥0∞) else 0) ∂μ
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun p => by split_ifs <;> simp
    _ = μ Set.univ := by simp
    _ = 1 := by simp

/-- The finite part of a probability measure is a marked random measure. -/
private lemma nodeFiniteLaw_marked (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] :
    IsMarkedRandomMeasure (fun _ : Ω => nodeFiniteLaw μ) :=
  { measurable := measurable_const
    measure_zero := fun _ => nodeFiniteLaw_measure_zero μ
    isBoundedlyFinite := fun _ =>
      ⟨fun B _ => lt_of_le_of_lt (measure_mono (Set.subset_univ B))
        (lt_of_le_of_lt (nodeFiniteLaw_univ_le_one μ) ENNReal.one_lt_top)⟩ }

/-- The finite part of a probability measure is predictable for every filtration. -/
private lemma nodeFiniteLaw_predictable (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℝ≥0 m) :
    IsPredictableMeasure 𝓕 (fun _ : Ω => nodeFiniteLaw μ) := by
  intro B hB _hb
  have hmeas : Measurable fun t : ℝ≥0 => (nodeFiniteLaw μ (Set.Ioc 0 t ×ˢ B)).toReal := by
    refine ENNReal.measurable_toReal.comp (Monotone.measurable ?_)
    intro s t hst
    exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) le_rfl)
  have hsp := isStronglyPredictable_of_measurable_time (𝓕 := 𝓕) hmeas
  have heq : markProcess (fun _ : Ω => nodeFiniteLaw μ) B =
      fun t _ => (nodeFiniteLaw μ (Set.Ioc 0 t ×ˢ B)).toReal := by
    funext t ω
    rfl
  rw [heq]
  exact hsp

/-- The discounted measure constructed from the restriction of the finite part of `μ` to `(0, τ]`.
-/
private noncomputable def nodeZeta (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) :
    Ω → Measure (ℝ≥0 × S) :=
  fun ω => weightedMeasure
    (fun r _ (_ : S) => if (r : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0)
    (fun _ : Ω => nodeFiniteLaw μ) ω

private lemma nodeToFin_preimage_Ioc (t : ℝ≥0) (B : Set S) :
    nodeToFin ⁻¹' (Set.Ioc (0 : ℝ≥0) t ×ˢ B) =
      Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B := by
  ext q
  rcases q with ⟨r, s⟩
  cases r with
  | top =>
    have h1 : nodeToFin ((⊤ : WithTop ℝ≥0), s) = ((0 : ℝ≥0), s) := rfl
    rw [Set.mem_preimage, h1]
    constructor
    · intro h; exact absurd h.1.1 (lt_irrefl 0)
    · intro h; exact absurd h.1.2 (WithTop.not_top_le_coe t)
  | coe x =>
    have hux : WithTop.untopD (0 : ℝ≥0) ((x : ℝ≥0) : WithTop ℝ≥0) = x :=
      WithTop.untopD_coe 0 x
    simp only [Set.mem_preimage, nodeToFin, hux, Set.mem_prod, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, ht⟩, hs⟩
      exact ⟨⟨WithTop.coe_lt_coe.mpr h0, WithTop.coe_le_coe.mpr ht⟩, hs⟩
    · rintro ⟨⟨h0, ht⟩, hs⟩
      exact ⟨⟨WithTop.coe_lt_coe.mp h0, WithTop.coe_le_coe.mp ht⟩, hs⟩

private lemma nodeZeta_apply_Ioc (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    nodeZeta μ τ ω (Set.Ioc 0 t ×ˢ B) =
      μ (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B) := by
  classical
  unfold nodeZeta weightedMeasure
  have hA : MeasurableSet (Set.Ioc (0 : ℝ≥0) t ×ˢ B) := measurableSet_Ioc.prod hB
  rw [withDensity_apply _ hA]
  have hg : Measurable fun p : ℝ≥0 × S =>
      (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (Measurable.withTop_coe measurable_fst) measurable_const
  rw [nodeFiniteLaw_setLIntegral μ hA hg, nodeToFin_preimage_Ioc]
  let T : Set (WithTop ℝ≥0 × S) :=
    Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B
  have hT : MeasurableSet T := measurableSet_Ioc.prod hB
  have hA' : MeasurableSet
      (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B) := measurableSet_Ioc.prod hB
  have hsub : T ⊆ Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _)) le_rfl
  have hcongr : ∀ q ∈ Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B,
      (if ((nodeToFin q).1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
        (if 0 < q.1 ∧ q.1 < ⊤ then (1 : ℝ≥0∞) else 0) =
      if q ∈ T then (1 : ℝ≥0∞) else 0 := by
    intro q hq
    rcases q with ⟨r, s⟩
    rcases hq with ⟨⟨hr0, hrt⟩, hsB⟩
    have hlt_top : r < ⊤ := lt_of_le_of_lt hrt (WithTop.coe_lt_top t)
    have hne : r ≠ ⊤ := ne_of_lt hlt_top
    have hr_coe : ((r.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = r := coe_untopD_of_lt_top hlt_top
    have hw : (if 0 < r ∧ r < ⊤ then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [ite_eq_left ⟨hr0, hlt_top⟩]
    have hmem : ((r, s) ∈ T) ↔ r ≤ τ ω := by
      constructor
      · intro h
        exact (h.1.2).trans (min_le_right _ _)
      · intro hle
        exact ⟨⟨hr0, le_min hrt hle⟩, hsB⟩
    change (if ((r.untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
      (if 0 < r ∧ r < ⊤ then (1 : ℝ≥0∞) else 0) = if (r, s) ∈ T then 1 else 0
    rw [hr_coe, hw, mul_one]
    by_cases hle : r ≤ τ ω
    · rw [ite_eq_left hle, ite_eq_left (hmem.mpr hle)]
    · rw [ite_eq_right hle, ite_eq_right (fun hmem' => hle (hmem.mp hmem'))]
  rw [setLIntegral_congr_fun hA' hcongr]
  have hind : (fun q : WithTop ℝ≥0 × S => if q ∈ T then (1 : ℝ≥0∞) else 0) =
      T.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext q; simp [Set.indicator]
  rw [hind, setLIntegral_indicator hT (fun _ => (1 : ℝ≥0∞)), Set.inter_eq_left.mpr hsub,
    setLIntegral_one]

private lemma nodeZeta_apply_Iio_of_le (μ : Measure (WithTop ℝ≥0 × S))
    (hμ0 : μ ({0} ×ˢ (Set.univ : Set S)) = 0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) {r : ℝ≥0} (hr : r ≤ τ ω) :
    nodeZeta μ τ ω (Set.Iio r ×ˢ (Set.univ : Set S)) =
      μ (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) := by
  classical
  unfold nodeZeta weightedMeasure
  have hA : MeasurableSet (Set.Iio r ×ˢ (Set.univ : Set S)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  rw [withDensity_apply _ hA]
  have hg : Measurable fun p : ℝ≥0 × S =>
      (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (Measurable.withTop_coe measurable_fst) measurable_const
  rw [nodeFiniteLaw_setLIntegral μ hA hg]
  let T : Set (WithTop ℝ≥0 × S) :=
    Set.Ioo (0 : WithTop ℝ≥0) (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)
  have hT : MeasurableSet T := measurableSet_Ioo.prod MeasurableSet.univ
  have hB0 : MeasurableSet (nodeToFin ⁻¹' (Set.Iio r ×ˢ (Set.univ : Set S))) :=
    hA.preimage nodeToFin_measurable
  have hcongr : ∀ q ∈ nodeToFin ⁻¹' (Set.Iio r ×ˢ (Set.univ : Set S)),
      (if ((nodeToFin q).1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
        (if 0 < q.1 ∧ q.1 < ⊤ then (1 : ℝ≥0∞) else 0) =
      if q ∈ T then (1 : ℝ≥0∞) else 0 := by
    intro q hq
    rcases q with ⟨a, s⟩
    rcases hq with ⟨ha_lt, _⟩
    cases a with
    | top =>
      have hnotT : ((⊤ : WithTop ℝ≥0), s) ∉ T := by
        intro h
        exact absurd h.1.2 (not_lt_of_ge le_top)
      simp [nodeToFin, hnotT]
    | coe x =>
      have hxr : x < r := by
        change WithTop.untopD (0 : ℝ≥0) ((x : ℝ≥0) : WithTop ℝ≥0) < r at ha_lt
        rw [WithTop.untopD_coe] at ha_lt
        exact ha_lt
      have hxτ : ((x : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω :=
        le_of_lt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hxr) hr)
      let qx : WithTop ℝ≥0 × S := (((x : ℝ≥0) : WithTop ℝ≥0), s)
      have hnode : nodeToFin qx = (x, s) := by
        change (WithTop.untopD (0 : ℝ≥0) ((x : ℝ≥0) : WithTop ℝ≥0), s) = (x, s)
        rw [WithTop.untopD_coe]
      have hV : (if ((nodeToFin qx).1 : WithTop ℝ≥0) ≤ τ ω then
          (1 : ℝ≥0∞) else 0) = 1 := by
        rw [hnode]
        exact ite_eq_left hxτ
      have hmemT : qx ∈ T ↔ 0 < x := by
        constructor
        · intro h; exact WithTop.coe_lt_coe.mp h.1.1
        · intro h0
          exact ⟨⟨WithTop.coe_lt_coe.mpr h0, WithTop.coe_lt_coe.mpr hxr⟩, trivial⟩
      change (if ((nodeToFin qx).1 : WithTop ℝ≥0) ≤ τ ω then
          (1 : ℝ≥0∞) else 0) *
        (if 0 < ((x : ℝ≥0) : WithTop ℝ≥0) ∧ ((x : ℝ≥0) : WithTop ℝ≥0) < ⊤ then
          (1 : ℝ≥0∞) else 0) =
        if qx ∈ T then (1 : ℝ≥0∞) else 0
      rw [hV, one_mul]
      by_cases hx0 : 0 < x
      · have hw1 : (if 0 < ((x : ℝ≥0) : WithTop ℝ≥0) ∧
            ((x : ℝ≥0) : WithTop ℝ≥0) < ⊤ then (1 : ℝ≥0∞) else 0) = 1 := by
          rw [ite_eq_left ⟨WithTop.coe_lt_coe.mpr hx0, WithTop.coe_lt_top x⟩]
        rw [hw1, ite_eq_left (hmemT.mpr hx0)]
      · have hw0 : (if 0 < ((x : ℝ≥0) : WithTop ℝ≥0) ∧
            ((x : ℝ≥0) : WithTop ℝ≥0) < ⊤ then (1 : ℝ≥0∞) else 0) = 0 := by
          rw [ite_eq_right (fun h => hx0 (WithTop.coe_lt_coe.mp h.1))]
        rw [hw0, ite_eq_right (fun h => hx0 (hmemT.mp h))]
  rw [setLIntegral_congr_fun hB0 hcongr]
  have hind : (fun q : WithTop ℝ≥0 × S => if q ∈ T then (1 : ℝ≥0∞) else 0) =
      T.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext q; simp [Set.indicator]
  rw [hind, setLIntegral_indicator hT (fun _ => (1 : ℝ≥0∞))]
  have hTB0 : T ⊆ nodeToFin ⁻¹' (Set.Iio r ×ˢ (Set.univ : Set S)) := by
    intro q hq
    rcases q with ⟨a, s⟩
    rcases hq with ⟨⟨h0, hr'⟩, _⟩
    simp only [Set.mem_preimage, nodeToFin, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
    cases a with
    | top => exact absurd hr' (not_lt.mpr le_top)
    | coe x =>
      rw [WithTop.untopD_coe]
      exact WithTop.coe_lt_coe.mp hr'
  rw [Set.inter_eq_left.mpr hTB0, setLIntegral_one]
  have hT_eq : T = (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) \
      ({0} ×ˢ (Set.univ : Set S)) := by
    ext q
    constructor
    · rintro ⟨⟨h0, hr'⟩, _⟩
      refine ⟨⟨hr', trivial⟩, ?_⟩
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      exact ne_of_gt h0
    · rintro ⟨⟨hr', _⟩, hnot0⟩
      have hq0 : q.1 ≠ 0 := by
        intro h; exact hnot0 (by simp [h])
      have hqtop : q.1 ≠ ⊤ := ne_of_lt (lt_trans hr' (WithTop.coe_lt_top r))
      have h0 : 0 < q.1 := lt_of_le_of_ne bot_le (Ne.symm hq0)
      exact ⟨⟨h0, hr'⟩, trivial⟩
  have hnull : μ ((Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) ∩
      ({0} ×ˢ (Set.univ : Set S))) = 0 :=
    measure_mono_null Set.inter_subset_right hμ0
  rw [hT_eq]
  exact measure_sdiff_null' hnull

private lemma nodeZeta_leftSurvival_of_le (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (hμ0 : μ ({0} ×ˢ (Set.univ : Set S)) = 0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) {r : ℝ≥0} (hr : r ≤ τ ω) :
    leftSurvival (nodeZeta μ τ) r ω =
      (μ (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S))).toReal := by
  unfold leftSurvival
  rw [nodeZeta_apply_Iio_of_le μ hμ0 τ ω hr]
  have hmeas : MeasurableSet (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hcompl : μ (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) =
      1 - μ (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) := by
    have h := measure_compl (μ := μ) (s := Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S))
      hmeas (measure_ne_top μ _)
    have hset : (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S))ᶜ =
        Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S) := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Iio, Set.mem_Ici]
      exact not_lt
    rw [hset, measure_univ] at h
    exact h
  have hle : μ (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) ≤ 1 := by
    have h : μ (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) ≤ μ Set.univ :=
      measure_mono (Set.subset_univ (Set.Iio (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))
    simpa using h
  rw [hcompl, ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one]

private lemma nodeZeta_weighted_integral (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (hμ0 : μ ({0} ×ˢ (Set.univ : Set S)) = 0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ p in {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) ∧
        p.2 ∈ B},
      (ENNReal.ofReal (leftSurvival (nodeZeta μ τ) p.1 ω))⁻¹ ∂(nodeZeta μ τ ω) =
    ∫⁻ q in Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
      (μ (Set.Ici q.1 ×ˢ (Set.univ : Set S)))⁻¹ ∂μ := by
  classical
  let A : Set (ℝ≥0 × S) :=
    {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) ∧ p.2 ∈ B}
  have hA : MeasurableSet A := by
    have h1 : MeasurableSet {p : ℝ≥0 × S | 0 < p.1} := by
      have : {p : ℝ≥0 × S | 0 < p.1} =
          (fun p : ℝ≥0 × S => ((p.1 : ℝ≥0) : WithTop ℝ≥0)) ⁻¹' Set.Ioi (0 : WithTop ℝ≥0) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        exact WithTop.coe_lt_coe.symm
      rw [this]
      exact measurableSet_Ioi.preimage (Measurable.withTop_coe measurable_fst)
    have h2 : MeasurableSet {p : ℝ≥0 × S |
        (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω)} :=
      measurableSet_le (Measurable.withTop_coe measurable_fst) measurable_const
    exact h1.inter (h2.inter (hB.preimage measurable_snd))
  -- Step 1: rewrite the integrand using `leftSurvival`
  have hcongr1 : ∀ p ∈ A,
      (ENNReal.ofReal (leftSurvival (nodeZeta μ τ) p.1 ω))⁻¹ =
        (μ (Set.Ici (p.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ := by
    intro p hp
    rcases hp with ⟨_, hp_le, _⟩
    have hr : p.1 ≤ τ ω := (hp_le.trans (min_le_right _ _))
    rw [nodeZeta_leftSurvival_of_le μ hμ0 τ ω hr]
    congr 1
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  rw [setLIntegral_congr_fun hA hcongr1]
  -- Step 2: expand nodeZeta as a weighted measure
  change ∫⁻ p in A, (μ (Set.Ici (p.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ ∂
      (weightedMeasure (fun r _ (_ : S) => if (r : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0)
        (fun _ : Ω => nodeFiniteLaw μ) ω) = _
  unfold weightedMeasure
  have hVmeas : Measurable fun p : ℝ≥0 × S =>
      (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (Measurable.withTop_coe measurable_fst) measurable_const
  have hanti : Antitone fun r : ℝ≥0 => μ (Set.Ici (r : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) := by
    intro s t hst
    exact measure_mono (Set.prod_mono
      (Set.Ici_subset_Ici.mpr (WithTop.coe_le_coe.mpr hst)) le_rfl)
  have hIci : Measurable fun p : ℝ≥0 × S =>
      μ (Set.Ici (p.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)) :=
    (Antitone.measurable hanti).comp measurable_fst
  have hgmeas : Measurable fun p : ℝ≥0 × S =>
      (μ (Set.Ici (p.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ := hIci.inv
  rw [setLIntegral_withDensity_eq_setLIntegral_mul (nodeFiniteLaw μ) hVmeas hgmeas hA]
  have hprod : Measurable fun p : ℝ≥0 × S =>
      (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
        (μ (Set.Ici (p.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ :=
    hVmeas.mul hgmeas
  change ∫⁻ x in A, (if (x.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
      (μ (Set.Ici (x.1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ ∂(nodeFiniteLaw μ) = _
  rw [nodeFiniteLaw_setLIntegral μ hA hprod]
  -- Step 3: simplify the pulled-back integrand
  let T : Set (WithTop ℝ≥0 × S) :=
    Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B
  have hT : MeasurableSet T := measurableSet_Ioc.prod hB
  have hpre : nodeToFin ⁻¹' A = T := by
    ext q
    rcases q with ⟨a, s⟩
    constructor
    · intro hq
      rcases hq with ⟨h0, hle, hs⟩
      cases a with
      | top =>
        simp [nodeToFin] at h0
      | coe x =>
        have hux : WithTop.untopD (0 : ℝ≥0) ((x : ℝ≥0) : WithTop ℝ≥0) = x :=
          WithTop.untopD_coe 0 x
        simp only [nodeToFin, hux] at h0 hle
        exact ⟨⟨WithTop.coe_lt_coe.mpr h0, hle⟩, hs⟩
    · rintro ⟨⟨h0, hle⟩, hs⟩
      cases a with
      | top =>
        exact absurd (hle.trans (min_le_left _ _)) (WithTop.not_top_le_coe t)
      | coe x =>
        have hle' : (x : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) := hle
        have h0x : (0 : ℝ≥0) < x := by
          have h0' : ((0 : ℝ≥0) : WithTop ℝ≥0) < ((x : ℝ≥0) : WithTop ℝ≥0) := by
            simpa using h0
          exact WithTop.coe_lt_coe.mp h0'
        have hnode : nodeToFin (((x : ℝ≥0) : WithTop ℝ≥0), s) = (x, s) := by
          change (WithTop.untopD (0 : ℝ≥0) ((x : ℝ≥0) : WithTop ℝ≥0), s) = (x, s)
          rw [WithTop.untopD_coe]
        change nodeToFin (((x : ℝ≥0) : WithTop ℝ≥0), s) ∈ A
        rw [hnode]
        exact ⟨h0x, hle', hs⟩
  rw [hpre]
  have hcongr2 : ∀ q ∈ T,
      (if ((nodeToFin q).1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
        (μ (Set.Ici ((nodeToFin q).1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ *
        (if 0 < q.1 ∧ q.1 < ⊤ then (1 : ℝ≥0∞) else 0) =
      (μ (Set.Ici q.1 ×ˢ (Set.univ : Set S)))⁻¹ := by
    intro q hq
    rcases q with ⟨a, s⟩
    rcases hq with ⟨⟨h0, hle⟩, hs⟩
    have hlt_top : a < ⊤ := lt_of_le_of_lt (hle.trans (min_le_left _ _)) (WithTop.coe_lt_top t)
    have hne : a ≠ ⊤ := ne_of_lt hlt_top
    have ha_coe : ((a.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = a := coe_untopD_of_lt_top hlt_top
    have hw : (if 0 < a ∧ a < ⊤ then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [ite_eq_left ⟨h0, hlt_top⟩]
    have haτ : a ≤ τ ω := hle.trans (min_le_right _ _)
    have hnode1 : ((nodeToFin (a, s)).1 : WithTop ℝ≥0) = a := by
      change (((a.untopD 0 : ℝ≥0) : WithTop ℝ≥0)) = a
      exact ha_coe
    have hV : (if ((nodeToFin (a, s)).1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [hnode1, ite_eq_left haτ]
    have hg : (μ (Set.Ici ((nodeToFin (a, s)).1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ =
        (μ (Set.Ici a ×ˢ (Set.univ : Set S)))⁻¹ := by
      rw [hnode1]
    change (if ((nodeToFin (a, s)).1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
        (μ (Set.Ici ((nodeToFin (a, s)).1 : WithTop ℝ≥0) ×ˢ (Set.univ : Set S)))⁻¹ *
        (if 0 < a ∧ a < ⊤ then (1 : ℝ≥0∞) else 0) = _
    rw [hV, hg, hw, one_mul, mul_one]
  rw [setLIntegral_congr_fun hT hcongr2]

end FiniteLaw

section DiscountedExamples

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- Check of Theorem 10.24 in the setting of Proposition 10.23: in the filtration induced by
`δ_{τ, χ}`, the discounted compensator is almost surely the restriction to `(0, τ] × S` of the law
`μ` of `(τ, χ)`. -/
theorem ae_discounted_compensator_eq_law [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0}
    {χ : Ω → S} (hτ : Measurable τ) (hχ : Measurable χ) {η ζ : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S)}
    (hη : IsCompensatorMeasure (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
        P.completion (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
        P.completion τ η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → ζ ω (Set.Ioc 0 t ×ˢ B) =
      P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B) := by
  classical
  letI nodeCompletionSpace : MeasurableSpace (NullMeasurableSpace Ω P) :=
    NullMeasurableSpace.instMeasurableSpace
  let ξ : Ω → Measure (ℝ≥0 × S) := singlePointMeasure τ χ
  let 𝓕₀ : Filtration ℝ≥0 m :=
    Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)
  let 𝓕 : Filtration ℝ≥0 nodeCompletionSpace := 𝓕₀.augmentation P
  let μ : Measure (WithTop ℝ≥0 × S) := P.map (fun ω => (τ ω, χ ω))
  haveI nodeC10DiscExPComp : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  have hpos : ∀ ω, 0 < τ ω :=
    pos_of_singlePointMeasure_singleton_zero_eq_zero (τ := τ) (χ := χ) hη.source.measure_zero
  have hξ_marked_raw : IsMarkedRandomMeasure ξ :=
    isMarkedRandomMeasure_singlePointMeasure (τ := τ) (χ := χ) hpos
      (measurable_singlePointMeasure hτ hχ)
  obtain ⟨⟨h𝓕_right, h𝓕_comp, hξ_adapted_aug⟩, -⟩ :=
    isLeast_augmentation_ofRandomMeasure (P := P) hξ_marked_raw
  haveI nodeC10DiscExAugRightCont : 𝓕.IsRightContinuous := by simpa [𝓕, 𝓕₀, ξ] using h𝓕_right
  have h𝓕_comp' : 𝓕.IsCompleteFor P.completion := by simpa [𝓕, 𝓕₀, ξ] using h𝓕_comp
  have hadaptedξ : IsAdaptedMeasure 𝓕 ξ :=
    isAdaptedMeasure_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P.completion) hη
  have hintξ : IsLocallyIntegrableMeasure 𝓕 P.completion ξ :=
    isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P.completion) (τ := τ) (χ := χ)
  obtain ⟨η₀, hη₀_meas, hη₀_zero, hη₀_fin, hη₀_comp, hη₀_formula⟩ :=
    exists_induced_compensator_singlePointMeasure (P := P) hτ hχ (Eventually.of_forall hpos)
  have hη₀_marked : IsMarkedRandomMeasure η₀ :=
    { measurable := hη₀_meas
      measure_zero := hη₀_zero
      isBoundedlyFinite := fun ω => node_isBoundedlyFinite_of_Icc_finite (hη₀_fin ω) }
  have hη₀_compMeasure : IsCompensatorMeasure 𝓕 P.completion ξ η₀ :=
    { source := hη.source
      isMarkedRandomMeasure := hη₀_marked
      isCompensator := fun B hB _ => hη₀_comp B hB }
  obtain ⟨η_univ, _, hη_univ_unique⟩ :=
    exists_isCompensatorMeasure_and_unique (𝓕 := 𝓕) (P := P.completion) (ξ := ξ)
      h𝓕_comp' hη.source hadaptedξ hintξ
  have hη_eq_univ : η =ᵐ[P.completion] η_univ := hη_univ_unique η hη
  have hη₀_eq_univ : η₀ =ᵐ[P.completion] η_univ := hη_univ_unique η₀ hη₀_compMeasure
  have hη_eq_η₀ : η =ᵐ[P.completion] η₀ := by
    filter_upwards [hη_eq_univ, hη₀_eq_univ] with ω h1 h2
    rw [h1, h2]
  haveI nodeC10DiscExMuProb : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hμ0 : μ ({0} ×ˢ (Set.univ : Set S)) = 0 := by
    dsimp [μ]
    rw [Measure.map_apply (hτ.prodMk hχ)
      ((measurableSet_singleton (0 : WithTop ℝ≥0)).prod MeasurableSet.univ)]
    have hpre : (fun ω => (τ ω, χ ω)) ⁻¹' ({0} ×ˢ (Set.univ : Set S)) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
        Set.mem_empty_iff_false, iff_false]
      exact ne_of_gt (hpos ω)
    rw [hpre, measure_empty]
  let ν : Measure (ℝ≥0 × S) := nodeFiniteLaw μ
  let V : ℝ≥0 → NullMeasurableSpace Ω P → S → ℝ≥0∞ :=
    fun r ω _ => if (r : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0
  let ζ₀ : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S) := nodeZeta μ τ
  have hτ_stop : IsStoppingTime 𝓕 τ := by
    have h := node_stoppingTime_augmentation_ofRandomMeasure (P := P) (τ := τ) (χ := χ) hτ hχ hpos
    simpa [𝓕, 𝓕₀, ξ] using h
  have hV : IsPredictableOnMarks 𝓕 V := by
    have hW_adapt : StronglyAdapted 𝓕
        (fun t ω => if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) := by
      intro t
      have hset : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) ≤ τ ω} :=
        hτ_stop.measurableSet_ge t
      have hmeas : Measurable[𝓕 t] (fun ω =>
          if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite hset measurable_const measurable_const
      exact hmeas.stronglyMeasurable
    have hW : IsStronglyPredictable 𝓕
        (fun t ω => if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) :=
      isStronglyPredictable_of_isLeftContinuous hW_adapt
        (fun ω => node_isLeftContinuous_indicator_le_time (τ ω))
    change Measurable[(𝓕.predictable).prod (inferInstance : MeasurableSpace S)]
      (fun p : (ℝ≥0 × NullMeasurableSpace Ω P) × S =>
        if (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 then (1 : ℝ≥0∞) else 0)
    exact hW.measurable.comp measurable_fst
  have hfin : ∀ ω : NullMeasurableSpace Ω P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B →
      Bornology.IsBounded B →
      weightedMeasure V (fun _ : NullMeasurableSpace Ω P => ν) ω (Set.Ioc 0 t ×ˢ B) < ∞ := by
    intro ω t B hB _hb
    unfold weightedMeasure
    rw [withDensity_apply _ (measurableSet_Ioc.prod hB)]
    calc ∫⁻ p in Set.Ioc 0 t ×ˢ B,
          (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) ∂ν
        ≤ ∫⁻ _ in Set.Ioc 0 t ×ˢ B, (1 : ℝ≥0∞) ∂ν :=
          lintegral_mono fun p => by split_ifs <;> simp
      _ = ν (Set.Ioc 0 t ×ˢ B) := setLIntegral_one _
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ 1 := nodeFiniteLaw_univ_le_one μ
      _ < ∞ := ENNReal.one_lt_top
  have hζ₀_marked_pred := isPredictableMeasure_weightedMeasure (𝓕 := 𝓕)
    (ξ := fun _ : NullMeasurableSpace Ω P => ν)
    (hξ := nodeFiniteLaw_marked μ) (hpred := nodeFiniteLaw_predictable μ 𝓕) (V := V) hV hfin
  have hζ₀_marked : IsMarkedRandomMeasure ζ₀ := by
    change IsMarkedRandomMeasure (weightedMeasure V (fun _ : NullMeasurableSpace Ω P => ν))
    exact hζ₀_marked_pred.1
  have hζ₀_pred : IsPredictableMeasure 𝓕 ζ₀ := by
    change IsPredictableMeasure 𝓕 (weightedMeasure V (fun _ : NullMeasurableSpace Ω P => ν))
    exact hζ₀_marked_pred.2
  have hζ₀_le : ∀ ω, ζ₀ ω Set.univ ≤ 1 := by
    intro ω
    unfold ζ₀ nodeZeta weightedMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ p, (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) ∂ν
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun p => by split_ifs <;> simp
      _ = ν Set.univ := by simp
      _ ≤ 1 := nodeFiniteLaw_univ_le_one μ
  have hζ₀_supp : ∀ ω, ζ₀ ω {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} = 0 := by
    intro ω
    have hset : MeasurableSet {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} := by
      cases h : τ ω with
      | top =>
        have hset0 : {p : ℝ≥0 × S | (⊤ : WithTop ℝ≥0) < (p.1 : WithTop ℝ≥0)} = ∅ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact not_lt_of_ge le_top
        rw [hset0]
        exact MeasurableSet.empty
      | coe r =>
        have hsetr : {p : ℝ≥0 × S | ((r : ℝ≥0) : WithTop ℝ≥0) < (p.1 : WithTop ℝ≥0)} =
            Set.Ioi r ×ˢ (Set.univ : Set S) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
          exact WithTop.coe_lt_coe
        rw [hsetr]
        exact measurableSet_Ioi.prod MeasurableSet.univ
    unfold ζ₀ nodeZeta weightedMeasure
    rw [withDensity_apply _ hset]
    have hzero : ∀ p ∈ {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)},
        (if (p.1 : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) = 0 := by
      intro p hp
      exact ite_eq_right (not_le.mpr hp)
    rw [setLIntegral_congr_fun hset hzero]
    simp
  have hη₀_ae_eq : ∀ᵐ ω ∂P.completion, η₀ ω =
      weightedMeasure (fun t ω _ => (ENNReal.ofReal (leftSurvival ζ₀ t ω))⁻¹) ζ₀ ω := by
    have hiff := (ae_eq_weightedMeasure_iff (Ω := NullMeasurableSpace Ω P)
      (m := nodeCompletionSpace) (P := P.completion) (τ := τ)
      (η := η₀) (ζ := ζ₀) hη₀_marked hζ₀_marked
      (Eventually.of_forall hζ₀_le) (Eventually.of_forall hζ₀_supp))
    refine hiff.mpr ?_
    have hformula_comp : ∀ᵐ ω ∂P.completion, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B →
        η₀ ω (Set.Ioc 0 t ×ˢ B) =
          ∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
            (μ (Set.Ici p.1 ×ˢ (Set.univ : Set S)))⁻¹ ∂μ := by
      exact hη₀_formula
    filter_upwards [hformula_comp] with ω hω
    intro t B hB
    rw [hω t B hB]
    have hweight := nodeZeta_weighted_integral (Ω := NullMeasurableSpace Ω P) (S := S)
      μ hμ0 τ ω t hB
    simpa [ζ₀, nodeZeta, V, ν] using hweight.symm
  have hη_ae_eq : ∀ᵐ ω ∂P.completion, η ω =
      weightedMeasure (fun t ω _ => (ENNReal.ofReal (leftSurvival ζ₀ t ω))⁻¹) ζ₀ ω := by
    filter_upwards [hη_eq_η₀, hη₀_ae_eq] with ω h1 h2
    rw [h1, h2]
  have hζ₀_disc : IsDiscountedCompensator 𝓕 P.completion τ η ζ₀ :=
    { isMarkedRandomMeasure := hζ₀_marked
      isPredictableMeasure := hζ₀_pred
      measure_univ_le_one := Eventually.of_forall hζ₀_le
      measure_gt_eq_zero := Eventually.of_forall hζ₀_supp
      ae_eq := hη_ae_eq }
  obtain ⟨_, huniqζ⟩ := exists_isDiscountedCompensator_and_unique (𝓕 := 𝓕) (P := P.completion)
    (τ := τ) (χ := χ) (η := η) h𝓕_comp' hη
  have hζ_eq_ζ₀ : ζ =ᵐ[P.completion] ζ₀ := by
    filter_upwards [huniqζ ζ ζ₀ hζ hζ₀_disc] with ω h
    exact h.symm
  have hζ_eq_ζ₀' : ∀ᵐ ω ∂P, ζ ω = ζ₀ ω := by
    unfold Filter.EventuallyEq at hζ_eq_ζ₀
    exact hζ_eq_ζ₀
  filter_upwards [hζ_eq_ζ₀'] with ω hω
  intro t B hB
  rw [hω]
  simpa [μ, ζ₀, nodeZeta] using nodeZeta_apply_Ioc (Ω := NullMeasurableSpace Ω P) μ τ ω t hB

/-- Check of Theorem 10.24 for an exponential time `T` of rate `1` with one mark, in its induced
filtration: there are a compensator and a discounted compensator, with `η̄_t = t ∧ T` and
`Z_t = exp (-(t ∧ T))` almost surely for all `t`. -/
theorem exists_isDiscountedCompensator_exponential {T : Ω → ℝ≥0} (hT : Measurable T) (hpos : ∀ ω, 0 < T ω)
    (hlaw : P.map (fun ω ↦ (T ω : ℝ)) = expMeasure 1) :
    ∃ η ζ : NullMeasurableSpace Ω P → Measure (ℝ≥0 × Unit),
      IsCompensatorMeasure (Ω := NullMeasurableSpace Ω P)
        ((Filtration.ofRandomMeasure (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ())
          (measurable_singlePointMeasure hT.withTop_coe measurable_const)).augmentation P)
          P.completion (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ()) η ∧
        IsDiscountedCompensator (Ω := NullMeasurableSpace Ω P)
          ((Filtration.ofRandomMeasure (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ())
            (measurable_singlePointMeasure hT.withTop_coe measurable_const)).augmentation P)
            P.completion (fun ω ↦ (T ω : WithTop ℝ≥0)) η ζ ∧
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω (Set.Ioc 0 t ×ˢ Set.univ) = (min t (T ω) : ℝ≥0) ∧
            survivalProcess ζ t ω = Real.exp (-(min t (T ω) : ℝ≥0)) := by
  classical
  letI nodeCompletionSpace : MeasurableSpace (NullMeasurableSpace Ω P) :=
    NullMeasurableSpace.instMeasurableSpace
  let τ : Ω → WithTop ℝ≥0 := fun ω => (T ω : WithTop ℝ≥0)
  let χ : Ω → Unit := fun _ => ()
  let ξ : Ω → Measure (ℝ≥0 × Unit) := singlePointMeasure τ χ
  let 𝓕₀ : Filtration ℝ≥0 m :=
    Filtration.ofRandomMeasure (singlePointMeasure (fun ω => (T ω : WithTop ℝ≥0)) fun _ => ())
      (measurable_singlePointMeasure hT.withTop_coe measurable_const)
  let 𝓕 : Filtration ℝ≥0 nodeCompletionSpace := 𝓕₀.augmentation P
  let μ : Measure (WithTop ℝ≥0 × Unit) := P.map (fun ω => (τ ω, χ ω))
  haveI nodeC10DiscExPComp : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  have hposτ : ∀ ω, 0 < τ ω := fun ω => by
    dsimp [τ]
    exact WithTop.coe_lt_coe.mpr (hpos ω)
  have hτm : Measurable τ := hT.withTop_coe
  have hχm : Measurable χ := measurable_const
  have hξ_marked_raw : IsMarkedRandomMeasure ξ :=
    isMarkedRandomMeasure_singlePointMeasure hposτ (measurable_singlePointMeasure hτm hχm)
  obtain ⟨⟨h𝓕_right, h𝓕_comp, _⟩, -⟩ :=
    isLeast_augmentation_ofRandomMeasure (P := P) hξ_marked_raw
  haveI nodeC10DiscExAugRightCont : 𝓕.IsRightContinuous := by simpa [𝓕, 𝓕₀, ξ, τ, χ] using h𝓕_right
  have h𝓕_comp' : 𝓕.IsCompleteFor P.completion := by simpa [𝓕, 𝓕₀, ξ, τ, χ] using h𝓕_comp
  have hτ_stop : IsStoppingTime 𝓕 τ := by
    have h : IsStoppingTime (𝓕₀.augmentation P) τ :=
      node_stoppingTime_augmentation_ofRandomMeasure (P := P) (τ := τ) (χ := χ) hτm hχm hposτ
    exact h
  have hadapted_iff : (∀ ω, 0 < τ ω) ∧ ∀ (t : ℝ≥0) (B : Set Unit), MeasurableSet B →
      MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} := by
    refine ⟨hposτ, ?_⟩
    intro t B _hB
    by_cases hmem : () ∈ B
    · have hBuniv : B = Set.univ := by ext x; cases x; simp [hmem]
      subst hBuniv
      have hset : {ω : NullMeasurableSpace Ω P |
          τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ (Set.univ : Set Unit)} =
          {ω : NullMeasurableSpace Ω P | τ ω ≤ (t : WithTop ℝ≥0)} := by
        ext ω; simp [χ]
      rw [hset]
      exact hτ_stop.measurableSet_le t
    · have hBempty : B = ∅ := by ext x; cases x; simp [hmem]
      subst hBempty
      have hset : {ω : NullMeasurableSpace Ω P |
          τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ (∅ : Set Unit)} = ∅ := by
        ext ω; simp
      rw [hset]
      exact @MeasurableSet.empty (NullMeasurableSpace Ω P) (𝓕 t)
  obtain ⟨η, hη⟩ :=
    (exists_isCompensatorMeasure_singlePointMeasure_iff (𝓕 := 𝓕) (P := P.completion)
      (τ := τ) (χ := χ) h𝓕_comp').mpr hadapted_iff
  obtain ⟨⟨ζ, hζ, -⟩, _huniqζ⟩ :=
    exists_isDiscountedCompensator_and_unique (𝓕 := 𝓕) (P := P.completion)
      (τ := τ) (χ := χ) (η := η) h𝓕_comp' hη
  -- identify the arbitrary compensator with the explicit one from Proposition 10.23
  obtain ⟨η₀, hη₀_meas, hη₀_zero, hη₀_fin, hη₀_comp, hη₀_formula⟩ :=
    exists_induced_compensator_singlePointMeasure (P := P) hτm hχm (Eventually.of_forall hposτ)
  have hη₀_marked : IsMarkedRandomMeasure η₀ :=
    { measurable := hη₀_meas
      measure_zero := hη₀_zero
      isBoundedlyFinite := fun ω => node_isBoundedlyFinite_of_Icc_finite (hη₀_fin ω) }
  have hη₀_compMeasure : IsCompensatorMeasure 𝓕 P.completion ξ η₀ :=
    { source := hη.source
      isMarkedRandomMeasure := hη₀_marked
      isCompensator := fun B hB _ => hη₀_comp B hB }
  have hadaptedξ : IsAdaptedMeasure 𝓕 ξ :=
    isAdaptedMeasure_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P.completion) hη
  have hintξ : IsLocallyIntegrableMeasure 𝓕 P.completion ξ :=
    isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P.completion) (τ := τ) (χ := χ)
  obtain ⟨η_univ, _, hη_univ_unique⟩ :=
    exists_isCompensatorMeasure_and_unique (𝓕 := 𝓕) (P := P.completion) (ξ := ξ)
      h𝓕_comp' hη.source hadaptedξ hintξ
  have hη_eq_η₀ : η =ᵐ[P.completion] η₀ := by
    filter_upwards [hη_univ_unique η hη, hη_univ_unique η₀ hη₀_compMeasure] with ω h1 h2
    rw [h1, h2]
  -- formula for the explicit compensator
  have hη₀_formula_T : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      η₀ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) = (min t (T ω) : ℝ≥0) := by
    filter_upwards [hη₀_formula] with ω hω t
    have h := hω t Set.univ MeasurableSet.univ
    have hint := node_eta0_integral_T (P := P) (T := T) (τ := τ) hT hlaw hpos
      (fun ω => rfl) ω t
    rw [h, show (∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ (Set.univ : Set Unit),
        (P.map (fun ω => (τ ω, χ ω)) (Set.Ici p.1 ×ˢ (Set.univ : Set Unit)))⁻¹
        ∂(P.map (fun ω => (τ ω, χ ω)))) = ENNReal.ofReal (min t (T ω) : ℝ) from by
      simpa [μ, τ, χ] using hint]
    exact (ENNReal.coe_nnreal_eq (min t (T ω))).symm
  have hη_eq_η₀_P : ∀ᵐ ω ∂P, η ω = η₀ ω := by
    unfold Filter.EventuallyEq at hη_eq_η₀
    exact hη_eq_η₀
  have hη_formula : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      η ω (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) = (min t (T ω) : ℝ≥0) := by
    filter_upwards [hη_eq_η₀_P, hη₀_formula_T] with ω h1 h2 t
    rw [h1, h2 t]
  -- formula for the discounted compensator
  have hζ_law := ae_discounted_compensator_eq_law (P := P) (τ := τ) (χ := χ) hτm hχm hη hζ
  have hζ_formula : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) =
        ENNReal.ofReal (1 - Real.exp (-(min t (T ω) : ℝ))) := by
    filter_upwards [hζ_law] with ω hω t
    rw [hω t Set.univ MeasurableSet.univ]
    simpa [μ, τ, χ] using
      node_law_T_Ioc (P := P) (T := T) (τ := τ) hT hlaw hpos (fun ω => rfl) ω t
  have hsurv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      survivalProcess ζ t ω = Real.exp (-(min t (T ω) : ℝ≥0)) := by
    filter_upwards [hζ_formula] with ω hω t
    unfold survivalProcess markProcess
    rw [hω t]
    have hx0 : (0 : ℝ) ≤ (min t (T ω) : ℝ) := by positivity
    have hexp_le : Real.exp (-(min t (T ω) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - Real.exp (-(min t (T ω) : ℝ)))]
    rw [NNReal.coe_min]
    ring
  refine ⟨η, ζ, ?_, ?_, ?_⟩
  · exact hη
  · exact hζ
  · filter_upwards [hη_formula, hsurv] with ω hηω hζω
    intro t
    exact ⟨hηω t, hζω t⟩

end DiscountedExamples

end Kallenberg.Internal.Discounted
