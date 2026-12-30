/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.DefinitionChecks
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results ([kallenberg2021], 10.24 (i), (ii), (v))

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

/-! ### Elementary facts about one-dimensional measures and their survival functions -/

/-! ### Single-point random measures -/

section SinglePoint

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

private lemma node_untopA_coe (r : ℝ≥0) : ((r : WithTop ℝ≥0)).untopA = r := by
  unfold WithTop.untopA
  rw [WithTop.untopD_coe]

private lemma node_markProcess_singlePointMeasure_eq_indicator
    (hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ))
    {B : Set S} (hB : MeasurableSet B) (s : ℝ≥0) (ω : Ω) :
    markProcess (singlePointMeasure τ χ) B s ω =
      ({ω | τ ω ≤ (s : WithTop ℝ≥0)} ∩
        {ω | τ ω < ⊤ ∧ χ ω ∈ B}).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hτpos := pos_of_singlePointMeasure_singleton_zero_eq_zero hξ.measure_zero ω
  cases hτ : τ ω with
  | top =>
      simp [markProcess, singlePointMeasure, hτ]
  | coe t =>
      have htpos : 0 < t := by
        have h := hτpos
        rw [hτ] at h
        exact WithTop.coe_lt_coe.mp (by simpa using h)
      have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((t, χ ω)) := by
        rw [singlePointMeasure, hτ]
        simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
      have hmeasE : MeasurableSet (Set.Ioc 0 s ×ˢ B) := measurableSet_Ioc.prod hB
      have hval : markProcess (singlePointMeasure τ χ) B s ω =
          if t ≤ s ∧ χ ω ∈ B then (1 : ℝ) else 0 := by
        rw [markProcess, hdirac, Measure.dirac_apply' _ hmeasE]
        by_cases hmem : (t, χ ω) ∈ Set.Ioc 0 s ×ˢ B
        · have hts : t ≤ s ∧ χ ω ∈ B := ⟨hmem.1.2, hmem.2⟩
          rw [Set.indicator_of_mem hmem]
          simp [hts]
        · have hnot : ¬ (t ≤ s ∧ χ ω ∈ B) := fun hc ↦
            hmem ⟨⟨htpos, hc.1⟩, hc.2⟩
          rw [Set.indicator_of_notMem hmem]
          simp [hnot]
      rw [hval]
      by_cases h : t ≤ s ∧ χ ω ∈ B
      · have hmemset : ω ∈ {ω | τ ω ≤ (s : WithTop ℝ≥0)} ∩
            {ω | τ ω < ⊤ ∧ χ ω ∈ B} := by
          refine ⟨?_, ?_⟩
          · rw [Set.mem_ofPred_eq, hτ]
            exact WithTop.coe_le_coe.mpr h.1
          · rw [Set.mem_ofPred_eq, hτ]
            exact ⟨WithTop.coe_lt_top t, h.2⟩
        rw [Set.indicator_of_mem hmemset]
        simp [h]
      · have hmemset : ω ∉ {ω | τ ω ≤ (s : WithTop ℝ≥0)} ∩
            {ω | τ ω < ⊤ ∧ χ ω ∈ B} := by
          intro hc
          apply h
          constructor
          · have hle : τ ω ≤ (s : WithTop ℝ≥0) := by simpa using hc.1
            rw [hτ] at hle
            exact WithTop.coe_le_coe.mp hle
          · exact hc.2.2
        rw [Set.indicator_of_notMem hmemset]
        simp [h]

private lemma node_measurableSet_le_singlePointMeasure
    (hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ)) (r : ℝ≥0) :
    MeasurableSet {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by
  classical
  let f : Ω → ℝ≥0∞ := fun ω => singlePointMeasure τ χ ω (Set.Ioc 0 r ×ˢ (Set.univ : Set S))
  have hf : Measurable f :=
    (Measure.measurable_measure.mp hξ.measurable) _ (measurableSet_Ioc.prod MeasurableSet.univ)
  have heq : {ω | τ ω ≤ (r : WithTop ℝ≥0)} = f ⁻¹' {1} := by
    ext ω
    change (τ ω ≤ (r : WithTop ℝ≥0)) ↔ f ω = 1
    have hτpos := pos_of_singlePointMeasure_singleton_zero_eq_zero hξ.measure_zero ω
    cases hτ : τ ω with
    | top =>
        have hnot : ¬ ((⊤ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)) := by
          intro h
          exact (not_lt_of_ge h) (WithTop.coe_lt_top r)
        have hfval : f ω = 0 := by
          simp [f, singlePointMeasure, hτ]
        rw [hfval]
        exact ⟨fun h => (hnot h).elim, fun h => (zero_ne_one h).elim⟩
    | coe t =>
        have htpos : 0 < t := by
          have h := hτpos
          rw [hτ] at h
          exact WithTop.coe_lt_coe.mp (by simpa using h)
        have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((t, χ ω)) := by
          rw [singlePointMeasure, hτ]
          simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
        have hmem : ((t, χ ω) ∈ Set.Ioc 0 r ×ˢ (Set.univ : Set S)) ↔ t ≤ r := by
          simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨htpos, h⟩⟩
        have hfval : f ω = if t ≤ r then 1 else 0 := by
          dsimp [f]
          rw [hdirac, Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
          by_cases h : t ≤ r
          · have hmem' : (t, χ ω) ∈ Set.Ioc 0 r ×ˢ (Set.univ : Set S) := hmem.mpr h
            rw [Set.indicator_of_mem hmem']
            simp [h]
          · have hmem' : (t, χ ω) ∉ Set.Ioc 0 r ×ˢ (Set.univ : Set S) :=
              fun hc => h (hmem.mp hc)
            rw [Set.indicator_of_notMem hmem']
            simp [h]
        rw [hfval]
        simp only [WithTop.coe_le_coe]
        by_cases h : t ≤ r <;> simp [h]
  rw [heq]
  exact hf (measurableSet_singleton 1)

private lemma node_measurable_τ
    (hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ)) :
    Measurable τ := by
  classical
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap τ (borel (WithTop ℝ≥0)) ≤ _
  rw [borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro - ⟨s, ⟨u, rfl⟩, rfl⟩
  change MeasurableSet {ω | τ ω ≤ u}
  cases u with
  | top => simp
  | coe r => exact node_measurableSet_le_singlePointMeasure hξ r

private lemma node_measurableSet_lt_top_and_mem
    (hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ))
    {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet {ω | τ ω < ⊤ ∧ χ ω ∈ B} := by
  classical
  have hmeas : Measurable fun ω => singlePointMeasure τ χ ω ((Set.univ : Set ℝ≥0) ×ˢ B) :=
    (Measure.measurable_measure.mp hξ.measurable) _ (MeasurableSet.univ.prod hB)
  have heq : {ω | τ ω < ⊤ ∧ χ ω ∈ B} =
      (fun ω => singlePointMeasure τ χ ω ((Set.univ : Set ℝ≥0) ×ˢ B)) ⁻¹' {1} := by
    ext ω
    change (τ ω < ⊤ ∧ χ ω ∈ B) ↔
      singlePointMeasure τ χ ω ((Set.univ : Set ℝ≥0) ×ˢ B) = 1
    cases hτ : τ ω with
    | top =>
        have hfval : singlePointMeasure τ χ ω ((Set.univ : Set ℝ≥0) ×ˢ B) = 0 := by
          simp [singlePointMeasure, hτ]
        rw [hfval]
        simp
    | coe t =>
        have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((t, χ ω)) := by
          rw [singlePointMeasure, hτ]
          simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
        have hmem : ((t, χ ω) ∈ (Set.univ : Set ℝ≥0) ×ˢ B) ↔ χ ω ∈ B := by
          simp
        have hfval : singlePointMeasure τ χ ω ((Set.univ : Set ℝ≥0) ×ˢ B) =
            if χ ω ∈ B then 1 else 0 := by
          rw [hdirac, Measure.dirac_apply' _ (MeasurableSet.univ.prod hB)]
          by_cases h : χ ω ∈ B
          · rw [Set.indicator_of_mem (hmem.mpr h)]
            simp [h]
          · rw [Set.indicator_of_notMem (fun hc => h (hmem.mp hc))]
            simp [h]
        rw [hfval]
        simp only [WithTop.coe_lt_top, true_and]
        by_cases h : χ ω ∈ B <;> simp [h]
  rw [heq]
  exact hmeas (measurableSet_singleton 1)

private lemma node_markProcess_singlePointMeasure_le
    (hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ))
    {B : Set S} (hB : MeasurableSet B) (s : ℝ≥0) (ω : Ω) :
    markProcess (singlePointMeasure τ χ) B s ω ≤
      ({ω | τ ω < ⊤}.indicator fun _ => (1 : ℝ)) ω := by
  classical
  rw [node_markProcess_singlePointMeasure_eq_indicator hξ hB s ω]
  by_cases h : ω ∈ {ω | τ ω ≤ (s : WithTop ℝ≥0)} ∩ {ω | τ ω < ⊤ ∧ χ ω ∈ B}
  · have hlt : ω ∈ {ω | τ ω < ⊤} := h.2.1
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hlt]
  · by_cases hlt : ω ∈ {ω | τ ω < ⊤}
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem hlt]
      norm_num
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hlt]

end SinglePoint

/-! ### Total mass of a compensator measure -/

section CompensatorMass

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

omit [LocalizedSpace S] in
private lemma node_ofReal_markProcess_eq (hη : IsMarkedRandomMeasure η)
    {B : Set S} (hb : Bornology.IsBounded B) (t : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (markProcess η B t ω) = η ω (Set.Ioc 0 t ×ˢ B) := by
  have hbd : Bornology.IsBounded (Set.Ioc 0 t ×ˢ B) :=
    (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hb
  have hfin : η ω (Set.Ioc 0 t ×ˢ B) < ∞ := by
    exact @Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (ℝ≥0 × S) _ _ (η ω)
      (hη.isBoundedlyFinite ω) (Set.Ioc 0 t ×ˢ B) hbd
  rw [markProcess]
  exact ENNReal.ofReal_toReal (ne_of_lt hfin)

private lemma node_measurable_of_isStoppingTime {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) : Measurable[m] ρ := by
  classical
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ρ (borel (WithTop ℝ≥0)) ≤ m
  rw [borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro - ⟨s, ⟨u, rfl⟩, rfl⟩
  change MeasurableSet[m] {ω | ρ ω ≤ u}
  cases u with
  | top => simp
  | coe t =>
      exact (𝓕.le t) _ (hρ t)

omit [LocalizedSpace S] in
private lemma node_lintegral_Ioc_le
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (t : ℝ≥0) :
    ∫⁻ ω, η ω (Set.Ioc 0 t ×ˢ B) ∂P ≤ P {ω | τ ω < ⊤} := by
  let M : ℝ≥0 → Ω → ℝ := fun s ω =>
    markProcess (singlePointMeasure τ χ) B s ω - markProcess η B s ω
  have hcomp := hη.isCompensator B hB hb
  have hMloc : IsLocalMartingale 𝓕 P M := by
    simpa [M] using hcomp.isLocalMartingale
  obtain ⟨ρ, hρ, hMart⟩ := hMloc.exists_localizing
  have hM0 : M 0 = fun _ => 0 := by
    funext ω
    simp [M, markProcess]
  let tn : ℕ → Ω → ℝ≥0 := fun n ω => (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
  let Xn : ℕ → Ω → ℝ := fun n ω => markProcess (singlePointMeasure τ χ) B (tn n ω) ω
  let An : ℕ → Ω → ℝ := fun n ω => markProcess η B (tn n ω) ω
  have hstop_zero : ∀ n : ℕ, ∫ ω, stoppedProcess M (ρ n) t ω ∂P = 0 := by
    intro n
    have hF_zero : ∫ ω, (stoppedProcess M (ρ n) t ω - M 0 ω) ∂P = 0 := by
      have hmean : ∫ ω, (stoppedProcess M (ρ n) t ω - M 0 ω) ∂P =
          ∫ ω, (stoppedProcess M (ρ n) 0 ω - M 0 ω) ∂P := by
        calc
          ∫ ω, (stoppedProcess M (ρ n) t ω - M 0 ω) ∂P
              = ∫ ω, (P[(fun ω => stoppedProcess M (ρ n) t ω - M 0 ω) | 𝓕 0]) ω ∂P :=
                (integral_condExp (𝓕.le 0)
                  (f := fun ω => stoppedProcess M (ρ n) t ω - M 0 ω)).symm
          _ = ∫ ω, (stoppedProcess M (ρ n) 0 ω - M 0 ω) ∂P := by
                apply integral_congr_ae
                exact (hMart n).condExp_ae_eq (show (0 : ℝ≥0) ≤ t from bot_le)
      rw [hmean]
      have hzero : (fun ω => stoppedProcess M (ρ n) 0 ω - M 0 ω) = fun _ => 0 := by
        funext ω
        have hmin : min ((0 : ℝ≥0) : WithTop ℝ≥0) (ρ n ω) =
            ((0 : ℝ≥0) : WithTop ℝ≥0) := min_eq_left bot_le
        have h1 : stoppedProcess M (ρ n) 0 ω = M 0 ω := by
          rw [stoppedProcess, hmin, node_untopA_coe]
        rw [h1, sub_self]
      rw [hzero]
      simp
    simpa [hM0] using hF_zero
  have hdiff_eq : ∀ n : ℕ, (fun ω => stoppedProcess M (ρ n) t ω) = fun ω => Xn n ω - An n ω := by
    intro n
    funext ω
    rfl
  have htn_meas : ∀ n : ℕ, Measurable (tn n) := by
    intro n
    have hρn_meas : Measurable[m] (ρ n) :=
      node_measurable_of_isStoppingTime (hρ.isStoppingTime n)
    have hmin : Measurable[m] fun ω => min (t : WithTop ℝ≥0) (ρ n ω) :=
      measurable_const.min hρn_meas
    exact hmin.untopA
  have hXn_meas : ∀ n : ℕ, Measurable (Xn n) := by
    intro n
    have hset1 : MeasurableSet {ω | τ ω ≤ (tn n ω : WithTop ℝ≥0)} :=
      measurableSet_le (node_measurable_τ hη.source) ((htn_meas n).withTop_coe)
    have hset2 : MeasurableSet {ω | τ ω < ⊤ ∧ χ ω ∈ B} :=
      node_measurableSet_lt_top_and_mem hη.source hB
    have hXn_eq : Xn n = ({ω | τ ω ≤ (tn n ω : WithTop ℝ≥0)} ∩
        {ω | τ ω < ⊤ ∧ χ ω ∈ B}).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      exact node_markProcess_singlePointMeasure_eq_indicator hη.source hB (tn n ω) ω
    rw [hXn_eq]
    exact measurable_const.indicator (hset1.inter hset2)
  have hAn_meas : ∀ n : ℕ, Measurable (An n) := by
    intro n
    have hprog : IsStronglyProgressive 𝓕 (markProcess η B) :=
      hcomp.isPredictable.isStronglyProgressive
    have hstrong : StronglyMeasurable (stoppedProcess (markProcess η B) (ρ n) t) :=
      hprog.stronglyMeasurable_stoppedProcess (hρ.isStoppingTime n) t
    exact hstrong.measurable
  have hXn_int : ∀ n : ℕ, Integrable (Xn n) P := by
    intro n
    have hbound : ∀ᵐ ω ∂P, ‖Xn n ω‖ ≤ 1 := by
      filter_upwards with ω
      have hval : Xn n ω = ({ω | τ ω ≤ (tn n ω : WithTop ℝ≥0)} ∩
          {ω | τ ω < ⊤ ∧ χ ω ∈ B}).indicator (fun _ => (1 : ℝ)) ω :=
        node_markProcess_singlePointMeasure_eq_indicator hη.source hB (tn n ω) ω
      rw [hval]
      by_cases h : ω ∈ {ω | τ ω ≤ (tn n ω : WithTop ℝ≥0)} ∩ {ω | τ ω < ⊤ ∧ χ ω ∈ B}
      · rw [Set.indicator_of_mem h]
        norm_num
      · rw [Set.indicator_of_notMem h]
        norm_num
    exact Integrable.of_bound (hXn_meas n).aestronglyMeasurable 1 hbound
  have hAn_int : ∀ n : ℕ, Integrable (An n) P := by
    intro n
    have hFint := (hMart n).integrable t
    have hMn_int : Integrable (fun ω => stoppedProcess M (ρ n) t ω) P := by
      have hfun : (fun ω => stoppedProcess M (ρ n) t ω - M 0 ω) =
          fun ω => stoppedProcess M (ρ n) t ω := by
        funext ω; simp [hM0]
      rwa [hfun] at hFint
    have hdiff_int : Integrable (fun ω => Xn n ω - An n ω) P := by
      rwa [hdiff_eq n] at hMn_int
    have hsub_int := (hXn_int n).sub hdiff_int
    have hEq : (Xn n - fun ω => Xn n ω - An n ω) = An n := by
      funext ω
      change Xn n ω - (Xn n ω - An n ω) = An n ω
      ring
    rw [hEq] at hsub_int
    exact hsub_int
  have hAn_eq_Xn : ∀ n : ℕ, ∫ ω, An n ω ∂P = ∫ ω, Xn n ω ∂P := by
    intro n
    have hsub_zero : ∫ ω, (Xn n ω - An n ω) ∂P = 0 := by
      rw [← hdiff_eq n]
      exact hstop_zero n
    have hsub := integral_sub (hXn_int n) (hAn_int n)
    have : ∫ ω, Xn n ω ∂P - ∫ ω, An n ω ∂P = 0 := by
      rw [← hsub]
      exact hsub_zero
    linarith
  have hAn_le : ∀ n : ℕ, ∫ ω, An n ω ∂P ≤ P.real {ω | τ ω < ⊤} := by
    intro n
    have hτ_meas : Measurable τ := node_measurable_τ hη.source
    have hset_lt : MeasurableSet {ω | τ ω < ⊤} :=
      hτ_meas measurableSet_Iio
    let I : Ω → ℝ := {ω | τ ω < ⊤}.indicator fun _ => (1 : ℝ)
    have hI_int : Integrable I P := by
      refine Integrable.of_bound (measurable_const.indicator hset_lt).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases h : ω ∈ {ω | τ ω < ⊤}
      · simp [I, Set.indicator_of_mem h]
      · simp [I, Set.indicator_of_notMem h]
    have hXn_le_I : Xn n ≤ I := fun ω =>
      node_markProcess_singlePointMeasure_le hη.source hB (tn n ω) ω
    have hle := integral_mono (hXn_int n) hI_int hXn_le_I
    have hI_int_eq : ∫ ω, I ω ∂P = P.real {ω | τ ω < ⊤} := by
      rw [show I = ({ω | τ ω < ⊤}.indicator fun _ => (1 : ℝ)) from rfl,
        integral_indicator hset_lt, setIntegral_const]
      simp
    rw [hAn_eq_Xn n]
    exact hle.trans hI_int_eq.le
  have hlin_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (An n ω) ∂P ≤ P {ω | τ ω < ⊤} := by
    intro n
    have hAn_nonneg : 0 ≤ᵐ[P] An n := by
      filter_upwards with ω
      have hzeroA : markProcess η B 0 ω = 0 := by simp [markProcess]
      have hmono := hcomp.isIncreasingProcess.mono ω (show (0 : ℝ≥0) ≤ tn n ω from bot_le)
      simpa [An, hzeroA] using hmono
    rw [← ofReal_integral_eq_lintegral_ofReal (hAn_int n) hAn_nonneg]
    have h1 : ENNReal.ofReal (∫ ω, An n ω ∂P) ≤ ENNReal.ofReal (P.real {ω | τ ω < ⊤}) :=
      ENNReal.ofReal_le_ofReal (hAn_le n)
    refine h1.trans ?_
    rw [Measure.real]
    exact le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P {ω | τ ω < ⊤}))
  have hmono_f : ∀ᵐ ω ∂P, Monotone fun n : ℕ => ENNReal.ofReal (An n ω) := by
    have hmono_tn : ∀ᵐ ω ∂P, Monotone fun n : ℕ => tn n ω := by
      filter_upwards [hρ.mono] with ω hmonoρ
      intro m n hmn
      have hminle : min (t : WithTop ℝ≥0) (ρ m ω) ≤ min (t : WithTop ℝ≥0) (ρ n ω) :=
        min_le_min le_rfl (hmonoρ hmn)
      have hne : min (t : WithTop ℝ≥0) (ρ n ω) ≠ ⊤ := by
        intro htop
        have := min_le_left (t : WithTop ℝ≥0) (ρ n ω)
        rw [htop] at this
        exact WithTop.not_top_le_coe t this
      have hle := WithTop.untopD_mono (a := Classical.arbitrary ℝ≥0) hne hminle
      simpa [WithTop.untopA, tn] using hle
    filter_upwards [hmono_tn] with ω hmonoω
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (hcomp.isIncreasingProcess.mono ω (hmonoω hmn))
  have htn_eq_t : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, tn n ω = t := by
    filter_upwards [hρ.tendsto_top] with ω hω
    have hmem : Set.Ioi (t : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
      Ioi_mem_nhds (WithTop.coe_lt_top t)
    filter_upwards [hω.eventually hmem] with n hn
    have hmin : min (t : WithTop ℝ≥0) (ρ n ω) = (t : WithTop ℝ≥0) := min_eq_left hn.le
    rw [show tn n ω = (min (t : WithTop ℝ≥0) (ρ n ω)).untopA from rfl, hmin, node_untopA_coe]
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (An n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (markProcess η B t ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ hmono_f ?_
    · intro n
      exact (hAn_meas n).ennreal_ofReal.aemeasurable
    · filter_upwards [htn_eq_t] with ω hω
      have hconst : ∀ᶠ n in atTop, ENNReal.ofReal (An n ω) =
          ENNReal.ofReal (markProcess η B t ω) := by
        filter_upwards [hω] with n hn
        simp [An, hn]
      have hconst' : ∀ᶠ n in atTop, ENNReal.ofReal (markProcess η B t ω) =
          ENNReal.ofReal (An n ω) := hconst.mono fun n hn => hn.symm
      exact Filter.Tendsto.congr' hconst' tendsto_const_nhds
  have hle_t : ∫⁻ ω, ENNReal.ofReal (markProcess η B t ω) ∂P ≤ P {ω | τ ω < ⊤} :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hlin_le)
  have hconvert : ∫⁻ ω, ENNReal.ofReal (markProcess η B t ω) ∂P =
      ∫⁻ ω, η ω (Set.Ioc 0 t ×ˢ B) ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    exact node_ofReal_markProcess_eq hη.isMarkedRandomMeasure hb t ω
  rwa [hconvert] at hle_t

/-- [kallenberg2021], Theorem 10.24: the total mass of the compensator `η` of an adapted pair
`(τ, χ)` has expectation at most the probability that `τ` is finite; in particular `η` is almost
surely finite. -/
theorem lintegral_compensatorMeasure_univ_le
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    ∫⁻ ω, η ω Set.univ ∂P ≤ P {ω | τ ω < ⊤} ∧ P {ω | τ ω < ⊤} ≤ 1 := by
  constructor
  · let K : ℕ → Set S := fun n => LocalizedSpace.seq S n
    have hKmeas : ∀ n, MeasurableSet (K n) := fun n => LocalizedSpace.measurableSet_seq n
    have hKbdd : ∀ n, Bornology.IsBounded (K n) := fun n => LocalizedSpace.isBounded_seq n
    have hle_jn : ∀ (j n : ℕ), ∫⁻ ω, η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ K n) ∂P ≤ P {ω | τ ω < ⊤} := by
      intro j n
      exact node_lintegral_Ioc_le hη (hKmeas n) (hKbdd n) (j : ℝ≥0)
    have hstep_n : ∀ j : ℕ, ∫⁻ ω, η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S)) ∂P ≤
        P {ω | τ ω < ⊤} := by
      intro j
      let f : ℕ → Ω → ℝ≥0∞ := fun n ω => η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ K n)
      have hf_meas : ∀ n, Measurable (f n) := fun n =>
        (Measure.measurable_measure.mp hη.isMarkedRandomMeasure.measurable) _
          (measurableSet_Ioc.prod (hKmeas n))
      have hf_mono : Monotone f := by
        intro m n hmn ω
        exact measure_mono (Set.prod_mono_right (LocalizedSpace.monotone_seq hmn))
      have hsup : (fun ω => ⨆ n, f n ω) = fun ω =>
          η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S)) := by
        funext ω
        have hmonoω : Monotone fun n : ℕ => Set.Ioc 0 (j : ℝ≥0) ×ˢ K n :=
          fun m n hmn => Set.prod_mono_right (LocalizedSpace.monotone_seq hmn)
        have hunion : (⋃ n, Set.Ioc 0 (j : ℝ≥0) ×ˢ K n) =
            Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S) := by
          rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
        rw [← hunion]
        exact (hmonoω.measure_iUnion (μ := η ω)).symm
      calc
        ∫⁻ ω, η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S)) ∂P
            = ∫⁻ ω, ⨆ n, f n ω ∂P := by rw [hsup]
        _ = ⨆ n, ∫⁻ ω, f n ω ∂P := lintegral_iSup hf_meas hf_mono
        _ ≤ P {ω | τ ω < ⊤} := iSup_le (hle_jn j)
    let g : ℕ → Ω → ℝ≥0∞ := fun j ω => η ω (Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S))
    have hg_meas : ∀ j, Measurable (g j) := fun j =>
      (Measure.measurable_measure.mp hη.isMarkedRandomMeasure.measurable) _
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hg_mono : Monotone g := by
      intro m n hmn ω
      exact measure_mono (Set.prod_mono_left
        (Set.Ioc_subset_Ioc_right (by exact_mod_cast hmn)))
    have hsup : (fun ω => ⨆ j, g j ω) = fun ω => η ω Set.univ := by
      funext ω
      have hmonoω : Monotone fun j : ℕ => Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S) :=
        fun m n hmn => Set.prod_mono_left
          (Set.Ioc_subset_Ioc_right (by exact_mod_cast hmn))
      have hunion : (⋃ j : ℕ, Set.Ioc 0 (j : ℝ≥0) ×ˢ (Set.univ : Set S)) =
          Set.univ \ ({0} ×ˢ (Set.univ : Set S)) := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, hp0, hple⟩
          refine ⟨trivial, ?_⟩
          intro h0
          rw [h0] at hp0
          exact (lt_irrefl (0 : ℝ≥0) hp0)
        · rintro ⟨-, hpne⟩
          have hp0 : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hpne)
          obtain ⟨j, hj⟩ := exists_nat_gt (p.1 : ℝ)
          refine ⟨j, hp0, ?_⟩
          exact_mod_cast hj.le
      have hmeas_int : η ω (Set.univ ∩ ({0} ×ˢ (Set.univ : Set S))) = 0 := by
        simpa using hη.isMarkedRandomMeasure.measure_zero ω
      rw [← hmonoω.measure_iUnion (μ := η ω)]
      rw [hunion]
      exact measure_sdiff_null' hmeas_int
    calc
      ∫⁻ ω, η ω Set.univ ∂P = ∫⁻ ω, ⨆ j, g j ω ∂P := by rw [hsup]
      _ = ⨆ j, ∫⁻ ω, g j ω ∂P := lintegral_iSup hg_meas hg_mono
      _ ≤ P {ω | τ ω < ⊤} := iSup_le hstep_n
  · calc
      P {ω | τ ω < ⊤} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ

/-- [kallenberg2021], Theorem 10.24: the compensator `η` of an adapted pair `(τ, χ)` is almost
surely finite on the whole space. -/
theorem ae_compensatorMeasure_univ_lt_top
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    ∀ᵐ ω ∂P, η ω Set.univ < ∞ := by
  have h := (lintegral_compensatorMeasure_univ_le hη).1
  have hP : P {ω | τ ω < ⊤} ≤ 1 := (lintegral_compensatorMeasure_univ_le hη).2
  have hlt : ∫⁻ ω, η ω Set.univ ∂P < ∞ := lt_of_le_of_lt (h.trans hP) ENNReal.one_lt_top
  have hmeas : Measurable fun ω => η ω Set.univ :=
    (Measure.measurable_measure.mp hη.isMarkedRandomMeasure.measurable) _ MeasurableSet.univ
  exact ae_lt_top hmeas (ne_of_lt hlt)

end CompensatorMass

/-! ### Uniqueness for the linear Volterra equation -/

section VolterraUniqueness

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

private lemma node_exists_Ioc_measure_le_half (T : ℝ≥0) :
    ∃ ε : ℝ≥0, 0 < ε ∧ a (Set.Ioc T (T + ε)) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have he_pos : ∀ n, 0 < e n := by
    intro n
    dsimp [e]
    have : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    positivity
  have he_anti : Antitone e := antitone_one_div_natCast_add_one
  have he_lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hanti : Antitone fun n => Set.Ioc T (T + e n) := fun m n hmn =>
    Set.Ioc_subset_Ioc_right (add_le_add_right (he_anti hmn) T)
  have hinter : (⋂ n, Set.Ioc T (T + e n)) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hTy : T < y := (hy 0).1
    have hlim : Tendsto (fun n => T + e n) atTop (𝓝 T) := by
      simpa using tendsto_const_nhds.add he_lim
    have hev : ∀ᶠ n in atTop, T + e n < y := hlim.eventually (Iio_mem_nhds hTy)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact not_lt_of_ge (hy N).2 (hN N le_rfl)
  have hmeas_lim : Tendsto (fun n => a (Set.Ioc T (T + e n))) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := a)
      (s := fun n => Set.Ioc T (T + e n))
      (fun n => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top a _⟩
    simpa [Function.comp_def, hinter] using h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 : ℝ) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  have hev : ∀ᶠ n in atTop, a (Set.Ioc T (T + e n)) < ENNReal.ofReal (1 / 2 : ℝ) :=
    hmeas_lim.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨e N, he_pos N, le_of_lt (hN N le_rfl)⟩

private lemma node_bddAbove_abs_Icc {d : ℝ≥0 → ℝ} (hd : IsCadlag d) (T ε : ℝ≥0) :
    BddAbove {x : ℝ | ∃ t ∈ Set.Icc T (T + ε), x = |d t|} := by
  have hcomp : IsCompact (Set.Icc T (T + ε)) := isCompact_Icc
  have hb : Bornology.IsBounded (d '' Set.Icc T (T + ε)) :=
    isBounded_image_of_isCadlag_of_isCompact hd hcomp
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  have hx : d t ∈ Metric.closedBall (0 : ℝ) r := hr ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  exact hx

/-- [kallenberg2021], Theorem 10.24: uniqueness for the linear equation
`d t = - ∫_{(0, t]} d_{s-} da_s`, for a finite measure `a` on `ℝ≥0` and a càdlàg path `d`. -/
theorem eq_zero_of_cadlag_eq_neg_integral_leftLim (d : ℝ≥0 → ℝ) (hd : IsCadlag d)
    (hd_eq : ∀ t, d t = - ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a) :
    d = 0 := by
  classical
  let A : Set ℝ≥0 := {t | d t ≠ 0}
  by_cases hAempty : A = ∅
  · funext t
    by_contra ht
    have htA : t ∈ A := ht
    rw [hAempty] at htA
    exact htA
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
  let T : ℝ≥0 := sInf A
  have hzero_lt_T : ∀ t, t < T → d t = 0 := by
    intro t ht
    by_contra hdne
    have hle : T ≤ t := csInf_le' (show t ∈ A from hdne)
    exact not_lt_of_ge hle ht
  have hleft_zero : ∀ s ∈ Set.Ioc 0 T, Function.leftLim d s = 0 := by
    intro s hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    apply leftLim_eq_of_tendsto
    have hev : ∀ᶠ r in 𝓝[<] s, d r = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hzero_lt_T r (lt_of_lt_of_le hr hs.2)
    exact Filter.Tendsto.congr' (hev.mono fun r hr => hr.symm) tendsto_const_nhds
  have hdT : d T = 0 := by
    rw [hd_eq T]
    have hint_zero : ∫ s in Set.Ioc 0 T, Function.leftLim d s ∂a = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => hleft_zero s hs)]
      simp
    rw [hint_zero, neg_zero]
  have hT_not_mem : T ∉ A := by
    intro hmem
    exact hmem hdT
  obtain ⟨ε, hεpos, hεmeasure⟩ := node_exists_Ioc_measure_le_half (a := a) T
  let B : Set ℝ := {x : ℝ | ∃ t ∈ Set.Icc T (T + ε), x = |d t|}
  have hB_bdd : BddAbove B := node_bddAbove_abs_Icc hd T ε
  let C : ℝ := sSup B
  have hBnonempty : B.Nonempty := by
    refine ⟨|d T|, T, ⟨le_rfl, le_add_right le_rfl⟩, rfl⟩
  have hC_ub : ∀ t ∈ Set.Icc T (T + ε), |d t| ≤ C := by
    intro t ht
    exact le_csSup hB_bdd ⟨t, ht, rfl⟩
  have hC_nonneg : 0 ≤ C := by
    have h := hC_ub T ⟨le_rfl, le_add_right le_rfl⟩
    exact le_trans (abs_nonneg _) h
  have hleft_le_C : ∀ s ∈ Set.Ioc T (T + ε), |Function.leftLim d s| ≤ C := by
    intro s hs
    have hTs : T < s := hs.1
    have hsle : s ≤ T + ε := hs.2
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, hTs⟩
    have htend : Tendsto (fun r => |d r|) (𝓝[<] s) (𝓝 |Function.leftLim d s|) :=
      (continuous_abs.tendsto _).comp (hd.tendsto_nhdsLT_leftLim s)
    apply le_of_tendsto htend
    filter_upwards [Ioo_mem_nhdsLT hTs] with r hr
    exact hC_ub r ⟨hr.1.le, hr.2.le.trans hsle⟩
  have hIoc_eq : ∀ t ∈ Set.Icc T (T + ε),
      ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a =
        ∫ s in Set.Ioc T t, Function.leftLim d s ∂a := by
    intro t ht
    have hcongr : ∀ x ∈ Set.Ioc 0 t, Function.leftLim d x =
        (Set.Ioc T t).indicator (Function.leftLim d) x := by
      intro x hx
      by_cases hxT : x ≤ T
      · have hx0T : x ∈ Set.Ioc 0 T := ⟨hx.1, hxT⟩
        have hnot : x ∉ Set.Ioc T t := by
          simp only [Set.mem_Ioc]
          exact fun h => not_lt_of_ge hxT h.1
        simp [Set.indicator_of_notMem hnot, hleft_zero x hx0T]
      · have hxT' : T < x := lt_of_not_ge hxT
        have hmem : x ∈ Set.Ioc T t := ⟨hxT', hx.2⟩
        simp [Set.indicator_of_mem hmem]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    have hfun : (Set.Ioc 0 t).indicator ((Set.Ioc T t).indicator (Function.leftLim d)) =
        (Set.Ioc T t).indicator (Function.leftLim d) := by
      funext x
      by_cases hx : x ∈ Set.Ioc T t
      · have hx0 : x ∈ Set.Ioc 0 t := ⟨bot_le.trans_lt hx.1, hx.2⟩
        simp [Set.indicator_of_mem hx0, Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hfun, integral_indicator measurableSet_Ioc]
  have hC_le_half : C ≤ C / 2 := by
    apply csSup_le hBnonempty
    rintro x ⟨t, ht, rfl⟩
    have hTle : T ≤ t := ht.1
    have htle : t ≤ T + ε := ht.2
    have hint_eq : ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a =
        ∫ s in Set.Ioc T t, Function.leftLim d s ∂a := hIoc_eq t ht
    have hdt : d t = - ∫ s in Set.Ioc T t, Function.leftLim d s ∂a := by
      rw [hd_eq t, hint_eq]
    have hnorm : |d t| = ‖∫ s in Set.Ioc T t, Function.leftLim d s ∂a‖ := by
      rw [hdt, abs_neg, Real.norm_eq_abs]
    have hfin_t : a (Set.Ioc T t) < ∞ := measure_lt_top a _
    have hbound : ∀ s ∈ Set.Ioc T t, ‖Function.leftLim d s‖ ≤ C := by
      intro s hs
      have hs' : s ∈ Set.Ioc T (T + ε) := ⟨hs.1, hs.2.trans htle⟩
      exact (Real.norm_eq_abs _).trans_le (hleft_le_C s hs')
    have hle1 : |d t| ≤ C * a.real (Set.Ioc T t) := by
      rw [hnorm]
      exact norm_setIntegral_le_of_norm_le_const hfin_t hbound
    have hsub : a (Set.Ioc T t) ≤ a (Set.Ioc T (T + ε)) :=
      measure_mono (Set.Ioc_subset_Ioc_right htle)
    have hreal_le : a.real (Set.Ioc T t) ≤ 1 / 2 := by
      have h1 : a.real (Set.Ioc T t) ≤ a.real (Set.Ioc T (T + ε)) := by
        have hne_top : a (Set.Ioc T (T + ε)) ≠ ∞ := measure_ne_top a _
        exact (ENNReal.toReal_le_toReal (measure_ne_top a _) hne_top).mpr hsub
      have h2 : a.real (Set.Ioc T (T + ε)) ≤ 1 / 2 := by
        have hne_top : ENNReal.ofReal (1 / 2 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
        have h3 := (ENNReal.toReal_le_toReal (measure_ne_top a _) hne_top).mpr hεmeasure
        simpa [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h3
      exact h1.trans h2
    have hmul : C * a.real (Set.Ioc T t) ≤ C * (1 / 2) :=
      mul_le_mul_of_nonneg_left hreal_le hC_nonneg
    linarith
  have hC_zero : C = 0 := by linarith
  have hzero_Icc : ∀ t ∈ Set.Icc T (T + ε), d t = 0 := by
    intro t ht
    have h := hC_ub t ht
    rw [hC_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hlower : T + ε ≤ T := by
    apply le_csInf hAne
    intro t ht
    by_contra hlt
    have htle : t ≤ T + ε := le_of_lt (lt_of_not_ge hlt)
    have htT : T ≤ t := csInf_le' ht
    have hd0 := hzero_Icc t ⟨htT, htle⟩
    exact ht hd0
  exfalso
  exact (not_lt_of_ge hlower) (lt_add_of_pos_right T hεpos)

end VolterraUniqueness

/-! ### Measurability and integrability of càdlàg paths and their left limits -/

section CadlagMeasurability

private lemma node_abs_leftLim_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0} {r : ℝ}
    (hbound : ∀ s ∈ Set.Icc 0 t, |f s| ≤ r) :
    ∀ s ∈ Set.Ioc 0 t, |Function.leftLim f s| ≤ r := by
  intro s hs
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
  have htend : Tendsto (fun x : ℝ≥0 => |f x|) (𝓝[<] s)
      (𝓝 |Function.leftLim f s|) :=
    (continuous_abs.tendsto _).comp (hf.tendsto_nhdsLT_leftLim s)
  apply le_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsLT hs.1] with x hx
  exact hbound x ⟨hx.1.le, hx.2.le.trans hs.2⟩

private lemma node_integrableOn_leftLim_of_isCadlag {a : Measure ℝ≥0} [IsFiniteMeasure a]
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    IntegrableOn (Function.leftLim f) (Set.Ioc 0 t) a := by
  have hbdd : BddAbove {x : ℝ | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, x = |f s|} := by
    simpa using node_bddAbove_abs_Icc hf 0 t
  obtain ⟨r, hr⟩ := hbdd
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, |f s| ≤ r := fun s hs =>
    hr (show |f s| ∈ {x : ℝ | ∃ s ∈ Set.Icc (0 : ℝ≥0) t, x = |f s|} from ⟨s, hs, rfl⟩)
  have hleft_bound : ∀ s ∈ Set.Ioc 0 t, |Function.leftLim f s| ≤ r :=
    node_abs_leftLim_le hf hbound
  refine IntegrableOn.of_bound (measure_lt_top a (Set.Ioc 0 t)) ?_ r ?_
  · exact (measurable_leftLim_of_isCadlag hf).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hleft_bound s hs)

end CadlagMeasurability

/-! ### Inverting the density defining a discounted compensator -/

section DiscountedDensity

variable {S : Type*} [MeasurableSpace S] [Bornology S]

omit [Bornology S] in
private lemma node_measurable_leftSurvival (ν : Measure (ℝ≥0 × S)) [IsFiniteMeasure ν] :
    Measurable fun p : ℝ≥0 × S =>
      1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal := by
  have hset : MeasurableSet {q : ℝ≥0 × (ℝ≥0 × S) | q.2.1 < q.1} := by
    exact measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  have hmeas : Measurable fun t : ℝ≥0 => ν (Set.Iio t ×ˢ (Set.univ : Set S)) := by
    have h0 := measurable_measure_prodMk_left_finite (ν := ν) hset
    have hpre : ∀ t : ℝ≥0, Prod.mk t ⁻¹' {q : ℝ≥0 × (ℝ≥0 × S) | q.2.1 < q.1} =
        Set.Iio t ×ˢ (Set.univ : Set S) := by
      intro t
      ext p
      simp
    simpa [hpre] using h0
  have hreal : Measurable fun t : ℝ≥0 => (ν (Set.Iio t ×ˢ (Set.univ : Set S))).toReal :=
    hmeas.ennreal_toReal
  have h1 : Measurable fun t : ℝ≥0 =>
      1 - (ν (Set.Iio t ×ˢ (Set.univ : Set S))).toReal :=
    measurable_const.sub hreal
  exact h1.comp measurable_fst

omit [Bornology S] in
private lemma node_measure_leftSurvival_eq_zero (ν : Measure (ℝ≥0 × S)) [IsFiniteMeasure ν]
    (hle : ν Set.univ ≤ 1) :
    ν {p : ℝ≥0 × S | 1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal = 0} = 0 := by
  classical
  let T : Set ℝ≥0 := {t | ν (Set.Iio t ×ˢ (Set.univ : Set S)) = 1}
  have hset : {p : ℝ≥0 × S | 1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal = 0} =
      {p : ℝ≥0 × S | p.1 ∈ T} := by
    ext p
    simp only [Set.mem_ofPred_eq, T]
    constructor
    · intro h
      have h1 : (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal = 1 := by linarith
      have hne : ν (Set.Iio p.1 ×ˢ (Set.univ : Set S)) ≠ ∞ := measure_ne_top _ _
      have hEq : ν (Set.Iio p.1 ×ˢ (Set.univ : Set S)) = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_toReal hne, h1]
      simpa using hEq
    · intro h
      rw [h]
      norm_num
  rw [hset]
  by_cases hTne : T.Nonempty
  · have hνuniv : ν Set.univ = 1 := by
      obtain ⟨t, ht⟩ := hTne
      have h1 : (1 : ℝ≥0∞) ≤ ν Set.univ := by
        rw [← ht]
        exact measure_mono (Set.subset_univ _)
      exact le_antisymm hle h1
    let s : ℝ≥0 := sInf T
    have hT_upper : ∀ t ∈ T, ∀ u : ℝ≥0, t ≤ u → u ∈ T := by
      intro t ht u htu
      have hsub : Set.Iio t ×ˢ (Set.univ : Set S) ⊆ Set.Iio u ×ˢ (Set.univ : Set S) :=
        Set.prod_mono_left (Set.Iio_subset_Iio htu)
      have hge : (1 : ℝ≥0∞) ≤ ν (Set.Iio u ×ˢ (Set.univ : Set S)) := by
        rw [← ht]
        exact measure_mono hsub
      have hle' : ν (Set.Iio u ×ˢ (Set.univ : Set S)) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans hle
      exact le_antisymm hle' hge
    have hmeas_lt : ∀ t : ℝ≥0, MeasurableSet (Set.Iio t ×ˢ (Set.univ : Set S)) :=
      fun t => (measurableSet_Iio).prod MeasurableSet.univ
    have hmeasure_compl : ∀ t ∈ T,
        ν (Set.univ \ (Set.Iio t ×ˢ (Set.univ : Set S))) = 0 := by
      intro t ht
      have hval : ν (Set.univ \ (Set.Iio t ×ˢ (Set.univ : Set S))) =
          ν Set.univ - ν (Set.Iio t ×ˢ (Set.univ : Set S)) := by
        exact measure_sdiff (Set.subset_univ _) (hmeas_lt t).nullMeasurableSet
          (measure_ne_top _ _)
      rw [hval, hνuniv, ht]
      simp
    by_cases hsT : s ∈ T
    · have hTeq : T = Set.Ici s := by
        ext t
        constructor
        · intro ht
          exact csInf_le' ht
        · intro ht
          exact hT_upper s hsT t ht
      have hzero : ν {p : ℝ≥0 × S | p.1 ∈ T} = 0 := by
        rw [hTeq]
        change ν {p : ℝ≥0 × S | s ≤ p.1} = 0
        have hset' : {p : ℝ≥0 × S | s ≤ p.1} =
            Set.univ \ (Set.Iio s ×ˢ (Set.univ : Set S)) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_prod, Set.mem_Iio,
            true_and, and_true]
          exact not_lt.symm
        rw [hset']
        exact hmeasure_compl s hsT
      exact hzero
    · have hTeq : T = Set.Ioi s := by
        ext t
        constructor
        · intro ht
          refine lt_of_le_of_ne (csInf_le' ht) ?_
          intro hts
          have hst : s = t := NNReal.coe_injective hts
          exact hsT (by rwa [← hst] at ht)
        · intro ht
          by_contra hnotT
          have htc : T ⊆ Set.Ici t := by
            intro u hu
            by_cases htu : t ≤ u
            · exact htu
            · have hult : u < t := lt_of_not_ge htu
              exact (hnotT (hT_upper u hu t hult.le)).elim
          have hle_s : t ≤ s := le_csInf hTne (fun u hu => htc hu)
          exact not_lt_of_ge hle_s ht
      have hzero : ν {p : ℝ≥0 × S | p.1 ∈ T} = 0 := by
        rw [hTeq]
        change ν {p : ℝ≥0 × S | s < p.1} = 0
        have hunion : {p : ℝ≥0 × S | s < p.1} =
            ⋃ n : ℕ, {p : ℝ≥0 × S | s + 1 / ((n : ℝ≥0) + 1) ≤ p.1} := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro hp
            have hpos : 0 < p.1 - s := tsub_pos_of_lt hp
            have hev : ∀ᶠ n : ℕ in atTop,
                (1 : ℝ≥0) / ((n : ℝ≥0) + 1) < p.1 - s :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually (Iio_mem_nhds hpos)
            rw [Filter.eventually_atTop] at hev
            obtain ⟨N, hN⟩ := hev
            have hlt : s + 1 / ((N : ℝ≥0) + 1) < p.1 := by
              have hh := add_lt_add_left (hN N le_rfl) s
              rw [add_comm (1 / ((N : ℝ≥0) + 1)) s, add_comm (p.1 - s) s,
                add_tsub_cancel_of_le hp.le] at hh
              exact hh
            exact ⟨N, le_of_lt hlt⟩
          · rintro ⟨n, hn⟩
            have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by
              have : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
              positivity
            exact lt_of_lt_of_le (lt_add_of_pos_right s hpos) hn
        rw [hunion]
        have hnull : ∀ n : ℕ,
            ν {p : ℝ≥0 × S | s + 1 / ((n : ℝ≥0) + 1) ≤ p.1} = 0 := by
          intro n
          have hgt : s < s + 1 / ((n : ℝ≥0) + 1) := by
            apply lt_add_of_pos_right
            have : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
            positivity
          have hmemT : s + 1 / ((n : ℝ≥0) + 1) ∈ T := by
            rw [hTeq]
            exact hgt
          have hsetn : {p : ℝ≥0 × S | s + 1 / ((n : ℝ≥0) + 1) ≤ p.1} =
              Set.univ \ (Set.Iio (s + 1 / ((n : ℝ≥0) + 1)) ×ˢ (Set.univ : Set S)) := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_prod, Set.mem_Iio,
              true_and, and_true]
            exact not_lt.symm
          rw [hsetn]
          exact hmeasure_compl _ hmemT
        exact measure_iUnion_null hnull
      exact hzero
  · have hTempty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTne
    have hset0 : {p : ℝ≥0 × S | p.1 ∈ T} = ∅ := by
      rw [hTempty]
      ext p
      simp
    rw [hset0]
    simp

omit [Bornology S] in
private lemma node_withDensity_inv_inv (ν μ : Measure (ℝ≥0 × S))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hle : ν Set.univ ≤ 1)
    (hμ : μ = ν.withDensity (fun p =>
      (ENNReal.ofReal (1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal))⁻¹)) :
    ν = μ.withDensity (fun p =>
      ENNReal.ofReal (1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal)) := by
  let f : ℝ≥0 × S → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (node_measurable_leftSurvival ν)
  have hf_le_one : ∀ p, f p ≤ 1 := by
    intro p
    have hle' : (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal ≤ 1 := by
      have hsub : ν (Set.Iio p.1 ×ˢ (Set.univ : Set S)) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans hle
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hsub
    have hnonneg : 0 ≤ (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal := ENNReal.toReal_nonneg
    have h := ENNReal.ofReal_le_ofReal (show 1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal ≤ 1 by
      linarith)
    have h1 : ENNReal.ofReal (1 : ℝ) = 1 := by norm_num
    rw [h1] at h
    exact h
  have hf_ne_zero_ae : ∀ᵐ p ∂ν, f p ≠ 0 := by
    have hnull := node_measure_leftSurvival_eq_zero ν hle
    have hsub : {p : ℝ≥0 × S | f p = 0} ⊆
        {p : ℝ≥0 × S | 1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal = 0} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, f] at hp ⊢
      by_contra hne
      have hpos : 0 < 1 - (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal :=
        lt_of_le_of_ne (by
          have hle' : (ν (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal ≤ 1 := by
            have hsub' : ν (Set.Iio p.1 ×ˢ (Set.univ : Set S)) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans hle
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_mono ENNReal.one_ne_top hsub'
          linarith) (Ne.symm hne)
      rw [ENNReal.ofReal_eq_zero] at hp
      linarith
    have hzero : ν {p : ℝ≥0 × S | f p = 0} = 0 := measure_mono_null hsub hnull
    rw [ae_iff]
    simpa using hzero
  let g : ℝ≥0 × S → ℝ≥0∞ := fun p => (f p)⁻¹
  have hg_meas : Measurable g := hf_meas.inv
  have hg_ne_zero : ∀ᵐ p ∂ν, g p ≠ 0 := by
    filter_upwards with p
    have hfne_top : f p ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (hf_le_one p) ENNReal.one_lt_top)
    intro h
    exact hfne_top (ENNReal.inv_eq_zero.mp h)
  have hg_ne_top : ∀ᵐ p ∂ν, g p ≠ ∞ := by
    filter_upwards [hf_ne_zero_ae] with p hp
    intro h
    exact hp (ENNReal.inv_eq_top.mp h)
  have hinv := withDensity_inv_same (μ := ν) hg_meas hg_ne_zero hg_ne_top
  have hg_inv : (fun p => (g p)⁻¹) = f := by
    funext p
    simp [g]
  rw [hg_inv] at hinv
  calc
    ν = (ν.withDensity g).withDensity f := hinv.symm
    _ = μ.withDensity f := by
      congr 1
      exact hμ.symm

omit [Bornology S] in
private lemma node_measurable_leftSurvival_time (c : Measure (ℝ≥0 × S)) [IsFiniteMeasure c] :
    Measurable fun t : ℝ≥0 => 1 - (c (Set.Iio t ×ˢ (Set.univ : Set S))).toReal := by
  have hset : MeasurableSet {q : ℝ≥0 × (ℝ≥0 × S) | q.2.1 < q.1} := by
    exact measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  have hmeas : Measurable fun t : ℝ≥0 => c (Set.Iio t ×ˢ (Set.univ : Set S)) := by
    have h0 := measurable_measure_prodMk_left_finite (ν := c) hset
    have hpre : ∀ t : ℝ≥0, Prod.mk t ⁻¹' {q : ℝ≥0 × (ℝ≥0 × S) | q.2.1 < q.1} =
        Set.Iio t ×ˢ (Set.univ : Set S) := by
      intro t
      ext p
      simp
    simpa [hpre] using h0
  exact measurable_const.sub hmeas.ennreal_toReal

omit [Bornology S] in
private lemma node_integral_leftSurvival_eq (c M : Measure (ℝ≥0 × S))
    [IsFiniteMeasure c] [IsFiniteMeasure M] (hcle : c Set.univ ≤ 1)
    (hc : c = M.withDensity (fun p =>
      ENNReal.ofReal (1 - (c (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal))) :
    ∀ t : ℝ≥0, (c (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal =
      ∫ s in Set.Ioc 0 t,
        (1 - (c (Set.Iio s ×ˢ (Set.univ : Set S))).toReal) ∂M.fst := by
  intro t
  let g : ℝ≥0 → ℝ := fun s => 1 - (c (Set.Iio s ×ˢ (Set.univ : Set S))).toReal
  let G : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (g s)
  let F : ℝ≥0 × S → ℝ≥0∞ := fun p => ENNReal.ofReal (g p.1)
  have hF_meas : Measurable F := by
    simpa [Function.comp_def, F, g] using
      ENNReal.measurable_ofReal.comp (node_measurable_leftSurvival c)
  have hg_meas : Measurable g := by
    simpa [g] using node_measurable_leftSurvival_time c
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hg_meas
  have hcF : c = M.withDensity F := by
    simpa [F, g] using hc
  have hstep1 : c (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) =
      ∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), F p ∂M := by
    rw [hcF, withDensity_apply F (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hstep2 : (∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), F p ∂M) =
      ∫⁻ s in Set.Ioc 0 t, G s ∂M.fst := by
    rw [Measure.fst, setLIntegral_map measurableSet_Ioc hG_meas measurable_fst]
    have hpre : Prod.fst ⁻¹' Set.Ioc 0 t = Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
      ext p
      simp
    rw [hpre]
  have hx_le : ∀ s : ℝ≥0, (c (Set.Iio s ×ˢ (Set.univ : Set S))).toReal ≤ 1 := by
    intro s
    have hsub : c (Set.Iio s ×ˢ (Set.univ : Set S)) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans hcle
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hsub
  have hg_nonneg : ∀ s : ℝ≥0, 0 ≤ g s := by
    intro s
    have hnonneg := ENNReal.toReal_nonneg (a := c (Set.Iio s ×ˢ (Set.univ : Set S)))
    simp only [g]
    linarith [hx_le s]
  have hg_le_one : ∀ s : ℝ≥0, g s ≤ 1 := by
    intro s
    have hnonneg := ENNReal.toReal_nonneg (a := c (Set.Iio s ×ˢ (Set.univ : Set S)))
    simp only [g]
    linarith
  have hg_abs_le : ∀ s : ℝ≥0, ‖g s‖ ≤ 1 := by
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg s)]
    exact hg_le_one s
  have hint : IntegrableOn g (Set.Ioc 0 t) M.fst := by
    refine IntegrableOn.of_bound (measure_lt_top M.fst (Set.Ioc 0 t)) ?_ 1 ?_
    · exact hg_meas.aestronglyMeasurable
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => hg_abs_le s)
  have hofreal : ENNReal.ofReal (∫ s in Set.Ioc 0 t, g s ∂M.fst) =
      ∫⁻ s in Set.Ioc 0 t, G s ∂M.fst := by
    simpa [G, IntegrableOn] using
      (ofReal_integral_eq_lintegral_ofReal (μ := M.fst.restrict (Set.Ioc 0 t)) hint
        (Eventually.of_forall hg_nonneg))
  calc
    (c (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal
        = (∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), F p ∂M).toReal := by rw [hstep1]
    _ = (∫⁻ s in Set.Ioc 0 t, G s ∂M.fst).toReal := by rw [hstep2]
    _ = (ENNReal.ofReal (∫ s in Set.Ioc 0 t, g s ∂M.fst)).toReal := by rw [← hofreal]
    _ = ∫ s in Set.Ioc 0 t, g s ∂M.fst :=
        ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)

end DiscountedDensity

section DiscountedCompensatorTarget

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- [kallenberg2021], Theorem 10.24 (i): almost surely, `ζ = Z_- · η`, the path `Z` is càdlàg and
solves `Z_t = 1 - ∫_{(0, t]} Z_{s-} dη̄_s`, and it is the unique càdlàg solution of this equation.
-/
theorem ae_eq_weightedMeasure_and_unique (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ζ ω = weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival ζ t ω)) η ω ∧
      IsCadlag (fun t ↦ survivalProcess ζ t ω) ∧
        (∀ t, survivalProcess ζ t ω =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst) ∧
          ∀ z : ℝ≥0 → ℝ, IsCadlag z → (∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂(η ω).fst) →
            z = fun t ↦ survivalProcess ζ t ω := by
  filter_upwards [ae_compensatorMeasure_univ_lt_top hη, hζ.measure_univ_le_one, hζ.ae_eq]
    with ω hηfin hζle hηeq
  have hηfin_inst : IsFiniteMeasure (η ω) := ⟨hηfin⟩
  have hζfin_inst : IsFiniteMeasure (ζ ω) := ⟨hζle.trans_lt ENNReal.one_lt_top⟩
  have hηeq' : η ω = (ζ ω).withDensity (fun p =>
      (ENNReal.ofReal (1 - (ζ ω (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal))⁻¹) := by
    simpa [weightedMeasure, leftSurvival] using hηeq
  have hζeq : ζ ω = (η ω).withDensity (fun p =>
      ENNReal.ofReal (1 - (ζ ω (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal)) :=
    node_withDensity_inv_inv (ζ ω) (η ω) hζle hηeq'
  have hζeq_weighted :
      ζ ω = weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival ζ t ω)) η ω := by
    simpa [weightedMeasure, leftSurvival] using hζeq
  have hζzero : ζ ω ({0} ×ˢ (Set.univ : Set S)) = 0 :=
    hζ.isMarkedRandomMeasure.measure_zero ω
  have hζfin : ζ ω Set.univ < ∞ := hζle.trans_lt ENNReal.one_lt_top
  have hcad_data := isCadlag_survivalProcess (τ := τ) (ζ := ζ) (ω := ω) hζfin hζzero
  have hZcad : IsCadlag (fun t ↦ survivalProcess ζ t ω) := hcad_data.1
  have hZleft : ∀ t, Function.leftLim (fun s ↦ survivalProcess ζ s ω) t = leftSurvival ζ t ω :=
    hcad_data.2.1
  have hint_left := node_integral_leftSurvival_eq (ζ ω) (η ω) hζle hζeq
  have hZeq : ∀ t, survivalProcess ζ t ω =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst := by
    intro t
    have h1 := hint_left t
    have hsurv : survivalProcess ζ t ω =
        1 - (ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal := by
      simp [survivalProcess, markProcess]
    have hcongr : ∫ s in Set.Ioc 0 t,
          (1 - (ζ ω (Set.Iio s ×ˢ (Set.univ : Set S))).toReal) ∂(η ω).fst =
        ∫ s in Set.Ioc 0 t, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro s hs
      simpa [leftSurvival] using (hZleft s).symm
    rw [hsurv, h1, hcongr]
  refine ⟨hζeq_weighted, hZcad, hZeq, ?_⟩
  intro z hzcad hzeq
  let a : Measure ℝ≥0 := (η ω).fst
  let Zω : ℝ≥0 → ℝ := fun t ↦ survivalProcess ζ t ω
  let d : ℝ≥0 → ℝ := z - Zω
  have hZcadZ : IsCadlag Zω := by simpa [Zω] using hZcad
  have hdcad : IsCadlag d := by
    simpa [d] using hzcad.sub hZcadZ
  have hdleft : ∀ s, Function.leftLim d s =
      Function.leftLim z s - Function.leftLim Zω s := by
    intro s
    by_cases hs : s = 0
    · subst s
      have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
      rw [leftLim_eq_of_isBot (f := d) (a := 0) hbot,
        leftLim_eq_of_isBot (f := z) (a := 0) hbot,
        leftLim_eq_of_isBot (f := Zω) (a := 0) hbot]
      simp [d]
    · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
      have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have htend : Tendsto d (𝓝[<] s)
          (𝓝 (Function.leftLim z s - Function.leftLim Zω s)) :=
        (hzcad.tendsto_nhdsLT_leftLim s).sub (hZcadZ.tendsto_nhdsLT_leftLim s)
      exact leftLim_eq_of_tendsto htend
  have hdeq : ∀ t, d t = - ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a := by
    intro t
    have hz_t : z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a := by
      simpa [a] using hzeq t
    have hZ_t : Zω t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim Zω s ∂a := by
      simpa [Zω, a] using hZeq t
    have hintz : IntegrableOn (Function.leftLim z) (Set.Ioc 0 t) a :=
      node_integrableOn_leftLim_of_isCadlag hzcad t
    have hintZ : IntegrableOn (Function.leftLim Zω) (Set.Ioc 0 t) a :=
      node_integrableOn_leftLim_of_isCadlag hZcadZ t
    calc
      d t = z t - Zω t := rfl
      _ = (1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) -
          (1 - ∫ s in Set.Ioc 0 t, Function.leftLim Zω s ∂a) := by rw [hz_t, hZ_t]
      _ = - (∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a -
             ∫ s in Set.Ioc 0 t, Function.leftLim Zω s ∂a) := by ring
      _ = - ∫ s in Set.Ioc 0 t,
            (Function.leftLim z s - Function.leftLim Zω s) ∂a := by
          rw [integral_sub hintz hintZ]
      _ = - ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc ?_
          intro s hs
          exact (hdleft s).symm
  have hd0 : d = 0 := eq_zero_of_cadlag_eq_neg_integral_leftLim (a := a) d hdcad hdeq
  have hsub : z - Zω = 0 := by simpa [d] using hd0
  exact sub_eq_zero.mp hsub

end DiscountedCompensatorTarget
end Kallenberg.Internal.Discounted
