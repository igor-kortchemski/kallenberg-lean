/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.MarkedMeasures
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Internal.Compensator.DualPredictable
public import Kallenberg.Internal.Compensator.PredictableMeasures
public import Kallenberg.Internal.Compensator.Meyer
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! # Auxiliary results ([kallenberg2021], 10.21)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.RandomMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Classical

set_option linter.style.longFile 3400
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Kallenberg.Internal.Compensator

section Basic

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The untop of a finite `WithTop` value is the value itself. -/
@[local simp] private lemma node_untopA_coe (x : ℝ≥0) : ((x : WithTop ℝ≥0)).untopA = x := by
  rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
  rfl

/-- The predictable σ-field is contained in the product of the Borel σ-field on time and the
ambient σ-field on the sample space. -/
private lemma node_predictable_le_prod (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  rw [predictable_eq_generateFrom_prod]
  refine MeasurableSpace.generateFrom_le ?_
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact MeasurableSet.univ.prod ((𝓕.le 0) A hA)
  · exact measurableSet_Ioi.prod ((𝓕.le t) A hA)

omit [𝓕.IsRightContinuous] in
/-- For fixed `ω`, the map `t ↦ (t, ω)` is measurable for the predictable σ-field. -/
private lemma node_measurable_eval_predictable (ω : Ω) :
    Measurable[inferInstance, 𝓕.predictable] fun t : ℝ≥0 => (t, ω) := by
  rw [measurable_iff_comap_le, predictable_eq_generateFrom_prod,
    MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨B, (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩), rfl⟩
  · by_cases hω : ω ∈ A
    · have hpre : (fun s : ℝ≥0 => (s, ω)) ⁻¹' (Set.univ ×ˢ A) = Set.univ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.univ
    · have hpre : (fun s : ℝ≥0 => (s, ω)) ⁻¹' (Set.univ ×ˢ A) = ∅ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.empty
  · by_cases hω : ω ∈ A
    · have hpre : (fun s : ℝ≥0 => (s, ω)) ⁻¹' (Set.Ioi t ×ˢ A) = Set.Ioi t := by
        ext s
        simp [hω]
      rw [hpre]
      exact measurableSet_Ioi
    · have hpre : (fun s : ℝ≥0 => (s, ω)) ⁻¹' (Set.Ioi t ×ˢ A) = ∅ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.empty

omit [𝓕.IsRightContinuous] in
/-- A stopping time defines a set `{(t, ω) | τ ω < t}` measurable in the predictable σ-field. -/
private lemma node_measurableSet_predictable_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} := by
  rw [predictable_eq_generateFrom_Ioi_time]
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨τ, hτ, rfl⟩)

omit [𝓕.IsRightContinuous] in
/-- The set `{(t, ω) | 0 < t ≤ τ ω}` is measurable in the predictable σ-field. -/
private lemma node_measurableSet_predictable_ioc_le_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  have h1 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} :=
    node_measurableSet_predictable_lt_time hτ
  have h2 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} := by
    have hEq : {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} = Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω) := by
      ext p; simp
    rw [hEq]
    exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (0 : ℝ≥0)) MeasurableSet.univ
  have hEq : {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} =
      {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} ∩ {p : ℝ≥0 × Ω | τ p.2 < p.1}ᶜ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro ⟨hpos, hle⟩
      exact ⟨hpos, not_lt.mpr hle⟩
    · rintro ⟨hpos, hnot⟩
      exact ⟨hpos, not_lt.mp hnot⟩
  rw [hEq]
  exact h2.inter h1.compl

omit [𝓕.IsRightContinuous] in
/-- The path measure of an increasing process evaluated on `{t | t ≤ ρ ω}` equals the terminal
value of the stopped process. -/
private lemma node_pathMeasure_le_withTop_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathMeasure (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ρ ω} =
      terminalValue (stoppedProcess A ρ) ω := by
  cases hρ : ρ ω with
  | top =>
    have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
      ext t
      constructor
      · intro _; exact Set.mem_univ t
      · intro _; exact show (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) from le_top
    rw [hset]
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.2]
    unfold terminalValue stoppedProcess
    congr 1
    funext t
    rw [hρ, hA.zero ω, sub_zero]
    congr 1
  | coe r =>
    have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = Set.Iic r := by
      ext t
      exact WithTop.coe_le_coe
    rw [hset]
    have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
    have hsplit : Set.Iic r = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 r := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hy
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hy⟩
      · rintro (rfl | ⟨_, hy⟩)
        · exact zero_le
        · exact hy
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 r) := by
      rw [Set.disjoint_left]
      intro y hy0 hy
      rw [Set.mem_singleton_iff] at hy0
      exact (ne_of_gt hy.1) hy0
    rw [hsplit, measure_union hdisj measurableSet_Ioc, hspec.2.1 0, pathJump_zero,
      ENNReal.ofReal_zero, zero_add, hspec.1 0 r, hA.zero ω, sub_zero]
    unfold terminalValue
    symm
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ ?_
      have hmono : A (min t r) ω ≤ A r ω := hA.mono ω (min_le_right t r)
      have hstop : stoppedProcess A ρ t ω = A (min t r) ω := by
        simp only [stoppedProcess, hρ, ← WithTop.coe_min, node_untopA_coe]
      rw [hstop]
      exact ENNReal.ofReal_le_ofReal hmono
    · refine le_iSup_of_le r ?_
      have hstop : stoppedProcess A ρ r ω = A r ω := by
        simp only [stoppedProcess, hρ, min_self, node_untopA_coe]
      rw [hstop]

omit [𝓕.IsRightContinuous] in
/-- The Stieltjes integral of the indicator of `(0, τ]` against an increasing process equals the
terminal value of the stopped process. -/
private lemma node_stieltjesLIntegral_indicator_le_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesLIntegral (fun t ω' ↦ if 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω' then (1 : ℝ≥0∞) else 0) A ω =
      terminalValue (stoppedProcess A τ) ω := by
  let s : Set ℝ≥0 := {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}
  have hs : MeasurableSet s := by
    cases hτm : τ ω with
    | top =>
      have hseq : s = Set.univ := by
        ext t
        simp only [s, hτm, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hseq]
      exact MeasurableSet.univ
    | coe r =>
      have hseq : s = Set.Iic r := by
        ext t
        simp only [s, hτm, Set.mem_ofPred_eq, Set.mem_Iic]
        exact WithTop.coe_le_coe
      rw [hseq]
      exact measurableSet_Iic
  have hs0 : MeasurableSet ({0} : Set ℝ≥0) := measurableSet_singleton 0
  have hpath0 : pathMeasure (fun t ↦ A t ω) ({0} : Set ℝ≥0) = 0 := by
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hsub : {0} ⊆ s := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
    cases hτω : τ ω with
    | top => exact le_top
    | coe r => exact WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ r)
  have hdiff : s \ ({0} : Set ℝ≥0) = {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω} := by
    ext t
    simp only [s, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hle, hne⟩
      exact ⟨lt_of_le_of_ne zero_le (Ne.symm hne), hle⟩
    · rintro ⟨hpos, hle⟩
      exact ⟨hle, ne_of_gt hpos⟩
  unfold stieltjesLIntegral
  have hfun : (fun t : ℝ≥0 ↦ if 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) =
      (s \ ({0} : Set ℝ≥0)).indicator (1 : ℝ≥0 → ℝ≥0∞) := by
    funext t
    by_cases h : t ∈ s \ ({0} : Set ℝ≥0)
    · rw [Set.indicator_of_mem h]
      have h' : 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω := by
        simpa [hdiff] using h
      rw [ite_eq_left h']
      simp
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ (0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω) := by
        intro hh
        exact h (by simpa [hdiff] using hh)
      rw [ite_eq_right h']
  rw [hfun]
  have hli : ∫⁻ t : ℝ≥0, (s \ ({0} : Set ℝ≥0)).indicator (1 : ℝ≥0 → ℝ≥0∞) t
        ∂pathMeasure (fun t ↦ A t ω) = pathMeasure (fun t ↦ A t ω) (s \ ({0} : Set ℝ≥0)) :=
    lintegral_indicator_one (μ := pathMeasure (fun t ↦ A t ω)) (hs.diff hs0)
  rw [hli]
  have hunion : (s \ ({0} : Set ℝ≥0)) ∪ {0} = s := Set.sdiff_union_of_subset hsub
  have hdisj : Disjoint (s \ ({0} : Set ℝ≥0)) ({0} : Set ℝ≥0) := by
    rw [Set.disjoint_left]
    intro x hx hx0
    exact hx.2 hx0
  have hmeas : pathMeasure (fun t ↦ A t ω) (s \ ({0} : Set ℝ≥0)) =
      pathMeasure (fun t ↦ A t ω) s := by
    have h := measure_union hdisj hs0 (μ := pathMeasure (fun t ↦ A t ω))
    rw [hunion, hpath0, add_zero] at h
    exact h.symm
  rw [hmeas]
  exact node_pathMeasure_le_withTop_eq_terminalValue hA τ ω

omit [MeasurableSpace S] [LocalizedSpace S] in
/-- The product of `(0, t]` with a bounded set is bounded. -/
private lemma node_isBounded_Ioc_prod (t : ℝ≥0) {B : Set S} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) t ×ˢ B) :=
  (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hB

omit [𝓕.IsRightContinuous] [LocalizedSpace S] in
/-- The path measure of the mass process `markProcess ξ B` equals the pushforward of the
restriction of `ξ` to `Set.univ × B` along the time projection. -/
private lemma node_pathMeasure_markProcess_eq_map {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (ω : Ω) :
    pathMeasure (fun t ↦ markProcess ξ B t ω) =
      ((ξ ω).restrict (Set.univ ×ˢ B)).map Prod.fst := by
  have hA := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
  let x : ℝ≥0 → ℝ := fun t => markProcess ξ B t ω
  have hmono : Monotone x := hA.mono ω
  have hrc : IsRightContinuous x := hA.isRightContinuous ω
  have hspec := pathMeasure_spec hmono hrc
  let C : Set (Set ℝ≥0) := Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
  have hC : IsPiSystem C := by
    rintro s (⟨a, rfl⟩ | rfl) t' (⟨b, rfl⟩ | rfl) _
    · refine Or.inl ⟨min a b, ?_⟩
      rw [Set.Ioc_inter_Ioc]
      simp
    · refine Or.inl ⟨0, ?_⟩
      have h0empty : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact (lt_irrefl (0 : ℝ≥0)) (lt_of_lt_of_le h0 hle)
      have hempty : Set.Ioc (0 : ℝ≥0) a ∩ ({0} : Set ℝ≥0) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, _⟩, rfl⟩
        exact (lt_irrefl (0 : ℝ≥0)) h0
      change Set.Ioc (0 : ℝ≥0) 0 = Set.Ioc (0 : ℝ≥0) a ∩ ({0} : Set ℝ≥0)
      rw [h0empty, hempty]
    · refine Or.inl ⟨0, ?_⟩
      have h0empty : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact (lt_irrefl (0 : ℝ≥0)) (lt_of_lt_of_le h0 hle)
      have hempty : ({0} : Set ℝ≥0) ∩ Set.Ioc (0 : ℝ≥0) b = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, ⟨h0, _⟩⟩
        exact (lt_irrefl (0 : ℝ≥0)) h0
      change Set.Ioc (0 : ℝ≥0) 0 = ({0} : Set ℝ≥0) ∩ Set.Ioc (0 : ℝ≥0) b
      rw [h0empty, hempty]
    · refine Or.inr ?_
      ext y
      simp
  have hborel_le : borel ℝ≥0 ≤ MeasurableSpace.generateFrom C := by
    rw [borel_eq_generateFrom_Ioc_le]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨l, u, hlu, rfl⟩
    by_cases hl : l = 0
    · subst hl
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨u, rfl⟩)
    · have hpos : 0 < l := pos_iff_ne_zero.mpr hl
      have hset : Set.Ioc l u = Set.Ioc 0 u \ Set.Ioc 0 l := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_sdiff]
        constructor
        · rintro ⟨hly, hyu⟩
          exact ⟨⟨lt_trans hpos hly, hyu⟩, fun h => (not_lt_of_ge h.2) hly⟩
        · rintro ⟨⟨h0y, hyu⟩, hnot⟩
          exact ⟨by_contra fun h => hnot ⟨h0y, le_of_not_gt h⟩, hyu⟩
      rw [hset]
      exact (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨u, rfl⟩)).diff
        (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨l, rfl⟩))
  have hborel_ge : MeasurableSpace.generateFrom C ≤ borel ℝ≥0 := by
    rw [← BorelSpace.measurable_eq (α := ℝ≥0)]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s (⟨t, rfl⟩ | rfl)
    · exact measurableSet_Ioc
    · exact measurableSet_singleton 0
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    exact le_antisymm hborel_le hborel_ge
  have h_eq : ∀ s ∈ C, pathMeasure x s = ((ξ ω).restrict (Set.univ ×ˢ B)).map Prod.fst s := by
    rintro s (⟨t, rfl⟩ | rfl)
    · have hx0 : x 0 = 0 := by
        simp [x, markProcess]
      have hL : pathMeasure x (Set.Ioc 0 t) = ENNReal.ofReal (x t) := by
        rw [hspec.1 0 t, hx0, sub_zero]
      have hR : (((ξ ω).restrict (Set.univ ×ˢ B)).map Prod.fst) (Set.Ioc 0 t) =
          ξ ω (Set.Ioc 0 t ×ˢ B) := by
        rw [Measure.map_apply measurable_fst (measurableSet_Ioc)]
        have hpre : Prod.fst ⁻¹' (Set.Ioc 0 t : Set ℝ≥0) = Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
          ext p; simp
        rw [Measure.restrict_apply' (MeasurableSet.univ.prod hB), hpre]
        congr 1
        ext p; simp
      have hfin : ξ ω (Set.Ioc 0 t ×ˢ B) ≠ ∞ :=
        (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded
          (node_isBounded_Ioc_prod t hb) |>.ne
      rw [hL, hR]
      have hxt : x t = (ξ ω (Set.Ioc 0 t ×ˢ B)).toReal := rfl
      rw [hxt, ENNReal.ofReal_toReal hfin]
    · have hL : pathMeasure x ({0} : Set ℝ≥0) = 0 := by
        rw [hspec.2.1 0, pathJump_zero, ENNReal.ofReal_zero]
      have hR : (((ξ ω).restrict (Set.univ ×ˢ B)).map Prod.fst) ({0} : Set ℝ≥0) = 0 := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
        have hpre : Prod.fst ⁻¹' ({0} : Set ℝ≥0) = ({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S) := by
          ext p; simp
        rw [Measure.restrict_apply' (MeasurableSet.univ.prod hB), hpre]
        have hinter : (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) ∩ (Set.univ ×ˢ B) =
            ({0} : Set ℝ≥0) ×ˢ B := by
          ext p; simp
        rw [hinter]
        have hle : ξ ω (({0} : Set ℝ≥0) ×ˢ B) ≤ ξ ω (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) :=
          measure_mono (Set.prod_mono subset_rfl (Set.subset_univ _))
        exact le_antisymm (hξ.measure_zero ω ▸ hle) zero_le
      rw [hL, hR]
  let Bseq : ℕ → Set ℝ≥0 := fun n => if n = 0 then {0} else Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)
  have h1B : ⋃ i, Bseq i = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Bseq]
    by_cases hy : y = 0
    · subst hy
      exact ⟨0, by simp⟩
    · have hypos : 0 < y := pos_iff_ne_zero.mpr hy
      obtain ⟨n, hn⟩ := exists_nat_ge y
      have hn0 : n ≠ 0 := by
        intro h; subst h
        have hn' : y ≤ (0 : ℝ≥0) := by simpa using hn
        exact hypos.not_ge hn' 
      refine ⟨n, ?_⟩
      simp [hn0, hypos, hn]
  have h2B : ∀ i, Bseq i ∈ C := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [Bseq, ↓reduceIte]
      exact Or.inr rfl
    · have hBseq : Bseq i = Set.Ioc (0 : ℝ≥0) (i : ℝ≥0) := by simp [Bseq, hi]
      rw [hBseq]
      exact Or.inl ⟨(i : ℝ≥0), rfl⟩
  have hμB : ∀ i, pathMeasure x (Bseq i) ≠ ∞ := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [Bseq, ↓reduceIte]
      rw [hspec.2.1 0, pathJump_zero, ENNReal.ofReal_zero]
      exact ENNReal.zero_ne_top
    · have hBseq : Bseq i = Set.Ioc (0 : ℝ≥0) (i : ℝ≥0) := by simp [Bseq, hi]
      rw [hBseq, hspec.1 0 (i : ℝ≥0)]
      have hx0 : x 0 = 0 := hA.zero ω
      rw [hx0, sub_zero]
      exact ENNReal.ofReal_lt_top.ne
  exact Measure.ext_of_generateFrom_of_iUnion C Bseq hgen hC h1B h2B hμB h_eq

omit [𝓕.IsRightContinuous] [LocalizedSpace S] in
/-- The Stieltjes integral of a predictable weight times the indicator of a bounded mark set
against `markProcess ξ B` equals the marked integral of the product. -/
private lemma node_stieltjesLIntegral_mul_indicator_markProcess {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {v : ℝ≥0 → Ω → ℝ≥0∞} (hv : Measurable[𝓕.predictable] (Function.uncurry v)) (ω : Ω) :
    stieltjesLIntegral v (markProcess ξ B) ω =
      markedLIntegral (fun t ω' s ↦ v t ω' * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) ξ ω := by
  have hA := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
  have hpath := node_pathMeasure_markProcess_eq_map hξ hadapted hB hb ω
  unfold stieltjesLIntegral
  rw [hpath]
  have hslice : Measurable fun t : ℝ≥0 => v t ω :=
    hv.comp (node_measurable_eval_predictable ω)
  rw [lintegral_map hslice measurable_fst]
  have h1 : ∫⁻ p : ℝ≥0 × S, v p.1 ω ∂((ξ ω).restrict (Set.univ ×ˢ B)) =
      ∫⁻ p : ℝ≥0 × S, (Set.univ ×ˢ B).indicator (fun p => v p.1 ω) p ∂(ξ ω) := by
    rw [← lintegral_indicator (MeasurableSet.univ.prod hB)]
  have hind : (fun p : ℝ≥0 × S => (Set.univ ×ˢ B).indicator (fun p => v p.1 ω) p) =
      fun p : ℝ≥0 × S => (fun t ω' s => v t ω' * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) p.1 ω p.2 := by
    funext p
    by_cases hp : p.2 ∈ B
    · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ p.1, hp⟩)]
      simp [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (by simp [hp])]
      simp [Set.indicator_of_notMem hp]
  rw [h1, hind]
  rfl

/-! ### Kernels, swapped average measures and the equivalence for compensators -/

/-- The product swap `(ω, (t, s)) ↦ ((t, ω), s)`. -/
private def nodeSwap : Ω × (ℝ≥0 × S) ≃ (ℝ≥0 × Ω) × S where
  toFun q := ((q.2.1, q.1), q.2.2)
  invFun p := (p.1.2, (p.1.1, p.2))
  left_inv q := by rcases q with ⟨ω, ⟨t, s⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨t, ω⟩, s⟩; rfl

omit [𝓕.IsRightContinuous] [Bornology S] [LocalizedSpace S] in
/-- The swap is measurable from the full product to the predictable product σ-field. -/
private lemma nodeSwap_measurable_pred :
    Measurable[
      (inferInstance : MeasurableSpace (Ω × (ℝ≥0 × S))),
      (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
      (nodeSwap (Ω := Ω) (S := S)) := by
  have hfull :
      Measurable[
        (inferInstance : MeasurableSpace (Ω × (ℝ≥0 × S))),
        ((inferInstance : MeasurableSpace (ℝ≥0 × Ω)).prod (inferInstance : MeasurableSpace S))]
        (nodeSwap (Ω := Ω) (S := S)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_fst.comp measurable_snd).prodMk measurable_fst
    · exact measurable_snd.comp measurable_snd
  have hle : (𝓕.predictable.prod (inferInstance : MeasurableSpace S)) ≤
      ((inferInstance : MeasurableSpace (ℝ≥0 × Ω)).prod (inferInstance : MeasurableSpace S)) := by
    change MeasurableSpace.comap (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω) 𝓕.predictable ⊔
      MeasurableSpace.comap (Prod.snd : (ℝ≥0 × Ω) × S → S) (inferInstance : MeasurableSpace S) ≤
      MeasurableSpace.comap (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω)
        (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) ⊔
      MeasurableSpace.comap (Prod.snd : (ℝ≥0 × Ω) × S → S) (inferInstance : MeasurableSpace S)
    exact sup_le_sup (MeasurableSpace.comap_mono (node_predictable_le_prod 𝓕)) le_rfl
  exact hfull.mono le_rfl hle

/-- The kernel associated with a marked random measure. -/
private noncomputable def nodeMarkedKernel (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ) : Kernel Ω (ℝ≥0 × S) :=
  ((isMarkedRandomMeasure_iff_kernel ξ).mp hξ).1.choose

/-- The associated kernel evaluated at `ω` is `ξ ω`. -/
private lemma nodeMarkedKernel_apply (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ) (ω : Ω) :
    nodeMarkedKernel ξ hξ ω = ξ ω :=
  ((isMarkedRandomMeasure_iff_kernel ξ).mp hξ).1.choose_spec ω

/-- The associated kernel is s-finite. -/
private lemma nodeMarkedKernel_isSFinite (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ) :
    IsSFiniteKernel (nodeMarkedKernel ξ hξ) :=
  ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite (nodeMarkedKernel ξ hξ)
    fun ω => by rw [nodeMarkedKernel_apply ξ hξ]; exact hξ.isBoundedlyFinite ω

/-- The `P`-averaged measure of a marked random measure on `(ℝ≥0 × Ω) × S` with the predictable
product σ-field. -/
private noncomputable def nodeAvgMeasure (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ) :
    @Measure ((ℝ≥0 × Ω) × S) (𝓕.predictable.prod inferInstance) := by
  haveI := nodeMarkedKernel_isSFinite ξ hξ
  letI : MeasurableSpace ((ℝ≥0 × Ω) × S) := 𝓕.predictable.prod inferInstance
  exact Measure.map (nodeSwap (Ω := Ω) (S := S)) (P ⊗ₘ nodeMarkedKernel ξ hξ)

omit [𝓕.IsRightContinuous] in
/-- The `P`-averaged measure integrates a predictable-on-marks function against `ξ`. -/
private lemma nodeAvgMeasure_lintegral (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ)
    {W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞}
    (hW : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] W) :
    ∫⁻ q, W q ∂nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ =
      ∫⁻ ω, markedLIntegral (fun t ω' s => W ((t, ω'), s)) ξ ω ∂P := by
  have := nodeMarkedKernel_isSFinite ξ hξ
  let _ : MeasurableSpace ((ℝ≥0 × Ω) × S) := 𝓕.predictable.prod inferInstance
  have hW_comp : Measurable[inferInstance, inferInstance]
      (fun q : Ω × (ℝ≥0 × S) => W (nodeSwap q)) :=
    hW.comp (nodeSwap_measurable_pred (𝓕 := 𝓕) (Ω := Ω) (S := S))
  change ∫⁻ q, W q ∂(Measure.map (nodeSwap (Ω := Ω) (S := S)) (P ⊗ₘ nodeMarkedKernel ξ hξ)) = _
  rw [lintegral_map hW (nodeSwap_measurable_pred (𝓕 := 𝓕) (Ω := Ω) (S := S))]
  rw [Measure.lintegral_compProd hW_comp]
  refine lintegral_congr fun ω => ?_
  rw [nodeMarkedKernel_apply ξ hξ ω]
  rfl

omit [𝓕.IsRightContinuous] in
/-- The `P`-averaged measure of a rectangle with bounded mark set. -/
private lemma nodeAvgMeasure_apply_rect (ξ : Ω → Measure (ℝ≥0 × S))
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {C' : Set (ℝ≥0 × Ω)} (hC' : MeasurableSet[𝓕.predictable] C')
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ (C' ×ˢ B) =
      ∫⁻ ω, stieltjesLIntegral (fun t ω' => C'.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
        (markProcess ξ B) ω ∂P := by
  have hprod : MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
      (C' ×ˢ B) := hC'.prod hB
  let W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞ := (C' ×ˢ B).indicator 1
  have hW : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] W :=
    measurable_const.indicator hprod
  have hlin := nodeAvgMeasure_lintegral (𝓕 := 𝓕) (P := P) ξ hξ hW
  have hmeasure : nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ (C' ×ˢ B) =
      ∫⁻ q, W q ∂nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ :=
    (lintegral_indicator_one (μ := nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ) hprod).symm
  rw [hmeasure, hlin]
  have hW_eq : (fun t ω' s => W ((t, ω'), s)) =
      fun t ω' s => C'.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω') *
        B.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    funext t ω' s
    simp only [W]
    by_cases h1 : (t, ω') ∈ C'
    · by_cases h2 : s ∈ B
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  refine lintegral_congr fun ω => ?_
  rw [hW_eq]
  have hv : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω' => C'.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) := by
    change Measurable[𝓕.predictable] (C'.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)))
    exact Measurable.indicator
      (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hC'
  exact (node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
    (v := fun t ω' => C'.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) hv ω).symm

omit [𝓕.IsRightContinuous] in
/-- Bounded-mark rectangles generate the predictable product σ-field. -/
private lemma node_generateFrom_rects :
    (𝓕.predictable.prod (inferInstance : MeasurableSpace S)) =
      MeasurableSpace.generateFrom
        {s : Set ((ℝ≥0 × Ω) × S) | ∃ (C' : Set (ℝ≥0 × Ω)) (B : Set S),
          MeasurableSet[𝓕.predictable] C' ∧ MeasurableSet B ∧ Bornology.IsBounded B ∧ s = C' ×ˢ B} := by
  apply le_antisymm
  · change MeasurableSpace.comap (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω) 𝓕.predictable ⊔
      MeasurableSpace.comap (Prod.snd : (ℝ≥0 × Ω) × S → S) (inferInstance : MeasurableSpace S) ≤
      MeasurableSpace.generateFrom
        {s : Set ((ℝ≥0 × Ω) × S) | ∃ (C' : Set (ℝ≥0 × Ω)) (B : Set S),
          MeasurableSet[𝓕.predictable] C' ∧ MeasurableSet B ∧ Bornology.IsBounded B ∧ s = C' ×ˢ B}
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro C' hC'
      rw [MeasurableSpace.map_def]
      have hpre : Prod.fst ⁻¹' C' = C' ×ˢ (Set.univ : Set S) := by ext p; simp
      rw [hpre]
      have hunion : C' ×ˢ (Set.univ : Set S) = ⋃ n, C' ×ˢ LocalizedSpace.seq S n := by
        ext p
        simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion]
        constructor
        · intro hp
          obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := p.2))
          exact ⟨n, hp, hn (Set.mem_singleton p.2)⟩
        · rintro ⟨n, hp, _⟩; exact hp
      rw [hunion]
      refine MeasurableSet.iUnion fun n => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨C', LocalizedSpace.seq S n, hC', LocalizedSpace.measurableSet_seq n,
          LocalizedSpace.isBounded_seq n, rfl⟩
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro B hB
      rw [MeasurableSpace.map_def]
      have hpre : Prod.snd ⁻¹' B = (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B := by ext p; simp
      rw [hpre]
      have hunion : (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B =
          ⋃ n, (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ (B ∩ LocalizedSpace.seq S n) := by
        ext p
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hp
          obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := p.2))
          exact ⟨n, hp, hn (Set.mem_singleton p.2)⟩
        · rintro ⟨n, hp, _⟩; exact hp
      rw [hunion]
      refine MeasurableSet.iUnion fun n => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B ∩ LocalizedSpace.seq S n, MeasurableSet.univ,
          hB.inter (LocalizedSpace.measurableSet_seq n),
          (LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨C', B, hC', hB, hb, rfl⟩
    exact MeasurableSet.prod hC' hB

/-- The cover set used in the proof of Theorem 10.21: all times at `0`, all times on a null
set `N`, and all times up to `τ`. -/
private def nodeCfn (N : Set Ω) (τ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {q | q.1 = 0 ∨ q.2 ∈ N ∨ (0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2)}

omit [𝓕.IsRightContinuous] in
/-- The Stieltjes integral of the indicator of `nodeCfn N τ` equals the terminal value of the
stopped process off `N`, and the terminal value off `N` on `N`. -/
private lemma node_stieltjesLIntegral_nodeCfn {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {N : Set Ω} {τ : Ω → WithTop ℝ≥0} (ω : Ω) :
    stieltjesLIntegral (fun t ω' =>
      (nodeCfn N τ).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) A ω =
      N.indicator (fun _ => terminalValue A ω) ω +
        Nᶜ.indicator (fun _ => terminalValue (stoppedProcess A τ) ω) ω := by
  unfold stieltjesLIntegral
  by_cases hωN : ω ∈ N
  · rw [Set.indicator_of_mem hωN, Set.indicator_of_notMem (by simp [hωN]), add_zero]
    have hcongr : (fun t : ℝ≥0 =>
        (nodeCfn N τ).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω)) = fun _ => (1 : ℝ≥0∞) := by
      funext t
      rw [Set.indicator_of_mem (show (t, ω) ∈ nodeCfn N τ from Or.inr (Or.inl hωN))]
    rw [hcongr]
    have hspec := (pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.2
    rw [show (∫⁻ t : ℝ≥0, (1 : ℝ≥0∞) ∂pathMeasure (fun t => A t ω)) =
        pathMeasure (fun t => A t ω) Set.univ by simp, hspec]
    unfold terminalValue
    congr 1
    funext t
    rw [hA.zero ω, sub_zero]
  · rw [Set.indicator_of_notMem hωN, Set.indicator_of_mem hωN, zero_add]
    have hzero0 : pathMeasure (fun t => A t ω) ({0} : Set ℝ≥0) = 0 := by
      rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
        ENNReal.ofReal_zero]
    have hae : ∀ᵐ t ∂pathMeasure (fun t => A t ω), t ≠ 0 := by
      rw [ae_iff]
      simpa using hzero0
    have hcongr : (fun t : ℝ≥0 =>
        (nodeCfn N τ).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω)) =ᵐ[pathMeasure (fun t => A t ω)]
        fun t => if 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0 := by
      filter_upwards [hae] with t ht
      have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hmem : (t, ω) ∈ nodeCfn N τ ↔ 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω := by
        simp [nodeCfn, hωN, ht, htpos]
      rw [Set.indicator_apply]
      by_cases h : (t, ω) ∈ nodeCfn N τ
      · rw [ite_eq_left h, ite_eq_left (hmem.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hmem.mpr h'))]
    rw [lintegral_congr_ae hcongr]
    exact node_stieltjesLIntegral_indicator_le_eq_terminalValue hA τ ω

/-- Equality of averaged measures for a compensator measure. -/
private lemma nodeAvgMeasure_eq_of_isCompensatorMeasure (ξ η : Ω → Measure (ℝ≥0 × S))
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    (hint : IsLocallyIntegrableMeasure 𝓕 P ξ)
    (hη : IsMarkedRandomMeasure η) (hcomp : IsCompensatorMeasure 𝓕 P ξ η) :
    nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ = nodeAvgMeasure (𝓕 := 𝓕) (P := P) η hη := by
  let C : Set (Set ((ℝ≥0 × Ω) × S)) :=
    {s | ∃ (C' : Set (ℝ≥0 × Ω)) (B : Set S),
      MeasurableSet[𝓕.predictable] C' ∧ MeasurableSet B ∧ Bornology.IsBounded B ∧ s = C' ×ˢ B}
  have hgen := node_generateFrom_rects (𝓕 := 𝓕) (S := S)
  have hC : IsPiSystem C := by
    rintro s ⟨C1, B1, hC1, hB1, hb1, rfl⟩ t ⟨C2, B2, hC2, hB2, hb2, rfl⟩ _
    refine ⟨C1 ∩ C2, B1 ∩ B2, hC1.inter hC2, hB1.inter hB2, ?_, ?_⟩
    · exact hb1.subset Set.inter_subset_left
    · ext q
      simp only [Set.mem_inter_iff, Set.mem_prod]
      tauto
  have hηadapt : IsAdaptedMeasure 𝓕 η := fun B hB hb =>
    (hcomp.isCompensator B hB hb).isIncreasingProcess.adapted
  have h_eq : ∀ s ∈ C, nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ s =
      nodeAvgMeasure (𝓕 := 𝓕) (P := P) η hη s := by
    rintro s ⟨C', B, hC', hB, hb, rfl⟩
    rw [nodeAvgMeasure_apply_rect (𝓕 := 𝓕) (P := P) ξ hξ hadapted hC' hB hb,
      nodeAvgMeasure_apply_rect (𝓕 := 𝓕) (P := P) η hη hηadapt hC' hB hb]
    have hcompB := hcomp.isCompensator B hB hb
    have hX := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
    have hXint := hint B hB hb
    have hY := hcompB.isIncreasingProcess
    have hYint := hcompB.hasLocallyIntegrableLimit
    have hYpred := hcompB.isPredictable
    have h10 := (isCompensator_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
      (X := markProcess ξ B) (Y := markProcess η B) h𝓕 hX hXint hY hYint hYpred).mp hcompB
    have hC'ind : Measurable[𝓕.predictable]
        (Function.uncurry fun t ω' => C'.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) (t, ω')) := by
      change Measurable[𝓕.predictable] (C'.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)))
      exact Measurable.indicator
        (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hC'
    exact h10 _ hC'ind
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ → Ω → WithTop ℝ≥0,
      ∀ n, IsLocalizingSequence 𝓕 (τ n) P ∧
        ∀ k, HasIntegrableLimit P
          (stoppedProcess (markProcess ξ (LocalizedSpace.seq S n)) (τ n k)) :=
    ⟨fun n => Classical.choose (hint (LocalizedSpace.seq S n)
        (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)),
      fun n => Classical.choose_spec (hint (LocalizedSpace.seq S n)
        (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n))⟩
  let N : Set Ω := {ω | ¬ ∀ n, Tendsto (fun k => τ n k ω) atTop (𝓝 ⊤)}
  have hNnull : P N = 0 := by
    exact ae_iff.mp (ae_all_iff.mpr fun n => (hτ n).1.tendsto_top)
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hNnull
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa [N] using hNnull
  let Cfn : ℕ × ℕ → Set (ℝ≥0 × Ω) := fun p => nodeCfn N (τ p.1 p.2)
  have hCfn : ∀ p, MeasurableSet[𝓕.predictable] (Cfn p) := by
    intro p
    have h0 : MeasurableSet[𝓕.predictable] {q : ℝ≥0 × Ω | q.1 = 0} := by
      have hEq : {q : ℝ≥0 × Ω | q.1 = 0} =
          (Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_prod,
          Set.mem_univ, and_true, not_lt, le_antisymm_iff, zero_le, and_true]
      rw [hEq]
      exact (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (0 : ℝ≥0))
        MeasurableSet.univ).compl
    have hN' : MeasurableSet[𝓕.predictable] {q : ℝ≥0 × Ω | q.2 ∈ N} := by
      have hEq : {q : ℝ≥0 × Ω | q.2 ∈ N} = Set.univ ×ˢ N := by ext q; simp
      rw [hEq, predictable_eq_generateFrom_prod]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨N, hNmeas, rfl⟩)
    have hloc : MeasurableSet[𝓕.predictable]
        {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ p.1 p.2 q.2} :=
      node_measurableSet_predictable_ioc_le_time ((hτ p.1).1.isStoppingTime p.2)
    have hEq : Cfn p = {q : ℝ≥0 × Ω | q.1 = 0} ∪
        ({q : ℝ≥0 × Ω | q.2 ∈ N} ∪
          {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ p.1 p.2 q.2}) := by
      ext q; simp [Cfn, nodeCfn]
    rw [hEq]
    exact h0.union (hN'.union hloc)
  let R : ℕ × ℕ → Set ((ℝ≥0 × Ω) × S) :=
    fun p => Cfn p ×ˢ LocalizedSpace.seq S p.1
  let T : Set (Set ((ℝ≥0 × Ω) × S)) := Set.range R
  have h_sub : T ⊆ C := by
    rintro s ⟨p, rfl⟩
    exact ⟨Cfn p, LocalizedSpace.seq S p.1, hCfn p,
      LocalizedSpace.measurableSet_seq p.1, LocalizedSpace.isBounded_seq p.1, rfl⟩
  have hc : T.Countable := Set.countable_range R
  have htop : ∀ s ∈ T, nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ s ≠ ∞ := by
    rintro s ⟨p, rfl⟩
    rw [nodeAvgMeasure_apply_rect (𝓕 := 𝓕) (P := P) ξ hξ hadapted (hCfn p)
      (LocalizedSpace.measurableSet_seq p.1) (LocalizedSpace.isBounded_seq p.1)]
    have hA := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted
      (LocalizedSpace.measurableSet_seq p.1) (LocalizedSpace.isBounded_seq p.1)
    have hpt : ∀ ω, stieltjesLIntegral (fun t ω' =>
        (Cfn p).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
        (markProcess ξ (LocalizedSpace.seq S p.1)) ω =
        N.indicator (fun _ => terminalValue (markProcess ξ (LocalizedSpace.seq S p.1)) ω) ω +
          Nᶜ.indicator (fun _ => terminalValue
            (stoppedProcess (markProcess ξ (LocalizedSpace.seq S p.1)) (τ p.1 p.2)) ω) ω := by
      intro ω
      dsimp only [Cfn]
      exact node_stieltjesLIntegral_nodeCfn (𝓕 := 𝓕) hA ω
    have hfin : ∫⁻ ω, stieltjesLIntegral (fun t ω' =>
          (Cfn p).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
          (markProcess ξ (LocalizedSpace.seq S p.1)) ω ∂P < ∞ := by
      calc ∫⁻ ω, stieltjesLIntegral (fun t ω' =>
            (Cfn p).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
            (markProcess ξ (LocalizedSpace.seq S p.1)) ω ∂P
          = ∫⁻ ω, (N.indicator (fun _ => terminalValue
                (markProcess ξ (LocalizedSpace.seq S p.1)) ω) ω +
              Nᶜ.indicator (fun _ => terminalValue
                (stoppedProcess (markProcess ξ (LocalizedSpace.seq S p.1)) (τ p.1 p.2)) ω) ω) ∂P :=
            lintegral_congr hpt
        _ = ∫⁻ ω, terminalValue
              (stoppedProcess (markProcess ξ (LocalizedSpace.seq S p.1)) (τ p.1 p.2)) ω ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hNae] with ω hωN
            rw [Set.indicator_of_notMem hωN, Set.indicator_of_mem hωN, zero_add]
        _ < ∞ := (hτ p.1).2 p.2
    exact ne_of_lt hfin
  have hU : ⋃₀ T = Set.univ := by
    ext q
    constructor
    · intro _; exact Set.mem_univ q
    · intro _
      rcases q with ⟨⟨t, ω⟩, s⟩
      obtain ⟨n, hn⟩ : ∃ n, s ∈ LocalizedSpace.seq S n := by
        have hs : s ∈ ⋃ n, LocalizedSpace.seq S n := by
          rw [LocalizedSpace.iUnion_seq]
          exact Set.mem_univ s
        simpa using hs
      by_cases ht : t = 0
      · refine ⟨R (n, 0), ⟨(n, 0), rfl⟩, ?_⟩
        exact ⟨Or.inl ht, hn⟩
      · by_cases hωN : ω ∈ N
        · refine ⟨R (n, 0), ⟨(n, 0), rfl⟩, ?_⟩
          exact ⟨Or.inr (Or.inl hωN), hn⟩
        · have hωgood_all : ∀ n, Tendsto (fun k => τ n k ω) atTop (𝓝 ⊤) := by
            simpa [N] using hωN
          have hωgood := hωgood_all n
          rw [WithTop.tendsto_nhds_top_iff] at hωgood
          have hev := hωgood t
          obtain ⟨k, hk⟩ := hev.exists
          refine ⟨R (n, k), ⟨(n, k), rfl⟩, ?_⟩
          exact ⟨Or.inr (Or.inr ⟨pos_iff_ne_zero.mpr ht, hk.le⟩), hn⟩
  exact Measure.ext_of_generateFrom_of_cover_subset hgen hC h_sub hc hU htop h_eq

/-- [kallenberg2021], before Theorem 10.21: for an adapted, locally integrable random measure `ξ`
and a predictable random measure `η` on `(0, ∞) × S`, `η` is a compensator of `ξ` iff
`E ∫ V dξ = E ∫ V dη` for every predictable process `V ≥ 0` on `ℝ₊ × S`. -/
theorem isCompensatorMeasure_iff_lintegral_eq {ξ η : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) (hη : IsMarkedRandomMeasure η)
    (hpred : IsPredictableMeasure 𝓕 η) :
    IsCompensatorMeasure 𝓕 P ξ η ↔ ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P := by
  constructor
  · intro hcomp V hV
    have hμeq : nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ =
        nodeAvgMeasure (𝓕 := 𝓕) (P := P) η hη :=
      nodeAvgMeasure_eq_of_isCompensatorMeasure ξ η h𝓕 hξ hadapted hint hη hcomp
    have hlinξ := nodeAvgMeasure_lintegral (𝓕 := 𝓕) (P := P) ξ hξ
      (W := fun q : (ℝ≥0 × Ω) × S => V q.1.1 q.1.2 q.2) hV
    have hlinη := nodeAvgMeasure_lintegral (𝓕 := 𝓕) (P := P) η hη
      (W := fun q : (ℝ≥0 × Ω) × S => V q.1.1 q.1.2 q.2) hV
    rw [← hlinξ, ← hlinη, hμeq]
  · intro hV
    refine ⟨hξ, hη, ?_⟩
    intro B hB hb
    have hηadapt : IsAdaptedMeasure 𝓕 η := fun B hB hb =>
      (hpred B hB hb).stronglyAdapted.adapted
    have hX := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
    have hXint := hint B hB hb
    have hY := isIncreasingProcess_markProcess (𝓕 := 𝓕) hη hηadapt hB hb
    have hYpred := hpred B hB hb
    have hYint : HasLocallyIntegrableLimit 𝓕 P (markProcess η B) := by
      obtain ⟨τ, hτloc, hτfin⟩ := hXint
      refine ⟨τ, hτloc, fun n => ?_⟩
      unfold HasIntegrableLimit
      let v : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω' =>
        if 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ n ω' then (1 : ℝ≥0∞) else 0
      have hv : Measurable[𝓕.predictable] (Function.uncurry v) :=
        Measurable.ite (node_measurableSet_predictable_ioc_le_time (hτloc.isStoppingTime n))
          measurable_const measurable_const
      have hBind : Measurable (B.indicator (fun _ : S => (1 : ℝ≥0∞))) :=
        Measurable.indicator measurable_const hB
      have hVn : IsPredictableOnMarks 𝓕 (fun t ω' s =>
          v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) :=
        isPredictableOnMarks_mul hv hBind
      have hptξ : ∀ ω, terminalValue (stoppedProcess (markProcess ξ B) (τ n)) ω =
          markedLIntegral (fun t ω' s =>
            v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) ξ ω := by
        intro ω
        rw [← node_stieltjesLIntegral_indicator_le_eq_terminalValue (𝓕 := 𝓕) hX (τ n) ω,
          node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hξ hadapted hB hb hv ω]
      have hptη : ∀ ω, terminalValue (stoppedProcess (markProcess η B) (τ n)) ω =
          markedLIntegral (fun t ω' s =>
            v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) η ω := by
        intro ω
        rw [← node_stieltjesLIntegral_indicator_le_eq_terminalValue (𝓕 := 𝓕) hY (τ n) ω,
          node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hη hηadapt hB hb hv ω]
      calc ∫⁻ ω, terminalValue (stoppedProcess (markProcess η B) (τ n)) ω ∂P
          = ∫⁻ ω, markedLIntegral (fun t ω' s =>
              v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) η ω ∂P := lintegral_congr hptη
        _ = ∫⁻ ω, markedLIntegral (fun t ω' s =>
              v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) ξ ω ∂P := (hV _ hVn).symm
        _ = ∫⁻ ω, terminalValue (stoppedProcess (markProcess ξ B) (τ n)) ω ∂P :=
              lintegral_congr fun ω => (hptξ ω).symm
        _ < ∞ := hτfin n
    refine (isCompensator_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
      (X := markProcess ξ B) (Y := markProcess η B) h𝓕 hX hXint hY hYint hYpred).mpr ?_
    intro v hv
    have hBind : Measurable (B.indicator (fun _ : S => (1 : ℝ≥0∞))) :=
      Measurable.indicator measurable_const hB
    have hVv : IsPredictableOnMarks 𝓕 (fun t ω' s =>
        v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) :=
      isPredictableOnMarks_mul hv hBind
    calc ∫⁻ ω, stieltjesLIntegral v (markProcess ξ B) ω ∂P
        = ∫⁻ ω, markedLIntegral (fun t ω' s =>
            v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) ξ ω ∂P :=
          lintegral_congr fun ω =>
            node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hξ hadapted hB hb hv ω
      _ = ∫⁻ ω, markedLIntegral (fun t ω' s =>
            v t ω' * B.indicator (fun _ => (1 : ℝ≥0∞)) s) η ω ∂P := hV _ hVv
      _ = ∫⁻ ω, stieltjesLIntegral v (markProcess η B) ω ∂P :=
          (lintegral_congr fun ω =>
            node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hη hηadapt hB hb hv ω).symm

end Basic

section PredictableIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For `s = (u, ∞) × A` with `A ∈ 𝓕_u` and `f` measurable for `𝓕_u`, the function
`p ↦ f p.2` on `s` and `0` outside `s` is predictable. -/
private lemma node_measurable_indicator_Ioi_prod {E : Type*} [Zero E] [MeasurableSpace E]
    {u : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 u] A)
    {f : Ω → E} (hf : Measurable[𝓕 u] f) :
    Measurable[𝓕.predictable]
      ((Set.Ioi u ×ˢ A).indicator (fun p : ℝ≥0 × Ω => f p.2)) := by
  intro B hB
  by_cases h0 : (0 : E) ∈ B
  · have hset : (Set.Ioi u ×ˢ A).indicator (fun p : ℝ≥0 × Ω => f p.2) ⁻¹' B =
        (Set.Ioi u ×ˢ (A ∩ f ⁻¹' B)) ∪ (Set.Ioi u ×ˢ A)ᶜ := by
      ext p
      rw [Set.mem_preimage]
      by_cases hp : p ∈ Set.Ioi u ×ˢ A
      · rw [Set.indicator_of_mem hp]
        have hmem : p ∈ Set.Ioi u ×ˢ (A ∩ f ⁻¹' B) ↔ f p.2 ∈ B := by
          constructor
          · rintro ⟨hpu, hpA, hfB⟩; exact hfB
          · intro hfB; exact ⟨hp.1, hp.2, hfB⟩
        rw [Set.mem_union, hmem]
        simp [hp]
      · rw [Set.indicator_of_notMem hp]
        exact ⟨fun _ => Or.inr hp, fun _ => h0⟩
    rw [hset]
    exact (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (hA.inter (hf hB))).union
      (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) hA).compl
  · have hset : (Set.Ioi u ×ˢ A).indicator (fun p : ℝ≥0 × Ω => f p.2) ⁻¹' B =
        Set.Ioi u ×ˢ (A ∩ f ⁻¹' B) := by
      ext p
      rw [Set.mem_preimage]
      by_cases hp : p ∈ Set.Ioi u ×ˢ A
      · rw [Set.indicator_of_mem hp]
        simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hfB; exact ⟨hp.1, hp.2, hfB⟩
        · rintro ⟨_, _, hfB⟩; exact hfB
      · rw [Set.indicator_of_notMem hp]
        exact ⟨fun h => absurd h h0,
          fun h => absurd (Set.mem_prod.mpr ⟨h.1, h.2.1⟩) hp⟩
    rw [hset]
    exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (hA.inter (hf hB))

/-- The predictable integral of a predictable nonnegative process with respect to a predictable
increasing process is predictable. -/
private lemma node_measurable_stieltjesLIntegral_ioc {X : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hXpred : IsStronglyPredictable 𝓕 X)
    {g : ℝ≥0 → Ω → ℝ≥0∞} (hg : Measurable[𝓕.predictable] (Function.uncurry g)) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
      ∫⁻ s in Set.Ioc 0 p.1, g s p.2 ∂pathMeasure (fun t => X t p.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let F : Set (ℝ≥0 × Ω) → (ℝ≥0 × Ω) → ℝ≥0∞ := fun D p =>
    pathMeasure (fun t => X t p.2) ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1)
  have hgen := predictable_eq_generateFrom_prod (𝓕 := 𝓕)
  let gens : Set (Set (ℝ≥0 × Ω)) :=
    {B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}
  have hpi : IsPiSystem gens := by
    rintro s (⟨A, hA, rfl⟩ | ⟨u, A, hA, rfl⟩) t' (⟨B, hB, rfl⟩ | ⟨v, B, hB, rfl⟩) _
    · refine Or.inl ⟨A ∩ B, hA.inter hB, ?_⟩
      ext p; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_inter_iff]
    · refine Or.inr ⟨v, A ∩ B, ?_, ?_⟩
      · exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ v) A hA).inter hB
      · ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
        tauto
    · refine Or.inr ⟨u, A ∩ B, ?_, ?_⟩
      · exact hA.inter ((𝓕.mono (zero_le : (0 : ℝ≥0) ≤ u) B hB))
      · ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
        tauto
    · refine Or.inr ⟨max u v, A ∩ B, ?_, ?_⟩
      · exact (𝓕.mono (le_max_left u v) A hA).inter (𝓕.mono (le_max_right u v) B hB)
      · ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, max_lt_iff]
        tauto
  have hF : ∀ D, MeasurableSet[𝓕.predictable] D → Measurable[𝓕.predictable] (F D) := by
    intro D hD
    induction D, hD using MeasurableSpace.induction_on_inter hgen hpi with
    | empty =>
      have hz : F ∅ = fun _ => 0 := by
        funext p
        simp [F]
      rw [hz]
      exact measurable_const
    | basic D hDmem =>
      rcases hDmem with ⟨A, hA, rfl⟩ | ⟨u, A, hA, rfl⟩
      · have hfun : F (Set.univ ×ˢ A) = fun p : ℝ≥0 × Ω =>
            if p.2 ∈ A then ENNReal.ofReal (X p.1 p.2) else 0 := by
          funext p
          dsimp only [F]
          by_cases hp : p.2 ∈ A
          · have hset : {s : ℝ≥0 | (s, p.2) ∈ Set.univ ×ˢ A} = Set.univ := by
              ext s; simp [hp]
            rw [hset, Set.univ_inter,
              (pathMeasure_spec (hX.mono p.2) (hX.isRightContinuous p.2)).1 0 p.1,
              hX.zero p.2, sub_zero]
            simp [hp]
          · have hset : {s : ℝ≥0 | (s, p.2) ∈ Set.univ ×ˢ A} = ∅ := by
              ext s; simp [hp]
            rw [hset, Set.empty_inter, measure_empty]
            simp [hp]
        rw [hfun]
        have hXm : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => ENNReal.ofReal (X p.1 p.2) :=
          ENNReal.measurable_ofReal.comp hXpred.measurable
        have hset : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ A) := by
          rw [hgen]
          exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)
        have hfun2 : (fun p : ℝ≥0 × Ω =>
            if p.2 ∈ A then ENNReal.ofReal (X p.1 p.2) else 0) =
            (Set.univ ×ˢ A).indicator (fun p : ℝ≥0 × Ω => ENNReal.ofReal (X p.1 p.2)) := by
          funext p
          by_cases hp : p.2 ∈ A
          · rw [ite_eq_left hp, Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hp⟩)]
          · rw [ite_eq_right hp, Set.indicator_of_notMem (by simp [hp])]
        rw [hfun2]
        exact Measurable.indicator hXm hset
      · let s : Set (ℝ≥0 × Ω) := Set.Ioi u ×ˢ A
        have hs : MeasurableSet[𝓕.predictable] s := by
          rw [hgen]
          exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨u, A, hA, rfl⟩)
        have hXum : Measurable[𝓕.predictable]
            (s.indicator (fun p : ℝ≥0 × Ω => X u p.2)) :=
          node_measurable_indicator_Ioi_prod (𝓕 := 𝓕) hA
            (hXpred.stronglyAdapted u).measurable
        have hfun : F (Set.Ioi u ×ˢ A) = s.indicator (fun p : ℝ≥0 × Ω =>
            ENNReal.ofReal (X p.1 p.2 - s.indicator (fun p : ℝ≥0 × Ω => X u p.2) p)) := by
          funext p
          dsimp only [F]
          by_cases hp : p ∈ s
          · have hset : {r : ℝ≥0 | (r, p.2) ∈ Set.Ioi u ×ˢ A} ∩ Set.Ioc 0 p.1 =
                Set.Ioc u p.1 := by
              ext r
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi,
                Set.mem_Ioc]
              constructor
              · rintro ⟨⟨hur, _⟩, _, hle⟩
                exact ⟨hur, hle⟩
              · rintro ⟨hur, hle⟩
                exact ⟨⟨hur, (Set.mem_prod.mp hp).2⟩,
                  lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ u) hur, hle⟩
            rw [hset, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
              (pathMeasure_spec (hX.mono p.2) (hX.isRightContinuous p.2)).1 u p.1]
          · have hset : {r : ℝ≥0 | (r, p.2) ∈ Set.Ioi u ×ˢ A} ∩ Set.Ioc 0 p.1 = ∅ := by
              ext r
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨hur, hpA⟩, _, hle⟩
              exact hp (Set.mem_prod.mpr ⟨lt_of_lt_of_le hur hle, hpA⟩)
            rw [hset, measure_empty, Set.indicator_of_notMem hp]
        rw [hfun]
        have hinner : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
            ENNReal.ofReal (X p.1 p.2 - s.indicator (fun p : ℝ≥0 × Ω => X u p.2) p) :=
          ENNReal.measurable_ofReal.comp (hXpred.measurable.sub hXum)
        exact Measurable.indicator hinner hs
    | compl D hDm ih =>
      have hfun : F Dᶜ = fun p : ℝ≥0 × Ω =>
          pathMeasure (fun t => X t p.2) (Set.Ioc 0 p.1) - F D p := by
        funext p
        dsimp only [F]
        have hsub : {s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1 ⊆ Set.Ioc 0 p.1 :=
          Set.inter_subset_right
        have hdiff : {s : ℝ≥0 | (s, p.2) ∈ Dᶜ} ∩ Set.Ioc 0 p.1 =
            Set.Ioc 0 p.1 \ ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1) := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        have hmeas : MeasurableSet ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1) :=
          ((node_measurable_eval_predictable (𝓕 := 𝓕) p.2) hDm).inter measurableSet_Ioc
        have hle : pathMeasure (fun t => X t p.2) ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1) ≤
            pathMeasure (fun t => X t p.2) (Set.Ioc 0 p.1) := measure_mono hsub
        have hlt : pathMeasure (fun t => X t p.2) (Set.Ioc 0 p.1) < ∞ := by
          rw [(pathMeasure_spec (hX.mono p.2) (hX.isRightContinuous p.2)).1 0 p.1,
            hX.zero p.2, sub_zero]
          exact ENNReal.ofReal_lt_top
        have hfin : pathMeasure (fun t => X t p.2)
            ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1) ≠ ∞ :=
          (lt_of_le_of_lt hle hlt).ne
        rw [hdiff, measure_sdiff hsub hmeas.nullMeasurableSet hfin]
      rw [hfun]
      have htop : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
          pathMeasure (fun t => X t p.2) (Set.Ioc 0 p.1) := by
        have hEq : (fun p : ℝ≥0 × Ω => pathMeasure (fun t => X t p.2) (Set.Ioc 0 p.1)) =
            fun p : ℝ≥0 × Ω => ENNReal.ofReal (X p.1 p.2) := by
          funext p
          rw [(pathMeasure_spec (hX.mono p.2) (hX.isRightContinuous p.2)).1 0 p.1,
            hX.zero p.2, sub_zero]
        rw [hEq]
        exact ENNReal.measurable_ofReal.comp hXpred.measurable
      exact htop.sub ih
    | iUnion f hfd hfm ihf =>
      have hfun : F (⋃ i, f i) = fun p : ℝ≥0 × Ω => ∑' i, F (f i) p := by
        funext p
        dsimp only [F]
        have hset : {s : ℝ≥0 | (s, p.2) ∈ ⋃ i, f i} ∩ Set.Ioc 0 p.1 =
            ⋃ i, {s : ℝ≥0 | (s, p.2) ∈ f i} ∩ Set.Ioc 0 p.1 := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
          tauto
        rw [hset]
        refine measure_iUnion ?_ (fun i =>
          ((node_measurable_eval_predictable (𝓕 := 𝓕) p.2) (hfm i)).inter measurableSet_Ioc)
        intro i j hij
        refine Set.disjoint_left.mpr ?_
        intro s hs hs'
        exact Set.disjoint_left.mp (hfd hij) hs.1 hs'.1
      rw [hfun]
      exact Measurable.tsum ihf
  have hS : ∀ D, MeasurableSet[𝓕.predictable] D →
      Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2)
          ∂pathMeasure (fun t => X t p.2) := by
    intro D hD
    have hEq : (fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2)
          ∂pathMeasure (fun t => X t p.2)) = F D := by
      funext p
      dsimp only [F]
      have hpre : MeasurableSet {s : ℝ≥0 | (s, p.2) ∈ D} :=
        (node_measurable_eval_predictable (𝓕 := 𝓕) p.2) hD
      have hfun : (fun s : ℝ≥0 => D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2)) =
          ({s : ℝ≥0 | (s, p.2) ∈ D}).indicator (1 : ℝ≥0 → ℝ≥0∞) := by
        funext s
        rfl
      rw [hfun]
      have hli : ∫⁻ a : ℝ≥0, ({s : ℝ≥0 | (s, p.2) ∈ D}).indicator
            (1 : ℝ≥0 → ℝ≥0∞) a ∂((pathMeasure (fun t => X t p.2)).restrict (Set.Ioc 0 p.1)) =
          (pathMeasure (fun t => X t p.2)) ({s : ℝ≥0 | (s, p.2) ∈ D} ∩ Set.Ioc 0 p.1) := by
        rw [lintegral_indicator_one hpre, Measure.restrict_apply hpre]
      rw [hli]
    rw [hEq]
    exact hF D hD
  refine Measurable.ennreal_induction (mα := 𝓕.predictable)
    (motive := fun f : (ℝ≥0 × Ω) → ℝ≥0∞ =>
      Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, f (s, p.2) ∂pathMeasure (fun t => X t p.2))
    (f := Function.uncurry g) ?_ ?_ ?_ hg
  · intro c D hD
    have hEq : (fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, (D.indicator fun _ => c) (s, p.2)
          ∂pathMeasure (fun t => X t p.2)) =
        fun p : ℝ≥0 × Ω => c * (∫⁻ s in Set.Ioc 0 p.1,
          D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2)
          ∂pathMeasure (fun t => X t p.2)) := by
      funext p
      have hfun : (fun s : ℝ≥0 => (D.indicator fun _ => c) (s, p.2)) =
          fun s : ℝ≥0 => c * D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2) := by
        funext s
        by_cases hs : (s, p.2) ∈ D
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_one]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
      rw [hfun]
      have hpre : MeasurableSet {s : ℝ≥0 | (s, p.2) ∈ D} :=
        (node_measurable_eval_predictable (𝓕 := 𝓕) p.2) hD
      have hm : Measurable fun s : ℝ≥0 => D.indicator (fun _ => (1 : ℝ≥0∞)) (s, p.2) := by
        have h := (measurable_const : Measurable fun _ : ℝ≥0 => (1 : ℝ≥0∞)).indicator hpre
        convert h using 1
        funext s
        simp [Set.indicator_apply]
      exact lintegral_const_mul c hm
    rw [hEq]
    exact (hS D hD).const_mul c
  · intro f g' hdisj hf hg' ihf ihg'
    have hEq : (fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, (f + g') (s, p.2)
          ∂pathMeasure (fun t => X t p.2)) =
        fun p : ℝ≥0 × Ω =>
          (∫⁻ s in Set.Ioc 0 p.1, f (s, p.2) ∂pathMeasure (fun t => X t p.2)) +
          (∫⁻ s in Set.Ioc 0 p.1, g' (s, p.2) ∂pathMeasure (fun t => X t p.2)) := by
      funext p
      have hmf : Measurable fun s : ℝ≥0 => f (s, p.2) :=
        hf.comp (node_measurable_eval_predictable (𝓕 := 𝓕) p.2)
      exact lintegral_add_left hmf _
    rw [hEq]
    exact ihf.add ihg'
  · intro f hf hmono ihf
    have hEq : (fun p : ℝ≥0 × Ω =>
        ∫⁻ s in Set.Ioc 0 p.1, (fun q : ℝ≥0 × Ω => ⨆ n, f n q) (s, p.2)
          ∂pathMeasure (fun t => X t p.2)) =
        fun p : ℝ≥0 × Ω => ⨆ n,
          ∫⁻ s in Set.Ioc 0 p.1, f n (s, p.2)
            ∂pathMeasure (fun t => X t p.2) := by
      funext p
      have hfun : (fun s : ℝ≥0 => (fun q : ℝ≥0 × Ω => ⨆ n, f n q) (s, p.2)) =
          fun s : ℝ≥0 => ⨆ n, f n (s, p.2) := by
        funext s
        rfl
      rw [hfun]
      refine lintegral_iSup (fun n => ?_) (fun m n hmn s => hmono hmn (s, p.2))
      exact (hf n).comp (node_measurable_eval_predictable (𝓕 := 𝓕) p.2)
    rw [hEq]
    exact Measurable.iSup ihf

end PredictableIntegral

section Existence

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

omit [𝓕.IsRightContinuous] in
/-- For a marked random measure `ξ`, the function `ω ↦ ∫ V dξ` is measurable for every
predictable-on-marks `V ≥ 0`. -/
private lemma node_measurable_markedLIntegral {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V) :
    Measurable fun ω => markedLIntegral V ξ ω := by
  have hinst := nodeMarkedKernel_isSFinite ξ hξ
  let _ : MeasurableSpace ((ℝ≥0 × Ω) × S) := 𝓕.predictable.prod inferInstance
  let W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞ := fun q => V q.1.1 q.1.2 q.2
  have hW : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] W := hV
  let f : Ω → (ℝ≥0 × S) → ℝ≥0∞ := fun ω p => W (nodeSwap (ω, p))
  have hf : Measurable (Function.uncurry f) :=
    hW.comp (nodeSwap_measurable_pred (𝓕 := 𝓕) (Ω := Ω) (S := S))
  have hmeas := Measurable.lintegral_kernel_prod_right (κ := nodeMarkedKernel ξ hξ) (f := f) hf
  convert hmeas using 1
  funext ω
  rw [nodeMarkedKernel_apply ξ hξ ω]
  rfl

end Existence

section BoxHelpers

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The Stieltjes integral of the constant `1` against an increasing process is its terminal value.
-/
private lemma node_stieltjesLIntegral_one_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    stieltjesLIntegral (fun _ _ => (1 : ℝ≥0∞)) A ω = terminalValue A ω := by
  unfold stieltjesLIntegral
  rw [show (∫⁻ t : ℝ≥0, (1 : ℝ≥0∞) ∂pathMeasure fun t => A t ω) =
      pathMeasure (fun t => A t ω) Set.univ by simp]
  rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.2]
  unfold terminalValue
  congr 1
  funext t
  rw [hA.zero ω, sub_zero]

/-- The π-system `{(0, t] | t : ℝ≥0} ∪ {{0}}` generates the Borel σ-field on `ℝ≥0`. -/
private lemma node_generateFrom_Ioc_zero :
    (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom
        (Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}} : Set (Set ℝ≥0)) := by
  let C : Set (Set ℝ≥0) := Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
  have hborel_le : borel ℝ≥0 ≤ MeasurableSpace.generateFrom C := by
    rw [borel_eq_generateFrom_Ioc_le]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨l, u, hlu, rfl⟩
    by_cases hl : l = 0
    · subst hl
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨u, rfl⟩)
    · have hpos : 0 < l := pos_iff_ne_zero.mpr hl
      have hset : Set.Ioc l u = Set.Ioc 0 u \ Set.Ioc 0 l := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_sdiff]
        constructor
        · rintro ⟨hly, hyu⟩
          exact ⟨⟨lt_trans hpos hly, hyu⟩, fun h => (not_lt_of_ge h.2) hly⟩
        · rintro ⟨⟨h0y, hyu⟩, hnot⟩
          exact ⟨by_contra fun h => hnot ⟨h0y, le_of_not_gt h⟩, hyu⟩
      rw [hset]
      exact (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨u, rfl⟩)).diff
        (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨l, rfl⟩))
  have hborel_ge : MeasurableSpace.generateFrom C ≤ borel ℝ≥0 := by
    rw [← BorelSpace.measurable_eq (α := ℝ≥0)]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s (⟨t, rfl⟩ | rfl)
    · exact measurableSet_Ioc
    · exact measurableSet_singleton 0
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    exact le_antisymm hborel_le hborel_ge
  exact hgen

/-- Stopping an increasing process at a random time preserves monotonicity of every path. -/
private lemma node_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (τ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stoppedProcess A τ s ω ≤ stoppedProcess A τ t ω := by
  have hmin : min (s : WithTop ℝ≥0) (τ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
  have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  exact hA.mono ω (WithTop.untopA_mono hnt hmin)

/-- Stopping a right-continuous path at a random time preserves right-continuity. -/
private lemma node_isRightContinuous_stoppedProcess {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t => X t ω) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsRightContinuous fun t => stoppedProcess X τ t ω := by
  intro a
  rcases hτ : τ ω with _ | c
  · have hfun : (fun t : ℝ≥0 => stoppedProcess X τ t ω) = fun t => X t ω := by
      funext t
      simp only [stoppedProcess, hτ]
      rfl
    rw [hfun]
    exact hrc ω a
  · by_cases hac : a < c
    · have ha_eq : stoppedProcess X τ a ω = X a ω := by
        have h : (a : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hac.le
        rw [stoppedProcess_eq_of_le h]
      have hfun : (fun t : ℝ≥0 => X t ω) =ᶠ[𝓝[>] a]
          fun t => stoppedProcess X τ t ω := by
        filter_upwards [Ioo_mem_nhdsGT hac] with t ht
        have h : (t : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 ht.2.le
        exact (stoppedProcess_eq_of_le h).symm
      change Tendsto (fun t : ℝ≥0 => stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact (hrc ω a).congr' hfun
    · have hca : c ≤ a := le_of_not_gt hac
      have ha_eq : stoppedProcess X τ a ω = X c ω := by
        have h : τ ω ≤ (a : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hca
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      have hfun : (fun _ : ℝ≥0 => X c ω) =ᶠ[𝓝[>] a]
          fun t => stoppedProcess X τ t ω := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h : τ ω ≤ (t : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 (hca.trans ht.le)
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      change Tendsto (fun t : ℝ≥0 => stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact tendsto_const_nhds.congr' hfun

/-- Stopping an increasing process at a random time restricts its Stieltjes measure to the times
before the random time. -/
private lemma node_pathMeasure_stoppedProcess_eq_restrict {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathMeasure (fun t => stoppedProcess A τ t ω) =
      (pathMeasure (fun t => A t ω)).restrict {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω} := by
  let C : Set (Set ℝ≥0) := Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
  have hpi : IsPiSystem C := by
    rintro s (⟨a, rfl⟩ | rfl) t' (⟨b, rfl⟩ | rfl) _
    · refine Or.inl ⟨min a b, ?_⟩
      rw [Set.Ioc_inter_Ioc]
      simp
    · refine Or.inl ⟨0, ?_⟩
      have h0empty : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact (lt_irrefl (0 : ℝ≥0)) (lt_of_lt_of_le h0 hle)
      have hempty : Set.Ioc (0 : ℝ≥0) a ∩ ({0} : Set ℝ≥0) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, _⟩, rfl⟩
        exact (lt_irrefl (0 : ℝ≥0)) h0
      change Set.Ioc (0 : ℝ≥0) 0 = Set.Ioc (0 : ℝ≥0) a ∩ ({0} : Set ℝ≥0)
      rw [h0empty, hempty]
    · refine Or.inl ⟨0, ?_⟩
      have h0empty : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact (lt_irrefl (0 : ℝ≥0)) (lt_of_lt_of_le h0 hle)
      have hempty : ({0} : Set ℝ≥0) ∩ Set.Ioc (0 : ℝ≥0) b = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, ⟨h0, _⟩⟩
        exact (lt_irrefl (0 : ℝ≥0)) h0
      change Set.Ioc (0 : ℝ≥0) 0 = ({0} : Set ℝ≥0) ∩ Set.Ioc (0 : ℝ≥0) b
      rw [h0empty, hempty]
    · refine Or.inr ?_
      ext y
      simp
  have hYmono : Monotone fun t => stoppedProcess A τ t ω :=
    fun s t hst => node_stoppedProcess_mono hA τ hst ω
  have hYrc : IsRightContinuous fun t => stoppedProcess A τ t ω :=
    node_isRightContinuous_stoppedProcess hA.isRightContinuous τ ω
  have hYzero : stoppedProcess A τ 0 ω = 0 := by
    simp [stoppedProcess, hA.zero ω]
  have hXzero : A 0 ω = 0 := hA.zero ω
  have hpath0 : pathMeasure (fun u => A u ω) ({0} : Set ℝ≥0) = 0 := by
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom C :=
    node_generateFrom_Ioc_zero
  have h_eq : ∀ s ∈ C, pathMeasure (fun t => stoppedProcess A τ t ω) s =
      (pathMeasure (fun t => A t ω)).restrict {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω} s := by
    rintro s (⟨t, rfl⟩ | rfl)
    · let m : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
      have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
      have hpre : Set.Ioc (0 : ℝ≥0) t ∩ {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω} =
          Set.Ioc (0 : ℝ≥0) m := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, m]
        constructor
        · rintro ⟨⟨hu0, hut⟩, hle⟩
          refine ⟨hu0, ?_⟩
          exact (WithTop.le_untopA_iff hnt).mpr
            (le_min (WithTop.coe_le_coe.mpr hut) hle)
        · rintro ⟨hu0, hum⟩
          have hmin : (u : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
            (WithTop.le_untopA_iff hnt).mp hum
          exact ⟨⟨hu0, WithTop.coe_le_coe.mp (le_trans hmin (min_le_left _ _))⟩,
            le_trans hmin (min_le_right _ _)⟩
      calc
        pathMeasure (fun u => stoppedProcess A τ u ω) (Set.Ioc 0 t)
            = ENNReal.ofReal (stoppedProcess A τ t ω) := by
              rw [(pathMeasure_spec hYmono hYrc).1 0 t, hYzero, sub_zero]
        _ = ENNReal.ofReal (A m ω) := rfl
        _ = ENNReal.ofReal (A m ω - A 0 ω) := by rw [hXzero, sub_zero]
        _ = pathMeasure (fun u => A u ω) (Set.Ioc 0 m) :=
              ((pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).1 0 m).symm
        _ = pathMeasure (fun u => A u ω)
              (Set.Ioc (0 : ℝ≥0) t ∩ {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω}) := by rw [hpre]
        _ = (pathMeasure (fun u => A u ω)).restrict
              {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω} (Set.Ioc 0 t) :=
              (Measure.restrict_apply measurableSet_Ioc).symm
    · rw [(pathMeasure_spec hYmono hYrc).2.1 0, pathJump_zero, ENNReal.ofReal_zero,
        Measure.restrict_apply (measurableSet_singleton 0)]
      exact (measure_mono_null Set.inter_subset_left hpath0).symm
  refine Measure.ext_of_generateFrom_of_iUnion C
    (fun i : ℕ => if i = 0 then ({0} : Set ℝ≥0) else Set.Ioc (0 : ℝ≥0) (i : ℝ≥0)) hgen hpi ?_ ?_ ?_ h_eq
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx; refine ⟨0, ?_⟩; simp
    · have hxpos : 0 < x := pos_iff_ne_zero.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      have hnx : x ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; simpa using hn
      refine ⟨n + 1, ?_⟩
      have hne : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
      simp only [hne, ↓reduceIte]
      refine ⟨hxpos, ?_⟩
      exact hnx.trans (Nat.cast_le.mpr (Nat.le_succ n))
  · intro i
    by_cases hi : i = 0
    · subst hi; simp [C]
    · simp only [hi, ↓reduceIte, C]; exact Or.inl ⟨(i : ℝ≥0), rfl⟩
  · intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      rw [(pathMeasure_spec hYmono hYrc).2.1 0, pathJump_zero, ENNReal.ofReal_zero]
      exact ENNReal.zero_ne_top
    · simp only [hi, ↓reduceIte]
      rw [(pathMeasure_spec hYmono hYrc).1 0 (i : ℝ≥0), hYzero, sub_zero]
      exact ENNReal.ofReal_ne_top

/-- The Stieltjes integral of a predictable weight times the indicator of `(0, τ]` against an
increasing process equals the Stieltjes integral of the weight against the stopped process. -/
private lemma node_stieltjesLIntegral_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {v : ℝ≥0 → Ω → ℝ≥0∞} (hv : Measurable[𝓕.predictable] (Function.uncurry v)) (ω : Ω) :
    stieltjesLIntegral (fun t ω' =>
      v t ω' * ({q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2}.indicator
        (fun _ => (1 : ℝ≥0∞)) (t, ω'))) A ω =
      stieltjesLIntegral v (stoppedProcess A τ) ω := by
  let C : Set (ℝ≥0 × Ω) := {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2}
  have hC : MeasurableSet[𝓕.predictable] C := node_measurableSet_predictable_ioc_le_time hτ
  let s : Set ℝ≥0 := {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}
  have hs : MeasurableSet s := by
    cases hτω : τ ω with
    | top =>
      have hset : s = Set.univ := by
        ext t
        simp only [s, Set.mem_ofPred_eq, Set.mem_univ, hτω, iff_true]
        exact le_top
      rw [hset]; exact MeasurableSet.univ
    | coe r =>
      have hset : s = Set.Iic r := by
        ext t
        simp only [s, Set.mem_ofPred_eq, Set.mem_Iic, hτω]
        exact WithTop.coe_le_coe
      rw [hset]; exact measurableSet_Iic
  have hpath0 : pathMeasure (fun t => A t ω) ({0} : Set ℝ≥0) = 0 := by
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hslice : Measurable fun t : ℝ≥0 => v t ω :=
    hv.comp (node_measurable_eval_predictable (𝓕 := 𝓕) ω)
  have hae : ∀ᵐ t ∂pathMeasure (fun t => A t ω), t ≠ 0 := by
    rw [ae_iff]
    simpa using hpath0
  unfold stieltjesLIntegral
  rw [node_pathMeasure_stoppedProcess_eq_restrict hA τ ω]
  symm
  calc
    ∫⁻ t, v t ω ∂(pathMeasure (fun t => A t ω)).restrict s
        = ∫⁻ t, s.indicator (fun t => v t ω) t ∂pathMeasure (fun t => A t ω) :=
          (lintegral_indicator hs (fun t => v t ω)).symm
    _ = ∫⁻ t, (fun t ω' => v t ω' * C.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) t ω
          ∂pathMeasure (fun t => A t ω) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with t ht
          have htpos : 0 < t := pos_iff_ne_zero.mpr ht
          have hmem : t ∈ s ↔ (t, ω) ∈ C := by
            simp only [s, C, Set.mem_ofPred_eq, htpos, true_and]
          rw [Set.indicator_apply]
          by_cases h : t ∈ s
          · rw [ite_eq_left h, Set.indicator_of_mem (hmem.mp h)]
            simp
          · rw [ite_eq_right h]
            have hnot : (t, ω) ∉ C := fun hh => h (hmem.mpr hh)
            simp [Set.indicator_of_notMem hnot]

/-- Stopping an increasing process at an earlier random time increases its terminal value. -/
private lemma node_terminalValue_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω) (ω : Ω) :
    terminalValue (stoppedProcess A σ) ω ≤ terminalValue (stoppedProcess A τ) ω := by
  unfold terminalValue
  refine iSup_le fun t => ?_
  have hmin : min (t : WithTop ℝ≥0) (σ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min_left _ (hστ ω)
  have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle_untop : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (τ ω)).untopA :=
    WithTop.untopA_mono (x := min (t : WithTop ℝ≥0) (τ ω))
      (y := min (t : WithTop ℝ≥0) (σ ω)) hnt hmin
  have hle : stoppedProcess A σ t ω ≤ stoppedProcess A τ t ω := hA.mono ω hle_untop
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_iSup (fun t => ENNReal.ofReal (stoppedProcess A τ t ω)) t)

/-- Stopping an increasing process at an earlier random time preserves integrability of its limit.
-/
private lemma node_hasIntegrableLimit_stoppedProcess_of_le {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω)
    (hint : HasIntegrableLimit P (stoppedProcess A τ)) :
    HasIntegrableLimit P (stoppedProcess A σ) := by
  unfold HasIntegrableLimit at hint ⊢
  exact lt_of_le_of_lt (lintegral_mono fun ω => node_terminalValue_stoppedProcess_mono hA hστ ω) hint

/-- A right-continuous process measurable at each time is jointly measurable up to each fixed
time, with respect to the σ-field at that time. -/
private lemma node_measurable_uncurry_of_isRightContinuous {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s => f s ω) :
    Measurable fun p : Set.Iic t × Ω => f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s => ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k => Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ => rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω => f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω => f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n =>
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω => (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k => f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k => c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s => f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

/-- An adapted right-continuous process is progressive. -/
private lemma node_isProgressive_of_adapted_isRightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t => X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  exact node_measurable_uncurry_of_isRightContinuous
    (fun s hs => (hX s).mono (𝓕.mono hs) le_rfl) hrc

/-- Stopping an increasing process at a stopping time gives an increasing process. -/
private lemma node_isIncreasingProcess_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsIncreasingProcess 𝓕 (stoppedProcess A τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((node_isProgressive_of_adapted_isRightContinuous hA.adapted hA.isRightContinuous).isStronglyProgressive.stoppedProcess hτ).isProgressive.adapted
  · intro ω
    simp [stoppedProcess, hA.zero ω]
  · intro ω s t hst
    exact node_stoppedProcess_mono hA τ hst ω
  · intro ω
    exact node_isRightContinuous_stoppedProcess hA.isRightContinuous τ ω

/-- An increasing process with an integrable terminal value is a sub-martingale. -/
private lemma node_submartingale_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    Submartingale A 𝓕 P := by
  have hStrong : StronglyAdapted 𝓕 A := fun t => (hA.adapted t).stronglyMeasurable
  have hnonneg : ∀ t ω, 0 ≤ A t ω := by
    intro t ω
    simpa [hA.zero ω] using hA.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
  have hint_t : ∀ t, Integrable (A t) P := by
    intro t
    have hmeas : AEStronglyMeasurable (A t) P :=
      ((hStrong t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
    have hlint : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂P < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hint
      exact le_iSup (fun s => ENNReal.ofReal (A s ω)) t
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall fun ω => hnonneg t ω)).mp hlint.ne
  refine ⟨hStrong, fun s t hst => ?_, hint_t⟩
  have hcond : P[A s | 𝓕 s] = A s :=
    condExp_of_stronglyMeasurable (𝓕.le s) (hStrong s) (hint_t s)
  have hmono : P[A s | 𝓕 s] ≤ᵐ[P] P[A t | 𝓕 s] :=
    condExp_mono (hint_t s) (hint_t t)
      (Filter.Eventually.of_forall fun ω => hA.mono ω hst)
  rwa [hcond] at hmono

/-- A locally integrable increasing process is a local sub-martingale. -/
private lemma node_isLocalSubmartingale_of_isIncreasingProcess_of_hasLocallyIntegrable {X : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hXint : HasLocallyIntegrableLimit 𝓕 P X) :
    IsLocalSubmartingale 𝓕 P X := by
  obtain ⟨τ, hτloc, hτint⟩ := hXint
  refine ⟨hX.adapted, τ, hτloc, fun n => ?_⟩
  have hYinc := node_isIncreasingProcess_stoppedProcess hX (hτloc.isStoppingTime n)
  have hYsub := node_submartingale_of_isIncreasingProcess hYinc (hτint n)
  have hEq : (fun t ω => stoppedProcess X (τ n) t ω - X 0 ω) = stoppedProcess X (τ n) := by
    funext t ω
    rw [hX.zero ω, sub_zero]
  rw [hEq]
  exact hYsub

/-- An increasing process with an integrable terminal value is a local sub-martingale. -/
private lemma node_isLocalSubmartingale_of_isIncreasingProcess {X : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hint : HasIntegrableLimit P X) :
    IsLocalSubmartingale 𝓕 P X :=
  node_isLocalSubmartingale_of_isIncreasingProcess_of_hasLocallyIntegrable hX
    ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => by simpa using hint⟩

/-- The swap `(ω, t) ↦ (t, ω)` is measurable for the predictable σ-field in the target. -/
private lemma node_swap_measurable_predictable :
    Measurable[(inferInstance : MeasurableSpace (Ω × ℝ≥0)), 𝓕.predictable]
      (fun q : Ω × ℝ≥0 => (q.2, q.1)) := by
  rw [measurable_iff_comap_le, predictable_eq_generateFrom_prod, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨B, (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩), rfl⟩
  · have hpre : (fun q : Ω × ℝ≥0 => (q.2, q.1)) ⁻¹' (Set.univ ×ˢ A) = A ×ˢ Set.univ := by
      ext q; simp
    rw [hpre]
    exact MeasurableSet.prod ((𝓕.le 0) A hA) MeasurableSet.univ
  · have hpre : (fun q : Ω × ℝ≥0 => (q.2, q.1)) ⁻¹' (Set.Ioi t ×ˢ A) = A ×ˢ Set.Ioi t := by
      ext q; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi]; tauto
    rw [hpre]
    exact MeasurableSet.prod ((𝓕.le t) A hA) measurableSet_Ioi

/-- The set `(0, σ]` in the time-sample plane. -/
private def nodeCpf (σ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2}

/-- The box `(0, σ] × B` in the time-sample-mark space. -/
private def nodeBoxSet (σ : Ω → WithTop ℝ≥0) (B : Set S) : Set ((ℝ≥0 × Ω) × S) :=
  nodeCpf σ ×ˢ B

/-- The slice at a sample point `ω` of the box `(0, σ] × B`, as a set in `(0, ∞) × S`. -/
private def nodeBoxSlice (σ : Ω → WithTop ℝ≥0) (B : Set S) (ω : Ω) : Set (ℝ≥0 × S) :=
  {p | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ σ ω ∧ p.2 ∈ B}

/-- A bounded subset of `ℝ≥0` is contained in some interval `[0, t]`. -/
private lemma node_exists_Icc_subset_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    ∃ t : ℝ≥0, A ⊆ Set.Icc 0 t := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)).1 hA
  refine ⟨NNReal.mk (max r 0) (le_max_right r 0), ?_⟩
  intro x hx
  have hxr : x ∈ Metric.closedBall (0 : ℝ≥0) r := hr hx
  rw [Metric.mem_closedBall, NNReal.dist_eq] at hxr
  simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg x)] at hxr
  refine Set.mem_Icc.mpr ⟨zero_le, ?_⟩
  change (x : ℝ) ≤ max r 0
  exact hxr.trans (le_max_left r 0)

/-- [kallenberg2021], one bounded box in the proof of Theorem 10.21: an adapted, locally
integrable random measure restricted to `(0, σ] × B` has a predictable random measure with the
same expected predictable integrals. -/
private lemma node_exists_predictable_measure_of_box [StandardBorelSpace S] [Nonempty S]
    {ξ : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (k : ℝ≥0)
    (hσ_le : ∀ ω, σ ω ≤ (k : WithTop ℝ≥0))
    (hζint : HasIntegrableLimit P (stoppedProcess (markProcess ξ B) σ)) :
    ∃ η' : Ω → Measure (ℝ≥0 × S),
      IsMarkedRandomMeasure η' ∧ IsPredictableMeasure 𝓕 η' ∧
      (∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
        ∫⁻ ω, markedLIntegral V η' ω ∂P =
          ∫⁻ ω, markedLIntegral (fun t ω s =>
            V t ω s * (nodeBoxSet σ B).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P) ∧
      (∀ ω, η' ω (nodeBoxSlice σ B ω) < ∞) := by
  let Cpf : Set (ℝ≥0 × Ω) := nodeCpf σ
  have hCpf : MeasurableSet[𝓕.predictable] Cpf := node_measurableSet_predictable_ioc_le_time hσ
  let ζ : ℝ≥0 → Ω → ℝ := stoppedProcess (markProcess ξ B) σ
  have hXinc : IsIncreasingProcess 𝓕 (markProcess ξ B) :=
    isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
  have hζinc : IsIncreasingProcess 𝓕 ζ := node_isIncreasingProcess_stoppedProcess hXinc hσ
  have hζloc : HasLocallyIntegrableLimit 𝓕 P ζ :=
    ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => by simpa using hζint⟩
  have hζsub : IsLocalSubmartingale 𝓕 P ζ :=
    node_isLocalSubmartingale_of_isIncreasingProcess hζinc hζint
  have hζrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => ζ t ω :=
    Filter.Eventually.of_forall fun ω => node_isRightContinuous_stoppedProcess
      hXinc.isRightContinuous σ ω
  obtain ⟨⟨A, hAcomp⟩, -⟩ := exists_isCompensator_and_unique (𝓕 := 𝓕) (P := P) h𝓕 hζsub hζrc
  have hAinc : IsIncreasingProcess 𝓕 A := hAcomp.isIncreasingProcess
  let μ0 : @Measure ((ℝ≥0 × Ω) × S) (𝓕.predictable.prod (inferInstance : MeasurableSpace S)) :=
    nodeAvgMeasure (𝓕 := 𝓕) (P := P) ξ hξ
  have hμ0_top : μ0 (Cpf ×ˢ B) < ∞ := by
    rw [nodeAvgMeasure_apply_rect (𝓕 := 𝓕) (P := P) ξ hξ hadapted hCpf hB hb]
    have hv1 : Measurable[𝓕.predictable]
        (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ≥0∞)) := measurable_const
    calc ∫⁻ ω, stieltjesLIntegral (fun t ω' => Cpf.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
          (markProcess ξ B) ω ∂P
        = ∫⁻ ω, stieltjesLIntegral (fun t ω' =>
            (1 : ℝ≥0∞) * Cpf.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω'))
            (markProcess ξ B) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          congr 1
          funext t ω'
          simp
      _ = ∫⁻ ω, stieltjesLIntegral (fun _ _ => (1 : ℝ≥0∞)) ζ ω ∂P := by
          refine lintegral_congr fun ω => ?_
          exact node_stieltjesLIntegral_stoppedProcess (𝓕 := 𝓕) hXinc hσ
            (v := fun _ _ => (1 : ℝ≥0∞)) hv1 ω
      _ = ∫⁻ ω, terminalValue ζ ω ∂P :=
          lintegral_congr fun ω => node_stieltjesLIntegral_one_eq_terminalValue hζinc ω
      _ < ∞ := hζint
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let μ : Measure ((ℝ≥0 × Ω) × S) := μ0.restrict (Cpf ×ˢ B)
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hμ0_top
  let ρ : Kernel[𝓕.predictable] (ℝ≥0 × Ω) S := μ.condKernel
  haveI : IsMarkovKernel ρ := inferInstance
  haveI : IsSFiniteKernel ρ := inferInstance
  let hK1 := (isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 A hAinc
  let K₁ : Kernel Ω ℝ≥0 :=
    ⟨fun ω => pathMeasure (fun t => A t ω), hK1.1.measurable⟩
  haveI : IsSFiniteKernel K₁ :=
    ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite K₁ fun ω => hK1.1.isBoundedlyFinite ω
  have hρ_amb : @Measurable (ℝ≥0 × Ω) (Measure S)
      ((inferInstance : MeasurableSpace ℝ≥0).prod m)
      (inferInstance : MeasurableSpace (Measure S)) (fun p => ρ p) :=
    ρ.measurable.mono (node_predictable_le_prod 𝓕) le_rfl
  have hswap_std : @Measurable (Ω × ℝ≥0) (ℝ≥0 × Ω)
      (inferInstance : MeasurableSpace (Ω × ℝ≥0))
      ((inferInstance : MeasurableSpace ℝ≥0).prod m) (fun q => (q.2, q.1)) :=
    measurable_swap
  have hK2meas : Measurable fun q : Ω × ℝ≥0 => ρ (q.2, q.1) :=
    hρ_amb.comp hswap_std
  let K₂ : Kernel (Ω × ℝ≥0) S :=
    ⟨fun q => ρ (q.2, q.1), hK2meas⟩
  haveI : IsMarkovKernel K₂ :=
    ⟨fun q => (inferInstance : IsMarkovKernel ρ).isProbabilityMeasure (q.2, q.1)⟩
  haveI : IsSFiniteKernel K₂ := inferInstance
  let η' : Ω → Measure (ℝ≥0 × S) := fun ω => (K₁ ⊗ₖ K₂) ω
  have hη'_meas : Measurable η' := (K₁ ⊗ₖ K₂).measurable
  have hη'_occ : ∀ (ω : Ω) (t : ℝ≥0) {B' : Set S}, MeasurableSet B' →
      η' ω (Set.Ioc 0 t ×ˢ B') =
        ∫⁻ s in Set.Ioc 0 t, ρ (s, ω) B' ∂pathMeasure (fun u => A u ω) := by
    intro ω t B' hB'
    change (K₁ ⊗ₖ K₂) ω (Set.Ioc 0 t ×ˢ B') = _
    rw [Kernel.compProd_apply (measurableSet_Ioc.prod hB') K₁ K₂ ω]
    have hsec : ∀ s : ℝ≥0, K₂ (ω, s) (Prod.mk s ⁻¹' (Set.Ioc 0 t ×ˢ B')) =
        (Set.Ioc 0 t).indicator (fun s => ρ (s, ω) B') s := by
      intro s
      by_cases hs : s ∈ Set.Ioc 0 t
      · have hset : Prod.mk s ⁻¹' (Set.Ioc 0 t ×ˢ B') = B' := by
          ext y; simp [hs]
        rw [hset]
        simp [K₂, hs]
      · have hset : Prod.mk s ⁻¹' (Set.Ioc 0 t ×ˢ B') = ∅ := by
          ext y; simp [hs]
        rw [hset]
        simp [K₂, hs]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioc]
    rfl
  have hpath0 : ∀ ω : Ω, pathMeasure (fun u => A u ω) ({0} : Set ℝ≥0) = 0 := by
    intro ω
    rw [(pathMeasure_spec (hAinc.mono ω) (hAinc.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hη'_zero : ∀ ω, η' ω ({0} ×ˢ Set.univ) = 0 := by
    intro ω
    change (K₁ ⊗ₖ K₂) ω ({0} ×ˢ (Set.univ : Set S)) = 0
    rw [Kernel.compProd_apply ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ) K₁ K₂ ω]
    have hprob : ∀ s : ℝ≥0, K₂ (ω, s) Set.univ = 1 := fun s => measure_univ
    have hsec : ∀ s : ℝ≥0, K₂ (ω, s) (Prod.mk s ⁻¹' ({0} ×ˢ (Set.univ : Set S))) =
        ({0} : Set ℝ≥0).indicator (fun _ => (1 : ℝ≥0∞)) s := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hset : Prod.mk (0 : ℝ≥0) ⁻¹' ({0} ×ˢ (Set.univ : Set S)) = Set.univ := by
          ext y; simp
        rw [hset, hprob 0]
        simp
      · have hset : Prod.mk s ⁻¹' ({0} ×ˢ (Set.univ : Set S)) = ∅ := by
          ext y; simp [hs]
        rw [hset]
        simp [hs]
    simp_rw [hsec]
    have hli : ∫⁻ b : ℝ≥0, ({0} : Set ℝ≥0).indicator (fun _ => (1 : ℝ≥0∞)) b ∂K₁ ω =
        K₁ ω {0} := lintegral_indicator_one (μ := K₁ ω) (measurableSet_singleton 0)
    rw [hli]
    change pathMeasure (fun u => A u ω) {0} = 0
    exact hpath0 ω
  have hη'_bdd : ∀ ω, (η' ω).IsBoundedlyFinite := by
    intro ω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro E hE hEb
    obtain ⟨hb1, hb2⟩ := (Bornology.isBounded_image_fst_and_snd (s := E)).mpr hEb
    obtain ⟨t, ht⟩ := node_exists_Icc_subset_of_isBounded hb1
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb2
    have hIoc_univ : η' ω (Set.Ioc 0 t ×ˢ Set.univ) < ∞ := by
      rw [hη'_occ ω t MeasurableSet.univ]
      have hprob : ∀ s : ℝ≥0, ρ (s, ω) Set.univ = 1 := fun s =>
        (inferInstance : IsMarkovKernel ρ).isProbabilityMeasure (s, ω) |>.measure_univ
      simp_rw [hprob]
      rw [setLIntegral_one]
      change pathMeasure (fun u => A u ω) (Set.Ioc 0 t) < ∞
      rw [(pathMeasure_spec (hAinc.mono ω) (hAinc.isRightContinuous ω)).1 0 t,
        hAinc.zero ω, sub_zero]
      exact ENNReal.ofReal_lt_top
    have hIcc_univ : η' ω (Set.Icc 0 t ×ˢ Set.univ) < ∞ := by
      have hsplit : Set.Icc 0 t ×ˢ (Set.univ : Set S) =
          (Set.Ioc 0 t ×ˢ Set.univ) ∪ ({0} ×ˢ Set.univ) := by
        ext p
        constructor
        · intro hp
          have hp1 : p.1 ∈ Set.Icc (0 : ℝ≥0) t := hp.1
          have hle_t : p.1 ≤ t := (Set.mem_Icc.mp hp1).2
          by_cases hp0 : p.1 = 0
          · exact Or.inr ⟨hp0, trivial⟩
          · exact Or.inl ⟨⟨pos_iff_ne_zero.mpr hp0, hle_t⟩, trivial⟩
        · intro hp
          rcases hp with hp | hp
          · have hp1 : 0 < p.1 ∧ p.1 ≤ t := hp.1
            exact ⟨Set.mem_Icc.mpr ⟨le_of_lt hp1.1, hp1.2⟩, trivial⟩
          · have hp1 : p.1 = 0 := hp.1
            exact ⟨Set.mem_Icc.mpr ⟨le_of_eq hp1.symm, by rw [hp1]; exact zero_le⟩, trivial⟩
      have hdisj : Disjoint (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) ({0} ×ˢ (Set.univ : Set S)) := by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        exact (ne_of_gt hp1.1.1) hp2.1
      rw [hsplit, measure_union hdisj
        ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ), hη'_zero ω, add_zero]
      exact hIoc_univ
    have hsubE : E ⊆ Set.Icc 0 t ×ˢ LocalizedSpace.seq S n :=
      fun p hp => ⟨ht ⟨p, hp, rfl⟩, hn ⟨p, hp, rfl⟩⟩
    exact lt_of_le_of_lt (measure_mono hsubE)
      (lt_of_le_of_lt (measure_mono (Set.prod_mono subset_rfl (Set.subset_univ _))) hIcc_univ)
  have hη'_marked : IsMarkedRandomMeasure η' :=
    { measurable := hη'_meas
      measure_zero := hη'_zero
      isBoundedlyFinite := hη'_bdd }
  have hη'_pred : IsPredictableMeasure 𝓕 η' := by
    intro B' hB' _
    unfold IsStronglyPredictable
    have hbase := node_measurable_stieltjesLIntegral_ioc (𝓕 := 𝓕) hAinc hAcomp.isPredictable
      (g := fun s ω => ρ (s, ω) B') (ρ.measurable_coe hB')
    have hmeas_enn : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        η' p.2 (Set.Ioc 0 p.1 ×ˢ B') := by
      have hfun : (fun p : ℝ≥0 × Ω => η' p.2 (Set.Ioc 0 p.1 ×ˢ B')) =
          fun p : ℝ≥0 × Ω => ∫⁻ s in Set.Ioc 0 p.1, ρ (s, p.2) B'
            ∂pathMeasure (fun t => A t p.2) := by
        funext p
        exact hη'_occ p.2 p.1 hB'
      rw [hfun]
      exact hbase
    have hcomp := ENNReal.measurable_toReal.comp hmeas_enn
    change StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => (η' p.2 (Set.Ioc 0 p.1 ×ˢ B')).toReal)
    exact hcomp.stronglyMeasurable
  have hν_lin : ∀ H : Set (ℝ≥0 × Ω), MeasurableSet[𝓕.predictable] H →
      (@Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω) (inferInstance : MeasurableSpace (Ω × ℝ≥0))
          𝓕.predictable (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁)) H =
        ∫⁻ ω, stieltjesLIntegral (fun t ω' => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) A ω ∂P := by
    intro H hH
    let ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
      @Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω) (inferInstance : MeasurableSpace (Ω × ℝ≥0))
        𝓕.predictable (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁)
    let Hind : (ℝ≥0 × Ω) → ℝ≥0∞ := H.indicator (fun _ => (1 : ℝ≥0∞))
    have hHind_pred : Measurable[𝓕.predictable] Hind := measurable_const.indicator hH
    have hHind_amb : @Measurable (ℝ≥0 × Ω) ℝ≥0∞
        ((inferInstance : MeasurableSpace ℝ≥0).prod m)
        (inferInstance : MeasurableSpace ℝ≥0∞) Hind :=
      hHind_pred.mono (node_predictable_le_prod 𝓕) le_rfl
    have hswap_std : @Measurable (Ω × ℝ≥0) (ℝ≥0 × Ω)
        (inferInstance : MeasurableSpace (Ω × ℝ≥0))
        ((inferInstance : MeasurableSpace ℝ≥0).prod m) (fun q : Ω × ℝ≥0 => (q.2, q.1)) :=
      measurable_swap
    have hHswap : Measurable fun q : Ω × ℝ≥0 => Hind (q.2, q.1) :=
      hHind_amb.comp hswap_std
    have hswap : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ≥0)), 𝓕.predictable]
        (fun q : Ω × ℝ≥0 => (q.2, q.1)) := node_swap_measurable_predictable (𝓕 := 𝓕)
    change ν H = _
    rw [← lintegral_indicator_one hH]
    change ∫⁻ p, Hind p ∂ν = _
    rw [show ν = @Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω) (inferInstance : MeasurableSpace (Ω × ℝ≥0))
        𝓕.predictable (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁) from rfl]
    rw [lintegral_map hHind_pred hswap]
    rw [Measure.lintegral_compProd hHswap]
    refine lintegral_congr fun ω => ?_
    unfold stieltjesLIntegral
    change ∫⁻ t, Hind (t, ω) ∂(K₁ ω) = _
    rfl
  have hμfst_eq : μ.fst = (@Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω)
      (inferInstance : MeasurableSpace (Ω × ℝ≥0)) 𝓕.predictable
      (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁)) := by
    apply Measure.ext
    intro H hH
    let ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
      @Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω) (inferInstance : MeasurableSpace (Ω × ℝ≥0))
        𝓕.predictable (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁)
    change μ.fst H = ν H
    have hHpred : Measurable[𝓕.predictable] (H.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hH
    calc
      μ.fst H = μ (Prod.fst ⁻¹' H) := Measure.fst_apply hH
      _ = μ0 ((H ∩ Cpf) ×ˢ B) := by
          have hpre : Prod.fst ⁻¹' H = (H ×ˢ (Set.univ : Set S) : Set ((ℝ≥0 × Ω) × S)) := by
            ext q; simp
          change μ0.restrict (Cpf ×ˢ B) (Prod.fst ⁻¹' H) = _
          rw [hpre, Measure.restrict_apply (hH.prod MeasurableSet.univ)]
          congr 1
          ext q
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
          tauto
      _ = ∫⁻ ω, stieltjesLIntegral (fun t ω' =>
            (H ∩ Cpf).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) (markProcess ξ B) ω ∂P :=
          nodeAvgMeasure_apply_rect (𝓕 := 𝓕) (P := P) ξ hξ hadapted (hH.inter hCpf) hB hb
      _ = ∫⁻ ω, stieltjesLIntegral (fun t ω' => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) ζ ω ∂P := by
          refine lintegral_congr fun ω => ?_
          have hEq : (fun t ω' => (H ∩ Cpf).indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) =
              fun t ω' => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω') *
                Cpf.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω') := by
            funext t ω'
            by_cases h1 : (t, ω') ∈ H <;> by_cases h2 : (t, ω') ∈ Cpf <;>
              simp [h1, h2, Set.indicator]
          rw [hEq]
          exact node_stieltjesLIntegral_stoppedProcess (𝓕 := 𝓕) hXinc hσ
            (v := fun t ω' => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) hHpred ω
      _ = ∫⁻ ω, stieltjesLIntegral (fun t ω' => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω')) A ω ∂P := by
          have hcomp := (isCompensator_iff_lintegral_eq (𝓕 := 𝓕) (P := P) (X := ζ) (Y := A)
            h𝓕 hζinc hζloc hAinc hAcomp.hasLocallyIntegrableLimit hAcomp.isPredictable).mp hAcomp
            (fun t ω => H.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω)) hHpred
          exact hcomp
      _ = ν H := (hν_lin H hH).symm
  have hVI : ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V η' ω ∂P =
        ∫⁻ ω, markedLIntegral (fun t ω s =>
          V t ω s * (nodeBoxSet σ B).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P := by
    intro V hV
    let V' : ((ℝ≥0 × Ω) × S) → ℝ≥0∞ := fun q => V q.1.1 q.1.2 q.2
    have hV' : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] V' := hV
    let g : (ℝ≥0 × Ω) → ℝ≥0∞ := fun p => ∫⁻ s, V p.1 p.2 s ∂ρ p
    have hg : Measurable[𝓕.predictable] g :=
      measurable_predictable_lintegral_kernel (𝓕 := 𝓕) (ρ := ρ) hV
    let ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
      @Measure.map (Ω × ℝ≥0) (ℝ≥0 × Ω) (inferInstance : MeasurableSpace (Ω × ℝ≥0))
        𝓕.predictable (fun q : Ω × ℝ≥0 => (q.2, q.1)) (P ⊗ₘ K₁)
    have hηV : ∀ ω, markedLIntegral V η' ω = ∫⁻ t, g (t, ω) ∂K₁ ω := by
      intro ω
      have hVω : Measurable fun q : ℝ≥0 × S => V q.1 ω q.2 :=
        hV.comp ((node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id)
      calc
        markedLIntegral V η' ω = ∫⁻ q, V q.1 ω q.2 ∂((K₁ ⊗ₖ K₂) ω) := rfl
        _ = ∫⁻ t, ∫⁻ s, V t ω s ∂K₂ (ω, t) ∂K₁ ω :=
              Kernel.lintegral_compProd K₁ K₂ ω hVω
        _ = ∫⁻ t, ∫⁻ s, V t ω s ∂ρ (t, ω) ∂K₁ ω := rfl
        _ = ∫⁻ t, g (t, ω) ∂K₁ ω := rfl
    have hg_comp : Measurable fun q : Ω × ℝ≥0 => g (q.2, q.1) :=
      hg.comp (node_swap_measurable_predictable (𝓕 := 𝓕))
    have hswap : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ≥0)), 𝓕.predictable]
        (fun q : Ω × ℝ≥0 => (q.2, q.1)) := node_swap_measurable_predictable (𝓕 := 𝓕)
    have hW_meas : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
        ((Cpf ×ˢ B).indicator V') :=
      hV'.indicator (hCpf.prod hB)
    calc
      ∫⁻ ω, markedLIntegral V η' ω ∂P
          = ∫⁻ ω, ∫⁻ t, g (t, ω) ∂K₁ ω ∂P := lintegral_congr hηV
      _ = ∫⁻ q : Ω × ℝ≥0, g (q.2, q.1) ∂(P ⊗ₘ K₁) :=
            (Measure.lintegral_compProd hg_comp).symm
      _ = ∫⁻ p, g p ∂ν := (lintegral_map hg hswap).symm
      _ = ∫⁻ p, g p ∂μ.fst := by rw [hμfst_eq]
      _ = ∫⁻ q, V' q ∂μ := Measure.lintegral_condKernel hV'
      _ = ∫⁻ q, (Cpf ×ˢ B).indicator V' q ∂μ0 := by
            change ∫⁻ q, V' q ∂(μ0.restrict (Cpf ×ˢ B)) = _
            rw [lintegral_indicator (hCpf.prod hB) V']
      _ = ∫⁻ ω, markedLIntegral (fun t ω' s =>
            (Cpf ×ˢ B).indicator V' ((t, ω'), s)) ξ ω ∂P :=
            nodeAvgMeasure_lintegral (𝓕 := 𝓕) (P := P) ξ hξ hW_meas
      _ = ∫⁻ ω, markedLIntegral (fun t ω s =>
            V t ω s * (nodeBoxSet σ B).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P := by
            refine lintegral_congr fun ω => ?_
            congr 1
            funext t ω' s
            by_cases h1 : (t, ω') ∈ Cpf <;> by_cases h2 : s ∈ B <;>
              simp [V', nodeBoxSet, Cpf, h1, h2, Set.indicator]
  have hη'_box : ∀ ω, η' ω (nodeBoxSlice σ B ω) < ∞ := by
    intro ω
    have hsub : nodeBoxSlice σ B ω ⊆ Set.Ioc 0 k ×ˢ (Set.univ : Set S) := by
      intro q hq
      have hleW : (q.1 : WithTop ℝ≥0) ≤ (k : WithTop ℝ≥0) := le_trans hq.2.1 (hσ_le ω)
      exact ⟨⟨hq.1, WithTop.coe_le_coe.mp hleW⟩, Set.mem_univ q.2⟩
    have hIoc_univ : η' ω (Set.Ioc 0 k ×ˢ Set.univ) < ∞ := by
      rw [hη'_occ ω k MeasurableSet.univ]
      have hprob : ∀ s : ℝ≥0, ρ (s, ω) Set.univ = 1 := fun s =>
        (inferInstance : IsMarkovKernel ρ).isProbabilityMeasure (s, ω) |>.measure_univ
      simp_rw [hprob]
      rw [setLIntegral_one]
      change pathMeasure (fun u => A u ω) (Set.Ioc 0 k) < ∞
      rw [(pathMeasure_spec (hAinc.mono ω) (hAinc.isRightContinuous ω)).1 0 k,
        hAinc.zero ω, sub_zero]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (measure_mono hsub) hIoc_univ
  exact ⟨η', hη'_marked, hη'_pred, hVI, hη'_box⟩

/-- The terminal value of the stopped mark process equals the mass of the corresponding box
slice. -/
private lemma node_terminalValue_stoppedProcess_markProcess_eq {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (ω : Ω) :
    terminalValue (stoppedProcess (markProcess ξ B) σ) ω = ξ ω (nodeBoxSlice σ B ω) := by
  have hXinc : IsIncreasingProcess 𝓕 (markProcess ξ B) :=
    isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hB hb
  have hv : Measurable[𝓕.predictable] (Function.uncurry fun t ω' =>
      if 0 < t ∧ (t : WithTop ℝ≥0) ≤ σ ω' then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (node_measurableSet_predictable_ioc_le_time hσ) measurable_const measurable_const
  rw [← node_stieltjesLIntegral_indicator_le_eq_terminalValue hXinc σ ω]
  rw [node_stieltjesLIntegral_mul_indicator_markProcess (𝓕 := 𝓕) hξ hadapted hB hb hv ω]
  have hfun : (fun p : ℝ≥0 × S =>
      (if 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ σ ω then (1 : ℝ≥0∞) else 0) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) p.2) =
      (nodeBoxSlice σ B ω).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    by_cases h1 : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ σ ω
    · by_cases h2 : p.2 ∈ B
      · rw [ite_eq_left h1, Set.indicator_of_mem h2, mul_one]
        rw [Set.indicator_of_mem]
        exact ⟨h1.1, h1.2, h2⟩
      · rw [ite_eq_left h1, Set.indicator_of_notMem h2, mul_zero]
        rw [Set.indicator_of_notMem]
        rintro ⟨_, _, h⟩
        exact h2 h
    · rw [ite_eq_right h1, zero_mul]
      rw [Set.indicator_of_notMem]
      rintro ⟨h0, hle, _⟩
      exact h1 ⟨h0, hle⟩
  unfold markedLIntegral
  rw [hfun]
  have hC : MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
      (nodeBoxSet σ B) := (node_measurableSet_predictable_ioc_le_time hσ).prod hB
  have hmap : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × S)),
      (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) :=
    (node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id
  have hpre : nodeBoxSlice σ B ω =
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' nodeBoxSet σ B := by
    ext p
    simp only [nodeBoxSlice, nodeBoxSet, nodeCpf, Set.mem_preimage, Set.mem_prod,
      Set.mem_ofPred_eq]
    tauto
  rw [hpre]
  exact lintegral_indicator_one (hC.preimage hmap)

/-- The indicator of a box equals the integral of the indicator of the box over its slice. -/
private lemma node_eq_lintegral_indicator_box
    {B : Set S} (hB : MeasurableSet B) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (η : Ω → Measure (ℝ≥0 × S)) (ω : Ω) :
    η ω (nodeBoxSlice σ B ω) =
      ∫⁻ p : ℝ≥0 × S,
        (nodeBoxSet σ B).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂η ω := by
  have hC : MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
      (nodeBoxSet σ B) := (node_measurableSet_predictable_ioc_le_time hσ).prod hB
  have hmap : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × S)),
      (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) :=
    (node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id
  have hpre : nodeBoxSlice σ B ω =
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' nodeBoxSet σ B := by
    ext p
    simp only [nodeBoxSlice, nodeBoxSet, nodeCpf, Set.mem_preimage, Set.mem_prod,
      Set.mem_ofPred_eq]
    tauto
  have hSbox_meas : MeasurableSet (nodeBoxSlice σ B ω) := by
    rw [hpre]
    exact hC.preimage hmap
  have hfun : (fun p : ℝ≥0 × S =>
      (nodeBoxSet σ B).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2)) =
      (nodeBoxSlice σ B ω).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    by_cases hp : p ∈ nodeBoxSlice σ B ω
    · have hmem : ((p.1, ω), p.2) ∈ nodeBoxSet σ B := by
        have hmem' : p ∈ (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' nodeBoxSet σ B := by
          rwa [← hpre]
        exact hmem'
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
    · have hnot : ((p.1, ω), p.2) ∉ nodeBoxSet σ B := by
        intro hmem
        have hmem' : p ∈ (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' nodeBoxSet σ B := hmem
        exact hp (by rwa [← hpre] at hmem')
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
  rw [hfun]
  exact (lintegral_indicator_one hSbox_meas).symm

/-- The indicator sum of the disjointized boxes equals the indicator of their union. -/
private lemma node_tsum_indicator_diff_union {α : Type*} (C : ℕ → Set α) (q : α) :
    (∑' j, (C j ∩ (⋃ i, ⋃ (_ : i < j), C i)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) q) =
      (⋃ j, C j).indicator (fun _ => (1 : ℝ≥0∞)) q := by
  by_cases hq : q ∈ ⋃ j, C j
  · rw [Set.indicator_of_mem hq]
    have hex : ∃ j, q ∈ C j := by simpa [Set.mem_iUnion] using hq
    let j0 := Nat.find hex
    have hj0 : q ∈ C j0 := Nat.find_spec hex
    have hmin : ∀ i < j0, q ∉ C i := fun i hi hqi => Nat.find_min hex hi hqi
    have hD0 : q ∈ C j0 ∩ (⋃ i, ⋃ (_ : i < j0), C i)ᶜ := by
      refine ⟨hj0, ?_⟩
      intro hmem
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hi, hqi⟩
      exact hmin i hi hqi
    rw [tsum_eq_single j0]
    · exact Set.indicator_of_mem hD0 _
    · intro j hj
      refine Set.indicator_of_notMem ?_ _
      intro hDj
      by_cases hlt : j < j0
      · exact hmin j hlt hDj.1
      · have hjlt : j0 < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj)
        refine hDj.2 ?_
        refine Set.mem_iUnion.mpr ⟨j0, ?_⟩
        exact Set.mem_iUnion.mpr ⟨hjlt, hj0⟩
  · rw [Set.indicator_of_notMem hq]
    refine ENNReal.tsum_eq_zero.mpr fun j => ?_
    by_cases hDj : q ∈ C j ∩ (⋃ i, ⋃ (_ : i < j), C i)ᶜ
    · exact absurd (Set.mem_iUnion.mpr ⟨j, hDj.1⟩) hq
    · exact Set.indicator_of_notMem hDj _

/-- The box slice at a fixed sample point is measurable. -/
private lemma node_boxSlice_measurable {B : Set S} (hB : MeasurableSet B)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (ω : Ω) :
    MeasurableSet (nodeBoxSlice σ B ω) := by
  have hC : MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
      (nodeBoxSet σ B) := (node_measurableSet_predictable_ioc_le_time hσ).prod hB
  have hmap : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × S)),
      (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) :=
    (node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id
  have hpre : nodeBoxSlice σ B ω =
      (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' nodeBoxSet σ B := by
    ext p
    simp only [nodeBoxSlice, nodeBoxSet, nodeCpf, Set.mem_preimage, Set.mem_prod,
      Set.mem_ofPred_eq]
    tauto
  rw [hpre]
  exact hC.preimage hmap

/-- Existence of a predictable random measure with prescribed expected predictable integrals for an
adapted, locally integrable random measure, with `S` nonempty. -/
private lemma node_exists_marked_predictable_measure [StandardBorelSpace S] [Nonempty S]
    {ξ : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) :
    ∃ η : Ω → Measure (ℝ≥0 × S),
      IsMarkedRandomMeasure η ∧ IsPredictableMeasure 𝓕 η ∧
      (∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
        ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P) := by
  choose τ hτloc hτint using fun n : ℕ =>
    hint (LocalizedSpace.seq S n) (LocalizedSpace.measurableSet_seq n)
      (LocalizedSpace.isBounded_seq n)
  let Bn : ℕ → Set S := fun n => LocalizedSpace.seq S n
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun j ω =>
    min (τ (Nat.unpair j).1 (Nat.unpair j).2 ω) ((Nat.unpair j).2 : WithTop ℝ≥0)
  have hσ_stop : ∀ j, IsStoppingTime 𝓕 (σ j) := fun j =>
    ((hτloc (Nat.unpair j).1).isStoppingTime (Nat.unpair j).2).min_const ((Nat.unpair j).2)
  have hσ_le : ∀ j (ω : Ω), σ j ω ≤ ((Nat.unpair j).2 : WithTop ℝ≥0) := fun j ω =>
    min_le_right _ _
  have hζint : ∀ j, HasIntegrableLimit P
      (stoppedProcess (markProcess ξ (Bn (Nat.unpair j).1)) (σ j)) := by
    intro j
    have hXinc := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted
      (LocalizedSpace.measurableSet_seq (Nat.unpair j).1)
      (LocalizedSpace.isBounded_seq (Nat.unpair j).1)
    exact node_hasIntegrableLimit_stoppedProcess_of_le hXinc (fun ω => min_le_left _ _)
      (hτint (Nat.unpair j).1 (Nat.unpair j).2)
  have hbox_exists : ∀ j : ℕ, ∃ ηj : Ω → Measure (ℝ≥0 × S),
      IsMarkedRandomMeasure ηj ∧ IsPredictableMeasure 𝓕 ηj ∧
      (∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
        ∫⁻ ω, markedLIntegral V ηj ω ∂P =
          ∫⁻ ω, markedLIntegral (fun t ω s =>
            V t ω s * (nodeBoxSet (σ j) (Bn (Nat.unpair j).1)).indicator
              (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P) ∧
      (∀ ω, ηj ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) < ∞) := fun j =>
    node_exists_predictable_measure_of_box (𝓕 := 𝓕) (P := P) h𝓕 hξ hadapted
      (LocalizedSpace.measurableSet_seq (Nat.unpair j).1)
      (LocalizedSpace.isBounded_seq (Nat.unpair j).1) (hσ_stop j)
      ((Nat.unpair j).2 : ℝ≥0) (hσ_le j) (hζint j)
  choose ηj hηj_marked hηj_pred hηj_int hηj_fin using hbox_exists
  let C : ℕ → Set ((ℝ≥0 × Ω) × S) := fun j =>
    nodeBoxSet (σ j) (Bn (Nat.unpair j).1)
  have hC_meas : ∀ j, MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] (C j) :=
    fun j => (node_measurableSet_predictable_ioc_le_time (hσ_stop j)).prod
      (LocalizedSpace.measurableSet_seq (Nat.unpair j).1)
  let D : ℕ → Set ((ℝ≥0 × Ω) × S) := fun j =>
    C j ∩ (⋃ i, ⋃ (_ : i < j), C i)ᶜ
  have hD_meas : ∀ j, MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S)] (D j) :=
    fun j => (hC_meas j).inter (MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hC_meas i).compl
  let W : ℕ → ℝ≥0 → Ω → S → ℝ≥0∞ := fun j t ω s =>
    (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)
  have hW_pred : ∀ j, IsPredictableOnMarks 𝓕 (W j) := fun j => by
    unfold IsPredictableOnMarks
    exact measurable_const.indicator (hD_meas j)
  let ηterm : ℕ → Ω → Measure (ℝ≥0 × S) := fun j => weightedMeasure (W j) (ηj j)
  have hterm_fin : ∀ j ω (t : ℝ≥0) B', MeasurableSet B' → Bornology.IsBounded B' →
      ηterm j ω (Set.Ioc 0 t ×ˢ B') < ∞ := by
    intro j ω t B' hB' _
    rw [show ηterm j ω = (ηj j ω).withDensity (fun p => W j p.1 ω p.2) from rfl,
      withDensity_apply _ (measurableSet_Ioc.prod hB')]
    let Sbox : Set (ℝ≥0 × S) := nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω
    have hle : (fun p : ℝ≥0 × S => W j p.1 ω p.2) ≤ Sbox.indicator (fun _ => (1 : ℝ≥0∞)) := by
      intro p
      change W j p.1 ω p.2 ≤ Sbox.indicator (fun _ => (1 : ℝ≥0∞)) p
      change (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) ≤ _
      by_cases hp : p ∈ Sbox
      · by_cases hD : ((p.1, ω), p.2) ∈ D j
        · rw [Set.indicator_of_mem hD, Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hD]
          exact zero_le
      · have hnot : ((p.1, ω), p.2) ∉ D j := by
          intro hmem
          have hC : ((p.1, ω), p.2) ∈ C j := hmem.1
          exact hp ⟨hC.1.1, hC.1.2, hC.2⟩
        rw [Set.indicator_of_notMem hnot]
        exact zero_le
    have hSbox_meas : MeasurableSet Sbox :=
      node_boxSlice_measurable (LocalizedSpace.measurableSet_seq (Nat.unpair j).1)
        (hσ_stop j) ω
    calc
      ∫⁻ p in Set.Ioc 0 t ×ˢ B', W j p.1 ω p.2 ∂ηj j ω
          ≤ ∫⁻ p in Set.Ioc 0 t ×ˢ B', Sbox.indicator (fun _ => (1 : ℝ≥0∞)) p ∂ηj j ω :=
            lintegral_mono hle
      _ ≤ ∫⁻ p, Sbox.indicator (fun _ => (1 : ℝ≥0∞)) p ∂ηj j ω := by
            rw [← lintegral_indicator (measurableSet_Ioc.prod hB')
              (fun p : ℝ≥0 × S => Sbox.indicator (fun _ => (1 : ℝ≥0∞)) p)]
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ Set.Ioc 0 t ×ˢ B'
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
      _ = ηj j ω Sbox := lintegral_indicator_one hSbox_meas
      _ < ∞ := hηj_fin j ω
  have hterm_marked : ∀ j, IsMarkedRandomMeasure (ηterm j) := fun j =>
    (isPredictableMeasure_weightedMeasure (𝓕 := 𝓕) (hηj_marked j) (hηj_pred j)
      (hW_pred j) (hterm_fin j)).1
  have hterm_pred : ∀ j, IsPredictableMeasure 𝓕 (ηterm j) := fun j =>
    (isPredictableMeasure_weightedMeasure (𝓕 := 𝓕) (hηj_marked j) (hηj_pred j)
      (hW_pred j) (hterm_fin j)).2
  let ηraw : Ω → Measure (ℝ≥0 × S) := fun ω => Measure.sum (fun j => ηterm j ω)
  let Ksum : Kernel Ω (ℝ≥0 × S) :=
    Kernel.sum fun j => ⟨fun ω => ηterm j ω, (hterm_marked j).measurable⟩
  have hηraw_meas : Measurable ηraw := Ksum.measurable
  have hηraw_zero : ∀ ω, ηraw ω ({0} ×ˢ Set.univ) = 0 := by
    intro ω
    change Measure.sum (fun j => ηterm j ω) ({0} ×ˢ (Set.univ : Set S)) = 0
    rw [Measure.sum_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    exact ENNReal.tsum_eq_zero.mpr fun j => (hterm_marked j).measure_zero ω
  have hterm_int : ∀ (V : ℝ≥0 → Ω → S → ℝ≥0∞), IsPredictableOnMarks 𝓕 V → ∀ j,
      ∫⁻ ω, markedLIntegral V (ηterm j) ω ∂P =
        ∫⁻ ω, markedLIntegral (fun t ω s =>
          V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P := by
    intro V hV j
    have hpt : ∀ ω, markedLIntegral V (ηterm j) ω =
        markedLIntegral (fun t ω s =>
          V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) (ηj j) ω := by
      intro ω
      unfold markedLIntegral
      rw [show ηterm j ω = (ηj j ω).withDensity (fun p => W j p.1 ω p.2) from rfl]
      have hVslice : Measurable fun p : ℝ≥0 × S => V p.1 ω p.2 :=
        hV.comp ((node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id)
      have hmap : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × S)),
          (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
          (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) :=
        (node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id
      have hDpre : MeasurableSet ((fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' D j) :=
        (hD_meas j).preimage hmap
      have hWslice : Measurable fun p : ℝ≥0 × S => W j p.1 ω p.2 := by
        have hfun : (fun p : ℝ≥0 × S => W j p.1 ω p.2) =
            ((fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' D j).indicator
              (fun _ => (1 : ℝ≥0∞)) := by
          funext p; rfl
        rw [hfun]
        exact measurable_const.indicator hDpre
      rw [lintegral_withDensity_eq_lintegral_mul _ hWslice hVslice]
      refine lintegral_congr fun p => ?_
      rw [mul_comm]
      rfl
    calc
      ∫⁻ ω, markedLIntegral V (ηterm j) ω ∂P
          = ∫⁻ ω, markedLIntegral (fun t ω s =>
              V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) (ηj j) ω ∂P :=
            lintegral_congr hpt
      _ = ∫⁻ ω, markedLIntegral (fun t ω s =>
              (V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) *
                (C j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P :=
            hηj_int j (fun t ω s => V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s))
              (by
                unfold IsPredictableOnMarks
                exact hV.mul (measurable_const.indicator (hD_meas j)))
      _ = ∫⁻ ω, markedLIntegral (fun t ω s =>
              V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P := by
            refine lintegral_congr fun ω => ?_
            congr 1
            funext t ω' s
            by_cases hD : ((t, ω'), s) ∈ D j
            · have hC : ((t, ω'), s) ∈ C j := hD.1
              simp [hD, hC]
            · simp [hD]
  have hcov_ae : ∀ᵐ ω ∂P, ∀ p : ℝ≥0 × S, 0 < p.1 → ((p.1, ω), p.2) ∈ ⋃ j, C j := by
    have htend_ae : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun k => τ n k ω) atTop (𝓝 ⊤) :=
      fun n => (hτloc n).tendsto_top
    filter_upwards [ae_all_iff.2 htend_ae] with ω hω p hp
    have hs : p.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
    have hT := hω n
    rw [WithTop.tendsto_nhds_top_iff] at hT
    have hev_ge : ∀ᶠ k : ℕ in atTop, p.1 ≤ (k : ℝ≥0) := by
      obtain ⟨m, hm⟩ := exists_nat_ge p.1
      exact Filter.eventually_atTop.mpr ⟨m, fun k hk => hm.trans (by exact_mod_cast hk)⟩
    obtain ⟨k, hk_t, hk_ge⟩ := (Filter.Eventually.and (hT p.1) hev_ge).exists
    refine Set.mem_iUnion.mpr ⟨Nat.pair n k, ?_⟩
    have hunp : Nat.unpair (Nat.pair n k) = (n, k) := Nat.unpair_pair n k
    change ((p.1, ω), p.2) ∈ nodeBoxSet (σ (Nat.pair n k)) (Bn (Nat.unpair (Nat.pair n k)).1)
    simp only [nodeBoxSet, Set.mem_prod, nodeCpf, Set.mem_ofPred_eq, Bn, hunp]
    refine ⟨⟨hp, ?_⟩, hn⟩
    dsimp only [σ]
    rw [hunp]
    exact le_min hk_t.le (WithTop.coe_le_coe.mpr hk_ge)
  have hηraw_int : ∀ (V : ℝ≥0 → Ω → S → ℝ≥0∞), IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ηraw ω ∂P =
        ∫⁻ ω, markedLIntegral V ξ ω ∂P := by
    intro V hV
    have hsum_ω : ∀ ω, markedLIntegral V ηraw ω =
        ∑' j, markedLIntegral V (ηterm j) ω := by
      intro ω
      change ∫⁻ p, V p.1 ω p.2 ∂Measure.sum (fun j => ηterm j ω) = _
      rw [lintegral_sum_measure]
      rfl
    calc
      ∫⁻ ω, markedLIntegral V ηraw ω ∂P
          = ∫⁻ ω, ∑' j, markedLIntegral V (ηterm j) ω ∂P := lintegral_congr hsum_ω
      _ = ∑' j, ∫⁻ ω, markedLIntegral V (ηterm j) ω ∂P :=
            lintegral_tsum fun j =>
              (node_measurable_markedLIntegral (hterm_marked j) hV).aemeasurable
      _ = ∑' j, ∫⁻ ω, markedLIntegral (fun t ω s =>
              V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P :=
            tsum_congr fun j => hterm_int V hV j
      _ = ∫⁻ ω, ∑' j, markedLIntegral (fun t ω s =>
              V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P :=
            (lintegral_tsum fun j =>
              (node_measurable_markedLIntegral hξ
                (by
                  unfold IsPredictableOnMarks
                  exact hV.mul (measurable_const.indicator (hD_meas j)))).aemeasurable).symm
      _ = ∫⁻ ω, markedLIntegral (fun t ω s =>
              V t ω s * (⋃ j, C j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω ∂P := by
            refine lintegral_congr fun ω => ?_
            have hVslice : Measurable fun p : ℝ≥0 × S => V p.1 ω p.2 :=
              hV.comp ((node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id)
            have hmap : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × S)),
                (𝓕.predictable.prod (inferInstance : MeasurableSpace S))]
                (fun p : ℝ≥0 × S => ((p.1, ω), p.2)) :=
              (node_measurable_eval_predictable (𝓕 := 𝓕) ω).prodMap measurable_id
            have hfun_meas : ∀ j, Measurable fun p : ℝ≥0 × S =>
                V p.1 ω p.2 * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) := by
              intro j
              have hDpre : MeasurableSet ((fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' D j) :=
                (hD_meas j).preimage hmap
              have hDind : Measurable fun p : ℝ≥0 × S =>
                  (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) := by
                have hfun : (fun p : ℝ≥0 × S =>
                    (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2)) =
                    ((fun p : ℝ≥0 × S => ((p.1, ω), p.2)) ⁻¹' D j).indicator
                      (fun _ => (1 : ℝ≥0∞)) := by funext p; rfl
                rw [hfun]
                exact measurable_const.indicator hDpre
              exact hVslice.mul hDind
            calc
              ∑' j, markedLIntegral (fun t ω s =>
                    V t ω s * (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω
                  = ∑' j, ∫⁻ p, V p.1 ω p.2 *
                      (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂ξ ω := rfl
              _ = ∫⁻ p, ∑' j, V p.1 ω p.2 *
                      (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂ξ ω :=
                    (lintegral_tsum fun j => (hfun_meas j).aemeasurable).symm
              _ = ∫⁻ p, V p.1 ω p.2 *
                      (∑' j, (D j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2)) ∂ξ ω := by
                    refine lintegral_congr fun p => ?_
                    rw [ENNReal.tsum_mul_left]
              _ = ∫⁻ p, V p.1 ω p.2 *
                      (⋃ j, C j).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂ξ ω := by
                    refine lintegral_congr fun p => ?_
                    rw [node_tsum_indicator_diff_union C ((p.1, ω), p.2)]
      _ = ∫⁻ ω, markedLIntegral V ξ ω ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hcov_ae] with ω hcov
            unfold markedLIntegral
            have hξ0 : ∀ᵐ p ∂ξ ω, p.1 ≠ 0 := by
              rw [ae_iff]
              have hset : {p : ℝ≥0 × S | ¬ p.1 ≠ 0} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
                ext p; simp [Set.mem_prod]
              rw [hset]
              exact hξ.measure_zero ω
            refine lintegral_congr_ae ?_
            filter_upwards [hξ0] with p hp0
            have hmem : ((p.1, ω), p.2) ∈ ⋃ j, C j := hcov p (pos_iff_ne_zero.mpr hp0)
            rw [Set.indicator_of_mem hmem, mul_one]
  have hterm_slice_eq : ∀ j i ω,
      ηterm i ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) =
        markedLIntegral (fun t ω s =>
          (C j ∩ D i).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) (ηj i) ω := by
    intro j i ω
    unfold markedLIntegral
    have hSbox_meas := node_boxSlice_measurable (S := S)
      (B := Bn (Nat.unpair j).1) (σ := σ j)
      (LocalizedSpace.measurableSet_seq (Nat.unpair j).1) (hσ_stop j) ω
    rw [show ηterm i ω = (ηj i ω).withDensity (fun p => W i p.1 ω p.2) from rfl,
      withDensity_apply _ hSbox_meas]
    rw [← lintegral_indicator hSbox_meas (fun p : ℝ≥0 × S => W i p.1 ω p.2)]
    refine lintegral_congr fun p => ?_
    change (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω).indicator
        (fun p => W i p.1 ω p.2) p =
      (C j ∩ D i).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2)
    by_cases hp : p ∈ nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω
    · have hCmem : ((p.1, ω), p.2) ∈ C j := by
        change ((p.1, ω), p.2) ∈ nodeBoxSet (σ j) (Bn (Nat.unpair j).1)
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      by_cases hD : ((p.1, ω), p.2) ∈ D i
      · have hmem : ((p.1, ω), p.2) ∈ C j ∩ D i := ⟨hCmem, hD⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
        change W i p.1 ω p.2 = 1
        change (D i).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) = 1
        rw [Set.indicator_of_mem hD]
      · have hnot : ((p.1, ω), p.2) ∉ C j ∩ D i := fun h => hD h.2
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hnot]
        change W i p.1 ω p.2 = 0
        change (D i).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, ω), p.2) = 0
        rw [Set.indicator_of_notMem hD]
    · have hnotC : ((p.1, ω), p.2) ∉ C j := by
        intro hCmem
        exact hp ⟨hCmem.1.1, hCmem.1.2, hCmem.2⟩
      have hnot : ((p.1, ω), p.2) ∉ C j ∩ D i := fun h => hnotC h.1
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]
  have hterm_slice_meas : ∀ j i, Measurable (fun ω : Ω =>
      ηterm i ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω)) := by
    intro j i
    have hV : IsPredictableOnMarks 𝓕 (fun t ω s =>
        (C j ∩ D i).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) := by
      unfold IsPredictableOnMarks
      exact measurable_const.indicator ((hC_meas j).inter (hD_meas i))
    have hmeas := node_measurable_markedLIntegral (𝓕 := 𝓕) (hηj_marked i) hV
    have hfun : (fun ω => ηterm i ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω)) =
        fun ω => markedLIntegral (fun t ω s =>
          (C j ∩ D i).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) (ηj i) ω := by
      funext ω
      exact hterm_slice_eq j i ω
    rw [hfun]
    exact hmeas
  have hslice_meas : ∀ j, Measurable fun ω : Ω =>
      ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) := by
    intro j
    have hsum : (fun ω : Ω => ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω)) =
        fun ω => ∑' i, ηterm i ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) := by
      funext ω
      change Measure.sum (fun i => ηterm i ω) (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) = _
      rw [Measure.sum_apply_of_countable]
    rw [hsum]
    exact Measurable.tsum fun i => hterm_slice_meas j i
  have hxi_slice_int : ∀ j,
      ∫⁻ ω, ξ ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) ∂P < ∞ := by
    intro j
    have hEq : (fun ω => ξ ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω)) =
        fun ω => terminalValue (stoppedProcess (markProcess ξ (Bn (Nat.unpair j).1)) (σ j)) ω := by
      funext ω
      exact (node_terminalValue_stoppedProcess_markProcess_eq (𝓕 := 𝓕) hξ hadapted
        (LocalizedSpace.measurableSet_seq (Nat.unpair j).1)
        (LocalizedSpace.isBounded_seq (Nat.unpair j).1) (hσ_stop j) ω).symm
    rw [hEq]
    exact hζint j
  have hslice_int : ∀ j,
      ∫⁻ ω, ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) ∂P < ∞ := by
    intro j
    have hVj : IsPredictableOnMarks 𝓕 (fun t ω s =>
        (C j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) := by
      unfold IsPredictableOnMarks
      exact measurable_const.indicator (hC_meas j)
    have hInt := hηraw_int _ hVj
    have hL : (fun ω => ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω)) =
        fun ω => markedLIntegral (fun t ω s =>
          (C j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ηraw ω := by
      funext ω
      simp only [C, Bn, markedLIntegral]
      exact node_eq_lintegral_indicator_box
        (LocalizedSpace.measurableSet_seq (Nat.unpair j).1) (hσ_stop j) ηraw ω
    have hR : (fun ω => markedLIntegral (fun t ω s =>
        (C j).indicator (fun _ => (1 : ℝ≥0∞)) ((t, ω), s)) ξ ω) =
        fun ω => ξ ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) := by
      funext ω
      simp only [C, Bn, markedLIntegral]
      exact (node_eq_lintegral_indicator_box
        (LocalizedSpace.measurableSet_seq (Nat.unpair j).1) (hσ_stop j) ξ ω).symm
    rw [hL, hInt, hR]
    exact hxi_slice_int j
  let good : Ω → Prop := fun ω =>
    (∀ j, ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) < ∞) ∧
    (∀ n, Monotone fun k => τ n k ω) ∧
    (∀ n, Tendsto (fun k => τ n k ω) atTop (𝓝 ⊤))
  have hgood_ae : ∀ᵐ ω ∂P, good ω := by
    have hfin_ae : ∀ᵐ ω ∂P, ∀ j, ηraw ω (nodeBoxSlice (σ j) (Bn (Nat.unpair j).1) ω) < ∞ :=
      ae_all_iff.mpr fun j => ae_lt_top (hslice_meas j) (hslice_int j).ne
    have hmono_ae : ∀ᵐ ω ∂P, ∀ n, Monotone fun k => τ n k ω :=
      ae_all_iff.mpr fun n => (hτloc n).mono
    have htend_ae : ∀ᵐ ω ∂P, ∀ n, Tendsto (fun k => τ n k ω) atTop (𝓝 ⊤) :=
      ae_all_iff.mpr fun n => (hτloc n).tendsto_top
    filter_upwards [hfin_ae, hmono_ae, htend_ae] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let N : Set Ω := {ω | ¬ good ω}
  have hN_null : P N = 0 := ae_iff.mp hgood_ae
  have hN_𝓕0 : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN_null
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hN_null
  let η : Ω → Measure (ℝ≥0 × S) := fun ω => if ω ∈ N then 0 else ηraw ω
  have hη_meas : Measurable η := by
    have hNmeas : MeasurableSet N := (𝓕.le 0) N hN_𝓕0
    exact Measurable.ite hNmeas measurable_const hηraw_meas
  have hη_zero : ∀ ω, η ω ({0} ×ˢ Set.univ) = 0 := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [η, hω]
    · simp [η, hω, hηraw_zero ω]
  have hη_bdd : ∀ ω, (η ω).IsBoundedlyFinite := by
    intro ω
    by_cases hω : ω ∈ N
    · rw [show η ω = 0 from by simp [η, hω]]
      rw [Measure.isBoundedlyFinite_iff_measurable]
      simp
    · have hgood : good ω := by simpa [N] using hω
      rw [show η ω = ηraw ω from by simp [η, hω]]
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro E _ hEb
      obtain ⟨hb1, hb2⟩ := (Bornology.isBounded_image_fst_and_snd (s := E)).mpr hEb
      obtain ⟨t, ht⟩ := node_exists_Icc_subset_of_isBounded hb1
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb2
      have hT := hgood.2.2 n
      rw [WithTop.tendsto_nhds_top_iff] at hT
      obtain ⟨k0, hk0⟩ := (hT t).exists
      obtain ⟨m, hm⟩ := exists_nat_ge t
      let k : ℕ := max k0 m
      have hk_ge0 : k0 ≤ k := le_max_left _ _
      have hkm : m ≤ k := le_max_right _ _
      have hτ_ge : t ≤ τ n k ω := by
        have hmono := hgood.2.1 n hk_ge0
        exact le_trans hk0.le hmono
      have hk_t : t ≤ (k : ℝ≥0) := hm.trans (by exact_mod_cast hkm)
      let j : ℕ := Nat.pair n k
      have hunp : Nat.unpair j = (n, k) := Nat.unpair_pair n k
      let slice := nodeBoxSlice (σ j) (Bn n) ω
      have hslice_fin : ηraw ω slice < ∞ := by
        have h := hgood.1 j
        simpa [j, hunp] using h
      have hsub : E ⊆ ({0} ×ˢ Set.univ) ∪ slice := by
        intro p hp
        have hp1_le : p.1 ≤ t := (Set.mem_Icc.mp (ht ⟨p, hp, rfl⟩)).2
        have hp2 : p.2 ∈ Bn n := hn ⟨p, hp, rfl⟩
        by_cases hp0 : p.1 = 0
        · exact Or.inl ⟨hp0, trivial⟩
        · refine Or.inr ?_
          dsimp only [slice]
          refine ⟨pos_iff_ne_zero.mpr hp0, ?_, hp2⟩
          dsimp only [σ]
          rw [hunp]
          exact le_min (le_trans (WithTop.coe_le_coe.mpr hp1_le) hτ_ge)
            (WithTop.coe_le_coe.mpr (le_trans hp1_le hk_t))
      calc ηraw ω E ≤ ηraw ω (({0} ×ˢ Set.univ) ∪ slice) := measure_mono hsub
        _ ≤ ηraw ω ({0} ×ˢ Set.univ) + ηraw ω slice := measure_union_le _ _
        _ = 0 + ηraw ω slice := by rw [hηraw_zero ω]
        _ < ∞ := by simp [hslice_fin]
  have hη_marked : IsMarkedRandomMeasure η :=
    { measurable := hη_meas
      measure_zero := hη_zero
      isBoundedlyFinite := hη_bdd }
  have hη_pred : IsPredictableMeasure 𝓕 η := by
    intro B' hB' _
    unfold IsStronglyPredictable
    have hNpred : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | p.2 ∈ N} := by
      rw [show {p : ℝ≥0 × Ω | p.2 ∈ N} = Set.univ ×ˢ N by ext p; simp]
      rw [predictable_eq_generateFrom_prod]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨N, hN_𝓕0, rfl⟩)
    have hsum : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        ∑' j, ηterm j p.2 (Set.Ioc 0 p.1 ×ˢ B') := by
      letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
      exact Measurable.tsum fun j =>
        measurable_predictable_weightedMeasure (𝓕 := 𝓕) (hηj_marked j) (hηj_pred j)
          (hW_pred j) hB'
    have hrate : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        η p.2 (Set.Ioc 0 p.1 ×ˢ B') := by
      have hfun : (fun p : ℝ≥0 × Ω => η p.2 (Set.Ioc 0 p.1 ×ˢ B')) =
          fun p : ℝ≥0 × Ω =>
            if p.2 ∈ N then 0 else ∑' j, ηterm j p.2 (Set.Ioc 0 p.1 ×ˢ B') := by
        funext p
        by_cases hp : p.2 ∈ N
        · simp [η, hp]
        · simp only [η, hp, ↓reduceIte, ηraw]
          exact Measure.sum_apply_of_countable _ _
      rw [hfun]
      exact Measurable.ite hNpred measurable_const hsum
    change StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => (η p.2 (Set.Ioc 0 p.1 ×ˢ B')).toReal)
    exact (ENNReal.measurable_toReal.comp hrate).stronglyMeasurable
  have hη_int : ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P := by
    intro V hV
    have hEq : (fun ω => markedLIntegral V η ω) =ᵐ[P]
        (fun ω => markedLIntegral V ηraw ω) := by
      filter_upwards [hN_ae] with ω hω
      unfold markedLIntegral
      rw [show η ω = ηraw ω from by simp [η, hω]]
    rw [lintegral_congr_ae hEq]
    exact (hηraw_int V hV).symm
  exact ⟨η, hη_marked, hη_pred, hη_int⟩

/-- Intersection of a finite list of sets. -/
private def nodeListInter {α : Type*} (l : List (Set α)) : Set α :=
  {x | ∀ B ∈ l, x ∈ B}

private lemma nodeListInter_nil {α : Type*} : nodeListInter ([] : List (Set α)) = Set.univ := by
  ext x; simp [nodeListInter]

private lemma nodeListInter_cons {α : Type*} (a : Set α) (l : List (Set α)) :
    nodeListInter (a :: l) = a ∩ nodeListInter l := by
  ext x; simp [nodeListInter]

private lemma nodeListInter_append {α : Type*} (l1 l2 : List (Set α)) :
    nodeListInter (l1 ++ l2) = nodeListInter l1 ∩ nodeListInter l2 := by
  induction l1 with
  | nil => ext x; simp [nodeListInter]
  | cons a l ih =>
    rw [List.cons_append, nodeListInter_cons, ih, nodeListInter_cons]
    ext x; simp only [Set.mem_inter_iff]; tauto

private lemma nodeListInter_measurable {l : List (Set S)}
    (hl : ∀ B ∈ l, MeasurableSet B) : MeasurableSet (nodeListInter l) := by
  induction l with
  | nil =>
    rw [nodeListInter_nil]
    exact MeasurableSet.univ
  | cons a l ih =>
    rw [nodeListInter_cons]
    exact (hl a (by simp)).inter (ih fun B hB => hl B (by simp [hB]))

private lemma nodeListInter_subset_of_mem {l : List (Set S)} {B : Set S} (hB : B ∈ l) :
    nodeListInter l ⊆ B := fun _ hx => hx B hB

/-- The π-system of mark rectangles `(0, t] × B` and `{0} × B`. -/
private lemma node_isPiSystem_mark_rects (Pset : Set (Set S)) (hPpi : IsPiSystem Pset) :
    IsPiSystem
      ({s : Set (ℝ≥0 × S) | ∃ (t : ℝ≥0) (B : Set S), B ∈ Pset ∧ s = Set.Ioc 0 t ×ˢ B} ∪
        {s : Set (ℝ≥0 × S) | ∃ B : Set S, B ∈ Pset ∧ s = ({0} ×ˢ B)}) := by
  rintro s (⟨a, B1, hB1, rfl⟩ | ⟨B1, hB1, rfl⟩) t'
    (⟨b, B2, hB2, rfl⟩ | ⟨B2, hB2, rfl⟩) hne
  · have hneB : (B1 ∩ B2).Nonempty := by
      rcases hne with ⟨p, hp⟩
      exact ⟨p.2, hp.1.2, hp.2.2⟩
    have hBint : B1 ∩ B2 ∈ Pset := hPpi B1 hB1 B2 hB2 hneB
    refine Or.inl ⟨min a b, B1 ∩ B2, hBint, ?_⟩
    ext p
    constructor
    · intro hp
      have h1 : p.1 ∈ Set.Ioc (0 : ℝ≥0) a ∧ p.2 ∈ B1 := hp.1
      have h2 : p.1 ∈ Set.Ioc (0 : ℝ≥0) b ∧ p.2 ∈ B2 := hp.2
      have hIoc1 : (0 : ℝ≥0) < p.1 ∧ p.1 ≤ a := h1.1
      have hIoc2 : (0 : ℝ≥0) < p.1 ∧ p.1 ≤ b := h2.1
      exact ⟨⟨hIoc1.1, le_min hIoc1.2 hIoc2.2⟩, ⟨h1.2, h2.2⟩⟩
    · intro hp
      have hIoc : (0 : ℝ≥0) < p.1 ∧ p.1 ≤ min a b := hp.1
      have hB : p.2 ∈ B1 ∧ p.2 ∈ B2 := hp.2
      exact ⟨⟨⟨hIoc.1, (le_min_iff.mp hIoc.2).1⟩, hB.1⟩,
        ⟨hIoc.1, (le_min_iff.mp hIoc.2).2⟩, hB.2⟩
  · exfalso
    rcases hne with ⟨p, hp1, hp2⟩
    exact (ne_of_gt hp1.1.1) hp2.1
  · exfalso
    rcases hne with ⟨p, hp1, hp2⟩
    exact (ne_of_gt hp2.1.1) hp1.1
  · have hneB : (B1 ∩ B2).Nonempty := by
      rcases hne with ⟨p, hp⟩
      exact ⟨p.2, hp.1.2, hp.2.2⟩
    have hBint : B1 ∩ B2 ∈ Pset := hPpi B1 hB1 B2 hB2 hneB
    refine Or.inr ⟨B1 ∩ B2, hBint, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff]
    tauto

/-- The predictable mark rectangles generate the product σ-field on `ℝ≥0 × S`. -/
private lemma node_generateFrom_mark_rects (Pset : Set (Set S))
    (hgenP : MeasurableSpace.generateFrom Pset = (inferInstance : MeasurableSpace S))
    (hseq : ∀ n, LocalizedSpace.seq S n ∈ Pset) :
    (inferInstance : MeasurableSpace (ℝ≥0 × S)) =
      MeasurableSpace.generateFrom
        ({s : Set (ℝ≥0 × S) | ∃ (t : ℝ≥0) (B : Set S), B ∈ Pset ∧ s = Set.Ioc 0 t ×ˢ B} ∪
          {s : Set (ℝ≥0 × S) | ∃ B : Set S, B ∈ Pset ∧ s = ({0} ×ˢ B)}) := by
  let C : Set (Set (ℝ≥0 × S)) :=
    {s | ∃ (t : ℝ≥0) (B : Set S), B ∈ Pset ∧ s = Set.Ioc 0 t ×ˢ B} ∪
      {s | ∃ B : Set S, B ∈ Pset ∧ s = ({0} ×ˢ B)}
  change (inferInstance : MeasurableSpace (ℝ≥0 × S)) = MeasurableSpace.generateFrom C
  let G : MeasurableSpace (ℝ≥0 × S) := MeasurableSpace.generateFrom C
  have hCmem : ∀ s ∈ C, MeasurableSet[G] s := fun s hs =>
    MeasurableSpace.measurableSet_generateFrom hs
  have hB_meas : ∀ B ∈ Pset, MeasurableSet B := by
    intro B hB
    have h : MeasurableSet[MeasurableSpace.generateFrom Pset] B :=
      MeasurableSpace.measurableSet_generateFrom hB
    rwa [hgenP] at h
  apply le_antisymm
  · rw [← generateFrom_prod]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, B, hB, rfl⟩
    have hprod_univ : ∀ B : Set S, MeasurableSet B →
        MeasurableSet[G] ((Set.univ : Set ℝ≥0) ×ˢ B) := by
      intro B hB
      let m1 : MeasurableSpace S :=
        { MeasurableSet' := fun B => MeasurableSet[G] ((Set.univ : Set ℝ≥0) ×ˢ B)
          measurableSet_empty := by
            have hEq : (Set.univ : Set ℝ≥0) ×ˢ (∅ : Set S) = (∅ : Set (ℝ≥0 × S)) := Set.prod_empty
            rw [hEq]; exact MeasurableSet.empty
          measurableSet_compl := fun B hB => by
            have hEq : (Set.univ : Set ℝ≥0) ×ˢ Bᶜ =
                ((Set.univ : Set ℝ≥0) ×ˢ B)ᶜ := by ext p; simp
            rw [hEq]; exact hB.compl
          measurableSet_iUnion := fun f hf => by
            have hEq : (Set.univ : Set ℝ≥0) ×ˢ (⋃ i, f i) =
                ⋃ i, (Set.univ : Set ℝ≥0) ×ˢ f i := by ext p; simp [Set.mem_iUnion]
            rw [hEq]; exact MeasurableSet.iUnion hf }
      have hle : MeasurableSpace.generateFrom Pset ≤ m1 := by
        refine MeasurableSpace.generateFrom_le ?_
        intro B' hB'
        change MeasurableSet[G] ((Set.univ : Set ℝ≥0) ×ˢ B')
        have h0 : MeasurableSet[G] (({0} : Set ℝ≥0) ×ˢ B') :=
          hCmem _ (Or.inr ⟨B', hB', rfl⟩)
        have hIoi : MeasurableSet[G] (Set.Ioi (0 : ℝ≥0) ×ˢ B') := by
          have hEq : Set.Ioi (0 : ℝ≥0) ×ˢ B' =
              ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ B' := by
            ext p
            simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
            constructor
            · rintro ⟨hp0, hpB⟩
              obtain ⟨n, hn⟩ := exists_nat_ge p.1
              exact ⟨n, ⟨hp0, hn⟩, hpB⟩
            · rintro ⟨n, ⟨hp0, _⟩, hpB⟩
              exact ⟨hp0, hpB⟩
          rw [hEq]
          exact MeasurableSet.iUnion fun n =>
            hCmem _ (Or.inl ⟨(n : ℝ≥0), B', hB', rfl⟩)
        have hunion : (Set.univ : Set ℝ≥0) ×ˢ B' =
            (({0} : Set ℝ≥0) ×ˢ B') ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ B') := by
          ext p
          simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_Ioi]
          constructor
          · intro hpB
            by_cases hp0 : p.1 = 0
            · exact Or.inl ⟨hp0, hpB⟩
            · exact Or.inr ⟨pos_iff_ne_zero.mpr hp0, hpB⟩
          · rintro (⟨_, hpB⟩ | ⟨_, hpB⟩)
            · exact hpB
            · exact hpB
        rw [hunion]
        exact h0.union hIoi
      have hBm1 : MeasurableSet[m1] B := by
        have hB' : MeasurableSet[MeasurableSpace.generateFrom Pset] B := by
          rw [hgenP]; exact hB
        exact hle B hB'
      exact hBm1
    have hunivB : MeasurableSet[G] ((Set.univ : Set ℝ≥0) ×ˢ B) := hprod_univ B hB
    have hIoc_meas : ∀ t : ℝ≥0, MeasurableSet[G] (Set.Ioc 0 t ×ˢ B) := by
      intro t
      let m2 : MeasurableSpace S :=
        { MeasurableSet' := fun B => MeasurableSet[G] (Set.Ioc 0 t ×ˢ B)
          measurableSet_empty := by
            have hEq : Set.Ioc (0 : ℝ≥0) t ×ˢ (∅ : Set S) = (∅ : Set (ℝ≥0 × S)) := Set.prod_empty
            rw [hEq]; exact MeasurableSet.empty
          measurableSet_compl := fun B hB => by
            have hIoc_univ : MeasurableSet[G] (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set S)) := by
              have hEq : Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set S) =
                  ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) t ×ˢ LocalizedSpace.seq S n := by
                ext p
                simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion]
                constructor
                · intro hp
                  have hs : p.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
                    rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
                  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
                  exact ⟨n, hp, hn⟩
                · rintro ⟨n, hp, _⟩
                  exact hp
              rw [hEq]
              exact MeasurableSet.iUnion fun n =>
                hCmem _ (Or.inl ⟨t, LocalizedSpace.seq S n, hseq n, rfl⟩)
            have hEq : Set.Ioc (0 : ℝ≥0) t ×ˢ Bᶜ =
                (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set S)) \ (Set.Ioc (0 : ℝ≥0) t ×ˢ B) := by
              ext p
              simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ]
              tauto
            rw [hEq]
            exact hIoc_univ.diff hB
          measurableSet_iUnion := fun f hf => by
            have hEq : Set.Ioc (0 : ℝ≥0) t ×ˢ (⋃ i, f i) =
                ⋃ i, Set.Ioc (0 : ℝ≥0) t ×ˢ f i := by ext p; simp [Set.mem_iUnion]
            rw [hEq]; exact MeasurableSet.iUnion hf }
      have hle : MeasurableSpace.generateFrom Pset ≤ m2 := by
        refine MeasurableSpace.generateFrom_le ?_
        intro B' hB'
        change MeasurableSet[G] (Set.Ioc 0 t ×ˢ B')
        exact hCmem _ (Or.inl ⟨t, B', hB', rfl⟩)
      have hBm2 : MeasurableSet[m2] B := by
        have hB' : MeasurableSet[MeasurableSpace.generateFrom Pset] B := by
          rw [hgenP]; exact hB
        exact hle B hB'
      exact hBm2
    have h0_meas : MeasurableSet[G] (({0} : Set ℝ≥0) ×ˢ B) := by
      have h0_univ : MeasurableSet[G] ((({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S))) := by
        have hEq : (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) =
            ⋃ n : ℕ, (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
          ext p
          simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff, Set.mem_iUnion]
          constructor
          · intro hp0
            have hs : p.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
              rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
            exact ⟨n, hp0, hn⟩
          · rintro ⟨n, hp0, _⟩
            exact hp0
        rw [hEq]
        exact MeasurableSet.iUnion fun n =>
          hCmem _ (Or.inr ⟨LocalizedSpace.seq S n, hseq n, rfl⟩)
      have hEq : (({0} : Set ℝ≥0) ×ˢ B) =
          (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) ∩ ((Set.univ : Set ℝ≥0) ×ˢ B) := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true]; tauto
      rw [hEq]
      exact h0_univ.inter hunivB
    let m4 : MeasurableSpace ℝ≥0 :=
      { MeasurableSet' := fun U => MeasurableSet[G] (U ×ˢ B)
        measurableSet_empty := by
          have hEq : (∅ : Set ℝ≥0) ×ˢ B = (∅ : Set (ℝ≥0 × S)) := Set.empty_prod
          rw [hEq]; exact MeasurableSet.empty
        measurableSet_compl := fun U hU => by
          have hEq : Uᶜ ×ˢ B = ((Set.univ : Set ℝ≥0) ×ˢ B) \ (U ×ˢ B) := by
            ext p
            simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ]
            tauto
          rw [hEq]
          exact hunivB.diff hU
        measurableSet_iUnion := fun f hf => by
          have hEq : (⋃ i, f i) ×ˢ B = ⋃ i, f i ×ˢ B := by ext p; simp [Set.mem_iUnion]
          rw [hEq]; exact MeasurableSet.iUnion hf }
    have hle4 : MeasurableSpace.generateFrom
        (Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}} : Set (Set ℝ≥0)) ≤ m4 := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro s (⟨t, rfl⟩ | rfl)
      · exact hIoc_meas t
      · exact h0_meas
    have hU_m4 : MeasurableSet[m4] U := by
      have hU' : MeasurableSet[MeasurableSpace.generateFrom
          (Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}} : Set (Set ℝ≥0))] U := by
        rw [← node_generateFrom_Ioc_zero]
        exact hU
      exact hle4 U hU'
    exact hU_m4
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s (⟨t, B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact measurableSet_Ioc.prod (hB_meas B hB)
    · exact (measurableSet_singleton 0).prod (hB_meas B hB)

/-- Almost sure uniqueness of the predictable random measure with prescribed expected predictable
integrals. -/
private lemma node_predictable_measure_unique [StandardBorelSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ)
    {η η' : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : IsMarkedRandomMeasure η) (hη_pred : IsPredictableMeasure 𝓕 η)
    (hη'_marked : IsMarkedRandomMeasure η') (hη'_pred : IsPredictableMeasure 𝓕 η')
    (hη_int : ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P)
    (hη'_int : ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η' ω ∂P) :
    ∀ᵐ ω ∂P, η' ω = η ω := by
  let S0 : Set (Set S) := Set.range (LocalizedSpace.seq S) ∪
    Set.range (fun p : ℕ × ℕ =>
      MeasurableSpace.natGeneratingSequence S p.1 ∩ LocalizedSpace.seq S p.2)
  have hS0_count : S0.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  haveI : Countable {B : Set S // B ∈ S0} := hS0_count.to_subtype
  let Pset : Set (Set S) := Set.range (fun l : {l : List {B : Set S // B ∈ S0} // l ≠ []} =>
    nodeListInter (l.1.map Subtype.val))
  have hP_count : Pset.Countable := Set.countable_range _
  have hP_med : ∀ B ∈ Pset, MeasurableSet B := by
    rintro B ⟨l, rfl⟩
    refine nodeListInter_measurable ?_
    intro C hC
    rcases List.mem_map.mp hC with ⟨B0, _, rfl⟩
    rcases B0.2 with ⟨m, hseq⟩ | ⟨p, hpeq⟩
    · rw [← hseq]
      exact LocalizedSpace.measurableSet_seq m
    · rw [← hpeq]
      exact (MeasurableSpace.measurableSet_natGeneratingSequence p.1).inter
        (LocalizedSpace.measurableSet_seq p.2)
  have hP_bdd : ∀ B ∈ Pset, Bornology.IsBounded B := by
    rintro B ⟨l, rfl⟩
    cases hl : l.1 with
    | nil => exact absurd hl l.2
    | cons B0 rest =>
      have hsub : nodeListInter (l.1.map Subtype.val) ⊆ B0.1 := by
        refine nodeListInter_subset_of_mem ?_
        simp [hl]
      have hB0b : Bornology.IsBounded B0.1 := by
        rcases B0.2 with ⟨m, hseq⟩ | ⟨p, hpeq⟩
        · rw [← hseq]
          exact LocalizedSpace.isBounded_seq m
        · rw [← hpeq]
          exact (LocalizedSpace.isBounded_seq p.2).subset Set.inter_subset_right
      exact hB0b.subset hsub
  have hP_pi : IsPiSystem Pset := by
    rintro s ⟨l1, rfl⟩ t ⟨l2, rfl⟩ _
    refine ⟨⟨l1.1 ++ l2.1, ?_⟩, ?_⟩
    · intro h
      have h1 : l1.1 = [] := (List.append_eq_nil_iff.mp h).1
      exact l1.2 h1
    · dsimp only
      rw [List.map_append, nodeListInter_append]
  have hP_seq : ∀ n, LocalizedSpace.seq S n ∈ Pset := by
    intro n
    let B0 : {B : Set S // B ∈ S0} := ⟨LocalizedSpace.seq S n, Or.inl ⟨n, rfl⟩⟩
    refine ⟨⟨[B0], by simp⟩, ?_⟩
    simp [nodeListInter, B0]
  have hP_gen : MeasurableSpace.generateFrom Pset = (inferInstance : MeasurableSpace S) := by
    have hGmem : ∀ i n, MeasurableSpace.natGeneratingSequence S i ∩
        LocalizedSpace.seq S n ∈ Pset := by
      intro i n
      let B0 : {B : Set S // B ∈ S0} :=
        ⟨MeasurableSpace.natGeneratingSequence S i ∩ LocalizedSpace.seq S n,
          Or.inr ⟨(i, n), rfl⟩⟩
      refine ⟨⟨[B0], by simp⟩, ?_⟩
      simp [nodeListInter, B0]
    have hnat : ∀ i, MeasurableSet[MeasurableSpace.generateFrom Pset]
        (MeasurableSpace.natGeneratingSequence S i) := by
      intro i
      have hEq : MeasurableSpace.natGeneratingSequence S i =
          ⋃ n : ℕ, (MeasurableSpace.natGeneratingSequence S i ∩ LocalizedSpace.seq S n) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hx
          have hsu : x ∈ ⋃ n, LocalizedSpace.seq S n := by
            rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hsu
          exact ⟨n, hx, hn⟩
        · rintro ⟨_, hx, _⟩; exact hx
      rw [hEq]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom (hGmem i n)
    have hle_amb : MeasurableSpace.generateFrom
        (Set.range (MeasurableSpace.natGeneratingSequence S)) ≤
        MeasurableSpace.generateFrom Pset := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, rfl⟩
      exact hnat i
    rw [MeasurableSpace.generateFrom_natGeneratingSequence S] at hle_amb
    exact le_antisymm (MeasurableSpace.generateFrom_le hP_med) hle_amb
  have hη_comp : IsCompensatorMeasure 𝓕 P ξ η :=
    (isCompensatorMeasure_iff_lintegral_eq h𝓕 hξ hadapted hint hη_marked hη_pred).mpr hη_int
  have hη'_comp : IsCompensatorMeasure 𝓕 P ξ η' :=
    (isCompensatorMeasure_iff_lintegral_eq h𝓕 hξ hadapted hint hη'_marked hη'_pred).mpr hη'_int
  have h_indist : ∀ B ∈ Pset, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      markProcess η B t ω = markProcess η' B t ω := by
    intro B hB
    have hBm := hP_med B hB
    have hBb := hP_bdd B hB
    have hXinc := isIncreasingProcess_markProcess (𝓕 := 𝓕) hξ hadapted hBm hBb
    have hXsub := node_isLocalSubmartingale_of_isIncreasingProcess_of_hasLocallyIntegrable
      hXinc (hint B hBm hBb)
    have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => markProcess ξ B t ω :=
      Filter.Eventually.of_forall hXinc.isRightContinuous
    exact (exists_isCompensator_and_unique (𝓕 := 𝓕) (P := P) h𝓕 hXsub hXrc).2
      (markProcess η B) (markProcess η' B)
      (hη_comp.isCompensator B hBm hBb) (hη'_comp.isCompensator B hBm hBb)
  have h_all : ∀ᵐ ω ∂P, ∀ B ∈ Pset, ∀ t : ℝ≥0,
      markProcess η B t ω = markProcess η' B t ω :=
    (ae_ball_iff hP_count).mpr h_indist
  let Nbad : Set Ω := {ω | ¬ ∀ B ∈ Pset, ∀ t : ℝ≥0,
    markProcess η B t ω = markProcess η' B t ω}
  have hNbad : P Nbad = 0 := ae_iff.mp h_all
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNbad] with ω hω
  have hωeq : ∀ B ∈ Pset, ∀ t : ℝ≥0,
      markProcess η B t ω = markProcess η' B t ω := by
    simpa [Nbad] using hω
  let Cmark : Set (Set (ℝ≥0 × S)) :=
    {s : Set (ℝ≥0 × S) | ∃ (t : ℝ≥0) (B : Set S), B ∈ Pset ∧ s = Set.Ioc 0 t ×ˢ B} ∪
      {s : Set (ℝ≥0 × S) | ∃ B : Set S, B ∈ Pset ∧ s = ({0} ×ˢ B)}
  let Tmark : Set (Set (ℝ≥0 × S)) :=
    Set.range (fun n : ℕ => Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n)
  have h_gen : (inferInstance : MeasurableSpace (ℝ≥0 × S)) =
      MeasurableSpace.generateFrom Cmark :=
    node_generateFrom_mark_rects (S := S) (Pset := Pset) hP_gen hP_seq
  have h_pi : IsPiSystem Cmark := node_isPiSystem_mark_rects Pset hP_pi
  have hT_count : Tmark.Countable := Set.countable_range _
  have hU : ⋃₀ Tmark = Set.univ := by
    ext p
    constructor
    · intro _; exact Set.mem_univ p
    · intro _
      have hs : p.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
        rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
      obtain ⟨n2, hn2⟩ := Set.mem_iUnion.mp hs
      obtain ⟨n1, hn1⟩ := exists_nat_ge (p.1 : ℝ)
      have hn1' : p.1 ≤ (n1 : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; simpa using hn1
      let n := max n1 n2
      refine ⟨Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n, ⟨n, rfl⟩, ?_⟩
      refine ⟨⟨zero_le, ?_⟩, ?_⟩
      · exact hn1'.trans (by exact_mod_cast le_max_left n1 n2)
      · exact LocalizedSpace.monotone_seq (le_max_right n1 n2) hn2
  have h_top : ∀ t ∈ Tmark, η' ω t ≠ ∞ := by
    rintro t ⟨n, rfl⟩
    have hbdd : Bornology.IsBounded (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) :=
      (Metric.isBounded_Icc (0 : ℝ≥0) (n : ℝ≥0)).prod (LocalizedSpace.isBounded_seq n)
    exact (hη'_marked.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
  have hrect_eq : ∀ (u : ℝ≥0) {B : Set S}, B ∈ Pset →
      η' ω (Set.Ioc 0 u ×ˢ B) = η ω (Set.Ioc 0 u ×ˢ B) := by
    intro u B hB
    have heq := hωeq B hB u
    unfold markProcess at heq
    have hbdd : Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) u ×ˢ B) :=
      (Metric.isBounded_Ioc (0 : ℝ≥0) u).prod (hP_bdd B hB)
    have hfinη : η ω (Set.Ioc 0 u ×ˢ B) ≠ ∞ :=
      (hη_marked.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
    have hfinη' : η' ω (Set.Ioc 0 u ×ˢ B) ≠ ∞ :=
      (hη'_marked.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
    exact (ENNReal.toReal_eq_toReal_iff' hfinη' hfinη).mp heq.symm
  have hzero_eq : ∀ {B : Set S}, B ∈ Pset →
      η' ω (({0} : Set ℝ≥0) ×ˢ B) = η ω (({0} : Set ℝ≥0) ×ˢ B) := by
    intro B _
    have h1 : η' ω (({0} : Set ℝ≥0) ×ˢ B) = 0 :=
      measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hη'_marked.measure_zero ω)
    have h2 : η ω (({0} : Set ℝ≥0) ×ˢ B) = 0 :=
      measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hη_marked.measure_zero ω)
    rw [h1, h2]
  have hST : ∀ t ∈ Tmark, ∀ s ∈ Cmark, η' ω (s ∩ t) = η ω (s ∩ t) := by
    rintro t ⟨n, rfl⟩ s (⟨u, B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · by_cases hne : (B ∩ LocalizedSpace.seq S n).Nonempty
      · have hB' : B ∩ LocalizedSpace.seq S n ∈ Pset := hP_pi B hB _ (hP_seq n) hne
        have hEq : (Set.Ioc 0 u ×ˢ B) ∩ (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) =
            Set.Ioc 0 (min u (n : ℝ≥0)) ×ˢ (B ∩ LocalizedSpace.seq S n) := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hu0, hu1⟩, hpB⟩, ⟨hn0, hn1⟩, hpSeq⟩
            exact ⟨⟨hu0, le_min hu1 hn1⟩, hpB, hpSeq⟩
          · rintro ⟨⟨hu0, hmin⟩, hpB, hpSeq⟩
            exact ⟨⟨⟨hu0, (le_min_iff.mp hmin).1⟩, hpB⟩,
              ⟨zero_le, (le_min_iff.mp hmin).2⟩, hpSeq⟩
        rw [hEq]
        exact hrect_eq (min u (n : ℝ≥0)) hB'
      · have hemp : B ∩ LocalizedSpace.seq S n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        have hEq : (Set.Ioc 0 u ×ˢ B) ∩ (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hpB⟩, _, hpSeq⟩
          exact hne ⟨p.2, hpB, hpSeq⟩
        rw [hEq, measure_empty, measure_empty]
    · have hEq : (({0} : Set ℝ≥0) ×ˢ B) ∩
          (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) =
          ({0} : Set ℝ≥0) ×ˢ (B ∩ LocalizedSpace.seq S n) := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hp0, hpB⟩, _, hpSeq⟩
          exact ⟨hp0, hpB, hpSeq⟩
        · rintro ⟨hp0, hpB, hpSeq⟩
          exact ⟨⟨hp0, hpB⟩, ⟨by simp [hp0], by simp [hp0]⟩, hpSeq⟩
      rw [hEq]
      have h1 : η' ω (({0} : Set ℝ≥0) ×ˢ (B ∩ LocalizedSpace.seq S n)) = 0 :=
        measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hη'_marked.measure_zero ω)
      have h2 : η ω (({0} : Set ℝ≥0) ×ˢ (B ∩ LocalizedSpace.seq S n)) = 0 :=
        measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hη_marked.measure_zero ω)
      rw [h1, h2]
  have hT_eq : ∀ t ∈ Tmark, η' ω t = η ω t := by
    rintro t ⟨n, rfl⟩
    dsimp only
    have hsplit : Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n =
        (Set.Ioc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) ∪
          (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      ext p
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, hle⟩, hp⟩
        by_cases hp0 : p.1 = 0
        · exact Or.inr ⟨hp0, hp⟩
        · exact Or.inl ⟨⟨pos_iff_ne_zero.mpr hp0, hle⟩, hp⟩
      · rintro (⟨⟨h0, hle⟩, hp⟩ | ⟨hp0, hp⟩)
        · exact ⟨⟨le_of_lt h0, hle⟩, hp⟩
        · exact ⟨⟨by simp [hp0], by simp [hp0]⟩, hp⟩
    have hdisj : Disjoint (Set.Ioc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n)
        (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact (ne_of_gt hp1.1.1) hp2.1
    have hmeas2 : MeasurableSet (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) :=
      (measurableSet_singleton 0).prod (LocalizedSpace.measurableSet_seq n)
    rw [hsplit, measure_union hdisj hmeas2, measure_union hdisj hmeas2]
    congr 1
    · exact hrect_eq (n : ℝ≥0) (hP_seq n)
    · exact hzero_eq (hP_seq n)
  exact Measure.ext_of_generateFrom_of_cover (μ := η' ω) (ν := η ω) (S := Cmark) (T := Tmark)
    h_gen hT_count h_pi hU h_top hST hT_eq

/-- [kallenberg2021], Theorem 10.21 (Grigelionis, Jacod): an adapted, locally integrable random
measure on `(0, ∞) × S`, with `S` Borel, has an almost surely unique predictable random measure
with the same expected predictable integrals. -/
theorem exists_isPredictableMeasure_lintegral_eq {ξ : Ω → Measure (ℝ≥0 × S)} [StandardBorelSpace S]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) :
    ∃ η : Ω → Measure (ℝ≥0 × S), (IsMarkedRandomMeasure η ∧ IsPredictableMeasure 𝓕 η ∧
      ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
        ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P) ∧
      ∀ η' : Ω → Measure (ℝ≥0 × S), IsMarkedRandomMeasure η' → IsPredictableMeasure 𝓕 η' →
        (∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
          ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η' ω ∂P) →
        ∀ᵐ ω ∂P, η' ω = η ω := by
  by_cases hS : Nonempty S
  · haveI : Nonempty S := hS
    obtain ⟨η, hη_marked, hη_pred, hη_int⟩ :=
      node_exists_marked_predictable_measure (𝓕 := 𝓕) (P := P) h𝓕 hξ hadapted hint
    refine ⟨η, ⟨hη_marked, hη_pred, hη_int⟩, ?_⟩
    intro η' hη'_marked hη'_pred hη'_int
    exact node_predictable_measure_unique (𝓕 := 𝓕) (P := P)
      h𝓕 hξ hadapted hint hη_marked hη_pred hη'_marked hη'_pred hη_int hη'_int
  · haveI : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · refine ⟨measurable_const, ?_, ?_⟩
      · intro ω; simp
      · intro ω
        rw [Measure.isBoundedlyFinite_iff_measurable]
        simp
    · intro B' _ _
      unfold IsStronglyPredictable
      have hzero : Function.uncurry (markProcess (fun _ : Ω => (0 : Measure (ℝ≥0 × S))) B') =
          fun _ : ℝ≥0 × Ω => (0 : ℝ) := by
        funext p
        change ((0 : Measure (ℝ≥0 × S)) (Set.Ioc 0 p.1 ×ˢ B')).toReal = (0 : ℝ)
        simp
      rw [hzero]
      exact (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (0 : ℝ)).stronglyMeasurable
    · intro V _
      refine lintegral_congr fun ω => ?_
      have hξ0 : ξ ω = 0 := Measure.eq_zero_of_isEmpty (ξ ω)
      simp [markedLIntegral, hξ0]
    · intro η' _ _ _
      filter_upwards with ω
      exact Measure.eq_zero_of_isEmpty (η' ω)

/-- [kallenberg2021], before and in Theorem 10.21: an adapted, locally integrable random measure on
`(0, ∞) × S`, with `S` Borel, has a compensator, defined through the processes `ξ_t B`, and it is
almost surely unique. -/
theorem exists_isCompensatorMeasure_and_unique {ξ : Ω → Measure (ℝ≥0 × S)} [StandardBorelSpace S]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) :
    ∃ η : Ω → Measure (ℝ≥0 × S), IsCompensatorMeasure 𝓕 P ξ η ∧
      ∀ η' : Ω → Measure (ℝ≥0 × S), IsCompensatorMeasure 𝓕 P ξ η' → ∀ᵐ ω ∂P, η' ω = η ω := by
  obtain ⟨η, ⟨hη_marked, hη_pred, hη_int⟩, hη_uniq⟩ :=
    exists_isPredictableMeasure_lintegral_eq (𝓕 := 𝓕) (P := P) h𝓕 hξ hadapted hint
  have hη_comp : IsCompensatorMeasure 𝓕 P ξ η :=
    (isCompensatorMeasure_iff_lintegral_eq h𝓕 hξ hadapted hint hη_marked hη_pred).mpr hη_int
  refine ⟨η, hη_comp, ?_⟩
  intro η' hη'_comp
  have hη'_pred : IsPredictableMeasure 𝓕 η' := fun B hB hb =>
    (hη'_comp.isCompensator B hB hb).isPredictable
  have hη'_int := (isCompensatorMeasure_iff_lintegral_eq h𝓕 hξ hadapted hint
    hη'_comp.isMarkedRandomMeasure hη'_pred).mp hη'_comp
  exact hη_uniq η' hη'_comp.isMarkedRandomMeasure hη'_pred hη'_int
end BoxHelpers

end Kallenberg.Internal.Compensator

