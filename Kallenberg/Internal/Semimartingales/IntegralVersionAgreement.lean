/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.StepIntegralBilinearity
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralExistence
public import Kallenberg.Internal.Semimartingales.CovariationCompensator
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralRules
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralContinuity
public import Kallenberg.Internal.Semimartingales.MartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.CovariationEnergy
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # Agreement with the integrals of 20.2 and 20.4

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section PathComputations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
private lemma measurable_eval_predictable (ω : Ω) :
    Measurable[inferInstance, 𝓕.predictable] fun t : ℝ≥0 ↦ (t, ω) := by
  rw [measurable_iff_comap_le, Kallenberg.Internal.Compensator.predictable_eq_generateFrom_prod,
    MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨B, (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩), rfl⟩
  · by_cases hω : ω ∈ A
    · have hpre : (fun s : ℝ≥0 ↦ (s, ω)) ⁻¹' (Set.univ ×ˢ A) = Set.univ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.univ
    · have hpre : (fun s : ℝ≥0 ↦ (s, ω)) ⁻¹' (Set.univ ×ˢ A) = ∅ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.empty
  · by_cases hω : ω ∈ A
    · have hpre : (fun s : ℝ≥0 ↦ (s, ω)) ⁻¹' (Set.Ioi t ×ˢ A) = Set.Ioi t := by
        ext s
        simp [hω]
      rw [hpre]
      exact measurableSet_Ioi
    · have hpre : (fun s : ℝ≥0 ↦ (s, ω)) ⁻¹' (Set.Ioi t ×ˢ A) = ∅ := by
        ext s
        simp [hω]
      rw [hpre]
      exact MeasurableSet.empty

omit [𝓕.IsRightContinuous] in
private lemma measurableSet_predictable_pos_le_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  have h1 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} :=
    Kallenberg.Internal.Compensator.measurableSet_predictable_lt_time hτ
  have h2 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} := by
    have hEq : {p : ℝ≥0 × Ω | (0 : ℝ≥0) < p.1} =
        Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω) := by
      ext p
      simp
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

private lemma generateFrom_Ioc_zero :
    (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom
        (Set.range (fun t : ℝ≥0 ↦ Set.Ioc (0 : ℝ≥0) t) ∪ {{0}} : Set (Set ℝ≥0)) := by
  let C : Set (Set ℝ≥0) := Set.range (fun t : ℝ≥0 ↦ Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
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
          exact ⟨⟨lt_trans hpos hly, hyu⟩, fun h ↦ (not_lt_of_ge h.2) hly⟩
        · rintro ⟨⟨h0y, hyu⟩, hnot⟩
          exact ⟨by_contra fun h ↦ hnot ⟨h0y, le_of_not_gt h⟩, hyu⟩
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

omit [𝓕.IsRightContinuous] in
private lemma pathMeasure_stoppedProcess_eq_restrict {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathMeasure (fun t ↦ stoppedProcess A τ t ω) =
      (pathMeasure (fun t ↦ A t ω)).restrict {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω} := by
  let C : Set (Set ℝ≥0) := Set.range (fun t : ℝ≥0 ↦ Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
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
  have hYmono : Monotone fun t ↦ stoppedProcess A τ t ω :=
    monotone_stoppedProcess (hA.mono ω)
  have hYrc : IsRightContinuous fun t ↦ stoppedProcess A τ t ω :=
    isRightContinuous_stoppedProcess (hA.isRightContinuous ω) τ
  have hYzero : stoppedProcess A τ 0 ω = 0 := by
    simp [stoppedProcess, hA.zero ω]
  have hXzero : A 0 ω = 0 := hA.zero ω
  have hpath0 : pathMeasure (fun u ↦ A u ω) ({0} : Set ℝ≥0) = 0 := by
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom C :=
    generateFrom_Ioc_zero
  have h_eq : ∀ s ∈ C, pathMeasure (fun t ↦ stoppedProcess A τ t ω) s =
      (pathMeasure (fun t ↦ A t ω)).restrict {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω} s := by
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
        pathMeasure (fun u ↦ stoppedProcess A τ u ω) (Set.Ioc 0 t)
            = ENNReal.ofReal (stoppedProcess A τ t ω) := by
              rw [(pathMeasure_spec hYmono hYrc).1 0 t, hYzero, sub_zero]
        _ = ENNReal.ofReal (A m ω) := rfl
        _ = ENNReal.ofReal (A m ω - A 0 ω) := by rw [hXzero, sub_zero]
        _ = pathMeasure (fun u ↦ A u ω) (Set.Ioc 0 m) :=
              ((pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).1 0 m).symm
        _ = pathMeasure (fun u ↦ A u ω)
              (Set.Ioc (0 : ℝ≥0) t ∩ {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω}) := by rw [hpre]
        _ = (pathMeasure (fun u ↦ A u ω)).restrict
              {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω} (Set.Ioc 0 t) :=
              (Measure.restrict_apply measurableSet_Ioc).symm
    · rw [(pathMeasure_spec hYmono hYrc).2.1 0, pathJump_zero, ENNReal.ofReal_zero,
        Measure.restrict_apply (measurableSet_singleton 0)]
      exact (measure_mono_null Set.inter_subset_left hpath0).symm
  refine Measure.ext_of_generateFrom_of_iUnion C
    (fun i : ℕ ↦ if i = 0 then ({0} : Set ℝ≥0) else Set.Ioc (0 : ℝ≥0) (i : ℝ≥0)) hgen hpi ?_ ?_ ?_ h_eq
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx
      refine ⟨0, ?_⟩
      simp
    · have hxpos : 0 < x := pos_iff_ne_zero.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      have hnx : x ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simpa using hn
      refine ⟨n + 1, ?_⟩
      have hne : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
      simp only [hne, ↓reduceIte]
      refine ⟨hxpos, ?_⟩
      exact hnx.trans (Nat.cast_le.mpr (Nat.le_succ n))
  · intro i
    by_cases hi : i = 0
    · subst hi
      simp [C]
    · simp only [hi, ↓reduceIte, C]
      exact Or.inl ⟨(i : ℝ≥0), rfl⟩
  · intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      rw [(pathMeasure_spec hYmono hYrc).2.1 0, pathJump_zero, ENNReal.ofReal_zero]
      exact ENNReal.zero_ne_top
    · simp only [hi, ↓reduceIte]
      rw [(pathMeasure_spec hYmono hYrc).1 0 (i : ℝ≥0), hYzero, sub_zero]
      exact ENNReal.ofReal_ne_top

omit [𝓕.IsRightContinuous] in
private lemma stieltjesLIntegral_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {v : ℝ≥0 → Ω → ℝ≥0∞} (hv : Measurable[𝓕.predictable] (Function.uncurry v)) (ω : Ω) :
    stieltjesLIntegral (fun t ω' ↦
      v t ω' * ({q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (t, ω'))) A ω =
      stieltjesLIntegral v (stoppedProcess A τ) ω := by
  let C : Set (ℝ≥0 × Ω) := {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2}
  have hC : MeasurableSet[𝓕.predictable] C := measurableSet_predictable_pos_le_time hτ
  let s : Set ℝ≥0 := {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}
  have hs : MeasurableSet s := by
    cases hτω : τ ω with
    | top =>
      have hset : s = Set.univ := by
        ext t
        simp only [s, Set.mem_ofPred_eq, Set.mem_univ, hτω, iff_true]
        exact le_top
      rw [hset]
      exact MeasurableSet.univ
    | coe r =>
      have hset : s = Set.Iic r := by
        ext t
        simp only [s, Set.mem_ofPred_eq, Set.mem_Iic, hτω]
        exact WithTop.coe_le_coe
      rw [hset]
      exact measurableSet_Iic
  have hpath0 : pathMeasure (fun t ↦ A t ω) ({0} : Set ℝ≥0) = 0 := by
    rw [(pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.1 0, pathJump_zero,
      ENNReal.ofReal_zero]
  have hslice : Measurable fun t : ℝ≥0 ↦ v t ω := hv.comp (measurable_eval_predictable ω)
  have hae : ∀ᵐ t ∂pathMeasure (fun t ↦ A t ω), t ≠ 0 := by
    rw [ae_iff]
    simpa using hpath0
  unfold stieltjesLIntegral
  rw [pathMeasure_stoppedProcess_eq_restrict hA τ ω]
  symm
  calc
    ∫⁻ t, v t ω ∂(pathMeasure (fun t ↦ A t ω)).restrict s
        = ∫⁻ t, s.indicator (fun t ↦ v t ω) t ∂pathMeasure (fun t ↦ A t ω) :=
          (lintegral_indicator hs (fun t ↦ v t ω)).symm
    _ = ∫⁻ t, (fun t ω' ↦ v t ω' * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω')) t ω
          ∂pathMeasure (fun t ↦ A t ω) := by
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
            have hnot : (t, ω) ∉ C := fun hh ↦ h (hmem.mpr hh)
            simp [Set.indicator_of_notMem hnot]

end PathComputations

section EnergyComputations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma runningSup_stoppedProcess_le (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : runningSup (stoppedProcess X τ) t ω ≤ runningSup X t ω := by
  unfold runningSup
  refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
  let u : ℝ≥0 := (min (s : WithTop ℝ≥0) (τ ω)).untopA
  change ‖X u ω‖ₑ ≤ _
  have hu : u ≤ s := by
    rw [← WithTop.coe_le_coe, coe_untopA_min]
    exact min_le_left _ _
  exact le_iSup_of_le u (le_iSup_of_le (hu.trans hs) le_rfl)

omit [𝓕.IsRightContinuous] in
private lemma stieltjesLIntegral_eq_lintegral_stoppedMeasure {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0 → Ω → ℝ≥0∞) (ω : Ω) :
    stieltjesLIntegral v (stoppedProcess A τ) ω = ∫⁻ s, v s ω ∂stoppedMeasure A τ ω := by
  have hset : (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) = {0}ᶜ := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨n, h, _⟩ ↦ h.ne', fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact ⟨n, pos_iff_ne_zero.2 h, hn⟩
  have hmono : Monotone fun t ↦ stoppedProcess A τ t ω := monotone_stoppedProcess (hA.mono ω)
  have hrc : IsRightContinuous fun t ↦ stoppedProcess A τ t ω :=
    isRightContinuous_stoppedProcess (hA.isRightContinuous ω) τ
  have h0 : pathMeasure (fun t ↦ stoppedProcess A τ t ω) ({0} : Set ℝ≥0) = 0 :=
    pathMeasure_singleton_zero hmono hrc
  have hrestrict : (pathMeasure (fun t ↦ stoppedProcess A τ t ω)).restrict {0}ᶜ =
      pathMeasure (fun t ↦ stoppedProcess A τ t ω) :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h0)
  unfold stieltjesLIntegral stoppedMeasure
  rw [hset, hrestrict]

private lemma lintegral_half_lt_top_of_lintegral_lt_top {T : Ω → ℝ≥0∞}
    (hTmeas : AEMeasurable T P) (hT : ∫⁻ ω, T ω ∂P < ∞) :
    ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
  have hle : ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, T ω ∂P := by
    calc ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P
        ≤ ∫⁻ ω, (1 + T ω) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases h1 : T ω ≤ 1
          · exact (ENNReal.rpow_le_one h1 (by norm_num)).trans (le_add_of_nonneg_right zero_le)
          · have h1' : 1 ≤ T ω := le_of_not_ge h1
            have hpow : T ω ^ (1 / 2 : ℝ) ≤ T ω := by
              simpa using ENNReal.rpow_le_rpow_of_exponent_le h1' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
            exact hpow.trans (le_add_of_nonneg_left zero_le)
      _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, T ω ∂P :=
        lintegral_add_right' (fun _ : Ω ↦ (1 : ℝ≥0∞)) hTmeas
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨by simp, hT⟩)

end EnergyComputations

section MartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For a local `L²`-martingale, every integrand of class `L²(M)` belongs to the class `L(M)` of
[kallenberg2021], Theorem 20.13. -/
theorem isPredictableMartingaleIntegrand_of_isPredictableL2Integrand (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hV : IsPredictableL2Integrand 𝓕 P M V) : IsPredictableMartingaleIntegrand 𝓕 P M V := by
  obtain ⟨-, R, hRc, hRiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hR : IsPredictableCovariation 𝓕 P M M R := (hRiff R).2 (.refl P _)
  have hRi : IsIncreasingProcess 𝓕 R := hRc.isIncreasingProcess
  obtain ⟨ρ, hρ, hρfin⟩ := exists_isLocalizingSequence_lintegral_lt_top h𝓕 hM hV hR hRi
  obtain ⟨hMloc, hMcad, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
  have hMsemi : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hMloc hMcad
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).1
  obtain ⟨hQad, hQcad, hQzero, -⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  obtain ⟨Q', hQ'i, hQQ'⟩ :=
    (exists_isRightContinuous_indistinguishable h𝓕 hQad (hQcad.mono fun ω h ↦ h.isRightContinuous)).2
      (hQzero.and (ae_monotone_of_isOptionalCovariation_self h𝓕 hQ))
  have hQ'cov : IsOptionalCovariation 𝓕 P M M Q' :=
    IsOptionalCovariation.congr h𝓕 hQ (.refl P M) (.refl P M) hQQ'
  have hcomp := isSignedCompensator_optionalCovariation h𝓕 hM hM hQ hR
  have hQ'liv : HasLocallyIntegrableVariation 𝓕 P Q' :=
    hasLocallyIntegrableVariation_congr hcomp.1 hQQ'
  have hQ'int : HasLocallyIntegrableLimit 𝓕 P Q' :=
    (hasLocallyIntegrableVariation_iff_of_isIncreasingProcess hQ'i).1 hQ'liv
  have hcomp' : IsCompensator 𝓕 P Q' R :=
    (isSignedCompensator_iff_isCompensator h𝓕 hRi).1
      (IsSignedCompensator.congr h𝓕 hcomp.2 hQQ' (.refl P R))
  obtain ⟨V', hV', hVV'⟩ := hV.isPredictableProcess
  let v : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖V' s ω‖ₑ ^ 2
  have hv : Measurable[𝓕.predictable] (Function.uncurry v) :=
    (measurable_enorm.pow_const 2).comp hV'.measurable
  refine ⟨hV.isPredictableProcess, Q', hQ'cov, ρ, hρ, fun n ↦ ?_⟩
  let E : Ω → ℝ≥0∞ := energy V Q' (ρ n)
  let T : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s, v s ω ∂stoppedMeasure Q' (ρ n) ω
  have hE : E =ᵐ[P] fun ω ↦ T ω ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_energy_eq h𝓕 hQ'cov (ρ n), hVV'] with ω hω hVω
    simpa only [E, T, v, hVω] using hω V
  have hEmeas : AEMeasurable E P := aemeasurable_energy h𝓕 hQ'cov hV.isPredictableProcess (hρ.isStoppingTime n)
  have hTsq : T =ᵐ[P] fun ω ↦ E ω ^ (2 : ℝ) := by
    filter_upwards [hE] with ω hω
    rw [hω, ← ENNReal.rpow_mul]
    norm_num
  have hTmeas : AEMeasurable T P := (hEmeas.pow_const 2).congr hTsq.symm
  let C : Set (ℝ≥0 × Ω) := {q | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ ρ n q.2}
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    v t ω * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω)
  have hC : MeasurableSet[𝓕.predictable] C := measurableSet_predictable_pos_le_time (hρ.isStoppingTime n)
  have hW : Measurable[𝓕.predictable] (Function.uncurry W) :=
    hv.mul (Measurable.indicator measurable_const hC)
  have hdual := (isCompensator_iff_lintegral_eq h𝓕 hQ'i hQ'int hRi
    hRc.hasLocallyIntegrableLimit hRc.isPredictable).1 hcomp' W hW
  have hdual' : ∫⁻ ω, stieltjesLIntegral v (stoppedProcess Q' (ρ n)) ω ∂P =
      ∫⁻ ω, stieltjesLIntegral v (stoppedProcess R (ρ n)) ω ∂P := by
    calc
      ∫⁻ ω, stieltjesLIntegral v (stoppedProcess Q' (ρ n)) ω ∂P =
          ∫⁻ ω, stieltjesLIntegral W Q' ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        exact (stieltjesLIntegral_stoppedProcess hQ'i (hρ.isStoppingTime n) hv ω).symm
      _ = ∫⁻ ω, stieltjesLIntegral W R ω ∂P := hdual
      _ = ∫⁻ ω, stieltjesLIntegral v (stoppedProcess R (ρ n)) ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        exact stieltjesLIntegral_stoppedProcess hRi (hρ.isStoppingTime n) hv ω
  have hRfin : ∫⁻ ω, stieltjesLIntegral v (stoppedProcess R (ρ n)) ω ∂P < ∞ := by
    refine lt_of_eq_of_lt ?_ (hρfin n).2
    refine lintegral_congr_ae ?_
    filter_upwards [hVV'] with ω hVω
    simp only [stieltjesLIntegral, v, hVω]
  have hTfin : ∫⁻ ω, T ω ∂P < ∞ := by
    rw [show (∫⁻ ω, T ω ∂P) = ∫⁻ ω, stieltjesLIntegral v (stoppedProcess Q' (ρ n)) ω ∂P from
      lintegral_congr fun ω ↦ (stieltjesLIntegral_eq_lintegral_stoppedMeasure hQ'i (ρ n) v ω).symm]
    exact lt_of_eq_of_lt hdual' hRfin
  change ∫⁻ ω, E ω ∂P < ∞
  rw [lintegral_congr_ae hE]
  exact lintegral_half_lt_top_of_lintegral_lt_top hTmeas hTfin

/-- The integral of [kallenberg2021], Theorem 20.2, and the integral of Theorem 20.13 agree up to
indistinguishability on their common domain. -/
theorem indistinguishable_l2MartingaleIntegral_localMartingaleIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M V J I : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hV : IsPredictableL2Integrand 𝓕 P M V) (hJ : IsL2MartingaleIntegral 𝓕 P M V J)
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) : Indistinguishable P J I := by
  have hVLM : IsPredictableMartingaleIntegrand 𝓕 P M V :=
    isPredictableMartingaleIntegrand_of_isPredictableL2Integrand h𝓕 hM hV
  obtain ⟨Q, hQ, τ, hτ, hfin⟩ := hVLM.exists_localizing
  obtain ⟨hMloc, hMcad, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
  obtain ⟨-, R, hRc, hRiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hR : IsPredictableCovariation 𝓕 P M M R := (hRiff R).2 (.refl P _)
  have hRi : IsIncreasingProcess 𝓕 R := hRc.isIncreasingProcess
  let U : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ cutoff n (V t ω)
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * U n t ω + (-1) * V t ω
  have hUlb (n : ℕ) : IsLocallyBoundedPredictable 𝓕 P (U n) :=
    isLocallyBoundedPredictable_cutoff hV.isPredictableProcess n
  choose K hK using fun n ↦ exists_isL2MartingaleIntegral h𝓕 hM
    (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM (hUlb n))
  have hKpred (n : ℕ) : IsPredictableIntegral 𝓕 P M (U n) (K n) :=
    ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 (hUlb n)).1
      M (K n) hM).2 (hK n)
  have hKlocal (n : ℕ) : IsLocalMartingaleIntegral 𝓕 P M (U n) (K n) :=
    isLocalMartingaleIntegral_of_isPredictableIntegral h𝓕 hMloc (hKpred n)
  have hD_L2 (n : ℕ) : IsL2MartingaleIntegral 𝓕 P M (D n)
      (fun t ω ↦ 1 * K n t ω + (-1) * J t ω) :=
    (isL2MartingaleIntegral_linear h𝓕 (hK n) hJ hJ 1 (-1)).1
  have hD_local (n : ℕ) : IsLocalMartingaleIntegral 𝓕 P M (D n)
      (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) :=
    (isLocalMartingaleIntegral_linear h𝓕 (hKlocal n) hI hI 1 (-1)).1
  have hD_bound (n : ℕ) (s : ℝ≥0) (ω : Ω) : |D n s ω| ≤ |V s ω| := by
    simpa only [D, U, one_mul, neg_one_mul, ← sub_eq_add_neg] using (abs_sub_comm (cutoff n (V s ω)) (V s ω)).trans_le (abs_sub_cutoff_le_abs n (V s ω))
  have hD_lim (s : ℝ≥0) (ω : Ω) : ∀ᶠ n in atTop, D n s ω = 0 := by
    filter_upwards [eventually_cutoff_eq (V s ω)] with n hn
    simp [D, U, hn]
  have hD_pred (n : ℕ) : IsPredictableProcess 𝓕 P (D n) :=
    (hD_L2 n).integrand.isPredictableProcess
  have hEnergyR (t : ℝ≥0) : TendstoInMeasure P
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖D n s ω‖ₑ ^ 2) R t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae (fun n ↦ aemeasurable_increasingIntegral_pow
      hRi.adapted hRi.mono hRi.isRightContinuous (hD_pred n) 2 t) ?_
    filter_upwards [ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hR,
      ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hD_pred n)] with ω hfin hmeas
    simp only [increasingIntegral]
    rw [← lintegral_zero (μ := (pathMeasure fun s ↦ R s ω).restrict (Set.Ioc 0 t))]
    refine tendsto_lintegral_of_dominated_convergence' (fun s ↦ ‖V s ω‖ₑ ^ 2)
      (fun n ↦ ((hmeas n).enorm.pow_const 2).aemeasurable)
      (fun n ↦ .of_forall fun s ↦ pow_le_pow_left' ?_ 2) (hfin t).ne (.of_forall fun s ↦ ?_)
    · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hD_bound n s ω)
    · refine tendsto_const_nhds.congr' ((hD_lim s ω).mono fun n hn ↦ ?_)
      simp [hn]
  have hL2lim (t : ℝ≥0) (ht : 0 < t) : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ 1 * K n s ω + (-1) * J s ω) t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (M := fun _ ↦ M) (Q := fun _ ↦ R)
      hD_L2 (fun _ ↦ hR) (hEnergyR t)
  obtain ⟨c, hc⟩ := exists_lintegral_totalSup_stoppedProcess_localMartingaleIntegral_le
  have hLocalEnergy (k : ℕ) : Tendsto
      (fun n ↦ c * ∫⁻ ω, energy (D n) Q (τ k) ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_energy h𝓕 (W := D) hQ hV.isPredictableProcess hD_pred
      (hτ.isStoppingTime k) (hfin k) hD_bound hD_lim
    have h2 := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h2
  have hLocalTotal (k : ℕ) : TendstoInMeasure P
      (fun n ↦ totalSup (stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) (τ k)))
      atTop (fun _ ↦ 0) := by
    have hExpBound (n : ℕ) := hc Ω m P 𝓕 h𝓕 M (D n)
      (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) Q (τ k) (hD_local n) hQ (hτ.isStoppingTime k)
    have hExpLim : Tendsto
        (fun n ↦ ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) (τ k)) ω ∂P)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLocalEnergy k)
        (fun _ ↦ zero_le) hExpBound
    refine tendstoInMeasure_zero_of_lintegral (fun n ↦ ?_) hExpLim
    have hstopAd : StronglyAdapted 𝓕
        (stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) (τ k)) :=
      stronglyAdapted_stoppedProcess_of_rc h𝓕 (hD_local n).isLocalMartingale.stronglyAdapted
        ((hD_local n).isCadlag.mono fun ω h ↦ h.isRightContinuous) (hτ.isStoppingTime k)
    have hstoprc : ∀ᵐ ω ∂P, IsRightContinuous
        (fun t ↦ stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) (τ k) t ω) :=
      (hD_local n).isCadlag.mono fun ω h ↦ isRightContinuous_stoppedProcess h.isRightContinuous (τ k)
    exact aemeasurable_totalSup _
      (fun t ↦ ((hstopAd t).mono (𝓕.le t)).measurable.aemeasurable) hstoprc
  have hL2Stop (k l : ℕ) : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ stoppedProcess (K n) (τ k) s ω - stoppedProcess J (τ k) s ω)
        (l : ℝ≥0)) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ ?_)
      (hL2lim ((l : ℝ≥0) + 1) (by positivity))
    have hfun : (fun s ω ↦ stoppedProcess (K n) (τ k) s ω - stoppedProcess J (τ k) s ω) =
        stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * J t ω) (τ k) := by
      funext s ω
      simp only [stoppedProcess]
      ring
    rw [hfun]
    exact (runningSup_stoppedProcess_le _ _ _ _).trans
      ((monotone_runningSup_and_iSup_eq _ _).1 (le_add_of_nonneg_right zero_le_one))
  have hLocalStop (k l : ℕ) : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ stoppedProcess (K n) (τ k) s ω - stoppedProcess I (τ k) s ω)
        (l : ℝ≥0)) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ ?_) (hLocalTotal k)
    have hfun : (fun s ω ↦ stoppedProcess (K n) (τ k) s ω - stoppedProcess I (τ k) s ω) =
        stoppedProcess (fun t ω ↦ 1 * K n t ω + (-1) * I t ω) (τ k) := by
      funext s ω
      simp only [stoppedProcess]
      ring
    rw [hfun]
    exact runningSup_le_totalSup _ _ _
  have hInd (k : ℕ) : Indistinguishable P (stoppedProcess J (τ k)) (stoppedProcess I (τ k)) :=
    indistinguishable_of_runningSup_tendsto (hL2Stop k) (hLocalStop k)
  filter_upwards [ae_all_iff.2 hInd, hτ.tendsto_top] with ω hω htop t
  obtain ⟨k, hk⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hkt : (t : WithTop ℝ≥0) ≤ τ k ω := le_of_lt hk
  simpa only [stoppedProcess_eq_of_le hkt] using hω k t

/-- On a local `L²`-martingale, the integral relations of [kallenberg2021], Theorems 20.2 and
20.13, are equivalent for every integrand of class `L²(M)`. -/
theorem isLocalMartingaleIntegral_iff_isL2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hV : IsPredictableL2Integrand 𝓕 P M V) :
    IsPredictableMartingaleIntegrand 𝓕 P M V ∧
      ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsL2MartingaleIntegral 𝓕 P M V I := by
  refine ⟨isPredictableMartingaleIntegrand_of_isPredictableL2Integrand h𝓕 hM hV, fun I ↦ ?_⟩
  obtain ⟨J, hJ⟩ := exists_isL2MartingaleIntegral h𝓕 hM hV
  obtain ⟨hMloc, hMcad, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
  obtain ⟨K, hKlocal⟩ := exists_isLocalMartingaleIntegral h𝓕 hMloc hMcad
    (isPredictableMartingaleIntegrand_of_isPredictableL2Integrand h𝓕 hM hV)
  constructor
  · intro hI
    have hJI : Indistinguishable P J I :=
      indistinguishable_l2MartingaleIntegral_localMartingaleIntegral h𝓕 hM hV hJ hI
    exact IsL2MartingaleIntegral.congr h𝓕 hJ (.refl P M) (.refl P V) hJI
  · intro hI
    have hIK : Indistinguishable P I K :=
      indistinguishable_l2MartingaleIntegral_localMartingaleIntegral h𝓕 hM hV hI hKlocal
    exact IsLocalMartingaleIntegral.congr_integral h𝓕 hKlocal hIK.symm

/-- For a regular local martingale and a locally bounded predictable integrand, the integrals of
[kallenberg2021], Theorems 20.4 and 20.13, have the same versions. -/
theorem isLocalMartingaleIntegral_iff_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsPredictableIntegral 𝓕 P M V I := by
  intro I
  constructor
  · intro hI
    have hMsemi : IsSemimartingale 𝓕 P M :=
      (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad
    obtain ⟨I', hI'⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hMsemi hV).1
    have hI'local : IsLocalMartingaleIntegral 𝓕 P M V I' :=
      isLocalMartingaleIntegral_of_isPredictableIntegral h𝓕 hM hI'
    have hII' : Indistinguishable P I I' := isLocalMartingaleIntegral_unique h𝓕 hI hI'local
    exact IsPredictableIntegral.congr h𝓕 hI' (.refl P M) hV.isPredictableProcess
      (.of_forall fun _ _ _ ↦ rfl) hII'.symm
  · exact fun hI ↦ isLocalMartingaleIntegral_of_isPredictableIntegral h𝓕 hM hI

/-- Agreement of the integral of [kallenberg2021], Theorem 20.13, with those of Theorems 20.2 and
20.4 on their respective domains. -/
theorem isLocalMartingaleIntegral_iff_isL2MartingaleIntegral_and_iff_isPredictableIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} :
    (IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V → IsPredictableMartingaleIntegrand 𝓕 P M V ∧
      ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsL2MartingaleIntegral 𝓕 P M V I) ∧
      (IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsLocallyBoundedPredictable 𝓕 P V →
        ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsPredictableIntegral 𝓕 P M V I) := by
  exact ⟨fun hM hV ↦ isLocalMartingaleIntegral_iff_isL2MartingaleIntegral h𝓕 hM hV,
    fun hM hcad hV ↦ isLocalMartingaleIntegral_iff_isPredictableIntegral h𝓕 hM hcad hV⟩

end MartingaleIntegral

end Kallenberg.Internal.Semimartingales
