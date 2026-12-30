/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures

/-! # Auxiliary results ([kallenberg2021], 10.24 (iii))

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.Discounted

section SingletonMass

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] [Bornology S]

/-- For a predictable marked random measure `η` and a bounded measurable mark set `B`, the mass
`η ω ({t} × B)` is the jump at `t` of the mass process `markProcess η B`. -/
lemma markProcess_singleton_eq_ofReal_pathJump {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : MeasureTheory.IsMarkedRandomMeasure η)
    (hη_pred : MeasureTheory.IsPredictableMeasure 𝓕 η)
    {B : Set S} (hB : MeasurableSet B) (hBbd : Bornology.IsBounded B) (t : ℝ≥0) (ω : Ω) :
    η ω ({t} ×ˢ B) = ENNReal.ofReal (pathJump (fun s => markProcess η B s ω) t) := by
  let ξB : Ω → Measure ℝ≥0 := fun ω =>
    ((η ω).restrict (Set.univ ×ˢ B)).map Prod.fst
  have hξB_meas : Measurable ξB := by
    have hrest : Measurable fun ω => (η ω).restrict (Set.univ ×ˢ B) := by
      apply Measure.measurable_of_measurable_coe
      intro C hC
      simp_rw [Measure.restrict_apply hC]
      exact (Measure.measurable_coe (hC.inter (MeasurableSet.univ.prod hB))).comp hη_marked.measurable
    exact (Measure.measurable_map Prod.fst measurable_fst).comp hrest
  have hξB_zero : ∀ ω, ξB ω {0} = 0 := by
    intro ω
    have h0 : ξB ω {0} = η ω ({0} ×ˢ B) := by
      unfold ξB
      rw [Measure.map_apply measurable_fst (measurableSet_singleton 0),
        Measure.restrict_apply (measurable_fst (measurableSet_singleton 0))]
      have hset : Prod.fst ⁻¹' ({0} : Set ℝ≥0) ∩ (Set.univ ×ˢ B) = ({0} ×ˢ B : Set (ℝ≥0 × S)) := by
        ext p
        simp
      rw [hset]
    rw [h0]
    exact measure_mono_null (fun p hp => by simpa using hp.1) (hη_marked.measure_zero ω)
  have hξB_bounded : ∀ ω, (ξB ω).IsBoundedlyFinite := by
    intro ω
    refine ⟨fun C hC => ?_⟩
    obtain ⟨T, hCT⟩ := exists_Icc_subset_of_isBounded hC
    have hle : ξB ω C ≤ ξB ω (Set.Icc 0 T) := measure_mono hCT
    have hIcc : ξB ω (Set.Icc 0 T) = η ω (Set.Icc 0 T ×ˢ B) := by
      unfold ξB
      rw [Measure.map_apply measurable_fst measurableSet_Icc,
        Measure.restrict_apply (measurable_fst measurableSet_Icc)]
      have hset : Prod.fst ⁻¹' (Set.Icc (0 : ℝ≥0) T) ∩ (Set.univ ×ˢ B) =
          Set.Icc 0 T ×ˢ B := by
        ext p
        simp
      rw [hset]
    have hfin : ξB ω (Set.Icc 0 T) < ∞ := by
      rw [hIcc]
      exact (hη_marked.isBoundedlyFinite ω).measure_lt_top_of_isBounded
        ((Metric.isBounded_Icc (0 : ℝ≥0) T).prod hBbd)
    exact lt_of_le_of_lt hle hfin
  have hξB : MeasureTheory.IsTimeRandomMeasure ξB := ⟨hξB_meas, hξB_zero, hξB_bounded⟩
  have hmass : massProcess ξB = markProcess η B := by
    funext s ω'
    unfold massProcess markProcess
    congr 1
    unfold ξB
    rw [Measure.map_apply measurable_fst measurableSet_Ioc,
      Measure.restrict_apply (measurable_fst measurableSet_Ioc)]
    have hset : Prod.fst ⁻¹' (Set.Ioc 0 s : Set ℝ≥0) ∩ (Set.univ ×ˢ B) =
        Set.Ioc 0 s ×ˢ B := by
      ext p
      simp
    rw [hset]
  have hmark_adapted : MeasureTheory.IsAdaptedMeasure 𝓕 η :=
    fun B hB hBbd => (hη_pred B hB hBbd).stronglyAdapted.adapted
  have hmark_inc : MeasureTheory.IsIncreasingProcess 𝓕 (markProcess η B) :=
    Kallenberg.Internal.Compensator.isIncreasingProcess_markProcess (𝓕 := 𝓕) hη_marked hmark_adapted hB hBbd
  have hadapt_mass : Adapted 𝓕 (massProcess ξB) := by
    rw [hmass]
    exact hmark_inc.adapted
  have hpath : pathMeasure (fun s => markProcess η B s ω) = ξB ω := by
    have h := (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess.2
      ξB hξB hadapt_mass).2 ω
    simpa [hmass] using h
  have hsing := (Kallenberg.Internal.Compensator.pathMeasure_spec (hmark_inc.mono ω)
    (hmark_inc.isRightContinuous ω)).2.1 t
  rw [hpath] at hsing
  rw [← hsing]
  unfold ξB
  rw [Measure.map_apply measurable_fst (measurableSet_singleton t),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton t))]
  have hset : Prod.fst ⁻¹' ({t} : Set ℝ≥0) ∩ (Set.univ ×ˢ B) = ({t} ×ˢ B : Set (ℝ≥0 × S)) := by
    ext p
    simp
  rw [hset]

end SingletonMass

section PredictableJumps

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] [Bornology S]

/-- For a predictable marked random measure and a bounded measurable mark set, the jump process of
the mass process is predictable. -/
lemma measurable_pathJump_markProcess {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : MeasureTheory.IsMarkedRandomMeasure η)
    (hη_pred : MeasureTheory.IsPredictableMeasure 𝓕 η)
    {B : Set S} (hB : MeasurableSet B) (hBbd : Bornology.IsBounded B) :
    Measurable[𝓕.predictable]
      (Function.uncurry fun t ω => pathJump (fun s => markProcess η B s ω) t) := by
  have hpred : MeasureTheory.IsStronglyPredictable 𝓕 (markProcess η B) := hη_pred B hB hBbd
  have hadapt : MeasureTheory.IsAdaptedMeasure 𝓕 η :=
    fun B hB hBbd => (hη_pred B hB hBbd).stronglyAdapted.adapted
  have hA : MeasureTheory.IsIncreasingProcess 𝓕 (markProcess η B) :=
    Kallenberg.Internal.Compensator.isIncreasingProcess_markProcess (𝓕 := 𝓕) hη_marked hadapt hB hBbd
  have hcad : ∀ ω, IsCadlag fun t => markProcess η B t ω := by
    intro ω
    exact ⟨hA.isRightContinuous ω, fun t => ⟨_, (hA.mono ω).tendsto_nhdsLT t⟩⟩
  have hleft := measurable_leftLim_of_isStronglyPredictable (𝓕 := 𝓕) hpred hcad
  have hAmeas : Measurable[𝓕.predictable] (Function.uncurry (markProcess η B)) := hpred.measurable
  have hsub := hAmeas.sub hleft
  convert hsub using 1
  funext p
  rcases p with ⟨t, ω⟩
  rfl

/-- The set of times at which the time marginal of `η` has mass at least `1`. -/
private noncomputable def badTimeSet (η : Ω → Measure (ℝ≥0 × S)) : Set (ℝ≥0 × Ω) :=
  {p | 1 ≤ (η p.2).fst {p.1}}

/-- The set `badTimeSet η` is predictable. -/
private lemma measurableSet_badTimeSet [LocalizedSpace S] {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : MeasureTheory.IsMarkedRandomMeasure η)
    (hη_pred : MeasureTheory.IsPredictableMeasure 𝓕 η) :
    MeasurableSet[𝓕.predictable] (badTimeSet η) := by
  let g : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun n p =>
    η p.2 ({p.1} ×ˢ LocalizedSpace.seq S n)
  have hg : ∀ n, Measurable[𝓕.predictable] (g n) := by
    intro n
    let B := LocalizedSpace.seq S n
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hBbd : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
    have hJ := measurable_pathJump_markProcess (𝓕 := 𝓕) hη_marked hη_pred hB hBbd
    have hEq : g n = fun p : ℝ≥0 × Ω =>
        ENNReal.ofReal (pathJump (fun s => markProcess η B s p.2) p.1) := by
      funext p
      exact markProcess_singleton_eq_ofReal_pathJump (𝓕 := 𝓕) hη_marked hη_pred hB hBbd p.1 p.2
    rw [hEq]
    exact ENNReal.continuous_ofReal.measurable.comp hJ
  have hfun : (fun p : ℝ≥0 × Ω => (η p.2).fst {p.1}) = fun p => ⨆ n, g n p := by
    funext p
    simp only [g]
    rw [Measure.fst_apply (measurableSet_singleton p.1)]
    have hpre : Prod.fst ⁻¹' ({p.1} : Set ℝ≥0) = ({p.1} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
      ext q
      simp
    rw [hpre]
    have hmono : Monotone fun n => ({p.1} ×ˢ LocalizedSpace.seq S n : Set (ℝ≥0 × S)) :=
      fun m n hmn => Set.prod_mono subset_rfl (LocalizedSpace.monotone_seq hmn)
    have hunion : (⋃ n, ({p.1} ×ˢ LocalizedSpace.seq S n : Set (ℝ≥0 × S))) =
        ({p.1} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hq1, _⟩
        exact ⟨hq1, trivial⟩
      · rintro ⟨hq1, _⟩
        have hq : q.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
          rw [LocalizedSpace.iUnion_seq]
          exact Set.mem_univ q.2
        rcases Set.mem_iUnion.mp hq with ⟨n, hn⟩
        exact ⟨n, hq1, hn⟩
    rw [← hunion]
    exact hmono.measure_iUnion
  have hmeas_fun : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => (η p.2).fst {p.1} := by
    rw [hfun]
    exact Measurable.iSup hg
  have hEqSet : badTimeSet η = (fun p : ℝ≥0 × Ω => (η p.2).fst {p.1}) ⁻¹' Set.Ici (1 : ℝ≥0∞) := rfl
  rw [hEqSet]
  exact hmeas_fun measurableSet_Ici

end PredictableJumps

section Main

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The kernel associated with a marked random measure. -/
private noncomputable def markedKernel (η : Ω → Measure (ℝ≥0 × S))
    (hη : MeasureTheory.IsMarkedRandomMeasure η) : Kernel Ω (ℝ≥0 × S) :=
  ((Kallenberg.Internal.Compensator.isMarkedRandomMeasure_iff_kernel η).mp hη).1.choose

private lemma markedKernel_apply (η : Ω → Measure (ℝ≥0 × S))
    (hη : MeasureTheory.IsMarkedRandomMeasure η) (ω : Ω) :
    markedKernel η hη ω = η ω :=
  ((Kallenberg.Internal.Compensator.isMarkedRandomMeasure_iff_kernel η).mp hη).1.choose_spec ω

private lemma markedKernel_isSFinite (η : Ω → Measure (ℝ≥0 × S))
    (hη : MeasureTheory.IsMarkedRandomMeasure η) :
    IsSFiniteKernel (markedKernel η hη) :=
  ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite (markedKernel η hη)
    fun ω => by
      rw [markedKernel_apply η hη ω]
      exact hη.isBoundedlyFinite ω

/-- The predictable weight `1_D`, where `D` is the set of times with time-marginal mass at least
one. -/
private noncomputable def badWeight (η : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) (_ : S) : ℝ≥0∞ :=
  (badTimeSet η).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) (t, ω)

/-- `badWeight η` is predictable on marks. -/
private lemma isPredictableOnMarks_badWeight {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : MeasureTheory.IsMarkedRandomMeasure η)
    (hη_pred : MeasureTheory.IsPredictableMeasure 𝓕 η) :
    MeasureTheory.IsPredictableOnMarks 𝓕 (badWeight η) := by
  unfold MeasureTheory.IsPredictableOnMarks
  have hD : MeasurableSet[𝓕.predictable] (badTimeSet η) :=
    measurableSet_badTimeSet (𝓕 := 𝓕) hη_marked hη_pred
  have hind : Measurable[𝓕.predictable]
      ((badTimeSet η).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hD
  have hcomp : Measurable[𝓕.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × S =>
        ((badTimeSet η).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞))) p.1) :=
    hind.comp measurable_fst
  convert hcomp using 1
  funext p
  rcases p with ⟨⟨t, ω⟩, s⟩
  rfl

omit [Bornology S] [LocalizedSpace S] in
/-- Membership in `badTimeSet η` implies mass at least one of the time marginal at that point. -/
private lemma one_le_fst_of_mem_badTimeSet {η : Ω → Measure (ℝ≥0 × S)} {t : ℝ≥0} {ω : Ω}
    (h : (t, ω) ∈ badTimeSet η) : 1 ≤ (η ω).fst {t} := h

omit [Bornology S] [LocalizedSpace S] in
/-- The mass at a single time is at most the marked integral of `badWeight η`. -/
private lemma fst_singleton_le_markedLIntegral_badWeight
    {η : Ω → Measure (ℝ≥0 × S)} {t : ℝ≥0} {ω : Ω}
    (h : (t, ω) ∈ badTimeSet η) :
    (η ω).fst {t} ≤ markedLIntegral (badWeight η) η ω := by
  let S_t : Set (ℝ≥0 × S) := {p | p.1 = t}
  have hSt_meas : MeasurableSet S_t := measurable_fst (measurableSet_singleton t)
  have hle : ∫⁻ p, S_t.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω ≤
      ∫⁻ p, badWeight η p.1 ω p.2 ∂η ω := by
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ S_t
    · have hpt : p.1 = t := hp
      have hmem : (p.1, ω) ∈ badTimeSet η := by simpa [hpt] using h
      rw [Set.indicator_of_mem hp]
      have hval : badWeight η p.1 ω p.2 = 1 := by
        rw [badWeight, Set.indicator_of_mem hmem]
      simp [hval]
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  have hleft : ∫⁻ p, S_t.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω = (η ω).fst {t} := by
    calc ∫⁻ p, S_t.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω
        = η ω S_t := lintegral_indicator_one (μ := η ω) hSt_meas
      _ = (η ω).fst {t} := by
          rw [Measure.fst_apply (measurableSet_singleton t)]
          rfl
  calc (η ω).fst {t} = ∫⁻ p, S_t.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω := hleft.symm
    _ ≤ ∫⁻ p, badWeight η p.1 ω p.2 ∂η ω := hle
    _ = markedLIntegral (badWeight η) η ω := rfl

omit [Bornology S] [LocalizedSpace S] in
/-- At a time in `badTimeSet η`, the marked integral of `badWeight η` is at least one. -/
private lemma one_le_markedLIntegral_badWeight
    {η : Ω → Measure (ℝ≥0 × S)} {t : ℝ≥0} {ω : Ω}
    (h : (t, ω) ∈ badTimeSet η) :
    (1 : ℝ≥0∞) ≤ markedLIntegral (badWeight η) η ω :=
  (one_le_fst_of_mem_badTimeSet h).trans (fst_singleton_le_markedLIntegral_badWeight h)

omit [Bornology S] [LocalizedSpace S] in
/-- Two distinct times in `badTimeSet η` force the marked integral of `badWeight η` to be at least
two. -/
private lemma two_le_markedLIntegral_badWeight
    {η : Ω → Measure (ℝ≥0 × S)} {t₁ t₂ : ℝ≥0} {ω : Ω}
    (hne : t₁ ≠ t₂) (h₁ : (t₁, ω) ∈ badTimeSet η) (h₂ : (t₂, ω) ∈ badTimeSet η) :
    (2 : ℝ≥0∞) ≤ markedLIntegral (badWeight η) η ω := by
  let S₁ : Set (ℝ≥0 × S) := {p | p.1 = t₁}
  let S₂ : Set (ℝ≥0 × S) := {p | p.1 = t₂}
  have hS₁_meas : MeasurableSet S₁ := measurable_fst (measurableSet_singleton t₁)
  have hS₂_meas : MeasurableSet S₂ := measurable_fst (measurableSet_singleton t₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hne (hp1.symm.trans hp2)
  let U : Set (ℝ≥0 × S) := S₁ ∪ S₂
  have hU_meas : MeasurableSet U := hS₁_meas.union hS₂_meas
  have hle : ∫⁻ p, U.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω ≤
      ∫⁻ p, badWeight η p.1 ω p.2 ∂η ω := by
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ U
    · have hmem : (p.1, ω) ∈ badTimeSet η := by
        rcases hp with hp1 | hp2
        · have hpt : p.1 = t₁ := hp1
          simpa [hpt] using h₁
        · have hpt : p.1 = t₂ := hp2
          simpa [hpt] using h₂
      rw [Set.indicator_of_mem hp]
      have hval : badWeight η p.1 ω p.2 = 1 := by
        rw [badWeight, Set.indicator_of_mem hmem]
      simp [hval]
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  have hUint : ∫⁻ p, U.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω =
      (η ω).fst {t₁} + (η ω).fst {t₂} := by
    have hU1 : ∫⁻ p, U.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω = η ω U :=
      lintegral_indicator_one (μ := η ω) hU_meas
    rw [hU1, measure_union hdisj hS₂_meas]
    have h1eq : η ω S₁ = (η ω).fst {t₁} := by
      rw [Measure.fst_apply (measurableSet_singleton t₁)]
      rfl
    have h2eq : η ω S₂ = (η ω).fst {t₂} := by
      rw [Measure.fst_apply (measurableSet_singleton t₂)]
      rfl
    rw [h1eq, h2eq]
  have h2 : (2 : ℝ≥0∞) ≤ (η ω).fst {t₁} + (η ω).fst {t₂} := by
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ (η ω).fst {t₁} + (η ω).fst {t₂} :=
        add_le_add (one_le_fst_of_mem_badTimeSet h₁) (one_le_fst_of_mem_badTimeSet h₂)
  calc (2 : ℝ≥0∞) ≤ (η ω).fst {t₁} + (η ω).fst {t₂} := h2
    _ = ∫⁻ p, U.indicator (1 : ℝ≥0 × S → ℝ≥0∞) p ∂η ω := hUint.symm
    _ ≤ ∫⁻ p, badWeight η p.1 ω p.2 ∂η ω := hle
    _ = markedLIntegral (badWeight η) η ω := rfl

omit [Bornology S] [LocalizedSpace S] in
/-- Measurability of `badWeight η` with a fixed sample point, for the ambient product σ-field. -/
private lemma measurable_badWeight_fixed {η : Ω → Measure (ℝ≥0 × S)}
    (hD : MeasurableSet (badTimeSet η)) (ω : Ω) :
    Measurable fun p : ℝ≥0 × S => badWeight η p.1 ω p.2 := by
  have hpre : MeasurableSet {p : ℝ≥0 × S | (p.1, ω) ∈ badTimeSet η} :=
    hD.preimage (measurable_fst.prodMk measurable_const)
  have hind : Measurable (({p : ℝ≥0 × S | (p.1, ω) ∈ badTimeSet η}).indicator
      (fun _ : ℝ≥0 × S => (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hpre
  have heq : (fun p : ℝ≥0 × S => badWeight η p.1 ω p.2) =
      ({p : ℝ≥0 × S | (p.1, ω) ∈ badTimeSet η}).indicator (fun _ : ℝ≥0 × S => (1 : ℝ≥0∞)) := by
    funext p
    rw [badWeight]
    by_cases hp : (p.1, ω) ∈ badTimeSet η
    · have hp' : p ∈ {p : ℝ≥0 × S | (p.1, ω) ∈ badTimeSet η} := hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · have hp' : p ∉ {p : ℝ≥0 × S | (p.1, ω) ∈ badTimeSet η} := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [heq]
  exact hind

omit [Bornology S] [LocalizedSpace S] in
open Classical in
/-- The marked integral of `badWeight η` against a single point measure. -/
private lemma markedLIntegral_singlePointMeasure_badWeight
    (η : Ω → Measure (ℝ≥0 × S)) {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hD : MeasurableSet (badTimeSet η)) (ω : Ω) :
    markedLIntegral (badWeight η) (singlePointMeasure τ χ) ω =
      if τ ω < ⊤ ∧ ((τ ω).untopD 0, ω) ∈ badTimeSet η then 1 else 0 := by
  classical
  unfold markedLIntegral
  have hmeas := measurable_badWeight_fixed (η := η) hD ω
  by_cases htop : τ ω = ⊤
  · simp [singlePointMeasure, htop]
  · have hfin : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [singlePointMeasure]
    simp only [htop, ite_false]
    rw [lintegral_dirac' ((τ ω).untopD 0, χ ω) hmeas, badWeight]
    by_cases hmem : ((τ ω).untopD 0, ω) ∈ badTimeSet η
    · rw [Set.indicator_of_mem hmem]
      simp [hfin, hmem]
    · rw [Set.indicator_of_notMem hmem]
      simp [hfin, hmem]

/-- The marked integral of `badWeight η` against `η` is measurable as a function of `ω`. -/
private lemma measurable_markedLIntegral_badWeight {η : Ω → Measure (ℝ≥0 × S)}
    (hη_marked : MeasureTheory.IsMarkedRandomMeasure η)
    (hη_pred : MeasureTheory.IsPredictableMeasure 𝓕 η) :
    Measurable fun ω => markedLIntegral (badWeight η) η ω := by
  let W : Ω → (ℝ≥0 × S) → ℝ≥0∞ := fun ω p => badWeight η p.1 ω p.2
  have hDpred : MeasurableSet[𝓕.predictable] (badTimeSet η) :=
    measurableSet_badTimeSet (𝓕 := 𝓕) hη_marked hη_pred
  have hD : MeasurableSet (badTimeSet η) :=
    Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕 (badTimeSet η) hDpred
  have hWmeas : Measurable (Function.uncurry W) := by
    let f : Ω × (ℝ≥0 × S) → ℝ≥0 × Ω := fun q => (q.2.1, q.1)
    have hf : Measurable f :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have hind : Measurable ((f ⁻¹' badTimeSet η).indicator
        (fun _ : Ω × (ℝ≥0 × S) => (1 : ℝ≥0∞))) :=
      Measurable.indicator measurable_const (hD.preimage hf)
    have heq : Function.uncurry W =
        (f ⁻¹' badTimeSet η).indicator (fun _ : Ω × (ℝ≥0 × S) => (1 : ℝ≥0∞)) := by
      funext q
      rcases q with ⟨ω, t, s⟩
      simp only [Function.uncurry_apply_pair, W, badWeight]
      by_cases hmem : (t, ω) ∈ badTimeSet η
      · have hp : (ω, (t, s)) ∈ f ⁻¹' badTimeSet η := hmem
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
      · have hp : (ω, (t, s)) ∉ f ⁻¹' badTimeSet η := hmem
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hmem]
    rw [heq]
    exact hind
  let κ := markedKernel η hη_marked
  let c10AtomsKernelSFinite : IsSFiniteKernel κ := markedKernel_isSFinite η hη_marked
  have hFmeas : Measurable fun ω => ∫⁻ p, W ω p ∂κ ω :=
    hWmeas.lintegral_kernel_prod_right
  convert hFmeas using 1
  funext ω
  simp only [W, markedLIntegral]
  rw [markedKernel_apply η hη_marked ω]

end Main

/-- [kallenberg2021], Theorem 10.24 (iii): almost surely, for all `t`, the jump
`Δη̄_t = η ({t} × S)` is `< 1` if `t < τ`, and `≤ 1` if `t = τ`. -/
theorem ae_measure_singleton_lt_one
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t < τ ω → (η ω).fst {t} < 1) ∧ (τ ω = t → (η ω).fst {t} ≤ 1) := by
  classical
  have hη_marked := hη.isMarkedRandomMeasure
  have hη_pred : IsPredictableMeasure 𝓕 η := isPredictableMeasure_of_isCompensatorMeasure (P :=
      P) hη
  have hξ_marked : IsMarkedRandomMeasure (singlePointMeasure τ χ) := hη.source
  have hξ_adapt : IsAdaptedMeasure 𝓕 (singlePointMeasure τ χ) :=
    isAdaptedMeasure_of_isCompensatorMeasure (P := P) hη
  have hξ_loc : IsLocallyIntegrableMeasure 𝓕 P (singlePointMeasure τ χ) :=
    isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
  have hV : IsPredictableOnMarks 𝓕 (badWeight η) :=
    isPredictableOnMarks_badWeight (𝓕 := 𝓕) hη_marked hη_pred
  have hcomp_lin := (Kallenberg.isCompensatorMeasure_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
    (ξ := singlePointMeasure τ χ) (η := η) h𝓕 hξ_marked hξ_adapt hξ_loc hη_marked hη_pred).mp hη
    (badWeight η) hV
  let F : Ω → ℝ≥0∞ := fun ω => markedLIntegral (badWeight η) η ω
  let G : Ω → ℝ≥0∞ := fun ω => markedLIntegral (badWeight η) (singlePointMeasure τ χ) ω
  have hDamb : MeasurableSet (badTimeSet η) :=
    Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕 (badTimeSet η)
      (measurableSet_badTimeSet (𝓕 := 𝓕) hη_marked hη_pred)
  have hFmeas : Measurable F :=
    measurable_markedLIntegral_badWeight (𝓕 := 𝓕) hη_marked hη_pred
  have hGformula : ∀ ω, G ω =
      if τ ω < ⊤ ∧ ((τ ω).untopD 0, ω) ∈ badTimeSet η then 1 else 0 :=
    fun ω => markedLIntegral_singlePointMeasure_badWeight η hDamb ω
  have hGle : ∀ ω, G ω ≤ 1 := by
    intro ω
    rw [hGformula ω]
    split_ifs <;> simp
  have hGfin : ∫⁻ ω, G ω ∂P ≠ ∞ := by
    have hle : ∫⁻ ω, G ω ∂P ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hGle
    have h1 : ∫⁻ ω, (1 : ℝ≥0∞) ∂P = 1 := by simp
    rw [h1] at hle
    exact ne_of_lt (lt_of_le_of_lt hle (by simp))
  have hGF : ∀ ω, G ω ≤ F ω := by
    intro ω
    rw [hGformula ω]
    by_cases hcond : τ ω < ⊤ ∧ ((τ ω).untopD 0, ω) ∈ badTimeSet η
    · rw [ite_eq_left hcond]
      exact one_le_markedLIntegral_badWeight (η := η) hcond.2
    · rw [ite_eq_right hcond]
      exact bot_le
  have hFG_ae : ∀ᵐ ω ∂P, G ω = F ω := by
    have heq : ∫⁻ ω, G ω ∂P = ∫⁻ ω, F ω ∂P := by
      simpa only [F, G] using hcomp_lin
    exact (lintegral_eq_iff_ae_eq_of_ae_le (μ := P) (f := G) (g := F)
      hGfin hFmeas.aemeasurable (Filter.Eventually.of_forall hGF)).mp heq
  filter_upwards [hFG_ae] with ω hFG
  have hF_eq_G : F ω = G ω := hFG.symm
  have hDle : ∀ t : ℝ≥0, (t, ω) ∈ badTimeSet η → τ ω = (t : WithTop ℝ≥0) := by
    intro t ht
    have hFge1 : (1 : ℝ≥0∞) ≤ F ω := one_le_markedLIntegral_badWeight ht
    have hGge1 : (1 : ℝ≥0∞) ≤ G ω := by rwa [hF_eq_G] at hFge1
    have hG1 : G ω = 1 := le_antisymm (hGle ω) hGge1
    rw [hGformula ω] at hG1
    by_cases hcond : τ ω < ⊤ ∧ ((τ ω).untopD 0, ω) ∈ badTimeSet η
    · have hτfin := hcond.1
      have hmemτ := hcond.2
      have h_atmost : ∀ s₁ s₂ : ℝ≥0, (s₁, ω) ∈ badTimeSet η → (s₂, ω) ∈ badTimeSet η → s₁ = s₂ := by
        intro s₁ s₂ h₁ h₂
        by_contra hne
        have h2le : (2 : ℝ≥0∞) ≤ F ω := two_le_markedLIntegral_badWeight hne h₁ h₂
        have h2leG : (2 : ℝ≥0∞) ≤ G ω := by rwa [hF_eq_G] at h2le
        have h21 : (2 : ℝ≥0∞) ≤ 1 := h2leG.trans (hGle ω)
        exact absurd h21 (by norm_num)
      have hteq : t = (τ ω).untopD 0 := h_atmost t _ ht hmemτ
      cases hτ : τ ω with
      | top => exact absurd hτ (ne_of_lt hτfin)
      | coe s =>
        have hs : (τ ω).untopD 0 = s := by rw [hτ, WithTop.untopD_coe]
        have hts : t = s := hteq.trans hs
        exact congrArg (fun r : ℝ≥0 => (r : WithTop ℝ≥0)) hts.symm
    · rw [ite_eq_right hcond] at hG1
      exact absurd hG1 (by norm_num)
  intro t
  constructor
  · intro hlt
    by_contra hnot
    have hmem : (t, ω) ∈ badTimeSet η := not_lt.mp hnot
    have hτeq := hDle t hmem
    rw [hτeq] at hlt
    exact (lt_irrefl _) hlt
  · intro _
    by_cases hmem : (t, ω) ∈ badTimeSet η
    · have hFge1 : (1 : ℝ≥0∞) ≤ F ω := one_le_markedLIntegral_badWeight hmem
      have hGge1 : (1 : ℝ≥0∞) ≤ G ω := by rwa [hF_eq_G] at hFge1
      have hG1 : G ω = 1 := le_antisymm (hGle ω) hGge1
      have hF1 : F ω = 1 := by rw [hF_eq_G, hG1]
      have hale : (η ω).fst {t} ≤ F ω := fst_singleton_le_markedLIntegral_badWeight hmem
      simpa [hF1] using hale
    · have hlt : (η ω).fst {t} < 1 := by
        by_contra hnot
        exact hmem (not_lt.mp hnot)
      exact le_of_lt hlt

end Internal.Discounted
end Kallenberg
