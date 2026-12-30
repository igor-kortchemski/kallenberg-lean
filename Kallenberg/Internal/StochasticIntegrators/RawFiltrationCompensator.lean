/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorIncreasingProcesses
public import Kallenberg.Internal.PointProcesses.CompensatorFromIncrements
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The compensator identity for a raw filtration

If `η` is the compensator of the random measure `ξ` on the half-line, then `E ∫ V dξ = E ∫ V dη` for
each predictable process `V ≥ 0`. The filtration is not assumed to be right-continuous or complete.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

section LocalizedMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- A product random measure restricted to the region up to a stopping time, with time first. -/
private noncomputable def localizedTimeMeasure (P : Measure Ω) (κ : Kernel Ω ℝ≥0)
    (ρ : Ω → WithTop ℝ≥0) : Measure (ℝ≥0 × Ω) :=
  ((P.compProd κ).restrict {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1}).map Prod.swap

/-- The localized measure of `B` is the mean of the mass that the random measure gives to the times
`t ≤ ρ` with `(t, ω) ∈ B`. -/
private lemma localizedTimeMeasure_apply (κ : Kernel Ω ℝ≥0) [IsSFiniteKernel κ]
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {B : Set (ℝ≥0 × Ω)} (hB : MeasurableSet B) :
    localizedTimeMeasure P κ ρ B =
      ∫⁻ ω, κ ω {t : ℝ≥0 | (t, ω) ∈ B ∧ (t : WithTop ℝ≥0) ≤ ρ ω} ∂P := by
  unfold localizedTimeMeasure
  rw [Measure.map_apply measurable_swap hB, Measure.restrict_apply (measurable_swap hB),
    Measure.compProd_apply ((measurable_swap hB).inter (measurableSet_le_stoppingTime hρ))]
  exact lintegral_congr fun ω => rfl

open Classical in
/-- Integral formula for a stopped interval and an event. -/
private lemma localizedTimeMeasure_Ioc_prod {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet F) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioc s t ×ˢ F) =
      ∫⁻ ω, if ω ∈ F then ENNReal.ofReal
        (stoppedProcess (massProcess ξ) ρ t ω - stoppedProcess (massProcess ξ) ρ s ω) else 0 ∂P := by
  have : IsSFiniteKernel (⟨ξ, hξ.measurable⟩ : Kernel Ω ℝ≥0) :=
    Kernel.isSFiniteKernel_of_isBoundedlyFinite _ hξ.isBoundedlyFinite
  rw [localizedTimeMeasure_apply (𝓕 := 𝓕) ⟨ξ, hξ.measurable⟩ hρ (measurableSet_Ioc.prod hF)]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ F
  · rw [ite_eq_left hω]
    have hset : {u : ℝ≥0 | (u, ω) ∈ Set.Ioc s t ×ˢ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} =
        Set.Ioc (min (s : WithTop ℝ≥0) (ρ ω)).untopA
          (min (t : WithTop ℝ≥0) (ρ ω)).untopA := by
      simpa [hω] using sep_Ioc_le_eq_Ioc_untopA (ρ := ρ ω) (s := s) (t := t)
    rw [hset]
    have hrt : min (s : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
      min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
    have hnt : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
    have hr : (min (s : WithTop ℝ≥0) (ρ ω)).untopA ≤
        (min (t : WithTop ℝ≥0) (ρ ω)).untopA := WithTop.untopA_mono hnt hrt
    change ξ ω (Set.Ioc (min (s : WithTop ℝ≥0) (ρ ω)).untopA
      (min (t : WithTop ℝ≥0) (ρ ω)).untopA) = ENNReal.ofReal
        (massProcess ξ (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω -
          massProcess ξ (min (s : WithTop ℝ≥0) (ρ ω)).untopA ω)
    rw [Kallenberg.Internal.PointProcesses.massProcess_sub_eq hξ hr ω]
    exact (ENNReal.ofReal_toReal
      ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc _ _)).ne).symm
  · rw [ite_eq_right hω]
    have hset : {u : ℝ≥0 | (u, ω) ∈ Set.Ioc s t ×ˢ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} = ∅ := by
      ext u
      simp [hω]
    rw [hset, measure_empty]

open Classical in
/-- Equality of stopped-interval integrals gives equality on predictable rectangle generators. -/
private lemma localizedTimeMeasure_Ioc_prod_eq {ξ η : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hη : IsTimeRandomMeasure η)
    (hN : IsIncreasingProcess 𝓕 (massProcess ξ)) (hA : IsIncreasingProcess 𝓕 (massProcess η))
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F)
    (hNt : Integrable (stoppedProcess (massProcess ξ) ρ t) P)
    (hNs : Integrable (stoppedProcess (massProcess ξ) ρ s) P)
    (hAt : Integrable (stoppedProcess (massProcess η) ρ t) P)
    (hAs : Integrable (stoppedProcess (massProcess η) ρ s) P)
    (hInt : ∫ ω in F, (stoppedProcess (massProcess ξ) ρ t ω -
        stoppedProcess (massProcess ξ) ρ s ω) ∂P =
      ∫ ω in F, (stoppedProcess (massProcess η) ρ t ω -
        stoppedProcess (massProcess η) ρ s ω) ∂P) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioc s t ×ˢ F) =
      localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.Ioc s t ×ˢ F) := by
  have hFm : MeasurableSet F := (𝓕.le s) F hF
  rw [localizedTimeMeasure_Ioc_prod hξ hρ hst hFm,
    localizedTimeMeasure_Ioc_prod hη hρ hst hFm]
  let fN : Ω → ℝ := F.indicator fun ω => stoppedProcess (massProcess ξ) ρ t ω -
    stoppedProcess (massProcess ξ) ρ s ω
  let fA : Ω → ℝ := F.indicator fun ω => stoppedProcess (massProcess η) ρ t ω -
    stoppedProcess (massProcess η) ρ s ω
  have hIN : Integrable fN P := (hNt.sub hNs).indicator hFm
  have hIA : Integrable fA P := (hAt.sub hAs).indicator hFm
  have hNN : 0 ≤ᵐ[P] fN := Filter.Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ F
    · simp only [fN, Set.indicator_of_mem hω]
      exact sub_nonneg.mpr (stoppedProcess_mono hN ρ hst ω)
    · simp only [fN, Set.indicator_of_notMem hω, Pi.zero_apply]
      exact le_rfl
  have hAN : 0 ≤ᵐ[P] fA := Filter.Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ F
    · simp only [fA, Set.indicator_of_mem hω]
      exact sub_nonneg.mpr (stoppedProcess_mono hA ρ hst ω)
    · simp only [fA, Set.indicator_of_notMem hω, Pi.zero_apply]
      exact le_rfl
  have hreal : ∫ ω, fN ω ∂P = ∫ ω, fA ω ∂P := by
    dsimp [fN, fA]
    rw [integral_indicator hFm, integral_indicator hFm]
    exact hInt
  have haN : (fun ω => if ω ∈ F then ENNReal.ofReal
      (stoppedProcess (massProcess ξ) ρ t ω - stoppedProcess (massProcess ξ) ρ s ω) else 0) =
      fun ω => ENNReal.ofReal (fN ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · simp only [ite_eq_left hω, fN, Set.indicator_of_mem hω]
    · simp only [ite_eq_right hω, fN, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
  have haA : (fun ω => if ω ∈ F then ENNReal.ofReal
      (stoppedProcess (massProcess η) ρ t ω - stoppedProcess (massProcess η) ρ s ω) else 0) =
      fun ω => ENNReal.ofReal (fA ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · simp only [ite_eq_left hω, fA, Set.indicator_of_mem hω]
    · simp only [ite_eq_right hω, fA, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
  rw [haN, haA, ← ofReal_integral_eq_lintegral_ofReal hIN hNN,
    ← ofReal_integral_eq_lintegral_ofReal hIA hAN, hreal]

omit [IsProbabilityMeasure P] in
/-- Equality on time rays follows from equality on bounded intervals. -/
private lemma localizedTimeMeasure_Ioi_prod_eq {ξ η : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hη : IsTimeRandomMeasure η)
    {ρ : Ω → WithTop ℝ≥0} (s : ℝ≥0) (F : Set Ω)
    (hIoc : ∀ t : ℝ≥0, s ≤ t →
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioc s t ×ˢ F) =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.Ioc s t ×ˢ F)) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioi s ×ˢ F) =
      localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.Ioi s ×ˢ F) := by
  let f : ℕ → Set (ℝ≥0 × Ω) := fun n => Set.Ioc s (s + (n : ℝ≥0)) ×ˢ F
  have hmono : Monotone f := by
    intro m n hmn
    refine Set.prod_mono (Set.Ioc_subset_Ioc_right ?_) (Set.Subset.refl F)
    have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hmn
    simpa [add_comm] using add_le_add_left hmn' s
  have hiUnion : ⋃ n, f n = Set.Ioi s ×ˢ F := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc, f]
    constructor
    · rintro ⟨n, ⟨hs, -⟩, hω⟩
      exact ⟨hs, hω⟩
    · rintro ⟨hs, hω⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (p.1 : ℝ≥0)
      exact ⟨n, ⟨hs, hn.trans (le_add_of_nonneg_left (by positivity))⟩, hω⟩
  rw [← hiUnion, hmono.measure_iUnion, hmono.measure_iUnion]
  congr 1
  funext n
  exact hIoc (s + (n : ℝ≥0)) (le_add_of_nonneg_right (by positivity))

/-- A localized time random measure gives zero mass to the time-zero hyperplane. -/
private lemma localizedTimeMeasure_zero_time {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {F : Set Ω} (hF : MeasurableSet F) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ ({0} ×ˢ F) = 0 := by
  have : IsSFiniteKernel (⟨ξ, hξ.measurable⟩ : Kernel Ω ℝ≥0) :=
    Kernel.isSFiniteKernel_of_isBoundedlyFinite _ hξ.isBoundedlyFinite
  rw [localizedTimeMeasure_apply (𝓕 := 𝓕) ⟨ξ, hξ.measurable⟩ hρ
    ((measurableSet_singleton (0 : ℝ≥0)).prod hF)]
  have hzero : (fun ω => (⟨ξ, hξ.measurable⟩ : Kernel Ω ℝ≥0) ω
      {t : ℝ≥0 | (t, ω) ∈ ({0} ×ˢ F) ∧ (t : WithTop ℝ≥0) ≤ ρ ω}) = fun _ => 0 := by
    funext ω
    apply measure_mono_null _ (hξ.measure_zero ω)
    intro t ht
    simpa using ht.1.1
  rw [hzero, lintegral_zero]

/-- Equality on positive-time rays and absence of time-zero mass give equality on zero-time
generators. -/
private lemma localizedTimeMeasure_univ_prod_eq {ξ η : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hη : IsTimeRandomMeasure η)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {F : Set Ω} (hF : MeasurableSet[𝓕 0] F)
    (hIoi : localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioi 0 ×ˢ F) =
      localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.Ioi 0 ×ˢ F)) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.univ ×ˢ F) =
      localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.univ ×ˢ F) := by
  have hFm : MeasurableSet F := (𝓕.le 0) F hF
  have hset : (Set.univ : Set ℝ≥0) ×ˢ F =
      (Set.Ioi (0 : ℝ≥0) ×ˢ F) ∪ (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := by
    ext p
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_Ioi,
      Set.mem_singleton_iff]
    constructor
    · intro hω
      rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ p.1) with ht | ht
      · exact Or.inr ⟨ht.symm, hω⟩
      · exact Or.inl ⟨ht, hω⟩
    · rintro (⟨-, hω⟩ | ⟨-, hω⟩) <;> exact hω
  have hdisj : Disjoint (Set.Ioi (0 : ℝ≥0) ×ˢ F) (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, -⟩ ⟨hp2, -⟩
    exact (ne_of_gt hp1) (by simpa using hp2)
  have hmeas0 : MeasurableSet (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) :=
    (measurableSet_singleton (0 : ℝ≥0)).prod hFm
  rw [hset, measure_union hdisj hmeas0, measure_union hdisj hmeas0, hIoi,
    localizedTimeMeasure_zero_time hξ hρ hFm, localizedTimeMeasure_zero_time hη hρ hFm]

omit [IsProbabilityMeasure P] in
/-- Equality on the standard generators extends to every predictable set. -/
private lemma localizedTimeMeasure_eq_on_predictable {ξ η : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hη : IsTimeRandomMeasure η) {ρ : Ω → WithTop ℝ≥0}
    (hfinξ : localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ Set.univ ≠ ⊤)
    (hfinη : localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ Set.univ ≠ ⊤)
    (hIoi : ∀ (s : ℝ≥0) (F : Set Ω), MeasurableSet[𝓕 s] F →
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.Ioi s ×ˢ F) =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.Ioi s ×ˢ F))
    (hzero : ∀ F : Set Ω, MeasurableSet[𝓕 0] F →
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ (Set.univ ×ˢ F) =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ (Set.univ ×ˢ F)) :
    ∀ B, MeasurableSet[𝓕.predictable] B →
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ B =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ B := by
  let S : Set (Set (ℝ≥0 × Ω)) :=
    {B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}
  have hle := Kallenberg.Internal.PointProcesses.predictable_le_prod (𝓕 := 𝓕)
  have huniv : localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ Set.univ =
      localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ Set.univ := by
    simpa only [Set.univ_prod_univ] using hzero Set.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter (C := fun B _ =>
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ B =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ B)
    (h_eq := predictable_eq_generateFrom_prod 𝓕)
    (h_inter := isPiSystem_predictable_rectangles 𝓕) ?_ ?_ ?_ ?_
  · simp
  · rintro B (⟨F, hF, rfl⟩ | ⟨s, F, hF, rfl⟩)
    · exact hzero F hF
    · exact hIoi s F hF
  · intro B hB hEq
    have hBm : MeasurableSet B := hle B hB
    have hfinξB : localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ B ≠ ⊤ :=
      ne_top_of_le_ne_top hfinξ (measure_mono (Set.subset_univ B))
    have hfinηB : localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ B ≠ ⊤ :=
      ne_top_of_le_ne_top hfinη (measure_mono (Set.subset_univ B))
    rw [measure_compl hBm hfinξB, measure_compl hBm hfinηB, hEq, huniv]
  · intro f hdisj hfm hEq
    rw [measure_iUnion hdisj (fun i => hle _ (hfm i)),
      measure_iUnion hdisj (fun i => hle _ (hfm i))]
    congr 1
    funext i
    exact hEq i

omit [IsProbabilityMeasure P] in
/-- Predictable nonnegative functions have the same integral against equal localized measures. -/
private lemma localizedTimeMeasure_lintegral_eq {ξ η : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hη : IsTimeRandomMeasure η) {ρ : Ω → WithTop ℝ≥0}
    (hpred : ∀ B, MeasurableSet[𝓕.predictable] B →
      localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ B =
        localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ B)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ p, Function.uncurry V p ∂localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ =
      ∫⁻ p, Function.uncurry V p ∂localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ := by
  let νξ := localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ
  let νη := localizedTimeMeasure P ⟨η, hη.measurable⟩ ρ
  have hle := Kallenberg.Internal.PointProcesses.predictable_le_prod (𝓕 := 𝓕)
  refine @Measurable.ennreal_induction (ℝ≥0 × Ω) 𝓕.predictable
    (fun f => ∫⁻ p, f p ∂νξ = ∫⁻ p, f p ∂νη) ?_ ?_ ?_ _ hV
  · intro c B hB
    have hBm : MeasurableSet B := hle B hB
    rw [lintegral_indicator_const (μ := νξ) hBm c, lintegral_indicator_const (μ := νη) hBm c,
      hpred B hB]
  · intro f g _ hf hg hIf hIg
    have hfm : Measurable f := hf.mono hle le_rfl
    calc
      ∫⁻ p, (f + g) p ∂νξ = (∫⁻ p, f p ∂νξ) + ∫⁻ p, g p ∂νξ := lintegral_add_left hfm g
      _ = (∫⁻ p, f p ∂νη) + ∫⁻ p, g p ∂νη := by rw [hIf, hIg]
      _ = ∫⁻ p, (f + g) p ∂νη := (lintegral_add_left hfm g).symm
  · intro f hf hm hIf
    have hfm : ∀ n, Measurable (f n) := fun n => (hf n).mono hle le_rfl
    rw [lintegral_iSup hfm hm, lintegral_iSup hfm hm]
    congr 1
    funext n
    exact hIf n

/-- Total mass of a measure localized by a time bounded by `n`. -/
private lemma localizedTimeMeasure_univ_eq {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {n : ℝ≥0} (hbdd : ∀ ω, ρ ω ≤ (n : WithTop ℝ≥0)) :
    localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ ρ Set.univ =
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess (massProcess ξ) ρ n ω) ∂P := by
  have : IsSFiniteKernel (⟨ξ, hξ.measurable⟩ : Kernel Ω ℝ≥0) :=
    Kernel.isSFiniteKernel_of_isBoundedlyFinite _ hξ.isBoundedlyFinite
  rw [localizedTimeMeasure_apply (𝓕 := 𝓕) ⟨ξ, hξ.measurable⟩ hρ MeasurableSet.univ]
  refine lintegral_congr fun ω => ?_
  change ξ ω {u : ℝ≥0 | (u, ω) ∈ (Set.univ : Set (ℝ≥0 × Ω)) ∧
    (u : WithTop ℝ≥0) ≤ ρ ω} = _
  have hset : {u : ℝ≥0 | (u, ω) ∈ (Set.univ : Set (ℝ≥0 × Ω)) ∧
      (u : WithTop ℝ≥0) ≤ ρ ω} = {0} ∪
      {u : ℝ≥0 | u ∈ Set.Ioc 0 n ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hu
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · exact Or.inr ⟨⟨pos_iff_ne_zero.mpr hu0,
          WithTop.coe_le_coe.mp (hu.trans (hbdd ω))⟩, hu⟩
    · rintro (rfl | ⟨⟨-, -⟩, hu⟩)
      · exact bot_le
      · exact hu
  rw [hset]
  have hdisj : Disjoint ({0} : Set ℝ≥0)
      {u : ℝ≥0 | u ∈ Set.Ioc 0 n ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
    rw [Set.disjoint_left]
    intro u hu hu'
    have : u = 0 := by simpa using hu
    subst u
    exact (lt_irrefl 0 hu'.1.1)
  have hmeas : MeasurableSet {u : ℝ≥0 | u ∈ Set.Ioc 0 n ∧
      (u : WithTop ℝ≥0) ≤ ρ ω} := by
    rw [sep_Ioc_le_eq_Ioc_untopA (ρ := ρ ω) (s := 0) (t := n)]
    exact measurableSet_Ioc
  rw [measure_union hdisj hmeas, hξ.measure_zero, zero_add,
    sep_Ioc_le_eq_Ioc_untopA (ρ := ρ ω) (s := 0) (t := n)]
  simpa [stoppedProcess] using
    (ofReal_massProcess (hξ.isBoundedlyFinite ω) (min (n : WithTop ℝ≥0) (ρ ω)).untopA).symm

/-- The localized integrals increase to the original iterated integral along a localizing sequence.
-/
private lemma tendsto_localizedTimeMeasure_lintegral {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : IsLocalizingSequence 𝓕 ρ P) {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    Tendsto (fun n => ∫⁻ q, Function.uncurry V q ∂localizedTimeMeasure P ⟨ξ, hξ.measurable⟩ (ρ n))
      atTop (𝓝 (∫⁻ ω, ∫⁻ t, V t ω ∂ξ ω ∂P)) := by
  classical
  have : IsSFiniteKernel (⟨ξ, hξ.measurable⟩ : Kernel Ω ℝ≥0) :=
    Kernel.isSFiniteKernel_of_isBoundedlyFinite _ hξ.isBoundedlyFinite
  let κ : Kernel Ω ℝ≥0 := ⟨ξ, hξ.measurable⟩
  let μ : Measure (Ω × ℝ≥0) := P.compProd κ
  let E : ℕ → Set (Ω × ℝ≥0) := fun n => {p | (p.2 : WithTop ℝ≥0) ≤ ρ n p.1}
  let f : Ω × ℝ≥0 → ℝ≥0∞ := fun p => Function.uncurry V (Prod.swap p)
  have hVprod : Measurable (Function.uncurry V) := hV.mono Kallenberg.Internal.PointProcesses.predictable_le_prod le_rfl
  have hf : Measurable f := by simpa [f, Function.comp_def] using hVprod.comp measurable_swap
  have hEmeas (n : ℕ) : MeasurableSet (E n) := measurableSet_le_stoppingTime (hρ.isStoppingTime n)
  let g : ℕ → Ω × ℝ≥0 → ℝ≥0∞ := fun n p => (E n).indicator f p
  have hgmeas (n : ℕ) : Measurable (g n) := hf.indicator (hEmeas n)
  have hae_good : ∀ᵐ ω ∂P, (Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := hρ.mono.and hρ.tendsto_top
  have hfail : P {ω | ¬ ((Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤))} = 0 := ae_iff.mp hae_good
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hfail
  let G : Set Ω := Nᶜ
  have hGgood : ∀ ω ∈ G, (Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := by
    intro ω hω
    by_contra hbad
    exact hω (hNsub hbad)
  have hNprod : μ (N ×ˢ Set.univ) = 0 := by
    change (P.compProd κ) (N ×ˢ Set.univ) = 0
    rw [Measure.compProd_apply_prod hNmeas MeasurableSet.univ]
    have hrest : P.restrict N = 0 := Measure.restrict_eq_zero.mpr hNzero
    rw [show (∫⁻ a in N, κ a Set.univ ∂P) = ∫⁻ a, κ a Set.univ ∂P.restrict N from rfl,
      hrest, lintegral_zero_measure]
  have hμ_ae : ∀ᵐ p ∂μ, p.1 ∈ G := by
    rw [ae_iff]
    have hset : {p : Ω × ℝ≥0 | ¬p.1 ∈ G} = N ×ˢ Set.univ := by ext p; simp [G]
    rw [hset]
    exact hNprod
  have hmono_ae : ∀ᵐ p ∂μ, Monotone fun n => g n p := by
    filter_upwards [hμ_ae] with p hp
    intro m n hmn
    have hsub : p ∈ E m → p ∈ E n := fun hm => le_trans hm ((hGgood p.1 hp).1 hmn)
    by_cases hm : p ∈ E m
    · simp only [g, Set.indicator_of_mem hm, Set.indicator_of_mem (hsub hm)]
      exact le_rfl
    · simp only [g, Set.indicator_of_notMem hm]
      exact zero_le
  have htend_ae : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
    filter_upwards [hμ_ae] with p hp
    have hev : ∀ᶠ n in atTop, p ∈ E n := by
      have hmem : Set.Ici (p.2 : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
        Filter.mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top p.2))
          (fun _ hy => Set.mem_Ici.mpr (le_of_lt hy))
      exact (hGgood p.1 hp).2.eventually hmem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [g, Set.indicator_of_mem hn]
  have hT := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hgmeas n).aemeasurable) hmono_ae htend_ae
  have hrep (n : ℕ) :
      ∫⁻ q, Function.uncurry V q ∂localizedTimeMeasure P κ (ρ n) = ∫⁻ p, g n p ∂μ := by
    unfold localizedTimeMeasure
    rw [lintegral_map hVprod measurable_swap]
    change (∫⁻ p in E n, f p ∂μ) = ∫⁻ p, g n p ∂μ
    exact (lintegral_indicator (hEmeas n) f).symm
  have hTloc : Tendsto (fun n => ∫⁻ q, Function.uncurry V q ∂localizedTimeMeasure P κ (ρ n))
      atTop (𝓝 (∫⁻ p, f p ∂μ)) := by simpa only [← hrep] using hT
  have hcomp : ∫⁻ p, f p ∂μ = ∫⁻ ω, ∫⁻ t, V t ω ∂ξ ω ∂P := by
    change ∫⁻ p, Function.uncurry V (Prod.swap p) ∂P.compProd κ = _
    rw [Measure.lintegral_compProd hf]
    rfl
  rw [hcomp] at hTloc
  exact hTloc

end LocalizedMeasures

section RawOptionalSampling

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Optional sampling for a local compensator on a raw filtration, at a stopping time bounded by
both localizing times. -/
private lemma stopped_compensator_integral_eq {N A : ℝ≥0 → Ω → ℝ}
    (hN : IsIncreasingProcess 𝓕 N) (hA : IsIncreasingProcess 𝓕 A)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hM : Martingale (stoppedProcess (fun t ω => N t ω - A t ω) σ) 𝓕 P)
    (hAint : HasIntegrableLimit P (stoppedProcess A τ))
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    Integrable (stoppedProcess N (fun ω => min (σ ω) (τ ω)) t) P ∧
      Integrable (stoppedProcess N (fun ω => min (σ ω) (τ ω)) s) P ∧
      Integrable (stoppedProcess A (fun ω => min (σ ω) (τ ω)) t) P ∧
      Integrable (stoppedProcess A (fun ω => min (σ ω) (τ ω)) s) P ∧
      (∫ ω in F, (stoppedProcess N (fun ω => min (σ ω) (τ ω)) t ω -
          stoppedProcess N (fun ω => min (σ ω) (τ ω)) s ω) ∂P =
        ∫ ω in F, (stoppedProcess A (fun ω => min (σ ω) (τ ω)) t ω -
          stoppedProcess A (fun ω => min (σ ω) (τ ω)) s ω) ∂P) := by
  let M : ℝ≥0 → Ω → ℝ := fun u ω => N u ω - A u ω
  let ρ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (τ ω)
  change Martingale (stoppedProcess M σ) 𝓕 P at hM
  let τt : Ω → WithTop ℝ≥0 := fun ω => min (τ ω) (t : WithTop ℝ≥0)
  let τs : Ω → WithTop ℝ≥0 := fun ω => min (s : WithTop ℝ≥0) (τt ω)
  have hρ : IsStoppingTime 𝓕 ρ := hσ.min hτ
  have hτt : IsStoppingTime 𝓕 τt := hτ.min_const t
  have hτs : IsStoppingTime 𝓕 τs := (isStoppingTime_const 𝓕 s).min hτt
  have hτt_top (ω : Ω) : τt ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hτs_top (ω : Ω) : τs ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hMrc (ω : Ω) : IsRightContinuous fun u => stoppedProcess M σ u ω := by
    have hpath : IsRightContinuous fun u => M u ω :=
      (hN.isRightContinuous ω).sub (hA.isRightContinuous ω)
    exact Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess hpath σ
  have hval_t (ω : Ω) : stoppedValue (stoppedProcess M σ) τt ω = stoppedProcess M ρ t ω := by
    rw [stoppedValue_stoppedProcess_apply (hτt_top ω)]
    simp only [stoppedValue, stoppedProcess]
    have htime : min (τt ω) (σ ω) = min (t : WithTop ℝ≥0) (ρ ω) := by
      simp only [τt, ρ]
      ac_rfl
    rw [htime]
  have hval_s (ω : Ω) : stoppedValue (stoppedProcess M σ) τs ω = stoppedProcess M ρ s ω := by
    rw [stoppedValue_stoppedProcess_apply (hτs_top ω)]
    simp only [stoppedValue, stoppedProcess]
    have htime : min (τs ω) (σ ω) = min (s : WithTop ℝ≥0) (ρ ω) := by
      calc
        min (τs ω) (σ ω) = min (min (s : WithTop ℝ≥0) (t : WithTop ℝ≥0))
            (min (σ ω) (τ ω)) := by simp only [τs, τt]; ac_rfl
        _ = min (s : WithTop ℝ≥0) (ρ ω) := by
          rw [min_eq_left (WithTop.coe_le_coe.mpr hst)]
    rw [htime]
  have hval_neg_t (ω : Ω) : stoppedValue (-(stoppedProcess M σ)) τt ω =
      -stoppedProcess M ρ t ω := by
    rw [stoppedValue_neg]
    change -(stoppedValue (stoppedProcess M σ) τt ω) = _
    rw [hval_t]
  have hval_neg_s (ω : Ω) : stoppedValue (-(stoppedProcess M σ)) τs ω =
      -stoppedProcess M ρ s ω := by
    rw [stoppedValue_neg]
    change -(stoppedValue (stoppedProcess M σ) τs ω) = _
    rw [hval_s]
  have hF' : MeasurableSet[(isStoppingTime_const 𝓕 s).ambientSpace] F := by
    have heq := (ambientSpace_const 𝓕 s).2
    rw [heq]
    exact hF
  have hsample := Kallenberg.Internal.Martingale.submartingale_setIntegral_min_le
    hM.submartingale (Filter.Eventually.of_forall hMrc) (isStoppingTime_const 𝓕 s) hτt
    (fun ω => min_le_right _ _)
  have hsampleNeg := Kallenberg.Internal.Martingale.submartingale_setIntegral_min_le
    hM.neg.submartingale (Filter.Eventually.of_forall fun ω => (hMrc ω).neg)
    (isStoppingTime_const 𝓕 s) hτt (fun ω => min_le_right _ _)
  have hpos : (∫ ω in F, stoppedProcess M ρ s ω ∂P) ≤
      ∫ ω in F, stoppedProcess M ρ t ω ∂P := by
    simpa only [τs, hval_s, hval_t] using hsample.2.2 F hF'
  have hneg : (∫ ω in F, -stoppedProcess M ρ s ω ∂P) ≤
      ∫ ω in F, -stoppedProcess M ρ t ω ∂P := by
    simpa only [τs, hval_neg_s, hval_neg_t] using hsampleNeg.2.2 F hF'
  have hMset : (∫ ω in F, stoppedProcess M ρ t ω ∂P) =
      ∫ ω in F, stoppedProcess M ρ s ω ∂P := by
    rw [integral_neg, integral_neg] at hneg
    linarith
  have hMt : Integrable (stoppedProcess M ρ t) P :=
    hsample.1.congr (Filter.Eventually.of_forall hval_t)
  have hMs : Integrable (stoppedProcess M ρ s) P :=
    hsample.2.1.congr (Filter.Eventually.of_forall hval_s)
  have hAintρ : HasIntegrableLimit P (stoppedProcess A ρ) :=
    hasIntegrableLimit_stoppedProcess_of_le hA (fun ω => min_le_right _ _) hAint
  have hAt : Integrable (stoppedProcess A ρ t) P := integrable_stoppedProcess hA hρ hAintρ t
  have hAs : Integrable (stoppedProcess A ρ s) P := integrable_stoppedProcess hA hρ hAintρ s
  have hNM (u : ℝ≥0) : stoppedProcess N ρ u = fun ω =>
      stoppedProcess A ρ u ω + stoppedProcess M ρ u ω := by
    funext ω
    simp only [stoppedProcess, M]
    ring
  have hNt : Integrable (stoppedProcess N ρ t) P := by
    rw [hNM t]
    exact hAt.add hMt
  have hNs : Integrable (stoppedProcess N ρ s) P := by
    rw [hNM s]
    exact hAs.add hMs
  refine ⟨hNt, hNs, hAt, hAs, ?_⟩
  rw [integral_sub hNt.integrableOn hNs.integrableOn,
    integral_sub hAt.integrableOn hAs.integrableOn]
  have hdecomp (u : ℝ≥0) (hAu : Integrable (stoppedProcess A ρ u) P)
      (hMu : Integrable (stoppedProcess M ρ u) P) :
      (∫ ω in F, stoppedProcess N ρ u ω ∂P) =
        (∫ ω in F, stoppedProcess A ρ u ω ∂P) + ∫ ω in F, stoppedProcess M ρ u ω ∂P := by
    rw [hNM u, integral_add hAu.integrableOn hMu.integrableOn]
  rw [hdecomp t hAt hMt, hdecomp s hAs hMs]
  dsimp only [M] at hMset ⊢
  linarith

end RawOptionalSampling

section CompensatorIdentity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Step for [kallenberg2021], Corollary 15.19: a predictable process `V ≥ 0` has the same mean
integral with respect to a random measure on the half-line and to its compensator. The filtration is
arbitrary. -/
theorem lintegral_lintegral_eq_of_isTimeCompensator [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {ξ η : Ω → Measure ℝ≥0} (h : IsTimeCompensator 𝓕 P ξ η)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ ω, ∫⁻ t, V t ω ∂ξ ω ∂P = ∫⁻ ω, ∫⁻ t, V t ω ∂η ω ∂P := by
  classical
  let N : ℝ≥0 → Ω → ℝ := massProcess ξ
  let A : ℝ≥0 → Ω → ℝ := massProcess η
  let M : ℝ≥0 → Ω → ℝ := fun t ω => N t ω - A t ω
  have hA : IsIncreasingProcess 𝓕 A := h.isCompensator.isIncreasingProcess
  have hNadapt : Adapted 𝓕 N := adapted_massProcess_of_isTimeCompensator h
  have hN : IsIncreasingProcess 𝓕 N :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ h.source hNadapt).1
  have hMzero (ω : Ω) : M 0 ω = 0 := by simp [M, hN.zero ω, hA.zero ω]
  obtain ⟨σ, hσloc, hσmart⟩ := h.isCompensator.isLocalMartingale.exists_localizing
  obtain ⟨τ, hτloc, hτint⟩ := h.isCompensator.hasLocallyIntegrableLimit
  let natTime : ℕ → Ω → WithTop ℝ≥0 := fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0)
  have hnatLoc : IsLocalizingSequence 𝓕 natTime P := by
    simpa [natTime] using Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P
  let τ' : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τ n ω) (natTime n ω)
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (σ n ω) (τ' n ω)
  have hτ'loc : IsLocalizingSequence 𝓕 τ' P := hτloc.min hnatLoc
  have hρloc : IsLocalizingSequence 𝓕 ρ P := hσloc.min hτ'loc
  have hMmart (n : ℕ) : Martingale (stoppedProcess M (σ n)) 𝓕 P := by
    have hm := hσmart n
    change Martingale (fun t ω => stoppedProcess M (σ n) t ω - M 0 ω) 𝓕 P at hm
    have hEq : (fun t ω => stoppedProcess M (σ n) t ω - M 0 ω) = stoppedProcess M (σ n) := by
      funext t ω
      rw [hMzero ω, sub_zero]
    rwa [hEq] at hm
  have hτ'int (n : ℕ) : HasIntegrableLimit P (stoppedProcess A (τ' n)) :=
    hasIntegrableLimit_stoppedProcess_of_le hA (fun ω => min_le_left _ _) (hτint n)
  have hdata (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :=
    stopped_compensator_integral_eq hN hA (hσloc.isStoppingTime n) (hτ'loc.isStoppingTime n)
      (hMmart n) (hτ'int n) hst hF
  have hρbdd (n : ℕ) (ω : Ω) : ρ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hfinξ (n : ℕ) : localizedTimeMeasure P ⟨ξ, h.source.measurable⟩ (ρ n) Set.univ ≠ ⊤ := by
    rw [localizedTimeMeasure_univ_eq h.source (hρloc.isStoppingTime n) (hρbdd n)]
    have hNt := (hdata n (show (0 : ℝ≥0) ≤ (n : ℝ≥0) by positivity)
      (F := Set.univ) MeasurableSet.univ).1
    have hnn : 0 ≤ᵐ[P] stoppedProcess N (ρ n) (n : ℝ≥0) :=
      Filter.Eventually.of_forall fun ω => stoppedProcess_nonneg hN (ρ n) (n : ℝ≥0) ω
    exact (lintegral_ofReal_ne_top_iff_integrable hNt.aestronglyMeasurable hnn).mpr hNt
  have hfinη (n : ℕ) : localizedTimeMeasure P ⟨η, h.isTimeRandomMeasure.measurable⟩ (ρ n)
      Set.univ ≠ ⊤ := by
    rw [localizedTimeMeasure_univ_eq h.isTimeRandomMeasure (hρloc.isStoppingTime n) (hρbdd n)]
    have hAt := (hdata n (show (0 : ℝ≥0) ≤ (n : ℝ≥0) by positivity)
      (F := Set.univ) MeasurableSet.univ).2.2.1
    have hnn : 0 ≤ᵐ[P] stoppedProcess A (ρ n) (n : ℝ≥0) :=
      Filter.Eventually.of_forall fun ω => stoppedProcess_nonneg hA (ρ n) (n : ℝ≥0) ω
    exact (lintegral_ofReal_ne_top_iff_integrable hAt.aestronglyMeasurable hnn).mpr hAt
  have hIoi (n : ℕ) (s : ℝ≥0) (F : Set Ω) (hF : MeasurableSet[𝓕 s] F) :
      localizedTimeMeasure P ⟨ξ, h.source.measurable⟩ (ρ n) (Set.Ioi s ×ˢ F) =
        localizedTimeMeasure P ⟨η, h.isTimeRandomMeasure.measurable⟩ (ρ n) (Set.Ioi s ×ˢ F) := by
    refine localizedTimeMeasure_Ioi_prod_eq h.source h.isTimeRandomMeasure s F fun t hst => ?_
    obtain ⟨hNt, hNs, hAt, hAs, hInt⟩ := hdata n hst hF
    exact localizedTimeMeasure_Ioc_prod_eq h.source h.isTimeRandomMeasure hN hA
      (hρloc.isStoppingTime n) hst hF hNt hNs hAt hAs hInt
  have hzero (n : ℕ) (F : Set Ω) (hF : MeasurableSet[𝓕 0] F) :
      localizedTimeMeasure P ⟨ξ, h.source.measurable⟩ (ρ n) (Set.univ ×ˢ F) =
        localizedTimeMeasure P ⟨η, h.isTimeRandomMeasure.measurable⟩ (ρ n) (Set.univ ×ˢ F) :=
    localizedTimeMeasure_univ_prod_eq h.source h.isTimeRandomMeasure (hρloc.isStoppingTime n)
      hF (hIoi n 0 F hF)
  have hpred (n : ℕ) := localizedTimeMeasure_eq_on_predictable h.source h.isTimeRandomMeasure
    (hfinξ n) (hfinη n) (hIoi n) (hzero n)
  have hloc (n : ℕ) := localizedTimeMeasure_lintegral_eq h.source h.isTimeRandomMeasure
    (hpred n) hV
  have hTξ := tendsto_localizedTimeMeasure_lintegral h.source hρloc hV
  have hTη := tendsto_localizedTimeMeasure_lintegral h.isTimeRandomMeasure hρloc hV
  have hseq : (fun n : ℕ => ∫⁻ q, Function.uncurry V q
      ∂localizedTimeMeasure P ⟨ξ, h.source.measurable⟩ (ρ n)) = fun n : ℕ =>
      ∫⁻ q, Function.uncurry V q ∂localizedTimeMeasure P ⟨η, h.isTimeRandomMeasure.measurable⟩ (ρ n) := by
    funext n
    exact hloc n
  have hTξ' : Tendsto (fun n : ℕ => ∫⁻ q, Function.uncurry V q
      ∂localizedTimeMeasure P ⟨η, h.isTimeRandomMeasure.measurable⟩ (ρ n)) atTop
      (𝓝 (∫⁻ ω, ∫⁻ t, V t ω ∂ξ ω ∂P)) := by
    simpa only [← hseq] using hTξ
  exact tendsto_nhds_unique hTξ' hTη

end CompensatorIdentity

end Kallenberg.Internal.StochasticIntegrators
