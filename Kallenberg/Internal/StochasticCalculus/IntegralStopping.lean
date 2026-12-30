/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition

/-! # Auxiliary results ([kallenberg2021], 18.15: stopping a stochastic integral)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section StoppedPaths

/-- Two measures without mass at `0` that agree on all intervals `(0, t]` are equal. -/
private lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs ↦ hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The path measure of a nondecreasing continuous path stopped at a `WithTop` time is the path
measure restricted to the times up to that time. -/
private lemma pathMeasure_stoppedPath {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (τ : WithTop ℝ≥0) :
    pathMeasure (fun s ↦ a (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathMeasure a).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 ↦ a (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = a := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 ↦ a (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s ↦ a (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun]
      have hmono : Monotone (fun s : ℝ≥0 ↦ a (min s c)) :=
        fun s t hst ↦ ha (min_le_min_right c hst)
      have hcont : Continuous (fun s : ℝ≥0 ↦ a (min s c)) :=
        hac.comp (continuous_id.min continuous_const)
      have hval (t : ℝ≥0) :
          pathMeasure (fun s : ℝ≥0 ↦ a (min s c)) (Set.Ioc 0 t) =
            (pathMeasure a).restrict (Set.Iic c) (Set.Ioc 0 t) := by
        rw [(Kallenberg.pathMeasure_spec hmono hcont.isRightContinuous).1 0 t,
          Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic,
          (Kallenberg.pathMeasure_spec ha hac.isRightContinuous).1 0 (min t c)]
        simp
      have hzero : (pathMeasure a).restrict (Set.Iic c) {0} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
        have hsing : ({0} : Set ℝ≥0) ∩ Set.Iic c = {0} := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iic]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, zero_le⟩
        rw [hsing]
        exact pathMeasure_singleton_zero ha hac.isRightContinuous
      have hfin : ∀ t : ℝ≥0, (pathMeasure (fun s : ℝ≥0 ↦ a (min s c))) (Set.Ioc 0 t) ≠ ∞ := by
        intro t
        rw [hval t, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
        exact (pathMeasure_lt_top ha hac.isRightContinuous (min t c)).ne
      exact measure_ext_Ioc_zero (pathMeasure_singleton_zero hmono hcont.isRightContinuous) hzero hfin hval

/-- The variation measure of a right-continuous path of locally finite variation stopped at a
`WithTop` time is the variation measure restricted to the times up to that time. -/
private lemma pathVariationMeasure_stoppedPath {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (τ : WithTop ℝ≥0) :
    pathVariationMeasure (fun s ↦ x (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathVariationMeasure x).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = x := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s ↦ x (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun, pathVariationMeasure_stop hx hrc c]

/-- The integral of a nonnegative function over `(0, t]` for a restricted measure is at most the
unrestricted integral. -/
private lemma lintegral_restrict_le (μ : Measure ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) (S : Set ℝ≥0) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, f s ∂(μ.restrict S) ≤ ∫⁻ s in Set.Ioc 0 t, f s ∂μ := by
  rw [Measure.restrict_restrict (μ := μ) (t := S) (s := Set.Ioc 0 t) measurableSet_Ioc]
  exact lintegral_mono_set Set.inter_subset_left

/-- Integrability up to a stopped time for the path measure of a nondecreasing continuous path
follows from integrability up to every deterministic time. -/
private lemma lintegral_stoppedPath_le {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (f : ℝ≥0 → ℝ≥0∞) (τ : WithTop ℝ≥0) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, f s ∂pathMeasure (fun r ↦ a (min (r : WithTop ℝ≥0) τ).untopA) ≤
      ∫⁻ s in Set.Ioc 0 t, f s ∂pathMeasure a := by
  rw [pathMeasure_stoppedPath ha hac τ]
  exact lintegral_restrict_le _ _ _ _

/-- Integrability up to a stopped time for the variation measure of a right-continuous path of
locally finite variation follows from integrability up to every deterministic time. -/
private lemma lintegral_pathVariationMeasure_stoppedPath_le {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (f : ℝ≥0 → ℝ≥0∞)
    (τ : WithTop ℝ≥0) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, f s ∂pathVariationMeasure (fun r ↦ x (min (r : WithTop ℝ≥0) τ).untopA) ≤
      ∫⁻ s in Set.Ioc 0 t, f s ∂pathVariationMeasure x := by
  rw [pathVariationMeasure_stoppedPath hx hrc τ]
  exact lintegral_restrict_le _ _ _ _

end StoppedPaths

section StoppedIntegrands

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The integrands of `L(M)` do not change when a continuous local martingale `M` is stopped at an
optional time. -/
private lemma isMartingaleIntegrand_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsMartingaleIntegrand 𝓕 P M V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsMartingaleIntegrand 𝓕 P (stoppedProcess M τ) V := by
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQτ : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2
  have hind : Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ))
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    isCovariation_unique h𝓕 hMτ hMτ (isCovariation_covariation h𝓕 hMτ hMτ).1 hQτ
  have hpm := (pathMeasure_congr_of_indistinguishable hind).1
  refine ⟨hV.isStronglyProgressive, ?_⟩
  filter_upwards [hV.lt_top, hQ.continuous, hQ.zero, (isCovariation_self_monotone h𝓕 hM).1 _ hQ,
    hpm] with ω hfin hcont hzero hmono hpmω
  intro t
  have hcontω : Continuous fun s ↦ covariation 𝓕 P M M s ω := hcont
  have h1 : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)) t ω =
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2
        ∂pathMeasure (fun s ↦ covariation 𝓕 P M M (min (s : WithTop ℝ≥0) (τ ω)).untopA ω) := by
    simp only [increasingIntegral]
    rw [hpmω]
    simp only [stoppedProcess]
  refine lt_of_le_of_lt ?_ (hfin t)
  calc increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)) t ω
      = ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2
          ∂pathMeasure (fun s ↦ covariation 𝓕 P M M (min (s : WithTop ℝ≥0) (τ ω)).untopA ω) := h1
    _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2
          ∂pathMeasure (fun s ↦ covariation 𝓕 P M M s ω) :=
        lintegral_stoppedPath_le hmono hcontω (fun s ↦ ‖V s ω‖ₑ ^ 2) (τ ω) t
    _ = increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω := rfl

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integrands of `L(A)` do not change when a continuous process of locally finite variation `A`
is stopped at a random time. -/
private lemma isVariationIntegrand_stoppedProcess {A V : ℝ≥0 → Ω → ℝ}
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAvar : HasLocallyFiniteVariation P A)
    (hV : IsVariationIntegrand 𝓕 P A V) {τ : Ω → WithTop ℝ≥0} :
    IsVariationIntegrand 𝓕 P (stoppedProcess A τ) V := by
  refine ⟨hV.isStronglyProgressive, ?_⟩
  filter_upwards [hV.lt_top, hAcont, hAvar] with ω hfin hcont hvar t
  have hrc : IsRightContinuous fun s ↦ A s ω := hcont.isRightContinuous
  calc ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ stoppedProcess A τ s ω)
      = ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
          ∂pathVariationMeasure (fun s ↦ A (min (s : WithTop ℝ≥0) (τ ω)).untopA ω) := by
        simp only [stoppedProcess]
    _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) :=
        lintegral_pathVariationMeasure_stoppedPath_le hvar hrc (fun s ↦ ‖V s ω‖ₑ) (τ ω) t
    _ < ∞ := hfin t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Stieltjes integral of the indicator of `{s ≤ τ}` against a path is the stopped integral. -/
private lemma finiteVariationIntegral_indicator_stoppingTime {A V : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) :
    finiteVariationIntegral (fun s ω ↦ {ω | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (V s) ω) A t ω =
      stoppedProcess (finiteVariationIntegral V A) τ t ω := by
  simp only [finiteVariationIntegral, stoppedProcess]
  cases hτ : τ ω with
  | top =>
      have hfun : (fun s : ℝ≥0 ↦ ({x : Ω | (s : WithTop ℝ≥0) ≤ τ x}.indicator (V s)) ω) =
          fun s ↦ V s ω := by
        funext s
        rw [Set.indicator_of_mem (show ω ∈ {x : Ω | (s : WithTop ℝ≥0) ≤ τ x} from
          show (s : WithTop ℝ≥0) ≤ τ ω from by rw [hτ]; exact le_top) (V s)]
      rw [hfun, untopA_min_top]
  | coe c =>
      rw [untopA_min_coe]
      have hfun : (fun s : ℝ≥0 ↦ ({x : Ω | (s : WithTop ℝ≥0) ≤ τ x}.indicator (V s)) ω)
          = (Set.Iic c).indicator (fun s ↦ V s ω) := by
        funext s
        by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
        · have hsc : s ≤ c := by
            rw [hτ] at hs
            exact WithTop.coe_le_coe.1 hs
          rw [Set.indicator_of_mem (show ω ∈ {x : Ω | (s : WithTop ℝ≥0) ≤ τ x} from hs) (V s),
            Set.indicator_of_mem (show s ∈ Set.Iic c from hsc) (fun s ↦ V s ω)]
        · have hsc : s ∉ Set.Iic c := by
            simp only [Set.mem_Iic]
            intro h
            exact hs (by rw [hτ]; exact WithTop.coe_le_coe.2 h)
          rw [Set.indicator_of_notMem (show ω ∉ {x : Ω | (s : WithTop ℝ≥0) ≤ τ x} from hs) (V s),
            Set.indicator_of_notMem hsc (fun s ↦ V s ω)]
      rw [hfun]
      exact pathIntegral_indicator_Iic (fun s ↦ V s ω) (fun s ↦ A s ω) c t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The indicator of `{t ≤ T}` as a function of `t` is left-continuous. -/
private lemma isLeftContinuous_indicator_withTop (T : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦
      ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ T}.indicator fun _ ↦ (1 : ℝ)) t := by
  intro a
  cases T with
  | top =>
      have hconst : (fun t : ℝ≥0 ↦
          ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}.indicator fun _ ↦ (1 : ℝ)) t) =
          fun _ ↦ (1 : ℝ) := by
        funext t
        rw [Set.indicator_of_mem (show t ∈ {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} from
          show (t : WithTop ℝ≥0) ≤ ⊤ from le_top) (fun _ ↦ (1 : ℝ))]
      rw [hconst]
      exact continuousWithinAt_const
  | coe c =>
      have hset : {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext x; exact WithTop.coe_le_coe
      rw [hset]
      by_cases hac : a ≤ c
      · refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (1 : ℝ))).congr ?_ ?_
        · intro y hy
          have hyc : y ≤ c := le_of_lt (hy.trans_le hac)
          exact Set.indicator_of_mem (show y ∈ Set.Iic c from hyc) (fun _ ↦ (1 : ℝ))
        · exact Set.indicator_of_mem (show a ∈ Set.Iic c from hac) (fun _ ↦ (1 : ℝ))
      · have hca : c < a := lt_of_not_ge hac
        have hev : ∀ᶠ y in 𝓝[Set.Iio a] a,
            (fun t : ℝ≥0 ↦ (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) t) y = 0 := by
          have hmem : Set.Ioi c ∈ 𝓝 a := isOpen_Ioi.mem_nhds hca
          filter_upwards [nhdsWithin_le_nhds hmem] with y hy
          exact Set.indicator_of_notMem (show y ∉ Set.Iic c from not_le.2 hy) (fun _ ↦ (1 : ℝ))
        refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (0 : ℝ))).congr_of_eventuallyEq
          hev ?_
        exact Set.indicator_of_notMem (show a ∉ Set.Iic c from not_le.2 hca) (fun _ ↦ (1 : ℝ))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Multiplying a strongly progressive process by the indicator of `{t ≤ τ}` gives a strongly
progressive process. -/
private lemma isStronglyProgressive_indicator_stoppingTime {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  let A : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)
  have hAad : Adapted 𝓕 A := fun t ↦ measurable_const.indicator (hτ.measurableSet_ge t)
  have hAstrong : StronglyAdapted 𝓕 A := hAad.stronglyAdapted
  have hAlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω := by
    intro ω
    have h : (fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)) t := rfl
    rw [h]
    exact isLeftContinuous_indicator_withTop (τ ω)
  have hApred : IsStronglyPredictable 𝓕 A :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous hAstrong hAlc
  have hAprog : IsStronglyProgressive 𝓕 A := hApred.isStronglyProgressive
  have hmul : IsStronglyProgressive 𝓕 fun t ω ↦ V t ω * A t ω := hV.mul hAprog
  convert hmul using 1
  funext t ω
  simpa [A] using (Set.indicator_mul_right (s := {x : Ω | (t : WithTop ℝ≥0) ≤ τ x})
    (f := V t) (g := fun _ ↦ (1 : ℝ)) (i := ω))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The class `L(M)` is stable under multiplication by the indicator of `{t ≤ τ}`. -/
private lemma isMartingaleIntegrand_indicator_stoppingTime {M V : ℝ≥0 → Ω → ℝ}
    (hV : IsMartingaleIntegrand 𝓕 P M V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  refine ⟨isStronglyProgressive_indicator_stoppingTime hV.isStronglyProgressive hτ, ?_⟩
  filter_upwards [hV.lt_top] with ω hfin t
  refine lt_of_le_of_lt ?_ (hfin t)
  simp only [increasingIntegral]
  exact lintegral_mono fun s ↦
    ENNReal.pow_le_pow_left (enorm_indicator_le_enorm_self (s := {ω | (s : WithTop ℝ≥0) ≤ τ ω})
      (f := V s) (a := ω))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The class `L(A)` is stable under multiplication by the indicator of `{t ≤ τ}`. -/
private lemma isVariationIntegrand_indicator_stoppingTime {A V : ℝ≥0 → Ω → ℝ}
    (hV : IsVariationIntegrand 𝓕 P A V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsVariationIntegrand 𝓕 P A (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  refine ⟨isStronglyProgressive_indicator_stoppingTime hV.isStronglyProgressive hτ, ?_⟩
  filter_upwards [hV.lt_top] with ω hfin t
  refine lt_of_le_of_lt ?_ (hfin t)
  exact lintegral_mono fun s ↦
    enorm_indicator_le_enorm_self (s := {ω | (s : WithTop ℝ≥0) ≤ τ ω}) (f := V s) (a := ω)

/-- The integrator measure of a stopped canonical decomposition is at most the integrator measure of
the original decomposition. -/
private lemma integratorMeasure_stoppedProcess_le (h𝓕 : 𝓕.IsCompleteFor P)
    {M A : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAvar : HasLocallyFiniteVariation P A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P (stoppedProcess M τ) (stoppedProcess A τ) ω ≤
      integratorMeasure 𝓕 P M A ω := by
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQτ : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2
  have hind : Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ))
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    isCovariation_unique h𝓕 hMτ hMτ (isCovariation_covariation h𝓕 hMτ hMτ).1 hQτ
  have hpm := (pathMeasure_congr_of_indistinguishable hind).1
  filter_upwards [hpm, hQ.continuous, (isCovariation_self_monotone h𝓕 hM).1 _ hQ,
    hAcont, hAvar] with ω hpmω hcont hmono hAcontω hAvarω
  have hcov : pathMeasure (fun t ↦ covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) t ω) =
      (pathMeasure fun t ↦ covariation 𝓕 P M M t ω).restrict
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
    rw [hpmω]
    simp only [stoppedProcess]
    exact pathMeasure_stoppedPath hmono hcont (τ ω)
  have hvar : pathVariationMeasure (fun t ↦ stoppedProcess A τ t ω) =
      (pathVariationMeasure fun t ↦ A t ω).restrict
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
    simp only [stoppedProcess]
    exact pathVariationMeasure_stoppedPath hAvarω hAcontω.isRightContinuous (τ ω)
  simp only [integratorMeasure, hcov, hvar]
  rw [← Measure.restrict_add]
  exact Measure.restrict_le_self

end StoppedIntegrands

section StochasticIntegralStopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If `I` is a version of `V · M`, then `I^τ` is a version of `V · M^τ`. -/
private lemma isStochasticIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hV : IsMartingaleIntegrand 𝓕 P (stoppedProcess M τ) V) :
    IsStochasticIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) := by
  have hM := hI.integrator
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  refine ⟨hMτ, hV, isContinuousLocalMartingale_stoppedProcess h𝓕 hI.isContinuousLocalMartingale hτ, ?_, ?_⟩
  · filter_upwards [hI.zero] with ω hω
    rw [stoppedProcess_zero_time, hω]
  · intro N C hN hC
    have hQ : IsCovariation 𝓕 P M N (covariation 𝓕 P M N) :=
      (isCovariation_covariation h𝓕 hM hN).1
    have hQst : IsCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess (covariation 𝓕 P M N) τ) :=
      (isCovariation_stoppedProcess h𝓕 hM hN hQ hτ).1
    have hCind : Indistinguishable P C (stoppedProcess (covariation 𝓕 P M N) τ) :=
      (isCovariation_unique h𝓕 hMτ hN hQst hC).symm
    have hIN : IsCovariation 𝓕 P I N (finiteVariationIntegral V (covariation 𝓕 P M N)) :=
      hI.isCovariation N (covariation 𝓕 P M N) hN hQ
    have hINst : IsCovariation 𝓕 P (stoppedProcess I τ) N
        (stoppedProcess (finiteVariationIntegral V (covariation 𝓕 P M N)) τ) :=
      (isCovariation_stoppedProcess h𝓕 hI.isContinuousLocalMartingale hN hIN hτ).1
    have hpath1 : Indistinguishable P (finiteVariationIntegral V C)
        (finiteVariationIntegral V (stoppedProcess (covariation 𝓕 P M N) τ)) :=
      (pathMeasure_congr_of_indistinguishable hCind).2.2 V
    have hpath2 : Indistinguishable P
        (finiteVariationIntegral V (stoppedProcess (covariation 𝓕 P M N) τ))
        (stoppedProcess (finiteVariationIntegral V (covariation 𝓕 P M N)) τ) := by
      filter_upwards [hQ.hasLocallyFiniteVariation, hQ.continuous] with ω hvar hcont t
      exact finiteVariationIntegral_stoppedProcess hvar hcont.isRightContinuous V τ t
    exact IsCovariation.congr h𝓕 hINst (Indistinguishable.refl P _) (Indistinguishable.refl P _)
      (hpath1.trans hpath2).symm

/-- If `I` is a version of `V · M`, then `I^τ` is a version of `(V 1_{[0, τ]}) · M`. -/
private lemma isStochasticIntegral_indicator_stoppingTime (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hH : IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω)) :
    IsStochasticIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω)
      (stoppedProcess I τ) := by
  refine ⟨hI.integrator, hH, isContinuousLocalMartingale_stoppedProcess h𝓕 hI.isContinuousLocalMartingale hτ,
    ?_, ?_⟩
  · filter_upwards [hI.zero] with ω hω
    rw [stoppedProcess_zero_time, hω]
  · intro N C hN hC
    have hIN : IsCovariation 𝓕 P I N (finiteVariationIntegral V C) := hI.isCovariation N C hN hC
    have hINst : IsCovariation 𝓕 P (stoppedProcess I τ) N
        (stoppedProcess (finiteVariationIntegral V C) τ) :=
      (isCovariation_stoppedProcess h𝓕 hI.isContinuousLocalMartingale hN hIN hτ).1
    refine IsCovariation.congr h𝓕 hINst (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
    filter_upwards [] with ω t
    exact (finiteVariationIntegral_indicator_stoppingTime (A := C) (V := V) (τ := τ) (ω := ω) t).symm

end StochasticIntegralStopping

section SemimartingaleIntegralStopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 18.15: for `V` in `L(X)` and an optional time `τ`,
`(V · X)^τ = V · X^τ = (V 1_{[0, τ]}) · X`. The integrands are in `L(X^τ)` and `L(X)`. -/
theorem isSemimartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) (hY : IsSemimartingaleIntegral 𝓕 P X V Y) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    (IsSemimartingaleIntegrand 𝓕 P (stoppedProcess X τ) V ∧
      IsSemimartingaleIntegral 𝓕 P (stoppedProcess X τ) V (stoppedProcess Y τ)) ∧
      IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) ∧
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω)
          (stoppedProcess Y τ) := by
  obtain ⟨M, A, V', I, hX, hSI', hV'A, hVV', hYind'⟩ := hY
  have hVprog : IsStronglyProgressive 𝓕 V := by
    obtain ⟨M0, A0, _, hMV0, _⟩ := hV
    exact hMV0.isStronglyProgressive
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hX.isContinuousLocalMartingale hX.isContinuousLocalMartingale).1
  obtain ⟨hMV, hAV⟩ := (isSemimartingaleIntegrand_iff h𝓕 hX hQ hVprog).1.mp hV
  have hVV'_cov : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    simp only [integratorMeasure] at hω
    exact (ae_add_measure_iff.mp hω).1
  have hSI : IsStochasticIntegral 𝓕 P M V I :=
    (isStochasticIntegral_congr_ae h𝓕 hMV hSI'.integrand hVV'_cov).mpr hSI'
  have hVV'_var : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathVariationMeasure (fun t ↦ A t ω), V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    simp only [integratorMeasure] at hω
    exact (ae_add_measure_iff.mp hω).2
  have hF : Indistinguishable P (finiteVariationIntegral V A) (finiteVariationIntegral V' A) := by
    filter_upwards [hVV'_var, hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω hω hcont hvar t
    exact pathIntegral_congr_ae hvar hcont.isRightContinuous (ae_restrict_of_ae hω)
  have hYind : Indistinguishable P Y (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) :=
    hYind'.trans (Indistinguishable.add (Indistinguishable.refl P I) hF.symm)
  have hXτ : IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess X τ)
      (stoppedProcess M τ) (stoppedProcess A τ) := Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hX hτ
  have hMVτ : IsMartingaleIntegrand 𝓕 P (stoppedProcess M τ) V :=
    isMartingaleIntegrand_stoppedProcess h𝓕 hX.isContinuousLocalMartingale hMV hτ
  have hAVτ : IsVariationIntegrand 𝓕 P (stoppedProcess A τ) V :=
    isVariationIntegrand_stoppedProcess hX.continuous_variation hX.hasLocallyFiniteVariation hAV
  have hXτint : IsSemimartingaleIntegrand 𝓕 P (stoppedProcess X τ) V :=
    ⟨stoppedProcess M τ, stoppedProcess A τ, hXτ, hMVτ, hAVτ⟩
  have hSIτ : IsStochasticIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) :=
    isStochasticIntegral_stoppedProcess h𝓕 hSI hτ hMVτ
  have hYτ_ind : Indistinguishable P (stoppedProcess Y τ)
      (fun t ω ↦ stoppedProcess I τ t ω + finiteVariationIntegral V (stoppedProcess A τ) t ω) := by
    refine (indistinguishable_stoppedProcess hYind τ).trans ?_
    filter_upwards [hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω hcont hvar t
    simp only [stoppedProcess]
    rw [finiteVariationIntegral_stoppedProcess hvar hcont.isRightContinuous V τ t]
    simp only [stoppedProcess]
  have hYτ : IsSemimartingaleIntegral 𝓕 P (stoppedProcess X τ) V (stoppedProcess Y τ) := by
    refine ⟨stoppedProcess M τ, stoppedProcess A τ, V, stoppedProcess I τ, hXτ, hSIτ, hAVτ, ?_, hYτ_ind⟩
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hMVH : IsMartingaleIntegrand 𝓕 P M
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) :=
    isMartingaleIntegrand_indicator_stoppingTime hMV hτ
  have hAVH : IsVariationIntegrand 𝓕 P A
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) :=
    isVariationIntegrand_indicator_stoppingTime hAV hτ
  have hXH : IsSemimartingaleIntegrand 𝓕 P X
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) :=
    ⟨M, A, hX, hMVH, hAVH⟩
  have hSIH : IsStochasticIntegral 𝓕 P M
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess I τ) :=
    isStochasticIntegral_indicator_stoppingTime h𝓕 hSI hτ hMVH
  have hYH_ind : Indistinguishable P (stoppedProcess Y τ)
      (fun t ω ↦ stoppedProcess I τ t ω +
        finiteVariationIntegral (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) A t ω) := by
    refine (indistinguishable_stoppedProcess hYind τ).trans ?_
    filter_upwards [] with ω t
    simp only [stoppedProcess]
    rw [show finiteVariationIntegral (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) A t ω =
        stoppedProcess (finiteVariationIntegral V A) τ t ω from
      finiteVariationIntegral_indicator_stoppingTime (A := A) (V := V) (τ := τ) (ω := ω) t]
    simp only [stoppedProcess]
  have hYH : IsSemimartingaleIntegral 𝓕 P X
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess Y τ) := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hSIH hAVH ?_).mpr hYH_ind
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  exact ⟨⟨hXτint, hYτ⟩, hXH, hYH⟩

/-- Stopping a semi-martingale integral at an optional time stops the integrator and the integral,
without requiring the integrand to be progressive. -/
theorem IsSemimartingaleIntegral.stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} (hY : IsSemimartingaleIntegral 𝓕 P X V Y)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleIntegral 𝓕 P (MeasureTheory.stoppedProcess X τ) V (MeasureTheory.stoppedProcess Y τ) := by
  obtain ⟨M, A, V', hX, hV'X, hVV', hY'⟩ := IsSemimartingaleIntegral.exists_integrand hY
  have hXτ : IsContinuousSemimartingaleDecomposition 𝓕 P (MeasureTheory.stoppedProcess X τ)
      (MeasureTheory.stoppedProcess M τ) (MeasureTheory.stoppedProcess A τ) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hX hτ
  have hres : IsSemimartingaleIntegral 𝓕 P (MeasureTheory.stoppedProcess X τ) V'
      (MeasureTheory.stoppedProcess Y τ) :=
    (isSemimartingaleIntegral_stoppedProcess h𝓕 hV'X hY' hτ).1.2
  refine IsSemimartingaleIntegral.congr_ae h𝓕 hXτ hres ?_
  have hle := integratorMeasure_stoppedProcess_le h𝓕 hX.isContinuousLocalMartingale
    hX.continuous_variation hX.hasLocallyFiniteVariation hτ
  filter_upwards [hle, hVV'] with ω hleω hVVω
  filter_upwards [hVVω.filter_mono (ae_mono hleω)] with s hs
  exact hs.symm

/-- Stopping both semi-martingales stops their covariation. -/
theorem IsSemimartingaleCovariation.stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleCovariation 𝓕 P (MeasureTheory.stoppedProcess X τ)
      (MeasureTheory.stoppedProcess Y τ) (MeasureTheory.stoppedProcess C τ) := by
  obtain ⟨M, A, N, B, hX, hY, hMN⟩ := hC
  refine ⟨MeasureTheory.stoppedProcess M τ, MeasureTheory.stoppedProcess A τ,
    MeasureTheory.stoppedProcess N τ, MeasureTheory.stoppedProcess B τ,
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hX hτ,
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hY hτ, ?_⟩
  exact (isCovariation_stoppedProcess h𝓕 hX.isContinuousLocalMartingale
    hY.isContinuousLocalMartingale hMN hτ).2

end SemimartingaleIntegralStopping

end Kallenberg.Internal.StochasticCalculus

