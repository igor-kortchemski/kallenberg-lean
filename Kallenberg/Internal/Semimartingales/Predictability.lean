/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Compensator.Meyer
public import Kallenberg.Internal.Semimartingales.RationalTimes

/-! # Predictable processes

Algebra, composition and stopping of predictable processes, and predictable processes that are
adapted or locally bounded. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The sum of two strongly predictable real processes is strongly predictable. -/
theorem isStronglyPredictable_add {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X t ω + Y t ω) := by
  have hfun : Function.uncurry (fun t ω ↦ X t ω + Y t ω) =
      Function.uncurry X + Function.uncurry Y := by
    funext p; rfl
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry (fun t ω ↦ X t ω + Y t ω))
  rw [hfun]
  exact hX.add hY

/-- The product of two strongly predictable real processes is strongly predictable. -/
theorem isStronglyPredictable_mul {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X t ω * Y t ω) := by
  have hfun : Function.uncurry (fun t ω ↦ X t ω * Y t ω) =
      Function.uncurry X * Function.uncurry Y := by
    funext p; rfl
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry (fun t ω ↦ X t ω * Y t ω))
  rw [hfun]
  exact hX.mul hY

private lemma isStronglyPredictable_one :
    IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) := by
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ))
  exact stronglyMeasurable_const

/-- For a stopping time `τ` and an event `A` of `𝓕_τ`, the set `{(t, ω) | τ ω < t, ω ∈ A}` is
predictable. -/
private lemma measurableSet_predictable_lt_stoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
  classical
  have hA' : ∀ q : ℝ≥0, MeasurableSet[𝓕 q] (A ∩ {ω | τ ω ≤ (q : WithTop ℝ≥0)}) := fun q ↦
    ((IsStoppingTime.measurableSet hτ A).1 hA).2 q
  have heq : {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} =
      ⋃ q : ℚ≥0, Set.Ioi (q : ℝ≥0) ×ˢ (A ∩ {ω | τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ⟨t, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_inter_iff]
    constructor
    · rintro ⟨hlt, hAω⟩
      have hfin : τ ω ≠ ⊤ := ne_top_of_lt (lt_trans hlt (WithTop.coe_lt_top t))
      let a : ℝ≥0 := (τ ω).untopA
      have ha_coe : (a : WithTop ℝ≥0) = τ ω := by
        change (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) = τ ω
        rw [WithTop.untopA_eq_untop hfin]
        exact WithTop.coe_untop _ hfin
      have hat : a < t := by
        rw [← ha_coe] at hlt
        exact WithTop.coe_lt_coe.1 hlt
      obtain ⟨q, hq1, hq2⟩ := exists_nnrat_between hat
      refine ⟨q, hq2, hAω, ?_⟩
      rw [← ha_coe]
      exact WithTop.coe_le_coe.2 hq1.le
    · rintro ⟨q, hqt, hAq, hτq⟩
      exact ⟨lt_of_le_of_lt hτq (WithTop.coe_lt_coe.2 hqt), hAq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ measurableSet_predictable_Ioi_prod (i := (q : ℝ≥0)) (hA' (q : ℝ≥0))

/-- A variable measurable at `τ`, multiplied by the indicator of `(τ, ∞)`, is predictable. -/
private lemma isStronglyPredictable_stoppedValue_indicator {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {φ : Ω → ℝ} (hφ : Measurable[hτ.measurableSpace] φ) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then φ ω else 0) := by
  classical
  have hS := measurableSet_predictable_lt_stoppingTime (𝓕 := 𝓕) hτ (A := Set.univ) MeasurableSet.univ
  have hS' : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
    simpa using hS
  have hmeas : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω ↦ if τ p.2 < (p.1 : WithTop ℝ≥0) then φ p.2 else 0) := by
    intro B hB
    have hpre : (fun p : ℝ≥0 × Ω ↦ if τ p.2 < (p.1 : WithTop ℝ≥0) then φ p.2 else 0) ⁻¹' B =
        (if (0 : ℝ) ∈ B then {p : ℝ≥0 × Ω | ¬ τ p.2 < (p.1 : WithTop ℝ≥0)} else ∅) ∪
          {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ φ p.2 ∈ B} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
      by_cases h0 : (0 : ℝ) ∈ B
      · rw [ite_eq_left h0]
        by_cases hlt : τ p.2 < (p.1 : WithTop ℝ≥0)
        · rw [ite_eq_left hlt]
          simp only [Set.mem_ofPred_eq]
          tauto
        · rw [ite_eq_right hlt]
          simp only [Set.mem_ofPred_eq]
          tauto
      · rw [ite_eq_right h0]
        by_cases hlt : τ p.2 < (p.1 : WithTop ℝ≥0)
        · rw [ite_eq_left hlt]
          simp only [Set.mem_empty_iff_false]
          tauto
        · rw [ite_eq_right hlt]
          simp only [Set.mem_empty_iff_false]
          tauto
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · by_cases h0 : (0 : ℝ) ∈ B
      · rw [ite_eq_left h0]
        simpa only [Set.compl_ofPred] using hS'.compl
      · rw [ite_eq_right h0]
        exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable
    · exact measurableSet_predictable_lt_stoppingTime (𝓕 := 𝓕) hτ (hφ hB)
  change StronglyMeasurable[𝓕.predictable]
    (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ if τ ω < (t : WithTop ℝ≥0) then φ ω else 0)
  have hfun : Function.uncurry (fun (t : ℝ≥0) (ω : Ω) ↦
      if τ ω < (t : WithTop ℝ≥0) then φ ω else 0) =
      fun p : ℝ≥0 × Ω ↦ if τ p.2 < (p.1 : WithTop ℝ≥0) then φ p.2 else 0 := rfl
  rw [hfun]
  exact hmeas.stronglyMeasurable

/-- The step function `t ↦ 1_{c < t}` is left-continuous. -/
private lemma isLeftContinuous_indicator_lt_time (c : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦ if c < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  let F : ℝ≥0 → ℝ := fun t ↦ if c < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  cases c with
  | top =>
    have hfun : F = fun _ ↦ (0 : ℝ) := by
      funext t
      simp only [F]
      rw [ite_eq_right (not_top_lt)]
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
          have hsc : ¬ (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hsle)
          have hac : ¬ (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hle)
          simp only [F]
          rw [ite_eq_right hsc, ite_eq_right hac]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          have hsc : (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hs.1
          have hac : (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hca
          simp only [F]
          rw [ite_eq_left hsc, ite_eq_left hac]
        exact tendsto_nhds_of_eventually_eq hev

/-- For a stopping time `τ`, the indicator process of `(τ, ∞)` is strongly predictable. -/
private lemma isStronglyPredictable_indicator_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
  refine Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    have hmeas : Measurable[𝓕 t]
        (fun ω : Ω ↦ if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
      Measurable.ite (hτ.measurableSet_lt t) measurable_const measurable_const
    exact hmeas.stronglyMeasurable
  · intro ω
    exact isLeftContinuous_indicator_lt_time (τ ω)

/-- Stopping a strongly predictable process at an optional time preserves strong predictability. -/
theorem isStronglyPredictable_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stoppedProcess A τ) := by
  let φ : Ω → ℝ := stoppedValue A τ
  have hφ : Measurable[hτ.measurableSpace] φ :=
    measurable_stoppedValue hA.isStronglyProgressive hτ
  let ind : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
  let F : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then φ ω else 0
  have hind : IsStronglyPredictable 𝓕 ind := isStronglyPredictable_indicator_lt_time hτ
  have hF : IsStronglyPredictable 𝓕 F := isStronglyPredictable_stoppedValue_indicator hτ hφ
  have hprod : IsStronglyPredictable 𝓕 (fun t ω ↦ A t ω * (1 - ind t ω) + F t ω) := by
    have h1sub : IsStronglyPredictable 𝓕 (fun t ω ↦ (1 : ℝ) - ind t ω) :=
      Kallenberg.Internal.Compensator.isStronglyPredictable_sub isStronglyPredictable_one hind
    exact isStronglyPredictable_add (isStronglyPredictable_mul hA h1sub) hF
  have hEq : stoppedProcess A τ = fun t ω ↦ A t ω * (1 - ind t ω) + F t ω := by
    funext t ω
    by_cases h : τ ω < (t : WithTop ℝ≥0)
    · have hmin : min (t : WithTop ℝ≥0) (τ ω) = τ ω := min_eq_right h.le
      rw [show stoppedProcess A τ t ω = A (min (t : WithTop ℝ≥0) (τ ω)).untopA ω from rfl, hmin]
      simp only [ind, F, φ, stoppedValue, ite_eq_left h, sub_self, mul_zero, zero_add]
    · have hmin : min (t : WithTop ℝ≥0) (τ ω) = (t : WithTop ℝ≥0) := min_eq_left (le_of_not_gt h)
      rw [show stoppedProcess A τ t ω = A (min (t : WithTop ℝ≥0) (τ ω)).untopA ω from rfl, hmin]
      simp only [ind, F, ite_eq_right h, sub_zero, mul_one, add_zero, WithTop.untopA_coe_nnreal]
  rw [hEq]
  exact hprod

/-- A predictable process is adapted. -/
theorem adapted_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) : Adapted 𝓕 A := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact (stronglyAdapted_of_indistinguishable h𝓕 hA'.stronglyAdapted hAA'.symm).adapted

/-- Predictability is unchanged by replacing a process by an indistinguishable one. -/
theorem isPredictableProcess_congr {V V' : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V)
    (hVV' : Indistinguishable P V V') : IsPredictableProcess 𝓕 P V' := by
  obtain ⟨V0, hV0, hVV0⟩ := hV
  exact ⟨V0, hV0, hVV'.symm.trans hVV0⟩

/-- A Borel function of a predictable process is predictable. -/
theorem isPredictableProcess_comp {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) {g : ℝ → ℝ} (hg : Measurable g) :
    IsPredictableProcess 𝓕 P fun t ω ↦ g (V t ω) := by
  obtain ⟨V', hV', h⟩ := hV
  refine ⟨fun t ω ↦ g (V' t ω), (hg.comp hV'.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [h] with ω h1 t
  rw [h1 t]

/-- A bounded predictable process is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_of_bound {U : ℝ≥0 → Ω → ℝ} (hU : IsPredictableProcess 𝓕 P U)
    {K : ℝ} (hK : ∀ t ω, |U t ω| ≤ K) : IsLocallyBoundedPredictable 𝓕 P U :=
  ⟨hU, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ⟨K, .of_forall fun ω t _ _ ↦ hK t ω⟩⟩

/-- The cut-off at a level `n` of a predictable process is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_cutoff {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) (n : ℕ) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ cutoff n (V t ω) :=
  ⟨isPredictableProcess_comp hV (measurable_cutoff n), fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P,
    fun _ ↦ ⟨n, .of_forall fun ω t _ _ ↦ abs_cutoff_le n (V t ω)⟩⟩

/-- For a complete filtration, a variable almost surely equal to an `𝓕 t`-measurable variable is
`𝓕 t`-measurable. -/
theorem measurable_of_ae_eq_of_measurable (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0}
    {Y Z : Ω → ℝ} (hY : Measurable[𝓕 t] Y) (hZY : Z =ᵐ[P] Y) : Measurable[𝓕 t] Z := by
  intro B hB
  have hN : MeasurableSet[𝓕 t] {ω | Z ω ≠ Y ω} := h𝓕.measurableSet_of_null t _ (ae_iff.mp hZY)
  have hpre : Z ⁻¹' B = (Y ⁻¹' B ∩ {ω | Z ω ≠ Y ω}ᶜ) ∪ (Z ⁻¹' B ∩ {ω | Z ω ≠ Y ω}) := by
    ext ω
    by_cases hω : Z ω = Y ω <;> simp [hω]
  rw [hpre]
  exact ((hY hB).inter hN.compl).union
    (h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.mp hZY)))

/-- A constant process is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_const (c : ℝ) : IsLocallyBoundedPredictable 𝓕 P fun _ _ ↦ c :=
  isLocallyBoundedPredictable_of_bound (K := |c|)
    ⟨fun _ _ ↦ c, stronglyMeasurable_const, .of_forall fun _ _ ↦ rfl⟩ fun _ _ ↦ le_rfl

end Kallenberg.Internal.Semimartingales
