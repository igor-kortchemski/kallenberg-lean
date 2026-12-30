/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.AccessibleTimes
public import Kallenberg.Internal.Compensator.JumpDecomposition
import all Kallenberg.Internal.Compensator.JumpDecomposition
public import Kallenberg.Internal.Compensator.ContinuousMartingales
public import Kallenberg.Internal.Compensator.DualPredictable

/-! # Auxiliary results ([kallenberg2021], 10.18)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.JumpDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 2200
set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.Compensator

section TimeCompensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Corollary 10.18: the parts (iii) and (iv), read without `τ > 0`, fail for the
time `τ = 0`, for every filtration. Its compensator is `0`, since compensators start from `0`. It is
continuous, but `τ` is not totally inaccessible. The set `D` of (iv) is empty, and `τ` is not
totally inaccessible off `D`. -/
theorem compensator_zero_time_counterexample (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsStoppingTime 𝓕 (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∧
      IsCompensator 𝓕 P (timeProcess fun _ ↦ 0) (fun _ _ ↦ 0) ∧
        (Continuous fun _ : ℝ≥0 ↦ (0 : ℝ)) ∧
          ¬ IsTotallyInaccessibleTime 𝓕 P (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∧
            {_ω : Ω | ∃ t : ℝ≥0, (0 : WithTop ℝ≥0) = t ∧ 0 < pathJump (fun _ : ℝ≥0 ↦ (0 : ℝ)) t} = ∅ ∧
              ¬ IsTotallyInaccessibleTime 𝓕 P (restrictTime (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∅ᶜ) := by
  have hstop : IsStoppingTime 𝓕 (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 (0 : ℝ≥0)
  have hX : timeProcess (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) = fun _ _ ↦ (1 : ℝ) := by
    funext t ω
    rw [timeProcess]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have h0t : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
      exact_mod_cast (bot_le : (0 : ℝ≥0) ≤ t)
    rw [ite_eq_left h0t]
  have hzero_inc : IsIncreasingProcess (𝓕 := 𝓕) (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := fun _ ↦ measurable_const
      zero := fun _ ↦ rfl
      mono := fun _ ↦ monotone_const
      isRightContinuous := fun _ ↦ continuous_const.isRightContinuous }
  have hzero_int : HasLocallyIntegrableLimit (𝓕 := 𝓕) P (fun _ _ ↦ (0 : ℝ)) := by
    refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    rw [stoppedProcess_const_top]
    have hterm : terminalValue (Ω := Ω) (fun _ _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ≥0∞) := by
      funext ω
      simp [terminalValue]
    unfold HasIntegrableLimit
    rw [hterm]
    simp
  have hzero_pred : IsStronglyPredictable (𝓕 := 𝓕) (fun _ _ ↦ (0 : ℝ)) := by
    have hmeas : Measurable[𝓕.predictable]
        (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := measurable_const
    exact hmeas.stronglyMeasurable
  have hconst_local : IsLocalMartingale (𝓕 := 𝓕) P (fun _ _ ↦ (1 : ℝ)) := by
    refine ⟨stronglyAdapted_const 𝓕 (1 : ℝ), ?_⟩
    refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    have hfun :
        (fun t ω ↦ stoppedProcess (fun _ _ ↦ (1 : ℝ)) (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) t ω -
          (fun _ _ ↦ (1 : ℝ)) 0 ω) = fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simp [stoppedProcess]
    rw [hfun]
    exact mod_cast martingale_zero ℝ 𝓕 P
  have hcomp_zero : IsCompensator (𝓕 := 𝓕) P
      (timeProcess (fun _ : Ω ↦ (0 : WithTop ℝ≥0))) (fun _ _ ↦ (0 : ℝ)) := by
    rw [hX]
    refine ⟨hzero_inc, hzero_int, hzero_pred, ?_, ?_⟩
    · have hfun :
          (fun (t : ℝ≥0) (ω : Ω) ↦ (fun _ _ ↦ (1 : ℝ)) t ω - (fun _ _ ↦ (0 : ℝ)) t ω) =
            fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) := by
        funext t ω
        simp
      rw [hfun]
      exact hconst_local
    · filter_upwards with ω
      exact continuous_const.isRightContinuous
  have hnotTI : ¬ IsTotallyInaccessibleTime (𝓕 := 𝓕) P (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) := by
    intro hTI
    have hzero := hTI.measure_eq_zero (fun _ : Ω ↦ (0 : WithTop ℝ≥0))
      (isPredictableTime_const 𝓕 P (0 : WithTop ℝ≥0))
    have huniv : {ω : Ω | (0 : WithTop ℝ≥0) = 0 ∧ (0 : WithTop ℝ≥0) < ⊤} = Set.univ := by
      ext ω
      simp
    rw [huniv] at hzero
    simp at hzero
  have hDempty : {_ω : Ω | ∃ t : ℝ≥0, (0 : WithTop ℝ≥0) = t ∧
      0 < pathJump (fun _ : ℝ≥0 ↦ (0 : ℝ)) t} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, ht, hjump⟩
    have ht0 : t = 0 := WithTop.coe_eq_coe.mp ht.symm
    subst ht0
    rw [pathJump_zero] at hjump
    exact lt_irrefl _ hjump
  have hres : restrictTime (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∅ᶜ =
      fun _ : Ω ↦ (0 : WithTop ℝ≥0) := by
    funext ω
    simp [restrictTime]
  exact ⟨hstop, hcomp_zero, continuous_const, hnotTI, hDempty, by rwa [hres]⟩

/-- Value of `timeProcess τ` at time `t`. -/
private lemma node_timeProcess_apply {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    timeProcess τ t ω = if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  simp only [timeProcess, Set.indicator_apply, Set.mem_ofPred_eq]

/-- The process `timeProcess τ` is nondecreasing along each path. -/
private lemma node_timeProcess_mono (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone fun t : ℝ≥0 ↦ timeProcess τ t ω := by
  intro s t hst
  change timeProcess τ s ω ≤ timeProcess τ t ω
  rw [node_timeProcess_apply, node_timeProcess_apply]
  by_cases hs : τ ω ≤ (s : WithTop ℝ≥0)
  · have ht : τ ω ≤ (t : WithTop ℝ≥0) :=
      hs.trans (WithTop.coe_le_coe.mpr hst)
    rw [ite_eq_left hs, ite_eq_left ht]
  · rw [ite_eq_right hs]
    split_ifs <;> norm_num

/-- The process `timeProcess τ` is right-continuous along each path. -/
private lemma node_timeProcess_isRightContinuous (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsRightContinuous fun t : ℝ≥0 ↦ timeProcess τ t ω := by
  intro a
  by_cases h : τ ω ≤ (a : WithTop ℝ≥0)
  · have hev : (fun t : ℝ≥0 ↦ timeProcess τ t ω) =ᶠ[𝓝[>] a] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi a)] with t ht
      rw [node_timeProcess_apply]
      have hle : τ ω ≤ (t : WithTop ℝ≥0) :=
        h.trans (WithTop.coe_le_coe.mpr (le_of_lt ht))
      rw [ite_eq_left hle]
    have ha : timeProcess τ a ω = 1 := by
      rw [node_timeProcess_apply]
      exact ite_eq_left h
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev ha
  · have ha : (a : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
    have hev : (fun t : ℝ≥0 ↦ timeProcess τ t ω) =ᶠ[𝓝[>] a] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ ω} :=
        isOpen_Iio.preimage WithTop.continuous_coe
      have hmem : {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ ω} ∈ 𝓝 a := hopen.mem_nhds ha
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      rw [node_timeProcess_apply]
      exact ite_eq_right (not_le.mpr ht)
    have ha0 : timeProcess τ a ω = 0 := by
      rw [node_timeProcess_apply]
      exact ite_eq_right (not_le.mpr ha)
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev ha0

/-- `timeProcess τ` is adapted when `τ` is a stopping time. -/
private lemma node_adapted_timeProcess {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Adapted 𝓕 (timeProcess τ) := by
  intro t
  have hset : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ t
  exact Measurable.indicator measurable_const hset

/-- The process `t ↦ timeProcess τ t ω - timeProcess τ 0 ω` is the indicator that `τ` lies in
`(0, t]`. -/
private lemma node_timeProcess_sub_apply (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    timeProcess τ t ω - timeProcess τ 0 ω =
      if (0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  rw [node_timeProcess_apply, node_timeProcess_apply]
  by_cases h0 : τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)
  · have hτ0 : τ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := bot_unique h0
    have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
      rw [hτ0]
      exact WithTop.coe_le_coe.mpr bot_le
    have hnot : ¬ ((0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) := by
      rintro ⟨hpos, _⟩
      rw [hτ0] at hpos
      exact lt_irrefl _ hpos
    rw [ite_eq_left h0, ite_eq_left hle, ite_eq_right hnot]
    norm_num
  · have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_not_ge h0
    rw [ite_eq_right h0]
    by_cases ht : τ ω ≤ (t : WithTop ℝ≥0)
    · rw [ite_eq_left ht, ite_eq_left ⟨hpos, ht⟩]
      norm_num
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.2)]
      norm_num

/-- `timeProcess τ - timeProcess τ 0` is an increasing process. -/
private lemma node_isIncreasingProcess_timeProcess_sub {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsIncreasingProcess 𝓕 (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hconst : Measurable[𝓕 t] (fun ω => timeProcess τ 0 ω) :=
      (node_adapted_timeProcess hτ 0).mono (𝓕.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl
    exact (node_adapted_timeProcess hτ t).sub hconst
  · intro ω
    simp
  · intro ω s t hst
    change timeProcess τ s ω - timeProcess τ 0 ω ≤
      timeProcess τ t ω - timeProcess τ 0 ω
    rw [node_timeProcess_sub_apply, node_timeProcess_sub_apply]
    by_cases h1 : (0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (s : WithTop ℝ≥0)
    · have h2 : (0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) :=
        ⟨h1.1, h1.2.trans (WithTop.coe_le_coe.mpr hst)⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases h2 : (0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)
      · rw [ite_eq_right h1, ite_eq_left h2]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right h2]
  · intro ω a
    have h := node_timeProcess_isRightContinuous τ ω a
    exact h.sub continuousWithinAt_const

/-- An increasing process bounded by `1` has an integrable terminal value for a probability measure.
-/
private lemma node_hasIntegrableLimit_of_le_one {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hbound : ∀ ω t, A t ω ≤ 1) :
    HasIntegrableLimit P A := by
  unfold HasIntegrableLimit
  have hterm : ∀ ω, terminalValue A ω ≤ 1 := by
    intro ω
    refine iSup_le fun t => ?_
    have hnonneg : 0 ≤ A t ω := by
      have h := hA.mono ω (bot_le : (0 : ℝ≥0) ≤ t)
      simpa [hA.zero ω] using h
    simpa using ENNReal.ofReal_le_ofReal (hbound ω t)
  calc ∫⁻ ω, terminalValue A ω ∂P
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono hterm
    _ = 1 := by simp
    _ < ∞ := ENNReal.one_lt_top

/-- `timeProcess τ - timeProcess τ 0` is bounded by `1`. -/
private lemma node_timeProcess_sub_le_one (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    timeProcess τ t ω - timeProcess τ 0 ω ≤ 1 := by
  rw [node_timeProcess_sub_apply]
  split_ifs <;> norm_num

/-- `timeProcess τ - timeProcess τ 0` has a locally integrable limit. -/
private lemma node_hasLocallyIntegrableLimit_timeProcess_sub {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    HasLocallyIntegrableLimit 𝓕 P (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) := by
  refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  rw [stoppedProcess_const_top]
  exact node_hasIntegrableLimit_of_le_one
    (node_isIncreasingProcess_timeProcess_sub hτ) (fun ω t => node_timeProcess_sub_le_one τ t ω)

/-- Stopping a process does not change subtracting a constant depending only on `ω`. -/
private lemma node_stoppedProcess_sub_const (M : ℝ≥0 → Ω → ℝ) (c : Ω → ℝ)
    (ρ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω ↦ M t ω - c ω) ρ =
      fun t ω ↦ stoppedProcess M ρ t ω - c ω := by
  funext t ω
  simp [stoppedProcess]

omit [IsProbabilityMeasure P] in
/-- Subtracting a constant process measurable at time `0` preserves local martingales. -/
private lemma node_isLocalMartingale_sub_const {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ M t ω - c ω) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact (hM.stronglyAdapted t).sub (hc.mono (𝓕.mono (bot_le : (0 : ℝ≥0) ≤ t)))
  · obtain ⟨ρ, hρloc, hρmart⟩ := hM.exists_localizing
    refine ⟨ρ, hρloc, fun n => ?_⟩
    have hfun :
        (fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω - c ω) (ρ n) t ω -
          (fun t ω ↦ M t ω - c ω) 0 ω) =
          fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω := by
      funext t ω
      rw [node_stoppedProcess_sub_const]
      ring
    rw [hfun]
    exact hρmart n

/-- A compensator of `timeProcess τ` is also a compensator of `timeProcess τ - timeProcess τ 0`. -/
private lemma node_isCompensator_timeProcess_sub {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsCompensator 𝓕 P (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) A := by
  refine ⟨hA.isIncreasingProcess, hA.hasLocallyIntegrableLimit, hA.isPredictable, ?_, ?_⟩
  · have hc : StronglyMeasurable[𝓕 0] (fun ω ↦ timeProcess τ 0 ω) :=
      (node_adapted_timeProcess hτ 0).stronglyMeasurable
    have hfun :
        (fun t ω ↦ (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) t ω - A t ω) =
          fun t ω ↦ (timeProcess τ t ω - A t ω) - timeProcess τ 0 ω := by
      funext t ω
      ring
    rw [hfun]
    exact node_isLocalMartingale_sub_const hA.isLocalMartingale hc
  · filter_upwards [hA.isRightContinuous] with ω hrc
    intro a
    exact (hrc a).sub continuousWithinAt_const

/-- A monotone right-continuous real path is càdlàg. -/
private lemma node_isCadlag_of_monotone_isRightContinuous {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) : IsCadlag x :=
  ⟨hrc, fun t => ⟨sSup (x '' Set.Iio t), hmono.tendsto_nhdsLT t⟩⟩

/-- A process constant in time whose value is measurable at time `0` is predictable. -/
private lemma node_isStronglyPredictable_const_in_time {c : Ω → ℝ}
    (hc : StronglyMeasurable[𝓕 0] c) :
    IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 ↦ c) := by
  have hc_meas : Measurable[𝓕 0] c := hc.measurable
  have hmeas : Measurable[𝓕.predictable]
      (Function.uncurry fun (_ : ℝ≥0) (ω : Ω) ↦ c ω) := by
    intro B hB
    have hEq : (Function.uncurry fun (_ : ℝ≥0) (ω : Ω) ↦ c ω) ⁻¹' B =
        Set.univ ×ˢ (c ⁻¹' B) := by
      ext p
      simp [Function.uncurry]
    rw [hEq, predictable_eq_generateFrom_prod]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨c ⁻¹' B, hc_meas hB, rfl⟩)
  exact hmeas.stronglyMeasurable

/-- `timeProcess τ - timeProcess τ 0` is predictable when `τ` is predictable. -/
private lemma node_isStronglyPredictable_timeProcess_sub [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hτpred : IsPredictableTime 𝓕 P τ) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) := by
  have hXpred : IsStronglyPredictable 𝓕 (timeProcess τ) :=
    ((isPredictableTime_tfae h𝓕 hτ).out 1 2).mp hτpred
  have hXmeas : Measurable[𝓕.predictable] (Function.uncurry (timeProcess τ)) :=
    hXpred.measurable
  have hc : StronglyMeasurable[𝓕 0] (fun ω ↦ timeProcess τ 0 ω) :=
    (node_adapted_timeProcess hτ 0).stronglyMeasurable
  have hcpred : IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 ↦ fun ω ↦ timeProcess τ 0 ω) :=
    node_isStronglyPredictable_const_in_time hc
  have hsub : Measurable[𝓕.predictable]
      (Function.uncurry (timeProcess τ) -
        Function.uncurry fun (_ : ℝ≥0) (ω : Ω) ↦ timeProcess τ 0 ω) :=
    hXmeas.sub hcpred.measurable
  change StronglyMeasurable[𝓕.predictable]
    (Function.uncurry fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω)
  convert hsub.stronglyMeasurable using 1
  funext p
  rcases p with ⟨t, ω⟩
  rfl

/-- The Lebesgue--Stieltjes measure of `timeProcess τ - timeProcess τ 0` is a unit mass at `τ` when
`0 < τ < ∞`, and zero otherwise. -/
private lemma node_pathMeasure_timeProcess_sub (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathMeasure (fun t ↦ timeProcess τ t ω - timeProcess τ 0 ω) =
      if 0 < τ ω ∧ τ ω < ⊤ then Measure.dirac ((τ ω).untopD 0) else 0 := by
  let x : ℝ≥0 → ℝ := fun t ↦ timeProcess τ t ω - timeProcess τ 0 ω
  let ν : Measure ℝ≥0 :=
    if 0 < τ ω ∧ τ ω < ⊤ then Measure.dirac ((τ ω).untopD 0) else 0
  have hmono : Monotone x := by
    intro s t hst
    exact sub_le_sub_right (node_timeProcess_mono τ ω hst) _
  have hrc : IsRightContinuous x := by
    intro a
    exact (node_timeProcess_isRightContinuous τ ω a).sub continuousWithinAt_const
  have hx0 : x 0 = 0 := by simp [x]
  have hIic : ∀ t : ℝ≥0, pathMeasure x (Set.Iic t) = ENNReal.ofReal (x t) := by
    intro t
    have hset : Set.Iic t = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 t := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hy
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hy⟩
      · rintro (rfl | ⟨_, hy⟩)
        · exact bot_le
        · exact hy
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 t) := by
      rw [Set.disjoint_left]
      intro y hy0 hy
      rw [Set.mem_singleton_iff] at hy0
      subst hy0
      exact lt_irrefl 0 hy.1
    rw [hset, measure_union hdisj measurableSet_Ioc]
    have hspec := pathMeasure_spec hmono hrc
    have hzero : pathMeasure x {0} = 0 := by
      rw [hspec.2.1 0, pathJump_zero]
      simp
    rw [hzero, zero_add, hspec.1 0 t, hx0, sub_zero]
  have hνIic : ∀ t : ℝ≥0, ν (Set.Iic t) = ENNReal.ofReal (x t) := by
    intro t
    by_cases h : 0 < τ ω ∧ τ ω < ⊤
    · have hne : τ ω ≠ ⊤ := ne_of_lt h.2
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
      have hsu : (τ ω).untopD 0 = s := by
        rw [← hs, WithTop.untopD_coe]
      have hsposW : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by
        rw [hs]
        exact h.1
      have hxt : x t = if (τ ω).untopD 0 ≤ t then (1 : ℝ) else 0 := by
        rw [show x t = timeProcess τ t ω - timeProcess τ 0 ω from rfl]
        rw [node_timeProcess_sub_apply, hsu, ← hs]
        by_cases hst : s ≤ t
        · have hcond : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
            ⟨hsposW, WithTop.coe_le_coe.mpr hst⟩
          rw [ite_eq_left hcond, ite_eq_left hst]
        · have hcond : ¬ ((0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) := by
            rintro ⟨_, hle⟩
            exact hst (WithTop.coe_le_coe.mp hle)
          rw [ite_eq_right hcond, ite_eq_right hst]
      have hνeq : ν = Measure.dirac ((τ ω).untopD 0) := by
        dsimp [ν]
        exact ite_eq_left h
      rw [hνeq]
      have hdirac := Measure.dirac_apply' ((τ ω).untopD 0) (s := Set.Iic t) measurableSet_Iic
      rw [hdirac, Set.indicator_apply]
      by_cases hst : (τ ω).untopD 0 ≤ t
      · have hmem : (τ ω).untopD 0 ∈ Set.Iic t := hst
        rw [ite_eq_left hmem, hxt, ite_eq_left hst]
        simp
      · have hmem : (τ ω).untopD 0 ∉ Set.Iic t := hst
        rw [ite_eq_right hmem, hxt, ite_eq_right hst]
        simp
    · have hxt : x t = 0 := by
        rw [show x t = timeProcess τ t ω - timeProcess τ 0 ω from rfl]
        rw [node_timeProcess_sub_apply]
        have hnot : ¬ ((0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) := by
          rintro ⟨hpos, hle⟩
          exact h ⟨hpos, lt_of_le_of_lt hle (WithTop.coe_lt_top t)⟩
        rw [ite_eq_right hnot]
      have hνeq : ν = 0 := by
        dsimp [ν]
        exact ite_eq_right h
      rw [hνeq, hxt]
      simp
  let C : Set (Set ℝ≥0) := Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)
  let B : ℕ → Set ℝ≥0 := fun n => Set.Iic ((n : ℕ) : ℝ≥0)
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    exact borel_eq_generateFrom_Iic ℝ≥0
  refine Measure.ext_of_generateFrom_of_iUnion (μ := pathMeasure x) (ν := ν) (C := C) (B := B)
    hgen isPiSystem_Iic ?_ ?_ ?_ ?_
  · ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, by exact_mod_cast hn⟩
  · intro n
    exact ⟨((n : ℕ) : ℝ≥0), rfl⟩
  · intro n
    rw [hIic]
    exact ENNReal.ofReal_ne_top
  · rintro s ⟨t, rfl⟩
    exact (hIic t).trans (hνIic t).symm

/-- `stieltjesLIntegral` against `timeProcess τ - timeProcess τ 0` evaluates at `τ` on
`{0 < τ < ∞}`. -/
private lemma node_stieltjesLIntegral_timeProcess_sub (V : ℝ≥0 → Ω → ℝ≥0∞)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesLIntegral V (fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω) ω =
      if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0 := by
  unfold stieltjesLIntegral
  rw [node_pathMeasure_timeProcess_sub]
  by_cases h : 0 < τ ω ∧ τ ω < ⊤
  · have hM : (if 0 < τ ω ∧ τ ω < ⊤ then Measure.dirac ((τ ω).untopD 0)
        else (0 : Measure ℝ≥0)) = Measure.dirac ((τ ω).untopD 0) := ite_eq_left h
    have hR : (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) =
        V ((τ ω).untopD 0) ω := ite_eq_left h
    rw [hM, hR]
    exact lintegral_dirac (α := ℝ≥0) ((τ ω).untopD 0) (fun t : ℝ≥0 => V t ω)
  · have hM : (if 0 < τ ω ∧ τ ω < ⊤ then Measure.dirac ((τ ω).untopD 0)
        else (0 : Measure ℝ≥0)) = 0 := ite_eq_right h
    have hR : (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) = 0 := ite_eq_right h
    rw [hM, hR]
    exact lintegral_zero_measure _

/-- The dual projection identity for the compensator of an optional time: for predictable `V ≥ 0`,
`E [V_τ ; 0 < τ < ∞] = E ∫ V dA`. -/
private lemma node_lintegral_stoppedValueWithTop_eq_stieltjesLIntegral [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ ω, (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) ∂P =
      ∫⁻ ω, stieltjesLIntegral V A ω ∂P := by
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω
  have hX'inc : IsIncreasingProcess 𝓕 X' := node_isIncreasingProcess_timeProcess_sub hτ
  have hX'int : HasLocallyIntegrableLimit 𝓕 P X' :=
    node_hasLocallyIntegrableLimit_timeProcess_sub hτ
  have hA' : IsCompensator 𝓕 P X' A := node_isCompensator_timeProcess_sub hτ hA
  have heq := (isCompensator_iff_lintegral_eq h𝓕 hX'inc hX'int hA.isIncreasingProcess
    hA.hasLocallyIntegrableLimit hA.isPredictable).mp hA' V hV
  rw [← heq]
  exact lintegral_congr fun ω => (node_stieltjesLIntegral_timeProcess_sub V τ ω).symm

/-- The predictable integral of a predictable `V ≥ 0` against a compensator is measurable. -/
private lemma node_measurable_stieltjesLIntegral {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    Measurable fun ω ↦ stieltjesLIntegral V A ω := by
  let κ : Kernel Ω ℝ≥0 := nodePathKernel A hA
  have : IsSFiniteKernel κ := nodeIsSFiniteKernel_pathKernel A hA
  have hVprod : Measurable (Function.uncurry V) :=
    hV.mono (node_predictable_le_product 𝓕) le_rfl
  exact hVprod.lintegral_kernel_prod_left (κ := κ)

/-- The jump process of a predictable increasing process is predictable. -/
private lemma node_measurable_pathJump {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hApred : IsStronglyPredictable 𝓕 A) :
    Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) := by
  have hAmeas : Measurable[𝓕.predictable] (Function.uncurry A) := hApred.measurable
  have hcad : ∀ ω, IsCadlag fun t ↦ A t ω := fun ω =>
    node_isCadlag_of_monotone_isRightContinuous (hA.mono ω) (hA.isRightContinuous ω)
  have hleft : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ Function.leftLim (fun s ↦ A s ω) t) :=
    node_measurable_leftLim_of_predictable hApred hcad
  have hsub : Measurable[𝓕.predictable]
      (Function.uncurry A -
        Function.uncurry fun t ω ↦ Function.leftLim (fun s ↦ A s ω) t) :=
    hAmeas.sub hleft
  convert hsub using 1
  funext p
  rcases p with ⟨t, ω⟩
  rfl

/-- The hitting time `nodeHittingTime ξ q` is below `t` iff `max q 0 ≤ A t`. -/
private lemma node_hittingTime_le_iff {ξ : Ω → Measure ℝ≥0} {A : ℝ≥0 → Ω → ℝ}
    (hmass : massProcess ξ = A) (hA : IsIncreasingProcess 𝓕 A) (q : ℚ) (t : ℝ≥0) (ω : Ω) :
    nodeHittingTime ξ q ω ≤ (t : WithTop ℝ≥0) ↔ max (q : ℝ) 0 ≤ A t ω := by
  let S : Set (ℝ≥0 × Ω) := {p | max (q : ℝ) 0 ≤ A p.1 p.2}
  have hdef : nodeHittingTime ξ q ω = debut S ω := by
    unfold nodeHittingTime debut
    congr 1
    ext p
    rw [hmass]
  rw [hdef]
  constructor
  · intro hle
    by_contra hnot
    have hlt : A t ω < max (q : ℝ) 0 := lt_of_not_ge hnot
    have hcont : Tendsto (fun u : ℝ≥0 ↦ A u ω) (𝓝[>] t) (𝓝 (A t ω)) :=
      hA.isRightContinuous ω t
    have hev : ∀ᶠ u in 𝓝[>] t, t < u ∧ A u ω < max (q : ℝ) 0 := by
      filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds hlt), self_mem_nhdsWithin]
        with u hAu htu
      exact ⟨htu, hAu⟩
    obtain ⟨u, htu, hAu⟩ := hev.exists
    have hltu : debut S ω < (u : WithTop ℝ≥0) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr htu)
    let S' : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s | (s, ω) ∈ S}
    have hne : S'.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      have htop : debut S ω = ⊤ := by
        change sInf S' = ⊤
        rw [hempty]
        simp
      rw [htop] at hltu
      exact absurd hltu (not_lt.mpr le_top)
    obtain ⟨a, haS', hau⟩ := exists_lt_of_csInf_lt hne hltu
    rcases haS' with ⟨s0, hs0, rfl⟩
    have hsu : s0 < u := WithTop.coe_lt_coe.mp hau
    have hqle : max (q : ℝ) 0 ≤ A s0 ω := hs0
    have hAsu : A s0 ω ≤ A u ω := hA.mono ω hsu.le
    exact not_lt_of_ge (hqle.trans hAsu) hAu
  · intro hqle
    have htS : (t, ω) ∈ S := hqle
    have hmem : (t : WithTop ℝ≥0) ∈
        (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s | (s, ω) ∈ S} :=
      ⟨t, htS, rfl⟩
    refine csInf_le ⟨0, ?_⟩ hmem
    rintro _ ⟨s, _, rfl⟩
    exact WithTop.coe_le_coe.mpr bot_le

/-- The hitting time of a rational level by a predictable increasing process is predictable. -/
private lemma node_isPredictableTime_hittingTime [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ξ : Ω → Measure ℝ≥0} {A : ℝ≥0 → Ω → ℝ}
    (hξ : IsTimeRandomMeasure ξ) (hmass : massProcess ξ = A)
    (hA : IsIncreasingProcess 𝓕 A) (hApred : IsStronglyPredictable 𝓕 A) (q : ℚ) :
    IsPredictableTime 𝓕 P (nodeHittingTime ξ q) := by
  have hξadapted : Adapted 𝓕 (massProcess ξ) := by
    rw [hmass]
    exact hA.adapted
  have hκstop : IsStoppingTime 𝓕 (nodeHittingTime ξ q) :=
    node_isStoppingTime_hittingTime h𝓕 hξ hξadapted q
  let S : Set (ℝ≥0 × Ω) := {p | max (q : ℝ) 0 ≤ A p.1 p.2}
  have hS : MeasurableSet[𝓕.predictable] S :=
    hApred.measurable measurableSet_Ici
  have hind : Measurable[𝓕.predictable] (S.indicator fun _ : ℝ≥0 × Ω => (1 : ℝ)) :=
    Measurable.indicator measurable_const hS
  have hEq : Function.uncurry (timeProcess (nodeHittingTime ξ q)) =
      S.indicator fun _ : ℝ≥0 × Ω => (1 : ℝ) := by
    funext p
    rcases p with ⟨t, ω⟩
    rw [Function.uncurry_apply_pair, node_timeProcess_apply]
    have hiff := node_hittingTime_le_iff hmass hA q t ω
    by_cases h : max (q : ℝ) 0 ≤ A t ω
    · rw [ite_eq_left (hiff.mpr h), Set.indicator_of_mem (show (t, ω) ∈ S from h)]
    · rw [ite_eq_right (fun hle => h (hiff.mp hle)),
        Set.indicator_of_notMem (show (t, ω) ∉ S from h)]
  have hstrong : IsStronglyPredictable 𝓕 (timeProcess (nodeHittingTime ξ q)) := by
    change StronglyMeasurable[𝓕.predictable]
      (Function.uncurry (timeProcess (nodeHittingTime ξ q)))
    rw [hEq]
    exact hind.stronglyMeasurable
  exact ((isPredictableTime_tfae h𝓕 hκstop).out 2 1).mp hstrong

/-- The graph of a predictable time is predictable. -/
private lemma node_measurableSet_predictable_timeGraph [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {σ : Ω → WithTop ℝ≥0} (hσpred : IsPredictableTime 𝓕 P σ) :
    MeasurableSet[𝓕.predictable] (timeGraph σ) := by
  have hσstop : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime h𝓕 hσpred
  have hLt : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | σ p.2 < p.1} := by
    rw [predictable_eq_generateFrom_Ioi_time]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨σ, hσstop, rfl⟩)
  have hXpred : IsStronglyPredictable 𝓕 (timeProcess σ) :=
    ((isPredictableTime_tfae h𝓕 hσstop).out 1 2).mp hσpred
  have hXmeas : Measurable[𝓕.predictable] (Function.uncurry (timeProcess σ)) := hXpred.measurable
  have hLe : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} := by
    have hEq : {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} =
        (Function.uncurry (timeProcess σ)) ⁻¹' {1} := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Function.uncurry_apply_pair, node_timeProcess_apply]
      constructor
      · intro h
        rw [ite_eq_left h]
      · intro h
        by_contra hnot
        rw [ite_eq_right hnot] at h
        norm_num at h
    rw [hEq]
    exact hXmeas (measurableSet_singleton 1)
  have hEq : timeGraph σ =
      {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} \ {p : ℝ≥0 × Ω | σ p.2 < p.1} := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [timeGraph, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨le_of_eq h, by rw [h]; exact lt_irrefl _⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (le_of_not_gt h2)
  rw [hEq]
  exact hLe.diff hLt

/-- The jump of a monotone path is nonnegative. -/
private lemma node_pathJump_nonneg {x : ℝ≥0 → ℝ} (hmono : Monotone x) (t : ℝ≥0) :
    0 ≤ pathJump x t := by
  rw [pathJump]
  exact sub_nonneg.mpr (hmono.leftLim_le le_rfl)

/-- `stoppedValueWithTop` at a finite time. -/
private lemma node_stoppedValueWithTop_coe {X : ℝ≥0 → Ω → ℝ} {e : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ω : Ω) (h : τ ω = (t : WithTop ℝ≥0)) :
    stoppedValueWithTop X e τ ω = X t ω := by
  simp only [stoppedValueWithTop, h, WithTop.map_coe, WithTop.untopD_coe]

/-- `stoppedValueWithTop` at `⊤`. -/
private lemma node_stoppedValueWithTop_top {X : ℝ≥0 → Ω → ℝ} {e : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (ω : Ω) (h : τ ω = ⊤) :
    stoppedValueWithTop X e τ ω = e ω := by
  simp only [stoppedValueWithTop, h, WithTop.map_top, WithTop.untopD_top]

/-- For a predictable time `σ`, the probability `P {σ = τ, 0 < τ < ∞}` equals the expectation of
`ΔA_σ ; σ < ∞`. -/
private lemma node_measure_eq_lintegral_pathJump [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    {σ : Ω → WithTop ℝ≥0} (hσpred : IsPredictableTime 𝓕 P σ) :
    P {ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤} =
      ∫⁻ ω, (if σ ω < ⊤ then
        ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((σ ω).untopD 0)) else 0) ∂P := by
  let G : Set (ℝ≥0 × Ω) := timeGraph σ
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => G.indicator (fun _ => 1) (t, ω)
  have hG : MeasurableSet[𝓕.predictable] G := node_measurableSet_predictable_timeGraph h𝓕 hσpred
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have h := Measurable.indicator
      (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hG
    convert h using 1
    funext p
    rcases p with ⟨t, ω⟩
    rfl
  have heq := node_lintegral_stoppedValueWithTop_eq_stieltjesLIntegral h𝓕 hτ hA hV
  let E : Set Ω := {ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤}
  have hσstop : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime h𝓕 hσpred
  have hEmeas : MeasurableSet E := by
    have hEq : MeasurableSet {ω | σ ω = τ ω} :=
      measurableSet_eq_fun hσstop.measurable' hτ.measurable'
    have hpos : MeasurableSet {ω | (0 : WithTop ℝ≥0) < τ ω} :=
      hτ.measurable' measurableSet_Ioi
    have hfin : MeasurableSet {ω | τ ω < ⊤} :=
      hτ.measurable' measurableSet_Iio
    have hEeq : E = {ω | σ ω = τ ω} ∩ ({ω | (0 : WithTop ℝ≥0) < τ ω} ∩ {ω | τ ω < ⊤}) := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEeq]
    exact hEq.inter (hpos.inter hfin)
  have hLHS : (fun ω => if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : 0 < τ ω ∧ τ ω < ⊤
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h.2)
      have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
      have hτeq : τ ω = (s : WithTop ℝ≥0) := hs.symm
      rw [ite_eq_left h, hsu]
      dsimp [V, G]
      by_cases hσs : σ ω = (s : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (show (s, ω) ∈ timeGraph σ from hσs)]
        have hωE : ω ∈ E := by
          simp only [E, Set.mem_ofPred_eq]
          exact ⟨hσs.trans hτeq.symm, h.1, h.2⟩
        rw [Set.indicator_of_mem hωE]
      · rw [Set.indicator_of_notMem (show (s, ω) ∉ timeGraph σ from hσs)]
        have hωE : ω ∉ E := by
          simp only [E, Set.mem_ofPred_eq]
          rintro ⟨heqσ, _, _⟩
          exact hσs (by rw [heqσ, hτeq])
        rw [Set.indicator_of_notMem hωE]
    · have hωE : ω ∉ E := by
        simp only [E, Set.mem_ofPred_eq]
        rintro ⟨_, h1, h2⟩
        exact h ⟨h1, h2⟩
      rw [ite_eq_right h, Set.indicator_of_notMem hωE]
  have hRHS : ∀ ω, stieltjesLIntegral V A ω =
      if σ ω < ⊤ then ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((σ ω).untopD 0)) else 0 := by
    intro ω
    unfold stieltjesLIntegral
    have hVeq : (fun t : ℝ≥0 => V t ω) =
        (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
      funext t
      dsimp [V, G]
      by_cases h : σ ω = (t : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (show (t, ω) ∈ timeGraph σ from h)]
        exact (ite_eq_left h).symm
      · rw [Set.indicator_of_notMem (show (t, ω) ∉ timeGraph σ from h)]
        exact (ite_eq_right h).symm
    rw [hVeq]
    have hspec := pathMeasure_spec (hA.isIncreasingProcess.mono ω)
      (hA.isIncreasingProcess.isRightContinuous ω)
    by_cases h : σ ω < ⊤
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
      have hsu : (σ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
      have hfun : (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) =
          ({s} : Set ℝ≥0).indicator (1 : ℝ≥0 → ℝ≥0∞) := by
        funext t
        rw [Set.indicator_apply]
        by_cases hts : t = s
        · rw [hts]
          have hσs : σ ω = (s : WithTop ℝ≥0) := hs.symm
          rw [ite_eq_left hσs]
          simp
        · have hσt : σ ω ≠ (t : WithTop ℝ≥0) := by
            intro heq
            apply hts
            have : (s : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by rw [hs, heq]
            exact (WithTop.coe_eq_coe.mp this).symm
          rw [ite_eq_right hσt]
          have hnot : t ∉ ({s} : Set ℝ≥0) := by
            simpa [Set.mem_singleton_iff] using hts
          rw [ite_eq_right hnot]
      rw [hfun, lintegral_indicator_one (measurableSet_singleton s), ite_eq_left h, hsu]
      exact hspec.2.1 s
    · have htop : σ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
      have hfun : (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) =
          fun _ => 0 := by
        funext t
        have : σ ω ≠ (t : WithTop ℝ≥0) := by
          rw [htop]
          exact WithTop.top_ne_coe
        rw [ite_eq_right this]
      rw [hfun]
      change (∫⁻ t : ℝ≥0, (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) t
          ∂pathMeasure (fun t => A t ω)) = _
      rw [lintegral_zero, ite_eq_right h]
  calc
    P E = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
      (lintegral_indicator_one hEmeas).symm
    _ = ∫⁻ ω, (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) ∂P := by
      rw [hLHS]
    _ = ∫⁻ ω, stieltjesLIntegral V A ω ∂P := heq
    _ = ∫⁻ ω, (if σ ω < ⊤ then
        ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((σ ω).untopD 0)) else 0) ∂P :=
      lintegral_congr hRHS

/-- For a predictable time `σ`, the graph of `σ` intersected with `{ΔA = 0}` has zero `P`-measure
at `τ` on finite positive times. -/
private lemma node_measure_delta_zero_of_predictable [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    {σ : Ω → WithTop ℝ≥0} (hσpred : IsPredictableTime 𝓕 P σ) :
    P {ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} = 0 := by
  have hσstop : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime h𝓕 hσpred
  have hG : MeasurableSet[𝓕.predictable] (timeGraph σ) :=
    node_measurableSet_predictable_timeGraph h𝓕 hσpred
  have hJmeas : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
    node_measurable_pathJump hA.isIncreasingProcess hA.isPredictable
  have hJ0 : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} :=
    hJmeas (measurableSet_singleton (0 : ℝ))
  have hGJ : MeasurableSet[𝓕.predictable]
      (timeGraph σ ∩ {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0}) :=
    hG.inter hJ0
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω =>
    (timeGraph σ ∩ {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0}).indicator
      (fun _ => 1) (t, ω)
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have h := Measurable.indicator
      (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hGJ
    convert h using 1
    funext p
    rcases p with ⟨t, ω⟩
    rfl
  have heq := node_lintegral_stoppedValueWithTop_eq_stieltjesLIntegral h𝓕 hτ hA hV
  let E : Set Ω := {ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
    pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0}
  have hEmeas : MeasurableSet E := by
    have hEq : MeasurableSet {ω | σ ω = τ ω} :=
      measurableSet_eq_fun hσstop.measurable' hτ.measurable'
    have hpos : MeasurableSet {ω | (0 : WithTop ℝ≥0) < τ ω} :=
      hτ.measurable' measurableSet_Ioi
    have hfin : MeasurableSet {ω | τ ω < ⊤} :=
      hτ.measurable' measurableSet_Iio
    have hsv : Measurable[𝓕.strictPast τ]
        (stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t) (fun _ => (0 : ℝ)) τ) :=
      measurable_strictPast_stoppedValueWithTop hJmeas hτ (0 : ℝ)
    have hle : 𝓕.strictPast τ ≤ hτ.ambientSpace :=
      (measurableSet_strictPast_inter_lt hτ hτ).2
    have hJamb : MeasurableSet[hτ.ambientSpace]
        {ω | stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t)
          (fun _ => (0 : ℝ)) τ ω = 0} :=
      hle _ (hsv (measurableSet_singleton (0 : ℝ)))
    have hJ0m : MeasurableSet {ω | pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} := by
      convert hJamb.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      by_cases h : τ ω < ⊤
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
        have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
        have hτeq : τ ω = (s : WithTop ℝ≥0) := hs.symm
        rw [node_stoppedValueWithTop_coe ω hτeq]
        simp [hsu]
      · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
        rw [node_stoppedValueWithTop_top ω htop, htop, WithTop.untopD_top, pathJump_zero]
    have hEeq : E = {ω | σ ω = τ ω} ∩ ({ω | (0 : WithTop ℝ≥0) < τ ω} ∩
        ({ω | τ ω < ⊤} ∩ {ω | pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0})) := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEeq]
    exact hEq.inter (hpos.inter (hfin.inter hJ0m))
  have hLHS : (fun ω => if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : 0 < τ ω ∧ τ ω < ⊤
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h.2)
      have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
      have hτeq : τ ω = (s : WithTop ℝ≥0) := hs.symm
      rw [ite_eq_left h, hsu]
      dsimp [V]
      have hmem_iff : (s, ω) ∈
          timeGraph σ ∩ {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} ↔
          σ ω = τ ω ∧ pathJump (fun s ↦ A s ω) s = 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          change σ ω = ((s : ℝ≥0) : WithTop ℝ≥0) at h1
          rw [h1, hτeq]
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          change σ ω = ((s : ℝ≥0) : WithTop ℝ≥0)
          rw [h1, hτeq]
      have hE_iff : ω ∈ E ↔ σ ω = τ ω ∧ pathJump (fun s ↦ A s ω) s = 0 := by
        simp only [E, Set.mem_ofPred_eq, hsu]
        constructor
        · rintro ⟨h1, _, _, h4⟩
          exact ⟨h1, h4⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h.1, h.2, h2⟩
      by_cases hcond : σ ω = τ ω ∧ pathJump (fun s ↦ A s ω) s = 0
      · rw [Set.indicator_of_mem (hmem_iff.mpr hcond),
          Set.indicator_of_mem (hE_iff.mpr hcond)]
      · rw [Set.indicator_of_notMem (fun hh => hcond (hmem_iff.mp hh)),
          Set.indicator_of_notMem (fun hh => hcond (hE_iff.mp hh))]
    · have hωE : ω ∉ E := by
        simp only [E, Set.mem_ofPred_eq]
        rintro ⟨_, h1, h2, _⟩
        exact h ⟨h1, h2⟩
      rw [ite_eq_right h, Set.indicator_of_notMem hωE]
  have hRHS : ∀ ω, stieltjesLIntegral V A ω = 0 := by
    intro ω
    unfold stieltjesLIntegral
    have hVeq : (fun t : ℝ≥0 => V t ω) =
        (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) ∧
          pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) := by
      funext t
      dsimp [V]
      by_cases h : σ ω = (t : WithTop ℝ≥0) ∧ pathJump (fun s ↦ A s ω) t = 0
      · have hmem : (t, ω) ∈
            timeGraph σ ∩ {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} :=
          ⟨h.1, h.2⟩
        rw [Set.indicator_of_mem hmem]
        exact (ite_eq_left h).symm
      · have hnotmem : (t, ω) ∉
            timeGraph σ ∩ {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} :=
          fun hh => h ⟨hh.1, hh.2⟩
        rw [Set.indicator_of_notMem hnotmem]
        exact (ite_eq_right h).symm
    rw [hVeq]
    have hspec := pathMeasure_spec (hA.isIncreasingProcess.mono ω)
      (hA.isIncreasingProcess.isRightContinuous ω)
    by_cases h : σ ω < ⊤
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
      by_cases hj : pathJump (fun s ↦ A s ω) s = 0
      · have hfun : (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) ∧
            pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) =
            ({s} : Set ℝ≥0).indicator (1 : ℝ≥0 → ℝ≥0∞) := by
          funext t
          rw [Set.indicator_apply]
          by_cases hts : t = s
          · rw [hts]
            have hσs : σ ω = (s : WithTop ℝ≥0) := hs.symm
            rw [ite_eq_left ⟨hσs, hj⟩]
            simp
          · have hσt : σ ω ≠ (t : WithTop ℝ≥0) := by
              intro heq
              apply hts
              have : (s : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by rw [hs, heq]
              exact (WithTop.coe_eq_coe.mp this).symm
            rw [ite_eq_right (fun hh => hσt hh.1)]
            have hnot : t ∉ ({s} : Set ℝ≥0) := by
              simpa [Set.mem_singleton_iff] using hts
            rw [ite_eq_right hnot]
        rw [hfun, lintegral_indicator_one (measurableSet_singleton s), hspec.2.1 s, hj]
        simp
      · have hzero : (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) ∧
            pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
          funext t
          by_cases hts : t = s
          · rw [hts]
            have hσs : σ ω = (s : WithTop ℝ≥0) := hs.symm
            rw [ite_eq_right (fun hh => hj hh.2)]
          · have hσt : σ ω ≠ (t : WithTop ℝ≥0) := by
              intro heq
              apply hts
              have : (s : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by rw [hs, heq]
              exact (WithTop.coe_eq_coe.mp this).symm
            rw [ite_eq_right (fun hh => hσt hh.1)]
        rw [hzero]
        exact lintegral_zero
    · have htop : σ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
      have hfun : (fun t : ℝ≥0 => if σ ω = (t : WithTop ℝ≥0) ∧
            pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
        funext t
        have hσt : σ ω ≠ (t : WithTop ℝ≥0) := by
          rw [htop]
          exact WithTop.top_ne_coe
        rw [ite_eq_right (fun hh => hσt hh.1)]
      rw [hfun]
      exact lintegral_zero
  calc
    P E = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
      (lintegral_indicator_one hEmeas).symm
    _ = ∫⁻ ω, (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) ∂P := by
      rw [hLHS]
    _ = ∫⁻ ω, stieltjesLIntegral V A ω ∂P := heq
    _ = 0 := by simp [hRHS]

/-- The compensator's path measure has no atom off the jump set, so the `{ΔA = 0}` integral is the
mass of the complement of the atoms. -/
private lemma node_lintegral_pathJump_zero_eq_atoms_compl {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (hmass : massProcess ξ = A) (hApred : IsStronglyPredictable 𝓕 A) (ω : Ω) :
    stieltjesLIntegral
        (fun t ω ↦ if pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) A ω =
      ξ ω (Measure.atoms (ξ ω))ᶜ := by
  have hJpred := node_measurable_pathJump hA hApred
  have hJprod : Measurable (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
    hJpred.mono (node_predictable_le_product 𝓕) le_rfl
  have hJω : Measurable fun t : ℝ≥0 ↦ pathJump (fun s ↦ A s ω) t :=
    hJprod.comp (measurable_id.prodMk measurable_const)
  have hSmeas : MeasurableSet {t : ℝ≥0 | pathJump (fun s ↦ A s ω) t = 0} :=
    hJω (measurableSet_singleton (0 : ℝ))
  have hpm : pathMeasure (fun t ↦ A t ω) = ξ ω := by
    have hξadapted : Adapted 𝓕 (massProcess ξ) := by
      rw [hmass]
      exact hA.adapted
    have h2 := (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ hξ hξadapted).2
    have := h2 ω
    simpa only [hmass] using this
  unfold stieltjesLIntegral
  have hfun : (fun t : ℝ≥0 =>
        if pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0) =
      ({t : ℝ≥0 | pathJump (fun s ↦ A s ω) t = 0}.indicator
        (1 : ℝ≥0 → ℝ≥0∞)) := by
    funext t
    rw [Set.indicator_apply]
    by_cases h : pathJump (fun s ↦ A s ω) t = 0 <;> simp [h]
  rw [hfun, lintegral_indicator_one hSmeas, hpm]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Measure.atoms]
  have hfin : ξ ω {t} < ⊤ :=
    (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded Bornology.isBounded_singleton
  have hjump : pathJump (fun s ↦ A s ω) t = (ξ ω {t}).toReal := by
    have := node_pathJump_massProcess hξ t ω
    simpa only [hmass] using this
  rw [hjump]
  constructor
  · intro hzero hpos
    have hposr : 0 < (ξ ω {t}).toReal := ENNReal.toReal_pos hpos.ne' (ne_of_lt hfin)
    rw [hzero] at hposr
    exact (lt_irrefl 0) hposr
  · intro hnotpos
    have hzero : ξ ω {t} = 0 := le_antisymm (le_of_not_gt hnotpos) bot_le
    rw [hzero]
    simp

/-- `P {0 < τ < ∞, ΔA_τ = 0}` is the expectation of the non-atomic mass of the compensator's path
measure. -/
private lemma node_measure_pathJump_zero_eq_atoms_compl [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hmass : massProcess ξ = A) :
    P {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} =
      ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P := by
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω =>
    if pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0
  have hJmeas : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
    node_measurable_pathJump hA.isIncreasingProcess hA.isPredictable
  have hJ0 : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} :=
    hJmeas (measurableSet_singleton (0 : ℝ))
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have h := Measurable.indicator
      (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hJ0
    convert h using 1
    funext p
    rcases p with ⟨t, ω⟩
    dsimp [V]
    by_cases h : pathJump (fun s ↦ A s ω) t = 0
    · rw [Set.indicator_of_mem (show (t, ω) ∈
          {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} from h)]
      exact ite_eq_left h
    · rw [Set.indicator_of_notMem (show (t, ω) ∉
          {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} from h)]
      exact ite_eq_right h
  have heq := node_lintegral_stoppedValueWithTop_eq_stieltjesLIntegral h𝓕 hτ hA hV
  let E : Set Ω := {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
    pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0}
  have hEmeas : MeasurableSet E := by
    have hpos : MeasurableSet {ω | (0 : WithTop ℝ≥0) < τ ω} :=
      hτ.measurable' measurableSet_Ioi
    have hfin : MeasurableSet {ω | τ ω < ⊤} :=
      hτ.measurable' measurableSet_Iio
    have hsv : Measurable[𝓕.strictPast τ]
        (stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t) (fun _ => (0 : ℝ)) τ) :=
      measurable_strictPast_stoppedValueWithTop hJmeas hτ (0 : ℝ)
    have hle : 𝓕.strictPast τ ≤ hτ.ambientSpace :=
      (measurableSet_strictPast_inter_lt hτ hτ).2
    have hJamb : MeasurableSet[hτ.ambientSpace]
        {ω | stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t)
          (fun _ => (0 : ℝ)) τ ω = 0} :=
      hle _ (hsv (measurableSet_singleton (0 : ℝ)))
    have hJ0m : MeasurableSet {ω | pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} := by
      convert hJamb.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      by_cases h : τ ω < ⊤
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
        have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
        have hτeq : τ ω = (s : WithTop ℝ≥0) := hs.symm
        rw [node_stoppedValueWithTop_coe ω hτeq]
        simp [hsu]
      · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
        rw [node_stoppedValueWithTop_top ω htop, htop, WithTop.untopD_top, pathJump_zero]
    have hEeq : E = ({ω | (0 : WithTop ℝ≥0) < τ ω} ∩ {ω | τ ω < ⊤}) ∩
        {ω | pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hEeq]
    exact (hpos.inter hfin).inter hJ0m
  have hLHS : (fun ω => if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) =
      E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : 0 < τ ω ∧ τ ω < ⊤
    · rw [ite_eq_left h]
      dsimp [V]
      by_cases hj : pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0
      · rw [ite_eq_left hj]
        have hωE : ω ∈ E := ⟨h.1, h.2, hj⟩
        rw [Set.indicator_of_mem hωE]
      · rw [ite_eq_right hj]
        have hωE : ω ∉ E := by
          simp only [E, Set.mem_ofPred_eq]
          rintro ⟨_, _, hh⟩
          exact hj hh
        rw [Set.indicator_of_notMem hωE]
    · have hωE : ω ∉ E := by
        simp only [E, Set.mem_ofPred_eq]
        rintro ⟨h1, h2, _⟩
        exact h ⟨h1, h2⟩
      rw [ite_eq_right h, Set.indicator_of_notMem hωE]
  have hRHS : (fun ω => stieltjesLIntegral V A ω) =
      fun ω => ξ ω (Measure.atoms (ξ ω))ᶜ := by
    funext ω
    exact node_lintegral_pathJump_zero_eq_atoms_compl hA.isIncreasingProcess hξ hmass
      hA.isPredictable ω
  calc
    P E = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
      (lintegral_indicator_one hEmeas).symm
    _ = ∫⁻ ω, (if 0 < τ ω ∧ τ ω < ⊤ then V ((τ ω).untopD 0) ω else 0) ∂P := by
      rw [hLHS]
    _ = ∫⁻ ω, stieltjesLIntegral V A ω ∂P := heq
    _ = ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P := by rw [hRHS]

omit [IsProbabilityMeasure P] in
/-- For a time random measure, being a.s. purely atomic is equivalent to the vanishing of the
expected non-atomic mass. -/
private lemma node_ae_isPurelyAtomic_iff_lintegral_atoms_compl_eq_zero
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hmass : massProcess ξ = A)
    (hApred : IsStronglyPredictable 𝓕 A) :
    (∀ᵐ ω ∂P, (ξ ω).IsPurelyAtomic) ↔
      ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P = 0 := by
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω =>
    if pathJump (fun s ↦ A s ω) t = 0 then (1 : ℝ≥0∞) else 0
  have hJmeas : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
    node_measurable_pathJump hA hApred
  have hJ0 : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} :=
    hJmeas (measurableSet_singleton (0 : ℝ))
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have h := Measurable.indicator
      (measurable_const : Measurable[𝓕.predictable] fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) hJ0
    convert h using 1
    funext p
    rcases p with ⟨t, ω⟩
    dsimp [V]
    by_cases h : pathJump (fun s ↦ A s ω) t = 0
    · rw [Set.indicator_of_mem (show (t, ω) ∈
          {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} from h)]
      exact ite_eq_left h
    · rw [Set.indicator_of_notMem (show (t, ω) ∉
          {p : ℝ≥0 × Ω | pathJump (fun s ↦ A s p.2) p.1 = 0} from h)]
      exact ite_eq_right h
  have hgmeas : Measurable fun ω => ξ ω (Measure.atoms (ξ ω))ᶜ := by
    have hEq : (fun ω => ξ ω (Measure.atoms (ξ ω))ᶜ) =
        fun ω => stieltjesLIntegral V A ω := by
      funext ω
      exact (node_lintegral_pathJump_zero_eq_atoms_compl hA hξ hmass hApred ω).symm
    rw [hEq]
    exact node_measurable_stieltjesLIntegral hA hV
  rw [lintegral_eq_zero_iff hgmeas]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact hω
  · intro h
    filter_upwards [h] with ω hω
    exact hω

/-- The constant time `⊤` is a stopping time. -/
private lemma node_isStoppingTime_top (𝓕 : Filtration ℝ≥0 m) :
    IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
  intro t
  have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr (WithTop.coe_lt_top t)
  rw [hset]
  exact @MeasurableSet.empty Ω (𝓕 t)

/-- The constant time `⊤` is totally inaccessible. -/
private lemma node_isTotallyInaccessibleTime_top (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsTotallyInaccessibleTime 𝓕 P (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
  refine ⟨node_isStoppingTime_top 𝓕, fun σ _ => ?_⟩
  have hset : {ω : Ω | σ ω = ⊤ ∧ (⊤ : WithTop ℝ≥0) < ⊤} = ∅ := by
    ext ω
    simp
  rw [hset]
  exact measure_empty

/-- Restricting a random time to `{τ < ⊤}` leaves it unchanged. -/
private lemma node_restrictTime_lt_top_eq (τ : Ω → WithTop ℝ≥0) :
    restrictTime τ {ω | τ ω < ⊤} = τ := by
  funext ω
  by_cases h : τ ω < ⊤
  · dsimp [restrictTime]
    exact ite_eq_left h
  · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
    dsimp [restrictTime]
    rw [ite_eq_right h, htop]

/-- Restricting a random time to the complement of `{τ < ⊤}` gives the constant time `⊤`. -/
private lemma node_restrictTime_lt_top_compl_eq (τ : Ω → WithTop ℝ≥0) :
    restrictTime τ {ω | τ ω < ⊤}ᶜ = fun _ : Ω ↦ (⊤ : WithTop ℝ≥0) := by
  funext ω
  unfold restrictTime
  by_cases h : τ ω < ⊤
  · have hnot : ω ∉ ({ω' : Ω | τ ω' < ⊤}ᶜ) := by
      intro hc
      exact hc h
    rw [ite_eq_right hnot]
  · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
    have hmem : ω ∈ ({ω' : Ω | τ ω' < ⊤}ᶜ) := h
    rw [ite_eq_left hmem, htop]

/-- If `τ` is accessible, then `P {0 < τ < ∞, ΔA_τ = 0} = 0`. -/
private lemma node_measure_pathJump_zero_of_isAccessibleTime [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    (hacc : IsAccessibleTime 𝓕 P τ) :
    P {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} = 0 := by
  let A0 : Set Ω := {ω | τ ω < ⊤}
  have hA0 : MeasurableSet[hτ.ambientSpace] A0 :=
    node_measurableSet_lt_top_ambientSpace hτ
  have hresA0 : restrictTime τ A0 = τ := node_restrictTime_lt_top_eq τ
  have hresA0c : restrictTime τ A0ᶜ = fun _ : Ω ↦ (⊤ : WithTop ℝ≥0) :=
    node_restrictTime_lt_top_compl_eq τ
  have hAccA0 : IsAccessibleTime 𝓕 P (restrictTime τ A0) := by
    rw [hresA0]
    exact hacc
  have hTI : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ A0ᶜ) := by
    rw [hresA0c]
    exact node_isTotallyInaccessibleTime_top 𝓕 P
  obtain ⟨σ, hσpred, hcover⟩ :=
    exists_isPredictableTime_timeGraph_subset h𝓕 hτ hA0 (Set.Subset.refl _) hAccA0 hTI
  have hzero_n : ∀ n, P {ω | σ n ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} = 0 :=
    fun n => node_measure_delta_zero_of_predictable h𝓕 hτ hA (hσpred n)
  have hNnull : P {ω | ¬ (∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime τ A0) →
      (t, ω) ∈ ⋃ n, timeGraph (σ n))} = 0 := ae_iff.mp hcover
  have hsub : {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
        pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} ⊆
      {ω | ¬ (∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime τ A0) →
        (t, ω) ∈ ⋃ n, timeGraph (σ n))} ∪
      ⋃ n, {ω | σ n ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
        pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} := by
    intro ω hω
    by_cases hgood : ∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime τ A0) →
        (t, ω) ∈ ⋃ n, timeGraph (σ n)
    · right
      have hfin : τ ω < ⊤ := hω.2.1
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
      have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
      have hmem : (s, ω) ∈ timeGraph (restrictTime τ A0) := by
        show restrictTime τ A0 ω = (s : WithTop ℝ≥0)
        rw [hresA0]
        exact hs.symm
      have hcov_s := hgood s hmem
      rw [Set.mem_iUnion] at hcov_s
      obtain ⟨n, hn⟩ := hcov_s
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hσn : σ n ω = (s : WithTop ℝ≥0) := by
        simpa [timeGraph] using hn
      have hσeq : σ n ω = τ ω := by rw [hσn, hs]
      exact ⟨hσeq, hω.1, hω.2.1, hω.2.2⟩
    · exact Or.inl hgood
  refine measure_mono_null hsub (measure_union_null hNnull ?_)
  exact measure_iUnion_null fun n => hzero_n n

/-- If `P {0 < τ < ∞, ΔA_τ = 0} = 0`, then `τ` is accessible. -/
private lemma node_isAccessibleTime_of_measure_pathJump_zero [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A)
    (hzero : P {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} = 0) :
    IsAccessibleTime 𝓕 P τ := by
  refine ⟨hτ, fun σ hσ => ?_⟩
  let ξ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
  have hξtrm := isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA.isIncreasingProcess
  have hξ : IsTimeRandomMeasure ξ := hξtrm.1
  have hmass : massProcess ξ = A := hξtrm.2
  have hκpred : ∀ q : ℚ, IsPredictableTime 𝓕 P (nodeHittingTime ξ q) :=
    fun q => node_isPredictableTime_hittingTime h𝓕 hξ hmass hA.isIncreasingProcess
      hA.isPredictable q
  have hzero0 : P {ω | (0 : WithTop ℝ≥0) = σ ω ∧ σ ω < ⊤} = 0 :=
    hσ.measure_eq_zero (fun _ : Ω => (0 : WithTop ℝ≥0))
      (isPredictableTime_const 𝓕 P (0 : WithTop ℝ≥0))
  have hzeroq : ∀ q : ℚ, P {ω | nodeHittingTime ξ q ω = σ ω ∧ σ ω < ⊤} = 0 :=
    fun q => hσ.measure_eq_zero (nodeHittingTime ξ q) (hκpred q)
  have hsub : {ω | σ ω = τ ω ∧ τ ω < ⊤} ⊆
      {ω | (0 : WithTop ℝ≥0) = σ ω ∧ σ ω < ⊤} ∪
      ({ω | 0 < τ ω ∧ τ ω < ⊤ ∧
        pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} ∪
       ⋃ q : ℚ, {ω | nodeHittingTime ξ q ω = σ ω ∧ σ ω < ⊤}) := by
    intro ω hω
    have hστ : σ ω = τ ω := hω.1
    have hτfin : τ ω < ⊤ := hω.2
    have hσfin : σ ω < ⊤ := by rw [hστ]; exact hτfin
    by_cases hτ0 : τ ω = (0 : WithTop ℝ≥0)
    · left
      refine ⟨?_, hσfin⟩
      rw [hστ, hτ0]
    · right
      have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne bot_le (Ne.symm hτ0)
      by_cases hj : pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0
      · left
        exact ⟨hpos, hτfin, hj⟩
      · right
        have hjpos : 0 < pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) :=
          lt_of_le_of_ne (node_pathJump_nonneg (hA.isIncreasingProcess.mono ω) _) (Ne.symm hj)
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hτfin)
        have hsu : (τ ω).untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
        have hjump : pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) =
            (ξ ω {(τ ω).untopD 0}).toReal := by
          have h := node_pathJump_massProcess hξ ((τ ω).untopD 0) ω
          simpa only [hmass] using h
        have hjpos' : 0 < (ξ ω {s}).toReal := by
          rw [← hsu, ← hjump]
          exact hjpos
        have hξpos : 0 < ξ ω {s} := (ENNReal.toReal_pos_iff.mp hjpos').1
        obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hξ hξpos
        refine Set.mem_iUnion.mpr ⟨q, ?_⟩
        have hκeq : nodeHittingTime ξ q ω = τ ω := by
          rw [hq]
          calc (s : WithTop ℝ≥0) = (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by rw [hsu]
            _ = τ ω := by rw [hsu, hs]
        exact ⟨by rw [hκeq, ← hστ], hσfin⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null hzero0 (measure_union_null hzero (measure_iUnion_null hzeroq))

/-- [kallenberg2021], Corollary 10.18 (ii): an optional time `τ` with compensator `A` is accessible
iff `A` is almost surely purely discontinuous, that is, its Lebesgue–Stieltjes measure is purely
atomic. -/
theorem isAccessibleTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsAccessibleTime 𝓕 P τ ↔ ∀ᵐ ω ∂P, (pathMeasure fun t ↦ A t ω).IsPurelyAtomic := by
  let ξ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
  have hξtrm := isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA.isIncreasingProcess
  have hξ : IsTimeRandomMeasure ξ := hξtrm.1
  have hmass : massProcess ξ = A := hξtrm.2
  have hP0 : P {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
      pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} =
      ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P :=
    node_measure_pathJump_zero_eq_atoms_compl h𝓕 hτ hA hξ hmass
  have hPA := node_ae_isPurelyAtomic_iff_lintegral_atoms_compl_eq_zero
    (P := P) (𝓕 := 𝓕) hA.isIncreasingProcess hξ hmass hA.isPredictable
  constructor
  · intro hacc
    have hz := node_measure_pathJump_zero_of_isAccessibleTime h𝓕 hτ hA hacc
    have hint : ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P = 0 := by
      rw [← hP0, hz]
    exact hPA.mpr hint
  · intro hpa
    have hint : ∫⁻ ω, ξ ω (Measure.atoms (ξ ω))ᶜ ∂P = 0 := hPA.mp hpa
    have hz : P {ω | 0 < τ ω ∧ τ ω < ⊤ ∧
        pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} = 0 := by
      rw [hP0, hint]
    exact node_isAccessibleTime_of_measure_pathJump_zero h𝓕 hτ hA hz

/-- [kallenberg2021], Corollary 10.18 (iv): for an optional time `τ > 0` with compensator `A`, the
accessible part of `τ` is `τ_D`, where `D = {ΔA_τ > 0, τ < ∞}`. In the sense of Proposition 10.4:
`D` belongs to `𝓕_τ`, `τ_D` is accessible, and `τ` is totally inaccessible off `D`. For the time
`0`, see `compensator_zero_time_counterexample`. -/
theorem isAccessibleTime_restrictTime_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hpos : ∀ᵐ ω ∂P, 0 < τ ω) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) {D : Set Ω}
    (hD : D = {ω | ∃ t : ℝ≥0, τ ω = t ∧ 0 < pathJump (fun s ↦ A s ω) t}) :
    MeasurableSet[hτ.ambientSpace] D ∧ D ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime τ D) ∧ IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Dᶜ) := by
  let ξ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
  have hξtrm := isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA.isIncreasingProcess
  have hξ : IsTimeRandomMeasure ξ := hξtrm.1
  have hmass : massProcess ξ = A := hξtrm.2
  have hξadapted : Adapted 𝓕 (massProcess ξ) := by
    rw [hmass]
    exact hA.isIncreasingProcess.adapted
  have hpath : ∀ (t : ℝ≥0) (ω : Ω),
      pathJump (fun s ↦ A s ω) t = (ξ ω {t}).toReal := by
    intro t ω
    have h := node_pathJump_massProcess hξ t ω
    simpa only [hmass] using h
  have hD_iff : ∀ ω, ω ∈ D ↔ 0 < pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) := by
    intro ω
    rw [hD]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, hj⟩
      have hsu : (τ ω).untopD 0 = t := by rw [ht, WithTop.untopD_coe]
      rwa [hsu]
    · intro hj
      cases htm : τ ω with
      | top =>
        rw [htm] at hj
        simp [WithTop.untopD_top, pathJump_zero] at hj
      | coe s =>
        refine ⟨s, rfl, ?_⟩
        have hsu : (τ ω).untopD 0 = s := by rw [htm, WithTop.untopD_coe]
        rwa [hsu] at hj
  let f : Ω → ℝ := fun ω => if τ ω < ⊤ then (ξ ω {(τ ω).untopD 0}).toReal else 0
  have hf : Measurable[hτ.ambientSpace] f :=
    node_measurable_atomMass_stoppingTime hξ hξadapted hτ
  have hDpre : D = f ⁻¹' Set.Ioi 0 := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, f]
    rw [hD_iff ω]
    by_cases hfin : τ ω < ⊤
    · simp only [hfin, ite_true]
      have hjump := hpath ((τ ω).untopD 0) ω
      rw [hjump]
    · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp hfin)
      simp only [hfin, ite_false]
      constructor
      · intro hj
        rw [htop, WithTop.untopD_top, pathJump_zero] at hj
        exact hj
      · intro h
        exact absurd h (lt_irrefl 0)
  have hDmeas : MeasurableSet[hτ.ambientSpace] D := by
    rw [hDpre]
    exact hf measurableSet_Ioi
  have hDsub : D ⊆ {ω | τ ω < ⊤} := by
    intro ω hω
    by_contra hnot
    have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    have hj := (hD_iff ω).mp hω
    rw [htop] at hj
    simp [WithTop.untopD_top, pathJump_zero] at hj
  have hκpred : ∀ q : ℚ, IsPredictableTime 𝓕 P (nodeHittingTime ξ q) :=
    fun q => node_isPredictableTime_hittingTime h𝓕 hξ hmass hA.isIncreasingProcess
      hA.isPredictable q
  have hrestD_stop : IsStoppingTime 𝓕 (restrictTime τ D) :=
    isStoppingTime_restrictTime hτ hDmeas
  have haccD : IsAccessibleTime 𝓕 P (restrictTime τ D) := by
    refine ⟨hrestD_stop, fun σ hσ => ?_⟩
    have hzeroq : ∀ q : ℚ, P {ω | nodeHittingTime ξ q ω = σ ω ∧ σ ω < ⊤} = 0 :=
      fun q => hσ.measure_eq_zero (nodeHittingTime ξ q) (hκpred q)
    have hsub : {ω | σ ω = restrictTime τ D ω ∧ restrictTime τ D ω < ⊤} ⊆
        ⋃ q : ℚ, {ω | nodeHittingTime ξ q ω = σ ω ∧ σ ω < ⊤} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmemD : ω ∈ D := by
        by_contra hnot
        have htop : restrictTime τ D ω = ⊤ := by simp [restrictTime, hnot]
        rw [htop] at hω
        exact absurd hω.2 (not_lt.mpr le_top)
      have hres : restrictTime τ D ω = τ ω := by simp [restrictTime, hmemD]
      have hστ : σ ω = τ ω := by rw [← hres]; exact hω.1
      have hτfin : τ ω < ⊤ := by rw [← hres]; exact hω.2
      obtain ⟨t, ht, hj⟩ := (Set.ext_iff.mp hD ω).mp hmemD
      have hsu : (τ ω).untopD 0 = t := by rw [ht, WithTop.untopD_coe]
      have hjpos : 0 < pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) := by rwa [hsu]
      have hjpos' : 0 < (ξ ω {(τ ω).untopD 0}).toReal := by
        rw [← hpath ((τ ω).untopD 0) ω]
        exact hjpos
      have hξpos : 0 < ξ ω {(τ ω).untopD 0} := (ENNReal.toReal_pos_iff.mp hjpos').1
      obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hξ hξpos
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hκeq : nodeHittingTime ξ q ω = τ ω := by
        rw [hq, hsu, ht]
      have hσfin : σ ω < ⊤ := by rw [hστ]; exact hτfin
      exact ⟨by rw [hκeq, ← hστ], hσfin⟩
    exact measure_mono_null hsub (measure_iUnion_null hzeroq)
  have hDc_meas : MeasurableSet[hτ.ambientSpace] Dᶜ := hDmeas.compl
  have hrestDc_stop : IsStoppingTime 𝓕 (restrictTime τ Dᶜ) :=
    isStoppingTime_restrictTime hτ hDc_meas
  have htiDc : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Dᶜ) := by
    refine ⟨hrestDc_stop, fun σ hσpred => ?_⟩
    have hz := node_measure_delta_zero_of_predictable h𝓕 hτ hA hσpred
    have hτ0null : P {ω | τ ω = (0 : WithTop ℝ≥0)} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hpos)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact lt_irrefl 0
    have hsub : {ω | σ ω = restrictTime τ Dᶜ ω ∧ restrictTime τ Dᶜ ω < ⊤} ⊆
        {ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
          pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} ∪
        {ω | τ ω = (0 : WithTop ℝ≥0)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmemDc : ω ∈ Dᶜ := by
        by_contra hnot
        have htop : restrictTime τ Dᶜ ω = ⊤ := by simp [restrictTime, hnot]
        rw [htop] at hω
        exact absurd hω.2 (not_lt.mpr le_top)
      have hres : restrictTime τ Dᶜ ω = τ ω := by simp [restrictTime, hmemDc]
      have hστ : σ ω = τ ω := by rw [← hres]; exact hω.1
      have hτfin : τ ω < ⊤ := by rw [← hres]; exact hω.2
      by_cases hposω : (0 : WithTop ℝ≥0) < τ ω
      · left
        refine ⟨hστ, hposω, hτfin, ?_⟩
        by_contra hjne
        have hjpos : 0 < pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) :=
          lt_of_le_of_ne (node_pathJump_nonneg (hA.isIncreasingProcess.mono ω) _)
            (Ne.symm hjne)
        have hDω : ω ∈ D := (hD_iff ω).mpr hjpos
        exact hmemDc hDω
      · right
        exact bot_unique (le_of_not_gt hposω)
    exact measure_mono_null hsub (measure_union_null hz hτ0null)
  exact ⟨hDmeas, hDsub, haccD, htiDc⟩

/-- A monotone right-continuous path without jumps is continuous. -/
private lemma node_continuous_of_pathJump_eq_zero {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (hjump : ∀ t, pathJump x t = 0) : Continuous x := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  have hleft : Function.leftLim x t = x t := by
    have h := hjump t
    rw [pathJump] at h
    exact (sub_eq_zero.mp h).symm
  have hright : Function.rightLim x t = x t := rightLim_eq_of_tendsto (hrc t)
  exact hleft.trans hright.symm

/-- [kallenberg2021], Corollary 10.18 (iii): an optional time `τ > 0` with compensator `A` is
totally inaccessible iff `A` is almost surely continuous. For the time `0`, see
`compensator_zero_time_counterexample`. -/
theorem isTotallyInaccessibleTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hpos : ∀ᵐ ω ∂P, 0 < τ ω) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsTotallyInaccessibleTime 𝓕 P τ ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
  let ξ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
  have hξtrm := isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA.isIncreasingProcess
  have hξ : IsTimeRandomMeasure ξ := hξtrm.1
  have hmass : massProcess ξ = A := hξtrm.2
  have hpath : ∀ (t : ℝ≥0) (ω : Ω),
      pathJump (fun s ↦ A s ω) t = (ξ ω {t}).toReal := by
    intro t ω
    have h := node_pathJump_massProcess hξ t ω
    simpa only [hmass] using h
  have hκpred : ∀ q : ℚ, IsPredictableTime 𝓕 P (nodeHittingTime ξ q) :=
    fun q => node_isPredictableTime_hittingTime h𝓕 hξ hmass hA.isIncreasingProcess hA.isPredictable q
  constructor
  · intro hTI
    have hJmeas : Measurable[𝓕.predictable]
        (Function.uncurry fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
      node_measurable_pathJump hA.isIncreasingProcess hA.isPredictable
    have hae_q : ∀ q : ℚ, ∀ᵐ ω ∂P, (nodeHittingTime ξ q ω < ⊤ →
        pathJump (fun s ↦ A s ω) ((nodeHittingTime ξ q ω).untopD 0) = 0) := by
      intro q
      have hκstop : IsStoppingTime 𝓕 (nodeHittingTime ξ q) :=
        isStoppingTime_of_isPredictableTime h𝓕 (hκpred q)
      have hm := node_measure_eq_lintegral_pathJump h𝓕 hτ hA (hκpred q)
      have hleftzero : P {ω | nodeHittingTime ξ q ω = τ ω ∧
          0 < τ ω ∧ τ ω < ⊤} = 0 := by
        refine measure_mono_null ?_ (hTI.measure_eq_zero (nodeHittingTime ξ q) (hκpred q))
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact ⟨hω.1, hω.2.2⟩
      have hintzero : ∫⁻ ω, (if nodeHittingTime ξ q ω < ⊤ then
          ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((nodeHittingTime ξ q ω).untopD 0))
          else 0) ∂P = 0 := by
        rw [← hm]
        exact hleftzero
      let gq : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
        (stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t) (fun _ => (0 : ℝ))
          (nodeHittingTime ξ q) ω)
      have hsv : Measurable[𝓕.strictPast (nodeHittingTime ξ q)]
          (stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t) (fun _ => (0 : ℝ))
            (nodeHittingTime ξ q)) :=
        measurable_strictPast_stoppedValueWithTop hJmeas hκstop (0 : ℝ)
      have hle_strict_amb : 𝓕.strictPast (nodeHittingTime ξ q) ≤ hκstop.ambientSpace :=
        (measurableSet_strictPast_inter_lt hκstop hκstop).2
      have hamb_le_m : hκstop.ambientSpace ≤ m := fun _ h => h.1
      have hgq_meas : Measurable gq :=
        ENNReal.measurable_ofReal.comp
          (hsv.mono (hle_strict_amb.trans hamb_le_m) le_rfl)
      have hgq_int : ∫⁻ ω, gq ω ∂P = 0 := by
        rw [← hintzero]
        refine lintegral_congr fun ω => ?_
        dsimp [gq]
        by_cases h : nodeHittingTime ξ q ω < ⊤
        · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
          have hsu : (nodeHittingTime ξ q ω).untopD 0 = s := by
            rw [← hs, WithTop.untopD_coe]
          rw [ite_eq_left h, hsu, node_stoppedValueWithTop_coe ω hs.symm]
        · have htop : nodeHittingTime ξ q ω = ⊤ := top_le_iff.mp (not_lt.mp h)
          rw [ite_eq_right h, node_stoppedValueWithTop_top ω htop]
          simp
      have hae_zero : ∀ᵐ ω ∂P, gq ω = 0 := (lintegral_eq_zero_iff hgq_meas).mp hgq_int
      filter_upwards [hae_zero] with ω hω hfin
      have hsv0 : stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ A s ω) t)
          (fun _ => (0 : ℝ)) (nodeHittingTime ξ q) ω ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hω
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
      have hsu : (nodeHittingTime ξ q ω).untopD 0 = s := by
        rw [← hs, WithTop.untopD_coe]
      rw [node_stoppedValueWithTop_coe ω hs.symm] at hsv0
      have hnonneg := node_pathJump_nonneg (hA.isIncreasingProcess.mono ω) s
      have hz : pathJump (fun s ↦ A s ω) s = 0 := le_antisymm hsv0 hnonneg
      rwa [hsu]
    filter_upwards [ae_all_iff.mpr hae_q] with ω hq
    apply node_continuous_of_pathJump_eq_zero (hA.isIncreasingProcess.mono ω)
      (hA.isIncreasingProcess.isRightContinuous ω)
    intro t
    by_contra hj
    have hjpos : 0 < pathJump (fun s ↦ A s ω) t :=
      lt_of_le_of_ne (node_pathJump_nonneg (hA.isIncreasingProcess.mono ω) t) (Ne.symm hj)
    have hjump : pathJump (fun s ↦ A s ω) t = (ξ ω {t}).toReal := hpath t ω
    have hjump' : 0 < (ξ ω {t}).toReal := by rwa [← hjump]
    have hξpos : 0 < ξ ω {t} := (ENNReal.toReal_pos_iff.mp hjump').1
    obtain ⟨q, hqeq⟩ := node_exists_hittingTime_eq_of_atom hξ hξpos
    have hκfin : nodeHittingTime ξ q ω < ⊤ := by
      rw [hqeq]
      exact WithTop.coe_lt_top t
    have hκu : (nodeHittingTime ξ q ω).untopD 0 = t := by
      rw [hqeq, WithTop.untopD_coe]
    have hzero := hq q hκfin
    rw [hκu] at hzero
    exact hj hzero
  · intro hcont
    refine ⟨hτ, fun σ hσpred => ?_⟩
    have hz := node_measure_delta_zero_of_predictable h𝓕 hτ hA hσpred
    have hnotpos_null : P {ω | ¬ (0 < τ ω)} = 0 := ae_iff.mp hpos
    have hsub : {ω | σ ω = τ ω ∧ τ ω < ⊤} ⊆
        {ω | ¬ Continuous fun t ↦ A t ω} ∪
        ({ω | σ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤ ∧
          pathJump (fun s ↦ A s ω) ((τ ω).untopD 0) = 0} ∪
         {ω | ¬ (0 < τ ω)}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_cases hcontω : Continuous fun t ↦ A t ω
      · by_cases hposω : 0 < τ ω
        · right
          left
          refine ⟨hω.1, hposω, hω.2, ?_⟩
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hω.2)
          have hsu : (τ ω).untopD 0 = t := by rw [← ht, WithTop.untopD_coe]
          rw [hsu]
          have hleft : Function.leftLim (fun s ↦ A s ω) t = A t ω :=
            (hcontω.continuousAt.continuousWithinAt (s := Set.Iic t)).leftLim_eq
          rw [pathJump, hleft, sub_self]
        · right
          right
          exact hposω
      · left
        exact hcontω
    have hnotcont_null : P {ω | ¬ Continuous fun t ↦ A t ω} = 0 := ae_iff.mp hcont
    exact measure_mono_null hsub
      (measure_union_null hnotcont_null (measure_union_null hz hnotpos_null))

/-- The integral of `1` against a compensator is its terminal value. -/
private lemma node_stieltjesLIntegral_one_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    stieltjesLIntegral (fun _ _ => (1 : ℝ≥0∞)) A ω = terminalValue A ω := by
  unfold stieltjesLIntegral terminalValue
  rw [lintegral_one, (pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)).2.2]
  congr 1
  funext t
  rw [hA.zero ω, sub_zero]

/-- The terminal value of a unit step function at a random time. -/
private lemma node_terminalValue_step (A : ℝ≥0 → Ω → ℝ) (s : WithTop ℝ≥0) (ω : Ω)
    (hstep : ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ 1) t) :
    terminalValue A ω = if s < ⊤ then (1 : ℝ≥0∞) else 0 := by
  unfold terminalValue
  by_cases hs : s < ⊤
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hs)
    have hsr : s = (r : WithTop ℝ≥0) := hr.symm
    rw [ite_eq_left hs]
    apply le_antisymm
    · refine iSup_le fun t => ?_
      rw [hstep t]
      by_cases h : s ≤ (t : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (show t ∈ {r : ℝ≥0 | s ≤ r} from h)]
        simp
      · rw [Set.indicator_of_notMem (show t ∉ {r : ℝ≥0 | s ≤ r} from h)]
        simp
    · have hval : A r ω = 1 := by
        rw [hstep r]
        have hmem : r ∈ {r' : ℝ≥0 | s ≤ r'} := by
          rw [hsr]
          exact le_refl (r : WithTop ℝ≥0)
        rw [Set.indicator_of_mem hmem]
      have hsup : ENNReal.ofReal (A r ω) ≤ ⨆ t : ℝ≥0, ENNReal.ofReal (A t ω) :=
        le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) r
      simpa [hval] using hsup
  · have htop : s = ⊤ := top_le_iff.mp (not_lt.mp hs)
    rw [ite_eq_right hs]
    have hzero : ∀ t : ℝ≥0, A t ω = 0 := by
      intro t
      rw [hstep t, htop]
      have hnotmem : t ∉ {r : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ r} := by
        intro hm
        exact not_le_of_gt (WithTop.coe_lt_top t) hm
      exact Set.indicator_of_notMem hnotmem _
    simp [hzero]

/-- The jump at a positive time of a unit step function is `1`. -/
private lemma node_pathJump_step {A : ℝ≥0 → Ω → ℝ} (s : ℝ≥0) (hs : 0 < s) (ω : Ω)
    (hstep : ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r}.indicator (fun _ ↦ 1) t) :
    pathJump (fun t ↦ A t ω) s = 1 := by
  rw [pathJump]
  have hval : A s ω = 1 := by
    rw [hstep s]
    exact Set.indicator_of_mem
      (show s ∈ {r : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r} from
        WithTop.coe_le_coe.mpr (le_refl s)) _
  have hleft : Function.leftLim (fun t ↦ A t ω) s = 0 := by
    have hev : ∀ᶠ t in 𝓝[<] s, (0 : ℝ) = A t ω := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards with t ht
      have hts : t < s := Set.mem_Iio.mp ht
      have hnot : ¬ ((s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) :=
        not_le.mpr (WithTop.coe_lt_coe.mpr hts)
      rw [hstep t]
      exact (Set.indicator_of_notMem (show t ∉ {r : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r} from hnot) _).symm
    have htend : Tendsto (fun t ↦ A t ω) (𝓝[<] s) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' hev
    exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩) htend
  rw [hval, hleft]
  norm_num

/-- The hitting time of level `1` of a unit step function equals its jump time. -/
private lemma node_hittingTime_step {ξ : Ω → Measure ℝ≥0} {A : ℝ≥0 → Ω → ℝ}
    (hmass : massProcess ξ = A) (s : WithTop ℝ≥0) (ω : Ω)
    (hstep : ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ 1) t) :
    nodeHittingTime ξ (1 : ℚ) ω = s := by
  have hmem_eq : ∀ t : ℝ≥0,
      max ((1 : ℚ) : ℝ) 0 ≤ massProcess ξ t ω ↔ s ≤ (t : WithTop ℝ≥0) := by
    intro t
    rw [hmass, hstep t]
    have hmax : max ((1 : ℚ) : ℝ) 0 = 1 := by norm_num
    rw [hmax]
    by_cases hst : s ≤ (t : WithTop ℝ≥0)
    · rw [Set.indicator_of_mem (show t ∈ {r : ℝ≥0 | s ≤ r} from hst)]
      constructor
      · intro _; exact hst
      · intro _; norm_num
    · rw [Set.indicator_of_notMem (show t ∉ {r : ℝ≥0 | s ≤ r} from hst)]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd h hst
  unfold nodeHittingTime debut
  change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | max ((1 : ℚ) : ℝ) 0 ≤ massProcess ξ t ω}) = s
  by_cases hfin : s < ⊤
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hsr : s = (r : WithTop ℝ≥0) := hr.symm
    have hset : {t : ℝ≥0 | max ((1 : ℚ) : ℝ) 0 ≤ massProcess ξ t ω} = Set.Ici r := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      rw [hmem_eq t, hsr, WithTop.coe_le_coe]
    rw [hset, hsr]
    have hmemr : (r : WithTop ℝ≥0) ∈
        (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' Set.Ici r :=
      ⟨r, le_refl r, rfl⟩
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ hmemr
      rintro _ ⟨t, _, rfl⟩
      exact WithTop.coe_le_coe.mpr bot_le
    · refine le_csInf ⟨_, hmemr⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact WithTop.coe_le_coe.mpr ht
  · have htop : s = ⊤ := top_le_iff.mp (not_lt.mp hfin)
    have hempty : {t : ℝ≥0 | max ((1 : ℚ) : ℝ) 0 ≤ massProcess ξ t ω} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      rw [hmem_eq t, htop]
      constructor
      · intro h
        exact not_le_of_gt (WithTop.coe_lt_top t) h
      · intro h
        exact h.elim
    rw [htop, hempty, Set.image_empty]
    simp

/-- [kallenberg2021], Corollary 10.18 (i): an optional time `τ` with compensator `A` is predictable
iff, almost surely, `A` is constant apart from a possible unit jump. The constant is `A_0 = 0`, and
`s = ⊤` means that there is no jump. This part holds without restriction on `{τ = 0}`. -/
theorem isPredictableTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsPredictableTime 𝓕 P τ ↔
      ∀ᵐ ω ∂P, ∃ s : WithTop ℝ≥0, ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ 1) t := by
  constructor
  · intro hτpred
    let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ timeProcess τ t ω - timeProcess τ 0 ω
    have hX'inc : IsIncreasingProcess 𝓕 X' := node_isIncreasingProcess_timeProcess_sub hτ
    have hX'int : HasLocallyIntegrableLimit 𝓕 P X' :=
      node_hasLocallyIntegrableLimit_timeProcess_sub hτ
    have hX'pred : IsStronglyPredictable 𝓕 X' :=
      node_isStronglyPredictable_timeProcess_sub h𝓕 hτ hτpred
    have hX'intfin : HasIntegrableLimit P X' :=
      node_hasIntegrableLimit_of_le_one hX'inc (fun ω t => node_timeProcess_sub_le_one τ t ω)
    have hX'sub : IsLocalSubmartingale 𝓕 P X' := by
      refine ⟨hX'inc.adapted, ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩⟩
      have hcent :
          (fun t ω ↦ stoppedProcess X' (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) t ω - X' 0 ω) = X' := by
        funext t ω
        simp [X']
      rw [hcent]
      exact node_submartingale_of_isIncreasingProcess hX'inc hX'intfin
    have hX'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X' t ω := by
      filter_upwards with ω
      intro a
      exact (node_timeProcess_isRightContinuous τ ω a).sub continuousWithinAt_const
    have hA' : IsCompensator 𝓕 P X' A := node_isCompensator_timeProcess_sub hτ hA
    have hX'self : IsCompensator 𝓕 P X' X' := isCompensator_self hX'inc hX'int hX'pred
    have hind : Indistinguishable P A X' :=
      (exists_isCompensator_and_unique h𝓕 hX'sub hX'rc).2 A X' hA' hX'self
    filter_upwards [hind] with ω hω
    let s : WithTop ℝ≥0 := if τ ω = (0 : WithTop ℝ≥0) then ⊤ else τ ω
    refine ⟨s, fun t => ?_⟩
    rw [hω t]
    change timeProcess τ t ω - timeProcess τ 0 ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ (1 : ℝ)) t
    rw [node_timeProcess_sub_apply]
    by_cases h0 : τ ω = (0 : WithTop ℝ≥0)
    · have hs : s = ⊤ := by dsimp [s]; exact ite_eq_left h0
      have hnotmem : t ∉ {r : ℝ≥0 | s ≤ r} := by
        intro hm
        have hle : s ≤ (t : WithTop ℝ≥0) := hm
        rw [hs] at hle
        exact not_le_of_gt (WithTop.coe_lt_top t) hle
      have hnot : ¬ ((0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) := by
        rintro ⟨hpos, _⟩
        rw [h0] at hpos
        exact lt_irrefl _ hpos
      rw [ite_eq_right hnot, Set.indicator_of_notMem hnotmem]
    · have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne bot_le (Ne.symm h0)
      have hs : s = τ ω := by dsimp [s]; exact ite_eq_right h0
      have hiff : ((0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) ↔
          s ≤ (t : WithTop ℝ≥0) := by
        rw [hs]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨hpos, h⟩
      by_cases hmem : t ∈ {r : ℝ≥0 | s ≤ r}
      · have hcond := hiff.mpr hmem
        rw [ite_eq_left hcond, Set.indicator_of_mem hmem]
      · have hcond : ¬ ((0 : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) :=
          fun hh => hmem (hiff.mp hh)
        rw [ite_eq_right hcond, Set.indicator_of_notMem hmem]
  · intro hAform
    classical
    let sOf : Ω → WithTop ℝ≥0 := fun ω =>
      if h : ∃ s : WithTop ℝ≥0, ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ 1) t
      then Classical.choose h else ⊤
    have hstep_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        A t ω = {r : ℝ≥0 | sOf ω ≤ r}.indicator (fun _ ↦ 1) t := by
      filter_upwards [hAform] with ω hω t
      have hsOf : sOf ω = Classical.choose hω := by
        dsimp [sOf]
        exact dite_eq_left hω
      rw [hsOf]
      exact Classical.choose_spec hω t
    have hspos_ae : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < sOf ω := by
      filter_upwards [hstep_ae] with ω hstep
      have hzero : A 0 ω = 0 := hA.isIncreasingProcess.zero ω
      have hval0 := hstep 0
      rw [hzero] at hval0
      by_cases hs : sOf ω = (0 : WithTop ℝ≥0)
      · exfalso
        have hmem : (0 : ℝ≥0) ∈ {r : ℝ≥0 | sOf ω ≤ r} := by
          rw [hs]
          exact WithTop.coe_le_coe.mpr (le_refl (0 : ℝ≥0))
        rw [Set.indicator_of_mem hmem] at hval0
        norm_num at hval0
      · exact lt_of_le_of_ne bot_le (Ne.symm hs)
    let ξ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
    have hξtrm := isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA.isIncreasingProcess
    have hξ : IsTimeRandomMeasure ξ := hξtrm.1
    have hmass : massProcess ξ = A := hξtrm.2
    have hξadapted : Adapted 𝓕 (massProcess ξ) := by
      rw [hmass]
      exact hA.isIncreasingProcess.adapted
    let κ : Ω → WithTop ℝ≥0 := nodeHittingTime ξ (1 : ℚ)
    have hκstop : IsStoppingTime 𝓕 κ :=
      node_isStoppingTime_hittingTime h𝓕 hξ hξadapted (1 : ℚ)
    have hκpred : IsPredictableTime 𝓕 P κ :=
      node_isPredictableTime_hittingTime h𝓕 hξ hmass hA.isIncreasingProcess hA.isPredictable (1 : ℚ)
    have hκs_ae : ∀ᵐ ω ∂P, κ ω = sOf ω := by
      filter_upwards [hstep_ae] with ω hstep
      exact node_hittingTime_step hmass (sOf ω) ω hstep
    let E : Set Ω := {ω | 0 < τ ω ∧ τ ω < ⊤}
    let B : Set Ω := {ω | κ ω < ⊤}
    have hEmeas : MeasurableSet E := by
      have hpos : MeasurableSet {ω | (0 : WithTop ℝ≥0) < τ ω} :=
        hτ.measurable' measurableSet_Ioi
      have hfin : MeasurableSet {ω | τ ω < ⊤} :=
        hτ.measurable' measurableSet_Iio
      have hEeq : E = {ω | (0 : WithTop ℝ≥0) < τ ω} ∩ {ω | τ ω < ⊤} := by
        ext ω; simp [E]
      rw [hEeq]
      exact hpos.inter hfin
    have hBmeas : MeasurableSet B := hκstop.measurable' measurableSet_Iio
    have hPEB : P E = P B := by
      have hV : Measurable[𝓕.predictable]
          (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ≥0∞)) := measurable_const
      have hstar := node_lintegral_stoppedValueWithTop_eq_stieltjesLIntegral h𝓕 hτ hA hV
      have hLHS : (fun ω => if 0 < τ ω ∧ τ ω < ⊤ then (1 : ℝ≥0∞) else 0) =
          E.indicator (fun _ => 1) := by
        funext ω
        by_cases h : 0 < τ ω ∧ τ ω < ⊤
        · have hmem : ω ∈ E := h
          rw [ite_eq_left h, Set.indicator_of_mem hmem]
        · have hnotmem : ω ∉ E := h
          rw [ite_eq_right h, Set.indicator_of_notMem hnotmem]
      have hRHS_ae : (fun ω => stieltjesLIntegral (fun _ _ => (1 : ℝ≥0∞)) A ω) =ᵐ[P]
          fun ω => if κ ω < ⊤ then (1 : ℝ≥0∞) else 0 := by
        filter_upwards [hstep_ae, hκs_ae] with ω hstep hκs
        rw [node_stieltjesLIntegral_one_eq_terminalValue hA.isIncreasingProcess ω,
          node_terminalValue_step A (sOf ω) ω hstep, ← hκs]
      have hPB : ∫⁻ ω, (if κ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P = P B := by
        simpa [B, Set.indicator_apply] using (lintegral_indicator_one hBmeas)
      calc
        P E = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
          (lintegral_indicator_one hEmeas).symm
        _ = ∫⁻ ω, (if 0 < τ ω ∧ τ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P := by rw [hLHS]
        _ = ∫⁻ ω, stieltjesLIntegral (fun _ _ => (1 : ℝ≥0∞)) A ω ∂P := hstar
        _ = ∫⁻ ω, (if κ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P := lintegral_congr_ae hRHS_ae
        _ = P B := hPB
    let Aev : Set Ω := {ω | κ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤}
    have hAevmeas : MeasurableSet Aev := by
      have hEq : MeasurableSet {ω | κ ω = τ ω} :=
        measurableSet_eq_fun hκstop.measurable' hτ.measurable'
      have hEeq : Aev = {ω | κ ω = τ ω} ∩ E := by
        ext ω; simp [Aev, E]
      rw [hEeq]
      exact hEq.inter hEmeas
    have hPAevB : P Aev = P B := by
      have hm := node_measure_eq_lintegral_pathJump h𝓕 hτ hA hκpred
      have hRHS_ae : (fun ω => if κ ω < ⊤ then
          ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((κ ω).untopD 0)) else 0) =ᵐ[P]
          fun ω => if κ ω < ⊤ then (1 : ℝ≥0∞) else 0 := by
        filter_upwards [hstep_ae, hκs_ae, hspos_ae] with ω hstep hκs hspos
        by_cases hfin : κ ω < ⊤
        · rw [ite_eq_left hfin, ite_eq_left hfin]
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
          have hκr : κ ω = (r : WithTop ℝ≥0) := hr.symm
          have hru : (κ ω).untopD 0 = r := by rw [hκr, WithTop.untopD_coe]
          have hrpos : 0 < r := by
            have hp : (0 : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := by
              rw [← hκr, hκs]
              exact hspos
            exact WithTop.coe_lt_coe.mp hp
          have hstep_r : ∀ t : ℝ≥0,
              A t ω = {q : ℝ≥0 | (r : WithTop ℝ≥0) ≤ q}.indicator (fun _ ↦ 1) t := by
            intro t
            rw [← hκr, hκs]
            exact hstep t
          rw [hru, node_pathJump_step r hrpos ω hstep_r]
          simp
        · rw [ite_eq_right hfin, ite_eq_right hfin]
      have hPB : ∫⁻ ω, (if κ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P = P B := by
        simpa [B, Set.indicator_apply] using (lintegral_indicator_one hBmeas)
      calc
        P Aev = P {ω | κ ω = τ ω ∧ 0 < τ ω ∧ τ ω < ⊤} := rfl
        _ = ∫⁻ ω, (if κ ω < ⊤ then
            ENNReal.ofReal (pathJump (fun s ↦ A s ω) ((κ ω).untopD 0)) else 0) ∂P := hm
        _ = ∫⁻ ω, (if κ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P := lintegral_congr_ae hRHS_ae
        _ = P B := hPB
    have hAEsub : Aev ⊆ E := by
      intro ω hω
      exact ⟨hω.2.1, hω.2.2⟩
    have hABsub : Aev ⊆ B := by
      intro ω hω
      show κ ω < ⊤
      rw [hω.1]
      exact hω.2.2
    have hdiffE : P (E \ Aev) = 0 := by
      rw [measure_sdiff hAEsub hAevmeas.nullMeasurableSet (measure_ne_top P Aev)]
      rw [hPEB, hPAevB]
      exact tsub_self _
    have hdiffB : P (B \ Aev) = 0 := by
      rw [measure_sdiff hABsub hAevmeas.nullMeasurableSet (measure_ne_top P Aev)]
      rw [hPAevB]
      exact tsub_self _
    have haeκτ : ∀ᵐ ω ∂P, 0 < τ ω → κ ω = τ ω := by
      rw [ae_iff]
      have hsub : {ω | ¬ (0 < τ ω → κ ω = τ ω)} ⊆ (E \ Aev) ∪ (B \ Aev) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, not_imp] at hω
        rcases hω with ⟨hposω, hne⟩
        by_cases hfin : τ ω < ⊤
        · left
          refine ⟨⟨hposω, hfin⟩, ?_⟩
          rintro ⟨hκτ, _, _⟩
          exact hne hκτ
        · right
          have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp hfin)
          have hκfin : κ ω < ⊤ := by
            by_contra hnot
            have hkt : κ ω = ⊤ := top_le_iff.mp (not_lt.mp hnot)
            exact hne (by rw [htop, hkt])
          refine ⟨hκfin, ?_⟩
          rintro ⟨hκτ, _, hτfin⟩
          exact hfin hτfin
      exact measure_mono_null hsub (measure_union_null hdiffE hdiffB)
    let C0 : Set Ω := {ω | τ ω = (0 : WithTop ℝ≥0)}
    have hC0 : MeasurableSet[𝓕 0] C0 := by
      have hset : C0 = {ω | τ ω ≤ (0 : WithTop ℝ≥0)} := by
        ext ω
        simp only [C0, Set.mem_ofPred_eq]
        constructor
        · intro h; rw [h]
        · intro h; exact bot_unique h
      rw [hset]
      exact hτ 0
    let d : Ω → ℝ := fun ω => if τ ω = (0 : WithTop ℝ≥0) then (1 : ℝ) else 0
    have hd_meas0 : Measurable[𝓕 0] d := by
      have h : Measurable[𝓕 0] (C0.indicator (fun _ => (1 : ℝ))) :=
        measurable_const.indicator hC0
      convert h using 1
      funext ω
      by_cases hω : τ ω = (0 : WithTop ℝ≥0)
      · have hmem : ω ∈ C0 := hω
        simp [d, hω, Set.indicator_of_mem hmem]
      · have hnotmem : ω ∉ C0 := hω
        simp [d, hω, Set.indicator_of_notMem hnotmem]
    let d' : Ω → ℝ := fun ω => 1 - d ω
    have hd'_meas0 : Measurable[𝓕 0] d' := measurable_const.sub hd_meas0
    have hd_const : IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 => d) :=
      node_isStronglyPredictable_const_in_time hd_meas0.stronglyMeasurable
    have hd'_const : IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 => d') :=
      node_isStronglyPredictable_const_in_time hd'_meas0.stronglyMeasurable
    have hXκ : IsStronglyPredictable 𝓕 (timeProcess κ) :=
      ((isPredictableTime_tfae h𝓕 hκstop).out 1 2).mp hκpred
    have hprod_meas : Measurable[𝓕.predictable]
        (Function.uncurry fun t ω => d' ω * timeProcess κ t ω) := by
      have h1 : Measurable[𝓕.predictable] (Function.uncurry fun (_ : ℝ≥0) (ω : Ω) => d' ω) :=
        hd'_const.measurable
      exact h1.mul hXκ.measurable
    let Y : ℝ≥0 → Ω → ℝ := fun t ω =>
      if τ ω = (0 : WithTop ℝ≥0) then (1 : ℝ) else timeProcess κ t ω
    have hY_eq : Y = fun t ω => d ω + d' ω * timeProcess κ t ω := by
      funext t ω
      dsimp [Y, d, d']
      by_cases h : τ ω = (0 : WithTop ℝ≥0)
      · simp [h]
      · simp [h]
    have hYmeas : Measurable[𝓕.predictable] (Function.uncurry Y) := by
      rw [hY_eq]
      have hsum : Measurable[𝓕.predictable]
          (Function.uncurry fun t ω => d ω + d' ω * timeProcess κ t ω) := by
        have h1 : Measurable[𝓕.predictable] (Function.uncurry fun (_ : ℝ≥0) (ω : Ω) => d ω) :=
          hd_const.measurable
        exact h1.add hprod_meas
      exact hsum
    have hYpred : IsStronglyPredictable 𝓕 Y := hYmeas.stronglyMeasurable
    have hind : Indistinguishable P (timeProcess τ) Y := by
      filter_upwards [haeκτ] with ω hκτ
      intro t
      dsimp [Y]
      by_cases h0 : τ ω = (0 : WithTop ℝ≥0)
      · have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
          rw [h0]
          exact WithTop.coe_le_coe.mpr bot_le
        rw [ite_eq_left h0, node_timeProcess_apply, ite_eq_left hle]
      · have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne bot_le (Ne.symm h0)
        have hκeq : κ ω = τ ω := hκτ hpos
        rw [ite_eq_right h0, node_timeProcess_apply, node_timeProcess_apply, hκeq]
    have hstrongτ : IsStronglyPredictable 𝓕 (timeProcess τ) :=
      isStronglyPredictable_of_indistinguishable h𝓕 hYpred hind
        (fun ω => node_timeProcess_isRightContinuous τ ω)
    exact ((isPredictableTime_tfae h𝓕 hτ).out 2 1).mp hstrongτ

end TimeCompensator

end Kallenberg.Internal.Compensator
