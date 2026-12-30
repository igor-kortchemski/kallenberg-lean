/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
public import Kallenberg.Internal.PotentialTheory.RawIncreasing
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Compensator.PredictableCriteria
import Kallenberg.Internal.Compensator.Meyer
import Kallenberg.StochasticCalculus.LocalMartingales

/-! # Auxiliary results: Continuity and compensation before death

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`: the
compensator on `[0, ζ)` of a continuous process is continuous. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

/-- For a complete right-continuous filtration, a right-continuous predictable process `B` such that
`Y - B` is a local martingale, for an adapted process `Y` with almost surely continuous paths, has
almost surely continuous paths. -/
theorem ContinuousDrift.continuousPart {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] (hc : F.IsCompleteFor P) {Y B : ℝ≥0 → Ω → ℝ} (ha : Adapted F Y) (hy : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hb : IsStronglyPredictable F B) (hm : IsLocalMartingale F P (fun t ω ↦ Y t ω - B t ω))
    (hr : ∀ ω, IsRightContinuous fun t ↦ B t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω := by
  obtain ⟨Z, hZa, hZc, hYZ⟩ := exists_continuous_indistinguishable hc ha.stronglyAdapted hy
  have hD : IsLocalMartingale F P fun t ω ↦ Z t ω - B t ω := by
    refine IsLocalMartingale.congr_indistinguishable hc hm ?_
    filter_upwards [hYZ] with ω hω t
    rw [hω t]
  have hZp : IsStronglyPredictable F Z :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous hZa fun ω t ↦ (hZc ω).continuousAt.continuousWithinAt
  have hDc := Kallenberg.ae_continuous_of_isStronglyPredictable hc hD
    (.of_forall fun ω t ↦ (hZc ω).continuousAt.continuousWithinAt.sub (hr ω t)) (Kallenberg.Internal.Compensator.isStronglyPredictable_sub hZp hb)
  filter_upwards [hDc] with ω hω
  exact ((hZc ω).sub hω).congr fun t ↦ sub_sub_cancel _ _

/-- A predictable process remains predictable for the completed filtration. -/
theorem ContinuousDrift.isStronglyPredictable_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hb : IsStronglyPredictable F B) : IsStronglyPredictable (F.completed P) B := by
  have h (t : ℝ≥0) : F t ≤ (F.completed P) t := P.le_completionWithin (F t) (F.le t)
  refine StronglyMeasurable.mono hb (measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) fun t A hA ↦ ?_)
  · exact measurableSet_predictable_singleton_bot_prod (h _ _ hA)
  · exact measurableSet_predictable_Ioi_prod (h _ _ hA)

/-- The time `min t c` is a continuous function of `t`. -/
private lemma continuous_untopA_min (c : WithTop ℝ≥0) : Continuous fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) c).untopA :=
  continuous_stoppedProcess (Ω := Unit) (M := fun t _ ↦ t) (ω := ()) continuous_id fun _ ↦ c

/-- The times announcing `ζ` are `0` where `ζ = 0`. -/
private lemma eq_zero_of_lifetime_eq_zero {ζ : WithTop ℝ≥0} {s : ℕ → WithTop ℝ≥0} (hm : Monotone s) (hs : Tendsto s atTop (𝓝 ζ))
    (h0 : ζ = 0) (n : ℕ) : s n = 0 :=
  le_antisymm ((hm.ge_of_tendsto hs n).trans_eq h0) zero_le

/-- A path which agrees on `[0, ζ)` with a path continuous on `[0, ζ)`, stopped at a time `c`, is
continuous if `c < ζ` or `c = 0`. -/
private lemma continuous_stopped_of_live {Ω : Type*} {Y Z : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ζ : WithTop ℝ≥0} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ Y t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ}) (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ → Y t ω = Z t ω)
    (hτ : τ ω = 0 ∨ τ ω < ζ) : Continuous fun t ↦ stoppedProcess Z τ t ω := by
  rcases hτ with h0 | hlt
  · have h1 (t : ℝ≥0) : stoppedProcess Z τ t ω = Z 0 ω := by
      rw [stoppedProcess_eq_of_ge (h0.le.trans zero_le), h0]
      rfl
    simp only [h1]
    exact continuous_const
  · have h1 (t : ℝ≥0) : (((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) < ζ := by
      rw [coe_untopA_min]
      exact (min_le_right _ _).trans_lt hlt
    exact (hc.comp_continuous (continuous_untopA_min (τ ω)) h1).congr fun t ↦ h _ (h1 t)

/-- The compensators on `[0, ζ)` of a continuous process are continuous on `[0, ζ)`. -/
private lemma continuous_of_isCompensatorBefore {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {Y A : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) (h : IsCompensatorBefore F P ζ Y A) :
    (∀ᵐ ω ∂P, (0 < ζ ω → A 0 ω = 0) ∧ MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) ∧
      IsContinuousLocalMartingaleBefore F P ζ fun t ω ↦ Y t ω - A t ω := by
  obtain ⟨Z, B, σ, hσ, hB, hag⟩ := h
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)
  have hZc (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess Z (σ n) t ω := by
    filter_upwards [hc, hag, hσ.mono, hσ.tendsto, hσ.lt] with ω h1 h2 h3 h4 h5
    refine continuous_stopped_of_live h1 (fun t ht ↦ (h2 t ht).1) ?_
    rcases eq_zero_or_pos (ζ ω) with h0 | h0
    · exact .inl (eq_zero_of_lifetime_eq_zero h3 h4 h0 n)
    · exact .inr (h5 h0 n)
  have hZa (n : ℕ) : Adapted F (stoppedProcess Z (σ n)) := fun t ↦ by
    have h1 := ((hB n).isLocalMartingale.stronglyAdapted t).measurable.add ((hB n).isIncreasingProcess.adapted t)
    refine (congrArg (Measurable[F t]) (funext fun ω ↦ ?_)).mp h1
    exact sub_add_cancel _ _
  have hBc (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess B (σ n) t ω :=
    ContinuousDrift.continuousPart hcomp (adapted_completed (hZa n)) (hZc n)
      (ContinuousDrift.isStronglyPredictable_completed (hB n).isPredictable) (isLocalMartingale_completed (hB n).isLocalMartingale)
      (hB n).isIncreasingProcess.isRightContinuous
  refine ⟨?_, fun t ω ↦ Z t ω - B t ω, σ, hσ, fun n ↦ ⟨(hB n).isLocalMartingale, ?_⟩, ?_⟩
  · filter_upwards [hag, ae_all_iff.2 hBc, hσ.tendsto] with ω h1 h2 h3
    refine ⟨fun h0 ↦ ?_, fun s hs t ht hst ↦ ?_, fun t ht ↦ ?_⟩
    · rw [(h1 0 h0).2, ← stoppedProcess_zero_time B (σ 0) ω]
      exact (hB 0).isIncreasingProcess.zero ω
    · obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds ht)).exists
      have h4 : (t : WithTop ℝ≥0) ≤ σ n ω := le_of_lt hn
      have h5 := (hB n).isIncreasingProcess.mono ω hst
      simp only [stoppedProcess_eq_of_le h4, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hst).trans h4)] at h5
      simpa only [(h1 s hs).2, (h1 t ht).2] using h5
    · obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds ht)).exists
      have hn' : (t : WithTop ℝ≥0) < σ n ω := hn
      refine (h2 n).continuousWithinAt.congr_of_eventuallyEq ?_ ((h1 t ht).2.trans (stoppedProcess_eq_of_le hn'.le).symm)
      have h4 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < σ n ω :=
        WithTop.continuous_coe.continuousAt.eventually (gt_mem_nhds hn')
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h4] with s hs hsn
      exact (h1 s hs).2.trans (stoppedProcess_eq_of_le hsn.le).symm
  · filter_upwards [hZc n, hBc n] with ω h1 h2
    exact h1.sub h2
  · filter_upwards [hag] with ω h1 t ht
    rw [(h1 t ht).1, (h1 t ht).2]

/-- An increasing process bounded by a constant is locally integrable. -/
private lemma hasLocallyIntegrableLimit_of_le {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m) {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {c : ℝ} (h : ∀ ω t, B t ω ≤ c) : HasLocallyIntegrableLimit F P B := by
  refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top F P, fun _ ↦ ?_⟩
  rw [stoppedProcess_const_top]
  have h1 : ∫⁻ ω, terminalValue B ω ∂P ≤ ∫⁻ _, ENNReal.ofReal c ∂P :=
    lintegral_mono fun ω ↦ iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (h ω t)
  refine h1.trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- A process which is almost surely null at `0`, nondecreasing and continuous on `[0, ζ)` is a
compensator of the adapted process `Y` on `[0, ζ)` if `Y - A` is a continuous local martingale on
`[0, ζ)`. -/
private lemma isCompensatorBefore_of_continuous {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {Y A : ℝ≥0 → Ω → ℝ} (hY : Adapted F Y)
    (hA : ∀ᵐ ω ∂P, (0 < ζ ω → A 0 ω = 0) ∧ MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω})
    (hM : IsContinuousLocalMartingaleBefore F P ζ fun t ω ↦ Y t ω - A t ω) : IsCompensatorBefore F P ζ Y A := by
  obtain ⟨N, σ, hNp, hσ, hN, hag⟩ := LiveCompletion.progressive hM
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)
  have hCA : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω - N t ω = A t ω := by
    filter_upwards [hag] with ω h1 t ht
    rw [← h1 t ht, sub_sub_cancel]
  have hCa : Adapted F fun t ω ↦ Y t ω - N t ω := fun t ↦ (hY t).sub (hNp.stronglyAdapted t).measurable
  have hC : ∀ᵐ ω ∂P, (0 < ζ ω → Y 0 ω - N 0 ω = 0) ∧ MonotoneOn (fun t ↦ Y t ω - N t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ Y t ω - N t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} := by
    filter_upwards [hCA, hA] with ω h1 h2
    exact ⟨fun h0 ↦ (h1 0 h0).trans (h2.1 h0), h2.2.1.congr fun t ht ↦ (h1 t ht).symm, h2.2.2.congr h1⟩
  obtain ⟨B, τ, hτ, hτσ, hB, hBC⟩ := RawIncreasing.refineClock hσ (adapted_completed hCa) hC
  have hNτ (n : ℕ) : IsContinuousLocalMartingale F P (stoppedProcess N (τ n)) := by
    refine LiveCompletion.descend (hNp.stoppedProcess (hτ.isStoppingTime n)) ?_
    rw [← stoppedProcess_stoppedProcess_of_le_right (hτσ n)]
    have h1 := isContinuousLocalMartingale_completed (hN n)
    refine ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess hcomp h1.toIsLocalMartingale ?_
      (isStoppingTime_completed (hτ.isStoppingTime n)), ?_⟩
    · filter_upwards [h1.continuous] with ω hω
      exact hω.isRightContinuous
    · filter_upwards [h1.continuous] with ω hω
      exact continuous_stoppedProcess hω (τ n)
  refine ⟨fun t ω ↦ N t ω + B t ω, B, τ, hτ, fun n ↦ ⟨(hB n).1, hasLocallyIntegrableLimit_of_le F (hB n).2.2.2, (hB n).2.1, ?_, ?_⟩, ?_⟩
  · have h1 : (fun t ω ↦ stoppedProcess (fun t ω ↦ N t ω + B t ω) (τ n) t ω - stoppedProcess B (τ n) t ω) = stoppedProcess N (τ n) := by
      funext t ω
      exact add_sub_cancel_right _ _
    rw [h1]
    exact (hNτ n).toIsLocalMartingale
  · filter_upwards [(hNτ n).continuous] with ω hω
    exact (hω.add ((hB n).2.2.1 ω)).isRightContinuous
  · filter_upwards [hBC, hCA] with ω h1 h2 t ht
    exact ⟨by rw [h1 t ht, add_sub_cancel], ((h1 t ht).trans (h2 t ht)).symm⟩

/-- For an adapted process `Y` which is almost surely continuous on `[0, ζ)`, `A` is a compensator
of `Y` on `[0, ζ)` iff, almost surely, `A` starts at `0` where `0 < ζ` and is nondecreasing and
continuous on `[0, ζ)`, and `Y - A` is a continuous local martingale on `[0, ζ)`. -/
theorem isCompensatorBefore_iff_of_ae_continuousOn {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    {ζ : Ω → WithTop ℝ≥0} [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {Y A : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) :
    IsCompensatorBefore 𝓕 P ζ Y A ↔
      (∀ᵐ ω ∂P, (0 < ζ ω → A 0 ω = 0) ∧ MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
        ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) ∧
        IsContinuousLocalMartingaleBefore 𝓕 P ζ fun t ω ↦ Y t ω - A t ω :=
  ⟨continuous_of_isCompensatorBefore hc, fun h ↦ isCompensatorBefore_of_continuous hY h.1 h.2⟩

end Kallenberg.Internal.PotentialTheory
