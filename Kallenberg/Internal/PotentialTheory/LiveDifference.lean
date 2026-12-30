/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
import Kallenberg.Internal.StochasticCalculus.Paths
import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: Subtraction and finite variation before death

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.LiveDifference

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

/-- The completion of a probability measure is a probability measure. -/
private instance liveDifferenceProbabilityMeasureCompletion {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] : IsProbabilityMeasure P.completion :=
  isProbabilityMeasure_completion P

/-- The completion of a right-continuous filtration is right-continuous. -/
private instance liveDifferenceCompletedRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] :
    (F.completed P).IsRightContinuous :=
  (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)).1

/-- The pointwise minimum of two announcing sequences announces the same time. -/
private lemma isAnnouncedBy_min {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {ζ : Ω → WithTop ℝ≥0} {σ₁ σ₂ : ℕ → Ω → WithTop ℝ≥0}
    (h₁ : IsAnnouncedBy F P ζ σ₁) (h₂ : IsAnnouncedBy F P ζ σ₂) :
    IsAnnouncedBy F P ζ (fun n ω ↦ min (σ₁ n ω) (σ₂ n ω)) where
  isStoppingTime n := (h₁.isStoppingTime n).min (h₂.isStoppingTime n)
  mono := by
    filter_upwards [h₁.mono, h₂.mono] with ω h1 h2 a b hab
    exact min_le_min (h1 hab) (h2 hab)
  tendsto := by
    filter_upwards [h₁.tendsto, h₂.tendsto] with ω h1 h2
    simpa only [min_self] using h1.min h2
  lt := by
    filter_upwards [h₁.lt] with ω h1 h0 n
    exact (min_le_left _ _).trans_lt (h1 h0 n)

/-- Re-stopping a stopped continuous local martingale at a smaller optional time. -/
private lemma isContinuousLocalMartingale_stoppedProcess_of_le {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous]
    (hcomp : F.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    {σ τ : ℕ → Ω → WithTop ℝ≥0}
    (hM : ∀ n, IsContinuousLocalMartingale F P (stoppedProcess M (σ n)))
    (hτ : ∀ n, IsStoppingTime F (τ n)) (hle : ∀ n ω, τ n ω ≤ σ n ω) (n : ℕ) :
    IsContinuousLocalMartingale F P (stoppedProcess M (τ n)) := by
  have heq : stoppedProcess (stoppedProcess M (σ n)) (τ n) = stoppedProcess M (τ n) :=
    stoppedProcess_stoppedProcess_of_le_right (u := M) (τ := σ n) (σ := τ n) (hle n)
  rw [← heq]
  refine ⟨isLocalMartingale_stoppedProcess hcomp (hM n).toIsLocalMartingale ?_ (hτ n), ?_⟩
  · filter_upwards [(hM n).continuous] with ω hω
    exact hω.isRightContinuous
  · filter_upwards [(hM n).continuous] with ω hω
    exact continuous_stoppedProcess hω (τ n)

/-- A monotone process, stopped at any random time, has locally finite variation. -/
private lemma hasLocallyFiniteVariation_stoppedProcess_of_monotone {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω)
    (τ : Ω → WithTop ℝ≥0) : HasLocallyFiniteVariation P (stoppedProcess A τ) := by
  filter_upwards [hmono] with ω hω
  exact locallyBoundedVariationOn_of_monotone (Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess hω)

/-- A nondecreasing sequence in `WithTop ℝ≥0` which tends to `0` is identically `0`. -/
private lemma eq_zero_of_monotone_of_tendsto_zero {σ : ℕ → WithTop ℝ≥0}
    (hmono : Monotone σ) (htend : Tendsto σ atTop (𝓝 (0 : WithTop ℝ≥0))) :
    ∀ n, σ n = 0 := by
  intro n
  have hle : σ n ≤ (0 : WithTop ℝ≥0) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hmono hm
  exact le_antisymm hle bot_le

/-- The difference of two continuous local martingales on `[0, ζ)` is one, for the completed
filtration. -/
private lemma sub_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M N : ℝ≥0 → Ω → ℝ}
    (hm : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M)
    (hn : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ N) :
    IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ (fun t ω ↦ M t ω - N t ω) := by
  obtain ⟨N₁, σ₁, hσ₁, hN₁, hM₁⟩ := hm
  obtain ⟨N₂, σ₂, hσ₂, hN₂, hM₂⟩ := hn
  have hcomp : (F.completed P).IsCompleteFor P.completion :=
    (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)).2
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ₁ n ω) (σ₂ n ω)
  have hτann : IsAnnouncedBy (F.completed P) P.completion ζ τ :=
    isAnnouncedBy_min hσ₁ hσ₂
  refine ⟨fun t ω ↦ N₁ t ω - N₂ t ω, τ, hτann, fun n ↦ ?_, ?_⟩
  · have hτ : ∀ n, IsStoppingTime (F.completed P) (τ n) := hτann.isStoppingTime
    have h1 : IsContinuousLocalMartingale (F.completed P) P.completion (stoppedProcess N₁ (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess_of_le hcomp hN₁ hτ (fun n ω ↦ min_le_left _ _) n
    have h2 : IsContinuousLocalMartingale (F.completed P) P.completion (stoppedProcess N₂ (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess_of_le hcomp hN₂ hτ (fun n ω ↦ min_le_right _ _) n
    have hsub := IsLocalMartingale.sub hcomp h1.toIsLocalMartingale h2.toIsLocalMartingale
      (h1.continuous.mono fun ω hω ↦ hω.isRightContinuous)
      (h2.continuous.mono fun ω hω ↦ hω.isRightContinuous)
    refine ⟨hsub, ?_⟩
    filter_upwards [h1.continuous, h2.continuous] with ω hω1 hω2
    exact hω1.sub hω2
  · filter_upwards [hM₁, hM₂] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]

/-- The sum of two continuous local martingales on `[0, ζ)` is one, for the completed filtration. -/
private lemma add_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M N : ℝ≥0 → Ω → ℝ}
    (hm : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M)
    (hn : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ N) :
    IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ (fun t ω ↦ M t ω + N t ω) := by
  obtain ⟨N₁, σ₁, hσ₁, hN₁, hM₁⟩ := hm
  obtain ⟨N₂, σ₂, hσ₂, hN₂, hM₂⟩ := hn
  have hcomp : (F.completed P).IsCompleteFor P.completion :=
    (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)).2
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ₁ n ω) (σ₂ n ω)
  have hτann : IsAnnouncedBy (F.completed P) P.completion ζ τ :=
    isAnnouncedBy_min hσ₁ hσ₂
  refine ⟨fun t ω ↦ N₁ t ω + N₂ t ω, τ, hτann, fun n ↦ ?_, ?_⟩
  · have hτ : ∀ n, IsStoppingTime (F.completed P) (τ n) := hτann.isStoppingTime
    have h1 : IsContinuousLocalMartingale (F.completed P) P.completion (stoppedProcess N₁ (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess_of_le hcomp hN₁ hτ (fun n ω ↦ min_le_left _ _) n
    have h2 : IsContinuousLocalMartingale (F.completed P) P.completion (stoppedProcess N₂ (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess_of_le hcomp hN₂ hτ (fun n ω ↦ min_le_right _ _) n
    exact IsContinuousLocalMartingale.add hcomp h1 h2
  · filter_upwards [hM₁, hM₂] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]

/-- The opposite of a continuous local martingale on `[0, ζ)` is one, for the completed filtration.
-/
private lemma neg_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hm : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M) :
    IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ (fun t ω ↦ -M t ω) := by
  obtain ⟨N₁, σ₁, hσ₁, hN₁, hM₁⟩ := hm
  refine ⟨fun t ω ↦ -N₁ t ω, σ₁, hσ₁, fun n ↦ ?_, ?_⟩
  · change IsContinuousLocalMartingale (F.completed P) P.completion
      (fun t ω ↦ -stoppedProcess N₁ (σ₁ n) t ω)
    have h := IsContinuousLocalMartingale.const_mul (hN₁ n) (-1)
    convert h using 1
    funext t ω
    ring
  · filter_upwards [hM₁] with ω hω t ht
    rw [hω t ht]

/-- The difference of two continuous local martingales on `[0, ζ)` is a continuous local martingale
on `[0, ζ)`. -/
theorem sub {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M N : ℝ≥0 → Ω → ℝ} (hm : IsContinuousLocalMartingaleBefore F P ζ M) (hn : IsContinuousLocalMartingaleBefore F P ζ N) : IsContinuousLocalMartingaleBefore F P ζ (fun t ω ↦ M t ω - N t ω) :=
  LiveCompletion.live_iff.mpr (sub_completed (LiveCompletion.live_iff.mp hm) (LiveCompletion.live_iff.mp hn))

/-- The sum of two continuous local martingales on `[0, ζ)` is a continuous local martingale on
`[0, ζ)`. -/
theorem add {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M N : ℝ≥0 → Ω → ℝ} (hm : IsContinuousLocalMartingaleBefore F P ζ M) (hn : IsContinuousLocalMartingaleBefore F P ζ N) : IsContinuousLocalMartingaleBefore F P ζ (fun t ω ↦ M t ω + N t ω) :=
  LiveCompletion.live_iff.mpr (add_completed (LiveCompletion.live_iff.mp hm) (LiveCompletion.live_iff.mp hn))

/-- The opposite of a continuous local martingale on `[0, ζ)` is a continuous local martingale on
`[0, ζ)`. -/
theorem neg {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ} (hm : IsContinuousLocalMartingaleBefore F P ζ M) : IsContinuousLocalMartingaleBefore F P ζ (fun t ω ↦ -M t ω) :=
  LiveCompletion.live_iff.mpr (neg_completed (LiveCompletion.live_iff.mp hm))

/-- Uniqueness of the difference of continuous local martingales on `[0, ζ)` against a difference of
nondecreasing processes, for the completed filtration. -/
private lemma unique_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : NullMeasurableSpace Ω P → WithTop ℝ≥0}
    {A B M N : ℝ≥0 → NullMeasurableSpace Ω P → ℝ}
    (hm : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M)
    (hn : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ N)
    (hab : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω - N t ω = A t ω - B t ω)
    (hv : ∀ᵐ ω ∂P.completion, A 0 ω = B 0 ω ∧ Monotone (fun t ↦ A t ω) ∧ Monotone (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → A t ω = B t ω := by
  have hcomp : (F.completed P).IsCompleteFor P.completion :=
    (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)).2
  obtain ⟨D, σ, hσ, hD, hMD⟩ := sub_completed hm hn
  have hZzero (n : ℕ) : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0,
      stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) t ω = 0 := by
    let Y : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
      fun t ω ↦ stoppedProcess D (σ n) t ω - D 0 ω
    have hY : IsContinuousLocalMartingale (F.completed P) P.completion Y := by
      have hYeq : (fun t ω ↦ stoppedProcess D (σ n) t ω - stoppedProcess D (σ n) 0 ω) = Y := by
        funext t ω
        rw [stoppedProcess_zero_time]
      rw [← hYeq]
      exact IsContinuousLocalMartingale.sub_initial (hD n)
    have hYZ : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0,
        Y t ω = stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) t ω := by
      filter_upwards [hMD, hab, hv, hσ.mono, hσ.tendsto, hσ.lt] with ω hMDω habω hvω hmono hTend hLt t
      rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ ζ ω) with hζ0 | hζpos
      · have hζ0' : ζ ω = 0 := hζ0.symm
        have hTend0 : Tendsto (fun n ↦ σ n ω) atTop (𝓝 (0 : WithTop ℝ≥0)) := by
          simpa only [hζ0'] using hTend
        have hσ0 : σ n ω = 0 := eq_zero_of_monotone_of_tendsto_zero hmono hTend0 n
        have hstopD : stoppedProcess D (σ n) t ω = D 0 ω := by
          rw [stoppedProcess_eq_of_ge (i := t) (ω := ω) (by rw [hσ0]; exact zero_le),
            ← stoppedProcess_zero_time D (σ n) ω,
            stoppedProcess_eq_of_ge (i := 0) (ω := ω) (by rw [hσ0]; exact zero_le)]
        have hYval : Y t ω = 0 := by
          simp only [Y, hstopD, sub_self]
        have hZval : stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) t ω = 0 := by
          rw [stoppedProcess_eq_of_ge (i := t) (ω := ω) (by rw [hσ0]; exact zero_le), hσ0]
          change A 0 ω - B 0 ω = 0
          rw [hvω.1, sub_self]
        rw [hYval, hZval]
      · let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ n ω)).untopA
        have hs_lt : (s : WithTop ℝ≥0) < ζ ω := by
          have h1 : (s : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ n ω) := coe_untopA_min t (σ n ω)
          exact h1.trans_lt ((min_le_right _ _).trans_lt (hLt hζpos n))
        have h0_lt : ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω := hζpos
        have hD0 : D 0 ω = 0 := by
          rw [← hMDω 0 h0_lt, habω 0 h0_lt, hvω.1, sub_self]
        have hDs : D s ω = A s ω - B s ω := by
          rw [← hMDω s hs_lt, habω s hs_lt]
        dsimp only [Y, stoppedProcess]
        change D s ω - D 0 ω = A s ω - B s ω
        rw [hDs, hD0, sub_zero]
    have hvarZ : HasLocallyFiniteVariation P.completion
        (stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n)) := by
      have hA : HasLocallyFiniteVariation P.completion (stoppedProcess A (σ n)) :=
        hasLocallyFiniteVariation_stoppedProcess_of_monotone (hv.mono fun _ h ↦ h.2.1) (σ n)
      have hB : HasLocallyFiniteVariation P.completion (stoppedProcess B (σ n)) :=
        hasLocallyFiniteVariation_stoppedProcess_of_monotone (hv.mono fun _ h ↦ h.2.2) (σ n)
      have h := hasLocallyFiniteVariation_sub hA hB
      have heq : stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) =
          fun t ω ↦ stoppedProcess A (σ n) t ω - stoppedProcess B (σ n) t ω := by
        funext t ω
        rfl
      rw [heq]
      exact h
    have hvarY : HasLocallyFiniteVariation P.completion Y := by
      filter_upwards [hvarZ, hYZ] with ω hZω hEq
      rw [show (fun t ↦ Y t ω) = fun t ↦ stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) t ω from
        funext hEq]
      exact hZω
    have hYconst : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, Y t ω = Y 0 ω :=
      (hasLocallyFiniteVariation_iff_ae_const hcomp hY).mp hvarY
    have hYzero : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, Y t ω = 0 := by
      filter_upwards [hYconst] with ω hω t
      have h0 : Y 0 ω = 0 := by
        simp only [Y]
        rw [stoppedProcess_zero_time, sub_self]
      rw [hω t, h0]
    filter_upwards [hYZ, hYzero] with ω h1 h2 t
    rw [← h1 t, h2 t]
  have hAllZ : ∀ᵐ ω ∂P.completion, ∀ n : ℕ, ∀ t : ℝ≥0,
      stoppedProcess (fun t ω ↦ A t ω - B t ω) (σ n) t ω = 0 := ae_all_iff.2 hZzero
  filter_upwards [hAllZ, hσ.tendsto] with ω hZ hT t ht
  obtain ⟨n, hn⟩ := (hT.eventually (Ioi_mem_nhds ht)).exists
  have h := hZ n t
  rw [stoppedProcess_eq_of_le (i := t) (ω := ω) (u := fun t ω ↦ A t ω - B t ω) (le_of_lt hn)] at h
  exact sub_eq_zero.mp h

/-- If a difference of continuous local martingales on `[0, ζ)` equals a difference of nondecreasing
processes, then the two nondecreasing processes agree on `[0, ζ)`. -/
theorem unique {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {A B M N : ℝ≥0 → Ω → ℝ} (hm : IsContinuousLocalMartingaleBefore F P ζ M) (hn : IsContinuousLocalMartingaleBefore F P ζ N)
(hab : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω - N t ω = A t ω - B t ω)
(hv : ∀ᵐ ω ∂P, A 0 ω = B 0 ω ∧ Monotone (fun t ↦ A t ω) ∧ Monotone (fun t ↦ B t ω)) :
∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → A t ω = B t ω :=
  unique_completed (LiveCompletion.live_iff.mp hm) (LiveCompletion.live_iff.mp hn) hab hv

end Kallenberg.Internal.PotentialTheory.LiveDifference
