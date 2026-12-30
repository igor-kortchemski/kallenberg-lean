/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Kallenberg.Internal.Process.TailEvents

/-! # Auxiliary results: Descent of continuous local martingales

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`: continuous
local martingales on `[0, ζ)` are the same for a right-continuous filtration and for its completion,
and they have a progressive version. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

/-- A progressive process which is a continuous local martingale for the completed filtration is one
for the filtration itself. The paths need not be continuous on the exceptional null set. -/
theorem LiveCompletion.descend {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {N : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive F N)
    (hn : IsContinuousLocalMartingale (F.completed P) P.completion N) : IsContinuousLocalMartingale F P N := by
  obtain ⟨τ, hτ, hmart⟩ : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence (F.completed P) τ P.completion ∧
      ∀ n, Martingale (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) (F.completed P) P.completion := hn.exists_localizing
  choose σ hσ hστ using fun n ↦ exists_isStoppingTime_ae_eq_of_completed (hτ.isStoppingTime n)
  have hall : ∀ᵐ ω ∂P, ∀ n, σ n ω = τ n ω := ae_all_iff.2 hστ
  have hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ τ n ω := hτ.mono
  have htop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := hτ.tendsto_top
  refine ⟨⟨ha.stronglyAdapted, σ, ⟨⟨hσ, ?_⟩, ?_⟩, fun n ↦ ?_⟩, hn.continuous⟩
  · filter_upwards [hall, htop] with ω h1 h2
    simp only [h1]
    exact h2
  · filter_upwards [hall, hmono] with ω h1 h2
    simp only [h1]
    exact h2
  · have had : StronglyAdapted F fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω := fun t ↦
      (ha.stronglyAdapted_stoppedProcess (hσ n) t).sub ((ha.stronglyAdapted 0).mono (F.mono zero_le))
    refine martingale_of_completed had ((hmart n).congr (stronglyAdapted_completed had) fun t ↦ ?_)
    have h : ∀ᵐ ω ∂P, stoppedProcess N (τ n) t ω - N 0 ω = stoppedProcess N (σ n) t ω - N 0 ω := by
      filter_upwards [hστ n] with ω hω
      rw [stoppedProcess_congr_time hω]
    exact h

/-- A path which agrees up to the time `τ` with a path continuous after stopping at `τ` is
continuous on `[0, T]` for `T ≤ τ`. -/
private lemma continuousOn_of_stopped {Ω : Type*} {Z Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ stoppedProcess Z τ t ω) (hY : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Y t ω = Z t ω) {T : ℝ≥0}
    (hT : (T : WithTop ℝ≥0) ≤ τ ω) : ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  refine hc.continuousOn.congr fun t ht ↦ ?_
  have h : (t : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 ht.2).trans hT
  exact (hY t h).trans (stoppedProcess_eq_of_le h).symm

/-- A process that is a continuous local martingale on `[0, ζ)` for the completed filtration has a
witness which is progressive for the filtration itself, with optional times of this filtration. -/
private lemma exists_progressive_of_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsStronglyProgressive F N ∧ IsAnnouncedBy F P ζ σ ∧
      (∀ n, IsContinuousLocalMartingale F P (stoppedProcess N (σ n))) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω := by
  obtain ⟨Z, τ, hτ, hZ, hMZ⟩ : ∃ (Z : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy (F.completed P) P.completion ζ τ ∧
      (∀ n, IsContinuousLocalMartingale (F.completed P) P.completion (stoppedProcess Z (τ n))) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = Z t ω := h
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hcomp : (F.completed P).IsCompleteFor P.completion := (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)).2
  have hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ τ n ω := hτ.mono
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 (ζ ω)) := hτ.tendsto
  have hlt : ∀ᵐ ω ∂P, 0 < ζ ω → ∀ n, τ n ω < ζ ω := hτ.lt
  have hZc : ∀ᵐ ω ∂P, ∀ n, Continuous fun t ↦ stoppedProcess Z (τ n) t ω := ae_all_iff.2 fun n ↦ (hZ n).continuous
  -- the pointwise limit of the stopped processes, adapted to the completed filtration
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop fun n ↦ stoppedProcess Z (τ n) t ω
  have hYad : Adapted (F.completed P) Y := fun t ↦
    @MeasureTheory.measurable_limUnder_real Ω (F.completed P t)
      (fun n ↦ stoppedProcess Z (τ n) t)
      (fun n ↦ ((hZ n).stronglyAdapted t).measurable)
  have hY0 (ω : Ω) : Y 0 ω = Z 0 ω := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (stoppedProcess_zero_time Z (τ n) ω).symm
  have hYlive (ω : Ω) (hω : Tendsto (fun n ↦ τ n ω) atTop (𝓝 (ζ ω))) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < ζ ω) : Y t ω = Z t ω := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [hω.eventually (Ioi_mem_nhds ht)] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  -- up to each announcing time the limit is the witness, also on the paths with zero lifetime
  have hYZ : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → Y t ω = Z t ω := by
    filter_upwards [hmono, hlim, hlt] with ω h1 h2 h3 n t ht
    rcases eq_zero_or_pos (ζ ω) with h0 | h0
    · have h4 : (t : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := ht.trans ((h1.ge_of_tendsto h2 n).trans_eq h0)
      have h5 : t = 0 := le_antisymm (WithTop.coe_le_coe.1 h4) zero_le
      rw [h5, hY0]
    · exact hYlive ω h2 t (ht.trans_lt (h3 h0 n))
  obtain ⟨N, _, hN, _, _, hNY⟩ := exists_progressive_version_of_adapted_completed hYad
  have hNZ : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → N t ω = Z t ω := by
    filter_upwards [hNY, hYZ, hZc] with ω h1 h2 h3 n t ht
    exact ((h1 t (continuousOn_of_stopped (h3 n) (h2 n) ht)).2 t le_rfl).trans (h2 n t ht)
  choose σ hσ hστ using fun n ↦ exists_isStoppingTime_ae_eq_of_completed (hτ.isStoppingTime n)
  have hall : ∀ᵐ ω ∂P, ∀ n, σ n ω = τ n ω := ae_all_iff.2 hστ
  refine ⟨N, σ, hN, ⟨hσ, ?_, ?_, ?_⟩, fun n ↦ ?_, ?_⟩
  · filter_upwards [hall, hmono] with ω h1 h2
    simp only [h1]
    exact h2
  · filter_upwards [hall, hlim] with ω h1 h2
    simp only [h1]
    exact h2
  · filter_upwards [hall, hlt] with ω h1 h2
    simp only [h1]
    exact h2
  · refine LiveCompletion.descend (hN.stoppedProcess (hσ n)) (IsContinuousLocalMartingale.congr hcomp (hZ n) ?_)
    have h : Indistinguishable P (stoppedProcess Z (τ n)) (stoppedProcess N (σ n)) := by
      filter_upwards [hστ n, hNZ] with ω h1 h2 t
      rw [stoppedProcess_congr_time h1]
      exact (h2 n _ ((coe_untopA_min t (τ n ω)).trans_le (min_le_right _ _))).symm
    exact h
  · filter_upwards [hMZ, hNZ, hlim] with ω h1 h2 h3 t ht
    obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds ht)).exists
    exact (h1 t ht).trans (h2 n t (le_of_lt hn)).symm

/-- A continuous local martingale on `[0, ζ)` remains one for the completed filtration, with the
same witness. -/
private lemma completed_of_live {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ} (h : IsContinuousLocalMartingaleBefore F P ζ M) :
    IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M := by
  obtain ⟨N, σ, hσ, hN, hMN⟩ := h
  exact ⟨N, σ, ⟨fun n ↦ isStoppingTime_completed (hσ.isStoppingTime n), hσ.mono, hσ.tendsto, hσ.lt⟩,
    fun n ↦ isContinuousLocalMartingale_completed (hN n), hMN⟩

/-- For a right-continuous filtration, the continuous local martingales on `[0, ζ)` are the same for
the filtration and for its completion. -/
theorem LiveCompletion.live_iff {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ} :
    IsContinuousLocalMartingaleBefore F P ζ M ↔
      IsContinuousLocalMartingaleBefore (F.completed P) P.completion ζ M := by
  refine ⟨completed_of_live, fun h ↦ ?_⟩
  obtain ⟨N, σ, -, h⟩ := exists_progressive_of_completed h
  exact ⟨N, σ, h⟩

/-- For a right-continuous filtration, the process `N` in the definition of a continuous local
martingale on `[0, ζ)` can be taken progressive. -/
theorem LiveCompletion.progressive {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ} (h : IsContinuousLocalMartingaleBefore F P ζ M) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsStronglyProgressive F N ∧ IsAnnouncedBy F P ζ σ ∧
      (∀ n, IsContinuousLocalMartingale F P (stoppedProcess N (σ n))) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω :=
  exists_progressive_of_completed (completed_of_live h)

end Kallenberg.Internal.PotentialTheory
