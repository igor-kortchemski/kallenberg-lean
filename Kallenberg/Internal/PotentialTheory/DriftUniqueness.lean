/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Martingale.HittingTimes
import Kallenberg.Internal.Martingale.ContinuousTime
import Kallenberg.Compensator.PredictableCriteria
import Kallenberg.Internal.Compensator.Meyer
import Kallenberg.Internal.Semimartingales.Predictability
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.Paths
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
import Kallenberg.Internal.Semimartingales.NoiseSpace
-- `import all` for the private `martingale_augmentation`
import all Kallenberg.Internal.Semimartingales.NoiseSpace
import Mathlib.Probability.Martingale.Basic

/-! # Auxiliary results: Uniqueness under arbitrary filtrations

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section DriftUniqueness

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- A `min` at a finite truncation of `τ`, where `τ ≤ σ`, has the same untop. -/
private lemma untopA_min_untopA_of_le {τ σ : Ω → WithTop ℝ≥0} (h : τ ≤ σ) (t : ℝ≥0) (ω : Ω) :
    (min (((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA =
      (min (t : WithTop ℝ≥0) (τ ω)).untopA := by
  by_cases ha : min (t : WithTop ℝ≥0) (τ ω) = ⊤
  · have hσ : σ ω = ⊤ := top_le_iff.1 (ha.symm ▸ le_trans (min_le_right _ _) (h ω))
    rw [hσ, ha, min_top_right, WithTop.untopA_coe_nnreal]
  · have hcoe : (((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (τ ω) := by
      rw [WithTop.untopA_eq_untop ha]
      exact WithTop.coe_untop _ ha
    rw [hcoe, min_eq_left (le_trans (min_le_right _ _) (h ω))]

/-- Strong predictability is invariant under pointwise equality of processes. -/
private lemma isStronglyPredictable_of_pointwise_eq {𝓕 : Filtration ℝ≥0 m}
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable 𝓕 X) (h : ∀ t ω, X t ω = Y t ω) :
    IsStronglyPredictable 𝓕 Y := by
  have hfun : Function.uncurry X = Function.uncurry Y := by
    funext p
    exact h p.1 p.2
  show StronglyMeasurable[𝓕.predictable] (Function.uncurry Y)
  rw [← hfun]
  exact hX

/-- Strong predictability is preserved by the augmentation of the filtration. -/
private lemma isStronglyPredictable_augmentation [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable (𝓕.augmentation P) X := by
  refine hX.mono ?_
  refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
  · intro A hA
    exact measurableSet_predictable_singleton_bot_prod ((augmentation_isLeast 𝓕 P).1.2.2 ⊥ A hA)
  · intro i A hA
    exact measurableSet_predictable_Ioi_prod ((augmentation_isLeast 𝓕 P).1.2.2 i A hA)

/-- A right-continuous local martingale is a local martingale for the augmented filtration on the
completed space. -/
private lemma isLocalMartingale_augmentation [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    IsLocalMartingale (𝓕.augmentation P) P.completion M := by
  obtain ⟨σ, hσ, hmart⟩ := hM.exists_localizing
  have hσ' : IsLocalizingSequence (𝓕.augmentation P) σ P.completion :=
    { isStoppingTime := fun n t ↦ (augmentation_isLeast 𝓕 P).1.2.2 t _ (hσ.isStoppingTime n t)
      tendsto_top := hσ.tendsto_top
      mono := hσ.mono }
  refine ⟨fun t ↦ (hM.stronglyAdapted t).mono ((augmentation_isLeast 𝓕 P).1.2.2 t), σ, hσ', fun n ↦ ?_⟩
  refine Kallenberg.Internal.Semimartingales.NoiseSpace.martingale_augmentation (P := P) (hM := hmart n) ?_
  filter_upwards [hrc] with ω hω
  exact (Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess hω (σ n)).sub
    IsRightContinuous.const

/-- For a sequence announcing a time `ζ`, all its terms vanish when `ζ = 0`. -/
private lemma IsAnnouncedBy.eq_zero_of_eq_zero {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P ζ σ) : ∀ᵐ ω ∂P, ζ ω = 0 → ∀ n, σ n ω = 0 := by
  filter_upwards [hσ.mono, hσ.tendsto] with ω hmono htend hζ n
  have hle : σ n ω ≤ 0 := by
    simpa [hζ] using hmono.ge_of_tendsto htend n
  exact le_antisymm hle zero_le

/-- [kallenberg2021], Lemma 34.30: the compensator on `[0, ζ)` is almost surely unique. -/
theorem ae_eq_of_isCompensatorBefore [IsProbabilityMeasure P] {ζ : Ω → WithTop ℝ≥0}
    {Y A B : ℝ≥0 → Ω → ℝ} (hA : IsCompensatorBefore 𝓕 P ζ Y A)
    (hB : IsCompensatorBefore 𝓕 P ζ Y B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → A t ω = B t ω := by
  classical
  obtain ⟨ZA, BA, σA, hσA, hcompA, hagreeA⟩ := hA
  obtain ⟨ZB, BB, σB, hσB, hcompB, hagreeB⟩ := hB
  have hP' : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have : IsProbabilityMeasure P.completion := hP'
  obtain ⟨⟨h𝓕rc, h𝓕comp, hle⟩, -⟩ := augmentation_isLeast 𝓕 P
  have : (𝓕.augmentation P).IsRightContinuous := h𝓕rc
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σA n ω) (σB n ω)
  have hσA' (n : ℕ) : IsStoppingTime (𝓕.augmentation P) (σA n) :=
    fun t ↦ hle t _ ((hσA.isStoppingTime n) t)
  have hσB' (n : ℕ) : IsStoppingTime (𝓕.augmentation P) (σB n) :=
    fun t ↦ hle t _ ((hσB.isStoppingTime n) t)
  have hρ_st (n : ℕ) : IsStoppingTime (𝓕.augmentation P) (ρ n) := (hσA' n).min (hσB' n)
  have hρ_le_A (n : ℕ) : ρ n ≤ σA n := fun ω ↦ min_le_left _ _
  have hρ_le_B (n : ℕ) : ρ n ≤ σB n := fun ω ↦ min_le_right _ _
  have hBA0 (n : ℕ) (ω : Ω) : BA 0 ω = 0 := by
    rw [← stoppedProcess_zero_time BA (σA n) ω]
    exact (hcompA n).isIncreasingProcess.zero ω
  have hBB0 (n : ℕ) (ω : Ω) : BB 0 ω = 0 := by
    rw [← stoppedProcess_zero_time BB (σB n) ω]
    exact (hcompB n).isIncreasingProcess.zero ω
  have hkey (n : ℕ) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, stoppedProcess BA (ρ n) t ω = stoppedProcess BB (ρ n) t ω := by
    have hXA_aug : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess ZA (σA n) t ω - stoppedProcess BA (σA n) t ω) := by
      refine isLocalMartingale_augmentation (P := P) (hM := (hcompA n).isLocalMartingale) ?_
      filter_upwards [(hcompA n).isRightContinuous] with ω hω
      exact hω.sub ((hcompA n).isIncreasingProcess.isRightContinuous ω)
    have hMrc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZA (σA n) t ω - stoppedProcess BA (σA n) t ω := by
      filter_upwards [(hcompA n).isRightContinuous] with ω hω
      exact hω.sub ((hcompA n).isIncreasingProcess.isRightContinuous ω)
    have hMA_local : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω) := by
      have h := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess
        (P := P.completion) h𝓕comp hXA_aug hMrc (hρ_st n)
      refine IsLocalMartingale.congr_indistinguishable h𝓕comp h ?_
      filter_upwards with ω t
      change ZA (min ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : WithTop ℝ≥0) (σA n ω)).untopA ω -
          BA (min ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : WithTop ℝ≥0) (σA n ω)).untopA ω =
        ZA (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω - BA (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω
      rw [untopA_min_untopA_of_le (hρ_le_A n) t ω]
    have hXB_aug : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess ZB (σB n) t ω - stoppedProcess BB (σB n) t ω) := by
      refine isLocalMartingale_augmentation (P := P) (hM := (hcompB n).isLocalMartingale) ?_
      filter_upwards [(hcompB n).isRightContinuous] with ω hω
      exact hω.sub ((hcompB n).isIncreasingProcess.isRightContinuous ω)
    have hMrcB : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZB (σB n) t ω - stoppedProcess BB (σB n) t ω := by
      filter_upwards [(hcompB n).isRightContinuous] with ω hω
      exact hω.sub ((hcompB n).isIncreasingProcess.isRightContinuous ω)
    have hMB_local : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω) := by
      have h := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess
        (P := P.completion) h𝓕comp hXB_aug hMrcB (hρ_st n)
      refine IsLocalMartingale.congr_indistinguishable h𝓕comp h ?_
      filter_upwards with ω t
      change ZB (min ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : WithTop ℝ≥0) (σB n ω)).untopA ω -
          BB (min ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : WithTop ℝ≥0) (σB n ω)).untopA ω =
        ZB (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω - BB (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω
      rw [untopA_min_untopA_of_le (hρ_le_B n) t ω]
    have hZAρ_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZA (ρ n) t ω := by
      filter_upwards [(hcompA n).isRightContinuous] with ω hω
      have h := Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess hω (ρ n)
      simpa only [stoppedProcess_stoppedProcess_of_le_right (hρ_le_A n)] using h
    have hBAρ_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess BA (ρ n) t ω := by
      filter_upwards with ω
      have h := Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
        ((hcompA n).isIncreasingProcess.isRightContinuous ω) (ρ n)
      simpa only [stoppedProcess_stoppedProcess_of_le_right (hρ_le_A n)] using h
    have hZBρ_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZB (ρ n) t ω := by
      filter_upwards [(hcompB n).isRightContinuous] with ω hω
      have h := Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess hω (ρ n)
      simpa only [stoppedProcess_stoppedProcess_of_le_right (hρ_le_B n)] using h
    have hBBρ_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess BB (ρ n) t ω := by
      filter_upwards with ω
      have h := Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
        ((hcompB n).isIncreasingProcess.isRightContinuous ω) (ρ n)
      simpa only [stoppedProcess_stoppedProcess_of_le_right (hρ_le_B n)] using h
    have hMA_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω := by
      filter_upwards [hZAρ_rc, hBAρ_rc] with ω h1 h2 using h1.sub h2
    have hMA'_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ (stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω) -
          (stoppedProcess ZA (ρ n) 0 ω - stoppedProcess BA (ρ n) 0 ω) := by
      filter_upwards [hMA_rc] with ω hω using hω.sub IsRightContinuous.const
    have hMB_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω := by
      filter_upwards [hZBρ_rc, hBBρ_rc] with ω h1 h2 using h1.sub h2
    have hMB'_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ (stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω) -
          (stoppedProcess ZB (ρ n) 0 ω - stoppedProcess BB (ρ n) 0 ω) := by
      filter_upwards [hMB_rc] with ω hω using hω.sub IsRightContinuous.const
    have hD_local : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ ((stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω) -
          (stoppedProcess ZA (ρ n) 0 ω - stoppedProcess BA (ρ n) 0 ω)) -
          ((stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω) -
          (stoppedProcess ZB (ρ n) 0 ω - stoppedProcess BB (ρ n) 0 ω))) :=
      IsLocalMartingale.sub h𝓕comp
        (IsLocalMartingale.sub_initial hMA_local)
        (IsLocalMartingale.sub_initial hMB_local)
        hMA'_rc hMB'_rc
    let G : Set Ω := {ω |
      (ζ ω = 0 → σA n ω = 0 ∧ σB n ω = 0) ∧
      (0 < ζ ω → ρ n ω < ζ ω) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
        Y t ω = ZA t ω ∧ A t ω = BA t ω ∧ Y t ω = ZB t ω ∧ B t ω = BB t ω)}
    have hG_ae : ∀ᵐ ω ∂P.completion, ω ∈ G := by
      filter_upwards [hagreeA, hagreeB, IsAnnouncedBy.eq_zero_of_eq_zero (P := P) hσA, IsAnnouncedBy.eq_zero_of_eq_zero (P := P) hσB,
        hσA.lt, hσB.lt] with ω hYA hYB hzA hzB hltA hltB
      refine ⟨fun hζ ↦ ⟨hzA hζ n, hzB hζ n⟩, fun hpos ↦ ?_, fun t ht ↦ ?_⟩
      · exact (min_le_left _ _).trans_lt (hltA hpos n)
      · exact ⟨(hYA t ht).1, (hYA t ht).2, (hYB t ht).1, (hYB t ht).2⟩
    have hpoint (ω : Ω) (hω : ω ∈ G) :
        ∀ t : ℝ≥0,
          -(((stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω) -
            (stoppedProcess ZA (ρ n) 0 ω - stoppedProcess BA (ρ n) 0 ω)) -
            ((stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω) -
            (stoppedProcess ZB (ρ n) 0 ω - stoppedProcess BB (ρ n) 0 ω))) =
          stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω := by
      intro t
      by_cases hζ : ζ ω = 0
      · have hρ0 : ρ n ω = 0 := by
          obtain ⟨h1, h2⟩ := hω.1 hζ
          simp [ρ, h1, h2]
        have hstop (M : ℝ≥0 → Ω → ℝ) : stoppedProcess M (ρ n) t ω = M 0 ω := by
          have hmin : min (t : WithTop ℝ≥0) (ρ n ω) = (0 : WithTop ℝ≥0) := by
            rw [hρ0, min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0))]
          rw [show stoppedProcess M (ρ n) t ω =
            M (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω from rfl, hmin]
          rw [show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopA_coe_nnreal]
        have h0ZA : stoppedProcess ZA (ρ n) 0 ω = ZA 0 ω := stoppedProcess_zero_time ZA (ρ n) ω
        have h0ZB : stoppedProcess ZB (ρ n) 0 ω = ZB 0 ω := stoppedProcess_zero_time ZB (ρ n) ω
        have h0BA : stoppedProcess BA (ρ n) 0 ω = BA 0 ω := stoppedProcess_zero_time BA (ρ n) ω
        have h0BB : stoppedProcess BB (ρ n) 0 ω = BB 0 ω := stoppedProcess_zero_time BB (ρ n) ω
        rw [hstop ZA, hstop ZB, hstop BA, hstop BB, h0ZA, h0ZB, h0BA, h0BB,
          hBA0 n ω, hBB0 n ω]
        ring
      · have hpos : 0 < ζ ω := lt_of_le_of_ne zero_le (Ne.symm hζ)
        have hρlt : ρ n ω < ζ ω := hω.2.1 hpos
        have hminlt (s : ℝ≥0) :
            ((min (s : WithTop ℝ≥0) (ρ n ω)).untopA : WithTop ℝ≥0) < ζ ω := by
          rw [coe_untopA_min]
          exact (min_le_right _ _).trans_lt hρlt
        have hZt (s : ℝ≥0) :
            stoppedProcess ZA (ρ n) s ω = stoppedProcess ZB (ρ n) s ω := by
          have h1 : Y (min (s : WithTop ℝ≥0) (ρ n ω)).untopA ω =
              ZA (min (s : WithTop ℝ≥0) (ρ n ω)).untopA ω :=
            (hω.2.2 _ (hminlt s)).1
          have h2 : Y (min (s : WithTop ℝ≥0) (ρ n ω)).untopA ω =
              ZB (min (s : WithTop ℝ≥0) (ρ n ω)).untopA ω :=
            (hω.2.2 _ (hminlt s)).2.2.1
          simpa only [stoppedProcess] using h1.symm.trans h2
        have h0BA' : stoppedProcess BA (ρ n) 0 ω = 0 := by
          rw [stoppedProcess_zero_time, hBA0 n ω]
        have h0BB' : stoppedProcess BB (ρ n) 0 ω = 0 := by
          rw [stoppedProcess_zero_time, hBB0 n ω]
        rw [hZt t, hZt 0, h0BA', h0BB']
        ring
    have hpred_V : IsStronglyPredictable (𝓕.augmentation P)
        (fun t ω ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω) := by
      have hBA_pred : IsStronglyPredictable (𝓕.augmentation P) (stoppedProcess BA (ρ n)) := by
        have h1 := isStronglyPredictable_augmentation (P := P) (hcompA n).isPredictable
        have h2 := Kallenberg.Internal.Semimartingales.isStronglyPredictable_stoppedProcess h1 (hρ_st n)
        exact isStronglyPredictable_of_pointwise_eq h2 fun t ω ↦
          congrFun (congrFun (stoppedProcess_stoppedProcess_of_le_right (u := BA) (τ := σA n) (σ := ρ n) (hρ_le_A n)) t) ω
      have hBB_pred : IsStronglyPredictable (𝓕.augmentation P) (stoppedProcess BB (ρ n)) := by
        have h1 := isStronglyPredictable_augmentation (P := P) (hcompB n).isPredictable
        have h2 := Kallenberg.Internal.Semimartingales.isStronglyPredictable_stoppedProcess h1 (hρ_st n)
        exact isStronglyPredictable_of_pointwise_eq h2 fun t ω ↦
          congrFun (congrFun (stoppedProcess_stoppedProcess_of_le_right (u := BB) (τ := σB n) (σ := ρ n) (hρ_le_B n)) t) ω
      exact Kallenberg.Internal.Compensator.isStronglyPredictable_sub hBA_pred hBB_pred
    have hV_rc : ∀ᵐ ω ∂P.completion,
        IsRightContinuous fun t ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω := by
      filter_upwards [hBAρ_rc, hBBρ_rc] with ω h1 h2 using h1.sub h2
    have hV_local : IsLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω) := by
      have h_neg : IsLocalMartingale (𝓕.augmentation P) P.completion
          (fun t ω ↦ -(((stoppedProcess ZA (ρ n) t ω - stoppedProcess BA (ρ n) t ω) -
            (stoppedProcess ZA (ρ n) 0 ω - stoppedProcess BA (ρ n) 0 ω)) -
            ((stoppedProcess ZB (ρ n) t ω - stoppedProcess BB (ρ n) t ω) -
            (stoppedProcess ZB (ρ n) 0 ω - stoppedProcess BB (ρ n) 0 ω)))) :=
        IsLocalMartingale.neg hD_local
      refine IsLocalMartingale.congr_indistinguishable h𝓕comp h_neg ?_
      filter_upwards [hG_ae] with ω hω t
      exact hpoint ω hω t
    have hV_cont : ∀ᵐ ω ∂P.completion,
        Continuous fun t ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω :=
      Kallenberg.ae_continuous_of_isStronglyPredictable h𝓕comp hV_local hV_rc hpred_V
    have hV_var : HasLocallyFiniteVariation P.completion
        (fun t ω ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω) := by
      have hBA_var : HasLocallyFiniteVariation P.completion (stoppedProcess BA (ρ n)) := by
        filter_upwards with ω
        refine locallyBoundedVariationOn_of_monotone fun s t hst ↦ ?_
        have h := monotone_stoppedProcess (τ := ρ n) ((hcompA n).isIncreasingProcess.mono ω) hst
        simp only [stoppedProcess] at h ⊢
        rw [untopA_min_untopA_of_le (hρ_le_A n) s ω, untopA_min_untopA_of_le (hρ_le_A n) t ω] at h
        exact h
      have hBB_var : HasLocallyFiniteVariation P.completion (stoppedProcess BB (ρ n)) := by
        filter_upwards with ω
        refine locallyBoundedVariationOn_of_monotone fun s t hst ↦ ?_
        have h := monotone_stoppedProcess (τ := ρ n) ((hcompB n).isIncreasingProcess.mono ω) hst
        simp only [stoppedProcess] at h ⊢
        rw [untopA_min_untopA_of_le (hρ_le_B n) s ω, untopA_min_untopA_of_le (hρ_le_B n) t ω] at h
        exact h
      exact hasLocallyFiniteVariation_sub hBA_var hBB_var
    have hV_clm : IsContinuousLocalMartingale (𝓕.augmentation P) P.completion
        (fun t ω ↦ stoppedProcess BA (ρ n) t ω - stoppedProcess BB (ρ n) t ω) :=
      ⟨hV_local, hV_cont⟩
    have hconst := (Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_iff_ae_const
      (P := P.completion) h𝓕comp hV_clm).1 hV_var
    filter_upwards [hconst] with ω hω t
    have h0 : stoppedProcess BA (ρ n) 0 ω - stoppedProcess BB (ρ n) 0 ω = 0 := by
      rw [stoppedProcess_zero_time, stoppedProcess_zero_time, hBA0 n ω, hBB0 n ω, sub_self]
    exact sub_eq_zero.1 ((hω t).trans h0)
  filter_upwards [ae_all_iff.2 hkey, hagreeA, hagreeB, hσA.tendsto, hσB.tendsto] with
    ω hk hYA hYB htA htB
  intro t ht
  have htend : Tendsto (fun n ↦ ρ n ω) atTop (𝓝 (ζ ω)) :=
    by simpa only [ρ, min_self] using htA.min htB
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds ht)).exists
  have h1 := hk n t
  rw [stoppedProcess_eq_of_le (le_of_lt hn), stoppedProcess_eq_of_le (le_of_lt hn)] at h1
  rw [(hYA t ht).2, (hYB t ht).2]
  exact h1

end DriftUniqueness

end Kallenberg.Internal.PotentialTheory
