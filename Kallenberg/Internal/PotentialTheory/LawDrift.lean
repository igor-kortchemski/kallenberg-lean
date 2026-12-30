/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.InitialSlices
public import Kallenberg.Internal.PotentialTheory.ExitAnnouncement
-- `import all` for the private `continuous_stopped_of_live`
import all Kallenberg.Internal.PotentialTheory.ContinuousDrift
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
public import Kallenberg.Internal.PotentialTheory.DomainValues
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
-- `import all` for the private `ae_eval_zero_mem_bind`
import all Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
import Kallenberg.Internal.Martingale.ContinuousTime
import Kallenberg.Compensator.DoobMeyer
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.Semimartingales.Predictability
import Kallenberg.Internal.Process.TailEvents
import Mathlib.Topology.Order.LeftRightLim

/-! # Auxiliary results: Doob–Meyer and deletion of the exit jump

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`: for
one initial law, the compensator of `-f(X)` on `[0, ζ_D)` has a version which is continuous on
`[0, ∞)` and constant from `ζ_D` on. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.LawDrift

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

/-! ### Deletion of the jump at the lifetime, for one path -/

/-- For a nondecreasing path `b` which is continuous on `[0, ζ)`, the limit of the paths stopped at
times `s n < ζ` tending to `ζ` is `b` before `ζ`; it is nondecreasing and continuous, and constant
from `ζ` on. -/
private lemma limUnder_stopped {b : ℝ≥0 → ℝ} (hb : Monotone b) {ζ : WithTop ℝ≥0} (hc : ContinuousOn b {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ})
    {s : ℕ → WithTop ℝ≥0} (hs : Tendsto s atTop (𝓝 ζ)) (hlt : ∀ n, s n < ζ) {c : ℝ≥0 → ℝ}
    (hcb : ∀ t, c t = limUnder atTop fun n ↦ b (min (t : WithTop ℝ≥0) (s n)).untopA) :
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ → c t = b t) ∧ Monotone c ∧ Continuous c ∧ ∀ u t : ℝ≥0, ζ ≤ u → u ≤ t → c t = c u := by
  have hlive (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < ζ) : c t = b t := by
    rw [hcb]
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs.eventually (Ioi_mem_nhds ht)] with n hn
    rw [min_eq_left (le_of_lt hn)]
    rfl
  cases ζ with
  | top =>
    have hcb' : c = b := funext fun t ↦ hlive t (WithTop.coe_lt_top t)
    refine ⟨hlive, hcb' ▸ hb, ?_, fun u t hu ↦ absurd hu (not_le_of_gt (WithTop.coe_lt_top u))⟩
    rw [hcb', ← continuousOn_univ]
    exact hc.mono fun t _ ↦ WithTop.coe_lt_top t
  | coe z =>
    have hpast (t : ℝ≥0) (ht : z ≤ t) : c t = Function.leftLim b z := by
      rw [hcb]
      have h1 (n : ℕ) : (((min (t : WithTop ℝ≥0) (s n)).untopA : ℝ≥0) : WithTop ℝ≥0) = s n := by
        rw [coe_untopA_min, min_eq_right ((hlt n).le.trans (WithTop.coe_le_coe.2 ht))]
      have h2 : Tendsto (fun n ↦ (min (t : WithTop ℝ≥0) (s n)).untopA) atTop (𝓝 z) := by
        rw [WithTop.isEmbedding_coe.tendsto_nhds_iff]
        exact hs.congr fun n ↦ (h1 n).symm
      have h3 (n : ℕ) : (min (t : WithTop ℝ≥0) (s n)).untopA < z := WithTop.coe_lt_coe.1 ((h1 n).trans_lt (hlt n))
      exact Tendsto.limUnder_eq ((hb.tendsto_leftLim z).comp (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall h3⟩))
    refine ⟨hlive, fun u t hut ↦ ?_, continuous_iff_continuousAt.2 fun t ↦ ?_, fun u t hu hut ↦ ?_⟩
    · rcases lt_or_ge t z with htz | htz
      · rw [hlive t (WithTop.coe_lt_coe.2 htz), hlive u (WithTop.coe_lt_coe.2 (hut.trans_lt htz))]
        exact hb hut
      · rw [hpast t htz]
        rcases lt_or_ge u z with huz | huz
        · rw [hlive u (WithTop.coe_lt_coe.2 huz)]
          exact hb.le_leftLim huz
        · rw [hpast u huz]
    · rcases lt_trichotomy t z with htz | rfl | htz
      · have h1 : ∀ᶠ u : ℝ≥0 in 𝓝 t, (u : WithTop ℝ≥0) < z := (gt_mem_nhds htz).mono fun u hu ↦ WithTop.coe_lt_coe.2 hu
        exact (hc.continuousAt h1).congr_of_eventuallyEq (h1.mono hlive)
      · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
        · refine Tendsto.congr' ?_ (hpast t le_rfl ▸ hb.tendsto_leftLim t)
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (hlive u (WithTop.coe_lt_coe.2 hu)).symm
        · refine continuousWithinAt_const.congr (fun u hu ↦ hpast u (le_of_lt hu)) (hpast t le_rfl)
      · refine (continuousAt_const (y := Function.leftLim b z)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds htz] with u hu
        exact hpast u hu.le
    · have hu' : z ≤ u := WithTop.coe_le_coe.1 hu
      rw [hpast u hu', hpast t (hu'.trans hut)]

/-! ### The clock of a process killed at an announced time -/

/-- A local submartingale with almost surely right-continuous paths remains one for the completed
filtration. -/
private lemma isLocalSubmartingale_completed {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {Y : ℝ≥0 → Ω → ℝ} (h : IsLocalSubmartingale F P Y) (hr : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) :
    IsLocalSubmartingale (F.completed P) P.completion Y := by
  have haug : F.augmentation P = F.completed P := by
    unfold Filtration.augmentation
    rw [Filtration.IsRightContinuous.eq (𝓕 := F)]
  obtain ⟨τ, hτ, hm⟩ := h.exists_localizing
  refine ⟨adapted_completed h.adapted, τ, isLocalizingSequence_completed hτ, fun n ↦ ?_⟩
  have h1 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess Y (τ n) t ω - Y 0 ω := by
    filter_upwards [hr] with ω hω t
    exact (isRightContinuous_stoppedProcess hω (τ n) t).sub continuousWithinAt_const
  have h2 := Kallenberg.Internal.Martingale.submartingale_augmentation (P := P) (hm n) h1
  rwa [haug] at h2

/-- Let `V` be adapted and almost surely continuous on `[0, ζ)`, where `ζ > 0` is announced, and let
`-V`, set to `0` from `ζ` on, be a local submartingale with almost surely right-continuous paths.
Then the compensator of `-V` on `[0, ζ)` has an adapted version whose paths are almost surely null
at `0`, nondecreasing and continuous on `[0, ∞)`, and constant from `ζ` on. -/
theorem exists_clock {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {V Y : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy F P ζ σ)
    (hζ : ∀ᵐ ω ∂P, 0 < ζ ω) (hV : Adapted F V) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ V t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω})
    (hYV : ∀ (ω : Ω) (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → Y t ω = -V t ω) (hY : IsLocalSubmartingale F P Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) :
    ∃ A : ℝ≥0 → Ω → ℝ, Adapted F A ∧
      (∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧ ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → A t ω = A s ω) ∧
      IsContinuousLocalMartingaleBefore F P ζ (fun t ω ↦ V t ω + A t ω) ∧ IsCompensatorBefore F P ζ (fun t ω ↦ -V t ω) A := by
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := F)
  have hann : IsAnnouncedBy (F.completed P) P.completion ζ σ :=
    ⟨fun n ↦ isStoppingTime_completed (hσ.isStoppingTime n), hσ.mono, hσ.tendsto, hσ.lt⟩
  have hYc := isLocalSubmartingale_completed hY hr
  obtain ⟨B, hB⟩ := (Kallenberg.exists_isCompensator_and_unique hcomp hYc hr).1
  have hBr (ω : Ω) := hB.isIncreasingProcess.isRightContinuous ω
  have hlt : ∀ᵐ ω ∂P, ∀ n, σ n ω < ζ ω := by
    filter_upwards [hζ, hσ.lt] with ω h1 h2
    exact h2 h1
  -- the stopped processes and their compensators are continuous
  have hYs (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess Y (σ n) t ω := by
    filter_upwards [hc, hlt] with ω h1 h2
    exact continuous_stopped_of_live (Y := fun t ω ↦ -V t ω) h1.neg (fun t ht ↦ (hYV ω t ht).symm) (.inr (h2 n))
  have hMs (n : ℕ) : IsLocalMartingale (F.completed P) P.completion (stoppedProcess (fun t ω ↦ Y t ω - B t ω) (σ n)) := by
    refine Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess hcomp hB.isLocalMartingale ?_ (hann.isStoppingTime n)
    filter_upwards [hr] with ω hω t
    exact (hω t).sub (hBr ω t)
  have hBs (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess B (σ n) t ω :=
    ContinuousDrift.continuousPart hcomp
      (fun t ↦ (stronglyAdapted_stoppedProcess_of_rc hcomp (fun t ↦ (hYc.adapted t).stronglyMeasurable) hr (hann.isStoppingTime n) t).measurable)
      (hYs n) (Kallenberg.Internal.Semimartingales.isStronglyPredictable_stoppedProcess hB.isPredictable (hann.isStoppingTime n)) (hMs n)
      fun ω ↦ isRightContinuous_stoppedProcess (hBr ω) (σ n)
  -- the limit of the stopped compensators has no jump at the lifetime
  let C : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop fun n ↦ stoppedProcess B (σ n) t ω
  have hCa : Adapted (F.completed P) C := fun t ↦
    @MeasureTheory.measurable_limUnder_real Ω (F.completed P t)
      (fun n ↦ stoppedProcess B (σ n) t)
      (fun n ↦ (stronglyAdapted_stoppedProcess_of_rc hcomp
        (fun t ↦ (hB.isIncreasingProcess.adapted t).stronglyMeasurable) (.of_forall hBr)
        (hann.isStoppingTime n) t).measurable)
  have hC : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → C t ω = B t ω) ∧ Monotone (fun t ↦ C t ω) ∧ Continuous (fun t ↦ C t ω) ∧
      ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → C t ω = C s ω := by
    filter_upwards [ae_all_iff.2 hBs, hσ.tendsto, hlt] with ω h1 h2 h3
    refine limUnder_stopped (hB.isIncreasingProcess.mono ω) (fun t ht ↦ ?_) h2 h3 fun t ↦ rfl
    obtain ⟨n, hn⟩ := (h2.eventually (Ioi_mem_nhds ht)).exists
    have hn' : (t : WithTop ℝ≥0) < σ n ω := hn
    refine ((h1 n).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [WithTop.continuous_coe.continuousAt.eventually (gt_mem_nhds hn')] with s hs
    exact (stoppedProcess_eq_of_le (le_of_lt hs)).symm
  -- a version for the filtration itself
  obtain ⟨A, _, hA, _, _, hAC⟩ := exists_progressive_version_of_adapted_completed hCa
  have hAC' : ∀ᵐ ω ∂P, ∀ t, A t ω = C t ω := by
    filter_upwards [hAC, hC] with ω h1 h2 t
    exact (h1 t h2.2.2.1.continuousOn).2 t le_rfl
  have hAp : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
      ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → A t ω = A s ω := by
    filter_upwards [hAC', hC, hζ] with ω h1 h2 h3
    simp only [h1]
    exact ⟨(h2.1 0 h3).trans (hB.isIncreasingProcess.zero ω), h2.2⟩
  have hAB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → A t ω = B t ω := by
    filter_upwards [hAC', hC] with ω h1 h2 t ht
    exact (h1 t).trans (h2.1 t ht)
  have hMc (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess (fun t ω ↦ Y t ω - B t ω) (σ n) t ω := by
    filter_upwards [hYs n, hBs n] with ω h1 h2
    exact h1.sub h2
  have hneg : IsContinuousLocalMartingaleBefore F P ζ fun t ω ↦ -V t ω - A t ω := by
    refine LiveCompletion.live_iff.2 ⟨fun t ω ↦ Y t ω - B t ω, σ, hann, fun n ↦ ⟨hMs n, hMc n⟩, ?_⟩
    have h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → -V t ω - A t ω = Y t ω - B t ω := by
      filter_upwards [hAB] with ω h1 t ht
      rw [h1 t ht, hYV ω t ht]
    exact h
  have hpos : IsContinuousLocalMartingaleBefore F P ζ fun t ω ↦ V t ω + A t ω := by
    refine LiveCompletion.live_iff.2 ⟨fun t ω ↦ -(Y t ω - B t ω), σ, hann, fun n ↦ ⟨Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg (hMs n), ?_⟩, ?_⟩
    · have h : ∀ᵐ ω ∂P, Continuous fun t ↦ -stoppedProcess (fun t ω ↦ Y t ω - B t ω) (σ n) t ω := (hMc n).mono fun ω h1 ↦ h1.neg
      exact h
    · have h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → V t ω + A t ω = -(Y t ω - B t ω) := by
        filter_upwards [hAB] with ω h1 t ht
        rw [h1 t ht, hYV ω t ht]
        ring
      exact h
  refine ⟨A, fun t ↦ (hA.stronglyAdapted t).measurable, hAp, hpos, ?_⟩
  refine (isCompensatorBefore_iff_of_ae_continuousOn (fun t ↦ (hV t).neg) (hc.mono fun ω h ↦ h.neg)).2 ⟨?_, hneg⟩
  filter_upwards [hAp] with ω h
  exact ⟨fun _ ↦ h.1, h.2.1.monotoneOn _, h.2.2.1.continuousOn⟩

/-! ### The clock of an excessive function under one initial law -/

/-- Step for [kallenberg2021], Theorem 34.29: for a function `f` excessive and finite on the open
set `D` and one initial law `μ` carried by `D`, there is an adapted process `A` which, almost
surely, is null at `0`, nondecreasing and continuous on `[0, ∞)` and constant from `ζ_D` on, such
that `f(X) + A` is a continuous local martingale on `[0, ζ_D)` and `A` is the compensator of `-f(X)`
there. The integral of `f` for `μ` can be infinite. -/
theorem law_clock {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    ∃ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, Adapted (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) A ∧
      (∀ᵐ ω ∂μ.bind Q, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
        ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → A t ω = A s ω) ∧
      IsContinuousLocalMartingaleBefore (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (μ.bind Q) (domainExitTime D)
        (fun t ω ↦ valueInDomain D f t ω + A t ω) ∧
      IsCompensatorBefore (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (μ.bind Q) (domainExitTime D)
        (fun t ω ↦ -valueInDomain D f t ω) A := by
  have hrc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  have hQm : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hP : IsProbabilityMeasure (μ.bind Q) := isProbabilityMeasure_bind Q.aemeasurable (.of_forall fun x ↦ hQm.isProbabilityMeasure x)
  obtain ⟨h1, h2, h3⟩ := InitialSlices.isLocalSubmartingale_neg_and_continuousOn_of_measure_compl_eq_zero hQ hD hf hfin μ hμ
  have h0 := ae_eval_zero_mem_bind hQ hD hμ
  exact exists_clock (isAnnouncedBy_domainExitTime hD h0) (h0.mono fun ω h ↦ domainExitTime_pos_of_mem hD h)
    (adapted_valueInDomain_and_eq hD hf.measurable).1 h2 (fun ω t ht ↦ ite_eq_left ht) h1 h3

end Kallenberg.Internal.PotentialTheory.LawDrift
