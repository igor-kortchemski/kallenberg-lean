/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.KilledRestart
public import Kallenberg.Internal.PotentialTheory.LiveDifference
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Kallenberg.Internal.PotentialTheory.SameKilledClock
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Order.MonotoneContinuity

/-! # Auxiliary results: Comparison with a reference clock

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`.

A continuous local martingale on `[0, ζ)`, read from a fixed time `h` on, is a continuous local
martingale on `[0, ζ - h)` for the shifted filtration (`ClockIncrements.shift`). Consequently the
increments after `h > 0` of a compensating clock `B` under an initial law `μ` are those of a clock
`A` built under a reference law, evaluated on the shifted path (`ClockIncrements.increment`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.ClockIncrements

/-- Subtraction of a finite time preserves a strict inequality whose upper side stays positive. -/
private lemma sub_coe_lt_sub_coe {h : ℝ≥0} {a b : WithTop ℝ≥0} (hab : a < b) (hb : 0 < b - (h : WithTop ℝ≥0)) :
    a - (h : WithTop ℝ≥0) < b - (h : WithTop ℝ≥0) := by
  rcases le_total a h with ha | ha
  · rwa [tsub_eq_zero_of_le ha]
  · exact (WithTop.addLECancellable_coe h).tsub_lt_tsub_right_of_le ha hab

/-- For an optional time `σ` of a filtration, `σ - h` is an optional time of the filtration shifted
by `h`. -/
private lemma isStoppingTime_sub {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) (h : ℝ≥0) :
    IsStoppingTime (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) fun ω ↦ σ ω - (h : WithTop ℝ≥0) := by
  intro t
  have heq : {ω | σ ω - (h : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | σ ω ≤ ((t + h : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_add, tsub_le_iff_right]
  rw [heq]
  exact hσ (t + h)

/-- The process read from the time `h` on and stopped at `σ - h`, in terms of the process stopped at
`σ`. -/
private lemma stoppedProcess_shift {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (h t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun t ω ↦ u (t + h) ω) (fun ω ↦ σ ω - (h : WithTop ℝ≥0)) t ω =
      stoppedProcess u σ (t + h) ω - stoppedProcess u σ h ω + u h ω := by
  rcases le_total (σ ω) h with hs | hs
  · have h1 : σ ω ≤ ((t + h : ℝ≥0) : WithTop ℝ≥0) := hs.trans (WithTop.coe_le_coe.2 le_add_self)
    have h0 : σ ω - (h : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) := tsub_eq_zero_of_le hs
    rw [stoppedProcess_eq_of_ge h1, stoppedProcess_eq_of_ge hs, sub_self, zero_add]
    have h2 : (min (t : WithTop ℝ≥0) (σ ω - (h : WithTop ℝ≥0))).untopA = 0 := by
      rw [h0, min_eq_right (WithTop.coe_le_coe.2 zero_le), WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    simp only [stoppedProcess, h2, zero_add]
  · rw [stoppedProcess_eq_of_le (u := u) (i := h) hs, sub_add_cancel]
    rcases le_total ((t + h : ℝ≥0) : WithTop ℝ≥0) (σ ω) with ht | ht
    · have h1 : (t : WithTop ℝ≥0) ≤ σ ω - (h : WithTop ℝ≥0) := by
        refine (WithTop.addLECancellable_coe h).le_tsub_of_add_le_right ?_
        simpa only [WithTop.coe_add] using ht
      rw [stoppedProcess_eq_of_le ht]
      exact stoppedProcess_eq_of_le (u := fun t ω ↦ u (t + h) ω) (τ := fun ω ↦ σ ω - (h : WithTop ℝ≥0)) h1
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
      rw [← hr] at hs ht
      have hhr : h ≤ r := WithTop.coe_le_coe.1 hs
      have hrt : r ≤ t + h := WithTop.coe_le_coe.1 ht
      have h1 : (min (t : WithTop ℝ≥0) (σ ω - (h : WithTop ℝ≥0))).untopA = r - h := by
        rw [← hr, ← WithTop.coe_sub, min_eq_right (WithTop.coe_le_coe.2 (tsub_le_iff_right.2 hrt)), WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      have h2 : (min ((t + h : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA = r := by
        rw [← hr, min_eq_right ht, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      simp only [stoppedProcess, h1, h2, tsub_add_cancel_of_le hhr]

/-- The increments of a martingale after a fixed time form a martingale for the shifted filtration.
-/
private lemma martingale_shift {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y F P) (h : ℝ≥0) :
    Martingale (fun t ω ↦ Y (t + h) ω - Y h ω) (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) P := by
  have h1 : Martingale (fun t ↦ Y (t + h)) (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) P :=
    ⟨fun t ↦ hY.1 (t + h), fun s t hst ↦ hY.2 (s + h) (t + h) (add_le_add_left hst h)⟩
  have h2 : Martingale (fun _ : ℝ≥0 ↦ Y h) (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) P := by
    refine martingale_const_fun _ _ ?_ (hY.integrable h)
    exact (hY.1 h).mono (F.mono le_add_self)
  exact h1.sub h2

/-- A continuous local martingale read from a fixed time on is one for the shifted filtration. -/
private lemma isContinuousLocalMartingale_shift {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ≥0 → Ω → ℝ} (hL : IsContinuousLocalMartingale F P L) (h : ℝ≥0) :
    IsContinuousLocalMartingale (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) P fun t ω ↦ L (t + h) ω := by
  obtain ⟨τ, hτ, hm⟩ := hL.exists_localizing
  refine ⟨⟨fun t ↦ hL.stronglyAdapted (t + h), fun n ω ↦ τ n ω - (h : WithTop ℝ≥0),
    ⟨⟨fun n ↦ isStoppingTime_sub (hτ.isStoppingTime n) h, ?_⟩, ?_⟩, fun n ↦ ?_⟩, ?_⟩
  · filter_upwards [hτ.tendsto_top] with ω hω
    have h1 := ((ENNReal.continuous_sub_right (h : ℝ≥0∞)).tendsto ⊤).comp hω
    rwa [ENNReal.top_sub_coe] at h1
  · filter_upwards [hτ.mono] with ω hω a b hab
    exact tsub_le_tsub_right (hω hab) _
  · convert martingale_shift (hm n) h using 1
    funext t ω
    rw [stoppedProcess_shift L (τ n) h t ω, zero_add]
    ring
  · filter_upwards [hL.continuous] with ω hω
    exact hω.comp (continuous_id.add continuous_const)

/-- Adding an initial variable to a continuous local martingale gives a continuous local martingale.
-/
private lemma isContinuousLocalMartingale_add_initial {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {L : ℝ≥0 → Ω → ℝ} (hL : IsContinuousLocalMartingale F P L) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[F 0] ξ) :
    IsContinuousLocalMartingale F P fun t ω ↦ L t ω + ξ ω := by
  obtain ⟨τ, hτ, hm⟩ := hL.exists_localizing
  refine ⟨⟨fun t ↦ (hL.stronglyAdapted t).add (hξ.mono (F.mono zero_le)), τ, hτ, fun n ↦ ?_⟩, ?_⟩
  · convert hm n using 1
    funext t ω
    simp only [stoppedProcess]
    ring
  · filter_upwards [hL.continuous] with ω hω
    exact hω.add continuous_const

/-- For a right-continuous filtration, a continuous local martingale on `[0, ζ)`, read from a fixed
time `h` on, is a continuous local martingale on `[0, ζ - h)` for the filtration shifted by `h`. The
lifetime `ζ - h` is `0` where `ζ ≤ h`. -/
theorem shift {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingaleBefore F P ζ M) (h : ℝ≥0) :
    IsContinuousLocalMartingaleBefore (F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) P
      (fun ω ↦ ζ ω - (h : WithTop ℝ≥0)) fun t ω ↦ M (t + h) ω := by
  obtain ⟨N, σ, hNp, hσ, hN, hMN⟩ := LiveCompletion.progressive hM
  refine ⟨fun t ω ↦ N (t + h) ω, fun n ω ↦ σ n ω - (h : WithTop ℝ≥0),
    ⟨fun n ↦ isStoppingTime_sub (hσ.isStoppingTime n) h, ?_, ?_, ?_⟩, fun n ↦ ?_, ?_⟩
  · filter_upwards [hσ.mono] with ω hω a b hab
    exact tsub_le_tsub_right (hω hab) _
  · filter_upwards [hσ.tendsto] with ω hω
    exact ((ENNReal.continuous_sub_right (h : ℝ≥0∞)).tendsto (ζ ω)).comp hω
  · filter_upwards [hσ.lt] with ω hω hpos n
    exact sub_coe_lt_sub_coe (hω (hpos.trans_le tsub_le_self) n) hpos
  · have hξ : StronglyMeasurable[(F.reindex (fun t ↦ t + h) (monotone_id.add_const h)) 0]
        fun ω ↦ N h ω - stoppedProcess N (σ n) h ω :=
      ((hNp.stronglyAdapted h).sub ((hN n).stronglyAdapted h)).mono (F.mono le_add_self)
    convert isContinuousLocalMartingale_add_initial (isContinuousLocalMartingale_shift (hN n) h) hξ using 1
    funext t ω
    rw [stoppedProcess_shift N (σ n) h t ω]
    ring
  · filter_upwards [hMN] with ω hω t ht
    refine hω (t + h) ?_
    rw [WithTop.coe_add]
    exact lt_tsub_iff_right.1 ht

/-- A variable known at time `0`, seen as a constant process, is a continuous local martingale on
`[0, ζ)` as soon as `ζ` is announced. -/
private lemma isContinuousLocalMartingaleBefore_const {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy F P ζ σ) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[F 0] ξ) :
    IsContinuousLocalMartingaleBefore F P ζ fun _ ω ↦ ξ ω := by
  refine ⟨fun _ ω ↦ ξ ω, σ, hσ, fun n ↦ ?_, ae_of_all _ fun _ _ _ ↦ rfl⟩
  refine ⟨⟨fun t ↦ hξ.mono (F.mono zero_le), fun _ _ ↦ ⊤, isLocalizingSequence_const_top F P, fun k ↦ ?_⟩,
    ae_of_all _ fun _ ↦ continuous_const⟩
  convert martingale_zero ℝ F P using 1
  funext t ω
  simp only [stoppedProcess, sub_self, Pi.zero_apply]

/-- Comparison with a reference clock. Let `A` be a compensator of `-f(X)` on `[0, ζ_D)` under a
reference law `m` equivalent to Lebesgue measure on `D`, and let `B` be an adapted continuous clock
such that `f(X) + B` is a continuous local martingale on `[0, ζ_D)` under the initial law `μ`. Then,
for fixed `h > 0`, almost surely under `P_μ` on `{h < ζ_D}`, the increments of `B` after `h` are the
values of `A` on the path shifted by `h`. -/
theorem increment {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m] (hm : m ≪ volume.restrict D)
    (hm' : volume.restrict D ≪ m) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (had : Adapted (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) B)
    (ha : IsCompensatorBefore (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (m.bind Q) (domainExitTime D)
      (fun t ω ↦ -valueInDomain D f t ω) A)
    (hb : IsContinuousLocalMartingaleBefore (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (μ.bind Q)
      (domainExitTime D) (fun t ω ↦ valueInDomain D f t ω + B t ω))
    (hr : ∀ᵐ ω ∂m.bind Q, (A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
      ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → A t ω = A s ω))
    (hs : ∀ᵐ ω ∂μ.bind Q, (B 0 ω = 0 ∧ Monotone (fun t ↦ B t ω) ∧ Continuous (fun t ↦ B t ω) ∧
      ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → B t ω = B s ω)) {h : ℝ≥0} (hh : 0 < h) :
    ∀ᵐ ω ∂μ.bind Q, (h : WithTop ℝ≥0) < domainExitTime D ω → ∀ t, B (t+h) ω = B h ω + A t (ω.shift h) := by
  classical
  have hMarkov : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hP : IsProbabilityMeasure (μ.bind Q) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp
  have hrc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  have hrch := ShiftFields.isRightContinuous_shiftedPathFiltration (d := d) h
  -- the regularity of `A` holds on the shifted path when the path is alive at the time `h`
  have hG : MeasurableSet[(Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) h]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (h : WithTop ℝ≥0) < domainExitTime D ω} := by
    have hle := (isStoppingTime_domainExitTime hD) h
    convert hle.compl using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  obtain ⟨ρ, hρ, hlaw⟩ := ShiftFields.exists_absolutelyContinuous_shift_restrict_eq_bind hQ hD hm' μ hh hG fun ω hω ↦ domainExitTime_mem_of_lt ω hh hω
  have hshift : Measurable (ContinuousPath.shift h : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hrs : ∀ᵐ ω ∂μ.bind Q, (h : WithTop ℝ≥0) < domainExitTime D ω →
      (A 0 (ω.shift h) = 0 ∧ Monotone (fun t ↦ A t (ω.shift h)) ∧ Continuous (fun t ↦ A t (ω.shift h)) ∧
        ∀ s t : ℝ≥0, domainExitTime D (ω.shift h) ≤ s → s ≤ t → A t (ω.shift h) = A s (ω.shift h)) := by
    have h1 := (hρ.comp_right Q).ae_le hr
    rw [← hlaw] at h1
    exact (ae_restrict_iff' ((Filtration.pathRightCont Continuous).le h _ hG)).1 (ae_of_ae_map hshift.aemeasurable h1)
  -- the two local martingales after the time `h`
  have hM := shift hb h
  have hN := isContinuousLocalMartingaleBefore_shift hQ hD hf hfin hm hm' ha μ hh
  have hBh : StronglyMeasurable[((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).reindex (fun t ↦ t + h)
      (monotone_id.add_const h)) 0] (B h) :=
    ((had h).stronglyMeasurable).mono ((Filtration.pathRightCont Continuous).mono le_add_self)
  have hC : IsContinuousLocalMartingaleBefore ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).reindex
      (fun t ↦ t + h) (monotone_id.add_const h)) (μ.bind Q) (fun ω ↦ domainExitTime D ω - (h : WithTop ℝ≥0)) fun _ ω ↦ B h ω := by
    obtain ⟨-, σ, hσ, -⟩ := hM
    exact isContinuousLocalMartingaleBefore_const hσ hBh
  -- comparison before the lifetime, with the increasing parts set to zero on the paths dead at the time `h`
  have huniq := LiveDifference.unique
    (A := fun t ω ↦ if (h : WithTop ℝ≥0) < domainExitTime D ω then B (t + h) ω - B h ω else 0)
    (B := fun t ω ↦ if (h : WithTop ℝ≥0) < domainExitTime D ω then A t (ω.shift h) else 0)
    (LiveDifference.sub hM hC) hN
    (by
      refine ae_of_all _ fun ω t ht ↦ ?_
      have hω : (h : WithTop ℝ≥0) < domainExitTime D ω := tsub_pos_iff_lt.1 (bot_le.trans_lt ht)
      simp only [ite_eq_left hω]
      ring)
    (by
      filter_upwards [hrs, hs] with ω h1 h2
      by_cases hω : (h : WithTop ℝ≥0) < domainExitTime D ω
      · obtain ⟨h3, h4, -, -⟩ := h1 hω
        simp only [ite_eq_left hω, zero_add, sub_self, h3, true_and]
        exact ⟨fun a b hab ↦ sub_le_sub_right (h2.2.1 (add_le_add_left hab h)) _, h4⟩
      · simp only [ite_eq_right hω, true_and]
        exact ⟨monotone_const, monotone_const⟩)
  -- extension across the lifetime
  filter_upwards [huniq, hrs, hs] with ω h1 h2 h3 hω t
  obtain ⟨h4, -, h5, h6⟩ := h2 hω
  have hterm : domainExitTime D ω = h + domainExitTime D (ω.shift h) :=
    (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift h ω hω
  have hsub : domainExitTime D ω - (h : WithTop ℝ≥0) = domainExitTime D (ω.shift h) :=
    (WithTop.addLECancellable_coe h).tsub_eq_of_eq_add_rev hterm
  have hext : (fun t ↦ B (t + h) ω - B h ω) = fun t ↦ A t (ω.shift h) := by
    refine SameKilledClock.extend (z := domainExitTime D (ω.shift h)) ?_ h5 ?_ (fun t ht ↦ ?_) fun s t hzs hst ↦ ⟨?_, h6 s t hzs hst⟩
    · exact (h3.2.2.1.comp (continuous_id.add continuous_const)).sub continuous_const
    · simp only [zero_add, sub_self, h4]
    · have h7 := h1 t (by rwa [hsub])
      simpa only [ite_eq_left hω] using h7
    · have h8 : domainExitTime D ω ≤ ((s + h : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hterm, WithTop.coe_add, add_comm]
        exact add_le_add_left hzs _
      change B (t + h) ω - B h ω = B (s + h) ω - B h ω
      rw [h3.2.2.2 (s + h) (t + h) h8 (add_le_add_left hst h)]
  rw [← congrFun hext t]
  ring

end Kallenberg.Internal.PotentialTheory.ClockIncrements
