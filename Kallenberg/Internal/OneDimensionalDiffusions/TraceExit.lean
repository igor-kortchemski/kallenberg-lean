/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity

/-! # Auxiliary results: First hits and terminal states of the trace

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

Let `A` be the clock `∫ L_s^y ν(dy)` of a path `w`, and let `H` be the first time when `w` is at one
of two barriers `a ≤ b`. The time-changed path `TraceContinuity.changed ν w` reaches one of the
barriers at the time `sup_{s < H} A_s`, at the point `w H`, if this time is finite; if it is
infinite and `H` is finite, then the time-changed path converges to `w H`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace TraceExit

variable {I : Set ℝ} {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ} {x : ℝ}

/-! ### First hits of two states -/

/-- The first hitting time of two states is at most every time at which the path is at one of them.
-/
private theorem pair_le {S : Type*} {a b : S} {u : ℝ≥0 → S} {t : ℝ≥0} (h : u t = a ∨ u t = b) : firstHitTimePair a b u ≤ t := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (sInf_le ⟨t, h, rfl⟩)
  · exact (min_le_right _ _).trans (sInf_le ⟨t, h, rfl⟩)

/-- At a finite first hitting time of two states, a continuous path is at one of them. -/
private theorem eval_pair {S : Type*} [TopologicalSpace S] [T1Space S] {a b : S} {u : ℝ≥0 → S} (hu : Continuous u) {t : ℝ≥0}
    (h : firstHitTimePair a b u = t) : u t = a ∨ u t = b := by
  rcases min_choice (firstHitTime a u) (firstHitTime b u) with e | e
  · exact Or.inl ((firstHitTime_eq_coe_iff hu a t).1 (e.symm.trans h)).1
  · exact Or.inr ((firstHitTime_eq_coe_iff hu b t).1 (e.symm.trans h)).1

/-! ### The clock at the first hit -/

/-- The statement of `exit` for one path, with a continuous occupation density and a finite inverse
clock. -/
private theorem exit_path (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hf : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) {a b : EReal} (h0 : (w.1 0 : EReal) ∈ Set.Icc a b)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b) (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I)
    {H T : WithTop ℝ≥0} (hH : firstHitTimePair a b (fun t ↦ (w.1 t : EReal)) = H)
    (hT : firstHitTimePair a b (TraceContinuity.changed ν w).1 = T) :
    timeToENNReal T = (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), levelClock ν occDensity s w) ∧
      (H ≠ ⊤ → Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (w.1 (H.untopD 0) : EReal)) ∨ T ≠ ⊤) ∧
      (T ≠ ⊤ → (TraceContinuity.changed ν w).1 (T.untopD 0) = (w.1 (H.untopD 0) : EReal)) := by
  have hex : ∀ t : ℝ≥0, ∃ s : ℝ≥0, ClockInverse.inv ν t w = s := fun t ↦
    (WithTop.ne_top_iff_exists.1 (hf t).ne).imp fun _ hs ↦ hs.symm
  choose σ hσ using hex
  have hcut (t : ℝ≥0) := ClockGrowth.cut ν hw (hσ t)
  have hval (t : ℝ≥0) : (TraceContinuity.changed ν w).1 t = (w.1 (σ t) : EReal) := by
    rw [TraceContinuity.changed_apply h hw hf, hσ, WithTop.untopD_coe]
  have hcont : Continuous fun t ↦ (w.1 t : EReal) := continuous_coe_real_ereal.comp w.2
  -- before `H` the path is between the barriers, so that the clock is finite
  have hin (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < H) : (w.1 s : EReal) ∈ Set.Ioo a b :=
    HitEvents.inside ⟨fun t ↦ (w.1 t : EReal), hcont⟩ h0 (hs.trans_eq hH.symm)
  have hfin (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < H) : levelClock ν occDensity s w < ∞ :=
    SingularDebut.before ν hw fun t hts ht ↦ hc _ ht (hin t ((WithTop.coe_le_coe.2 hts).trans_lt hs))
  set S : ℝ≥0∞ := ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), levelClock ν occDensity s w with hS
  -- the changed times before `S` sample the path strictly before `H`
  have hbefore (t : ℝ≥0) (ht : (t : ℝ≥0∞) < S) : (σ t : WithTop ℝ≥0) < H := by
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 ht
    obtain ⟨hrH, htr⟩ := lt_iSup_iff.1 hr
    refine lt_of_le_of_lt (WithTop.coe_le_coe.2 (le_of_not_gt fun hlt ↦ ?_)) hrH
    exact ((hcut t).2.1 r hlt).not_gt htr
  have hge (t : ℝ≥0) (ht : (TraceContinuity.changed ν w).1 t = a ∨ (TraceContinuity.changed ν w).1 t = b) : S ≤ t := by
    refine le_of_not_gt fun hlt ↦ ?_
    have hm := hin _ (hbefore t hlt)
    rw [← hval] at hm
    rcases ht with ht | ht
    · exact hm.1.ne' ht
    · exact hm.2.ne ht
  rcases eq_or_ne S ∞ with htop | hne
  · -- an infinite clock at `H`: the barriers are not reached
    have hTtop : T = ⊤ := by
      by_contra hTne
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hTne
      have := hge t (eval_pair (TraceContinuity.changed ν w).2 (hT.trans ht.symm))
      rw [htop] at this
      exact ENNReal.coe_ne_top (top_le_iff.1 this)
    refine ⟨by rw [hTtop, htop]; rfl, fun hHne ↦ Or.inl ?_, fun hTne ↦ absurd hTtop hTne⟩
    obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 hHne
    rw [WithTop.untopD_coe]
    have hlim : Tendsto σ atTop (𝓝 s) := by
      refine tendsto_order.2 ⟨fun c hcs ↦ ?_, fun c hsc ↦ Eventually.of_forall fun t ↦ ?_⟩
      · obtain ⟨r, hcr, hrs⟩ := exists_between hcs
        have hr := hfin r (WithTop.coe_lt_coe.2 hrs)
        filter_upwards [eventually_ge_atTop (levelClock ν occDensity r w).toNNReal] with t ht
        refine hcr.trans_le (le_of_not_gt fun hlt ↦ ((hcut t).2.2 r hlt).not_ge ?_)
        rw [← ENNReal.coe_toNNReal hr.ne]
        exact ENNReal.coe_le_coe.2 ht
      · exact (WithTop.coe_lt_coe.1 (hbefore t (htop ▸ ENNReal.coe_lt_top))).trans hsc
    exact ((hcont.tendsto s).comp hlim).congr fun t ↦ (hval t).symm
  · -- a finite clock at `H`: the flat interval after `H` is projected to the point `w H`
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = S := ⟨S.toNNReal, ENNReal.coe_toNNReal hne⟩
    have hHne : H ≠ ⊤ := by
      rintro rfl
      have hle : levelClock ν occDensity (σ t + 1) w ≤ S :=
        le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < ⊤) ↦ levelClock ν occDensity s w) (σ t + 1) (WithTop.coe_lt_top _) le_rfl
      exact ((hcut t).2.2 _ (lt_add_one _)).not_ge (hle.trans_eq ht.symm)
    obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hAs : levelClock ν occDensity s w = t := by
      rw [ht, hS, ClockGrowth.levelClock_left ν hw s]
      simp only [WithTop.coe_lt_coe]
    have hsσ : s ≤ σ t := le_of_not_gt fun hlt ↦ ((hcut t).2.2 s hlt).ne' hAs
    have hAσ : levelClock ν occDensity s w = levelClock ν occDensity (σ t) w :=
      le_antisymm (ClockGrowth.levelClock_mono ν hw hsσ) ((hcut t).1.trans_eq hAs.symm)
    have hhit : (w.1 s : EReal) = a ∨ (w.1 s : EReal) = b := eval_pair hcont hH
    have heq : w.1 s = w.1 (σ t) :=
      TraceContinuity.flat h hw (hd _ hhit) (TraceContinuity.mem_closure h hw (hσ t)) hAσ (hAs ▸ ENNReal.coe_lt_top)
    have hvt : (TraceContinuity.changed ν w).1 t = (w.1 s : EReal) := by rw [hval, heq]
    have hTt : T = t := by
      have hle : T ≤ t := hT ▸ pair_le (hvt ▸ hhit)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 (hle.trans_lt (WithTop.coe_lt_top t)).ne
      refine le_antisymm hle (WithTop.coe_le_coe.2 (ENNReal.coe_le_coe.1 ?_))
      exact ht.trans_le (hge r (eval_pair (TraceContinuity.changed ν w).2 hT))
    subst hTt
    exact ⟨ht, fun _ ↦ Or.inr WithTop.coe_ne_top, fun _ ↦ hvt⟩

/-- First hits and terminal states of the time-changed path. Let `ν` be a measure that is carried by
the closure of the interval `I`, and is positive and finite on the segments of its interior, and let
`w` be a Brownian path started at a point `x ∈ [a, b]` of this closure. No singular point of `ν` is
in `(a, b)`, and `a` and `b` are in the closure of `I` if they are finite. Let `H` and `T` be the
first times when `w` and the time-changed path `changed ν w` are at `a` or `b`. Then almost surely
`T = sup_{s < H} A_s` for the clock `A = ∫ L^y ν(dy)`; if `H` is finite, then `T` is finite or the
time-changed path converges to `w H`; and if `T` is finite, then the time-changed path is at `w H`
at the time `T`. -/
theorem exit (h : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W) {a b : EReal} (ha : a ≤ x) (hb : (x : EReal) ≤ b)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b) (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I) :
    ∀ᵐ w ∂W x,
      let H := firstHitTimePair a b (fun t ↦ (w.1 t : EReal))
      let T := firstHitTimePair a b (TraceContinuity.changed ν w).1
      timeToENNReal T = (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), levelClock ν occDensity s w) ∧
        (H ≠ ⊤ → Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (w.1 (H.untopD 0) : EReal)) ∨ T ≠ ⊤) ∧
        (T ≠ ⊤ → (TraceContinuity.changed ν w).1 (T.untopD 0) = (w.1 (H.untopD 0) : EReal)) := by
  filter_upwards [Internal.LocalTime.ae_isOccGood hw x, ClockGrowth.finite hw (SpeedSupport.facts h).2.1 x,
    (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x] with w hgood hf h0
  exact exit_path h hgood hf (by rw [h0]; exact ⟨ha, hb⟩) hc hd rfl rfl

end TraceExit

end Kallenberg.Internal.OneDimensionalDiffusions
