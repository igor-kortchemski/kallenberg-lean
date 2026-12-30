/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Internal.LocalTime.PointHittingTimes
-- `import all` for the private `mem_closure_of_hittingPos`
import all Kallenberg.Internal.LocalTime.PointHittingTimes
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `domainExitTime_shift_eq_add`
import all Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.LastVisits
-- `import all` for the private `lastExitTime_le_domainExitTime`
import all Kallenberg.Internal.PotentialTheory.FiniteLastExit

/-! # Auxiliary results: Ordered visits and separating exits

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Excursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section General

variable {E : Type*} [TopologicalSpace E] {D D' K : Set E}

/-- At a finite exit time from an open set, the path is outside the set. -/
private lemma notMem_of_domainExitTime_eq (hD : IsOpen D) {ω : ContinuousPath E} {r : ℝ≥0}
    (h : domainExitTime D ω = (r : WithTop ℝ≥0)) : ω.1 r ∉ D := by
  have h1 : ω.1 r ∈ closure Dᶜ :=
    Kallenberg.Internal.LocalTime.mem_closure_of_hittingPos (X := fun t (ω : ContinuousPath E) ↦ ω.1 t)
      ω.2.isRightContinuous (B := Dᶜ) (r := r) h
  rwa [hD.isClosed_compl.closure_eq] at h1

/-- The exit time from an open set is positive for a path started in this set. -/
private lemma domainExitTime_pos (hD : IsOpen D) {ω : ContinuousPath E} (h : ω.1 0 ∈ D) :
    0 < domainExitTime D ω := by
  refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
  exact notMem_of_domainExitTime_eq hD (r := 0) h0.symm h

/-- The censored hitting time is less than `b` iff there is a visit at a positive time less than `b`
and than the exit time. -/
private lemma hittingTimeBeforeExit_lt_iff {ω : ContinuousPath E} {b : WithTop ℝ≥0} :
    hittingTimeBeforeExit D' K ω < b ↔
      ∃ t : ℝ≥0, 0 < t ∧ (t : WithTop ℝ≥0) < domainExitTime D' ω ∧ (t : WithTop ℝ≥0) < b ∧ ω.1 t ∈ K := by
  unfold hittingTimeBeforeExit
  constructor
  · intro h
    split_ifs at h with h1
    · obtain ⟨t, ht0, htK, ht⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 (lt_min h1 h)
      exact ⟨t, ht0, (lt_min_iff.1 ht).1, (lt_min_iff.1 ht).2, htK⟩
    · exact absurd h not_top_lt
  · rintro ⟨t, ht0, htζ, htb, htK⟩
    rw [ite_eq_left (Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht0, htK, htζ⟩)]
    exact Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht0, htK, htb⟩

/-- At a finite censored hitting time of a closed set, the path is in the set, before the exit time.
-/
private lemma hittingTimeBeforeExit_attained (hK : IsClosed K) {ω : ContinuousPath E} {r : ℝ≥0}
    (h : hittingTimeBeforeExit D' K ω = (r : WithTop ℝ≥0)) :
    ω.1 r ∈ K ∧ (r : WithTop ℝ≥0) < domainExitTime D' ω := by
  unfold hittingTimeBeforeExit at h
  split_ifs at h with h1
  · refine ⟨?_, h ▸ h1⟩
    have h2 := Kallenberg.Internal.LocalTime.mem_closure_of_hittingPos (X := fun t (ω : ContinuousPath E) ↦ ω.1 t)
      ω.2.isRightContinuous (B := K) (r := r) h
    rwa [hK.closure_eq] at h2
  · exact absurd h.symm WithTop.coe_ne_top

/-- Description of one excursion started at a time `s` at which the path is in `K`, before the exit
from `D'`. -/
private lemma excursion_of_mem (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) {s : ℝ≥0} (hs : ω.1 s ∈ K) (hsζ : (s : WithTop ℝ≥0) < domainExitTime D' ω) :
    (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) ≤ domainExitTime D' ω ∧
      ((s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) < ⊤ →
        (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) < s + domainExitTime D (ω.shift s) ∧
          ω.1 (((s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s)).untopD 0) ∈ K) ∧
      (∀ t : ℝ≥0, (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) < t →
        (t : WithTop ℝ≥0) < s + domainExitTime D (ω.shift s) → ω.1 t ∉ K) := by
  have hs0 : (ω.shift s).1 0 ∈ K := by
    change ω.1 (0 + s) ∈ K
    rwa [zero_add]
  have hζpos := domainExitTime_pos hD (hKD hs0)
  refine ⟨?_, ?_, ?_⟩
  · rw [domainExitTime_shift_eq_add s ω hsζ]
    gcongr
    exact domainExitTime_le_of_subset hDD' _
  · intro htop
    have hL : lastExitTime D K (ω.shift s) ≠ ⊤ := fun h ↦ by
      rw [h, WithTop.add_top] at htop
      exact absurd htop not_top_lt
    obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.1 hL
    have key : lastExitTime D K (ω.shift s) < domainExitTime D (ω.shift s) ∧ (ω.shift s).1 l ∈ K := by
      rcases eq_or_lt_of_le (bot_le : (0 : WithTop ℝ≥0) ≤ lastExitTime D K (ω.shift s)) with h0 | h0
      · have hl0 : l = 0 := WithTop.coe_eq_coe.1 (hl.trans h0.symm)
        exact ⟨h0 ▸ hζpos, hl0 ▸ hs0⟩
      · obtain ⟨h1, h2, -⟩ := lastExitTime_lt_domainExitTime_and_mem_frontier hD hK hKD h0
          (WithTop.lt_top_iff_ne_top.2 hL)
        rw [← hl, WithTop.untopD_coe] at h2
        exact ⟨h1, hK.frontier_subset h2⟩
    refine ⟨WithTop.add_lt_add_left WithTop.coe_ne_top key.1, ?_⟩
    rw [← hl, ← WithTop.coe_add, WithTop.untopD_coe, add_comm]
    exact key.2
  · intro t hqt htσ htK
    have hst : s ≤ t := WithTop.coe_le_coe.1 (le_self_add.trans hqt.le)
    obtain ⟨u, rfl⟩ := exists_add_of_le hst
    rw [WithTop.coe_add] at hqt htσ
    have h1 := (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 hqt
    have h2 := (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 htσ
    have h3 : (ω.shift s).1 u ∈ K := by
      change ω.1 (u + s) ∈ K
      rwa [add_comm]
    have h4 : (u : WithTop ℝ≥0) ≤ lastExitTime D K (ω.shift s) := le_sSup ⟨u, ⟨h2, h3⟩, rfl⟩
    exact absurd h4 (not_le_of_gt h1)

/-- The recursion of the hitting times, from the quitting time. -/
private lemma excursionHittingTime_succ (ω : ContinuousPath E) (j : ℕ) :
    excursionHittingTime D D' K (j + 1) ω =
      iteratedTime ContinuousPath.shift (excursionQuittingTime D D' K j) (hittingTimeBeforeExit D' K) ω := rfl

/-- At a finite hitting time of the excursions, the path is in `K`, before the exit from `D'`. -/
private lemma excursionHittingTime_attained (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) (j : ℕ) : ∀ s : ℝ≥0, excursionHittingTime D D' K j ω = (s : WithTop ℝ≥0) →
      ω.1 s ∈ K ∧ (s : WithTop ℝ≥0) < domainExitTime D' ω := by
  induction j with
  | zero => exact fun s hs ↦ hittingTimeBeforeExit_attained hK hs
  | succ j ih =>
    intro s hs
    rw [excursionHittingTime_succ] at hs
    rcases hq : excursionQuittingTime D D' K j ω with _ | q
    · rw [iteratedTime_of_eq_top _ _ hq] at hs
      exact absurd hs.symm WithTop.coe_ne_top
    rw [iteratedTime_of_eq_coe _ _ hq] at hs
    rcases hτ : excursionHittingTime D D' K j ω with _ | r
    · rw [excursionQuittingTime, iteratedTime_of_eq_top _ _ hτ] at hq
      exact absurd hq.symm WithTop.coe_ne_top
    rw [excursionQuittingTime, iteratedTime_of_eq_coe _ _ hτ] at hq
    obtain ⟨h1, h2, -⟩ := excursion_of_mem hD hDD' hK hKD ω (ih r hτ).1 (ih r hτ).2
    have hqζ : (q : WithTop ℝ≥0) < domainExitTime D' ω := by
      have h3 := (h2 (hq ▸ WithTop.coe_lt_top q)).1.trans_le h1
      rwa [hq] at h3
    rcases hv : hittingTimeBeforeExit D' K (ω.shift q) with _ | v
    · rw [hv] at hs
      exact absurd hs.symm WithTop.coe_ne_top
    obtain ⟨h4, h5⟩ := hittingTimeBeforeExit_attained hK hv
    rw [hv] at hs
    have hsv : s = q + v := (WithTop.coe_eq_coe.1 hs).symm
    subst hsv
    refine ⟨?_, ?_⟩
    · rw [add_comm]
      exact h4
    · rw [domainExitTime_shift_eq_add q ω hqζ, WithTop.coe_add]
      exact WithTop.add_lt_add_left WithTop.coe_ne_top h5

end General

/-- Description of the `j`-th excursion in `D` that reaches `K`, for every path. Let `σ` be the
first exit time from `D` after the `j`-th hitting time, and `q` the `j`-th quitting time. Then `σ`
is at most the exit time from `D'`, unless the hitting time is infinite; if `q` is finite, then
`q < σ` and the path is in `K` at the time `q`; there is no visit to `K` strictly between `q` and
`σ`; and the next hitting time is less than `b` iff there is a visit to `K` after `σ`, before the
exit from `D'` and before `b`. -/
theorem ExcursionOrder.block {E : Type*} [TopologicalSpace E] {D D' K : Set E} (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K)
    (hKD : K ⊆ D) (ω : ContinuousPath E) (j : ℕ) :
    let σ := (iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D)) ω
    let q := excursionQuittingTime D D' K j ω
    (σ ≤ domainExitTime D' ω ∨ (excursionHittingTime D D' K j) ω = ⊤) ∧
    (q < ⊤ → q < σ ∧ ω.1 (q.untopD 0) ∈ K) ∧
    (∀ t : ℝ≥0, q < ↑t → (t : WithTop ℝ≥0) < σ → ω.1 t ∉ K) ∧
    (∀ b : WithTop ℝ≥0, excursionHittingTime D D' K (j + 1) ω < b ↔
      ∃ t : ℝ≥0, σ < ↑t ∧ (t : WithTop ℝ≥0) < domainExitTime D' ω ∧ (t : WithTop ℝ≥0) < b ∧ ω.1 t ∈ K) := by
  intro σ q
  rcases hτ : excursionHittingTime D D' K j ω with _ | s
  · have hσ : σ = ⊤ := iteratedTime_of_eq_top _ _ hτ
    have hq : q = ⊤ := iteratedTime_of_eq_top _ _ hτ
    have hn : excursionHittingTime D D' K (j + 1) ω = ⊤ := iteratedTime_of_eq_top _ _ hq
    rw [hσ, hq, hn]
    refine ⟨Or.inr rfl, fun h ↦ absurd h not_top_lt, fun t h ↦ absurd h not_top_lt, fun b ↦ ?_⟩
    exact ⟨fun h ↦ absurd h not_top_lt, fun ⟨t, h, _⟩ ↦ absurd h not_top_lt⟩
  have hσ : σ = s + domainExitTime D (ω.shift s) := iteratedTime_of_eq_coe _ _ hτ
  have hq : q = s + lastExitTime D K (ω.shift s) := iteratedTime_of_eq_coe _ _ hτ
  obtain ⟨hsK, hsζ⟩ := excursionHittingTime_attained hD hDD' hK hKD ω j s hτ
  obtain ⟨h1, h2, h3⟩ := excursion_of_mem hD hDD' hK hKD ω hsK hsζ
  rw [← hσ] at h1
  rw [← hσ, ← hq] at h2 h3
  refine ⟨Or.inl h1, h2, h3, fun b ↦ ?_⟩
  rcases hqr : q with _ | r
  · have hn : excursionHittingTime D D' K (j + 1) ω = ⊤ := iteratedTime_of_eq_top _ _ hqr
    have hσt : σ = ⊤ := by
      refine top_le_iff.1 ?_
      change (⊤ : WithTop ℝ≥0) ≤ σ
      calc (⊤ : WithTop ℝ≥0) = q := hqr.symm
        _ ≤ σ := by
          rw [hq, hσ]
          gcongr
          exact lastExitTime_le_domainExitTime _ _ _
    rw [hσt, hn]
    exact ⟨fun h ↦ absurd h not_top_lt, fun ⟨t, h, _⟩ ↦ absurd h not_top_lt⟩
  have hn : excursionHittingTime D D' K (j + 1) ω = r + hittingTimeBeforeExit D' K (ω.shift r) :=
    iteratedTime_of_eq_coe _ _ hqr
  have hrσ : (r : WithTop ℝ≥0) < σ := by
    have h := (h2 (hqr ▸ WithTop.coe_lt_top r)).1
    rwa [hqr] at h
  have hζ := domainExitTime_shift_eq_add r ω (hrσ.trans_le h1)
  constructor
  · intro h
    rw [hn] at h
    -- a visit after `r` and before `b`
    obtain ⟨u, hu0, huζ, hub, huK⟩ : ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) < domainExitTime D' (ω.shift r) ∧
        ((r + u : ℝ≥0) : WithTop ℝ≥0) < b ∧ (ω.shift r).1 u ∈ K := by
      rcases hv : hittingTimeBeforeExit D' K (ω.shift r) with _ | v
      · rw [hv] at h
        exact absurd h not_top_lt
      rw [hv] at h
      obtain ⟨c, hvc, hcb⟩ := exists_between h
      obtain ⟨c', rfl⟩ := WithTop.ne_top_iff_exists.1 (hcb.trans_le le_top).ne
      have hvc' : r + v < c' := WithTop.coe_lt_coe.1 hvc
      obtain ⟨u, hu0, huζ, huc, huK⟩ := hittingTimeBeforeExit_lt_iff.1
        (hv.trans_lt (WithTop.coe_lt_coe.2 (lt_tsub_iff_left.2 hvc')))
      exact ⟨u, hu0, huζ, (WithTop.coe_lt_coe.2 (lt_tsub_iff_left.1 (WithTop.coe_lt_coe.1 huc))).trans hcb, huK⟩
    have huK' : ω.1 (r + u) ∈ K := by
      rw [add_comm]
      exact huK
    refine ⟨r + u, ?_, ?_, hub, huK'⟩
    · have hqu : q < ((r + u : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hqr]
        exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right r hu0)
      refine lt_of_le_of_ne (le_of_not_gt fun h4 ↦ h3 _ hqu h4 huK') fun h4 ↦ ?_
      have hsu : s ≤ r + u := WithTop.coe_le_coe.1 (h4 ▸ hσ ▸ le_self_add)
      obtain ⟨w, hw⟩ := exists_add_of_le hsu
      have h5 : domainExitTime D (ω.shift s) = (w : WithTop ℝ≥0) := by
        rw [hσ, hw, WithTop.coe_add] at h4
        exact (WithTop.add_left_inj WithTop.coe_ne_top).1 h4
      refine notMem_of_domainExitTime_eq hD h5 (hKD ?_)
      change ω.1 (w + s) ∈ K
      rwa [add_comm, ← hw]
    · rw [hζ, WithTop.coe_add]
      exact WithTop.add_lt_add_left WithTop.coe_ne_top huζ
  · rintro ⟨t, hσt, htζ, htb, htK⟩
    have hrt : r < t := WithTop.coe_lt_coe.1 (hrσ.trans hσt)
    obtain ⟨u, rfl⟩ := exists_add_of_le hrt.le
    rw [hζ, WithTop.coe_add] at htζ
    have h4 : hittingTimeBeforeExit D' K (ω.shift r) ≤ u := by
      refine le_of_forall_gt fun c hc ↦ hittingTimeBeforeExit_lt_iff.2
        ⟨u, pos_of_lt_add_right hrt, (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 htζ, hc, ?_⟩
      change ω.1 (u + r) ∈ K
      rwa [add_comm]
    rw [hn]
    refine lt_of_le_of_lt ?_ htb
    rw [WithTop.coe_add]
    gcongr

/-- At a finite first exit time from `D` after the `j`-th hitting time, the path is outside `D`. -/
private lemma notMem_of_exit_eq {E : Type*} [TopologicalSpace E] {D D' K : Set E} (hD : IsOpen D) (ω : ContinuousPath E) (j : ℕ)
    {r : ℝ≥0} (h : iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω = (r : WithTop ℝ≥0)) :
    ω.1 r ∉ D := by
  rcases hτ : excursionHittingTime D D' K j ω with _ | s
  · rw [iteratedTime_of_eq_top _ _ hτ] at h
    exact absurd h.symm WithTop.coe_ne_top
  rw [iteratedTime_of_eq_coe _ _ hτ] at h
  obtain ⟨w, rfl⟩ := exists_add_of_le (WithTop.coe_le_coe.1 (h ▸ le_self_add : (s : WithTop ℝ≥0) ≤ r))
  rw [WithTop.coe_add] at h
  have h1 := notMem_of_domainExitTime_eq hD ((WithTop.add_left_inj WithTop.coe_ne_top).1 h)
  rw [add_comm]
  exact h1

section Green

variable {d : ℕ} {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `excursionHittingTime` and `excursionQuittingTime`, for every path: let `D ⊆ D'`, with
`D` open, and `K ⊆ D` closed. The `j`-th hitting time is at most the `j`-th quitting time; if it is
finite, the path is then in `K`, before the exit from `D'`; and between the `j`-th quitting time and
the next hitting time, if the latter is finite, the path leaves `D`. -/
theorem excursionHittingTime_le_and_exists_notMem (hD : IsOpen D) (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    (hKD : K ⊆ D) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    excursionHittingTime D D' K j ω ≤ excursionQuittingTime D D' K j ω ∧
      (excursionHittingTime D D' K j ω < ⊤ →
        ω.1 ((excursionHittingTime D D' K j ω).untopD 0) ∈ K ∧ excursionHittingTime D D' K j ω < domainExitTime D' ω) ∧
      (excursionHittingTime D D' K (j + 1) ω < ⊤ →
        ∃ s : ℝ≥0, excursionQuittingTime D D' K j ω < s ∧ (s : WithTop ℝ≥0) < excursionHittingTime D D' K (j + 1) ω ∧ ω.1 s ∉ D) := by
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hτ : excursionHittingTime D D' K j ω with _ | s
    · rw [excursionQuittingTime, iteratedTime_of_eq_top _ _ hτ]
      exact le_rfl
    · rw [excursionQuittingTime, iteratedTime_of_eq_coe _ _ hτ]
      exact le_self_add
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h.ne
    rw [← hs, WithTop.untopD_coe]
    exact excursionHittingTime_attained hD hDD' hK hKD ω j s hs.symm
  · obtain ⟨-, h2, -, h4⟩ := ExcursionOrder.block hD hDD' hK hKD ω j
    obtain ⟨t, hσt, -⟩ := (h4 ⊤).1 h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hσt.trans_le le_top).ne
    have hrD : ω.1 r ∉ D := notMem_of_exit_eq hD ω j hr.symm
    have hq : excursionQuittingTime D D' K j ω < ⊤ := by
      refine WithTop.lt_top_iff_ne_top.2 fun hq ↦ ?_
      rw [excursionHittingTime_succ, iteratedTime_of_eq_top _ _ hq] at h
      exact absurd h not_top_lt
    refine ⟨r, hr ▸ (h2 hq).1, lt_of_le_of_ne (le_of_not_gt fun hlt ↦ ?_) fun heq ↦ ?_, hrD⟩
    · obtain ⟨u, hu1, -, hu2, -⟩ := (h4 r).1 hlt
      rw [← hr] at hu1
      exact lt_asymm hu1 hu2
    · exact hrD (hKD (excursionHittingTime_attained hD hDD' hK hKD ω (j + 1) r heq.symm).1)

end Green

end Kallenberg.Internal.PotentialTheory
