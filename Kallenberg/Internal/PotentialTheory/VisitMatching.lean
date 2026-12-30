/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `domainExitTime_shift_eq_add`
import all Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.ExcursionOrder
-- `import all` for the private `domainExitTime_pos`, `excursionHittingTime_attained`, `hittingTimeBeforeExit_lt_iff`, `notMem_of_exit_eq`
import all Kallenberg.Internal.PotentialTheory.ExcursionOrder
public import Kallenberg.Internal.PotentialTheory.VisitPartition
public import Kallenberg.Internal.PotentialTheory.SingleExcursion
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Auxiliary results: Matching hits and quits in nested sets

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.VisitMatching

open VisitPartition (piece)

variable {E : Type*} [TopologicalSpace E] {D D' F K : Set E}

/-- Two successive shifts of a continuous path. -/
private lemma shift_shift (ω : ContinuousPath E) (s u : ℝ≥0) : (ω.shift s).shift u = ω.shift (s + u) := by
  refine Subtype.ext (funext fun t ↦ ?_)
  change ω.1 (t + u + s) = ω.1 (t + (s + u))
  rw [add_assoc, add_comm u s]

/-- The `j`-th hitting time is the infimum of the times of visit to `K` after some time `c`, before
the exit from `D'`. If `c` is the hitting time itself, it is `0`. -/
private lemma exists_start (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) (j : ℕ) :
    ∃ c : WithTop ℝ≥0, c ≤ excursionHittingTime D D' K j ω ∧
      (∀ s : ℝ≥0, c = s → excursionHittingTime D D' K j ω = s → s = 0) ∧
      ∀ b : WithTop ℝ≥0, excursionHittingTime D D' K j ω < b ↔
        ∃ t : ℝ≥0, c < t ∧ (t : WithTop ℝ≥0) < domainExitTime D' ω ∧ (t : WithTop ℝ≥0) < b ∧ ω.1 t ∈ K := by
  cases j with
  | zero =>
    refine ⟨0, bot_le, fun s hs _ ↦ (WithTop.coe_eq_coe.1 hs).symm, fun b ↦ ?_⟩
    refine (hittingTimeBeforeExit_lt_iff (D' := D') (K := K) (ω := ω) (b := b)).trans ?_
    exact exists_congr fun t ↦ and_congr_left fun _ ↦ WithTop.coe_pos.symm
  | succ j =>
    refine ⟨_, VisitPartition.exitTime_le_hittingTime_succ hD hDD' hK hKD ω j, fun s hs hτ ↦ ?_,
      (ExcursionOrder.block hD hDD' hK hKD ω j).2.2.2⟩
    exact absurd (hKD (excursionHittingTime_attained hD hDD' hK hKD ω (j + 1) s hτ).1) (notMem_of_exit_eq hD ω j hs)

/-- If the path is in the interior of `F` at the `j`-th hitting time of `F`, then this time is `0`.
-/
private lemma eq_zero_of_mem_interior (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D) (ω : ContinuousPath E) {j : ℕ}
    {s : ℝ≥0} (hs : excursionHittingTime D D' F j ω = s) (hsF : ω.1 s ∈ interior F) : s = 0 := by
  obtain ⟨c, hc, h0, hlt⟩ := exists_start hD hDD' hF hFD ω j
  rw [hs] at hc hlt
  rcases hc.eq_or_lt with h | h
  · exact h0 s h hs
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 (h.trans_le le_top).ne
  have hcs : c < s := WithTop.coe_lt_coe.1 h
  have hnhds : ω.1 ⁻¹' interior F ∈ 𝓝 s := (isOpen_interior.preimage ω.2).mem_nhds hsF
  obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds' hnhds hcs
  obtain ⟨t, hlt', hts⟩ := exists_between hl.2
  have htF : ω.1 t ∈ F := interior_subset (hls ⟨hlt', hts.le⟩)
  have hsζ := (excursionHittingTime_attained hD hDD' hF hFD ω j s hs).2
  exact absurd ((hlt s).2 ⟨t, WithTop.coe_lt_coe.2 (hl.1.trans_lt hlt'), (WithTop.coe_lt_coe.2 hts).trans hsζ,
    WithTop.coe_lt_coe.2 hts, htF⟩) (lt_irrefl _)

/-- The exit time from `D` after the `j`-th hitting time is the exit time after each time of the
`j`-th piece. -/
private lemma exitTime_eq_of_mem_piece (ω : ContinuousPath E) {j : ℕ} {t : ℝ≥0} (ht : t ∈ piece D D' K ω j) :
    iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω =
      t + domainExitTime D (ω.shift t) := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h1.trans_lt (WithTop.coe_lt_top t)).ne
  rw [iteratedTime_of_eq_coe _ _ hs.symm] at h2 ⊢
  rw [← hs] at h1
  obtain ⟨u, rfl⟩ := exists_add_of_le (WithTop.coe_le_coe.1 h1)
  rw [WithTop.coe_add] at h2
  rw [domainExitTime_shift_eq_add u (ω.shift s) ((WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 h2), shift_shift,
    WithTop.coe_add, add_assoc]

/-- Two nonempty pieces with the same exit time are the same. -/
private lemma eq_of_exitTime_eq (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) {i j : ℕ}
    {t u : ℝ≥0} (ht : t ∈ piece D D' K ω i) (hu : u ∈ piece D D' K ω j)
    (h : iteratedTime ContinuousPath.shift (excursionHittingTime D D' K i) (domainExitTime D) ω =
      iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω) : i = j := by
  by_contra hij
  have hdisj := (VisitPartition.partition hD hDD' hK hKD ω).1 hij
  refine Set.disjoint_left.1 hdisj (show max t u ∈ piece D D' K ω i from ⟨?_, ?_⟩) ⟨?_, ?_⟩
  · exact ht.1.trans (WithTop.coe_le_coe.2 (le_max_left _ _))
  · rcases max_choice t u with h1 | h1 <;> rw [h1]
    · exact ht.2
    · exact h ▸ hu.2
  · exact hu.1.trans (WithTop.coe_le_coe.2 (le_max_right _ _))
  · rcases max_choice t u with h1 | h1 <;> rw [h1]
    · exact h ▸ ht.2
    · exact hu.2

/-- If the `i`-th hitting time is less than `b`, there is a positive time of visit to `K` in the
`i`-th piece before `b`. -/
private lemma exists_visit (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) {i : ℕ}
    {b : WithTop ℝ≥0} (h : excursionHittingTime D D' K i ω < b) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : WithTop ℝ≥0) < b ∧ ω.1 t ∈ K ∧ t ∈ piece D D' K ω i := by
  obtain ⟨c, -, -, hlt⟩ := exists_start hD hDD' hK hKD ω i
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h.trans_le le_top).ne
  have hσ : excursionHittingTime D D' K i ω <
      iteratedTime ContinuousPath.shift (excursionHittingTime D D' K i) (domainExitTime D) ω := by
    rw [iteratedTime_of_eq_coe _ _ hs.symm, ← hs]
    have h0 : 0 < domainExitTime D (ω.shift s) := by
      refine domainExitTime_pos hD (hKD ?_)
      change ω.1 (0 + s) ∈ K
      rw [zero_add]
      exact (excursionHittingTime_attained hD hDD' hK hKD ω i s hs.symm).1
    have h1 := WithTop.add_lt_add_left (WithTop.coe_ne_top (a := s)) h0
    rwa [add_zero] at h1
  obtain ⟨t, hct, htζ, htb, htK⟩ := (hlt _).1 (lt_min h hσ)
  exact ⟨t, WithTop.coe_pos.1 (bot_le.trans_lt hct), (lt_min_iff.1 htb).1, htK,
    le_of_forall_gt fun a ha ↦ (hlt a).2 ⟨t, hct, htζ, ha, htK⟩, (lt_min_iff.1 htb).2⟩

/-- The `i`-th piece for `K` and the `j`-th piece for `F` have a common positive time of visit to
`K`. -/
private def Matched (D D' F K : Set E) (ω : ContinuousPath E) (i j : ℕ) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ ω.1 t ∈ K ∧ t ∈ piece D D' K ω i ∧ t ∈ piece D D' F ω j

/-- The pieces for `F` that are matched with the same piece for `K` are the same. -/
private lemma Matched.right_unique (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D) {ω : ContinuousPath E}
    {i j j' : ℕ} (h : Matched D D' F K ω i j) (h' : Matched D D' F K ω i j') : j = j' := by
  obtain ⟨t, -, -, hi, hj⟩ := h
  obtain ⟨t', -, -, hi', hj'⟩ := h'
  refine eq_of_exitTime_eq hD hDD' hF hFD ω hj hj' ?_
  rw [exitTime_eq_of_mem_piece ω hj, ← exitTime_eq_of_mem_piece ω hi, exitTime_eq_of_mem_piece ω hi',
    ← exitTime_eq_of_mem_piece ω hj']

/-- The pieces for `K` that are matched with the same piece for `F` are the same. -/
private lemma Matched.left_unique (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D) {ω : ContinuousPath E}
    {i i' j : ℕ} (h : Matched D D' F K ω i j) (h' : Matched D D' F K ω i' j) : i = i' := by
  obtain ⟨t, -, -, hi, hj⟩ := h
  obtain ⟨t', -, -, hi', hj'⟩ := h'
  refine eq_of_exitTime_eq hD hDD' hK hKD ω hi hi' ?_
  rw [exitTime_eq_of_mem_piece ω hi, ← exitTime_eq_of_mem_piece ω hj, exitTime_eq_of_mem_piece ω hj',
    ← exitTime_eq_of_mem_piece ω hi']

/-- A finite hitting time of `K` has a matched piece for `F`. -/
private lemma exists_matched_right (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D) (hK : IsClosed K) (hKF : K ⊆ F)
    (ω : ContinuousPath E) {i : ℕ} (h : excursionHittingTime D D' K i ω < ⊤) : ∃ j, Matched D D' F K ω i j := by
  have hKD := hKF.trans hFD
  obtain ⟨t, ht0, -, htK, hti⟩ := exists_visit hD hDD' hK hKD ω h
  obtain ⟨j, hj⟩ := (VisitPartition.partition hD hDD' hF hFD ω).2.2.2 t ht0
    ((VisitPartition.partition hD hDD' hK hKD ω).2.2.1 i t hti).1 (hKF htK)
  exact ⟨j, t, ht0, htK, hti, hj⟩

/-- A visit to `K` after a finite hitting time `s` of `F`, before the exit from `D`, gives a matched
piece for `K`, which contains the time of the visit. -/
private lemma exists_matched_left (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D) (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) {j : ℕ} {s u : ℝ≥0} (hs : excursionHittingTime D D' F j ω = s) (hu0 : 0 < u)
    (hu : (u : WithTop ℝ≥0) < domainExitTime D (ω.shift s)) (huK : (ω.shift s).1 u ∈ K) :
    ∃ i, Matched D D' F K ω i j ∧ s + u ∈ piece D D' K ω i := by
  have huK' : ω.1 (s + u) ∈ K := by
    rw [add_comm]
    exact huK
  have hj : s + u ∈ piece D D' F ω j := by
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact WithTop.coe_le_coe.2 le_self_add
    · rw [iteratedTime_of_eq_coe _ _ hs, WithTop.coe_add]
      exact WithTop.add_lt_add_left WithTop.coe_ne_top hu
  have h0 : 0 < s + u := add_pos_of_nonneg_of_pos bot_le hu0
  obtain ⟨i, hi⟩ := (VisitPartition.partition hD hDD' hK hKD ω).2.2.2 (s + u) h0
    ((VisitPartition.partition hD hDD' hF hFD ω).2.2.1 j _ hj).1 huK'
  exact ⟨i, ⟨s + u, h0, huK', hi, hj⟩, hi⟩

/-- For matched pieces, the hitting time of `K` is the hitting time `s` of `F` plus the first
hitting time of `K` before the exit from `D` for the path shifted by `s`. -/
private lemma Matched.hittingTime_eq (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D) (hK : IsClosed K)
    (hKF : K ⊆ interior F) {ω : ContinuousPath E} {i j : ℕ} (h : Matched D D' F K ω i j) {s : ℝ≥0}
    (hs : excursionHittingTime D D' F j ω = s) :
    excursionHittingTime D D' K i ω = s + excursionHittingTime D D K 0 (ω.shift s) := by
  have hKF' : K ⊆ F := hKF.trans interior_subset
  have hKD := hKF'.trans hFD
  have hfirst : ∀ b, excursionHittingTime D D K 0 (ω.shift s) < b ↔ ∃ u : ℝ≥0, 0 < u ∧
      (u : WithTop ℝ≥0) < domainExitTime D (ω.shift s) ∧ (u : WithTop ℝ≥0) < b ∧ (ω.shift s).1 u ∈ K :=
    fun b ↦ hittingTimeBeforeExit_lt_iff
  refine le_antisymm ?_ (le_of_forall_gt fun b hb ↦ ?_)
  · rcases hv : excursionHittingTime D D K 0 (ω.shift s) with _ | v
    · exact le_top
    have hfin : excursionHittingTime D D' K i ω < ⊤ := by
      obtain ⟨t, -, -, hi, -⟩ := h
      exact hi.1.trans_lt (WithTop.coe_lt_top t)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    rw [← hr]
    change (r : WithTop ℝ≥0) ≤ s + (v : WithTop ℝ≥0)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, ← tsub_le_iff_left]
    refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨u, hu0, huζ, hub, huK⟩ := (hfirst b).1 (hv.trans_lt (WithTop.coe_lt_coe.2 hb))
    obtain ⟨i', hi', hmem⟩ := exists_matched_left hD hDD' hF hFD hK hKD ω hs hu0 huζ huK
    obtain rfl := h.left_unique hD hDD' hK hKD hi'
    have h1 := hmem.1
    rw [← hr] at h1
    exact (tsub_le_iff_left.2 (WithTop.coe_le_coe.1 h1)).trans_lt (WithTop.coe_lt_coe.1 hub)
  · -- a visit in the piece for `K`, which is also in the piece for `F`, after its left endpoint
    obtain ⟨t, ht0, htb, htK, hti⟩ := exists_visit hD hDD' hK hKD ω hb
    obtain ⟨j', hj'⟩ := (VisitPartition.partition hD hDD' hF hFD ω).2.2.2 t ht0
      ((VisitPartition.partition hD hDD' hK hKD ω).2.2.1 i t hti).1 (hKF' htK)
    obtain rfl := h.right_unique hD hDD' hF hFD ⟨t, ht0, htK, hti, hj'⟩
    obtain ⟨h1, h2⟩ := hj'
    rw [hs] at h1
    rw [iteratedTime_of_eq_coe _ _ hs] at h2
    have hst : s ≠ t := by
      rintro rfl
      exact ht0.ne' (eq_zero_of_mem_interior hD hDD' hF hFD ω hs (hKF htK))
    have hst' : s < t := lt_of_le_of_ne (WithTop.coe_le_coe.1 h1) hst
    obtain ⟨u, rfl⟩ := exists_add_of_le hst'.le
    rw [WithTop.coe_add] at h2
    refine lt_of_le_of_lt ?_ htb
    rw [WithTop.coe_add]
    refine add_le_add_right (le_of_forall_gt fun a ha ↦ (hfirst a).2
      ⟨u, pos_of_lt_add_right hst', (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 h2, ha, ?_⟩) _
    change ω.1 (u + s) ∈ K
    rwa [add_comm]

/-- The translation of the hitting times gives the same translation of the quitting times. -/
private lemma quittingTime_eq_add {ω : ContinuousPath E} {i : ℕ} {s : ℝ≥0}
    (h : excursionHittingTime D D' K i ω = s + excursionHittingTime D D K 0 (ω.shift s)) :
    excursionQuittingTime D D' K i ω = s + excursionQuittingTime D D K 0 (ω.shift s) := by
  unfold excursionQuittingTime
  rcases hu : excursionHittingTime D D K 0 (ω.shift s) with _ | u
  · rw [hu] at h
    rw [iteratedTime_of_eq_top _ _ hu, iteratedTime_of_eq_top _ _ (h.trans (WithTop.add_top _)), WithTop.add_top]
  · rw [hu] at h
    rw [iteratedTime_of_eq_coe _ _ hu, iteratedTime_of_eq_coe _ _ (h.trans (WithTop.coe_add s u).symm), shift_shift,
      WithTop.coe_add, add_assoc]

/-- The value of a path at a translated time is the value of the shifted path. -/
private lemma eval_add_iff {ω : ContinuousPath E} {s : ℝ≥0} {a b : WithTop ℝ≥0} (h : a = s + b) (A : Set E) :
    (a < ⊤ ∧ ω.1 (a.untopD 0) ∈ A) ↔ (b < ⊤ ∧ (ω.shift s).1 (b.untopD 0) ∈ A) := by
  subst h
  cases b with
  | top =>
    rw [WithTop.add_top]
    exact ⟨fun h ↦ absurd h.1 (lt_irrefl _), fun h ↦ absurd h.1 (lt_irrefl _)⟩
  | coe b =>
    change (((s + b : ℝ≥0) : WithTop ℝ≥0) < ⊤ ∧ ω.1 (s + b) ∈ A) ↔ ((b : WithTop ℝ≥0) < ⊤ ∧ ω.1 (b + s) ∈ A)
    rw [add_comm s b]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ WithTop.coe_lt_top _⟩

/-- Two sums over indices matched by a relation `R` are equal, if `R` is one-to-one, relates every
index with a nonzero term, and relates only equal terms. -/
private lemma tsum_eq_tsum_of_matched {f g : ℕ → ℝ≥0∞} (R : ℕ → ℕ → Prop) (hr : ∀ i j j', R i j → R i j' → j = j')
    (hl : ∀ i i' j, R i j → R i' j → i = i') (hf : ∀ i, f i ≠ 0 → ∃ j, R i j) (hg : ∀ j, g j ≠ 0 → ∃ i, R i j)
    (hfg : ∀ i j, R i j → f i = g j) : ∑' i, f i = ∑' j, g j := by
  classical
  calc ∑' i, f i = ∑' i, ∑' j, if R i j then f i else 0 := by
        refine tsum_congr fun i ↦ ?_
        by_cases h : ∃ j, R i j
        · obtain ⟨j, hj⟩ := h
          rw [tsum_eq_single j fun j' hj' ↦ ite_eq_right fun h ↦ hj' (hr i j' j h hj), ite_eq_left hj]
        · have h0 : f i = 0 := by_contra fun h' ↦ h (hf i h')
          simp [h0]
    _ = ∑' j, ∑' i, if R i j then f i else 0 := ENNReal.tsum_comm
    _ = ∑' j, g j := by
        refine tsum_congr fun j ↦ ?_
        by_cases h : ∃ i, R i j
        · obtain ⟨i, hi⟩ := h
          rw [tsum_eq_single i fun i' hi' ↦ ite_eq_right fun h ↦ hi' (hl i' i j h hi), ite_eq_left hi, hfg i j hi]
        · have h0 : g j = 0 := by_contra fun h' ↦ h (hg j h')
          rw [h0]
          exact ENNReal.tsum_eq_zero.2 fun i ↦ ite_eq_right fun h' ↦ h ⟨i, h'⟩

/-- Let `K ⊆ interior F` and `F ⊆ D ⊆ D'`, with `K` and `F` compact and `D` open. For every
continuous path `ω`, the number of excursions in `D`, before the exit from `D'`, whose hitting time
of `K` (for `b = false`) or quitting time of `K` (for `b = true`) is finite with a position in `A`
is the number of the finite hitting times `τ_j` of `F` for which the path shifted by `τ_j` has the
same property for its first excursion in `D`, before the exit from `D`. The openness of `D'` is not
used. -/
theorem matchVisits [T2Space E] {D D' F K : Set E} (hD : IsOpen D) (_hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F) (hFD : F ⊆ D)
    (hK : IsCompact K) (hKD : K ⊆ D) (hKF : K ⊆ interior F) (ω : ContinuousPath E) (A : Set E) (b : Bool) :
    let event := fun (V : Set E) (i : ℕ) (w : ContinuousPath E) ↦
      {p : ContinuousPath E | (if b then excursionQuittingTime D V K i p else excursionHittingTime D V K i p) < ⊤ ∧
        p.1 ((if b then excursionQuittingTime D V K i p else excursionHittingTime D V K i p).untopD 0) ∈ A}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) w
    (∑' i, event D' i ω) =
      ∑' j, {w | excursionHittingTime D D' F j w < ⊤}.indicator
        (fun w ↦ event D 0 (w.shift ((excursionHittingTime D D' F j w).untopD 0))) ω := by
  intro event
  have hFc := hF.isClosed
  have hKc := hK.isClosed
  -- a finite time in the event has a finite hitting time
  have hfin : ∀ (V : Set E) (i : ℕ) (w : ContinuousPath E), event V i w ≠ 0 → excursionHittingTime D V K i w < ⊤ := by
    intro V i w h
    have h1 := (Set.mem_of_indicator_ne_zero h).1
    refine WithTop.lt_top_iff_ne_top.2 fun htop ↦ ?_
    cases b with
    | false => exact h1.ne htop
    | true => exact h1.ne (iteratedTime_of_eq_top _ _ htop)
  refine tsum_eq_tsum_of_matched (Matched D D' F K ω) (fun i j j' h h' ↦ h.right_unique hD hDD' hFc hFD h')
    (fun i i' j h h' ↦ h.left_unique hD hDD' hKc hKD h')
    (fun i h ↦ exists_matched_right hD hDD' hFc hFD hKc (hKF.trans interior_subset) ω (hfin D' i ω h)) (fun j h ↦ ?_)
    fun i j h ↦ ?_
  · have hmem : ω ∈ {w | excursionHittingTime D D' F j w < ⊤} := Set.mem_of_indicator_ne_zero h
    have h1 : excursionHittingTime D D' F j ω < ⊤ := hmem
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h1.ne
    rw [Set.indicator_of_mem (show ω ∈ {w | excursionHittingTime D D' F j w < ⊤} from h1), ← hs, WithTop.untopD_coe] at h
    obtain ⟨u, hu0, huζ, -, huK⟩ := hittingTimeBeforeExit_lt_iff.1 (hfin D 0 (ω.shift s) h)
    obtain ⟨i, hi, -⟩ := exists_matched_left hD hDD' hFc hFD hKc hKD ω hs.symm hu0 huζ huK
    exact ⟨i, hi⟩
  · have h1 : excursionHittingTime D D' F j ω < ⊤ := by
      obtain ⟨t, -, -, -, hj⟩ := h
      exact hj.1.trans_lt (WithTop.coe_lt_top t)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h1.ne
    rw [Set.indicator_of_mem (show ω ∈ {w | excursionHittingTime D D' F j w < ⊤} from h1), ← hs, WithTop.untopD_coe]
    have hτ := h.hittingTime_eq hD hDD' hFc hFD hKc hKF hs.symm
    refine Set.indicator_eq_indicator ?_ rfl
    cases b with
    | false => exact eval_add_iff hτ A
    | true => exact eval_add_iff (quittingTime_eq_add hτ) A

end Kallenberg.Internal.PotentialTheory.VisitMatching
