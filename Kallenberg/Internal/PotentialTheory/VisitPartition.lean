/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.ExcursionOrder
-- `import all` for the private `excursionHittingTime_attained`, `hittingTimeBeforeExit_lt_iff`, `notMem_of_exit_eq`
import all Kallenberg.Internal.PotentialTheory.ExcursionOrder
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Partition by visits to a compact neighborhood

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.VisitPartition

variable {E : Type*} [TopologicalSpace E] {D D' K : Set E}

/-- The times from the `j`-th hitting time of `K` (included) until the next exit from `D`
(excluded), for a continuous path `ω`. It is empty if the hitting time is infinite. -/
noncomputable def piece (D D' K : Set E) (ω : ContinuousPath E) (j : ℕ) : Set ℝ≥0 :=
  {t | (excursionHittingTime D D' K j) ω ≤ ↑t ∧
    (t : WithTop ℝ≥0) < (iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D)) ω}

/-- The `j`-th hitting time is at most the first exit time from `D` after it. -/
theorem hittingTime_le_exitTime (D D' K : Set E) (ω : ContinuousPath E) (j : ℕ) :
    excursionHittingTime D D' K j ω ≤
      iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω := by
  rcases hτ : excursionHittingTime D D' K j ω with _ | s
  · rw [iteratedTime_of_eq_top _ _ hτ]
    exact le_rfl
  · rw [iteratedTime_of_eq_coe _ _ hτ]
    exact le_self_add

/-- The first exit time from `D` after the `j`-th hitting time is at most the next hitting time. -/
theorem exitTime_le_hittingTime_succ (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) (j : ℕ) :
    iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω ≤
      excursionHittingTime D D' K (j + 1) ω := by
  refine le_of_not_gt fun h ↦ ?_
  obtain ⟨t, h1, -, h2, -⟩ := ((ExcursionOrder.block hD hDD' hK hKD ω j).2.2.2 _).1 h
  exact lt_asymm h1 h2

/-- The first exit time from `D` after the `i`-th hitting time is at most every later hitting time.
-/
private lemma exitTime_le_hittingTime_of_lt (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) {i j : ℕ} (hij : i < j) :
    iteratedTime ContinuousPath.shift (excursionHittingTime D D' K i) (domainExitTime D) ω ≤
      excursionHittingTime D D' K j ω := by
  induction j, hij using Nat.le_induction with
  | base => exact exitTime_le_hittingTime_succ hD hDD' hK hKD ω i
  | succ j _ ih =>
    exact (ih.trans (hittingTime_le_exitTime D D' K ω j)).trans (exitTime_le_hittingTime_succ hD hDD' hK hKD ω j)

/-- If a positive time `t` of visit to `K` before the exit from `D'` is in no piece, then every exit
time from `D` after a hitting time is less than `t`. -/
private lemma exitTime_lt_of_forall_notMem (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (ω : ContinuousPath E) {t : ℝ≥0} (ht0 : 0 < t) (htζ : (t : WithTop ℝ≥0) < domainExitTime D' ω) (htK : ω.1 t ∈ K)
    (h : ∀ j, t ∉ piece D D' K ω j) (j : ℕ) :
    iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω < t := by
  have key : ∀ i, excursionHittingTime D D' K i ω ≤ t →
      iteratedTime ContinuousPath.shift (excursionHittingTime D D' K i) (domainExitTime D) ω < t := fun i hi ↦
    lt_of_le_of_ne (le_of_not_gt fun hlt ↦ h i ⟨hi, hlt⟩) fun heq ↦ notMem_of_exit_eq hD ω i heq (hKD htK)
  refine key j ?_
  induction j with
  | zero => exact le_of_forall_gt fun b hb ↦ hittingTimeBeforeExit_lt_iff.2 ⟨t, ht0, htζ, hb, htK⟩
  | succ j ih =>
    exact le_of_forall_gt fun b hb ↦
      ((ExcursionOrder.block hD hDD' hK hKD ω j).2.2.2 b).2 ⟨t, key j ih, htζ, hb, htK⟩

/-- Let `D ⊆ D'`, with `D` open, and `K ⊆ D` closed. For every continuous path, the pieces are
disjoint measurable sets of times before the exit from `D'` at which the path is in `D`, and they
contain all the positive times of visit to `K` before the exit from `D'`. -/
theorem partition (hD : IsOpen D) (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) :
    Pairwise (fun i j ↦ Disjoint (piece D D' K ω i) (piece D D' K ω j)) ∧
    (∀ j, MeasurableSet (piece D D' K ω j)) ∧
    (∀ j t, t ∈ piece D D' K ω j → (t : WithTop ℝ≥0) < domainExitTime D' ω ∧ ω.1 t ∈ D) ∧
    (∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < domainExitTime D' ω → ω.1 t ∈ K → ∃ j, t ∈ piece D D' K ω j) := by
  refine ⟨?_, fun j ↦ ?_, fun j t ht ↦ ?_, fun t ht0 htζ htK ↦ ?_⟩
  · have hlt : ∀ i j, i < j → Disjoint (piece D D' K ω i) (piece D D' K ω j) := fun i j hij ↦
      Set.disjoint_left.2 fun t hi hj ↦
        absurd (hi.2.trans_le (exitTime_le_hittingTime_of_lt hD hDD' hK hKD ω hij)) (not_lt_of_ge hj.1)
    exact fun i j hij ↦ hij.lt_or_gt.elim (hlt i j) fun h ↦ (hlt j i h).symm
  · refine Set.OrdConnected.measurableSet ⟨fun a ha b hb c hc ↦ ?_⟩
    exact ⟨ha.1.trans (WithTop.coe_le_coe.2 hc.1), (WithTop.coe_le_coe.2 hc.2).trans_lt hb.2⟩
  · obtain ⟨h1, h2⟩ := ht
    have hne : excursionHittingTime D D' K j ω ≠ ⊤ := (h1.trans_lt (WithTop.coe_lt_top t)).ne
    refine ⟨h2.trans_le ((ExcursionOrder.block hD hDD' hK hKD ω j).1.resolve_right hne), ?_⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [iteratedTime_of_eq_coe _ _ hs.symm] at h2
    rw [← hs] at h1
    obtain ⟨u, rfl⟩ := exists_add_of_le (WithTop.coe_le_coe.1 h1)
    rcases eq_or_ne u 0 with rfl | hu
    · rw [add_zero]
      exact hKD (excursionHittingTime_attained hD hDD' hK hKD ω j s hs.symm).1
    · rw [WithTop.coe_add] at h2
      have h3 := domainExitTime_mem_of_lt (ω.shift s) (pos_iff_ne_zero.2 hu) ((WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 h2)
      rw [add_comm]
      exact h3
  · by_contra! h
    have hσt := exitTime_lt_of_forall_notMem hD hDD' hK hKD ω ht0 htζ htK h
    -- the finite values of the hitting times and of the exit times
    have hr : ∀ j, ∃ r : ℝ≥0, (r : WithTop ℝ≥0) =
        iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D) ω := fun j ↦
      WithTop.ne_top_iff_exists.1 ((hσt j).trans (WithTop.coe_lt_top t)).ne
    choose r hr using hr
    have hs : ∀ j, ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = excursionHittingTime D D' K j ω := fun j ↦
      WithTop.ne_top_iff_exists.1
        (((hittingTime_le_exitTime D D' K ω j).trans_lt (hσt j)).trans (WithTop.coe_lt_top t)).ne
    choose s hs using hs
    have hsr : ∀ j, s j ≤ r j := fun j ↦ WithTop.coe_le_coe.1 (by
      rw [hs, hr]
      exact hittingTime_le_exitTime D D' K ω j)
    have hrs : ∀ j, r j ≤ s (j + 1) := fun j ↦ WithTop.coe_le_coe.1 (by
      rw [hs, hr]
      exact exitTime_le_hittingTime_succ hD hDD' hK hKD ω j)
    have hrt : ∀ j, r j ≤ t := fun j ↦ WithTop.coe_le_coe.1 (by
      rw [hr]
      exact (hσt j).le)
    -- both sequences have the same limit, at which the path is in `K` and outside `D`
    have hlim : Tendsto s atTop (𝓝 (⨆ j, s j)) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun j ↦ (hsr j).trans (hrs j))
        ⟨t, Set.forall_mem_range.2 fun j ↦ (hsr j).trans (hrt j)⟩
    have hlim' : Tendsto r atTop (𝓝 (⨆ j, s j)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (hlim.comp (tendsto_add_atTop_nat 1)) hsr hrs
    have h1 : ω.1 (⨆ j, s j) ∈ K := hK.mem_of_tendsto ((ω.2.tendsto _).comp hlim)
      (Eventually.of_forall fun j ↦ (excursionHittingTime_attained hD hDD' hK hKD ω j (s j) (hs j).symm).1)
    have h2 : ω.1 (⨆ j, s j) ∈ Dᶜ := hD.isClosed_compl.mem_of_tendsto ((ω.2.tendsto _).comp hlim')
      (Eventually.of_forall fun j ↦ notMem_of_exit_eq hD ω j (hr j).symm)
    exact h2 (hKD h1)

end Kallenberg.Internal.PotentialTheory.VisitPartition
