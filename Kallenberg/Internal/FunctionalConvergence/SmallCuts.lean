/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Finite cuts controlling oscillation

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Kallenberg.Internal.FunctionalConvergence.SmallCuts

private lemma exists_oscillation_ball {T S : Type*} [MetricSpace T] [LinearOrder T]
    [PseudoMetricSpace S] (x : CadlagMap T S) {ε : ℝ} (he : 0 < ε) (c : T) :
    ∃ r > 0, ∀ s ∈ Metric.ball c r, ∀ t ∈ Metric.ball c r,
      (s < c → t < c → dist (x s) (x t) ≤ ε) ∧
        (c ≤ s → c ≤ t → dist (x s) (x t) ≤ ε) := by
  obtain ⟨l, hl⟩ := x.isCadlag.tendsto_nhdsLT c
  have hleft : ∀ᶠ s in 𝓝 c, s < c → dist (x s) l < ε / 2 :=
    eventually_nhdsWithin_iff.1 (hl.eventually (Metric.ball_mem_nhds l (half_pos he)))
  have hright : ∀ᶠ s in 𝓝 c, c < s → dist (x s) (x c) < ε / 2 :=
    eventually_nhdsWithin_iff.1
      ((x.isCadlag.isRightContinuous c).tendsto.eventually
        (Metric.ball_mem_nhds (x c) (half_pos he)))
  have hmem : {s : T | (s < c → dist (x s) l < ε / 2) ∧
      (c < s → dist (x s) (x c) < ε / 2)} ∈ 𝓝 c :=
    hleft.and hright
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨r, hr, fun s hs t ht ↦ ⟨fun hsc htc ↦ ?_, fun hcs hct ↦ ?_⟩⟩
  · have h1 : dist (x s) l < ε / 2 := (hball hs).1 hsc
    have h2 : dist (x t) l < ε / 2 := (hball ht).1 htc
    have htri : dist (x s) (x t) ≤ dist (x s) l + dist l (x t) := dist_triangle _ _ _
    rw [dist_comm l (x t)] at htri
    linarith
  · rcases eq_or_lt_of_le hcs with rfl | hcs'
    · rcases eq_or_lt_of_le hct with rfl | hct'
      · rw [dist_self]
        exact he.le
      · have h2 : dist (x t) (x c) < ε / 2 := (hball ht).2 hct'
        rw [dist_comm]
        linarith
    · rcases eq_or_lt_of_le hct with rfl | hct'
      · have h1 : dist (x s) (x c) < ε / 2 := (hball hs).2 hcs'
        linarith
      · have h1 : dist (x s) (x c) < ε / 2 := (hball hs).2 hcs'
        have h2 : dist (x t) (x c) < ε / 2 := (hball ht).2 hct'
        have htri : dist (x s) (x t) ≤ dist (x s) (x c) + dist (x c) (x t) :=
          dist_triangle _ _ _
        rw [dist_comm (x c) (x t)] at htri
        linarith

/-- Finite cuts controlling oscillations: for a càdlàg path `x` on a proper, densely ordered metric
order and `ε > 0`, there are finitely many cuts containing `⊥` and every maximum such that `x` has
oscillation at most `ε` between any two points of the ball of radius `L` around `⊥` that the cuts do
not separate. -/
theorem cuts {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T] {S : Type*} [PseudoMetricSpace S]
    (hr : ∀ s t : T, s ≤ t → dist t ⊥ = dist s ⊥ + dist s t) (x : CadlagMap T S) (L ε : ℝ)
    (he : 0 < ε) :
    ∃ C : Finset T, ⊥ ∈ C ∧ (∀ t : T, IsTop t → t ∈ C) ∧
      ∀ s t : T, dist s ⊥ ≤ L → dist t ⊥ ≤ L → (∀ c ∈ C, c ≤ s ↔ c ≤ t) →
        dist (x s) (x t) ≤ ε := by
  classical
  have hmono : Monotone fun t : T ↦ dist t ⊥ := fun s t h ↦ by
    change dist s ⊥ ≤ dist t ⊥
    rw [hr s t h]
    exact le_add_of_nonneg_right dist_nonneg
  let K : Set T := Metric.closedBall (⊥ : T) (max L 0)
  have hK : IsCompact K := isCompact_closedBall ⊥ (max L 0)
  choose r hrpos hosc using fun c : K ↦ exists_oscillation_ball (T := T) (S := S) x he c.1
  let U : K → Set T := fun c ↦ Metric.ball c.1 (r c)
  have hUo : ∀ c : K, IsOpen (U c) := fun _ ↦ Metric.isOpen_ball
  have hKU : K ⊆ ⋃ c : K, U c := by
    intro y hy
    exact mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hrpos ⟨y, hy⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo hKU
  have hKcover : K ⊆ ⋃ i : F, U i.1 := by
    intro y hy
    obtain ⟨i, hiF, hyi⟩ := mem_iUnion₂.1 (hF hy)
    exact mem_iUnion.2 ⟨⟨i, hiF⟩, hyi⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric (s := K) (c := fun i : F ↦ U i.1)
    hK (fun i ↦ hUo i.1) hKcover
  obtain ⟨N, _, hNfin, hNcov⟩ :=
    finite_cover_balls_of_compact hK (e := δ / 4) (by linarith)
  let topFinset : Finset T := if h : ∃ t : T, IsTop t then {h.choose} else ∅
  have htop : ∀ t : T, IsTop t → t ∈ topFinset := by
    intro t ht
    dsimp [topFinset]
    split_ifs with h
    · rw [Finset.mem_singleton]
      exact le_antisymm (h.choose_spec t) (ht h.choose)
    · exact absurd ⟨t, ht⟩ h
  let C : Finset T := insert ⊥ (topFinset ∪ F.image Subtype.val ∪ hNfin.toFinset)
  have hbotC : ⊥ ∈ C := Finset.mem_insert_self _ _
  have htopC : ∀ t : T, IsTop t → t ∈ C := fun t ht ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (htop t ht)))
  have hcenterC : ∀ i : F, ((i : K) : T) ∈ C := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i : K), i.2, rfl⟩)))
  have hnetC : ∀ n ∈ N, n ∈ C := fun n hn ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (hNfin.mem_toFinset.2 hn))
  refine ⟨C, hbotC, htopC, ?_⟩
  have hmain : ∀ s t : T, dist s ⊥ ≤ L → dist t ⊥ ≤ L → s ≤ t →
      (∀ c ∈ C, c ≤ s ↔ c ≤ t) → dist (x s) (x t) ≤ ε := by
    intro s t hsL htL hst_le hcut
    have hsK : s ∈ K := by
      rw [Metric.mem_closedBall]
      exact hsL.trans (le_max_left L 0)
    by_cases hδs : δ ≤ dist s t
    · exfalso
      have hrt : dist t ⊥ = dist s ⊥ + dist s t := hr s t hst_le
      let target : ℝ := (dist s ⊥ + dist t ⊥) / 2
      have hcont : ContinuousOn (fun u : T ↦ dist u ⊥) (Set.Icc s t) :=
        ((continuous_id.dist continuous_const).continuousOn)
      have hle1 : dist s ⊥ ≤ target := by
        dsimp [target]
        linarith
      have hle2 : target ≤ dist t ⊥ := by
        dsimp [target]
        linarith
      obtain ⟨m, _, hm_dist⟩ :=
        intermediate_value_Icc hst_le hcont ⟨hle1, hle2⟩
      change dist m ⊥ = target at hm_dist
      have hsm_lt : dist s ⊥ < dist m ⊥ := by
        rw [hm_dist]
        dsimp [target]
        linarith
      have hmt_lt : dist m ⊥ < dist t ⊥ := by
        rw [hm_dist]
        dsimp [target]
        linarith
      have hsm : s < m := hmono.reflect_lt hsm_lt
      have hmt : m < t := hmono.reflect_lt hmt_lt
      have hsm_dist : dist s m = dist s t / 2 := by
        have h1 := hr s m hsm.le
        rw [hm_dist] at h1
        dsimp [target] at h1
        linarith
      have hmt_dist : dist m t = dist s t / 2 := by
        have h1 := hr m t hmt.le
        rw [hm_dist] at h1
        dsimp [target] at h1
        linarith
      have hmK : m ∈ K := by
        rw [Metric.mem_closedBall]
        rw [hm_dist]
        exact hle2.trans (htL.trans (le_max_left L 0))
      obtain ⟨n, hnN, hmn⟩ := mem_iUnion₂.1 (hNcov hmK)
      have hmn_dist : dist m n < δ / 4 := Metric.mem_ball.1 hmn
      have htri1 : dist n ⊥ < dist m ⊥ + δ / 4 := by
        have h := dist_triangle n m ⊥
        rw [dist_comm n m] at h
        linarith [hmn_dist]
      have htri2 : dist m ⊥ - δ / 4 < dist n ⊥ := by
        have h := dist_triangle m n ⊥
        linarith [hmn_dist]
      have hsn_lt : dist s ⊥ < dist n ⊥ := by
        have hsm_eq := hr s m hsm.le
        linarith [hsm_eq, hsm_dist, hδs, htri2]
      have hnt_lt : dist n ⊥ < dist t ⊥ := by
        have hmt_eq := hr m t hmt.le
        linarith [hmt_eq, hmt_dist, hδs, htri1]
      have hsn : s < n := hmono.reflect_lt hsn_lt
      have hnt : n < t := hmono.reflect_lt hnt_lt
      have hnC : n ∈ C := hnetC n hnN
      exact absurd ((hcut n hnC).2 hnt.le) (not_le_of_gt hsn)
    · have hδlt : dist s t < δ := not_le.1 hδs
      obtain ⟨i, hball_sub⟩ := hδ s hsK
      have htball : t ∈ Metric.ball s δ := by
        rw [Metric.mem_ball]
        rw [dist_comm]
        exact hδlt
      have hsball : s ∈ Metric.ball s δ := Metric.mem_ball_self hδpos
      have htU : t ∈ U i.1 := hball_sub htball
      have hsU : s ∈ U i.1 := hball_sub hsball
      have hcutc : i.1 ≤ s ↔ i.1 ≤ t := hcut i.1 (hcenterC i)
      by_cases hcs : i.1 ≤ s
      · exact ((hosc i) s hsU t htU).2 hcs (hcutc.1 hcs)
      · have hsc : s < i.1 := not_le.1 hcs
        have htc : t < i.1 := not_le.1 (fun ht' ↦ hcs (hcutc.2 ht'))
        exact ((hosc i) s hsU t htU).1 hsc htc
  intro s t hsL htL hcut
  rcases le_total s t with hst | hts
  · exact hmain s t hsL htL hst hcut
  · rw [dist_comm]
    exact hmain t s htL hsL hts fun c hc ↦ (hcut c hc).symm

end Kallenberg.Internal.FunctionalConvergence.SmallCuts
