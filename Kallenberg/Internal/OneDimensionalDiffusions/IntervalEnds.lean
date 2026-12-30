/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions

/-! # Auxiliary results: Intervals in the extended line

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace IntervalEnds

variable {I : Set ℝ}

/-- An order-connected subset of `ℝ` with nonempty interior has two endpoints in `EReal`; its
closure in `EReal` is the closed interval between them, its interior maps to the open interval, its
closure in `ℝ` is the pullback of the closed interval, and its `intervalEndpoints` are the two
endpoints. -/
theorem ends (hI : I.OrdConnected) (hne : (interior I).Nonempty) :
    ∃ a b : EReal, a < b ∧ closure ((↑) '' I : Set EReal) = Set.Icc a b ∧
      ((↑) '' interior I : Set EReal) = Set.Ioo a b ∧
      closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b} ∧ intervalEndpoints I = {a, b} := by
  set S : Set EReal := (↑) '' I with hS
  let a : EReal := sInf S
  let b : EReal := sSup S
  have hab : a < b := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have hxm : x - ε / 2 ∈ interior I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : x - ε / 2 - x = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have hxp : x + ε / 2 ∈ interior I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : x + ε / 2 - x = ε / 2 := by ring
      rw [this, abs_of_pos (half_pos hε)]
      linarith)
    have h1 : a ≤ ((x - ε / 2 : ℝ) : EReal) := sInf_le ⟨x - ε / 2, interior_subset hxm, rfl⟩
    have h2 : ((x - ε / 2 : ℝ) : EReal) < ((x + ε / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe (by linarith)
    have h3 : ((x + ε / 2 : ℝ) : EReal) ≤ b := le_sSup ⟨x + ε / 2, interior_subset hxp, rfl⟩
    exact lt_of_le_of_lt h1 (h2.trans_le h3)
  have hIoo_sub : Set.Ioo a b ⊆ S := by
    rintro y ⟨hay, hyb⟩
    obtain ⟨s, hsS, hsy⟩ : ∃ s ∈ S, s < y := by
      by_contra h
      push Not at h
      exact (not_le_of_gt hay) (le_sInf h)
    obtain ⟨t, htS, hyt⟩ : ∃ t ∈ S, y < t := by
      by_contra h
      push Not at h
      exact (not_le_of_gt hyb) (sSup_le h)
    obtain ⟨x₁, hx₁, rfl⟩ := hsS
    obtain ⟨x₂, hx₂, rfl⟩ := htS
    have hy_ne_bot : y ≠ ⊥ := fun h => by
      rw [h] at hsy
      exact not_lt_bot hsy
    have hy_ne_top : y ≠ ⊤ := fun h => by
      rw [h] at hyt
      exact not_top_lt hyt
    have hx₁y : x₁ < y.toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hy_ne_top hy_ne_bot]
      exact hsy
    have hyx₂ : y.toReal < x₂ := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hy_ne_top hy_ne_bot]
      exact hyt
    refine ⟨y.toReal, hI.out hx₁ hx₂ ⟨hx₁y.le, hyx₂.le⟩, ?_⟩
    exact EReal.coe_toReal hy_ne_top hy_ne_bot
  have hcl : closure S = Set.Icc a b := by
    apply le_antisymm
    · refine closure_minimal (fun y hy => ?_) isClosed_Icc
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨sInf_le ⟨x, hx, rfl⟩, le_sSup ⟨x, hx, rfl⟩⟩
    · rw [← closure_Ioo (ne_of_lt hab)]
      exact closure_mono hIoo_sub
  have hmem_int : ∀ x : ℝ, x ∈ interior I ↔ a < (x : EReal) ∧ (x : EReal) < b := by
    intro x
    constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
      have hxm : x - ε / 2 ∈ interior I := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : x - ε / 2 - x = -(ε / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hε)]
        linarith)
      have hxp : x + ε / 2 ∈ interior I := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : x + ε / 2 - x = ε / 2 := by ring
        rw [this, abs_of_pos (half_pos hε)]
        linarith)
      refine ⟨lt_of_le_of_lt (sInf_le ⟨x - ε / 2, interior_subset hxm, rfl⟩)
          (EReal.coe_lt_coe (by linarith)), ?_⟩
      exact lt_of_lt_of_le (EReal.coe_lt_coe (by linarith))
        (le_sSup ⟨x + ε / 2, interior_subset hxp, rfl⟩)
    · rintro ⟨hax, hxb⟩
      have hxS : (x : EReal) ∈ S := hIoo_sub ⟨hax, hxb⟩
      obtain ⟨y, hyI, hyx⟩ := hxS
      have hyx' : y = x := EReal.coe_injective hyx
      rw [hyx'] at hyI
      obtain ⟨s, hsS, hsx⟩ : ∃ s ∈ S, s < (x : EReal) := by
        by_contra h
        push Not at h
        exact (not_le_of_gt hax) (le_sInf h)
      obtain ⟨t, htS, hxt⟩ : ∃ t ∈ S, (x : EReal) < t := by
        by_contra h
        push Not at h
        exact (not_le_of_gt hxb) (sSup_le h)
      obtain ⟨x₁, hx₁I, rfl⟩ := hsS
      obtain ⟨x₂, hx₂I, rfl⟩ := htS
      have hx₁x : x₁ < x := EReal.coe_lt_coe_iff.1 hsx
      have hxx₂ : x < x₂ := EReal.coe_lt_coe_iff.1 hxt
      have hsubIoo : Set.Ioo x₁ x₂ ⊆ I := Set.Ioo_subset_Icc_self.trans (hI.out hx₁I hx₂I)
      have hxint : x ∈ interior (Set.Ioo x₁ x₂) := by
        rw [isOpen_Ioo.interior_eq]
        exact ⟨hx₁x, hxx₂⟩
      exact interior_mono hsubIoo hxint
  have himg_int : ((↑) '' interior I : Set EReal) = Set.Ioo a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem_int x).1 hx
    · intro hy
      have hy_ne_bot : y ≠ ⊥ := fun h => by
        rw [h] at hy
        exact not_lt_bot hy.1
      have hy_ne_top : y ≠ ⊤ := fun h => by
        rw [h] at hy
        exact not_top_lt hy.2
      refine ⟨y.toReal, (hmem_int y.toReal).2 ?_, EReal.coe_toReal hy_ne_top hy_ne_bot⟩
      rwa [EReal.coe_toReal hy_ne_top hy_ne_bot]
  have hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b} := by
    have h := EReal.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      EReal.isOpenEmbedding_coe.continuous ((↑) '' I : Set EReal)
    rw [hcl, Set.preimage_image_eq I EReal.coe_injective] at h
    ext x
    rw [← h]
    rfl
  refine ⟨a, b, hab, hcl, himg_int, hclR, ?_⟩
  rw [intervalEndpoints, hcl, himg_int]
  exact Set.Icc_sdiff_Ioo_same hab.le

/-- An order-connected subset of `ℝ` with nonempty interior has an exhaustion by nested open
intervals with endpoints in its interior, strictly decreasing on the left and strictly increasing on
the right. -/
theorem exhaust (hi : I.OrdConnected) (hn : (interior I).Nonempty) :
    ∃ a b : ℕ → ℝ,
      (∀ n, a n ∈ interior I ∧ b n ∈ interior I ∧ a n < b n ∧ a (n + 1) < a n ∧ b n < b (n + 1)) ∧
        interior I = ⋃ n, Set.Ioo (a n) (b n) := by
  obtain ⟨a₀, b₀, hab, -, himg, -, -⟩ := ends hi hn
  obtain ⟨m, hm⟩ := hn
  have hmI : (m : EReal) ∈ Set.Ioo a₀ b₀ := by
    rw [← himg]
    exact ⟨m, hm, rfl⟩
  obtain ⟨u, hu_anti, hu_mem, hu_lim⟩ := exists_seq_strictAnti_tendsto' hmI.1
  obtain ⟨v, hv_mono, hv_mem, hv_lim⟩ := exists_seq_strictMono_tendsto' hmI.2
  have hu_ne_bot : ∀ n, u n ≠ ⊥ := fun n h => by
    have h1 := (hu_mem n).1
    rw [h] at h1
    exact not_lt_bot h1
  have hu_ne_top : ∀ n, u n ≠ ⊤ := fun n h => by
    have h2 := (hu_mem n).2
    rw [h] at h2
    exact not_top_lt h2
  have hv_ne_bot : ∀ n, v n ≠ ⊥ := fun n h => by
    have h1 := (hv_mem n).1
    rw [h] at h1
    exact not_lt_bot h1
  have hv_ne_top : ∀ n, v n ≠ ⊤ := fun n h => by
    have h2 := (hv_mem n).2
    rw [h] at h2
    exact not_top_lt h2
  let a : ℕ → ℝ := fun n => (u n).toReal
  let b : ℕ → ℝ := fun n => (v n).toReal
  have ha_coe : ∀ n, (a n : EReal) = u n := fun n => EReal.coe_toReal (hu_ne_top n) (hu_ne_bot n)
  have hb_coe : ∀ n, (b n : EReal) = v n := fun n => EReal.coe_toReal (hv_ne_top n) (hv_ne_bot n)
  have ha_mem : ∀ n, a n ∈ interior I := fun n => by
    have h : (a n : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg, ha_coe n]
      exact ⟨(hu_mem n).1, (hu_mem n).2.trans hmI.2⟩
    obtain ⟨x, hx, hxa⟩ := h
    have hxa' : x = a n := EReal.coe_injective hxa
    rwa [hxa'] at hx
  have hb_mem : ∀ n, b n ∈ interior I := fun n => by
    have h : (b n : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg, hb_coe n]
      exact ⟨hmI.1.trans (hv_mem n).1, (hv_mem n).2⟩
    obtain ⟨x, hx, hxb⟩ := h
    have hxb' : x = b n := EReal.coe_injective hxb
    rwa [hxb'] at hx
  have ha_anti : ∀ n, a (n + 1) < a n := fun n => by
    rw [← EReal.coe_lt_coe_iff, ha_coe (n + 1), ha_coe n]
    exact hu_anti (Nat.lt_succ_self n)
  have hb_mono : ∀ n, b n < b (n + 1) := fun n => by
    rw [← EReal.coe_lt_coe_iff, hb_coe n, hb_coe (n + 1)]
    exact hv_mono (Nat.lt_succ_self n)
  have hab' : ∀ n, a n < b n := fun n => by
    rw [← EReal.coe_lt_coe_iff, ha_coe n, hb_coe n]
    exact (hu_mem n).2.trans (hv_mem n).1
  refine ⟨a, b, ⟨fun n => ⟨ha_mem n, hb_mem n, hab' n, ha_anti n, hb_mono n⟩, ?_⟩⟩
  apply le_antisymm
  · intro x hx
    have hxIoo : (x : EReal) ∈ Set.Ioo a₀ b₀ := by
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    obtain ⟨n₁, hn₁⟩ : ∃ n, u n < (x : EReal) :=
      (hu_lim.eventually (isOpen_Iio.mem_nhds hxIoo.1)).exists
    obtain ⟨n₂, hn₂⟩ : ∃ n, (x : EReal) < v n :=
      (hv_lim.eventually (isOpen_Ioi.mem_nhds hxIoo.2)).exists
    set N := max n₁ n₂
    have hN₁ : u N ≤ u n₁ := hu_anti.antitone (le_max_left n₁ n₂)
    have hN₂ : v n₂ ≤ v N := hv_mono.monotone (le_max_right n₁ n₂)
    have haN : a N < x := by
      rw [← EReal.coe_lt_coe_iff, ha_coe N]
      exact hN₁.trans_lt hn₁
    have hbN : x < b N := by
      rw [← EReal.coe_lt_coe_iff, hb_coe N]
      exact hn₂.trans_le hN₂
    exact Set.mem_iUnion.2 ⟨N, haN, hbN⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    have hxIoo : (x : EReal) ∈ Set.Ioo a₀ b₀ := by
      constructor
      · have h1 : a₀ < (a n : EReal) := by
          rw [ha_coe n]
          exact (hu_mem n).1
        exact h1.trans (EReal.coe_lt_coe hn.1)
      · have h2 : (b n : EReal) < b₀ := by
          rw [hb_coe n]
          exact (hv_mem n).2
        exact (EReal.coe_lt_coe hn.2).trans h2
    have hxS : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rwa [himg]
    obtain ⟨y, hy, hyx⟩ := hxS
    have hyx' : y = x := EReal.coe_injective hyx
    rwa [hyx'] at hy

end IntervalEnds

/-- Check of `intervalEndpoints`: the endpoints of a bounded interval, of a half-line and of `ℝ`. -/
theorem intervalEndpoints_eq :
    (∀ l r : ℝ, l < r →
        intervalEndpoints (Set.Ioo l r) = {(l : EReal), (r : EReal)} ∧
          intervalEndpoints (Set.Icc l r) = {(l : EReal), (r : EReal)}) ∧
      (∀ l : ℝ, intervalEndpoints (Set.Ioi l) = {(l : EReal), ⊤}) ∧
        intervalEndpoints Set.univ = {⊥, ⊤} := by
  refine ⟨fun l r hlr => ⟨?_, ?_⟩, fun l => ?_, ?_⟩
  · rw [intervalEndpoints, interior_Ioo, EReal.image_coe_Ioo l r,
      closure_Ioo (EReal.coe_lt_coe hlr).ne]
    exact Set.Icc_sdiff_Ioo_same (EReal.coe_lt_coe hlr).le
  · rw [intervalEndpoints, interior_Icc, EReal.image_coe_Icc l r, EReal.image_coe_Ioo l r,
      isClosed_Icc.closure_eq]
    exact Set.Icc_sdiff_Ioo_same (EReal.coe_lt_coe hlr).le
  · rw [intervalEndpoints, interior_Ioi, EReal.image_coe_Ioi l,
      closure_Ioo (EReal.coe_lt_top l).ne]
    exact Set.Icc_sdiff_Ioo_same (EReal.coe_lt_top l).le
  · rw [intervalEndpoints, interior_univ, Set.image_univ, EReal.range_coe_eq_Ioo,
      closure_Ioo (bot_ne_top : (⊥ : EReal) ≠ ⊤)]
    exact Set.Icc_sdiff_Ioo_same bot_le

end Kallenberg.Internal.OneDimensionalDiffusions
