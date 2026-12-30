/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.RogersShephardInequality

/-! # Auxiliary results: Space filling by disjoint translates of convex sets

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Lemma 25.15: for a bounded set `K` and a finite increasing chain of bounded
convex sets `B 0 ⊆ ⋯ ⊆ B m` with `volume (B 0) > 0`, there is a finite set `M ⊆ K` whose translates
`B (h x) + x` are pairwise disjoint and satisfy
`volume K ≤ (2 * d).choose d * ∑ x ∈ M, volume (B (h x))`. -/
theorem exists_finset_pairwiseDisjoint_volume_le_choose_mul_sum {d : ℕ} {m : ℕ}
    {B : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : Monotone B) (hconv : ∀ i, Convex ℝ (B i)) (hbdd : ∀ i, Bornology.IsBounded (B i))
    (h0 : 0 < volume (B 0)) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    (h : EuclideanSpace ℝ (Fin d) → Fin (m + 1)) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin d)), (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x ↦ x +ᵥ B (h x)) ∧
        volume K ≤ (2 * d).choose d * ∑ x ∈ M, volume (B (h x)) := by
  classical
  let C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) := fun x ↦ x +ᵥ B (h x)
  let W : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i, K + B i
  have hWbdd : Bornology.IsBounded W := by
    dsimp [W]
    exact Bornology.isBounded_iUnion.2 fun i => hK.add (hbdd i)
  have hWfin : volume W ≠ ∞ := hWbdd.measure_lt_top.ne
  let v : ℝ≥0∞ := volume (interior (B 0))
  have hv_eq : v = volume (B 0) := measure_interior_of_null_frontier ((hconv 0).addHaar_frontier volume)
  have hv_pos : 0 < v := by rw [hv_eq]; exact h0
  have hv_ne_top : v ≠ ∞ := by rw [hv_eq]; exact (hbdd 0).measure_lt_top.ne
  have hv_real_pos : 0 < v.toReal := ENNReal.toReal_pos hv_pos.ne' hv_ne_top
  let N : ℕ := ⌊(volume W).toReal / v.toReal⌋₊
  have hcard_bound : ∀ M : Finset (EuclideanSpace ℝ (Fin d)),
      (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
      (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint C → M.card ≤ N := by
    intro M hMK hdisj
    have hCnull : ∀ x ∈ M, NullMeasurableSet (C x) volume := fun x _ => by
      exact ((hconv (h x)).vadd x).nullMeasurableSet volume
    have hsum_eq : volume (⋃ x ∈ M, C x) = ∑ x ∈ M, volume (C x) := by
      exact measure_biUnion_finset₀ (hdisj.aedisjoint) hCnull
    have hsub_int : ∀ x ∈ M, x +ᵥ interior (B 0) ⊆ C x := fun x _ => by
      refine Set.vadd_set_mono ?_
      exact interior_subset.trans (hmono (Fin.zero_le (h x)))
    have hsum_le : ∑ x ∈ M, volume (x +ᵥ interior (B 0)) ≤ ∑ x ∈ M, volume (C x) := by
      exact Finset.sum_le_sum fun x hx => measure_mono (hsub_int x hx)
    have hconst : ∑ x ∈ M, volume (x +ᵥ interior (B 0)) = (M.card : ℝ≥0∞) * v := by
      calc
        ∑ x ∈ M, volume (x +ᵥ interior (B 0)) = ∑ _x ∈ M, v := by
          refine Finset.sum_congr rfl fun x _ => ?_
          change volume (x +ᵥ interior (B 0)) = volume (interior (B 0))
          rw [measure_vadd]
        _ = M.card • v := Finset.sum_const v
        _ = (M.card : ℝ≥0∞) * v := by rw [nsmul_eq_mul]
    have hsubW : (⋃ x ∈ M, C x) ⊆ W := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      rcases hy with ⟨x, hxM, hyC⟩
      have hyC' : ∃ b, b ∈ B (h x) ∧ x +ᵥ b = y := by
        simpa only [C, Set.mem_vadd_set] using hyC
      rcases hyC' with ⟨b, hb, rfl⟩
      exact Set.mem_iUnion.2 ⟨h x, Set.add_mem_add (hMK hxM) hb⟩
    have h_bound_vol : (M.card : ℝ≥0∞) * v ≤ volume W := by
      calc
        (M.card : ℝ≥0∞) * v = ∑ x ∈ M, volume (x +ᵥ interior (B 0)) := hconst.symm
        _ ≤ ∑ x ∈ M, volume (C x) := hsum_le
        _ = volume (⋃ x ∈ M, C x) := hsum_eq.symm
        _ ≤ volume W := measure_mono hsubW
    have htoReal : (M.card : ℝ) * v.toReal ≤ (volume W).toReal := by
      have hcard_ne_top : (M.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      have hmul_ne_top : (M.card : ℝ≥0∞) * v ≠ ∞ := ENNReal.mul_ne_top hcard_ne_top hv_ne_top
      have := (ENNReal.toReal_le_toReal hmul_ne_top hWfin).2 h_bound_vol
      simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using this
    have hcard_real : (M.card : ℝ) ≤ (volume W).toReal / v.toReal := by
      rw [le_div_iff₀ hv_real_pos]
      exact htoReal
    exact Nat.le_floor hcard_real
  have hC_nonempty : ∀ y, (C y).Nonempty := by
    intro y
    have hB0ne : (B 0).Nonempty := nonempty_of_measure_ne_zero h0.ne'
    have hByne : (B (h y)).Nonempty := hB0ne.mono (hmono (Fin.zero_le (h y)))
    simpa only [C, Set.vadd_set_nonempty] using hByne
  have h_ind : ∀ t : ℕ, t ≤ m + 1 → ∃ M : Finset (EuclideanSpace ℝ (Fin d)),
      (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      (∀ x ∈ M, m + 1 - t ≤ (h x : ℕ)) ∧
      (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint C ∧
      (∀ y ∈ K, m + 1 - t ≤ (h y : ℕ) →
        ∃ x ∈ M, (h y : ℕ) ≤ (h x : ℕ) ∧ (C x ∩ C y).Nonempty) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · intro y _ hhy
        omega
    | succ t ih =>
      intro htle
      have htle' : t ≤ m + 1 := Nat.le_trans (Nat.le_succ t) htle
      obtain ⟨M0, hM0K, hM0h, hM0disj, hM0dom⟩ := ih htle'
      let j : ℕ := m + 1 - (t + 1)
      let Valid : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun M =>
        (M0 : Set (EuclideanSpace ℝ (Fin d))) ⊆ (M : Set (EuclideanSpace ℝ (Fin d))) ∧
        (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | x ∈ K ∧ j ≤ (h x : ℕ)} ∧
        (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint C
      let P : ℕ → Prop := fun k => ∃ M, Valid M ∧ M.card = k
      have hM0_valid : Valid M0 := by
        refine ⟨subset_rfl, ?_, hM0disj⟩
        intro x hx
        refine ⟨hM0K hx, ?_⟩
        have hxold := hM0h x hx
        dsimp [j]
        omega
      let k := Nat.findGreatest P N
      have hkP : P k := by
        exact Nat.findGreatest_spec (P := P) (m := M0.card) (n := N)
          (hcard_bound M0 hM0K hM0disj) ⟨M0, hM0_valid, rfl⟩
      obtain ⟨M, hMvalid, hMcard⟩ := hkP
      have hmax_card : ∀ M' : Finset (EuclideanSpace ℝ (Fin d)), Valid M' → M'.card ≤ k := by
        intro M' hM'
        by_contra hlt
        push Not at hlt
        have hM'K : (M' : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := fun x hx => (hM'.2.1 hx).1
        have hleN := hcard_bound M' hM'K hM'.2.2
        have hP' : P M'.card := ⟨M', hM', rfl⟩
        exact (Nat.findGreatest_is_greatest (P := P) (n := N) (k := M'.card) hlt hleN) hP'
      have hM_sub_K : (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := fun x hx => (hMvalid.2.1 hx).1
      have hM_threshold : ∀ x ∈ M, j ≤ (h x : ℕ) := fun x hx => (hMvalid.2.1 hx).2
      have hM_disj : (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint C := hMvalid.2.2
      refine ⟨M, hM_sub_K, ?_, hM_disj, ?_⟩
      · intro x hx
        exact hM_threshold x hx
      · intro y hyK hyth
        change j ≤ (h y : ℕ) at hyth
        by_cases hold : m + 1 - t ≤ (h y : ℕ)
        · obtain ⟨x, hxM0, hhyx, hint⟩ := hM0dom y hyK hold
          exact ⟨x, hMvalid.1 hxM0, hhyx, hint⟩
        · have hyj : (h y : ℕ) = j := by dsimp [j] at *; omega
          by_cases hyM : y ∈ M
          · refine ⟨y, hyM, le_rfl, ?_⟩
            rcases hC_nonempty y with ⟨z, hz⟩
            exact ⟨z, hz, hz⟩
          · by_cases hint : ∃ x ∈ M, (C x ∩ C y).Nonempty
            · obtain ⟨x, hxM, hxy⟩ := hint
              refine ⟨x, hxM, ?_, hxy⟩
              have hxj := hM_threshold x hxM
              omega
            · push Not at hint
              have hM'_valid : Valid (insert y M) := by
                refine ⟨?_, ?_, ?_⟩
                · simpa only [Finset.coe_insert] using
                    hMvalid.1.trans (Set.subset_insert y (M : Set (EuclideanSpace ℝ (Fin d))))
                · intro x hx
                  rw [Finset.mem_coe, Finset.mem_insert] at hx
                  rcases hx with rfl | hxM
                  · exact ⟨hyK, by omega⟩
                  · exact hMvalid.2.1 hxM
                · rw [Finset.coe_insert]
                  refine hM_disj.insert_of_notMem (by simpa using hyM) ?_
                  intro x hxM
                  have hxy_empty : C x ∩ C y = ∅ := hint x hxM
                  have hyx_empty : C y ∩ C x = ∅ := by rwa [Set.inter_comm]
                  exact Set.disjoint_iff_inter_eq_empty.2 hyx_empty
              have hcard_ins : (insert y M).card = M.card + 1 :=
                Finset.card_insert_of_notMem (by simpa using hyM)
              have hle := hmax_card (insert y M) hM'_valid
              omega
  obtain ⟨M, hMK, hMth, hMdisj, hMdom⟩ := h_ind (m + 1) le_rfl
  refine ⟨M, hMK, hMdisj, ?_⟩
  have hcover : K ⊆ ⋃ x ∈ M, x +ᵥ (B (h x) - B (h x)) := by
    intro y hyK
    obtain ⟨x, hxM, hhyx, ⟨z, hzCx, hzCy⟩⟩ := hMdom y hyK (by simp)
    change z ∈ x +ᵥ B (h x) at hzCx
    change z ∈ y +ᵥ B (h y) at hzCy
    rw [Set.mem_vadd_set] at hzCx
    obtain ⟨b, hb, rfl⟩ := hzCx
    change x +ᵥ b ∈ y +ᵥ B (h y) at hzCy
    rw [Set.mem_vadd_set] at hzCy
    obtain ⟨b', hb', hxby⟩ := hzCy
    change y + b' = x + b at hxby
    have hb'x : b' ∈ B (h x) := hmono (Fin.le_iff_val_le_val.mpr hhyx) hb'
    have hyv : x +ᵥ (b - b') = y := by
      rw [vadd_eq_add]
      calc
        x + (b - b') = (y + b') - b' := by rw [hxby]; abel
        _ = y := by abel
    refine Set.mem_iUnion₂.2 ⟨x, hxM, ?_⟩
    rw [Set.mem_vadd_set]
    exact ⟨b - b', Set.sub_mem_sub hb hb'x, hyv⟩
  calc
    volume K ≤ volume (⋃ x ∈ M, x +ᵥ (B (h x) - B (h x))) := measure_mono hcover
    _ ≤ ∑ x ∈ M, volume (x +ᵥ (B (h x) - B (h x))) := measure_biUnion_finset_le M _
    _ = ∑ x ∈ M, volume (B (h x) - B (h x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact measure_vadd volume x (B (h x) - B (h x))
    _ ≤ ∑ x ∈ M, (2 * d).choose d * volume (B (h x)) := by
      exact Finset.sum_le_sum fun x _ => volume_sub_self_le_choose_mul_of_convex (hconv (h x))
    _ = (2 * d).choose d * ∑ x ∈ M, volume (B (h x)) := by
      rw [Finset.mul_sum]

end Kallenberg.Internal.ErgodicTheory
