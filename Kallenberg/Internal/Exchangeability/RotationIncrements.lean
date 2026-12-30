/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess

/-! # Increments over disjoint intervals of equal length

Elementary properties of `IsDisjointEqualLength` on `ℝ≥0`, and the independence of the increments of
a process with independent increments over such intervals, which need not be numbered in the order
of time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kallenberg.Internal.Exchangeability

section HalfLine

variable {n : ℕ} {s t : Fin n → ℝ≥0} {h : ℝ}

/-- The right end of an interval of a family of intervals of length `h` in `ℝ≥0`. -/
theorem eq_add_toNNReal_of_isDisjointEqualLength (hst : IsDisjointEqualLength s t h) (i : Fin n) : t i = s i + h.toNNReal := by
  have h1 := hst.dist_eq i
  have h2 : (s i : ℝ) ≤ t i := hst.le i
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)] at h1
  have h3 : 0 ≤ h := h1 ▸ sub_nonneg.2 h2
  rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal h h3]
  linarith

/-- Of two disjoint intervals of equal length in `ℝ≥0`, the one with the smaller left end lies
before the other. -/
theorem right_le_left_of_isDisjointEqualLength (hst : IsDisjointEqualLength s t h) {i j : Fin n} (hij : i ≠ j) (hs : s i ≤ s j) :
    t i ≤ s j := by
  by_contra hlt
  rw [not_le] at hlt
  have hle : t i ≤ t j := by
    rw [eq_add_toNNReal_of_isDisjointEqualLength hst i, eq_add_toNNReal_of_isDisjointEqualLength hst j]
    gcongr
  exact Set.disjoint_left.1 (hst.pairwise_disjoint hij) ⟨hs.trans_lt hlt, le_rfl⟩ ⟨hlt, hle⟩

/-- For a process with independent increments, the increments over finitely many disjoint intervals
of equal length are independent, for every numbering of the intervals. -/
theorem iIndepFun_increments_of_isDisjointEqualLength {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : HasIndepIncrements X P) (hst : IsDisjointEqualLength s t h) :
    iIndepFun (fun (i : Fin n) ω ↦ X (t i) ω - X (s i) ω) P := by
  let σ := Tuple.sort s
  have hσ : Monotone (s ∘ σ) := Tuple.monotone_sort s
  let T : ℝ≥0 := ∑ i, t i
  have hT (i : Fin n) : t i ≤ T := Finset.single_le_sum (f := t) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  let τ : ℕ → ℝ≥0 := fun k ↦ if hk : k / 2 < n then (if k % 2 = 0 then s (σ ⟨k / 2, hk⟩) else t (σ ⟨k / 2, hk⟩)) else T
  have hτ0 (i : Fin n) : τ (2 * i) = s (σ i) := by
    have h1 : 2 * (i : ℕ) / 2 = i := by omega
    have h2 : 2 * (i : ℕ) % 2 = 0 := by omega
    simp [τ, h1]
  have hτ1 (i : Fin n) : τ (2 * i + 1) = t (σ i) := by
    have h1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
    have h2 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
    simp [τ, h1, h2]
  have hτT (k : ℕ) (hk : ¬ k / 2 < n) : τ k = T := by simp only [τ, dite_eq_right hk]
  have hτ : Monotone τ := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · by_cases hi : i < n
      · rw [hτ0 ⟨i, hi⟩, hτ1 ⟨i, hi⟩]
        exact hst.le _
      · rw [hτT _ (by omega), hτT _ (by omega)]
    · by_cases hi : i < n
      · rw [hτ1 ⟨i, hi⟩]
        by_cases hi' : i + 1 < n
        · have h1 : 2 * i + 1 + 1 = 2 * ((⟨i + 1, hi'⟩ : Fin n) : ℕ) := by simp; ring
          rw [h1, hτ0 ⟨i + 1, hi'⟩]
          refine right_le_left_of_isDisjointEqualLength hst (fun h2 ↦ ?_) (hσ (Fin.mk_le_mk.2 (Nat.le_succ i)))
          have h3 := σ.injective h2
          simp at h3
        · rw [hτT _ (by omega)]
          exact hT _
      · rw [hτT _ (by omega), hτT _ (by omega)]
  have h1 := (hX.nat hτ).precomp (g := fun i : Fin n ↦ 2 * ((σ.symm i : Fin n) : ℕ)) fun i j hij ↦ by
    have h2 : ((σ.symm i : Fin n) : ℕ) = σ.symm j := by simpa using hij
    exact σ.symm.injective (Fin.ext h2)
  have h2 : (fun (i : Fin n) ω ↦ X (t i) ω - X (s i) ω) =
      fun (i : Fin n) ω ↦ X (τ (2 * ((σ.symm i : Fin n) : ℕ) + 1)) ω - X (τ (2 * ((σ.symm i : Fin n) : ℕ))) ω := by
    funext i ω
    rw [hτ0, hτ1, Equiv.apply_symm_apply]
  rw [h2]
  exact h1

end HalfLine

end Kallenberg.Internal.Exchangeability
