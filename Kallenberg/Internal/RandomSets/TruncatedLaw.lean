/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.PoissonUnions
public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.RandomSets.LimitLaw

import Kallenberg.Internal.PotentialTheory.UnionDifferences
import Kallenberg.Internal.RandomSets.ClassRefinement

/-! # Auxiliary results: Finite measures from truncated alternating functions

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`.

An alternating function `c` on a class of compact sets, continuous along decreasing compact sets, is
truncated by a set `A` of the class: `B ↦ c A + c B - c (A ∪ B)` is again alternating, and is
bounded by `c A`. It is the function of the hitting masses of a finite measure on the space of
closed sets. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal

namespace Kallenberg.Internal.RandomSets.TruncatedLaw

/-- An alternating function is non-decreasing on its class. -/
private lemma monotoneOn_of_isAlternatingOn {S : Type*} {R : Set (Set S)} {f : Set S → ℝ} (hf : IsAlternatingOn f R) : MonotoneOn f R := by
  intro B hB V hV hBV
  simpa [unionDifference, Set.union_eq_right.2 hBV] using hf [V] (List.cons_ne_nil V []) (by simpa using hV) B hB

/-- The iterated differences of `W ↦ c (A ∪ W)` at `B` are those of `c` at `A ∪ B`. -/
private lemma unionDifference_union_left {S : Type*} (c : Set S → ℝ) (A : Set S) (l : List (Set S)) (B : Set S) :
    unionDifference (fun W ↦ c (A ∪ W)) l B = unionDifference c l (A ∪ B) := by
  induction l generalizing B with
  | nil => rfl
  | cons V l ih => simp only [unionDifference, ih, Set.union_assoc]

/-- The truncation `B ↦ c A + c B - c (A ∪ B)` of an alternating function `c` by a set `A` of the
class is alternating. -/
private lemma isAlternatingOn_truncation {S : Type*} {R : Set (Set S)} {c : Set S → ℝ} (hc : IsAlternatingOn c R) {A : Set S} (ha : A ∈ R) :
    IsAlternatingOn (fun B ↦ c A + c B - c (A ∪ B)) R := by
  intro l hl hlR B hB
  have hfun : (fun B ↦ c A + c B - c (A ∪ B)) = fun B ↦ c A + (c B + (-1) * c (A ∪ B)) := by
    ext B
    ring
  have hdiff : unionDifference (fun B ↦ c A + c B - c (A ∪ B)) l B = -unionDifference c (A :: l) B := by
    rw [hfun, Internal.PotentialTheory.unionDifference_add (fun _ ↦ c A), Internal.PotentialTheory.unionDifference_const_of_ne_nil _ l hl,
      Internal.PotentialTheory.unionDifference_add c, Internal.PotentialTheory.unionDifference_const_mul (-1) (fun W ↦ c (A ∪ W)), unionDifference_union_left,
      Set.union_comm A B]
    simp only [unionDifference]
    ring
  have h := hc (A :: l) (List.cons_ne_nil A l) (List.forall_mem_cons.2 ⟨ha, hlR⟩) B hB
  rw [List.length_cons, pow_succ] at h
  rw [hdiff]
  linarith

/-- Let `R` be a separating class of compact sets, closed under finite unions, and let `c` be
alternating on `R`, with `c ∅ = 0` and continuous from above on `R`. For every `A` in `R` there is a
finite measure on the space of closed sets, of total mass `c A`, which gives the mass
`c A + c B - c (A ∪ B)` to the set of the closed sets that hit `B`, for every `B` in `R`. -/
theorem localLaw {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {R : Set (Set S)} (hs : IsSeparatingClass R)
    (hk : ∀ B ∈ R, IsCompact B) (hu : ∀ B ∈ R, ∀ V ∈ R, B ∪ V ∈ R) {c : Set S → ℝ} (hc : IsAlternatingOn c R) (hz : c ∅ = 0)
    (hr : ∀ B ∈ R, ∀ r : ℝ, c B < r → ∃ V ∈ R, B ⊆ interior V ∧ c V < r) {A : Set S} (ha : A ∈ R) :
    ∃ μ : Measure (FellCloseds S), IsFiniteMeasure μ ∧ μ.real Set.univ = c A ∧ ∀ B ∈ R, μ.real (FellCloseds.hit B) = c A + c B - c (A ∪ B) := by
  have he : ∅ ∈ R := ClassRefinement.empty_mem hs
  have hcm : MonotoneOn c R := monotoneOn_of_isAlternatingOn hc
  have hcA : 0 ≤ c A := hz ▸ hcm he ha (Set.empty_subset A)
  set q : Set S → ℝ := fun B ↦ c A + c B - c (A ∪ B) with hq
  have hqa : IsAlternatingOn q R := isAlternatingOn_truncation hc ha
  have hqm : MonotoneOn q R := monotoneOn_of_isAlternatingOn hqa
  have hq0 : q ∅ = 0 := by simp [hq, hz]
  have hqnonneg : ∀ B ∈ R, 0 ≤ q B := fun B hB ↦ hq0 ▸ hqm he hB (Set.empty_subset B)
  have hqle : ∀ B ∈ R, q B ≤ c A := by
    intro B hB
    have h := hcm hB (hu A ha B hB) Set.subset_union_right
    simp only [hq]
    linarith
  rcases hcA.eq_or_lt with h0 | hpos
  · refine ⟨0, inferInstance, by simp [← h0], fun B hB ↦ ?_⟩
    rw [measureReal_zero_apply]
    exact le_antisymm (hqnonneg B hB) ((hqle B hB).trans h0.ge)
  have hpa : IsAlternatingOn (fun B ↦ (c A)⁻¹ * q B) R := by
    intro l hl hlR B hB
    rw [Internal.PotentialTheory.unionDifference_const_mul, mul_left_comm]
    exact mul_nonneg (inv_nonneg.2 hcA) (hqa l hl hlR B hB)
  have hpm : MonotoneOn (fun B ↦ (c A)⁻¹ * q B) R := monotoneOn_of_isAlternatingOn hpa
  obtain ⟨μ, hμ, hK, -⟩ := exists_hittingFunction_eq_outerCapacity_and_eq_innerCapacity hs hu hpa (by simp [hq0])
    fun B hB ↦ (inv_mul_le_one₀ hpos).2 (hqle B hB)
  have hout : ∀ B ∈ R, outerCapacity R (fun B ↦ (c A)⁻¹ * q B) B = (c A)⁻¹ * q B := by
    intro B hB
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
    · obtain ⟨V, hV, hBV, -⟩ := hr B hB (c B + 1) (lt_add_one _)
      exact ⟨_, V, ⟨hV, hBV⟩, rfl⟩
    · rintro _ ⟨V, ⟨hV, hBV⟩, rfl⟩
      exact hpm hB hV (hBV.trans interior_subset)
    · intro w hw
      obtain ⟨V, hV, hBV, hcV⟩ := hr B hB (c B + c A * (w - (c A)⁻¹ * q B)) (lt_add_of_pos_right _ (mul_pos hpos (sub_pos.2 hw)))
      refine ⟨_, ⟨V, ⟨hV, hBV⟩, rfl⟩, (inv_mul_lt_iff₀ hpos).2 ?_⟩
      have hmono := hcm (hu A ha B hB) (hu A ha V hV) (Set.union_subset_union_right A (hBV.trans interior_subset))
      rw [mul_sub, mul_inv_cancel_left₀ hpos.ne'] at hcV
      simp only [hq] at hcV ⊢
      linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = c A := ⟨⟨c A, hcA⟩, rfl⟩
  refine ⟨m • μ, inferInstance, ?_, fun B hB ↦ ?_⟩
  · rw [measureReal_nnreal_smul_apply, probReal_univ, mul_one, hm]
  · have hB' : μ.real (FellCloseds.hit B) = (c A)⁻¹ * q B := (hK B (hk B hB)).trans (hout B hB)
    rw [measureReal_nnreal_smul_apply, hB', hm]
    exact mul_inv_cancel_left₀ hpos.ne' _

end Kallenberg.Internal.RandomSets.TruncatedLaw
