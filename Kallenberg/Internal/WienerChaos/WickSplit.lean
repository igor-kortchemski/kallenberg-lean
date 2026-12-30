/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.WienerChaos.WickOrthogonal

/-! # Auxiliary results: Involutions with a prescribed partner

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. The Wick product
of a tuple is expanded along the partner of its first entry. -/

@[expose] public section

open ProbabilityTheory

universe u w

namespace Kallenberg.Internal.WienerChaos

namespace WickSplit

variable {Ω : Type w} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The contribution of one permutation to the Wick product. -/
private noncomputable def summand (ζ : H → Ω → ℝ) {n : ℕ} (h : Fin n → H) (ω : Ω)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  if p * p = 1 then
    ∏ i : Fin n,
      (if p i = i then ζ (h i) ω
       else if i < p i then -inner ℝ (h i) (h (p i))
       else 1)
  else 0

private theorem wickProduct_eq_sum (ζ : H → Ω → ℝ) {n : ℕ} (h : Fin n → H) (ω : Ω) :
    wickProduct ζ h ω = ∑ p, summand ζ h ω p := by
  unfold wickProduct summand
  rfl

private theorem mul_self_eq_one_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    p * p = 1 ↔ ∀ j, p (p j) = j := by
  simp [Equiv.ext_iff]

/-- A permutation fixing zero contributes the first coordinate times the remaining summand. -/
private theorem summand_fixed (ζ : H → Ω → ℝ) {n : ℕ} (a : H) (h : Fin n → H) (ω : Ω)
    (p : Equiv.Perm (Fin (n + 1))) (q : Equiv.Perm (Fin n)) (h0 : p 0 = 0)
    (hs : ∀ k, p k.succ = (q k).succ) :
    summand ζ (Fin.cons a h : Fin (n + 1) → H) ω p = ζ a ω * summand ζ h ω q := by
  have hiff : p * p = 1 ↔ q * q = 1 := by
    simp [mul_self_eq_one_iff, Fin.forall_fin_succ, h0, hs]
  by_cases hq : q * q = 1
  · simp [summand, hiff, hq, Fin.prod_univ_succ, h0, hs]
  · simp [summand, hiff, hq]

/-- A permutation exchanging zero and `i.succ` contributes minus the corresponding inner product
times the summand of the permutation induced on the remaining indices. -/
private theorem summand_paired (ζ : H → Ω → ℝ) {n : ℕ} (a : H) (h : Fin (n + 1) → H) (ω : Ω)
    (i : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 2))) (s : Equiv.Perm (Fin n))
    (h0 : p 0 = i.succ) (hi : p i.succ = 0)
    (hs : ∀ k, p (i.succAbove k).succ = (i.succAbove (s k)).succ) :
    summand ζ (Fin.cons a h : Fin (n + 2) → H) ω p =
      -inner ℝ a (h i) * summand ζ (h ∘ i.succAbove) ω s := by
  have hiff : p * p = 1 ↔ s * s = 1 := by
    simp [mul_self_eq_one_iff, Fin.forall_fin_succ (n := n + 1), Fin.forall_iff_succAbove i,
      h0, hi, hs]
  by_cases hq : s * s = 1
  · simp [summand, hiff, hq, Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succAbove _ i,
      h0, hi, hs, (Fin.succ_ne_zero i).symm, Fin.succAbove_lt_succAbove_iff]
  · simp [summand, hiff, hq]

/-- The Wick product of a tuple with a new first entry: either the new entry is unpaired, or it is
paired with one of the remaining entries. -/
theorem cons (ζ : H → Ω → ℝ) {n : ℕ} (a : H) (h : Fin (n + 1) → H) (ω : Ω) :
    wickProduct ζ (Fin.cons a h) ω =
      ζ a ω * wickProduct ζ h ω -
        ∑ i : Fin (n + 1), inner ℝ a (h i) * wickProduct ζ (h ∘ i.succAbove) ω := by
  obtain ⟨D, hD⟩ := WickOrthogonal.split (n + 1)
  obtain ⟨E, hE⟩ := WickOrthogonal.split n
  simp only [wickProduct_eq_sum]
  rw [← Equiv.sum_comp D.symm, Fintype.sum_prod_type, Fin.sum_univ_succ, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => summand_fixed ζ a h ω _ q (hD 0 q).1 fun k => ?_
    simpa using (hD 0 q).2 k
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (E.symm.trans (Equiv.inv (Equiv.Perm (Fin (n + 1))))),
      Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [← neg_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hq0 : (E.symm (i, r⁻¹))⁻¹ i = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (hE i r⁻¹).1.symm
      have hqs (k : Fin n) : (E.symm (i, r⁻¹))⁻¹ (i.succAbove k) = (r k).succ := by
        rw [Equiv.Perm.inv_eq_iff_eq, (hE i r⁻¹).2]
        exact congrArg i.succAbove (r.symm_apply_apply k).symm
      refine summand_paired ζ a h ω i _ r (hD i.succ _).1 ?_ fun k => ?_
      · refine ((hD i.succ _).2 i).trans ?_
        exact (congrArg i.succ.succAbove hq0).trans (Fin.succ_succAbove_zero i)
      · refine ((hD i.succ _).2 (i.succAbove k)).trans ?_
        exact (congrArg i.succ.succAbove (hqs k)).trans (Fin.succ_succAbove_succ i (r k))
    · intro j _ hji
      refine Finset.sum_eq_zero fun r _ => ite_eq_right fun hp => hji ?_
      -- An involution sending zero to `i.succ` sends `i.succ` to zero, which forces `j = i`.
      have h1 := (mul_self_eq_one_iff _).1 hp 0
      rw [(hD i.succ _).1, (hD i.succ _).2] at h1
      have h2 : (E.symm (j, r))⁻¹ i = 0 :=
        Fin.succAbove_right_injective (h1.trans (Fin.succ_succAbove_zero i).symm)
      rw [Equiv.Perm.inv_eq_iff_eq, (hE j r).1] at h2
      exact h2.symm
    · simp

end WickSplit

end Kallenberg.Internal.WienerChaos
