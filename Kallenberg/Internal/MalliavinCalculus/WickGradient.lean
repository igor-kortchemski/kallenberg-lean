/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.WienerChaos.WickMean
public import Kallenberg.Internal.WienerChaos.WickOrthogonal
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! # Auxiliary results: Deleting one slot in a Wick product

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. The
Malliavin derivative of a Wick product is obtained by deleting one slot at a time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

namespace WickGradient

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The contribution of one permutation to the Wick polynomial, with a formal variable in each
slot. -/
private noncomputable def summand {n : ℕ} (a : Fin n → H) (x : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  if p * p = 1 then
    ∏ i : Fin n, (if p i = i then x i else if i < p i then -inner ℝ (a i) (a (p i)) else 1)
  else 0

/-- The Wick polynomial of a tuple, with a formal variable in each slot. -/
private noncomputable def poly {n : ℕ} (a : Fin n → H) (x : Fin n → ℝ) : ℝ :=
  ∑ p : Equiv.Perm (Fin n), summand a x p

private lemma wickProduct_eq_poly (ζ : H → Ω → ℝ) {n : ℕ} (a : Fin n → H) (ω : Ω) :
    wickProduct ζ a ω = poly a (fun i ↦ ζ (a i) ω) := by
  unfold wickProduct poly summand
  rfl

private lemma contDiff_poly {n : ℕ} (a : Fin n → H) : ContDiff ℝ 1 (poly a) := by
  unfold poly summand
  refine ContDiff.sum fun p _ ↦ ?_
  split_ifs with hp
  · refine contDiff_prod fun i _ ↦ ?_
    split_ifs
    · exact contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i
    · exact contDiff_const
    · exact contDiff_const
  · exact contDiff_const

/-- Permutations of `Fin (n + 1)` decompose according to the image of a given index `i`. -/
private lemma exists_equiv_perm {n : ℕ} (i : Fin (n + 1)) :
    ∃ E : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)),
      ∀ k q, E (k, q) i = k ∧ ∀ j : Fin n, E (k, q) (i.succAbove j) = k.succAbove (q j) := by
  obtain ⟨D, hD⟩ := Kallenberg.Internal.WienerChaos.WickOrthogonal.split n
  have h0 : (D.symm (i, 1))⁻¹ i = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (hD i 1).1.symm
  have hs (j : Fin n) : (D.symm (i, 1))⁻¹ (i.succAbove j) = j.succ := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact ((hD i 1).2 j).symm
  refine ⟨D.symm.trans (Equiv.mulRight (D.symm (i, 1))⁻¹), fun k q ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply, h0]
    exact (hD k q).1
  · simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply, hs]
    exact (hD k q).2 j

/-- A permutation fixing `i` contributes the variable of slot `i` times the remaining summand. -/
private lemma summand_update_fixed {n : ℕ} (a : Fin (n + 1) → H) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : ℝ) (p : Equiv.Perm (Fin (n + 1))) (q : Equiv.Perm (Fin n))
    (hi : p i = i) (hs : ∀ j, p (i.succAbove j) = i.succAbove (q j)) :
    summand a (Function.update x i t) p =
      t * summand (a ∘ i.succAbove) (fun j ↦ x (i.succAbove j)) q := by
  have hiff : p * p = 1 ↔ q * q = 1 := by
    simp [Equiv.ext_iff, Fin.forall_iff_succAbove i, hi, hs]
  by_cases hq : q * q = 1
  · simp [summand, hiff, hq, Fin.prod_univ_succAbove _ i, hi, hs, Fin.succAbove_ne,
      Fin.succAbove_lt_succAbove_iff]
  · simp [summand, hiff, hq]

/-- The summand of a permutation moving `i` does not depend on the variable of slot `i`. -/
private lemma summand_update_moved {n : ℕ} (a : Fin n → H) (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (p : Equiv.Perm (Fin n)) (hi : p i ≠ i) :
    summand a (Function.update x i t) p = summand a x p := by
  unfold summand
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun j _ ↦ ?_) rfl
  by_cases hj : p j = j
  · have hji : j ≠ i := by
      rintro rfl
      exact hi hj
    simp [hj, Function.update_of_ne hji]
  · simp [hj]

private lemma hasDerivAt_poly_update {n : ℕ} (a : Fin (n + 1) → H) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (s : ℝ) :
    HasDerivAt (fun t ↦ poly a (Function.update x i t))
      (poly (a ∘ i.succAbove) (fun j ↦ x (i.succAbove j))) s := by
  obtain ⟨E, hE⟩ := exists_equiv_perm i
  have hterm (k : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t ↦ summand a (Function.update x i t) (E (k, q)))
        (if k = i then summand (a ∘ i.succAbove) (fun j ↦ x (i.succAbove j)) q else 0) s := by
    by_cases hk : k = i
    · subst hk
      simp only [ite_true,summand_update_fixed a x k _ _ q (hE k q).1 (hE k q).2]
      simpa using (hasDerivAt_id s).mul_const
        (summand (a ∘ k.succAbove) (fun j ↦ x (k.succAbove j)) q)
    · have hmove : E (k, q) i ≠ i := by
        rw [(hE k q).1]
        exact hk
      simp only [hk, ite_false,summand_update_moved a x i _ _ hmove]
      exact hasDerivAt_const s _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ hterm k q
  convert hsum using 1
  · funext t
    rw [poly, ← Equiv.sum_comp E, Fintype.sum_prod_type]
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp [poly]

/-- Deleting slot `i` is the partial derivative of the Wick polynomial. -/
private lemma partialDeriv_poly {n : ℕ} (a : Fin (n + 1) → H) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    partialDeriv i (poly a) x = poly (a ∘ i.succAbove) (fun j ↦ x (i.succAbove j)) := by
  have hf : HasFDerivAt (poly a) (fderiv ℝ (poly a) x) x :=
    (contDiff_poly a).differentiable_one.differentiableAt.hasFDerivAt
  have hline := hf.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i (x i))
    (Function.update_eq_self i x).symm
  exact hline.unique (hasDerivAt_poly_update a x i (x i))

/-- The Malliavin derivative of a nonempty Wick product is the sum over the slots of the Wick
product with that slot deleted, times the vector of the slot. -/
theorem gradient (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin (n + 1) → H) :
    HasMalliavinDerivative ζ P 2 (wickProduct ζ a)
      (fun ω ↦ ∑ i, wickProduct ζ (a ∘ i.succAbove) ω • a i) := by
  have hv : wickProduct ζ a = fun ω ↦ poly a (fun i ↦ ζ (a i) ω) :=
    funext (wickProduct_eq_poly ζ a)
  have hd (i : Fin (n + 1)) : wickProduct ζ (a ∘ i.succAbove) =
      fun ω ↦ partialDeriv i (poly a) (fun j ↦ ζ (a j) ω) := by
    funext ω
    rw [partialDeriv_poly, wickProduct_eq_poly]
    rfl
  have hmem := Kallenberg.Internal.WienerChaos.WickMean.moments hζ a (p := 2) (by norm_num)
  have hmem' (i : Fin (n + 1)) :=
    Kallenberg.Internal.WienerChaos.WickMean.moments hζ (a ∘ i.succAbove) (p := 2) (by norm_num)
  simp only [hd] at hmem' ⊢
  rw [hv] at hmem ⊢
  exact CylinderCutoff.graph hζ (by norm_num) (by norm_num) a (poly a) (contDiff_poly a) hmem hmem'

end WickGradient

end Kallenberg.Internal.MalliavinCalculus
