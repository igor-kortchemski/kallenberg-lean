/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.WienerChaos.WickMean
public import Kallenberg.Internal.WienerChaos.WickSplit
public import Kallenberg.Internal.WienerChaos.WickOrthogonal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Cross-pairing formula by order induction

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. The integral of a
product of two Wick products vanishes when the orders differ, and is the sum over all cross-pairings
when the orders agree. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u w

namespace Kallenberg.Internal.WienerChaos

namespace WickMoments

variable {Ω : Type w} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The product of two Wick products is integrable. -/
theorem integrable_mul (hζ : IsIsonormal ζ P) {m n : ℕ} (h : Fin m → H) (k : Fin n → H) :
    Integrable (fun ω ↦ wickProduct ζ h ω * wickProduct ζ k ω) P :=
  (WickMean.moments hζ h (p := 2) (by norm_num)).integrable_mul
    (WickMean.moments hζ k (p := 2) (by norm_num))

/-- A Wick product of order zero is one. -/
private theorem wickProduct_of_zero (ζ : H → Ω → ℝ) (h : Fin 0 → H) (ω : Ω) :
    wickProduct ζ h ω = 1 := by
  rw [Subsingleton.elim h Fin.elim0, wickProduct_empty]

/-- Integral of a weighted sum of products of Wick products. -/
private theorem integral_sum (hζ : IsIsonormal ζ P) {r m n : ℕ} (c : Fin r → ℝ)
    (h : Fin r → Fin m → H) (k : Fin r → Fin n → H) :
    ∫ ω, ∑ i, c i * (wickProduct ζ (h i) ω * wickProduct ζ (k i) ω) ∂P =
      ∑ i, c i * ∫ ω, wickProduct ζ (h i) ω * wickProduct ζ (k i) ω ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_mul hζ (h i) (k i)).const_mul (c i)]
  simp only [integral_const_mul]

/-- Moving a single vector from the left tuple to the right tuple. -/
private theorem exchange_zero (hζ : IsIsonormal ζ P) {n : ℕ} (a : H) (u : Fin 0 → H)
    (k : Fin (n + 1) → H) :
    ∫ ω, wickProduct ζ (Fin.cons a u : Fin 1 → H) ω * wickProduct ζ k ω ∂P =
      (∫ ω, wickProduct ζ u ω * wickProduct ζ (Fin.cons a k : Fin (n + 2) → H) ω ∂P) +
        ∑ j, inner ℝ a (k j) * ∫ ω, wickProduct ζ u ω * wickProduct ζ (k ∘ j.succAbove) ω ∂P := by
  rw [← integral_sum hζ (fun j ↦ inner ℝ a (k j)) (fun _ ↦ u) (fun j ↦ k ∘ j.succAbove),
    ← integral_add (integrable_mul hζ _ _)
      (integrable_finsetSum _ fun j _ ↦ (integrable_mul hζ _ _).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [wickProduct_singleton, Fin.cons_zero, wickProduct_of_zero, one_mul,
    WickSplit.cons ζ a k ω]
  ring

/-- Moving the first vector of the left tuple to the right tuple. -/
private theorem exchange_succ (hζ : IsIsonormal ζ P) {m n : ℕ} (a : H) (u : Fin (m + 1) → H)
    (k : Fin (n + 1) → H) :
    ∫ ω, wickProduct ζ (Fin.cons a u : Fin (m + 2) → H) ω * wickProduct ζ k ω ∂P =
      (∫ ω, wickProduct ζ u ω * wickProduct ζ (Fin.cons a k : Fin (n + 2) → H) ω ∂P) +
        ∑ j, inner ℝ a (k j) * ∫ ω, wickProduct ζ u ω * wickProduct ζ (k ∘ j.succAbove) ω ∂P -
        ∑ i, inner ℝ a (u i) *
          ∫ ω, wickProduct ζ (u ∘ i.succAbove) ω * wickProduct ζ k ω ∂P := by
  have hj : Integrable (fun ω ↦ ∑ j, inner ℝ a (k j) *
      (wickProduct ζ u ω * wickProduct ζ (k ∘ j.succAbove) ω)) P :=
    integrable_finsetSum _ fun j _ ↦ (integrable_mul hζ _ _).const_mul _
  have hi : Integrable (fun ω ↦ ∑ i, inner ℝ a (u i) *
      (wickProduct ζ (u ∘ i.succAbove) ω * wickProduct ζ k ω)) P :=
    integrable_finsetSum _ fun i _ ↦ (integrable_mul hζ _ _).const_mul _
  have hadd : Integrable (fun ω ↦ wickProduct ζ u ω *
      wickProduct ζ (Fin.cons a k : Fin (n + 2) → H) ω + ∑ j, inner ℝ a (k j) *
        (wickProduct ζ u ω * wickProduct ζ (k ∘ j.succAbove) ω)) P :=
    (integrable_mul hζ _ _).add hj
  rw [← integral_sum hζ (fun j ↦ inner ℝ a (k j)) (fun _ ↦ u) (fun j ↦ k ∘ j.succAbove),
    ← integral_sum hζ (fun i ↦ inner ℝ a (u i)) (fun i ↦ u ∘ i.succAbove) (fun _ ↦ k),
    ← integral_add (integrable_mul hζ _ _) hj, ← integral_sub hadd hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ∑ j, inner ℝ a (k j) * (wickProduct ζ u ω * wickProduct ζ (k ∘ j.succAbove) ω) =
      wickProduct ζ u ω * ∑ j, inner ℝ a (k j) * wickProduct ζ (k ∘ j.succAbove) ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, inner ℝ a (u i) * (wickProduct ζ (u ∘ i.succAbove) ω * wickProduct ζ k ω) =
      (∑ i, inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω) * wickProduct ζ k ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [h1, h2, WickSplit.cons ζ a k ω, WickSplit.cons ζ a u ω]
  ring

/-- Two Wick products are orthogonal when the left one has strictly smaller order. -/
private theorem off_of_lt (hζ : IsIsonormal ζ P) (m : ℕ) :
    ∀ (n : ℕ), m < n → ∀ (h : Fin m → H) (k : Fin n → H),
      ∫ ω, wickProduct ζ h ω * wickProduct ζ k ω ∂P = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hmn h k
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    match m, ih, hmn, h with
    | 0, _, _, h =>
      simpa only [wickProduct_of_zero, one_mul] using WickMean.centered hζ k
    | 1, ih, hmn, h =>
      rw [← Fin.cons_self_tail h, exchange_zero hζ, ih 0 (by omega) _ (by omega), zero_add]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ih 0 (by omega) _ (by omega), mul_zero]
    | m + 2, ih, hmn, h =>
      rw [← Fin.cons_self_tail h, exchange_succ hζ, ih (m + 1) (by omega) _ (by omega), zero_add,
        Finset.sum_eq_zero fun j _ ↦ by rw [ih (m + 1) (by omega) _ (by omega), mul_zero],
        Finset.sum_eq_zero fun i _ ↦ by rw [ih m (by omega) _ (by omega), mul_zero], sub_zero]

/-- Wick products of different orders are orthogonal. -/
theorem integral_mul_eq_zero_of_order_ne (hζ : IsIsonormal ζ P) {m n : ℕ} (h : Fin m → H) (k : Fin n → H)
    (hne : m ≠ n) :
    (∫ ω, wickProduct ζ h ω * wickProduct ζ k ω ∂P) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact off_of_lt hζ m n hlt h k
  · simpa only [mul_comm] using off_of_lt hζ n m hlt k h

/-- Expansion of the sum over cross-pairings according to the partner of the first vector. -/
private theorem sum_perm_succ {n : ℕ} (h k : Fin (n + 1) → H) :
    ∑ p : Equiv.Perm (Fin (n + 1)), ∏ i, inner ℝ (h i) (k (p i)) =
      ∑ j, inner ℝ (h 0) (k j) *
        ∑ q : Equiv.Perm (Fin n), ∏ i, inner ℝ (Fin.tail h i) ((k ∘ j.succAbove) (q i)) := by
  obtain ⟨D, hD⟩ := WickOrthogonal.split n
  rw [← Equiv.sum_comp D.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Fin.prod_univ_succ, (hD j q).1, (hD j q).2, Fin.tail, Function.comp_apply]

/-- The integral of the product of two Wick products of the same order is the sum over all
cross-pairings of the products of inner products. -/
theorem integral_mul_eq_sum_perm (hζ : IsIsonormal ζ P) {n : ℕ} (h k : Fin n → H) :
    (∫ ω, wickProduct ζ h ω * wickProduct ζ k ω ∂P) =
      ∑ p : Equiv.Perm (Fin n), ∏ i, inner ℝ (h i) (k (p i)) := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  induction n with
  | zero => simp [wickProduct_of_zero]
  | succ n ih =>
    have key : ∫ ω, wickProduct ζ h ω * wickProduct ζ k ω ∂P =
        ∑ j, inner ℝ (h 0) (k j) *
          ∫ ω, wickProduct ζ (Fin.tail h) ω * wickProduct ζ (k ∘ j.succAbove) ω ∂P := by
      conv_lhs => rw [← Fin.cons_self_tail h]
      cases n with
      | zero => rw [exchange_zero hζ, integral_mul_eq_zero_of_order_ne hζ _ _ (by omega), zero_add]
      | succ n =>
        have hlast : ∑ i, inner ℝ (h 0) (Fin.tail h i) *
            ∫ ω, wickProduct ζ (Fin.tail h ∘ i.succAbove) ω * wickProduct ζ k ω ∂P = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [integral_mul_eq_zero_of_order_ne hζ _ _ (by omega), mul_zero]
        rw [exchange_succ hζ, integral_mul_eq_zero_of_order_ne hζ _ _ (by omega), zero_add,
          hlast, sub_zero]
    rw [key, sum_perm_succ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ih]

end WickMoments

end Kallenberg.Internal.WienerChaos
