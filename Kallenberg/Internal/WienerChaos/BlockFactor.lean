/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.WickExtension
public import Kallenberg.Internal.WienerChaos.WickSplit
import all Kallenberg.Internal.WienerChaos.HermitePowers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! # Auxiliary results: Wick factorization by label counts

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

universe u w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

namespace BlockFactor

variable {Ω : Type w} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The number of occurrences of a label in a finite word. -/
private noncomputable def labelCount {m r : ℕ} (b : Fin r → Fin m) (j : Fin m) : ℕ :=
  ∑ i, if b i = j then 1 else 0

private lemma labelCount_cons {m r : ℕ} (a : Fin m) (b : Fin r → Fin m) (j : Fin m) :
    labelCount (Fin.cons a b) j = (if a = j then 1 else 0) + labelCount b j := by
  classical
  unfold labelCount
  rw [Fin.sum_univ_succ]
  rfl

private lemma labelCount_singleton {m : ℕ} (b : Fin 1 → Fin m) (j : Fin m) :
    labelCount b j = if b 0 = j then 1 else 0 := by
  classical
  unfold labelCount
  rw [Fin.sum_univ_one]

private lemma labelCount_eq_indicator_add_delete {m r : ℕ} (b : Fin (r + 1) → Fin m)
    (i : Fin (r + 1)) (j : Fin m) :
    labelCount b j = (if b i = j then 1 else 0) + labelCount (b ∘ i.succAbove) j := by
  classical
  unfold labelCount
  rw [Fin.sum_univ_succAbove]
  rfl

private noncomputable def constantWick (ζ : H → Ω → ℝ) (a : H) (d : ℕ) (ω : Ω) : ℝ :=
  wickProduct ζ (fun _ : Fin d ↦ a) ω

private lemma constantWick_zero (ζ : H → Ω → ℝ) (a : H) (ω : Ω) :
    constantWick ζ a 0 ω = 1 := by
  unfold constantWick
  rw [show (fun _ : Fin 0 ↦ a) = (Fin.elim0 : Fin 0 → H) from Subsingleton.elim _ _,
    wickProduct_empty]

private lemma constantWick_one (ζ : H → Ω → ℝ) (a : H) (ω : Ω) :
    constantWick ζ a 1 ω = ζ a ω := by
  unfold constantWick
  exact wickProduct_singleton ζ (fun _ : Fin 1 ↦ a) ω

private noncomputable def offProduct (ζ : H → Ω → ℝ) {m r : ℕ} (h : Fin m → H)
    (b : Fin r → Fin m) (a : Fin m) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.univ.erase a, constantWick ζ (h j) (labelCount b j) ω

private noncomputable def wordProduct (ζ : H → Ω → ℝ) {m r : ℕ} (h : Fin m → H)
    (b : Fin r → Fin m) (ω : Ω) : ℝ :=
  ∏ j, constantWick ζ (h j) (labelCount b j) ω

private lemma wordProduct_eq (ζ : H → Ω → ℝ) {m r : ℕ} (h : Fin m → H)
    (b : Fin r → Fin m) (a : Fin m) (ω : Ω) :
    wordProduct ζ h b ω =
      constantWick ζ (h a) (labelCount b a) ω * offProduct ζ h b a ω := by
  classical
  exact (Finset.mul_prod_erase Finset.univ
    (fun j ↦ constantWick ζ (h j) (labelCount b j) ω) (Finset.mem_univ a)).symm

private lemma wordProduct_cons (ζ : H → Ω → ℝ) {m r : ℕ} (h : Fin m → H)
    (a : Fin m) (b : Fin r → Fin m) (ω : Ω) :
    wordProduct ζ h (Fin.cons a b) ω =
      constantWick ζ (h a) (labelCount b a + 1) ω * offProduct ζ h b a ω := by
  classical
  rw [wordProduct_eq ζ h (Fin.cons a b) a ω]
  congr 1
  · simp [labelCount_cons, Nat.add_comm]
  · unfold offProduct
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := Finset.ne_of_mem_erase hj
    simp [labelCount_cons, Ne.symm hja]

private lemma wordProduct_delete_of_eq (ζ : H → Ω → ℝ) {m r : ℕ} (h : Fin m → H)
    (b : Fin (r + 1) → Fin m) (i : Fin (r + 1)) (a : Fin m) (hi : b i = a) (ω : Ω) :
    wordProduct ζ h (b ∘ i.succAbove) ω =
      constantWick ζ (h a) (labelCount b a - 1) ω * offProduct ζ h b a ω := by
  classical
  have hca := labelCount_eq_indicator_add_delete b i a
  simp only [hi, ↓reduceIte] at hca
  have hda : labelCount (b ∘ i.succAbove) a = labelCount b a - 1 := by omega
  rw [wordProduct_eq ζ h (b ∘ i.succAbove) a ω, hda]
  congr 1
  unfold offProduct
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hja : j ≠ a := Finset.ne_of_mem_erase hj
  have hbj : b i ≠ j := by simpa [hi] using Ne.symm hja
  have hcj := labelCount_eq_indicator_add_delete b i j
  simp only [hbj, ↓reduceIte, zero_add] at hcj
  rw [← hcj]

private theorem wickProduct_comp (ζ : H → Ω → ℝ) {m : ℕ} (h : Fin m → H)
    (hh : Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0)) {r : ℕ} (b : Fin r → Fin m)
    (ω : Ω) : wickProduct ζ (h ∘ b) ω = wordProduct ζ h b ω := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
        rw [show h ∘ b = (Fin.elim0 : Fin 0 → H) from Subsingleton.elim _ _, wickProduct_empty]
        simp [wordProduct, labelCount, constantWick_zero]
    | succ r =>
      cases r with
      | zero =>
          rw [show h ∘ b = (fun _ : Fin 1 ↦ h (b 0)) by
              funext i
              simp [Fin.eq_zero i], wickProduct_singleton]
          unfold wordProduct
          have hterm (j : Fin m) : constantWick ζ (h j) (labelCount b j) ω =
              if b 0 = j then ζ (h (b 0)) ω else 1 := by
            rw [labelCount_singleton]
            split_ifs with hj
            · subst j
              exact constantWick_one ζ (h (b 0)) ω
            · exact constantWick_zero ζ (h j) ω
          simp_rw [hterm]
          rw [Finset.prod_ite_eq_of_mem Finset.univ (b 0) (fun _ ↦ ζ (h (b 0)) ω)
            (Finset.mem_univ _)]
      | succ r =>
          let a := b 0
          let u := Fin.tail b
          have hcons : Fin.cons a u = b := Fin.cons_self_tail b
          have hsplit : wickProduct ζ (h ∘ b) ω =
              ζ (h a) ω * wickProduct ζ (h ∘ u) ω -
                ∑ i : Fin (r + 1), inner ℝ (h a) (h (u i)) *
                  wickProduct ζ ((h ∘ u) ∘ i.succAbove) ω := by
            rw [← hcons, Fin.comp_cons]
            exact WickSplit.cons ζ (h a) (h ∘ u) ω
          have hfull : wordProduct ζ h b ω =
              constantWick ζ (h a) (labelCount u a + 1) ω * offProduct ζ h u a ω := by
            rw [← hcons, wordProduct_cons]
          have hdel (i : Fin (r + 1)) :
              wickProduct ζ ((h ∘ u) ∘ i.succAbove) ω =
                wordProduct ζ h (u ∘ i.succAbove) ω := by
            simpa only [Function.comp_assoc] using ih r (by omega) (u ∘ i.succAbove)
          rw [hsplit, hfull, ih (r + 1) (by omega) u, wordProduct_eq ζ h u a ω]
          simp_rw [hdel]
          have hterm (i : Fin (r + 1)) :
              inner ℝ (h a) (h (u i)) * wordProduct ζ h (u ∘ i.succAbove) ω =
                (if u i = a then (1 : ℝ) else 0) *
                  (inner ℝ (h a) (h a) *
                    (constantWick ζ (h a) (labelCount u a - 1) ω *
                      offProduct ζ h u a ω)) := by
            by_cases hi : u i = a
            · simp only [hi, ↓reduceIte, one_mul]
              rw [wordProduct_delete_of_eq ζ h u i a hi ω]
            · have horth : inner ℝ (h a) (h (u i)) = 0 := hh (Ne.symm hi)
              simp [hi, horth]
          simp_rw [hterm]
          rw [← Finset.sum_mul]
          have hsum : (∑ i : Fin (r + 1), if u i = a then (1 : ℝ) else 0) =
              (labelCount u a : ℝ) := by
            norm_cast
          rw [hsum]
          by_cases hcount : labelCount u a = 0
          · simp [hcount, constantWick_zero, constantWick_one]
          · have hrec := HermitePowers.wickProduct_const_step ζ (h a) (labelCount u a - 1) ω
            rw [show labelCount u a - 1 + 1 = labelCount u a by omega,
              show labelCount u a - 1 + 2 = labelCount u a + 1 by omega] at hrec
            unfold constantWick
            calc
              _ = (ζ (h a) ω * wickProduct ζ (fun _ : Fin (labelCount u a) ↦ h a) ω -
                  (labelCount u a : ℝ) * inner ℝ (h a) (h a) *
                    wickProduct ζ (fun _ : Fin (labelCount u a - 1) ↦ h a) ω) *
                  offProduct ζ h u a ω := by ring
              _ = _ := by rw [← hrec]

private lemma labelCount_block {m : ℕ} (n : Fin m → ℕ) (j : Fin m) :
    labelCount (fun i : Fin (∑ j, n j) ↦ (finSigmaFinEquiv.symm i).1) j = n j := by
  classical
  unfold labelCount
  rw [← Equiv.sum_comp (finSigmaFinEquiv (n := n))
    (fun i ↦ if (finSigmaFinEquiv.symm i).1 = j then 1 else 0)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ x, if x = j then n j else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = j
      · subst x
        simp
      · simp [hx]
    _ = n j := by simp

end BlockFactor

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 14.25: the canonical integral over orthogonal repeated blocks is the
product of the canonical integrals of the blocks. -/
theorem multipleWienerItoIntegral_blockTensor_factor {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {m : ℕ} (h : Fin m → H) (hh : Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0))
    (n : Fin m → ℕ) :
    hζ.multipleWienerItoIntegral (∑ j, n j) (blockTensor h n) =ᵐ[P] fun ω ↦
      ∏ j, hζ.multipleWienerItoIntegral (n j) (constantTensor (h j) (n j)) ω := by
  classical
  let b : Fin (∑ j, n j) → Fin m := fun i ↦ (finSigmaFinEquiv.symm i).1
  have hfull : hζ.multipleWienerItoIntegral (∑ j, n j) (blockTensor h n) =ᵐ[P]
      wickProduct ζ (h ∘ b) := by
    exact hζ.multipleWienerItoIntegral_pureTensor_wickProduct (∑ j, n j) (h ∘ b)
  have hblocks : ∀ᵐ ω ∂P, ∀ j,
      hζ.multipleWienerItoIntegral (n j) (constantTensor (h j) (n j)) ω =
        wickProduct ζ (fun _ : Fin (n j) ↦ h j) ω := by
    exact ae_all_iff.2 fun j ↦
      hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n j) (fun _ : Fin (n j) ↦ h j)
  filter_upwards [hfull, hblocks] with ω hω hωs
  rw [hω, BlockFactor.wickProduct_comp ζ h hh b ω]
  unfold BlockFactor.wordProduct
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hωs j]
  exact congrArg (fun d ↦ BlockFactor.constantWick ζ (h j) d ω)
    (BlockFactor.labelCount_block n j)

end Kallenberg.Internal.WienerChaos
