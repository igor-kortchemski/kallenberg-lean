/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Auxiliary results: Triangular change between polynomials and Wick products

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open ProbabilityTheory

universe u w

namespace Kallenberg.Internal.WienerChaos

namespace PolynomialWords

variable {Ω : Type w} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def wickSpan (ζ : H → Ω → ℝ) (d : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {f : Ω → ℝ | ∃ k ≤ d, ∃ b : Fin k → H, f = wickProduct ζ b}

private lemma wickSpan_mono (ζ : H → Ω → ℝ) {d e : ℕ} (hde : d ≤ e) :
    wickSpan ζ d ≤ wickSpan ζ e := by
  apply Submodule.span_mono
  rintro f ⟨k, hkd, b, rfl⟩
  exact ⟨k, hkd.trans hde, b, rfl⟩

private lemma one_mem_wickSpan (ζ : H → Ω → ℝ) : (1 : Ω → ℝ) ∈ wickSpan ζ 0 := by
  apply Submodule.subset_span
  refine ⟨0, le_rfl, (Fin.elim0 : Fin 0 → H), ?_⟩
  funext ω
  exact (wickProduct_empty ζ ω).symm

private lemma coordinate_mem_wickSpan (ζ : H → Ω → ℝ) (a : H) :
    (fun ω ↦ ζ a ω) ∈ wickSpan ζ 1 := by
  apply Submodule.subset_span
  refine ⟨1, le_rfl, (fun _ : Fin 1 ↦ a), ?_⟩
  funext ω
  exact (wickProduct_singleton ζ (fun _ : Fin 1 ↦ a) ω).symm

private lemma coordinate_mul_wick_mem (ζ : H → Ω → ℝ) (a : H) {d k : ℕ}
    (b : Fin k → H) (hkd : k ≤ d) :
    (fun ω ↦ ζ a ω) * wickProduct ζ b ∈ wickSpan ζ (d + 1) := by
  classical
  cases k with
  | zero =>
      have hb : b = (Fin.elim0 : Fin 0 → H) := Subsingleton.elim _ _
      subst b
      apply wickSpan_mono ζ (Nat.succ_le_succ hkd)
      have heq : (fun ω ↦ ζ a ω) * wickProduct ζ (Fin.elim0 : Fin 0 → H) =
          (fun ω ↦ ζ a ω) := by
        funext ω
        change ζ a ω * wickProduct ζ (Fin.elim0 : Fin 0 → H) ω = ζ a ω
        rw [wickProduct_empty, mul_one]
      rw [heq]
      exact coordinate_mem_wickSpan ζ a
  | succ n =>
      have hmain : wickProduct ζ (Fin.cons a b) ∈ wickSpan ζ (d + 1) :=
        Submodule.subset_span ⟨n + 2, Nat.succ_le_succ hkd, Fin.cons a b, rfl⟩
      have hcorr (i : Fin (n + 1)) :
          (inner ℝ a (b i)) • wickProduct ζ (b ∘ i.succAbove) ∈ wickSpan ζ (d + 1) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, by omega, b ∘ i.succAbove, rfl⟩)
      have heq :
          (fun ω ↦ ζ a ω) * wickProduct ζ b =
            wickProduct ζ (Fin.cons a b) +
              ∑ i : Fin (n + 1), (inner ℝ a (b i)) • wickProduct ζ (b ∘ i.succAbove) := by
        funext ω
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [WickSplit.cons]
        ring
      rw [heq]
      exact Submodule.add_mem _ hmain (Submodule.sum_mem _ fun i _ ↦ hcorr i)

private lemma coordinate_mul_span_mem (ζ : H → Ω → ℝ) (a : H) {d : ℕ}
    {f : Ω → ℝ} (hf : f ∈ wickSpan ζ d) :
    (fun ω ↦ ζ a ω) * f ∈ wickSpan ζ (d + 1) := by
  refine Submodule.span_induction
    (p := fun f _ ↦ (fun ω ↦ ζ a ω) * f ∈ wickSpan ζ (d + 1)) ?_ ?_ ?_ ?_ hf
  · rintro f ⟨k, hkd, b, rfl⟩
    exact coordinate_mul_wick_mem ζ a b hkd
  · simp
  · intro f g hf hg ihf ihg
    rw [mul_add]
    exact Submodule.add_mem _ ihf ihg
  · intro c f hf ihf
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ihf

private lemma coordinate_pow_mul_mem (ζ : H → Ω → ℝ) (a : H) {d : ℕ} (r : ℕ)
    {f : Ω → ℝ} (hf : f ∈ wickSpan ζ d) :
    (fun ω ↦ ζ a ω ^ r) * f ∈ wickSpan ζ (r + d) := by
  induction r with
  | zero =>
      have heq : (fun ω ↦ ζ a ω ^ 0) * f = f := by
        funext ω
        change ζ a ω ^ 0 * f ω = f ω
        rw [pow_zero, one_mul]
      rw [heq]
      simpa only [Nat.zero_add] using hf
  | succ r ih =>
      have hmem := coordinate_mul_span_mem ζ a ih
      have heq : (fun ω ↦ ζ a ω ^ (r + 1)) * f =
          (fun ω ↦ ζ a ω) * ((fun ω ↦ ζ a ω ^ r) * f) := by
        funext ω
        change ζ a ω ^ (r + 1) * f ω = ζ a ω * (ζ a ω ^ r * f ω)
        rw [pow_succ', mul_assoc]
      have hdeg : r + 1 + d = r + d + 1 := by omega
      rw [hdeg, heq]
      exact hmem

private lemma prod_coordinate_pow_mem (ζ : H → Ω → ℝ) {m : ℕ} (h : Fin m → H)
    (s : Finset (Fin m)) (e : Fin m → ℕ) :
    (fun ω ↦ ∏ i ∈ s, ζ (h i) ω ^ e i) ∈ wickSpan ζ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (fun ω ↦ ∏ i ∈ (∅ : Finset (Fin m)), ζ (h i) ω ^ e i) =
          (1 : Ω → ℝ) := by
        funext ω
        simp
      rw [Finset.sum_empty, heq]
      exact one_mem_wickSpan ζ
  | @insert a s ha ih =>
      have hmem := coordinate_pow_mul_mem ζ (h a) (e a) ih
      have heq : (fun ω ↦ ∏ i ∈ insert a s, ζ (h i) ω ^ e i) =
          (fun ω ↦ ζ (h a) ω ^ e a) * (fun ω ↦ ∏ i ∈ s, ζ (h i) ω ^ e i) := by
        funext ω
        rw [Finset.prod_insert ha]
        rfl
      rw [Finset.sum_insert ha, heq]
      exact hmem

/-- Evaluation of a polynomial of total degree at most `n` lies in the span of Wick products of
words of length at most `n`. -/
theorem eval_mem (ζ : H → Ω → ℝ) {m n : ℕ} (h : Fin m → H)
    (p : MvPolynomial (Fin m) ℝ) (hp : p.totalDegree ≤ n) :
    (fun ω ↦ p.eval (fun i ↦ ζ (h i) ω)) ∈
      Submodule.span ℝ {f : Ω → ℝ | ∃ k ≤ n, ∃ b : Fin k → H, f = wickProduct ζ b} := by
  classical
  change (fun ω ↦ p.eval (fun i ↦ ζ (h i) ω)) ∈ wickSpan ζ n
  have heval : (fun ω ↦ p.eval (fun i ↦ ζ (h i) ω)) =
      ∑ d ∈ p.support, (p.coeff d) •
        (fun ω ↦ ∏ i ∈ d.support, ζ (h i) ω ^ d i) := by
    funext ω
    rw [MvPolynomial.eval_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heval]
  apply Submodule.sum_mem
  intro d hd
  apply wickSpan_mono ζ ((MvPolynomial.le_totalDegree hd).trans hp)
  exact Submodule.smul_mem _ _ (prod_coordinate_pow_mem ζ h d.support d)

/-- Every Wick product is the evaluation of a multivariate polynomial of degree at most the word
length. -/
theorem wick_eval (ζ : H → Ω → ℝ) {n : ℕ} (h : Fin n → H) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ n ∧
      ∀ ω, wickProduct ζ h ω = p.eval (fun i ↦ ζ (h i) ω) := by
  classical
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ q : Equiv.Perm (Fin n),
      if q * q = 1 then
        ∏ i : Fin n,
          (if q i = i then MvPolynomial.X i
           else if i < q i then MvPolynomial.C (-inner ℝ (h i) (h (q i)))
           else 1)
      else 0
  refine ⟨p, ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro q hq
    split_ifs with hqinv
    · calc
        (∏ i : Fin n,
            (if q i = i then MvPolynomial.X i
             else if i < q i then MvPolynomial.C (-inner ℝ (h i) (h (q i)))
             else 1) : MvPolynomial (Fin n) ℝ).totalDegree
            ≤ ∑ i : Fin n,
                (if q i = i then (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
                 else if i < q i then MvPolynomial.C (-inner ℝ (h i) (h (q i)))
                 else 1).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin n, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          split_ifs <;> simp [MvPolynomial.totalDegree_neg]
        _ = n := by simp
    · simp
  · intro ω
    unfold wickProduct
    simp only [p, MvPolynomial.eval_sum]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqinv : q * q = 1
    · simp only [hqinv, ite_true, MvPolynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hfix : q i = i
      · simp [hfix]
      · by_cases hlt : i < q i
        · simp [hfix, hlt]
        · simp [hfix, hlt]
    · simp [hqinv]

end PolynomialWords

end Kallenberg.Internal.WienerChaos
