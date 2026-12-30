/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.WickOrthogonal
public import Kallenberg.Internal.WienerChaos.WickSplit
public import Kallenberg.Internal.WienerChaos.WienerIsometry
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results: Contraction of an averaged kernel

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. The recursion is
proved on pure tensors by expanding a Wick product along one entry, and extended to all tensors by
almost everywhere convergence along subsequences. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology unitInterval

universe u v w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- The integral of the contraction of a permuted pure tensor, when the permutation is the rotation
followed by a permutation sending zero to `i`. -/
private theorem integral_contract_perm {n : ℕ} (h : Fin (n + 1) → H) (g : H) (i : Fin (n + 1))
    (q : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin (n + 1))) (h0 : p 0 = i)
    (hs : ∀ j : Fin n, p j.succ = i.succAbove (q j)) :
    hζ.multipleWienerItoIntegral n
        (tensorContract n g (pureTensor (h ∘ Equiv.mulRight (finRotate (n + 1)) p))) =
      inner ℝ g (h i) • hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) := by
  have hsnoc : h ∘ Equiv.mulRight (finRotate (n + 1)) p =
      Fin.snoc (α := fun _ ↦ H) ((h ∘ i.succAbove) ∘ q) (h i) := by
    rw [Fin.snoc_eq_cons_rotate]
    funext j
    simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    refine Fin.cases ?_ (fun k ↦ ?_) (finRotate (n + 1) j)
    · rw [h0, Fin.cons_zero]
    · rw [hs, Fin.cons_succ, Function.comp_apply, Function.comp_apply]
  rw [hsnoc, InnerProductSpace.tensorContract_pureTensor, map_smul, WienerIsometry.perm,
    real_inner_comm]

/-- The contraction of a symmetrized pure tensor against `g` has, up to the order, the integral
obtained by removing each factor in turn, weighted by its inner product with `g`. -/
theorem IntegralRecursion.contract_pure {n : ℕ} (h : Fin (n + 1) → H) (g : H) :
    ((n + 1 : ℕ) : ℝ) • hζ.multipleWienerItoIntegral n
        (tensorContract n g (symmetrization (pureTensor h))) =
      ∑ i : Fin (n + 1), inner ℝ g (h i) •
        hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) := by
  obtain ⟨D, hD⟩ := WickOrthogonal.split n
  have hsum : ∑ p : Equiv.Perm (Fin (n + 1)),
      hζ.multipleWienerItoIntegral n (tensorContract n g (pureTensor (h ∘ p))) =
      (n.factorial : ℝ) • ∑ i : Fin (n + 1), inner ℝ g (h i) •
        hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))), ← Equiv.sum_comp D.symm,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun q _ ↦
      integral_contract_perm hζ h g i q (D.symm (i, q)) (hD i q).1 (hD i q).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [InnerProductSpace.symmetrization_pureTensor]
  simp only [map_smul, map_sum]
  rw [hsum, smul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ hn, inv_mul_cancel₀ hfac, one_smul]

/-- The canonical integral of a pure tensor with one more factor, expanded along that factor. -/
theorem IntegralRecursion.tensorRight_pure {n : ℕ} (h : Fin (n + 1) → H) (g : H) :
    hζ.multipleWienerItoIntegral (n + 2) (tensorRight (n + 1) g (pureTensor h)) =ᵐ[P] fun ω ↦
      hζ.multipleWienerItoIntegral (n + 1) (pureTensor h) ω * ζ g ω -
        ∑ i : Fin (n + 1), inner ℝ g (h i) *
          hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) ω := by
  have hrot : hζ.multipleWienerItoIntegral (n + 2) (tensorRight (n + 1) g (pureTensor h)) =
      hζ.multipleWienerItoIntegral (n + 2) (pureTensor (Fin.cons (α := fun _ ↦ H) g h)) := by
    rw [← InnerProductSpace.pureTensor_snoc, Fin.snoc_eq_cons_rotate]
    exact WienerIsometry.perm hζ (Fin.cons (α := fun _ ↦ H) g h) (finRotate (n + 2))
  rw [hrot]
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
      hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) ω =
        wickProduct ζ (h ∘ i.succAbove) ω :=
    ae_all_iff.2 fun i ↦ hζ.multipleWienerItoIntegral_pureTensor_wickProduct n _
  filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 2)
      (Fin.cons (α := fun _ ↦ H) g h),
    hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) h, hall] with ω h1 h2 h3
  rw [h1, h2, WickSplit.cons, mul_comm (ζ g ω)]
  simp only [h3]

/-- For continuous maps `A` and `J` into `L²(P)` and a fixed function `z`, the points `x` at which
`A x` is almost everywhere the product of `J x` and `z` form a closed set, although the product with
`z` need not map `L²(P)` to itself. -/
theorem IntegralRecursion.isClosed_mul {E : Type*} [TopologicalSpace E] [SequentialSpace E]
    {A J : E → Lp ℝ 2 P} (hA : Continuous A) (hJ : Continuous J) (z : Ω → ℝ) :
    IsClosed {x | A x =ᵐ[P] fun ω ↦ J x ω * z ω} := by
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx hxy
  obtain ⟨a, ha, hAa⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hA.tendsto y).comp hxy)).exists_seq_tendsto_ae
  obtain ⟨b, hb, hJb⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hJ.tendsto y).comp (hxy.comp ha.tendsto_atTop))).exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂P, ∀ k, A (x k) ω = J (x k) ω * z ω := ae_all_iff.2 hx
  filter_upwards [hAa, hJb, hall] with ω h1 h2 h3
  refine tendsto_nhds_unique (h1.comp hb.tendsto_atTop) ?_
  refine (h2.mul_const (z ω)).congr fun k ↦ ?_
  exact (h3 (a (b k))).symm

/-- [kallenberg2021], Lemma 14.24: tensoring with `g` on the right gives the stochastic recursion.
The input tensor has positive order `n + 1`. -/
theorem multipleWienerItoIntegral_succ_recursion (n : ℕ) (f : HilbertTensorPower H (n + 1)) (g : H) :
    hζ.multipleWienerItoIntegral (n + 2) (tensorRight (n + 1) g f) =ᵐ[P] fun ω ↦
      hζ.multipleWienerItoIntegral (n + 1) f ω * ζ g ω -
        ((n + 1 : ℕ) : ℝ) * hζ.multipleWienerItoIntegral n
          (tensorContract n g (symmetrization f)) ω := by
  let B : HilbertTensorPower H (n + 1) →L[ℝ] Lp ℝ 2 P :=
    (hζ.multipleWienerItoIntegral n).comp ((tensorContract n g).comp symmetrization)
  let A : HilbertTensorPower H (n + 1) →L[ℝ] Lp ℝ 2 P :=
    (hζ.multipleWienerItoIntegral (n + 2)).comp (tensorRight (n + 1) g) + ((n + 1 : ℕ) : ℝ) • B
  have hAdef (x : HilbertTensorPower H (n + 1)) : A x =ᵐ[P] fun ω ↦
      hζ.multipleWienerItoIntegral (n + 2) (tensorRight (n + 1) g x) ω +
        ((n + 1 : ℕ) : ℝ) * B x ω := by
    filter_upwards [Lp.coeFn_add (hζ.multipleWienerItoIntegral (n + 2) (tensorRight (n + 1) g x))
      (((n + 1 : ℕ) : ℝ) • B x), Lp.coeFn_smul ((n + 1 : ℕ) : ℝ) (B x)] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have key : A f =ᵐ[P] fun ω ↦ hζ.multipleWienerItoIntegral (n + 1) f ω * ζ g ω := by
    refine PureSpan.induction (C := fun f ↦
      A f =ᵐ[P] fun ω ↦ hζ.multipleWienerItoIntegral (n + 1) f ω * ζ g ω) ?_ ?_ ?_ ?_ ?_ f
    · exact IntegralRecursion.isClosed_mul A.continuous
        (hζ.multipleWienerItoIntegral (n + 1)).continuous (ζ g)
    · intro h
      have hB : ((n + 1 : ℕ) : ℝ) • B (pureTensor h) = ∑ i : Fin (n + 1), inner ℝ g (h i) •
          hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) :=
        IntegralRecursion.contract_pure hζ h g
      have hsmul : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
          (inner ℝ g (h i) •
            hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) : Lp ℝ 2 P) ω =
          inner ℝ g (h i) *
            hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove)) ω :=
        ae_all_iff.2 fun i ↦ Lp.coeFn_smul _ _
      have hsum := Lp.coeFn_fun_finsetSum (μ := P) (p := 2) Finset.univ fun i : Fin (n + 1) ↦
        inner ℝ g (h i) • hζ.multipleWienerItoIntegral n (pureTensor (h ∘ i.succAbove))
      rw [← hB] at hsum
      filter_upwards [hAdef (pureTensor h), IntegralRecursion.tensorRight_pure hζ h g, hsmul, hsum,
        Lp.coeFn_smul ((n + 1 : ℕ) : ℝ) (B (pureTensor h))] with ω h1 h2 h3 h4 h5
      rw [Pi.smul_apply, smul_eq_mul] at h5
      rw [h1, h2, ← h5, h4]
      simp only [h3]
      ring
    · simp only [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h0
      rw [h0, Pi.zero_apply, zero_mul]
    · intro x y hx hy
      simp only [map_add]
      filter_upwards [hx, hy, Lp.coeFn_add (A x) (A y),
        Lp.coeFn_add (hζ.multipleWienerItoIntegral (n + 1) x)
          (hζ.multipleWienerItoIntegral (n + 1) y)] with ω h1 h2 h3 h4
      rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, add_mul]
    · intro c x hx
      simp only [map_smul]
      filter_upwards [hx, Lp.coeFn_smul c (A x),
        Lp.coeFn_smul c (hζ.multipleWienerItoIntegral (n + 1) x)] with ω h1 h2 h3
      rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul, mul_assoc]
  filter_upwards [hAdef f, key] with ω h1 h2
  exact eq_sub_of_add_eq (h1.symm.trans h2)

end Kallenberg.Internal.WienerChaos
