/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-! # Auxiliary results: Continuous extension from a Gram identity

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

universe u v w

namespace Kallenberg.Internal.WienerChaos.GramLift

variable {ι : Type u} {E : Type v} {F : Type w} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem norm_sq_linearCombination (x : ι → E) (y : ι → F) (T : E →L[ℝ] E) (c : ℝ)
    (h : ∀ i j, inner ℝ (y i) (y j) = c * inner ℝ (T (x i)) (T (x j))) (a : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ y a‖ ^ 2 =
      c * ‖T (Finsupp.linearCombination ℝ x a)‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, Finsupp.sum_inner,
    Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  simp only [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Continuous extension of a densely specified family satisfying a Gram identity, used in
[kallenberg2021], Theorem 14.22. -/
theorem extend (x : ι → E) (y : ι → F) (T : E →L[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤)
    (h : ∀ i j, inner ℝ (y i) (y j) = c * inner ℝ (T (x i)) (T (x j))) :
    ∃ J : E →L[ℝ] F, (∀ i, J (x i) = y i) ∧ ∀ z, ‖J z‖ ^ 2 = c * ‖T z‖ ^ 2 := by
  let e : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ x
  let f : (ι →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ y
  have h_sq (a : ι →₀ ℝ) : ‖f a‖ ^ 2 = c * ‖T (e a)‖ ^ 2 := by
    exact norm_sq_linearCombination x y T c h a
  have h_norm (a : ι →₀ ℝ) : ‖f a‖ = Real.sqrt c * ‖T (e a)‖ := by
    have ha := congrArg Real.sqrt (h_sq a)
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc] using ha
  have h_bound (a : ι →₀ ℝ) : ‖f a‖ ≤ (Real.sqrt c * ‖T‖) * ‖e a‖ := by
    rw [h_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm (e a)) (Real.sqrt_nonneg c)
  have he : DenseRange e := by
    change Dense (LinearMap.range e : Set E)
    rw [show LinearMap.range e = Submodule.span ℝ (Set.range x) by
      exact Finsupp.range_linearCombination ℝ]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hd
  let J : E →L[ℝ] F := f.extendOfNorm e
  have hJ (a : ι →₀ ℝ) : J (e a) = f a :=
    LinearMap.extendOfNorm_eq he ⟨Real.sqrt c * ‖T‖, h_bound⟩ a
  refine ⟨J, ?_, ?_⟩
  · intro i
    have hi : e (Finsupp.single i 1) = x i := by simp [e]
    rw [← hi, hJ]
    simp [f]
  · intro z
    refine DenseRange.induction_on he z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [hJ]
    exact h_sq a

/-- A linear isometric equivalence extending a correspondence between two dense families with the
same Gram matrix, used in [kallenberg2021], Theorem 14.22. -/
theorem equiv [CompleteSpace E] (x : ι → E) (y : ι → F)
    (hx : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤)
    (hy : (Submodule.span ℝ (Set.range y)).topologicalClosure = ⊤)
    (h : ∀ i j, inner ℝ (y i) (y j) = inner ℝ (x i) (x j)) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ i, e (x i) = y i := by
  obtain ⟨J, hJx, hJnorm⟩ := extend x y (ContinuousLinearMap.id ℝ E) 1 zero_le_one hx (by
    intro i j
    simpa using h i j)
  let L : E →ₗᵢ[ℝ] F :=
    { J.toLinearMap with
      norm_map' := fun z => by
        change ‖J z‖ = ‖z‖
        have hz := congrArg Real.sqrt (hJnorm z)
        simpa only [Real.sqrt_sq (norm_nonneg _), one_mul, ContinuousLinearMap.id_apply] using hz }
  have hLx (i : ι) : L (x i) = y i := hJx i
  have hclosed : IsClosed (LinearMap.range L.toLinearMap : Set F) := by
    change IsClosed (Set.range L)
    exact L.isometry.isUniformEmbedding.isClosedEmbedding.isClosed_range
  have hspan : Submodule.span ℝ (Set.range y) ≤ LinearMap.range L.toLinearMap := by
    rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    exact ⟨x i, hLx i⟩
  have hrange : LinearMap.range L.toLinearMap = ⊤ := by
    apply top_unique
    rw [← hy]
    calc
      (Submodule.span ℝ (Set.range y)).topologicalClosure ≤
          (LinearMap.range L.toLinearMap).topologicalClosure :=
        Submodule.topologicalClosure_mono hspan
      _ = LinearMap.range L.toLinearMap := hclosed.submodule_topologicalClosure_eq
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp hrange
  let e : E ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ofSurjective L hsurj
  refine ⟨e, ?_⟩
  intro i
  simpa only [e, LinearIsometryEquiv.coe_ofSurjective] using hLx i

end Kallenberg.Internal.WienerChaos.GramLift
