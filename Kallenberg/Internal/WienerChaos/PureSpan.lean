/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Auxiliary results: Pure tensor products and dense span

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

open InnerProductSpace
open scoped TensorProduct

universe u

namespace Kallenberg.Internal.WienerChaos

/-- Check of `pureTensor`: adding a last factor agrees with `tensorRight`. -/
theorem pureTensor_snoc {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (h : Fin n → H) (g : H) :
    pureTensor (Fin.snoc h g) = tensorRight n g (pureTensor h) := by
  rw [pureTensor, Fin.init_snoc, Fin.snoc_last]

namespace PureSpan

/-- The inner product of two pure tensors is the product of the inner products of their factors. -/
theorem inner_pure {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a b : Fin n → H) :
    inner ℝ (pureTensor a) (pureTensor b) = ∏ i, inner ℝ (a i) (b i) := by
  induction n with
  | zero =>
      let e := hilbertTensorPowerZeroLinearIsometryEquiv (H := H)
      have ha : e (pureTensor a) = 1 := by
        rw [show a = (Fin.elim0 : Fin 0 → H) from Subsingleton.elim _ _]
        simpa using hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor (H := H) 1
      have hb : e (pureTensor b) = 1 := by
        rw [show b = (Fin.elim0 : Fin 0 → H) from Subsingleton.elim _ _]
        simpa using hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor (H := H) 1
      rw [← e.inner_map_map, ha, hb]
      simp
  | succ n ih =>
      change inner ℝ
        (tensorRight n (a (Fin.last n)) (pureTensor (Fin.init a)))
        (tensorRight n (b (Fin.last n)) (pureTensor (Fin.init b))) = _
      calc
        inner ℝ
            (tensorRight n (a (Fin.last n)) (pureTensor (Fin.init a)))
            (tensorRight n (b (Fin.last n)) (pureTensor (Fin.init b))) =
            inner ℝ (pureTensor (Fin.init a) ⊗ₜ[ℝ] a (Fin.last n))
              (pureTensor (Fin.init b) ⊗ₜ[ℝ] b (Fin.last n)) :=
          UniformSpace.Completion.inner_coe _ _
        _ = inner ℝ (pureTensor (Fin.init a)) (pureTensor (Fin.init b)) *
            inner ℝ (a (Fin.last n)) (b (Fin.last n)) :=
          TensorProduct.inner_tmul ℝ _ _ _ _
        _ = _ := by
          rw [ih, Fin.prod_univ_castSucc]
          rfl

/-- A closed property stable under pure tensors, zero, addition and scalar multiplication holds on
every completed tensor power. -/
theorem induction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {C : HilbertTensorPower H n → Prop} (hc : IsClosed {x | C x})
    (hp : ∀ h, C (pureTensor h)) (hz : C 0) (ha : ∀ x y, C x → C y → C (x + y))
    (hs : ∀ (c : ℝ) x, C x → C (c • x)) (x : HilbertTensorPower H n) : C x := by
  induction n with
  | zero =>
      let e := hilbertTensorPowerZeroLinearIsometryEquiv (H := H)
      have hx : x = e x • pureTensor (Fin.elim0 : Fin 0 → H) := by
        apply e.injective
        rw [hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor]
      rw [hx]
      exact hs _ _ (hp _)
  | succ n ih =>
      refine UniformSpace.Completion.induction_on
        (α := HilbertTensorPower H n ⊗[ℝ] H) x hc ?_
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro y g
        change C (tensorRight n g y)
        apply ih (C := fun y ↦ C (tensorRight n g y)) ?_ ?_ ?_ ?_ ?_ y
        · exact hc.preimage (tensorRight n g).continuous
        · intro h
          rw [← pureTensor_snoc]
          exact hp _
        · simpa only [map_zero] using hz
        · intro x y hx hy
          simpa only [map_add] using ha _ _ hx hy
        · intro c x hx
          simpa only [map_smul] using hs c _ hx
      · intro z w hz' hw'
        exact (congrArg C (UniformSpace.Completion.coe_add z w)).symm ▸ ha _ _ hz' hw'

/-- Pure tensors have dense linear span in every completed tensor power. -/
theorem dense (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ) :
    (Submodule.span ℝ (Set.range (pureTensor (H := H) (n := n)))).topologicalClosure = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  apply induction (C := fun x ↦
    x ∈ (Submodule.span ℝ (Set.range (pureTensor (H := H) (n := n)))).topologicalClosure)
    (Submodule.isClosed_topologicalClosure _) ?_ (zero_mem _) ?_ ?_ x
  · intro h
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self h))
  · intro x y hx hy
    exact add_mem hx hy
  · intro c x hx
    exact Submodule.smul_mem _ c hx

end PureSpan

/-- Check of `tensorContract`: on a pure tensor it contracts the last factor against `g`. -/
theorem tensorContract_pureTensor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (h : Fin n → H) (g k : H) :
    tensorContract n g (pureTensor (Fin.snoc h k)) = inner ℝ k g • pureTensor h := by
  apply ext_inner_right ℝ
  intro x
  rw [tensorContract, ContinuousLinearMap.adjoint_inner_left]
  let C : HilbertTensorPower H n → Prop := fun x ↦
    inner ℝ (pureTensor (Fin.snoc h k)) (tensorRight n g x) =
      inner ℝ (inner ℝ k g • pureTensor h) x
  change C x
  apply PureSpan.induction (C := C) ?_ ?_ ?_ ?_ ?_ x
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro b
    dsimp [C]
    rw [← pureTensor_snoc, PureSpan.inner_pure]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      real_inner_smul_left, PureSpan.inner_pure]
    exact mul_comm _ _
  · simp [C]
  · intro x y hx hy
    dsimp [C] at hx hy ⊢
    rw [map_add, inner_add_right, inner_add_right, hx, hy]
  · intro c x hx
    dsimp [C] at hx ⊢
    rw [map_smul, inner_smul_right, inner_smul_right, hx]

end Kallenberg.Internal.WienerChaos
