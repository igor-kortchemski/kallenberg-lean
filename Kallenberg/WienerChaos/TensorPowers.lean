/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.WienerChaos.ScalarPower
public import Kallenberg.WienerChaos.HilbertTensorPower
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Contraction and symmetrization of tensors

[kallenberg2021], 14.21 to 14.24. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal TensorProduct

universe u v w

namespace MeasureTheory

/-- Lebesgue measure restricted to the closed unit interval, used for the elementary-kernel
approximation. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)

end MeasureTheory

namespace InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scalar identification of the order-zero tensor power, normalized by the empty pure tensor.
-/
theorem exists_hilbertTensorPower_zero_linearIsometryEquiv :
    ∃ e : HilbertTensorPower (H := H) 0 ≃ₗᵢ[ℝ] ℝ,
      ∀ c : ℝ, e (c • pureTensor (Fin.elim0 : Fin 0 → H)) = c := by
  exact Kallenberg.Internal.WienerChaos.exists_hilbertTensorPower_zero_linearIsometryEquiv

/-- The canonical linear isometric equivalence from the order-zero tensor power to `ℝ`. -/
noncomputable def hilbertTensorPowerZeroLinearIsometryEquiv :
    HilbertTensorPower (H := H) 0 ≃ₗᵢ[ℝ] ℝ :=
  (exists_hilbertTensorPower_zero_linearIsometryEquiv (H := H)).choose

@[simp] theorem hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor (c : ℝ) :
    hilbertTensorPowerZeroLinearIsometryEquiv (H := H)
      (c • pureTensor (Fin.elim0 : Fin 0 → H)) = c :=
  (exists_hilbertTensorPower_zero_linearIsometryEquiv (H := H)).choose_spec c

/-- Contraction of the last tensor factor with `g`, defined as the adjoint of tensoring by `g`. -/
noncomputable def tensorContract (n : ℕ) (g : H) :
    HilbertTensorPower (H := H) (n + 1) →L[ℝ] HilbertTensorPower (H := H) n :=
  ContinuousLinearMap.adjoint (tensorRight (H := H) n g)

/-- The pairing whose vanishing expresses invariance under one permutation of pure-tensor factors.
-/
noncomputable def permutationPairing {n : ℕ} (p : Equiv.Perm (Fin n)) (h : Fin n → H) :
    HilbertTensorPower (H := H) n →L[ℝ] ℝ :=
  innerSLFlip ℝ (pureTensor h) - innerSLFlip ℝ (pureTensor (h ∘ p))

/-- The closed subspace of symmetric tensors, characterized by their pairings with pure tensors. -/
noncomputable def symmetricTensorClosedSubmodule (n : ℕ) :
    ClosedSubmodule ℝ (HilbertTensorPower (H := H) n) :=
  ⨅ p : Equiv.Perm (Fin n), ⨅ h : Fin n → H,
    ClosedSubmodule.comap (permutationPairing p h) ⊥

/-- A tensor is symmetric when its pairing with every pure tensor is invariant under permuting the
vectors in that pure tensor. -/
def IsSymmetricTensor {n : ℕ} (f : HilbertTensorPower (H := H) n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (h : Fin n → H),
    inner ℝ f (pureTensor h) = inner ℝ f (pureTensor (h ∘ p))

/-- Symmetrization is orthogonal projection onto the closed subspace of symmetric tensors. -/
noncomputable def symmetrization {n : ℕ} :
    HilbertTensorPower (H := H) n →L[ℝ] HilbertTensorPower (H := H) n :=
  (symmetricTensorClosedSubmodule (H := H) n).toSubmodule.starProjection

/-- A pure tensor with repeated blocks of vectors, with the blocks concatenated in their index
order. -/
noncomputable def blockTensor {m : ℕ} (h : Fin m → H) (n : Fin m → ℕ) :
    HilbertTensorPower (H := H) (∑ j, n j) :=
  pureTensor (fun i ↦ h (finSigmaFinEquiv.symm i).1)

/-- A pure tensor consisting of `n` copies of `h`. -/
noncomputable def constantTensor (h : H) (n : ℕ) : HilbertTensorPower (H := H) n :=
  pureTensor (fun _ : Fin n ↦ h)

/-- A pure tensor of indicators of pairwise disjoint measurable subsets of `[0, 1]`. -/
def IsElementaryPureTensor {n : ℕ}
    (f : HilbertTensorPower (Lp ℝ 2 unitIntervalMeasure) n) : Prop :=
  ∃ (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (_hsub : ∀ i, A i ⊆ Set.Icc 0 1)
    (_hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ i, unitIntervalMeasure (A i) ≠ ∞),
      f = pureTensor (fun i ↦ indicatorConstLp 2 (hA i) (hfin i) 1)

/-- The linear span of the elementary pure tensors on `[0, 1]`. -/
noncomputable def elementaryKernelSubmodule (n : ℕ) :
    Submodule ℝ (HilbertTensorPower (Lp ℝ 2 unitIntervalMeasure) n) :=
  Submodule.span ℝ {f | IsElementaryPureTensor f}

end InnerProductSpace
