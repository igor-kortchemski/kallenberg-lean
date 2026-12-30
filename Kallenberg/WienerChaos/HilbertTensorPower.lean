/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Completed tensor powers of a real Hilbert space

[kallenberg2021], 14.21. -/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Implementation package carrying the structures needed at each recursive tensor-power step. -/
structure HilbertTensorPowerSpec where
  /-- The underlying type of the current tensor power. -/
  carrier : Type u
  /-- The normed additive commutative group structure on `carrier`. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The real inner product space structure inducing the norm on `carrier`. -/
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [completeSpace : CompleteSpace carrier]

/-- The structure-carrying recursive construction behind `HilbertTensorPower`. -/
@[reducible] noncomputable def hilbertTensorPowerSpec (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : ℕ → HilbertTensorPowerSpec.{u}
  | 0 => ⟨EuclideanSpace ℝ (ULift.{u} Unit)⟩
  | n + 1 =>
      let previous := hilbertTensorPowerSpec H n
      letI _previousNormedAddCommGroup : NormedAddCommGroup previous.carrier :=
        previous.normedAddCommGroup
      letI _previousInnerProductSpace : InnerProductSpace ℝ previous.carrier :=
        previous.innerProductSpace
      ⟨UniformSpace.Completion (previous.carrier ⊗[ℝ] H)⟩

/-- The completed Hilbert tensor powers of a real Hilbert space, associated by tensoring a new
factor on the right. The zeroth power is `EuclideanSpace ℝ (ULift.{u} Unit)`, linearly and
isometrically equivalent to `ℝ`. -/
noncomputable def HilbertTensorPower (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) : Type u :=
  (hilbertTensorPowerSpec H n).carrier

noncomputable instance hilbertTensorPowerNormedAddCommGroup {n : ℕ} :
    NormedAddCommGroup (HilbertTensorPower H n) :=
  (hilbertTensorPowerSpec H n).normedAddCommGroup

noncomputable instance hilbertTensorPowerInnerProductSpace {n : ℕ} :
    InnerProductSpace ℝ (HilbertTensorPower H n) :=
  (hilbertTensorPowerSpec H n).innerProductSpace

noncomputable instance hilbertTensorPowerCompleteSpace {n : ℕ} :
    CompleteSpace (HilbertTensorPower H n) :=
  (hilbertTensorPowerSpec H n).completeSpace

/-- Tensoring on the right by a fixed vector, extended continuously to the completed tensor powers.
-/
noncomputable def tensorRight (n : ℕ) (g : H) :
    HilbertTensorPower (H := H) n →L[ℝ] HilbertTensorPower (H := H) (n + 1) :=
  UniformSpace.Completion.toComplL.comp
    ((TensorProduct.mkL ℝ (HilbertTensorPower (H := H) n) H).flip g)

/-- The pure tensor indexed by a finite tuple of vectors. At order zero this is the distinguished
unit vector of the one-dimensional scalar space. -/
noncomputable def pureTensor : ∀ {n : ℕ}, (Fin n → H) → HilbertTensorPower (H := H) n
  | 0, _ => EuclideanSpace.single (ULift.up () : ULift.{u} Unit) (1 : ℝ)
  | n + 1, h => tensorRight n (h (Fin.last n)) (pureTensor (Fin.init h))

end InnerProductSpace
