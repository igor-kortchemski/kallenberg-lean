/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base

/-! # Real and one-dimensional Euclidean paths -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The measurable equivalence `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)` given by constant vectors. -/
noncomputable def realToEuclideanOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

/-- Evaluating the constant vector of `realToEuclideanOne x` gives `x`. -/
theorem realToEuclideanOne_apply (x : ℝ) (i : Fin 1) :
    (realToEuclideanOne x) i = x := by
  simp [realToEuclideanOne]

/-- `realToEuclideanOne` commutes with subtraction. -/
theorem realToEuclideanOne_sub (x y : ℝ) :
    realToEuclideanOne (x - y) = realToEuclideanOne x - realToEuclideanOne y := by
  ext i
  simp [realToEuclideanOne_apply]

/-- The measurable equivalence between real and one-dimensional Euclidean paths, acting pointwise.
-/
noncomputable def realPathToEuclideanOne :
    (ℝ≥0 → ℝ) ≃ᵐ (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) :=
  MeasurableEquiv.piCongrRight fun _ : ℝ≥0 => realToEuclideanOne

/-- `realPathToEuclideanOne` acts pointwise. -/
theorem realPathToEuclideanOne_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    realPathToEuclideanOne f t = realToEuclideanOne (f t) := rfl

end Kallenberg.Internal.BrownianCalculus
