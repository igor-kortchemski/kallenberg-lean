/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.SphericalGaussianLaw

/-! # Spherical symmetry and rotatable sequences

[kallenberg2021], 14.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 14.3: sequences with spherically symmetric laws -/

section Schoenberg

/-- [kallenberg2021], Theorem 14.3 (Schoenberg, Freedman): for an infinite sequence `ξ` of random
variables, the law of `(ξ_1, …, ξ_n)` is spherically symmetric for every `n` iff the `ξ_k` are
conditionally i.i.d. `N(0, σ²)` given a random variable `σ² ≥ 0`, defined on the same space. The
value `σ² = 0` is allowed, and `N(0, 0)` is the Dirac mass at `0`. By
`isRotatable_nat_iff_forall_isSphericallySymmetric`, the first condition says that `ξ` is rotatable.
-/
theorem forall_isSphericallySymmetric_iff_exists_isConditionallyIID_gaussianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable (ξ k)) :
    (∀ n : ℕ, (P.map fun ω ↦ WithLp.toLp 2 fun k : Fin n ↦ ξ k ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric) ↔
      ∃ v : Ω → ℝ≥0, Measurable v ∧ IsConditionallyIID (MeasurableSpace.comap v inferInstance) ξ (fun ω ↦ gaussianReal 0 (v ω)) P := by
  exact Kallenberg.Internal.Exchangeability.forall_isSphericallySymmetric_iff_exists_isConditionallyIID_gaussianReal hξ

end Schoenberg

end Kallenberg

