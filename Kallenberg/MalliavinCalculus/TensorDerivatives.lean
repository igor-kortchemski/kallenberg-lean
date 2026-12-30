/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.TensorLift
public import Kallenberg.MalliavinCalculus.MalliavinGraphs

/-! # Derivatives with values in a Hilbert space, and weak convergence

[kallenberg2021], 21.6, 21.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace MeasureTheory

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bridge from scalar derivatives to Hilbert-valued derivatives: tensoring with a fixed vector
commutes with graph closure. -/
theorem hasMalliavinDerivativeHilbertValued_single {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {ξ : Ω → ℝ} {U : Ω → H}
    (h : HasMalliavinDerivative ζ P p ξ U) (k : K) :
    HasMalliavinDerivativeHilbertValued ζ P p (fun ω ↦ ξ ω • k)
      (fun ω ↦ ((U ω ⊗ₜ[ℝ] k : H ⊗[ℝ] K) : UniformSpace.Completion (H ⊗[ℝ] K))) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeHilbertValued_single h k

/-- Weak convergence in the space of `H`-valued `L^p` random elements measurable for `ζ`, for
`1 ≤ p < ∞`: the sequence and its limit belong to that space, and the pairings with every element of
the space for the Hölder-conjugate exponent converge. Membership is part of the definition, so that
every integral below is a genuine one. -/
def TendstoWeaklyInGaussianLp (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞)
    (U : ℕ → Ω → H) (U₀ : Ω → H) : Prop :=
  1 ≤ p ∧ p ≠ ∞ ∧ (∀ n, MemGaussianLp ζ (U n) p P) ∧ MemGaussianLp ζ U₀ p P ∧
    ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ V : Ω → H, MemGaussianLp ζ V q P →
      Tendsto (fun n ↦ ∫ ω, inner ℝ (U n ω) (V ω) ∂P) atTop
        (𝓝 (∫ ω, inner ℝ (U₀ ω) (V ω) ∂P))

end
end MeasureTheory
