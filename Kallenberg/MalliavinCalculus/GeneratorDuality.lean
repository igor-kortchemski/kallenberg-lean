/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianTransitions
public import Kallenberg.Internal.MalliavinCalculus.NumberOperator
public import Kallenberg.MalliavinCalculus.IntegralGradients

/-! # The Ornstein–Uhlenbeck generator is the divergence of the derivative

[kallenberg2021], 21.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Theorem 21.25: the relation `L = -D* D` -/

/-- [kallenberg2021], Theorem 21.25: `L = -D* D`, as operators with their domains. The pair `(ξ, η)`
is in the graph of `L` exactly when `ξ` has an `L²` Malliavin derivative `U` which has the
divergence `-η`. The completeness of `H` is needed: otherwise `D ξ` can have values only in the
completion of `H`. -/
theorem hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {ξ η : Ω → ℝ} :
    HasOrnsteinUhlenbeckGenerator hζ ξ η ↔
      ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U (fun ω ↦ -η ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hζ

/-- [kallenberg2021], Theorem 21.25, in the form of the book: (i) `ξ` is in the domain of `L`
exactly when it has an `L²` Malliavin derivative which is in the domain of the divergence, and (ii)
then `L ξ = -D* (D ξ)`, for all versions `U` of `D ξ` and `γ` of `D* U`. -/
theorem mem_domain_ornsteinUhlenbeckGenerator_iff_hasDivergence [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    (∀ ξ : IsonormalL2 ζ P, ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain ↔
      ∃ (U : Ω → H) (γ : Ω → ℝ), HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U ∧ HasDivergence ζ P U γ) ∧
      ∀ (ξ : (ornsteinUhlenbeckGenerator hζ).domain) (U : Ω → H) (γ : Ω → ℝ),
        HasMalliavinDerivative ζ P 2 ((ξ : IsonormalL2 ζ P) : Lp ℝ 2 P) U → HasDivergence ζ P U γ →
          (ornsteinUhlenbeckGenerator hζ ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ -γ ω := by
  exact Kallenberg.Internal.MalliavinCalculus.mem_domain_ornsteinUhlenbeckGenerator_iff_hasDivergence hζ

end Kallenberg
