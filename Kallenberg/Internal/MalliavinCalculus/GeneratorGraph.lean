/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.MalliavinCalculus.IntegralGradients
import Kallenberg.Feller.Operators

/-! # Auxiliary results: Right generator graph on representatives

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The graph of the Ornstein--Uhlenbeck generator is characterized by convergence of the difference
quotients. -/
theorem GeneratorGraph.limit {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ η : IsonormalL2 ζ P) :
    (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t ξ - ξ))
        (𝓝[>] 0) (𝓝 η) := by
  rw [ornsteinUhlenbeckGenerator, Kallenberg.mem_graph_semigroupGenerator_iff]

/-- The Ornstein--Uhlenbeck generator on representatives agrees with the graph of the generator on
`L²(ζ)`. -/
theorem GeneratorGraph.coe {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ η : IsonormalL2 ζ P) :
    HasOrnsteinUhlenbeckGenerator hζ (ξ : Lp ℝ 2 P) (η : Lp ℝ 2 P) ↔
      (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have hx' : x = ξ := Subtype.ext (Lp.ext hx)
    have hy' : y = η := Subtype.ext (Lp.ext hy)
    simpa [hx', hy'] using hxy
  · intro h
    exact ⟨ξ, η, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl, h⟩

/-- Check of `ornsteinUhlenbeckGenerator`: its graph is given by the convergence in `L²` of the
difference quotients. -/
theorem mem_graph_ornsteinUhlenbeckGenerator_iff_tendsto {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ η : IsonormalL2 ζ P) :
    (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t ξ - ξ))
        (𝓝[>] 0) (𝓝 η) :=
  GeneratorGraph.limit hζ ξ η

/-- Check of `HasOrnsteinUhlenbeckGenerator`: on classes, it is the graph of the generator. -/
theorem hasOrnsteinUhlenbeckGenerator_coe_iff {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ η : IsonormalL2 ζ P) :
    HasOrnsteinUhlenbeckGenerator hζ (ξ : Lp ℝ 2 P) (η : Lp ℝ 2 P) ↔
      (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph :=
  GeneratorGraph.coe hζ ξ η

end

end Kallenberg.Internal.MalliavinCalculus
