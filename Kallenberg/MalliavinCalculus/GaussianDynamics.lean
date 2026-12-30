/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.Internal.MalliavinCalculus.FieldResidual
public import Kallenberg.Internal.MalliavinCalculus.GeneratorGraph
public import Kallenberg.Internal.MalliavinCalculus.HermiteMode
public import Kallenberg.Internal.MalliavinCalculus.QuadraticGradient
public import Kallenberg.Internal.MalliavinCalculus.SpectralFlow
public import Kallenberg.Internal.MalliavinCalculus.SpectralPieces
public import Kallenberg.Internal.MalliavinCalculus.StationaryLift
public import Kallenberg.MalliavinCalculus.IntegralGradients

/-! # Ornstein–Uhlenbeck fields, their semigroup and their generator

[kallenberg2021], 21.23, 21.24, 21.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Checks of the definitions -/

/-- Check of `IsOrnsteinUhlenbeckField`: at each time the field is an isonormal process on `H`. -/
theorem isIsonormal_of_isOrnsteinUhlenbeckField {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    IsIsonormal (X t) P := by
  exact Kallenberg.Internal.MalliavinCalculus.isIsonormal_of_isOrnsteinUhlenbeckField hX t

/-- [kallenberg2021], formula (9) of Chapter 21: `X_t = e^{-t} X_0 + √(1 - e^{-2t}) ζ'`, where `ζ'`
is an isonormal process independent of `X_0`. For `t = 0` the equation holds for every `ζ'`, and one
can take the process obtained in this way at time `1`. -/
theorem exists_isIsonormal_indep_of_isOrnsteinUhlenbeckField {X : ℝ≥0 → H → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    ∃ ζ' : H → Ω → ℝ, IsIsonormal ζ' P ∧ Indep (processMeasurableSpace ζ') (processMeasurableSpace (X 0)) P ∧
      ∀ h, X t h =ᵐ[P] fun ω ↦ Real.exp (-(t : ℝ)) * X 0 h ω + √(1 - Real.exp (-(2 * t : ℝ))) * ζ' h ω := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isIsonormal_indep_of_isOrnsteinUhlenbeckField hX t

/-- [kallenberg2021], before Theorem 21.23, existence: every isonormal process `ζ` with measurable
coordinates is, on an extension `π : Ω' → Ω` of the probability space, the value at time `0` of an
Ornstein--Uhlenbeck field with the book's time set `ℝ`. Its restriction to `t ≥ 0` satisfies
`IsOrnsteinUhlenbeckField`. -/
theorem exists_ornsteinUhlenbeckField_extension {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (X : ℝ → H → Ω' → ℝ),
      Function.Surjective π ∧ MeasurePreserving π P' P ∧
      (∀ t h, Measurable (X t h)) ∧ (∀ h ω, X 0 h ω = ζ h (π ω)) ∧
      IsGaussianProcess (fun p : ℝ × H ↦ X p.1 p.2) P' ∧ (∀ t h, ∫ ω, X t h ω ∂P' = 0) ∧
      (∀ s t h k, cov[X s h, X t k; P'] = Real.exp (-|t - s|) * inner ℝ h k) ∧
      IsOrnsteinUhlenbeckField (fun t : ℝ≥0 ↦ X t) P' := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_ornsteinUhlenbeckField_extension hζ hζm

/-- Check of `isonormalChaosProjection`: `J_n ξ` is in the homogeneous chaos of order `n`, and
`ξ = ∑ J_n ξ` in `L²`. Since the chaos spaces are orthogonal, this determines every `J_n ξ`. -/
theorem isonormalChaosProjection_mem_and_hasSum {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (∀ n, isonormalChaosProjection hζ n ξ ∈ isonormalHomogeneousChaos hζ n) ∧
      HasSum (fun n ↦ isonormalChaosProjection hζ n ξ) ξ := by
  exact Kallenberg.Internal.MalliavinCalculus.isonormalChaosProjection_mem_and_hasSum hζ ξ

/-- Check of `isonormalChaosProjection`: on `L²(ζ)` it agrees with the orthogonal projection of all
of `L²(P)` on the homogeneous chaos of order `n`. -/
theorem coe_isonormalChaosProjection {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ n ξ : Lp ℝ 2 P) =
      chaosProjection hζ n (ξ : Lp ℝ 2 P) := by
  exact Kallenberg.Internal.MalliavinCalculus.coe_isonormalChaosProjection hζ n ξ

/-- Check of `isonormalChaosProjection`: the projection of order zero is the expectation. -/
theorem isonormalChaosProjection_zero {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ 0 ξ : Lp ℝ 2 P) =ᵐ[P] fun _ ↦ ∫ ω, (ξ : Lp ℝ 2 P) ω ∂P := by
  exact Kallenberg.Internal.MalliavinCalculus.isonormalChaosProjection_zero hζ ξ

/-- Check of `ornsteinUhlenbeckSemigroup`: the defining series converges in `L²` to `T_t ξ`, for
every `t ≥ 0`. -/
theorem hasSum_ornsteinUhlenbeckSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (t : ℝ≥0) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ)
      (ornsteinUhlenbeckSemigroup hζ t ξ) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSum_ornsteinUhlenbeckSemigroup hζ t ξ

/-- [kallenberg2021], after Theorem 21.23: the operators `T_t` form a contraction semigroup on
`L²(ζ)`. It is strongly continuous at `0`. -/
theorem ornsteinUhlenbeckSemigroup_isContractionSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ornsteinUhlenbeckSemigroup hζ 0 = ContinuousLinearMap.id ℝ (IsonormalL2 ζ P) ∧
      (∀ s t, ornsteinUhlenbeckSemigroup hζ (s + t) =
        ornsteinUhlenbeckSemigroup hζ s ∘L ornsteinUhlenbeckSemigroup hζ t) ∧
      (∀ t, ‖ornsteinUhlenbeckSemigroup hζ t‖ ≤ 1) ∧
      ∀ ξ, Tendsto (fun t ↦ ornsteinUhlenbeckSemigroup hζ t ξ) (𝓝 0) (𝓝 ξ) := by
  exact Kallenberg.Internal.MalliavinCalculus.ornsteinUhlenbeckSemigroup_isContractionSemigroup hζ

/-- Check of `ornsteinUhlenbeckGenerator`: its graph is given by the convergence in `L²` of the
difference quotients. -/
theorem mem_graph_ornsteinUhlenbeckGenerator_iff_tendsto {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ η : IsonormalL2 ζ P) :
    (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t ξ - ξ)) (𝓝[>] 0) (𝓝 η) := by
  exact Kallenberg.Internal.MalliavinCalculus.mem_graph_ornsteinUhlenbeckGenerator_iff_tendsto hζ ξ η

/-- Check of `HasOrnsteinUhlenbeckGenerator`: on classes, it is the graph of the generator. -/
theorem hasOrnsteinUhlenbeckGenerator_coe_iff {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ η : IsonormalL2 ζ P) :
    HasOrnsteinUhlenbeckGenerator hζ (ξ : Lp ℝ 2 P) (η : Lp ℝ 2 P) ↔
      (ξ, η) ∈ (ornsteinUhlenbeckGenerator hζ).graph := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_coe_iff hζ ξ η

/-- Check of `HasOrnsteinUhlenbeckGenerator`: the Hermite polynomial of order `n` of a unit
coordinate is an eigenvector, with eigenvalue `-n`. For `n = 0` it is the constant `1`, and for
`n = 1` the coordinate `ζ h`. -/
theorem hasOrnsteinUhlenbeckGenerator_hermiteReal {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H} (hh : ‖h‖ = 1) (n : ℕ) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ (Polynomial.hermiteReal n).eval (ζ h ω))
      (fun ω ↦ -(n : ℝ) * (Polynomial.hermiteReal n).eval (ζ h ω)) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_hermiteReal hζ hh n

/-- Check of `HasSecondMalliavinDerivative`: the product of two coordinates has the first derivative
`ζ k • h + ζ h • k` and the constant second derivative `k ⊗ h + h ⊗ k`, in `L^p` for every finite
`p ≥ 1`. -/
theorem hasSecondMalliavinDerivative_coordinate_mul {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp : p ≠ ∞) (h k : H) :
    HasSecondMalliavinDerivative ζ P p (fun ω ↦ ζ h ω * ζ k ω) (fun ω ↦ ζ k ω • h + ζ h ω • k)
      (fun _ ↦ ((k ⊗ₜ[ℝ] h + h ⊗ₜ[ℝ] k : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSecondMalliavinDerivative_coordinate_mul hζ hp₁ hp h k

end Kallenberg
