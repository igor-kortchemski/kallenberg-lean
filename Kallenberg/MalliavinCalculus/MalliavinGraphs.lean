/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Definitions: smooth cylinders, the derivative and the divergence as graphs

[kallenberg2021], 21.1 to 21.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace MeasureTheory

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A smooth cylinder variable.  The dimension may be zero, and `f` itself need not be bounded. -/
def IsSmoothCylinder (ζ : H → Ω → ℝ) (ξ : Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (h : Fin n → H) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ 1 f ∧ (∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) ∧
      ξ = (fun ω ↦ f (fun i ↦ ζ (h i) ω))

/-- A pair in the smooth-cylinder derivative graph. Both the variable and the proposed derivative
are given by the same representation; no uniqueness of that representation is built into the
definition. -/
def IsSmoothCylinderDerivative (ζ : H → Ω → ℝ) (ξ : Ω → ℝ) (U : Ω → H) : Prop :=
  ∃ (n : ℕ) (h : Fin n → H) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ 1 f ∧ (∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) ∧
      ξ = (fun ω ↦ f (fun i ↦ ζ (h i) ω)) ∧
      U = (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ζ (h j) ω) • h i)

/-- `U` is an `L^p` Malliavin derivative of `ξ`: the pair is an `L^p` limit of pairs in the
smooth-cylinder graph. Sequences are indexed by `ℕ`, starting at zero. -/
def HasMalliavinDerivative (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞)
    (ξ : Ω → ℝ) (U : Ω → H) : Prop :=
  MemGaussianLp ζ ξ p P ∧ MemGaussianLp ζ U p P ∧
    ∃ ξs : ℕ → Ω → ℝ, ∃ Us : ℕ → Ω → H,
      (∀ n, IsSmoothCylinderDerivative ζ (ξs n) (Us n)) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξs n ω - ξ ω) p P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ Us n ω - U ω) p P) atTop (𝓝 0)

/-- A sequentially closed linear relation between real and `H`-valued `L^p` random elements. -/
def IsClosedLinearMalliavinRelation (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞)
    (R : (Ω → ℝ) → (Ω → H) → Prop) : Prop :=
  (∀ ξ U, R ξ U → MemGaussianLp ζ ξ p P ∧
      MemGaussianLp ζ U p P) ∧
    R (0 : Ω → ℝ) (0 : Ω → H) ∧
    (∀ a b ξ η U V, R ξ U → R η V →
      R (fun ω ↦ a * ξ ω + b * η ω) (fun ω ↦ a • U ω + b • V ω)) ∧
    ∀ (ξs : ℕ → Ω → ℝ) (Us : ℕ → Ω → H) (ξ : Ω → ℝ) (U : Ω → H),
      (∀ n, R (ξs n) (Us n)) →
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξs n ω - ξ ω) p P) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ Us n ω - U ω) p P) atTop (𝓝 0) → R ξ U

/-- The chain rule for a relation between random elements, for every finite dimension and every
differentiable function with bounded first partial derivatives; the derivatives need not be
continuous. -/
def SatisfiesMalliavinChainRule (R : (Ω → ℝ) → (Ω → H) → Prop) : Prop :=
  ∀ {n : ℕ} (ξ : Fin n → Ω → ℝ) (U : Fin n → Ω → H) (f : (Fin n → ℝ) → ℝ),
    Differentiable ℝ f → (∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) →
    (∀ i, R (ξ i) (U i)) →
    R (fun ω ↦ f (fun i ↦ ξ i ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ξ j ω) • U i ω)

/-- The requirements on a derivative operator in [kallenberg2021], Theorem 21.1: it is closed and
linear, single-valued up to almost sure equality, gives the Gaussian coordinates their derivatives,
and satisfies the chain rule. -/
def SatisfiesMalliavinAxioms (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞)
    (R : (Ω → ℝ) → (Ω → H) → Prop) : Prop :=
  IsClosedLinearMalliavinRelation ζ P p R ∧
    (∀ (ξ η : Ω → ℝ) (U V : Ω → H), R ξ U → R η V → ξ =ᵐ[P] η → U =ᵐ[P] V) ∧
    (∀ h, R (ζ h) (fun _ ↦ h)) ∧ SatisfiesMalliavinChainRule R

/-- `Y` has divergence `γ` when the derivative/divergence duality holds on the whole `L²` derivative
graph. -/
def HasDivergence (ζ : H → Ω → ℝ) (P : Measure Ω) (Y : Ω → H) (γ : Ω → ℝ) : Prop :=
  MemGaussianLp ζ Y 2 P ∧ MemGaussianLp ζ γ 2 P ∧
    ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
      ∫ ω, inner ℝ (U ω) (Y ω) ∂P = ∫ ω, ξ ω * γ ω ∂P

/-- A smooth `H`-valued random element: a finite sum of smooth scalar cylinders times fixed vectors.
-/
def IsSmoothHilbertValued (ζ : H → Ω → ℝ) (Y : Ω → H) : Prop :=
  ∃ (n : ℕ) (ξ : Fin n → Ω → ℝ) (h : Fin n → H),
    (∀ i, IsSmoothCylinder ζ (ξ i)) ∧ Y = (fun ω ↦ ∑ i, ξ i ω • h i)

/-- A smooth `K`-valued variable together with its derivative in the completed Hilbert tensor
product `H ⊗ K`. -/
def IsSmoothHilbertValuedDerivative {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (ζ : H → Ω → ℝ) (Y : Ω → K) (W : Ω → UniformSpace.Completion (H ⊗[ℝ] K)) : Prop :=
  ∃ (n : ℕ) (ξ : Fin n → Ω → ℝ) (U : Fin n → Ω → H) (k : Fin n → K),
    (∀ i, IsSmoothCylinderDerivative ζ (ξ i) (U i)) ∧
      Y = (fun ω ↦ ∑ i, ξ i ω • k i) ∧
      W = (fun ω ↦ ∑ i, ((U i ω ⊗ₜ[ℝ] k i : H ⊗[ℝ] K) : UniformSpace.Completion (H ⊗[ℝ] K)))

/-- The `L^p` closure of the smooth Hilbert-valued derivative graph. This is the interface for
derivatives of `K`-valued variables; no identification with product-measure `L^p` is made except
when separately proved. -/
def HasMalliavinDerivativeHilbertValued {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞) (Y : Ω → K)
    (W : Ω → UniformSpace.Completion (H ⊗[ℝ] K)) : Prop :=
  MemGaussianLp ζ Y p P ∧ MemGaussianLp ζ W p P ∧
    ∃ Ys : ℕ → Ω → K, ∃ Ws : ℕ → Ω → UniformSpace.Completion (H ⊗[ℝ] K),
      (∀ n, IsSmoothHilbertValuedDerivative ζ (Ys n) (Ws n)) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ Ys n ω - Y ω) p P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ Ws n ω - W ω) p P) atTop (𝓝 0)

end
end MeasureTheory
