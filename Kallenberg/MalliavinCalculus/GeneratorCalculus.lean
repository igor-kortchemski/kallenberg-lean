/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.CylinderGenerator
public import Kallenberg.Internal.MalliavinCalculus.GaussianObstruction
public import Kallenberg.Internal.MalliavinCalculus.GeneratorProduct
public import Kallenberg.Internal.MalliavinCalculus.HilbertCompletion
public import Kallenberg.Internal.MalliavinCalculus.NormalExample
public import Kallenberg.Internal.MalliavinCalculus.Oscillation
public import Kallenberg.Internal.MalliavinCalculus.SecondChain
public import Kallenberg.Internal.MalliavinCalculus.SecondDomain

/-! # The Ornstein–Uhlenbeck generator as a second-order operator

[kallenberg2021], 21.26, 21.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Theorem 21.26: the generator as an elliptic operator -/

/-- For the generator formula of [kallenberg2021], Theorem 21.26, let `ξ = f (ζ h_1, …, ζ h_n)`,
where `f` is `C²` with bounded first partial derivatives. Write `z = (ζ h_1, …, ζ h_n)` and suppose
each `∂ᵢ∂ⱼ f(z)` is square integrable, for instance bounded. Then `ξ` is in the domain of `L`, with
`L ξ = ∑_{i,j} ∂ᵢ∂ⱼ f(z) ⟨h_i, h_j⟩ - ∑_i ∂ᵢ f(z) ζ h_i`. Being `C¹` with bounded first partial
derivatives is insufficient by itself for membership in the domain, see
`exists_isSmoothCylinder_not_exists_hasOrnsteinUhlenbeckGenerator`. -/
theorem hasOrnsteinUhlenbeckGenerator_cylinder {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → H)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hf₂ : ∀ i j, MemLp (fun ω ↦ partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω)) 2 P) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ζ (h l) ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω) * inner ℝ (h i) (h j) -
        ∑ i, partialDeriv i f (fun l ↦ ζ (h l) ω) * ζ (h i) ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_cylinder hζ h hf hf₁ hf₂

/-- The standard normal space gives a counterexample for [kallenberg2021], Theorem 21.26, without
square integrability of the second derivative. For the isonormal process `ζ(h, x) = h x` with
measurable coordinates, the function `ξ(x) = ∫_0^x sin (e^{y²}) dy` is a smooth cylinder variable
outside the domain of `L`. It is infinitely differentiable with derivative bounded by `1`, and its
second derivative `2 x e^{x²} cos (e^{x²})` is not square integrable. -/
theorem exists_isSmoothCylinder_not_exists_hasOrnsteinUhlenbeckGenerator :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))
    ∃ hζ : IsIsonormal ζ (gaussianReal 0 1), (∀ h, Measurable (ζ h)) ∧ ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      (∀ x, ‖deriv ξ x‖ ≤ 1) ∧ IsSmoothCylinder ζ ξ ∧ ¬ ∃ η : ℝ → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isSmoothCylinder_not_exists_hasOrnsteinUhlenbeckGenerator

/-- For any isonormal process `ζ` on a space `H` with a unit vector `h`, the variable `F (ζ h)` is a
smooth cylinder variable outside the domain of `L`. The function `F(x) = ∫_0^x sin (e^{y²}) dy` is
infinitely differentiable with derivative bounded by `1`. This gives a counterexample for
[kallenberg2021], Theorem 21.26, without square integrability of the second derivatives, including
when `ζ` is the initial value of an Ornstein--Uhlenbeck field. -/
theorem isSmoothCylinder_and_not_exists_hasOrnsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H} (hh : ‖h‖ = 1) :
    let ξ : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..ζ h ω, Real.sin (Real.exp (y ^ 2))
    IsSmoothCylinder ζ ξ ∧ ¬ ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  exact Kallenberg.Internal.MalliavinCalculus.isSmoothCylinder_and_not_exists_hasOrnsteinUhlenbeckGenerator hζ hh

/-! ### Corollary 21.27: the second order chain rule -/

/-- Around [kallenberg2021], Corollary 21.27: for `p ≥ 2`, a variable with two Malliavin derivatives
in `L^p` is in the domain of `L`. So the terms `L ξ_i` of the corollary exist. -/
theorem exists_hasOrnsteinUhlenbeckGenerator_of_hasSecondMalliavinDerivative {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {p : ℝ≥0∞} (hp : 2 ≤ p) {ξ : Ω → ℝ} {U : Ω → H} {W : Ω → UniformSpace.Completion (H ⊗[ℝ] H)}
    (hξ : HasSecondMalliavinDerivative ζ P p ξ U W) :
    ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasOrnsteinUhlenbeckGenerator_of_hasSecondMalliavinDerivative hζ hp hξ

/-- Generalization of [kallenberg2021], Corollary 21.27: the second order chain rule for variables
`ξ_i` in the domain of `L` with a Malliavin derivative in `L⁴`. No second derivative is needed. The
dimension may be zero. -/
theorem hasOrnsteinUhlenbeckGenerator_comp_of_hasMalliavinDerivative {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    {ξ η : Fin n → Ω → ℝ} {U : Fin n → Ω → H} (hξ : ∀ i, HasMalliavinDerivative ζ P 4 (ξ i) (U i))
    (hη : ∀ i, HasOrnsteinUhlenbeckGenerator hζ (ξ i) (η i)) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) (hf₂ : ∃ C : ℝ, ∀ i j x, ‖partialDeriv i (partialDeriv j f) x‖ ≤ C) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ξ l ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ξ l ω) * inner ℝ (U i ω) (U j ω) +
        ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_comp_of_hasMalliavinDerivative hζ hξ hη hf hf₁ hf₂

/-- [kallenberg2021], Corollary 21.27: let `ξ_1, …, ξ_n` be in `𝒟_{2,4}`, and let `f` be `C²` with
bounded first and second partial derivatives; `f` itself need not be bounded. Then every `ξ_i` is in
the domain of `L`, and so is `f (ξ_1, …, ξ_n)`, with the second order chain rule for its image, for
all versions `η_i` of `L ξ_i`. -/
theorem hasOrnsteinUhlenbeckGenerator_chain_rule {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    {ξ : Fin n → Ω → ℝ} {U : Fin n → Ω → H} {W : Fin n → Ω → UniformSpace.Completion (H ⊗[ℝ] H)}
    (hξ : ∀ i, HasSecondMalliavinDerivative ζ P 4 (ξ i) (U i) (W i)) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) (hf₂ : ∃ C : ℝ, ∀ i j x, ‖partialDeriv i (partialDeriv j f) x‖ ≤ C) :
    (∀ i, ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ (ξ i) η) ∧
      ∀ η : Fin n → Ω → ℝ, (∀ i, HasOrnsteinUhlenbeckGenerator hζ (ξ i) (η i)) →
        HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ξ l ω))
          (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ξ l ω) * inner ℝ (U i ω) (U j ω) +
            ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasOrnsteinUhlenbeckGenerator_chain_rule hζ hξ hf hf₁ hf₂

end Kallenberg
