/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.GeneratorProduct
public import Kallenberg.Internal.MalliavinCalculus.SecondDomain

/-! # Auxiliary results: Recursive chain rule

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

A variable with two Malliavin derivatives in `L⁴` is in the domain of the Ornstein--Uhlenbeck
generator, and its first derivative is in `L⁴`. So the second order chain rule for variables of the
domain with a derivative in `L⁴` applies. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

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
            ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) :=
  ⟨fun i ↦ SecondDomain.exists_generator hζ (by norm_num) (hξ i),
    fun _ hη ↦ GeneratorProduct.comp hζ (fun i ↦ (hξ i).1) hη hf hf₁ hf₂⟩

end Kallenberg.Internal.MalliavinCalculus
