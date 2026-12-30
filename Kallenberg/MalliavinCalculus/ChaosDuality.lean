/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.DivergenceDomain
public import Kallenberg.Internal.MalliavinCalculus.Commutator
public import Kallenberg.Internal.MalliavinCalculus.DivergenceSeries
public import Kallenberg.Internal.MalliavinCalculus.SingleDivergence
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.ProcessExpansions

/-! # Divergence and derivatives of integral processes in terms of kernels

[kallenberg2021], 14.27, 21.15, 21.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

/-! ### Integrals of kernels, processes of integrals, chaos projections -/

namespace Kallenberg

/-! ### Theorem 21.15: the divergence and the chaos expansion -/

section DivergenceChaos

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- [kallenberg2021], Theorem 21.15, for one term of the expansion: the process `t ↦ ζⁿ f(·, t)` is
in the domain of the divergence. Its divergence is the integral of order `n + 1` of the
symmetrization of `f` in all its variables, the last one included. Its squared norm is `(n + 1)!`
times that of the symmetrization. No symmetry of `f` is assumed. -/
theorem hasDivergence_of_isKernelIntegralProcess (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    {Z : T → Ω → ℝ} (hZ : IsKernelIntegralProcess hζ f Z) :
    ∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y ∧ HasDivergence ζ P Y (hζ.kernelIntegral (symmetrizedKernel f)) ∧
      ‖hζ.kernelIntegral (symmetrizedKernel f)‖ ^ 2 =
        (n + 1).factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_of_isKernelIntegralProcess hζ hZ

/-- [kallenberg2021], Theorem 21.15. Let the process `X`, a version of `Y`, have the chaos expansion
`X_t = ∑ₙ ζⁿ fₙ(·, t)`. (i) `Y` is in the domain of the divergence if and only if the series
`∑ₙ (n + 1)! ‖f̃ₙ‖²` converges, where `f̃ₙ` is the symmetrization of `fₙ` in all its `n + 1`
variables. (ii), (iii) In that case the divergence `γ` is `∑ₙ ζⁿ⁺¹ f̃ₙ` in `L²(P)`, and its squared
norm is `∑ₙ (n + 1)! ‖f̃ₙ‖²`. By `hasDivergence_of_isKernelIntegralProcess`, the terms are the
divergences of the terms of the expansion of `X`. The divergence is taken as a class in `L²(P)`. -/
theorem exists_hasDivergence_iff_summable_symmetrizedKernel (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    ((∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ↔
        Summable fun n : ℕ ↦
          ((n + 1).factorial : ℝ) * ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) ∧
      ∀ γ : Lp ℝ 2 P, HasDivergence ζ P Y γ →
        HasSum (fun n : ℕ ↦ hζ.kernelIntegral (symmetrizedKernel (f n))) γ ∧
        HasSum (fun n : ℕ ↦
          ((n + 1).factorial : ℝ) * ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) (‖γ‖ ^ 2) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_iff_summable_symmetrizedKernel hζ hX hf

end DivergenceChaos

/-! ### Theorem 21.20: commutation of the derivative and the divergence -/

section Commutation

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- [kallenberg2021], Theorem 21.20. Let `X` be a process of the Sobolev class, with derivatives
`W t s = D_t X_s`. Assume that for almost every `t` the process `s ↦ D_t X_s` is in the domain of
the divergence (hypothesis (i)), with divergence `G t`, and that `G` is square integrable for
`μ ⊗ P` (hypothesis (ii)). Then `X` has a divergence, and every divergence `γ` of `X` has a
Malliavin derivative, with process version `X_t + G_t`. So for almost every `t`, almost surely,
`D_t (D^* X) = X_t + D^* (D_t X)`. -/
theorem hasMalliavinDerivativeProcess_divergence (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} {G : T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod P)) :
    (∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ∧
      ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X t ω + G t ω := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeProcess_divergence hζ hX hW hG

end Commutation

/-! ### Theorem 21.29: derivative of an Itô integral -/

section ItoDerivative

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

end ItoDerivative

end Kallenberg
