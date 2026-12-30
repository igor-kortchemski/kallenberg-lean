/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.ChaosTests
public import Kallenberg.Internal.MalliavinCalculus.CreationPairing
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.MalliavinCalculus.GradientSeries
public import Kallenberg.Internal.MalliavinCalculus.KernelGradient
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
public import Kallenberg.Internal.MalliavinCalculus.WickGradient
public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators

/-! # Derivatives of multiple integrals and the domain of the derivative

[kallenberg2021], 21.7, 21.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

/-! ### Integrals of kernels, processes of integrals, chaos projections -/

namespace Kallenberg

/-! ### Theorem 21.7: derivative of a multiple integral -/

section MultipleIntegralDerivative

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- At order zero in the Wiener--Itô setting of [kallenberg2021], Theorem 21.7, the integral is
constant and its `L²` Malliavin derivative is zero. -/
theorem hasMalliavinDerivative_multipleWienerItoIntegral_zero {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (f : HilbertTensorPower H 0) :
    HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral 0 f) (0 : Ω → H) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_multipleWienerItoIntegral_zero hζ f

/-- [kallenberg2021], Theorem 21.7, for an isonormal process on any real Hilbert space and a tensor
`f` that need not be symmetric. The integral of order `n + 1` is differentiable. The inner product
of its derivative with `h` is `n + 1` times the integral of order `n` of the contraction with `h` of
the symmetrization of `f`. The mean squared norm of the derivative is `n + 1` times that of the
integral. -/
theorem exists_hasMalliavinDerivative_multipleWienerItoIntegral {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ)
    (f : HilbertTensorPower H (n + 1)) :
    ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) f) U ∧
      (∀ h : H, (fun ω ↦ inner ℝ (U ω) h) =ᵐ[P] fun ω ↦
        ((n : ℝ) + 1) * hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization f)) ω) ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ((n + 1).factorial * ‖symmetrization f‖ ^ 2) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasMalliavinDerivative_multipleWienerItoIntegral hζ n f

/-- [kallenberg2021], Theorem 21.7, with `n + 1` for the order `n ≥ 1` of the book. Let `f` be a
symmetric kernel in `L²(μⁿ⁺¹)`. Its integral is differentiable. For every process version `U` of the
derivative and almost every `t`, `U t` is almost surely `n + 1` times the integral of order `n` of
the section `f(·, t)`. The mean squared norm of the derivative is `n + 1` times that of the
integral, that is, `(n + 1) (n + 1)!` times the squared norm of `f`. -/
theorem hasMalliavinDerivativeProcess_kernelIntegral {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) (hfs : IsSymmetricKernel μ f) :
    (∃ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U) ∧
      ∀ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U →
        (∀ᵐ t ∂μ, U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) ω) ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) = ((n : ℝ) + 1) * ‖hζ.kernelIntegral f‖ ^ 2 ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) =
          ((n : ℝ) + 1) * ((n + 1).factorial * ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeProcess_kernelIntegral hζ hf hfs

end MultipleIntegralDerivative

/-! ### Corollary 21.8: the derivative and the chaos decomposition -/

section DerivativeChaos

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- In [kallenberg2021], Corollary 21.8 (i), a variable `ξ` of `L²(ζ)` has an `L²` Malliavin
derivative if and only if `∑ₙ n ‖Jₙ ξ‖²` converges. Every `Jₙ ξ` has a derivative `V n`, with
`E ‖V n‖² = n ‖Jₙ ξ‖²`. For (ii) and (iii), if `U` is the derivative of `ξ`, then `U = ∑ₙ V n` in
`L²(P; H)` and `E ‖U‖² = ∑ₙ n ‖Jₙ ξ‖²`. The term at `n = 0` is zero. Derivatives are taken as
classes in `L²(P; H)`. -/
theorem exists_hasMalliavinDerivative_iff_summable_chaosProjection {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ((∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U) ↔
        Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
      ∃ V : ℕ → Lp H 2 P,
        (∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n (ξ : Lp ℝ 2 P)) (V n)) ∧
        (∀ n, ‖V n‖ ^ 2 = (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
        ∀ U : Lp H 2 P, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U →
          HasSum V U ∧ HasSum (fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) (‖U‖ ^ 2) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasMalliavinDerivative_iff_summable_chaosProjection hζ ξ

end DerivativeChaos

/-! ### Theorem 21.29: derivative of an Itô integral -/

section ItoDerivative

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

end ItoDerivative

end Kallenberg
