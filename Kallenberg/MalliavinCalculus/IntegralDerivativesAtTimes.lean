/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.SingularKernel
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # The derivative of a multiple integral at every time

[kallenberg2021], 21.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 21.7 (i): the derivative of a multiple integral at a fixed time -/

section MultipleIntegral

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A counterexample for the reading of [kallenberg2021], Theorem 21.7 (i), in which
`D_t ζ² f = 2 ζ f(·, t)` is required at every time for a given kernel representative. For any
isonormal process `ζ` on `L²([0, 1])`, take the measurable, pointwise symmetric, square-integrable
kernel `f (s, t) = (√(s + t))⁻¹` with `f (0, 0) = 0`. Its section at `t` is square integrable
exactly when `t ≠ 0`. Therefore no derivative process version `U` has both square integrability of
the section and the almost sure identity `U t = 2 ζ f(·, t)` for every `t`. The section condition is
explicit because Lean's kernel integral is `0` for a kernel outside `L²`. For every such derivative
version `U`, the extended `L²(P)` norm of `U t` tends to infinity as `t` tends to `0` along the
Lebesgue almost-everywhere filter. This divergence also holds for the derivative of the integral of
a kernel equal to `f` almost everywhere. Consequently no choice of `U 0` in `L²(P)` gives an `L²(P)`
limit at `0`. A derivative version exists by `hasMalliavinDerivativeProcess_kernelIntegral`, which
gives the formula for almost every `t`. -/
theorem exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral {ζ : Lp ℝ 2 (volume : Measure I) → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ∃ f : (Fin 2 → I) → ℝ, (∀ x, f x = (√((x 0 : ℝ) + x 1))⁻¹) ∧ Measurable f ∧
      MemLp f 2 (Measure.pi fun _ : Fin 2 ↦ volume) ∧ (∀ (p : Equiv.Perm (Fin 2)) (x : Fin 2 → I), f (x ∘ p) = f x) ∧
      (∀ t : I, MemLp (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin 1 ↦ volume) ↔ t ≠ 0) ∧
      ∀ U : I → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U →
        (¬ ∀ t : I, MemLp (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin 1 ↦ volume) ∧
          U t =ᵐ[P] fun ω ↦ 2 * hζ.kernelIntegral (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) ω) ∧
        Tendsto (fun t ↦ eLpNorm (U t) 2 P) (𝓝 0 ⊓ ae volume) (𝓝 ∞) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral hζ

/-- For [kallenberg2021], Theorem 21.7 (i), write `n + 1` for the positive order of integration. Let
`μ` be σ-finite, let `ζ` be isonormal on `L²(μ)`, and let `f` be a symmetric kernel in `L²(μⁿ⁺¹)`.
There are a kernel `f'`, equal to `f` almost everywhere, and a jointly measurable process version
`U` of the derivative of the integral of `f`. The kernel `f'` is measurable and symmetric at every
point. For every `t`, the section `f'(·, t)` is square integrable and `U t` is almost surely `n + 1`
times its integral of order `n`. For a kernel whose original section at `0` is outside `L²`, see
`exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral`. -/
theorem exists_hasMalliavinDerivativeProcess_forall_ae_eq_kernelIntegral {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) (hfs : IsSymmetricKernel μ f) :
    ∃ (f' : (Fin (n + 1) → T) → ℝ) (U : T → Ω → ℝ),
      f' =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] f ∧ Measurable f' ∧
      (∀ (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → T), f' (x ∘ p) = f' x) ∧
      Measurable (Function.uncurry U) ∧ HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U ∧
      ∀ t : T, MemLp (fun x : Fin n → T ↦ f' (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
        U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f' (Fin.snoc x t)) ω := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasMalliavinDerivativeProcess_forall_ae_eq_kernelIntegral hζ hf hfs

end MultipleIntegral

end Kallenberg
