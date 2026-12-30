/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.MalliavinCalculus.ChaosKernels

/-! # Definitions: ordered kernels and iterated Itô integrals

[kallenberg2021], 19.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u w

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Definitions -/

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 19.16: the kernel `f̂ = n! f̃ 1_{Δₙ}`, where `f̃` is the
symmetrization of `f` and `Δₙ` is the set of the points with `x₀ < x₁ < ⋯ < xₙ₋₁`. For `n = 0` and
`n = 1` it is `f`. -/
noncomputable def orderedKernel {T : Type*} [Preorder T] {n : ℕ} (f : (Fin n → T) → ℝ) : (Fin n → T) → ℝ :=
  {x | StrictMono x}.indicator fun x ↦ (n.factorial : ℝ) * symmetrizedKernel f x

/-- [kallenberg2021], Theorem 19.16: `ξ` is a version of the iterated Itô integral
`∫ dB_{xₙ₋₁} ⋯ ∫ dB_{x₁} ∫ V x dB_{x₀}` of a random function `V` of `n` times. The first variable is
integrated first, over the whole half-line.

For `n = 0` there is no integral. For `n + 1` variables, `V` is first replaced by a version `V'`:
for almost every `x`, `V' x = V x` almost surely, and `V'` is progressive in the first variable,
jointly with the other variables `s`. For almost every `s`, `W s` is the integral of
`t ↦ V' (t, s)`, and `ξ` is an iterated integral of `W`. On the exceptional null set of `s` the
values of `W` are arbitrary and do not matter. The existence of the versions is part of the notion.
It is meant for a Brownian motion `B`, since the null sets are those of Lebesgue measure. -/
def IsIteratedItoIntegral {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) :
    {n : ℕ} → ((Fin n → ℝ≥0) → Ω → ℝ) → (Ω → ℝ) → Prop
  | 0, V, ξ => ξ =ᵐ[P] V Fin.elim0
  | n + 1, V, ξ => ∃ (V' : (Fin (n + 1) → ℝ≥0) → Ω → ℝ) (W : (Fin n → ℝ≥0) → Ω → ℝ),
      IsParamProgressive 𝓕 (fun (s : Fin n → ℝ≥0) (t : ℝ≥0) ↦ V' (Fin.cons t s)) ∧
      (∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ lebesgueNNReal, V' x =ᵐ[P] V x) ∧
      (∀ᵐ s ∂Measure.pi fun _ : Fin n ↦ lebesgueNNReal,
        IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ t ↦ V' (Fin.cons t s)) (W s)) ∧
      IsIteratedItoIntegral 𝓕 P B W ξ

end MeasureTheory
