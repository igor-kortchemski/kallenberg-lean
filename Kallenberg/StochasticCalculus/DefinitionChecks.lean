/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.TimeChangeChecks

/-! # Checks of stochastic calculus definitions

[kallenberg2021], Chapter 18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions that need no filtration or no completeness -/

section FreeChecks

/-- Check of `partialDeriv`: for a differentiable function, it is the derivative in the coordinate
`i`, the others being fixed. For a function of class `C²`, the second derivatives are symmetric. -/
theorem partialDeriv_spec {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    (∀ (x : Fin d → ℝ) (i : Fin d), DifferentiableAt ℝ f x →
      partialDeriv i f x = deriv (fun h ↦ f (Function.update x i h)) (x i)) ∧
      (ContDiff ℝ 2 f → ∀ (x : Fin d → ℝ) (i j : Fin d),
        partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x) := by
  exact Kallenberg.Internal.StochasticCalculus.partialDeriv_spec

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Check of `firstExitTime`: before this time the path is in `D`. If the path is continuous and `D`
is open, then at this time, if it is finite, the path is not in `D`. -/
theorem firstExitTime_spec {d : ℕ} (X : ℝ≥0 → Ω → Fin d → ℝ) (D : Set (Fin d → ℝ)) (ω : Ω) :
    (∀ t : ℝ≥0, t < firstExitTime X D ω → X t ω ∈ D) ∧
      (IsOpen D → (Continuous fun t ↦ X t ω) → ∀ t : ℝ≥0, firstExitTime X D ω = t → X t ω ∉ D) := by
  exact Kallenberg.Internal.StochasticCalculus.firstExitTime_spec X D ω

/-- Check of `IsTimeChangeContinuous`: the condition is that `X` is constant on `[0, τ_0]` and on
`[τ_{s-}, τ_s]` for `s > 0`, where `τ_{s-}` is the left limit. Every continuous process is
`τ`-continuous for `τ_s = s`. -/
theorem isTimeChangeContinuous_iff {P : Measure Ω} {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ ω, Monotone fun s ↦ τ s ω)
    (X : ℝ≥0 → Ω → ℝ) :
    (IsTimeChangeContinuous P τ X ↔ ∀ᵐ ω ∂P, (Continuous fun t ↦ X t ω) ∧ (∀ u ≤ τ 0 ω, X u ω = X 0 ω) ∧
      ∀ s, 0 < s → ∀ u ∈ Set.Icc (Function.leftLim (fun r ↦ τ r ω) s) (τ s ω), X u ω = X (τ s ω) ω) ∧
      ((∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) → IsTimeChangeContinuous P (fun s _ ↦ s) X) := by
  exact Kallenberg.Internal.StochasticCalculus.isTimeChangeContinuous_iff hτ X

/-- Check of `IsParamProgressive`: every section is progressive, and a process that does not depend
on the parameter is progressive in this sense if it is progressive. -/
theorem isParamProgressive_spec {S : Type*} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} :
    (∀ V : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 V → ∀ s, IsStronglyProgressive 𝓕 (V s)) ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V → IsParamProgressive 𝓕 fun _ : S ↦ V := by
  exact Kallenberg.Internal.StochasticCalculus.isParamProgressive_spec

end FreeChecks

end Kallenberg

