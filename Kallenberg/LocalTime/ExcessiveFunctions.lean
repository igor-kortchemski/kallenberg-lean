/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.KilledSemigroupPotentials

/-! # Killed transitions and excessive functions

[kallenberg2021], 29.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: Markov families -/

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-! ### 29.23: excessive functions are potentials -/

/-- Check of `killedTransition`: on `C₀(S)`, with `f(∞) = 0`, it is the semigroup `T` of the Feller
process. -/
theorem killedTransition_toOnePoint_eq (hQ : IsFellerFamily T Q) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t (fun y ↦ f.toOnePoint y) x = T t f x := by
  exact Kallenberg.Internal.LocalTime.killedTransition_toOnePoint_eq hQ t f x

/-- Check of `IsUniformlyExcessive`: for `α > 0` and a bounded, measurable `g ≥ 0` with `g(∞) = 0`,
the potential `U^α g(x) = ∫_0^∞ e^{-α t} E_x g(X_t) dt` is uniformly `α`-excessive. -/
theorem isUniformlyExcessive_integral (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α) {g : OnePoint S → ℝ≥0} (hg : Measurable g)
    (hb : ∃ C, ∀ x, g x ≤ C) (h0 : g OnePoint.infty = 0) :
    IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) α fun x ↦
      ∫ t : ℝ≥0, Real.exp (-(α * t)) * ∫ ω, (g (ω.1 t) : ℝ) ∂Q x ∂lebesgueNNReal := by
  exact Kallenberg.Internal.LocalTime.isUniformlyExcessive_integral hQ hα hg hb h0

end Feller

end Kallenberg

