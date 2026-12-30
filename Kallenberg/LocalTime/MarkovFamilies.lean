/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.CanonicalFellerMarkovLaws

/-! # The Markov family of a Feller process

[kallenberg2021], Chapter 29. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: Markov families -/

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The canonical laws of a Feller process are a Markov family on `S ∪ {∞}`, for the
right-continuous filtration, and `terminalTime` is a lifetime for it. -/
theorem isMarkovFamily_and_isTerminalTime_of_isFellerFamily (hQ : IsFellerFamily T Q) :
    IsMarkovFamily (fun t (ω : FellerPath S) ↦ ω.1 t) (fellerFiltration S) FellerPath.shift Q ∧
      IsTerminalTime (fellerFiltration S) FellerPath.shift fun ω : FellerPath S ↦ terminalTime ω.1 := by
  exact Kallenberg.Internal.LocalTime.isMarkovFamily_and_isTerminalTime_of_isFellerFamily hQ

end Feller

end Kallenberg

