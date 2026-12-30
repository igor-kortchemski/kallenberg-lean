/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.PointHittingTimes

/-! # Points regular for themselves

[kallenberg2021], 29.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: Markov families -/

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-! ### 29.24: local time at a point -/

/-- [kallenberg2021], before Theorem 29.24: the point `a ∈ S` is regular for itself iff, almost
surely under `P_a`, the set `{t ≥ 0 ; X_t = a}` has no isolated point. -/
theorem isRegularForItself_iff_ae_preperfect (hQ : IsFellerFamily T Q) (a : S) :
    IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S) ↔
      ∀ᵐ ω ∂Q a, Preperfect {t | ω.1 t = (a : OnePoint S)} := by
  exact Kallenberg.Internal.LocalTime.isRegularForItself_iff_ae_preperfect hQ a

end Feller

end Kallenberg

