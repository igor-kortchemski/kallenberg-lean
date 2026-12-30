/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.InverseLocalTime
public import Kallenberg.Internal.LocalTime.LocalTimePotential
public import Kallenberg.Internal.LocalTime.LocalTimeAtRegularPoints
public import Kallenberg.Internal.LocalTime.ProportionalLocalTimes

/-! # Local times at a point

[kallenberg2021], 29.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Theorem 29.24 (i) (Blumenthal and Getoor): a Feller process has a local time
at the point `a ∈ S` iff `a` is regular for itself. -/
theorem exists_isAdditiveLocalTime_iff_isRegularForItself (hQ : IsFellerFamily T Q) (a : S) :
    (∃ L : ℝ≥0 → FellerPath S → ℝ, IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
        (fun t ω ↦ ω.1 t) (a : OnePoint S) L) ↔
      IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S) := by
  exact Kallenberg.Internal.LocalTime.exists_isAdditiveLocalTime_iff_isRegularForItself hQ a

/-- [kallenberg2021], Theorem 29.24 (ii): two local times of a Feller process at the same point
`a ∈ S` are proportional: `L' = c L` almost surely, for a constant `c > 0` which is the same for all
starting points. -/
theorem exists_indistinguishable_mul_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q) {a : S} {L L' : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S) L)
    (hL' : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S)
      L') :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Indistinguishable (Q x) L' fun t ω ↦ c * L t ω := by
  exact Kallenberg.Internal.LocalTime.exists_indistinguishable_mul_of_isAdditiveLocalTime hQ hL hL'

/-- [kallenberg2021], Theorem 29.24 (iii): for a local time `L` of a Feller process at `a ∈ S`,
`U_L^1(x) = U_L^1(a) E_x e^{-τ_a} < ∞` for every `x`, where `τ_a = inf {t > 0 ; X_t = a}` and
`e^{-∞} = 0`. The state `x = ∞` is included. -/
theorem additivePotential_one_eq_mul_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q) {a : S} {L : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S) L)
    (x : OnePoint S) :
    additivePotential Q L 1 x = additivePotential Q L 1 a * ∫⁻ ω, ENNReal.ofReal
        (ENNReal.expNeg (timeToENNReal (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x ∧
      additivePotential Q L 1 x < ∞ := by
  exact Kallenberg.Internal.LocalTime.additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL x

end Kallenberg
