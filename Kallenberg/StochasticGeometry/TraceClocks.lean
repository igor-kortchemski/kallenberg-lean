/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.BracketOrder
public import Kallenberg.Internal.StochasticGeometry.ClockRecovery
public import Kallenberg.Internal.StochasticGeometry.FlatClock
public import Kallenberg.Internal.StochasticGeometry.GradientBox
public import Kallenberg.Internal.StochasticGeometry.GradientFlow
public import Kallenberg.Internal.StochasticGeometry.IsotropicClock
public import Kallenberg.Internal.StochasticGeometry.OrthogonalProbes
public import Kallenberg.Internal.StochasticGeometry.TraceFreeSpan
public import Kallenberg.Internal.StochasticGeometry.TraceIdentity
public import Kallenberg.Internal.StochasticGeometry.TraceTensor
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators

/-! # Isotropic martingales, their rate and their clock

[kallenberg2021], 35.22. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Checks: the clock of an isotropic martingale -/

section ChecksClock

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsRateProcess` in the flat case: in `ℝ^d`, with `d ≥ 1`, it is the rate process of
Chapter 19. -/
theorem isRateProcess_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d) {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C T : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsRateProcess (euclideanMetric (EuclideanSpace ℝ (Fin d))) 𝓕 P M T ↔ Indistinguishable P T C := by
  exact Kallenberg.Internal.StochasticGeometry.isRateProcess_euclideanMetric_iff h𝓕 hd hM

/-- Check of `IsTraceClock` in the flat case: in `ℝ^d`, with `d ≥ 1`, the only clock of an isotropic
martingale is its rate process of Chapter 19. -/
theorem isTraceClock_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d) {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C T : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsTraceClock (euclideanMetric (EuclideanSpace ℝ (Fin d))) 𝓕 P M T ↔ Indistinguishable P T C := by
  exact Kallenberg.Internal.StochasticGeometry.isTraceClock_euclideanMetric_iff h𝓕 hd hM

end ChecksClock

/-! ### Isotropic martingales -/

section Isotropic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In [kallenberg2021], Theorem 35.22, (i) ⇔ (ii), a martingale `M` for a connection `D` in the
Riemannian manifold `(S, ρ)` is isotropic if and only if `b[M] = (tr b)(M) · T` for every smooth
bilinear form `b`, with one increasing process `T`. The right-hand side is the finite-variation
integral against `T`. It is not needed that `D` is the Riemannian connection of `ρ`. The dimension
can be `0`: then `M` is almost surely constant in time and both conditions hold. -/
theorem isIsotropicMartingale_iff_exists_isTraceClock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsConnectionMartingale D 𝓕 P M) : IsIsotropicMartingale ρ D 𝓕 P M ↔ ∃ T : ℝ≥0 → Ω → ℝ, IsTraceClock ρ 𝓕 P M T := by
  exact Kallenberg.Internal.StochasticGeometry.isIsotropicMartingale_iff_exists_isTraceClock h𝓕 ρ hM

/-- [kallenberg2021], Theorem 35.22 (iii), first formula: in positive dimension `n` the process `T`
of condition (ii) is `n⁻¹ ρ[M]`. So it is unique up to indistinguishability, and almost surely
continuous. In dimension `0` every increasing process satisfies (ii), and the formula has no
meaning. -/
theorem IsIsotropicMartingale.isTraceClock_iff_isRateProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hE : 0 < Module.finrank ℝ E) {ρ : SmoothRiemannianMetric I S}
    {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) (T : ℝ≥0 → Ω → ℝ) :
    IsTraceClock ρ 𝓕 P M T ↔ IsRateProcess ρ 𝓕 P M T := by
  exact Kallenberg.Internal.StochasticGeometry.IsIsotropicMartingale_isTraceClock_iff_isRateProcess h𝓕 hE hM T

end Isotropic

end Kallenberg
