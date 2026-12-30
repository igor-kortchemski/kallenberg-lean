/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BesselLaws
public import Kallenberg.Internal.LocalTime.GaussianSquares
public import Kallenberg.Internal.LocalTime.RayKnight

/-! # Local times in the space variable and squared Bessel processes

[kallenberg2021], 29.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 29.17: the local time as a process in the level -/

section SpaceDependence

/-- Check of `IsSquaredBesselOnUnitInterval`: for every Brownian motion `W` in `ℝᵈ`, on any
probability space, the process `|W|²` on `[0, 1]` is a squared Bessel process of order `d`. -/
theorem isSquaredBesselOnUnitInterval_norm_sq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsBrownianVec W P) :
    IsSquaredBesselOnUnitInterval d (fun t ω ↦ ‖W (unitInterval.toNNReal t) ω‖ ^ 2) P := by
  exact Kallenberg.Internal.LocalTime.isSquaredBesselOnUnitInterval_norm_sq hW

/-- Check of `IsSquaredBesselOnUnitInterval`: the Laplace transform
`E e^{-s X_t} = (1 + 2 s t)^{-d/2}`. For `d = 2` it agrees with the computation in the proof of
Theorem 29.17, with `σ = 0` and `h = t`. -/
theorem integral_exp_neg_of_isSquaredBesselOnUnitInterval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {X : I → Ω → ℝ}
    (hX : IsSquaredBesselOnUnitInterval d X P) (s : ℝ≥0) (t : I) :
    ∫ ω, Real.exp (-(s * X t ω)) ∂P = (1 + 2 * s * (t : ℝ)) ^ (-(d : ℝ) / 2) := by
  exact Kallenberg.Internal.LocalTime.integral_exp_neg_of_isSquaredBesselOnUnitInterval hX s t

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 29.17 (Ray, Knight): let `B` be an `𝓕`-Brownian motion with local time
`L`, in the version that is regular in the level, and let `τ = inf {t > 0 ; B_t = 1}`, which is
almost surely finite. Then the process `S_t = L_τ^{1 - t}`, `t ∈ [0, 1]`, is a squared Bessel
process of order `2`, started at `0`. -/
theorem isSquaredBesselOnUnitInterval_localTime_hittingPos (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L) :
    (∀ᵐ ω ∂P, hittingPos B {1} ω ≠ ⊤) ∧
      IsSquaredBesselOnUnitInterval 2 (fun t ω ↦ L (1 - (t : ℝ)) ((hittingPos B {1} ω).untopD 0) ω) P := by
  exact Kallenberg.Internal.LocalTime.isSquaredBesselOnUnitInterval_localTime_hittingPos h𝓕 hB hL

end SpaceDependence

end Kallenberg

