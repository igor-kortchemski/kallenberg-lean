/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.MetricSpace.Holder
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Markov.Definitions

/-! # Brownian motion in a Euclidean space, stationary increments: definitions

[kallenberg2021], 14.2 to 14.5.

Other chapters use some of these definitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace MeasureTheory

/-- [kallenberg2021], Proposition 14.2: a measure on a Euclidean space is spherically symmetric if
it is invariant under all linear isometries of the space, reflections included. -/
def Measure.IsSphericallySymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 14.5 (i): `X` has stationary increments if the law of
`X (s + h) - X s` does not depend on `s`. Used together with `HasIndepIncrements`, which then gives
the joint laws. -/
def HasStationaryIncrements {T E : Type*} [Add T] [Sub E] [MeasurableSpace E] (X : T → Ω → E)
    (P : Measure Ω) : Prop :=
  ∀ s t h, IdentDistrib (fun ω ↦ X (s + h) ω - X s ω) (fun ω ↦ X (t + h) ω - X t ω) P P

/-- [kallenberg2021], after Theorem 14.5: a Brownian motion in a Euclidean space is a process whose
coordinates are independent, as processes, and are real Brownian motions. -/
structure IsBrownianVec {ι : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop where
  isBrownianReal : ∀ i, IsBrownianReal (fun t ω ↦ B t ω i) P
  iIndepFun : iIndepFun (fun i ω (t : ℝ≥0) ↦ B t ω i) P

end ProbabilityTheory

namespace Kallenberg

/-! ### 14.4: independent increments -/

section IndependentIncrements

/-- [kallenberg2021], Theorem 14.4 (ii): `X` is Gaussian and, for some continuous `b` and `a`, where
`a` has non-negative definite increments, `X t - X s` has law `N(b t - b s, a t - a s)` for `s < t`.
-/
def IsGaussianWithIncrementLaws {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧
    ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ),
      Continuous b ∧ Continuous a ∧ (∀ s t, s ≤ t → (a t - a s).PosSemidef) ∧
        ∀ s t, s < t →
          HasLaw (fun ω ↦ X t ω - X s ω) (multivariateGaussian (b t - b s) (a t - a s)) P

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Theorem 14.4, literal reading, as a proposition. It is not a theorem. -/
def HasIndepIncrementsIffIncrementLawsWithoutCrossCovariance : Prop :=
  ∀ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P → (∀ t, Measurable (X t)) →
      (∀ ω, X 0 ω = 0) → (∀ ω, Continuous fun t ↦ X t ω) →
        (HasIndepIncrements X P ↔ IsGaussianWithIncrementLaws X P)

end IndependentIncrements

end Kallenberg

