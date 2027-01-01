/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.BoundedMotion
public import Kallenberg.Internal.StochasticGeometry.HarmonicTransport
public import Kallenberg.Internal.StochasticGeometry.IntervalExit
public import Kallenberg.Internal.StochasticGeometry.IntervalMetric
public import Kallenberg.Internal.StochasticGeometry.SquareTest
public import Kallenberg.Internal.StochasticGeometry.StationaryClock
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks

/-! # Harmonic maps, and examples on an interval

[kallenberg2021], 35.22 to 35.24. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Isotropic martingales -/

section Interval

/-- Check of the hypotheses of the examples on the interval `(0, 1)`: this interval has a metric
induced by that of the line, and a connection, for which the inclusion is affine; the connection is
the Riemannian one, and `x ↦ x²` is a smooth function on the interval. -/
theorem exists_isAffineMap_subtype_val_Ioo :
    ∃ (U : TopologicalSpace.Opens ℝ) (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U) (D : HessianConnection 𝓘(ℝ, ℝ) U) (φ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯),
      (U : Set ℝ) = Set.Ioo 0 1 ∧ (∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x) ∧
        IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ ∧ D.IsRiemannianConnection ρ ∧ ∀ x : U, φ x = (x : ℝ) ^ 2 := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isAffineMap_subtype_val_Ioo

variable {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} {D : HessianConnection 𝓘(ℝ, ℝ) U} {Ω : Type*} {m : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsManifoldBrownianMotion` on an open subset: in the interval `(0, 1)`, with the
Euclidean metric and the flat connection, there is no Brownian motion defined for all times. -/
theorem not_isManifoldBrownianMotion_Ioo (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) (B : ℝ≥0 → Ω → U) :
    ¬ IsManifoldBrownianMotion ρ D 𝓕 P B := by
  exact Kallenberg.Internal.StochasticGeometry.not_isManifoldBrownianMotion_Ioo h𝓕 hU hρ hD B

omit [IsProbabilityMeasure P] in
/-- Check of `IsManifoldBrownianMotionBefore` and `IsManifoldExplosionTime` on an open subset: in
the interval `(0, 1)`, a real Brownian motion started at `1/2` is a Brownian motion before the time
`ζ` when it leaves the interval, and `ζ` is its explosion time. -/
theorem isManifoldBrownianMotionBefore_Ioo (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B)
    {Y : ℝ≥0 → Ω → U} (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1) ω → (Y t ω : ℝ) = 1 / 2 + B t ω) :
    IsManifoldBrownianMotionBefore ρ D 𝓕 P (firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1)) Y ∧
      IsManifoldExplosionTime P (firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1)) Y := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldBrownianMotionBefore_Ioo h𝓕 hU hρ hD hB hY

/-- A counterexample for the reading of [kallenberg2021], Theorem 35.22 (iii), in which the
representation `M = B ∘ T` uses a Brownian motion defined for all times. In `(0, 1)` with the
Euclidean metric and flat connection, a constant process is an isotropic martingale with clock `0`
on a filtered probability space satisfying the usual conditions. There is no Brownian motion in
`(0, 1)` defined for all times on any such space. -/
theorem isIsotropicMartingale_const_and_not_isManifoldBrownianMotion (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) (x : U) :
    IsIsotropicMartingale ρ D 𝓕 P (fun _ _ ↦ x) ∧ IsRateProcess ρ 𝓕 P (fun _ _ ↦ x) (fun _ _ ↦ 0) ∧
      ∀ (Ω' : Type w) (m' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P'] (𝓖 : Filtration ℝ≥0 m') [𝓖.IsRightContinuous], 𝓖.IsCompleteFor P' →
        ∀ B : ℝ≥0 → Ω' → U, ¬ IsManifoldBrownianMotion ρ D 𝓖 P' B := by
  exact Kallenberg.Internal.StochasticGeometry.isIsotropicMartingale_const_and_not_isManifoldBrownianMotion h𝓕 hU hρ hD x

end Interval

/-! ### Harmonic maps -/

section Harmonic

/-- In the setting of [kallenberg2021], Theorem 35.24, let `φ` be a smooth map from the Riemannian
manifold `(S, ρ)` with Hessian connection `D` to the manifold `S'` with Hessian connection `D'`. The
following are equivalent. (i) `φ` is harmonic for `ρ`, `D` and `D'`. (ii) `φ(B)` is a martingale for
`D'` before `ζ` for every Brownian motion `B` for `ρ` and `D` with a lifetime `ζ` that is almost
surely positive and announced by optional times. (iii) `φ(M)` is a martingale for `D'` for every
isotropic martingale `M` for `ρ` and `D` defined for all times. Both process tests range over
filtered probability spaces satisfying the usual conditions. In (ii) the initial value is arbitrary
and the lifetime need not be maximal. A test using only Brownian motions defined for all times can
be vacuous, see `Kallenberg.not_isHarmonicMap_and_forall_isManifoldBrownianMotion`. The Brownian
motions stopped at times announcing their lifetime give isotropic martingales defined for all times
for use in (iii). -/
theorem isHarmonicMap_tfae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
    [SecondCountableTopology S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] [T2Space S']
    [SecondCountableTopology S'] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) :
    [IsHarmonicMap ρ D D' φ,
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), (∀ᵐ ω ∂P, 0 < ζ ω) → IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B →
          IsConnectionMartingaleBefore D' 𝓕 P ζ fun t ω ↦ φ (B t ω),
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ M : ℝ≥0 → Ω → S, IsIsotropicMartingale ρ D 𝓕 P M → IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω)].TFAE := by
  exact Kallenberg.Internal.StochasticGeometry.isHarmonicMap_tfae ρ D D' φ

/-- A counterexample for the reading of [kallenberg2021], Theorem 35.24 (ii) ⇒ (i), in which (ii)
tests only Brownian motions defined for all times. The map `φ(x) = x²` from `(0, 1)` with the
Euclidean metric and flat connection to the line with its flat connection is not harmonic. It maps
every Brownian motion in `(0, 1)` defined for all times to a martingale, since there is no such
Brownian motion. -/
theorem not_isHarmonicMap_and_forall_isManifoldBrownianMotion {U : TopologicalSpace.Opens ℝ} (hU : (U : Set ℝ) = Set.Ioo 0 1)
    {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    {D : HessianConnection 𝓘(ℝ, ℝ) U} (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) {φ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯}
    (hφ : ∀ x : U, φ x = (x : ℝ) ^ 2) :
    ¬ IsHarmonicMap ρ D (flatConnection ℝ) φ ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ B : ℝ≥0 → Ω → U, IsManifoldBrownianMotion ρ D 𝓕 P B → IsConnectionMartingale (flatConnection ℝ) 𝓕 P fun t ω ↦ φ (B t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.not_isHarmonicMap_and_forall_isManifoldBrownianMotion hU hρ hD hφ

end Harmonic

end Kallenberg
