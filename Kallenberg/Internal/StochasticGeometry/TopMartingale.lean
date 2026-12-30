/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
public import Kallenberg.StochasticGeometry.CoordinateMartingales
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.LifetimeTests
-- opened for the private lemma `isAnnouncedBy_top_const_nat`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity

/-! # Auxiliary results: Infinite lifetime

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProcessChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- Check of `IsConnectionMartingaleBefore`: for `ζ = ∞` it is `IsConnectionMartingale`. -/
theorem isConnectionMartingaleBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} :
    IsConnectionMartingaleBefore D 𝓕 P (fun _ ↦ ⊤) X ↔ IsConnectionMartingale D 𝓕 P X := by
  constructor
  · rintro ⟨σ, hσ, hXσ⟩
    have hX : IsManifoldSemimartingale I 𝓕 P X :=
      (isManifoldSemimartingaleBefore_top_iff h𝓕).1 ⟨σ, hσ, fun n ↦ (hXσ n).isManifoldSemimartingale⟩
    exact BeforeCriterion.localMart h𝓕 hX
      { isStoppingTime := hσ.isStoppingTime, mono := hσ.mono, tendsto_top := hσ.tendsto } hXσ
  · intro hX
    refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat, fun n ↦ ?_⟩
    exact BeforeCriterion.stopMart h𝓕 hX (isStoppingTime_const 𝓕 (n : ℝ≥0))

end General

end Kallenberg.Internal.StochasticGeometry
