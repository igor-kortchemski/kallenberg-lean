/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels

/-! # Auxiliary results: Rates over the full half-line

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section InfiniteLifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- Check of `IsMaximalRateSolution`: with the lifetime `∞` it is a solution of the local martingale
problem (10) for all times, for progressive rates. -/
theorem isMaximalRateSolution_top_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} {X : ℝ≥0 → Ω → S}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (a (X t ω)))
    (hC : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ c (X t ω) (b (X t ω))) :
    IsMaximalRateSolution D a c 𝓕 P (fun _ ↦ ⊤) X ↔ IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) := by
  constructor
  · intro h
    have hD : IsLocalDrift D 𝓕 P X (fun t ω ↦ a (X t ω)) :=
      (isLocalDriftBefore_top_iff h𝓕 D hA).1 h.isLocalDriftBefore
    have hC' : IsLocalDiffusionRate I 𝓕 P X (fun t ω ↦ c (X t ω)) :=
      (isLocalDiffusionRateBefore_top_iff h𝓕 hC).1 h.isLocalDiffusionRateBefore
    exact (isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).1 ⟨hD, hC'⟩
  · intro h
    obtain ⟨hD, hC'⟩ := (isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).2 h
    refine ⟨(isLocalDriftBefore_top_iff h𝓕 D hA).2 hD,
      (isLocalDiffusionRateBefore_top_iff h𝓕 hC).2 hC', ?_, ?_⟩
    · exact ae_of_all P fun _ ↦ WithTop.coe_lt_top 0
    · unfold IsManifoldExplosionTime
      exact ae_of_all P fun _ htop ↦ absurd rfl htop

end InfiniteLifetime

end Kallenberg.Internal.StochasticGeometry
