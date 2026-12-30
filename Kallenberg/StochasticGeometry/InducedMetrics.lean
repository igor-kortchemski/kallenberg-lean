/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.MetricBracket
public import Kallenberg.Internal.StochasticGeometry.PullMetric
public import Kallenberg.Internal.StochasticGeometry.PullSpeed
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # The metric induced by an embedding: lengths, energies and quadratic variations

[kallenberg2021], 35.20. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### The induced metric on a submanifold -/

section InducedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {φ : S' → S}

/-- [kallenberg2021], Lemma 35.20 (i): the metric `ρ` of `S` induces a Riemannian metric `φ^{*2} ρ`
on the submanifold `S'`. It is enough that `φ` be an immersion. -/
theorem existsUnique_isInducedMetric (hφ : IsImmersion I' I ∞ φ) (ρ : SmoothRiemannianMetric I S) :
    ∃! ρ' : SmoothRiemannianMetric I' S', IsInducedMetric ρ' ρ φ := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isInducedMetric hφ ρ

/-- [kallenberg2021], Lemma 35.20 (ii): a curve in `S'`, on an interval of any kind, has the same
speed at every time, the same length and the same energy for the metric `ρ` of `S` and for the
induced metric. It is enough that the curve be differentiable. The length and the energy can be
infinite. -/
theorem IsInducedMetric.curveSpeed_eq_and_curveLength_eq_and_curveEnergy_eq (hφ : ContMDiff I' I ∞ φ) {ρ' : SmoothRiemannianMetric I' S'}
    {ρ : SmoothRiemannianMetric I S} (hρ : IsInducedMetric ρ' ρ φ) {γ : ℝ → S'} {J : Set ℝ} (hJ : J.OrdConnected) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I' γ J) :
    (∀ t ∈ J, curveSpeed ρ' γ J t = curveSpeed ρ (fun s ↦ φ (γ s)) J t) ∧ curveLength ρ' γ J = curveLength ρ (fun s ↦ φ (γ s)) J ∧
      curveEnergy ρ' γ J = curveEnergy ρ (fun s ↦ φ (γ s)) J := by
  exact Kallenberg.Internal.StochasticGeometry.IsInducedMetric_curveSpeed_eq_and_curveLength_eq_and_curveEnergy_eq hφ hρ hJ hγ

/-- [kallenberg2021], Lemma 35.20 (iii): a semimartingale in the submanifold `S'` has the same
Riemannian quadratic variation `ρ[X]` for the metric `ρ` of `S` and for the induced metric. -/
theorem IsInducedMetric.isManifoldCovariation_iff [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    [BoundarylessManifold I' S'] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I' I ∞ φ) {ρ' : SmoothRiemannianMetric I' S'} {ρ : SmoothRiemannianMetric I S}
    (hρ : IsInducedMetric ρ' ρ φ) {X : ℝ≥0 → Ω → S'} {V : ℝ≥0 → Ω → ℝ} :
    IsManifoldCovariation I' 𝓕 P X ρ'.inner V ↔ IsManifoldCovariation I 𝓕 P (fun t ω ↦ φ (X t ω)) ρ.inner V := by
  exact Kallenberg.Internal.StochasticGeometry.IsInducedMetric_isManifoldCovariation_iff h𝓕 hφ hρ

end InducedMetric

end Kallenberg
