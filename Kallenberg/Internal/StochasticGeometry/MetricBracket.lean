/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.EmbeddedProcess
-- opened for the private lemma `finiteDimensional_of_isSmoothEmbedding`
import all Kallenberg.Internal.StochasticGeometry.EmbeddedProcess

/-! # Auxiliary results: Pullback of metric covariation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InducedMetrics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section InducedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {φ : S' → S}

/-- [kallenberg2021], Lemma 35.20 (iii): a semimartingale in the submanifold `S'` has the same
Riemannian quadratic variation `ρ[X]` for the metric `ρ` of `S` and for the induced metric. -/
theorem IsInducedMetric_isManifoldCovariation_iff [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    [BoundarylessManifold I' S'] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I' I ∞ φ) {ρ' : SmoothRiemannianMetric I' S'} {ρ : SmoothRiemannianMetric I S}
    (hρ : IsInducedMetric ρ' ρ φ) {X : ℝ≥0 → Ω → S'} {V : ℝ≥0 → Ω → ℝ} :
    IsManifoldCovariation I' 𝓕 P X ρ'.inner V ↔ IsManifoldCovariation I 𝓕 P (fun t ω ↦ φ (X t ω)) ρ.inner V := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E' := finiteDimensional_of_isSmoothEmbedding hφ (X 0 ω₀)
  have sourceT2 : T2Space S' := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S' := hφ.isEmbedding.isInducing.secondCountableTopology
  have hinner : ρ'.inner = pullbackBilinearForm I' I φ ρ.inner := funext hρ
  have key (hX : IsManifoldSemimartingale I' 𝓕 P X) :
      IsManifoldCovariation I' 𝓕 P X ρ'.inner V ↔ IsManifoldCovariation I 𝓕 P (fun t ω ↦ φ (X t ω)) ρ.inner V := by
    rw [hinner]
    exact (Kallenberg.isManifoldCovariation_pullback_iff h𝓕 hX ⟨φ, hφ.contMDiff⟩).2 ρ.toSmoothBilinearForm V
  exact ⟨fun hV ↦ (key hV.isManifoldSemimartingale).mp hV,
    fun hV ↦ (key (EmbeddedProcess.reflect h𝓕 hφ hV.isManifoldSemimartingale)).mpr hV⟩

end InducedMetric

end Kallenberg.Internal.StochasticGeometry
