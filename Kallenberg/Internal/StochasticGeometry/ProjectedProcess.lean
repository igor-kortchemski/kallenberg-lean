/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.EmbeddedProcess
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Semimartingales at announcing times

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Sum

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A finite sum of continuous semimartingales is a continuous semimartingale. The sum may be empty.
-/
theorem ProjectedProcess.sum {n : ℕ} (h𝓕 : 𝓕.IsCompleteFor P) {Z : Fin n → ℝ≥0 → Ω → ℝ}
    (h : ∀ j, IsContinuousSemimartingale 𝓕 P (Z j)) : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ ∑ j, Z j t ω) := by
  induction n with
  | zero =>
    simpa using Kallenberg.isContinuousSemimartingale_examples.1 _
      (Kallenberg.isCovariation_const (𝓕 := 𝓕) (P := P) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact StochasticEquations.IsContinuousSemimartingale.add h𝓕 (h 0) (ih fun j ↦ h j.succ)

end Sum

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

omit [IsManifold I ∞ S] in
/-- A solution `Y` of the projection equation for all times, with any driving process `X` for which
the Fisk–Stratonovich integrals exist, is a semimartingale in the submanifold. -/
theorem ProjectedProcess.atStop (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (h0 : Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω)))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i)
      (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω)) :
    IsManifoldSemimartingale I 𝓕 P Y := by
  refine (isManifoldSemimartingale_iff_of_isSmoothEmbedding h𝓕 hφ).2 fun i ↦ ?_
  have hsum := ProjectedProcess.sum h𝓕 fun j ↦ (FiniteFisk.semimartingales h𝓕 (hj i j)).2.2
  have hξ : Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h0
  obtain ⟨M, A, hdec⟩ := StochasticEquations.IsContinuousSemimartingale.add_const h𝓕 hsum hξ
  refine ⟨M, A, StochasticCalculus.IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec ?_
    (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩
  filter_upwards [hr i] with ω hω t
  rw [hω t, add_comm]

omit [IsManifold I ∞ S] in
/-- [kallenberg2021], Lemma 35.3 (i) and Corollary 35.17 (i): the projection `Y` of a semimartingale
onto the submanifold `S` is a semimartingale in `S`, up to its lifetime. -/
theorem IsStratonovichProjectionBefore_isManifoldSemimartingaleBefore (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) : IsManifoldSemimartingaleBefore I 𝓕 P ζ Y := by
  obtain ⟨h0, σ, hσ, h⟩ := hY
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  obtain ⟨J, hj, hr⟩ := h k
  refine ProjectedProcess.atStop (X := stoppedProcess X (σ k)) (J := J) h𝓕 hφ ?_ hj ?_
  · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0
  · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr

end Projection

end Kallenberg.Internal.StochasticGeometry
