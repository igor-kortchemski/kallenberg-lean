/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
-- opened for the private lemma `isAnnouncedBy_top_const_nat`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
import Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Identity projection equation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

namespace Kallenberg.Internal.StochasticGeometry

/-- The projection matrix of a Euclidean space, embedded in itself by the identity, is the identity
matrix. -/
private lemma tangentProjectionMatrix_id {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    tangentProjectionMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id x i j = if i = j then 1 else 0 := by
  simp only [tangentProjectionMatrix, Matrix.of_apply, EuclideanCoordinates.embeddedTangentSpace_id, Submodule.starProjection_top]
  simp

section Flat

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The Stratonovich integral of the entry `(i, j)` of the identity matrix against the coordinate
`j` of a continuous semimartingale `Y` in `ℝ^n` is the increment of this coordinate if `i = j`, and
`0` otherwise. -/
theorem FullProjection.delta (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ j, IsContinuousSemimartingale 𝓕 P (fun t ω ↦ Y t ω j)) (i j : Fin n) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ Y t ω j) (fun _ _ ↦ if i = j then 1 else 0)
      (fun t ω ↦ if i = j then Y t ω j - Y 0 ω j else 0) := by
  by_cases h : i = j
  · simpa only [ite_eq_left h] using FiskAlgebra.one h𝓕 (hY j)
  · simpa only [ite_eq_right h] using FiniteFisk.zero_integrand h𝓕 (hY j)

/-- The integrals of the projection equation onto the whole space, for the process `X` stopped at an
optional time. -/
private lemma isStratonovichIntegral_stopped (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) (i j : Fin n) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ stoppedProcess X ρ t ω j)
      (fun t ω ↦ tangentProjectionMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id (stoppedProcess Y ρ t ω) i j)
      (fun t ω ↦ if i = j then stoppedProcess X ρ t ω j - X 0 ω j else 0) := by
  have hs : ∀ j, IsContinuousSemimartingale 𝓕 P fun t ω ↦ stoppedProcess X ρ t ω j := fun j ↦ by
    obtain ⟨M, A, h⟩ := hX j
    exact ⟨_, _, StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 h hρ⟩
  simpa only [tangentProjectionMatrix_id, Internal.StochasticCalculus.stoppedProcess_zero_time] using FullProjection.delta h𝓕 hs i j

/-- Check of `IsStratonovichProjectionBefore` in the flat case: the projections of `X` onto the
whole space are the processes `Y = Y_0 + X - X_0`. -/
theorem isStratonovichProjectionBefore_id_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i) :
    IsStratonovichProjectionBefore 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id 𝓕 P (fun _ ↦ ⊤) X Y ↔
      Measurable[𝓕 0] (Y 0) ∧ Indistinguishable P Y fun t ω ↦ Y 0 ω + (X t ω - X 0 ω) := by
  refine and_congr Iff.rfl ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨σ, hσ, h⟩
    choose J hJ hY using h
    have hu : ∀ᵐ ω ∂P, ∀ k i j t, J k i j t ω = if i = j then stoppedProcess X (σ k) t ω j - X 0 ω j else 0 :=
      ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
        FiniteFisk.unique h𝓕 (hJ k i j) (isStratonovichIntegral_stopped h𝓕 hX Y (hσ.isStoppingTime k) i j)
    filter_upwards [hu, ae_all_iff.2 fun k ↦ ae_all_iff.2 (hY k), hσ.tendsto] with ω h1 h2 h3 t
    obtain ⟨k, hk⟩ := (h3.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    ext i
    have h4 := h2 k i t
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, id_eq, stoppedProcess_eq_of_le hk.le] at h4
    simpa using h4
  · refine ⟨_, Internal.StochasticCalculus.isAnnouncedBy_top_const_nat, fun k ↦
      ⟨_, isStratonovichIntegral_stopped h𝓕 hX Y (isStoppingTime_const 𝓕 (k : ℝ≥0)), fun i ↦ ?_⟩⟩
    filter_upwards [h] with ω hω t
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, id_eq]
    -- the assumed identity at the stopped time
    have h1 : stoppedProcess Y (fun _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω =
        Y 0 ω + (stoppedProcess X (fun _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω - X 0 ω) := hω _
    rw [h1]
    simp

end Flat

end Kallenberg.Internal.StochasticGeometry
