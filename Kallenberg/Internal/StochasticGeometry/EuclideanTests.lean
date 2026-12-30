/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition

/-! # Auxiliary results: Vector processes and lifetimes

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ChecksSemimartingale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- In the flat case, manifold semimartingales are the continuous semimartingales of Chapter 18. -/
theorem isManifoldSemimartingale_iff_isVectorContinuousSemimartingale [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X ↔ IsVectorContinuousSemimartingale 𝓕 P X := by
  constructor
  · intro hX i
    have h := hX.isContinuousSemimartingale (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
    simpa using h
  · intro hX
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_all_iff.2 (fun i ↦ IsContinuousSemimartingale.continuous (hX i))] with ω hω
      exact continuous_pi hω
    · intro f
      have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := (f.contMDiff.contDiff).of_le (by simp)
      exact isContinuousSemimartingale_comp h𝓕 hX hf2

/-- In the flat case, manifold semimartingales before `ζ` are coordinatewise continuous
semimartingales before `ζ`, with `ζ` predictable. -/
theorem isManifoldSemimartingaleBefore_iff_isContinuousSemimartingaleBefore [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → Fin d → ℝ} :
    IsManifoldSemimartingaleBefore 𝓘(ℝ, Fin d → ℝ) 𝓕 P ζ X ↔
      IsPredictableTime 𝓕 P ζ ∧ ∀ i, IsContinuousSemimartingaleBefore 𝓕 P ζ fun t ω ↦ X t ω i := by
  constructor
  · rintro ⟨σ, hσ, hX⟩
    refine ⟨⟨σ, hσ⟩, fun i ↦ ⟨σ, hσ, fun n ↦ ?_⟩⟩
    have hvec : IsVectorContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n)) :=
      (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mp (hX n)
    exact hvec i
  · rintro ⟨⟨σ, hσ⟩, hX⟩
    refine ⟨σ, hσ, fun n ↦ ?_⟩
    refine (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr ?_
    intro i
    have hi : ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess (fun t ω ↦ X t ω i) (σ n)) :=
      (isContinuousSemimartingaleBefore_iff h𝓕 hσ (fun t ω ↦ X t ω i)).mp (hX i)
    exact hi n

end ChecksSemimartingale

end Kallenberg.Internal.StochasticGeometry
