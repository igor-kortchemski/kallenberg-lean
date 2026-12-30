/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Kallenberg.Internal.StochasticCalculus.Zero
import Kallenberg.Internal.StochasticGeometry.BracketVersions

/-! # Auxiliary results: Existence and uniqueness of compensated drift

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section DriftVersions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

omit [IsProbabilityMeasure P] in
/-- A finite-variation process `B` minus half of a finite-variation process `V` has locally finite
variation. -/
private lemma hasLocallyFiniteVariation_sub_half {B V : ℝ≥0 → Ω → ℝ}
    (hB : HasLocallyFiniteVariation P B) (hV : HasLocallyFiniteVariation P V) :
    HasLocallyFiniteVariation P fun t ω ↦ B t ω - V t ω / 2 := by
  have h := hasLocallyFiniteVariation_sub hB (hasLocallyFiniteVariation_const_mul hV (1 / 2))
  filter_upwards [h] with ω hω
  have hfun : (fun t ↦ B t ω - V t ω / 2) = fun t ↦ B t ω - (1 / 2) * V t ω := by
    funext t
    ring
  rwa [hfun]

omit [IsProbabilityMeasure P] in
/-- Half of a finite-variation process plus a finite-variation process has locally finite variation.
-/
private lemma hasLocallyFiniteVariation_half_add {V A : ℝ≥0 → Ω → ℝ}
    (hV : HasLocallyFiniteVariation P V) (hA : HasLocallyFiniteVariation P A) :
    HasLocallyFiniteVariation P fun t ω ↦ V t ω / 2 + A t ω := by
  have h := hasLocallyFiniteVariation_add (hasLocallyFiniteVariation_const_mul hV (1 / 2)) hA
  filter_upwards [h] with ω hω
  have hfun : (fun t ↦ V t ω / 2 + A t ω) = fun t ↦ (1 / 2) * V t ω + A t ω := by
    funext t
    ring
  rwa [hfun]

/-- A drift process `A` for `f` and any version `V` of `∇f[X]` yield a continuous semimartingale
decomposition of `f(X)` whose part of locally finite variation is `V / 2 + A`. -/
theorem DriftVersions.decomp (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} {f : C^∞⟮I, S; ℝ⟯}
    {A : ℝ≥0 → Ω → ℝ} (hA : IsConnectionDriftProcess D 𝓕 P X f A) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) M (fun t ω ↦ V t ω / 2 + A t ω) := by
  obtain ⟨V', hV', hM'⟩ := hA.exists_covariation
  have hVV' : Indistinguishable P V V' := by
    have hu := (exists_isManifoldCovariation_and_unique h𝓕 hA.isManifoldSemimartingale (D.hessian f)).2 V V' hV
    exact ((hu.1 hV').2).symm
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X t ω) - V t ω / 2 - A t ω
  have hM : IsContinuousLocalMartingale 𝓕 P M := by
    refine IsContinuousLocalMartingale.congr h𝓕 hM' ?_
    filter_upwards [hVV'] with ω hω t
    dsimp only [M]
    rw [hω t]
  refine ⟨M, ?_⟩
  refine ⟨IsContinuousSemimartingale.adapted (hA.isManifoldSemimartingale.isContinuousSemimartingale f), hM, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hV.adapted.div (adapted_const 𝓕 (2 : ℝ))).add hA.adapted
  · filter_upwards [hV.continuous, hA.continuous] with ω hVc hAc
    exact (hVc.div_const 2).add hAc
  · filter_upwards [hV.zero, hA.zero] with ω hV0 hA0
    rw [hV0, hA0]
    ring
  · exact hasLocallyFiniteVariation_half_add hV.hasLocallyFiniteVariation hA.hasLocallyFiniteVariation
  · filter_upwards with ω t
    dsimp only [M]
    ring

/-- Check of `IsConnectionDriftProcess`: for every semimartingale and every smooth `f` there is such
a process, unique up to indistinguishability; and `X` is a martingale iff it is `0` for every `f`.
-/
theorem exists_isConnectionDriftProcess_and_unique (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (∀ f : C^∞⟮I, S; ℝ⟯, (∃ A, IsConnectionDriftProcess D 𝓕 P X f A) ∧
      ∀ A A', IsConnectionDriftProcess D 𝓕 P X f A → IsConnectionDriftProcess D 𝓕 P X f A' → Indistinguishable P A A') ∧
      (IsConnectionMartingale D 𝓕 P X ↔ ∀ f : C^∞⟮I, S; ℝ⟯, IsConnectionDriftProcess D 𝓕 P X f fun _ _ ↦ 0) := by
  constructor
  · intro f
    have hb := exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)
    obtain ⟨V, hV⟩ := hb.1
    obtain ⟨M, B, hdec⟩ := hX.isContinuousSemimartingale f
    let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - V t ω / 2
    have hAdrift : IsConnectionDriftProcess D 𝓕 P X f A := by
      refine ⟨hX, ?_, ?_, ?_, ?_, ?_⟩
      · exact hdec.adapted_variation.sub (hV.adapted.div (adapted_const 𝓕 (2 : ℝ)))
      · filter_upwards [hdec.continuous_variation, hV.continuous] with ω hB hVc
        exact hB.sub (hVc.div_const 2)
      · filter_upwards [hdec.zero_variation, hV.zero] with ω hB0 hV0
        dsimp only [A]
        rw [hB0, hV0]
        ring
      · exact hasLocallyFiniteVariation_sub_half hdec.hasLocallyFiniteVariation hV.hasLocallyFiniteVariation
      · refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hdec.isContinuousLocalMartingale ?_⟩
        filter_upwards [hdec.indistinguishable] with ω hω t
        have h := hω t
        dsimp only [A]
        linarith
    refine ⟨⟨A, hAdrift⟩, ?_⟩
    intro A₁ A₂ hA₁ hA₂
    obtain ⟨M₁, hM₁⟩ := DriftVersions.decomp h𝓕 hA₁ hV
    obtain ⟨M₂, hM₂⟩ := DriftVersions.decomp h𝓕 hA₂ hV
    have hsum := (isContinuousSemimartingaleDecomposition_unique h𝓕 hM₁ hM₂).2
    filter_upwards [hsum] with ω hω t
    have h := hω t
    linarith
  · constructor
    · intro hM f
      obtain ⟨V, hV, hVm⟩ := hM.exists_covariation f
      refine ⟨hM.isManifoldSemimartingale, adapted_const 𝓕 (0 : ℝ), ?_, ?_, hasLocallyFiniteVariation_zero, ?_⟩
      · exact .of_forall fun _ ↦ continuous_const
      · exact .of_forall fun _ ↦ rfl
      · refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hVm ?_⟩
        filter_upwards with ω t
        simp
    · intro h0
      refine ⟨hX, fun f ↦ ?_⟩
      obtain ⟨V, hV, hVm⟩ := (h0 f).exists_covariation
      refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hVm ?_⟩
      filter_upwards with ω t
      simp

end DriftVersions

end Kallenberg.Internal.StochasticGeometry
