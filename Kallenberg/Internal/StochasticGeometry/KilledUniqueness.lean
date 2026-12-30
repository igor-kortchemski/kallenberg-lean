/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.MinimalTransition
-- `import all` for the private `exists_J`
import all Kallenberg.Internal.StochasticGeometry.MinimalTransition
public import Kallenberg.Internal.StochasticGeometry.KilledContinuity

import Kallenberg.Internal.StochasticGeometry.AdaptedTests
import Kallenberg.Internal.StochasticGeometry.KilledTests
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.Measure.Groups
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: Uniqueness from equal initial laws

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`:
maximal solutions of the local martingale problem with smooth rates, sent to `∞` from their lifetime
on, have the same law when their initial laws agree. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open CompactOperator DenseJets SpliceMartingale

namespace KilledUniqueness

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

omit [BoundarylessManifold I S] in
/-- A solution of the martingale problem of the extended operator on a filtered probability space
induces a solution on the path space, for the raw filtration of the evaluations. -/
private theorem full_map [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Y : Ω → C(ℝ≥0, OnePoint S)}
    (hY : Full D a c 𝓕 P Y) :
    Full D a c (evalFiltration (OnePoint S)) (P.map Y) id := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hsc : SecondCountableTopology (OnePoint S) := Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY.1 t).mono (𝓕.le t) le_rfl
  have hYt (t : ℝ≥0) : Measurable[𝓕 t, evalFiltration (OnePoint S) t] Y :=
    measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_evalFiltration_le hY.1 t)
  refine ⟨fun t ↦ measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_eval_le t), ?_, fun f hf ↦ ?_⟩
  · exact (ae_map_iff hYm.aemeasurable (KilledTests.measurableSet_isFellerPath I)).2 hY.2.1
  · obtain ⟨F, G, -, -, hFG⟩ := MinimalTransition.exists_J D a hc f hf
    have had : StronglyAdapted (evalFiltration (OnePoint S)) (fun t p ↦ inc f (op D a c f) t p) := by
      rw [hFG]
      exact stronglyAdapted_J F G
    exact Kallenberg.Internal.StochasticEquations.martingale_map hYm hYt had (hY.2.2 f hf)

omit [BoundarylessManifold I S] in
/-- The initial value of a maximal solution of the local martingale problem is measurable. -/
private theorem measurable_zero_of_isMaximalRateSolution [MeasurableSpace S] [BorelSpace S]
    {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (hX : IsMaximalRateSolution D a c 𝓕 P ζ X) :
    Measurable (X 0) := by
  obtain ⟨σ, -, hσ⟩ := hX.isLocalDriftBefore
  have hAd : Adapted 𝓕 (stoppedProcess X (σ 0)) := IsManifoldSemimartingale_adapted (hσ 0).1
  have h0 : Measurable[𝓕 0] (X 0) := by
    have h1 : Measurable[𝓕 0] (stoppedProcess X (σ 0) 0) := hAd 0
    have hX0 : stoppedProcess X (σ 0) 0 = X 0 :=
      funext fun ω ↦ Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time X (σ 0) ω
    rwa [hX0] at h1
  exact h0.mono (𝓕.le 0) le_rfl

end General

end KilledUniqueness

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For the local uniqueness in [kallenberg2021], Corollary 35.18 (ii), take smooth rates with a
nonnegative diffusion tensor. Two maximal solutions with the same initial law, on any two filtered
probability spaces satisfying the usual conditions, have the same law as processes in `S ∪ {∞}`
after being sent to `∞` at their lifetimes. Their lifetimes therefore have the same law. -/
theorem IsMaximalRateSolution_map_killedProcess_eq [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯} {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (hX : IsMaximalRateSolution D a c 𝓕 P ζ X) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕' : Filtration ℝ≥0 m'} [𝓕'.IsRightContinuous] (h𝓕' : 𝓕'.IsCompleteFor P') {ζ' : Ω' → WithTop ℝ≥0}
    {X' : ℝ≥0 → Ω' → S} (hX' : IsMaximalRateSolution D a c 𝓕' P' ζ' X') (h0 : P.map (X 0) = P'.map (X' 0)) :
    P.map (fun ω t ↦ killedProcess ζ X t ω) = P'.map fun ω t ↦ killedProcess ζ' X' t ω := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hsc : SecondCountableTopology (OnePoint S) := Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  obtain ⟨Y, hY, hYeq⟩ := KilledContinuity.extend h𝓕 D a c hc hX
  obtain ⟨Y', hY', hY'eq⟩ := KilledContinuity.extend h𝓕' D a c hc hX'
  have hFullY : Full D a c (evalFiltration (OnePoint S)) (P.map Y) id :=
    KilledUniqueness.full_map hc hY
  have hFullY' : Full D a c (evalFiltration (OnePoint S)) (P'.map Y') id :=
    KilledUniqueness.full_map hc hY'
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY.1 t).mono (𝓕.le t) le_rfl
  have hY'm : Measurable Y' := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY'.1 t).mono (𝓕'.le t) le_rfl
  have hPY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hPY' : IsProbabilityMeasure (P'.map Y') := (Measure.isProbabilityMeasure_map_iff hY'm.aemeasurable).2 inferInstance
  obtain ⟨k, hkm, -⟩ := MinimalTransition.transitions D a c hc hcn
  have hK : HasTransitionKernels (fun t p ↦ p t) (evalFiltration (OnePoint S)) (fun s t ↦ k (t - s)) (P.map Y) :=
    hkm (P.map Y) hPY hFullY
  have hK' : HasTransitionKernels (fun t p ↦ p t) (evalFiltration (OnePoint S)) (fun s t ↦ k (t - s)) (P'.map Y') :=
    hkm (P'.map Y') hPY' hFullY'
  have hX0m : Measurable (X 0) := KilledUniqueness.measurable_zero_of_isMaximalRateSolution hX
  have hX'0m : Measurable (X' 0) := KilledUniqueness.measurable_zero_of_isMaximalRateSolution hX'
  have hcoe : Measurable ((↑) : S → OnePoint S) := OnePoint.continuous_coe.measurable
  have hev0 : Measurable (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) := ContinuousMap.measurable_eval 0
  have hY0 : (fun ω ↦ Y ω 0) =ᵐ[P] fun ω ↦ ((X 0 ω : S) : OnePoint S) := by
    filter_upwards [hYeq, hX.pos] with ω hω hpos
    rw [hω 0]
    simp [killedProcess, hpos]
  have hY'0 : (fun ω ↦ Y' ω 0) =ᵐ[P'] fun ω ↦ ((X' 0 ω : S) : OnePoint S) := by
    filter_upwards [hY'eq, hX'.pos] with ω hω hpos
    rw [hω 0]
    simp [killedProcess, hpos]
  have hinit : (P.map Y).map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) = (P'.map Y').map (fun p ↦ p 0) := by
    calc
      (P.map Y).map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) = P.map (fun ω ↦ ((X 0 ω : S) : OnePoint S)) := by
        rw [Measure.map_map hev0 hYm]
        exact Measure.map_congr hY0
      _ = (P.map (X 0)).map ((↑) : S → OnePoint S) := (Measure.map_map hcoe hX0m).symm
      _ = (P'.map (X' 0)).map ((↑) : S → OnePoint S) := by rw [h0]
      _ = P'.map (fun ω ↦ ((X' 0 ω : S) : OnePoint S)) := Measure.map_map hcoe hX'0m
      _ = (P'.map Y').map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) := by
        rw [Measure.map_map hev0 hY'm]
        exact (Measure.map_congr hY'0).symm
  have hpath : (P.map Y).map (fun p : C(ℝ≥0, OnePoint S) ↦ fun t ↦ p t) =
      (P'.map Y').map (fun p : C(ℝ≥0, OnePoint S) ↦ fun t ↦ p t) :=
    Kallenberg.map_path_eq_of_hasTransitionKernels hK hK' hinit
  have hpathm : Measurable (fun p : C(ℝ≥0, OnePoint S) ↦ fun t ↦ p t) :=
    measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
  calc
    P.map (fun ω t ↦ killedProcess ζ X t ω)
        = P.map (fun ω t ↦ Y ω t) := Measure.map_congr (hYeq.mono fun ω hω ↦ (funext hω).symm)
    _ = (P.map Y).map (fun p : C(ℝ≥0, OnePoint S) ↦ fun t ↦ p t) := by
          rw [Measure.map_map hpathm hYm]
          rfl
    _ = (P'.map Y').map (fun p : C(ℝ≥0, OnePoint S) ↦ fun t ↦ p t) := hpath
    _ = P'.map (fun ω t ↦ Y' ω t) := by
          rw [Measure.map_map hpathm hY'm]
          rfl
    _ = P'.map (fun ω t ↦ killedProcess ζ' X' t ω) := Measure.map_congr (hY'eq.mono fun ω hω ↦ funext hω)

end Main

end Kallenberg.Internal.StochasticGeometry
