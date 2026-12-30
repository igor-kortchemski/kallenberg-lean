/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ShiftTailFields
public import Kallenberg.Internal.ErgodicTheory.MeasurablePathSpaces
public import Kallenberg.Internal.ErgodicTheory.InvariantSetConditionalExpectations
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.SampleIntensity
public import Kallenberg.Internal.ErgodicTheory.HalfLineMeasureShifts
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.SingularMeasureContactSet

/-! # Shifts, invariant fields and stationary random measures

[kallenberg2021], 25.25, 30.10, 30.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksShifts

variable {S : Type*} [MeasurableSpace S]

/-- Check of `MeasurableSpace.jointTail`, [kallenberg2021], before Theorem 25.25: `𝓘 ⊆ 𝓣`. -/
theorem jointInvariants_le_jointTail {A : Type*} (θ : A → S → S) :
    MeasurableSpace.jointInvariants θ ≤ MeasurableSpace.jointTail θ := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_le_jointTail θ

/-- Check of `MeasurableSpace.jointTail`: on sequences, a set is in the tail σ-field iff, for every
`n`, it is determined in a measurable way by the terms of index at least `n`. -/
theorem jointTail_shiftPath_nat :
    MeasurableSpace.jointTail (fun n : ℕ ↦ shiftPath (S := S) n) =
      ⨅ n : ℕ, ⨆ k ≥ n, MeasurableSpace.comap (fun x : ℕ → S ↦ x k) inferInstance := by
  exact Kallenberg.Internal.ErgodicTheory.jointTail_shiftPath_nat

/-- The exactly invariant σ-field is trivial on the space of all paths with times in `[0, ∞)`: a
measurable set depends on countably many times, and an invariant one depends as well on the times
moved by `h`, which can be chosen disjoint from the first ones. -/
theorem jointInvariants_shiftPath_nnreal_eq_bot : MeasurableSpace.jointInvariants (fun t : ℝ≥0 ↦ shiftPath (S := S) t) = ⊥ := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_shiftPath_nnreal_eq_bot

/-- The exactly invariant σ-field is trivial on the space of all paths with times in `ℝ^d`, for
`d ≥ 1`. -/
theorem jointInvariants_shiftPath_euclideanSpace_eq_bot {d : ℕ} (hd : 0 < d) :
    MeasurableSpace.jointInvariants (fun t : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := S) t) = ⊥ := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_shiftPath_euclideanSpace_eq_bot hd

/-- Check of `IsMeasurablePathSpace`: the shifts of such a space form a measurable flow. So the
theorems on measurable flows apply to it. -/
theorem isMeasurableFlow_shift {ι : Type*} [AddSemigroup ι] [MeasurableSpace ι] [MeasurableAdd ι] {U : Set (ι → S)}
    (hU : IsMeasurablePathSpace U) : IsMeasurableFlow hU.shift := by
  exact Kallenberg.Internal.ErgodicTheory.isMeasurableFlow_shift hU

/-- Check of `IsMeasurablePathSpace`: the continuous paths and the right-continuous paths with left
limits, in a metrizable space, form such spaces. The shifts are the existing `ContinuousPath.shift`
and `CadlagPath.shift`. -/
theorem isMeasurablePathSpace_continuous_and_isCadlag [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] :
    IsMeasurablePathSpace {x : ℝ≥0 → S | Continuous x} ∧ IsMeasurablePathSpace {x : ℝ≥0 → S | IsCadlag x} := by
  exact Kallenberg.Internal.ErgodicTheory.isMeasurablePathSpace_continuous_and_isCadlag

/-- The spaces of continuous paths and of right-continuous paths with left limits, in a Polish
space, are Borel spaces. This is the hypothesis of the last part of Theorem 25.25. -/
theorem standardBorelSpace_continuousPath_and_cadlagPath [TopologicalSpace S] [PolishSpace S] [BorelSpace S] :
    StandardBorelSpace (ContinuousPath S) ∧ StandardBorelSpace (CadlagPath S) := by
  exact Kallenberg.Internal.ErgodicTheory.standardBorelSpace_continuousPath_and_cadlagPath

/-- Check of `Measure.timeAveragedMap`: the mass of `A` is `∫_0^1 μ (θ_{st}⁻¹ A) ds`. -/
theorem timeAveragedMap_apply {θ : ℝ≥0 → S → S} (hθ : IsMeasurableFlow θ) (μ : Measure S) [SFinite μ] (t : ℝ≥0) {A : Set S}
    (hA : MeasurableSet A) :
    μ.timeAveragedMap θ t A = ∫⁻ s in Set.Icc 0 1, μ (θ (s * t) ⁻¹' A) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.ErgodicTheory.timeAveragedMap_apply hθ μ t hA

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `processInvariants`: for a stationary sequence, it gives the same conditional
expectations as the exactly invariant σ-field. -/
theorem condExp_processInvariants_nat {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (hst : IsStationaryProcess X P) (g : Ω → ℝ) :
    P[g | processInvariants X P] =ᵐ[P] P[g | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)).comap fun ω n ↦ X n ω] := by
  exact Kallenberg.Internal.ErgodicTheory.condExp_processInvariants_nat hX hst g

/-- Check of `processInvariants`: for a process `X_s = f(T_s ξ)`, where the flow `T` preserves the
law of `ξ`, the invariant σ-field of `X` and that of `ξ` give the same conditional expectation of
`X_0`. -/
theorem condExp_processInvariants_flow {d : ℕ} {ξ : Ω → S} (hξ : Measurable ξ) {T : EuclideanSpace ℝ (Fin d) → S → S}
    (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Measurable f)
    (hfi : Integrable f (P.map ξ)) :
    P[fun ω ↦ f (T 0 (ξ ω)) | processInvariants (fun s ω ↦ f (T s (ξ ω))) P] =ᵐ[P]
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] := by
  exact Kallenberg.Internal.ErgodicTheory.condExp_processInvariants_flow hξ hT hTξ hf hfi

end ChecksShifts

section ChecksMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Check of `Measure.translate`: `(θ_s μ) B = μ (B - s)`, and Lebesgue measure is invariant. -/
theorem translate_apply_and_translate_volume (s : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    μ.translate s B = μ {x | x + s ∈ B} ∧ (volume : Measure (EuclideanSpace ℝ (Fin d))).translate s = volume := by
  exact Kallenberg.Internal.ErgodicTheory.translate_apply_and_translate_volume s μ hB

/-- The shift is jointly measurable on the measures that are finite on bounded sets. So Theorem
25.14 applies to stationary random measures. -/
theorem measurable_translate_boundedlyFiniteMeasure :
    Measurable fun p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (p.1.1).translate p.2 := by
  exact Kallenberg.Internal.ErgodicTheory.measurable_translate_boundedlyFiniteMeasure

/-- Check of `Measure.halfLineShift`: it is the existing `Measure.futureFrom`, for measures carried
by `[0, ∞)`. -/
theorem futureFrom_map_coe (μ : Measure ℝ≥0) (t : ℝ≥0) : (μ.map ((↑) : ℝ≥0 → ℝ)).futureFrom t = μ.halfLineShift t := by
  exact Kallenberg.Internal.ErgodicTheory.futureFrom_map_coe μ t

omit [IsProbabilityMeasure P] in
/-- Check of `Measure.halfLineShift`: a random measure on `[0, ∞)` is stationary, in the sense of
Chapter 12, iff `θ_t ξ` has the law of `ξ` for every `t ≥ 0`. -/
theorem isStationaryOnHalfLine_map_coe_iff_identDistrib_halfLineShift {ξ : Ω → Measure ℝ≥0} :
    IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P ↔ ∀ t, IdentDistrib (fun ω ↦ (ξ ω).halfLineShift t) ξ P P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryOnHalfLine_map_coe_iff_identDistrib_halfLineShift

/-- Check of `IsStationaryRandomMeasure`, [kallenberg2021], before Lemma 25.16: if the flow `T`
preserves the law of `ξ`, and `E f(ξ) < ∞`, then `η B = ∫_B f(T_s ξ) ds` is a stationary random
measure on `ℝ^d` with intensity `E f(ξ)`. -/
theorem isStationaryRandomMeasure_withDensity_flow {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : Measurable ξ)
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    {f : S → ℝ≥0∞} (hf : Measurable f) (hfi : ∫⁻ ω, f (ξ ω) ∂P < ∞) :
    IsStationaryRandomMeasure (fun ω ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun s ↦ f (T s (ξ ω))) P ∧
      (P.bind fun ω ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun s ↦ f (T s (ξ ω))) =
        (∫⁻ ω, f (ξ ω) ∂P) • volume := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryRandomMeasure_withDensity_flow hξ hT hTξ hf hfi

/-- [kallenberg2021], before Lemma 25.16: the mean measure of a stationary random measure on `ℝ^d`
is a multiple of Lebesgue measure. The factor, which can be infinite, is the intensity. -/
theorem bind_eq_smul_volume_of_isStationaryRandomMeasure {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) : P.bind ξ = P.bind ξ (euclideanCube 1) • volume := by
  exact Kallenberg.Internal.ErgodicTheory.bind_eq_smul_volume_of_isStationaryRandomMeasure hξ

/-- Check of `sampleIntensity`, [kallenberg2021], before Theorem 30.10: `ξ̄ = E(ξ B | 𝓘_ξ) / λ^d B`
for every measurable `B` with `0 < λ^d B < ∞`. -/
theorem sampleIntensity_ae_eq_condLExp_div_volume {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hB₀ : volume B ≠ 0) (hB₁ : volume B ≠ ∞) :
    sampleIntensity ξ P =ᵐ[P] fun ω ↦ P⁻[fun ω ↦ ξ ω B |
      (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] ω / volume B := by
  exact Kallenberg.Internal.ErgodicTheory.sampleIntensity_ae_eq_condLExp_div_volume hξ hB hB₀ hB₁

/-- Check of `halfLineSampleIntensity`: `[0, 1]` can be replaced by any measurable `B` with
`0 < λ B < ∞`. -/
theorem halfLineSampleIntensity_ae_eq_condLExp_div {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) {B : Set ℝ≥0} (hB : MeasurableSet B)
    (hB₀ : lebesgueNNReal B ≠ 0) (hB₁ : lebesgueNNReal B ≠ ∞) :
    halfLineSampleIntensity ξ P =ᵐ[P] fun ω ↦
      P⁻[fun ω ↦ ξ ω B | (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω / lebesgueNNReal B := by
  exact Kallenberg.Internal.ErgodicTheory.halfLineSampleIntensity_ae_eq_condLExp_div hξ hst hB hB₀ hB₁

/-- Check of `IsConvexAveragingSequence`: the last condition says that the inner radius tends to
infinity, where the inner radius of a set is the supremum of the radii of the open balls that it
contains. -/
theorem eventually_ball_subset_iff_tendsto_iSup {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} :
    (∀ R : ℝ, ∀ᶠ n in atTop, ∃ x, Metric.ball x R ⊆ B n) ↔
      Tendsto (fun n ↦ ⨆ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) (_ : Metric.ball x r ⊆ B n), (r : ℝ≥0∞)) atTop (𝓝 ∞) := by
  exact Kallenberg.Internal.ErgodicTheory.eventually_ball_subset_iff_tendsto_iSup

/-- Check of `IsConvexAveragingSequence`: the balls of radius `n` with center `0`. -/
theorem isConvexAveragingSequence_ball :
    IsConvexAveragingSequence fun n : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n := by
  exact Kallenberg.Internal.ErgodicTheory.isConvexAveragingSequence_ball

/-- Check of `IsMeasureDetermining`: a class that is stable under finite intersections and generates
the σ-field is measure-determining. -/
theorem isMeasureDetermining_of_isPiSystem {S : Type*} [mS : MeasurableSpace S] {C : Set (Set S)} (hC : IsPiSystem C)
    (hgen : mS = MeasurableSpace.generateFrom C) : IsMeasureDetermining C := by
  exact Kallenberg.Internal.ErgodicTheory.isMeasureDetermining_of_isPiSystem hC hgen

end ChecksMeasures

end Kallenberg

