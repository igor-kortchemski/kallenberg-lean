/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.SliceExtension

/-! # Auxiliary results: Pullback of semimartingales

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Reflect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
variable [BoundarylessManifold I S]
variable [T2Space S] [SecondCountableTopology S]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] {φ : S' → S}
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] in
/-- A nonempty manifold that embeds smoothly in a finite-dimensional one has a finite-dimensional
model space. -/
private theorem finiteDimensional_of_isSmoothEmbedding (hφ : IsSmoothEmbedding I' I ∞ φ) (x : S') :
    FiniteDimensional ℝ E' := by
  have hinj := hφ.isImmersion.mfderiv_injective (by simp) x
  let L : E' →ₗ[ℝ] E := (mfderiv I' I φ x).toLinearMap
  exact FiniteDimensional.of_injective L hinj

omit [BoundarylessManifold I S] [IsManifold I' ∞ S'] in
/-- A process in a smoothly embedded manifold is a semimartingale there if its image is a
semimartingale in the ambient manifold. -/
theorem EmbeddedProcess.reflect (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I' I ∞ φ)
    {X : ℝ≥0 → Ω → S'} (h : IsManifoldSemimartingale I 𝓕 P (fun t ω ↦ φ (X t ω))) :
    IsManifoldSemimartingale I' 𝓕 P X := by
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [h.continuous] with ω hω
    exact hφ.isEmbedding.isInducing.continuous_iff.mpr hω
  refine ⟨hcont, fun f ↦ ?_⟩
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have reflectFiniteDimensional : FiniteDimensional ℝ E' := finiteDimensional_of_isSmoothEmbedding hφ (X 0 ω₀)
  have reflectT2 : T2Space S' := hφ.isEmbedding.t2Space
  have reflectSecondCountable : SecondCountableTopology S' := hφ.isEmbedding.isInducing.secondCountableTopology
  have reflectLocallyCompact : LocallyCompactSpace S' := Manifold.locallyCompact_of_finiteDimensional I'
  let reflectMeasurableSpace : MeasurableSpace S := borel S
  have reflectBorelSpace : BorelSpace S := ⟨rfl⟩
  let reflectMeasurableSpace' : MeasurableSpace S' := borel S'
  have reflectBorelSpace' : BorelSpace S' := ⟨rfl⟩
  have hφX : Adapted 𝓕 (fun t ω ↦ φ (X t ω)) := IsManifoldSemimartingale_adapted h
  have hborel : reflectMeasurableSpace' = reflectMeasurableSpace.comap φ := by
    change borel S' = (borel S).comap φ
    rw [← borel_comap, ← hφ.isEmbedding.isInducing.eq_induced]
  have hX : Adapted 𝓕 X := by
    intro t
    change Measurable[𝓕 t, reflectMeasurableSpace'] (X t)
    rw [hborel]
    exact measurable_comap_iff.mpr (hφX t)
  obtain ⟨K, τ, -, hK, hτ, hcontain⟩ :=
    CompactStops.exhaust hX hcont isOpen_univ (ae_of_all P fun ω t ↦ Set.mem_univ (X t ω))
  refine isContinuousSemimartingale_of_forall_stoppedProcess (Z := fun t ω ↦ f (X t ω)) h𝓕 hτ fun n ↦ ?_
  obtain ⟨g, hg⟩ := SliceExtension.extend hφ (hK n).1 f
  obtain ⟨M, A, hdec⟩ := h.isContinuousSemimartingale g
  have hg_stop : IsContinuousSemimartingale 𝓕 P (stoppedProcess (fun t ω ↦ g (φ (X t ω))) (τ n)) :=
    ⟨_, _, IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec (hτ.isStoppingTime n)⟩
  have hξ : Measurable[𝓕 0] (fun ω ↦ f (X 0 ω) - g (φ (X 0 ω))) :=
    (f.contMDiff.continuous.measurable.comp (hX 0)).sub (g.contMDiff.continuous.measurable.comp (hφX 0))
  obtain ⟨M', A', hdec_add⟩ := IsContinuousSemimartingale.add_const h𝓕 hg_stop hξ
  have hind : Indistinguishable P (stoppedProcess (fun t ω ↦ f (X t ω)) (τ n))
      (fun t ω ↦ stoppedProcess (fun t ω ↦ g (φ (X t ω))) (τ n) t ω + (f (X 0 ω) - g (φ (X 0 ω)))) := by
    filter_upwards [hcontain] with ω hω t
    change f (stoppedProcess X (τ n) t ω) = g (φ (stoppedProcess X (τ n) t ω)) + (f (X 0 ω) - g (φ (X 0 ω)))
    by_cases hzero : τ n ω = 0
    · have hle : τ n ω ≤ (t : WithTop ℝ≥0) := by
        rw [hzero]
        exact bot_le
      have hst : stoppedProcess X (τ n) t ω = X 0 ω := by
        rw [stoppedProcess_eq_of_ge (u := X) hle, hzero]
        simp
      rw [hst]
      ring
    · have h0 : X 0 ω ∈ K n := by
        rw [← stoppedProcess_zero_time X (τ n) ω]
        exact hω n hzero 0
      rw [hg _ (hω n hzero t), hg _ h0]
      ring
  exact ⟨M', A', IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec_add hind.symm
    (Indistinguishable.refl P M') (Indistinguishable.refl P A')⟩

end Reflect

section ChecksRates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A process in a submanifold of `ℝ^n` is a semimartingale there iff its coordinates in `ℝ^n` are
continuous semimartingales. So the semimartingales in [kallenberg2021], Theorems 35.8 and 35.16, can
be understood in both senses. -/
theorem isManifoldSemimartingale_iff_of_isSmoothEmbedding (h𝓕 : 𝓕.IsCompleteFor P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [BoundarylessManifold I S] {n : ℕ}
    {φ : S → EuclideanSpace ℝ (Fin n)} (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {X : ℝ≥0 → Ω → S} :
    IsManifoldSemimartingale I 𝓕 P X ↔ ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ φ (X t ω) i := by
  constructor
  · intro hX i
    have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ fun y : EuclideanSpace ℝ (Fin n) ↦ y i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff
    exact hX.isContinuousSemimartingale ⟨fun x ↦ φ x i, hproj.comp hφ.contMDiff⟩
  · intro hX
    have hpi : IsManifoldSemimartingale 𝓘(ℝ, Fin n → ℝ) 𝓕 P fun t ω i ↦ φ (X t ω) i :=
      (Kallenberg.isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr hX
    let e : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
      ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm, (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff⟩
    exact EmbeddedProcess.reflect h𝓕 hφ (Kallenberg.isManifoldCovariation_pullback_iff h𝓕 hpi e).1

end ChecksRates

end Kallenberg.Internal.StochasticGeometry
