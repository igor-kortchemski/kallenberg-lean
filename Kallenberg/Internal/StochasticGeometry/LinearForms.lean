/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FormAssignment
public import Kallenberg.Internal.StochasticGeometry.FormRules
public import Kallenberg.Internal.StochasticGeometry.FormVersions
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Auxiliary results: An exactly linear choice

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The Fisk–Stratonovich integral of a constant `c` is `c` times the increment of the integrator.
-/
theorem LinearForms.const_integrand (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y) (c : ℝ) :
    IsStratonovichIntegral 𝓕 P Y (fun _ _ ↦ c) fun t ω ↦ c * (Y t ω - Y 0 ω) := by
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ c) (fun _ _ ↦ c) (fun _ _ ↦ 0) :=
    { adapted := adapted_const 𝓕 c
      isContinuousLocalMartingale := (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ c) measurable_const).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hC : IsSemimartingaleCovariation 𝓕 P (fun _ _ ↦ c) Y (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp (isSemimartingaleCovariation_of_finiteVariation h𝓕 hY hdec (.of_forall fun _ _ ↦ rfl))
  have h1 := Kallenberg.Internal.StochasticEquations.isSemimartingaleIntegral_one h𝓕 hY
  have hI : IsSemimartingaleIntegral 𝓕 P Y (fun _ _ ↦ c) fun t ω ↦ c * (Y t ω - Y 0 ω) := by
    simpa using IsSemimartingaleIntegral.linear_integrand h𝓕 h1 h1 c 0
  exact ⟨_, _, hI, hC, .of_forall fun _ _ ↦ by simp⟩

end Scalar

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Homogeneity for arbitrary versions: if `Z` is a version of `⟨α, X⟩` and `c` is a real number,
then `c Z` is a version of `⟨c α, X⟩`. -/
theorem LinearForms.smul (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : SmoothOneForm I S} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (c : ℝ) :
    IsManifoldStratonovichIntegral I 𝓕 P X (c • α : SmoothOneForm I S) fun t ω ↦ c * Z t ω := by
  refine (isManifoldStratonovichIntegral_smul_iff h𝓕 hZ (ContMDiffMap.const c) _).2 ?_
  refine FiskAlgebra.congr h𝓕 (LinearForms.const_integrand h𝓕 hZ.isContinuousSemimartingale c) (Indistinguishable.refl P _)
    (Indistinguishable.refl P _) ?_
  filter_upwards [hZ.zero] with ω hω t
  rw [hω, sub_zero]

/-- The zero process is a version of `⟨0, X⟩`. -/
theorem LinearForms.zero (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    IsManifoldStratonovichIntegral I 𝓕 P X (0 : SmoothOneForm I S) fun _ _ ↦ 0 := by
  obtain ⟨Z, hZ⟩ := (exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX (0 : SmoothOneForm I S)).1
  have h1 := LinearForms.smul h𝓕 hZ 0
  rw [smul_zero] at h1
  simpa only [zero_mul] using h1

/-- A linear map from forms to processes that gives a version of `⟨α, X⟩` for every `α` in a
spanning set does so for every smooth form `α`. -/
theorem LinearForms.of_span (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (L : SmoothOneForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ)) {s : Set (SmoothOneForm I S)} (hs : Submodule.span ℝ s = ⊤)
    (hL : ∀ α ∈ s, IsManifoldStratonovichIntegral I 𝓕 P X α (L α)) (α : SmoothOneForm I S) :
    IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  have hα : α ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
  induction hα using Submodule.span_induction with
  | mem α h => exact hL α h
  | zero =>
    rw [map_zero]
    exact LinearForms.zero h𝓕 hX
  | add α β _ _ h1 h2 =>
    rw [map_add]
    exact FormAssignment.add h𝓕 h1 h2
  | smul c α _ h1 =>
    rw [map_smul]
    exact LinearForms.smul h𝓕 h1 c

/-- The versions of `⟨α, X⟩` can be chosen for all smooth forms `α` together so that they depend
linearly on `α`, for every `ω` and all times. The equalities (ii), (iii) and (iv) of
[kallenberg2021], Theorem 35.2, still hold up to a null set that depends on the forms and functions,
since stochastic integrals are only defined up to a null set. -/
theorem exists_linearMap_isManifoldStratonovichIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    ∃ L : SmoothOneForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ), ∀ α : SmoothOneForm I S, IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  let b := Module.Free.chooseBasis ℝ (SmoothOneForm I S)
  choose Z hZ using fun i ↦ (exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX (b i)).1
  refine ⟨b.constr ℝ Z, LinearForms.of_span h𝓕 hX _ b.span_eq ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [b.constr_basis]
  exact hZ i

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
