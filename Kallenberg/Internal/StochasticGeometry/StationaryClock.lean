/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.BoundedMotion
import Kallenberg.StochasticCalculus.CovariationChecks
-- `import all` for the private `decomposition_const`
import all Kallenberg.Internal.StochasticGeometry.ProjectedBracket

/-! # Auxiliary results: The constant counterexample

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe u w

namespace Kallenberg.Internal.StochasticGeometry

section ScalarConstants

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- The covariation of two real processes that are constant in time is zero. -/
private lemma isSemimartingaleCovariation_const (c d : ℝ) :
    IsSemimartingaleCovariation 𝓕 P (fun _ _ ↦ c) (fun _ _ ↦ d) (fun _ _ ↦ 0) := by
  have hd : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ d) :=
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ d) measurable_const).1
  have hcov : IsCovariation 𝓕 P (fun _ _ ↦ c) (fun _ _ ↦ d) (fun _ _ ↦ 0) :=
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ c) measurable_const).2.2
      (fun _ _ ↦ d) hd
  exact ⟨fun _ _ ↦ c, fun _ _ ↦ 0, fun _ _ ↦ d, fun _ _ ↦ 0,
    decomposition_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => c) measurable_const,
    decomposition_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => d) measurable_const, hcov⟩

end ScalarConstants

section ConstantProcess

variable {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} {D : HessianConnection 𝓘(ℝ, ℝ) U}
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A constant process in an open subset of the line is an isotropic martingale. -/
private lemma isIsotropicMartingale_const (h𝓕 : 𝓕.IsCompleteFor P) (x : U) :
    IsIsotropicMartingale ρ D 𝓕 P (fun _ _ ↦ x) := by
  have hξ : ∀ f : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯, Measurable[𝓕 0] fun _ : Ω ↦ f x := fun _ ↦ measurable_const
  obtain ⟨hLD, -⟩ := Kallenberg.isLocalDrift_and_isLocalDiffusionRate_const h𝓕 D (ξ := fun _ : Ω ↦ x) hξ
  have hM : IsConnectionMartingale D 𝓕 P (fun _ _ ↦ x) :=
    (Kallenberg.IsLocalDrift.isConnectionMartingale_iff h𝓕 hLD).2 (by
      filter_upwards with ω
      filter_upwards with t
      rfl)
  refine ⟨hM, ?_⟩
  intro f g _hfg
  refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
  · simpa using isSemimartingaleCovariation_const (P := P) (𝓕 := 𝓕) (c := f x) (d := f x)
  · simpa using isSemimartingaleCovariation_const (P := P) (𝓕 := 𝓕) (c := g x) (d := g x)

/-- A constant process has the zero rate process. -/
private lemma isRateProcess_const (D : HessianConnection 𝓘(ℝ, ℝ) U) (h𝓕 : 𝓕.IsCompleteFor P) (x : U) :
    IsRateProcess ρ 𝓕 P (fun _ _ ↦ x) (fun _ _ ↦ 0) := by
  have hξ : ∀ f : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯, Measurable[𝓕 0] fun _ : Ω ↦ f x := fun _ ↦ measurable_const
  obtain ⟨-, hLDR⟩ := Kallenberg.isLocalDrift_and_isLocalDiffusionRate_const h𝓕 D (ξ := fun _ : Ω ↦ x) hξ
  refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
  · simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using
      hLDR.isManifoldCovariation ρ.toSmoothBilinearForm
  · simp [Module.finrank_self]

/-- A counterexample for the reading of [kallenberg2021], Theorem 35.22 (iii), in which the formula
`M = B ∘ T` requires `B` to be defined for all times. In the Euclidean interval `(0, 1)`, a constant
process is an isotropic martingale with clock `0` on a filtered probability space satisfying the
usual conditions. There is no Brownian motion `B` in the interval defined for all times on any such
space. -/
theorem isIsotropicMartingale_const_and_not_isManifoldBrownianMotion (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) (x : U) :
    IsIsotropicMartingale ρ D 𝓕 P (fun _ _ ↦ x) ∧ IsRateProcess ρ 𝓕 P (fun _ _ ↦ x) (fun _ _ ↦ 0) ∧
      ∀ (Ω' : Type w) (m' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P'] (𝓖 : Filtration ℝ≥0 m') [𝓖.IsRightContinuous], 𝓖.IsCompleteFor P' →
        ∀ B : ℝ≥0 → Ω' → U, ¬ IsManifoldBrownianMotion ρ D 𝓖 P' B := by
  refine ⟨isIsotropicMartingale_const h𝓕 x, isRateProcess_const D h𝓕 x, ?_⟩
  intro Ω' m' P' _ 𝓖 _ h𝓖 B
  exact not_isManifoldBrownianMotion_Ioo h𝓖 hU hρ hD B

end ConstantProcess

end Kallenberg.Internal.StochasticGeometry
