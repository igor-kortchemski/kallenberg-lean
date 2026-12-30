/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.PathwiseBracket

/-! # Auxiliary results: Monotonicity of any version

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1 (iv): a covariation process of a non-negative definite smooth
bilinear form is almost surely nondecreasing. -/
theorem IsManifoldCovariation_ae_monotone (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b : SmoothBilinearForm I S} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hb : ∀ (x : S) (u : TangentSpace I x), 0 ≤ b x u u) : ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω := by
  obtain ⟨B, hB, hBprop⟩ := exists_linearMap_isManifoldCovariation h𝓕 hV.isManifoldSemimartingale
  have hVB : Indistinguishable P V (B b) :=
    ((exists_isManifoldCovariation_and_unique h𝓕 hV.isManifoldSemimartingale b).2 (B b) V (hB b)).1 hV |>.2
  filter_upwards [hVB, hBprop] with ω hVBω hBω
  intro s t hst
  change V s ω ≤ V t ω
  rw [hVBω s, hVBω t]
  exact hBω.2 b hb hst

end Covariation

end Kallenberg.Internal.StochasticGeometry
