/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion

/-! # Auxiliary results: Adaptedness from smooth functions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Adapted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

omit [BoundarylessManifold I S] [IsProbabilityMeasure P] in
/-- Check of `IsManifoldSemimartingale`: such a process is adapted, for the Borel σ-field of `S`. -/
theorem IsManifoldSemimartingale_adapted [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) : Adapted 𝓕 X := by
  intro t
  let : MeasurableSpace Ω := 𝓕 t
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  refine measurable_of_isOpen (f := X t) fun U hU => ?_
  obtain ⟨f, hfsupp, hfsmooth, -⟩ :=
    IsOpen.exists_contMDiff_support_eq (I := I) (n := ⊤) hU
  let F : C^∞⟮I, S; ℝ⟯ := ⟨f, hfsmooth⟩
  have hF : Measurable[𝓕 t] fun ω => F (X t ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.adapted
      (hX.isContinuousSemimartingale F) t
  have hpre : (X t) ⁻¹' U = (fun ω => F (X t ω)) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext ω
    change X t ω ∈ U ↔ f (X t ω) ≠ 0
    rw [← hfsupp, Function.mem_support]
  rw [hpre]
  exact hF (measurableSet_singleton (0 : ℝ)).compl

end Adapted

end Kallenberg.Internal.StochasticGeometry
