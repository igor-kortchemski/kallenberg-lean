/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # Auxiliary results: Closure and partitions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ChecksManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Check of the class of manifolds: there are smooth partitions of unity subordinate to any open
cover. -/
theorem exists_smoothPartitionOfUnity_isSubordinate [IsManifold I ∞ S] [T2Space S] [SecondCountableTopology S] {ι : Type*} (U : ι → Set S)
    (ho : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = Set.univ) : ∃ p : SmoothPartitionOfUnity ι I S, p.IsSubordinate U := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace S := inferInstance
  have hsub : (Set.univ : Set S) ⊆ ⋃ i, U i := by
    rw [hU]
  rcases SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho hsub with ⟨p, hp⟩
  exact ⟨p, hp⟩

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: it contains the open subsets of its elements. -/
theorem isManifold_opens [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] (U : TopologicalSpace.Opens S) :
    IsManifold I ∞ U ∧ BoundarylessManifold I U ∧ T2Space U ∧ SecondCountableTopology U := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: it is closed under products. -/
theorem isManifold_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
    [SecondCountableTopology S] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S'] :
    IsManifold (I.prod I') ∞ (S × S') ∧ BoundarylessManifold (I.prod I') (S × S') ∧ T2Space (S × S') ∧
      SecondCountableTopology (S × S') := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: a smooth submanifold of a Euclidean space, given by an
embedding, is separated and has a countable base. -/
theorem t2Space_and_secondCountableTopology_of_isSmoothEmbedding {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) : T2Space S ∧ SecondCountableTopology S := by
  exact ⟨hφ.isEmbedding.t2Space, hφ.isEmbedding.secondCountableTopology⟩

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: a Lie group over a model without boundary is a boundaryless
manifold. -/
theorem isManifold_of_lieGroup [I.Boundaryless] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsManifold I ∞ G ∧ BoundarylessManifold I G := by
  exact ⟨inferInstance, inferInstance⟩

end ChecksManifold

end Kallenberg.Internal.StochasticGeometry
