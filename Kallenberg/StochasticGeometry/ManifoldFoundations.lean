/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions
public import Kallenberg.Internal.StochasticGeometry.CircleEmbedding
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.FormPullback
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.ManifoldClass
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Smooth cutoffs, manifolds and forms

[kallenberg2021], Chapter 35. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: forms and connections -/

open Manifold

/-! ### Definitions: semimartingales in a manifold -/

namespace Kallenberg

/-! ### Checks: the class of manifolds -/

section ChecksManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Check of the class of manifolds: there are smooth partitions of unity subordinate to any open
cover. -/
theorem exists_smoothPartitionOfUnity_isSubordinate [IsManifold I ∞ S] [T2Space S] [SecondCountableTopology S] {ι : Type*} (U : ι → Set S)
    (ho : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = Set.univ) : ∃ p : SmoothPartitionOfUnity ι I S, p.IsSubordinate U := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothPartitionOfUnity_isSubordinate I U ho hU

/-- Check of the class of manifolds: a function that is smooth on an open set `U` agrees, near any
point of `U`, with a smooth function on `S`. This is why `IsAffineMapOn` and
`HessianConnection.IsConvexOn` are never true for lack of a function `g`. -/
theorem exists_contMDiffMap_eventuallyEq [IsManifold I ∞ S] [T2Space S] {f : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : S} (hx : x ∈ U) : ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = f y := by
  exact Kallenberg.Internal.StochasticGeometry.exists_contMDiffMap_eventuallyEq I hU hf hx

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: it contains the open subsets of its elements. -/
theorem isManifold_opens [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] (U : TopologicalSpace.Opens S) :
    IsManifold I ∞ U ∧ BoundarylessManifold I U ∧ T2Space U ∧ SecondCountableTopology U := by
  exact Kallenberg.Internal.StochasticGeometry.isManifold_opens I U

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: it is closed under products. -/
theorem isManifold_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
    [SecondCountableTopology S] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S'] :
    IsManifold (I.prod I') ∞ (S × S') ∧ BoundarylessManifold (I.prod I') (S × S') ∧ T2Space (S × S') ∧
      SecondCountableTopology (S × S') := by
  exact Kallenberg.Internal.StochasticGeometry.isManifold_prod I I'

omit [FiniteDimensional ℝ E] in
/-- Check of the class of manifolds: a smooth submanifold of a Euclidean space, given by an
embedding, is separated and has a countable base. -/
theorem t2Space_and_secondCountableTopology_of_isSmoothEmbedding {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) : T2Space S ∧ SecondCountableTopology S := by
  exact Kallenberg.Internal.StochasticGeometry.t2Space_and_secondCountableTopology_of_isSmoothEmbedding I hφ

omit [FiniteDimensional ℝ E] in
/-- A smooth Lie group modeled on a space without boundary is a smooth manifold without boundary. -/
theorem isManifold_of_lieGroup [I.Boundaryless] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    IsManifold I ∞ G ∧ BoundarylessManifold I G := by
  exact Kallenberg.Internal.StochasticGeometry.isManifold_of_lieGroup I

/-- Check of the class of manifolds: the unit circle of `ℂ`, with the structure of Mathlib, is in
the class, and it is a submanifold of `ℂ`. -/
theorem isManifold_circle : IsManifold (𝓡 1) ∞ Circle ∧ BoundarylessManifold (𝓡 1) Circle ∧ T2Space Circle ∧ SecondCountableTopology Circle ∧
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifold_circle

end ChecksManifold

/-! ### Checks: forms -/

section ChecksForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Check of `SmoothOneForm`: the differential of a smooth function is a form. -/
theorem exists_smoothOneForm_eq_mvfderiv (f : C^∞⟮I, S; ℝ⟯) : ∃ α : SmoothOneForm I S, ∀ x, α x = mvfderiv I f x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothOneForm_eq_mvfderiv f

/-- Check of `tensorForm`: `α ⊗ β` is a smooth bilinear form, and `(α ⊗ β)(u, v) = α(u) β(v)`. -/
theorem exists_smoothBilinearForm_eq_tensorForm (α β : SmoothOneForm I S) :
    ∃ b : SmoothBilinearForm I S, ∀ x, b x = tensorForm I α β x ∧ ∀ u v : TangentSpace I x, b x u v = α x u * β x v := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm α β

/-- Check of `pullbackOneForm` and `pullbackBilinearForm`: the pull-backs of smooth forms by a
smooth map are smooth, and they are given by the formulas (1) of Chapter 35. -/
theorem exists_smoothForm_eq_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] (φ : C^∞⟮I, S; I', S'⟯)
    (α : SmoothOneForm I' S') (b : SmoothBilinearForm I' S') :
    (∃ α' : SmoothOneForm I S, ∀ x, α' x = pullbackOneForm I I' φ α x ∧ ∀ u : TangentSpace I x, α' x u = α (φ x) (mfderiv I I' φ x u)) ∧
      ∃ b' : SmoothBilinearForm I S, ∀ x, b' x = pullbackBilinearForm I I' φ b x ∧
        ∀ u v : TangentSpace I x, b' x u v = b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothForm_eq_pullback φ α b

end ChecksForms

/-! ### Checks: connections -/

section ChecksConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Check of `HessianConnection`: the form `∇f` at `x` depends only on `f` near `x`. -/
theorem HessianConnection.hessian_congr (D : HessianConnection I S) {f g : C^∞⟮I, S; ℝ⟯} {x : S} (h : ∀ᶠ y in 𝓝 x, f y = g y) :
    D.hessian f x = D.hessian g x := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_hessian_congr D h

end ChecksConnection

end Kallenberg
