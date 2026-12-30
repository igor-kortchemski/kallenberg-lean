/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.LimitTheorems.Attraction
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-! # Definitions: displacement kernels, moving particles, flats and stationarity along flats

[kallenberg2021], 30.13 to 30.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: independent displacements and constant velocities -/

namespace ProbabilityTheory

/-- For [kallenberg2021], Corollary 30.13, the displacement kernel sends `x` to the image of `ν`
under `γ ↦ x + γ`. When `ν` is a probability law, a transform of a point process for this kernel
moves the points independently by displacements of law `ν`. The book calls this a `ν`-transform for
a law `ν` on `ℝ^d`. -/
noncomputable def displacementKernel {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E] (ν : Measure E) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E ν).map fun p ↦ p.1 + p.2

end ProbabilityTheory

namespace MeasureTheory.Measure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- [kallenberg2021], Corollary 30.16: the system of particles after a time `t`: the particle
`(x, v)`, at the position `x` with the velocity `v`, becomes `(x + t v, v)`. -/
noncomputable def freeMotion [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] (t : ℝ) (μ : Measure (E × E)) : Measure (E × E) :=
  μ.map fun p ↦ (p.1 + t • p.2, p.2)

/-- [kallenberg2021], Corollary 30.15: the positions at time `t` of a system of particles with
constant velocities: the image of the measure under `(x, v) ↦ x + t v`. -/
noncomputable def positionsAt [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] (t : ℝ) (μ : Measure (E × E)) : Measure E :=
  μ.map fun p ↦ p.1 + t • p.2

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- [kallenberg2021], Corollary 30.16 (iii): the line process of a system `ζ` of particles is
space-time stationary. The particle `(x, v)` is the line `{(x + s v, s)}` of `ℝ^d × ℝ`; the shift by
`(h, -s)` maps it to the line of `(x + s v + h, v)`, see `image_spaceTime_shift_line`. So the law of
`ζ` is invariant under these maps, for all `h` and `s`. This is an invariance in law only: that `ζ`
is a random measure on the pairs `(x, v)` is a separate hypothesis. The process need not be locally
finite on the space of lines: if the velocities have an infinite mean, infinitely many lines can
meet a bounded set of space-time. -/
def IsSpaceTimeStationary {Ω E : Type*} {m : MeasurableSpace Ω} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableConstSMul ℝ E] (ζ : Ω → Measure (E × E)) (P : Measure Ω) : Prop :=
  ∀ (h : E) (s : ℝ), IdentDistrib (fun ω ↦ (ζ ω).map fun p ↦ (p.1 + s • p.2 + h, p.2)) ζ P P

/-- [kallenberg2021], Theorem 30.17: the second moment measure `E η²` of a random measure `η`, that
is the measure `E (η ⊗ η)` on `S × S`. Meant for a random measure that is almost surely σ-finite. -/
noncomputable def secondMomentMeasure {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] (η : Ω → Measure S) (P : Measure Ω) :
    Measure (S × S) :=
  P.bind fun ω ↦ (η ω).prod (η ω)

end ProbabilityTheory

/-! ### Definitions: the spaces of linear subspaces and of flats -/

section Flats

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- [kallenberg2021], before Theorem 30.17: the space `Φ_k` of the linear subspaces of dimension
`k`. Mathlib's `Module.Grassmannian` is the space of the submodules whose **quotient** has rank `k`;
it has no topology. The dimension of `E` is finite. -/
def Submodule.Grassmannian [FiniteDimensional ℝ E] (k : ℕ) : Type _ := {V : Submodule ℝ E // Module.finrank ℝ V = k}

/-- [kallenberg2021], before Theorem 30.17: the space `F_k` of the `k`-flats, the nonempty affine
subspaces of dimension `k`. -/
def AffineSubspace.Flat [FiniteDimensional ℝ E] (k : ℕ) : Type _ := {a : AffineSubspace ℝ E // (a : Set E).Nonempty ∧ Module.finrank ℝ a.direction = k}

variable {E} [FiniteDimensional ℝ E] {k : ℕ}

namespace Submodule.Grassmannian

/-- The underlying linear subspace. -/
def toSubmodule (V : Grassmannian E k) : Submodule ℝ E := V.1

/-- The image of a linear subspace under a linear isometry, that is, an orthogonal transformation.
-/
def map (g : E ≃ₗᵢ[ℝ] E) (V : Grassmannian E k) : Grassmannian E k :=
  ⟨V.1.map (g.toLinearEquiv : E →ₗ[ℝ] E), (g.toLinearEquiv.finrank_map_eq V.1).trans V.2⟩

/-- The linear subspace generated by `k` linearly independent vectors. -/
def ofLinearIndependent (v : {v : Fin k → E // LinearIndependent ℝ v}) : Grassmannian E k :=
  ⟨Submodule.span ℝ (Set.range v.1), (finrank_span_eq_card v.2).trans (Fintype.card_fin k)⟩

/-- The orthogonal projection on a linear subspace, as a map of `E` into itself. It determines the
subspace. -/
noncomputable def projection (V : Grassmannian E k) : E →L[ℝ] E := V.1.starProjection

theorem projection_injective : Function.Injective (projection (E := E) (k := k)) := by
  intro V W h
  refine Subtype.ext ?_
  rw [← V.1.range_starProjection, ← W.1.range_starProjection]
  exact congrArg (fun f : E →L[ℝ] E ↦ f.range) h

/-- The distance of two linear subspaces is the norm of the difference of the orthogonal
projections. -/
noncomputable instance instMetricSpace : MetricSpace (Grassmannian E k) := MetricSpace.induced projection projection_injective inferInstance

noncomputable instance instMeasurableSpace : MeasurableSpace (Grassmannian E k) := borel _

instance instBorelSpace : BorelSpace (Grassmannian E k) := ⟨rfl⟩

variable (E k) in
/-- [kallenberg2021], before Theorem 30.18: the rotation invariant probability measure `λ_k` on
`Φ_k`, meant for a space `E` with its Borel σ-field. It is the law of the subspace generated by `k`
independent standard Gaussian vectors, which are almost surely linearly independent if `k ≤ dim E`.
That it is the only invariant probability measure is
`isProbabilityMeasure_and_forall_map_eq_iff_eq_uniformMeasure`. If `k > dim E`, there is no subspace
of dimension `k`, and the measure is `0`. -/
noncomputable def uniformMeasure [MeasurableSpace E] [BorelSpace E] : Measure (Grassmannian E k) :=
  ((Measure.pi fun _ : Fin k ↦ stdGaussian E).comap Subtype.val).map ofLinearIndependent

end Submodule.Grassmannian

namespace AffineSubspace.Flat

/-- The underlying affine subspace. -/
def toAffineSubspace (a : Flat E k) : AffineSubspace ℝ E := a.1

/-- [kallenberg2021], before Theorem 30.17: the direction `π a` of a flat, the linear subspace of
which it is a translate. -/
def direction (a : Flat E k) : Submodule.Grassmannian E k := ⟨a.1.direction, a.2.2⟩

open scoped Pointwise in
/-- [kallenberg2021], before Theorem 30.17: the shift `θ_x` on the space of flats: `x +ᵥ a` is the
set of the points `x + y`, for `y` in `a`. -/
instance instAddAction : AddAction E (Flat E k) where
  vadd x a := ⟨x +ᵥ a.1, a.2.1.image _, by rw [AffineSubspace.pointwise_vadd_direction]; exact a.2.2⟩
  zero_vadd a := Subtype.ext (zero_vadd E a.1)
  add_vadd x y a := Subtype.ext (add_vadd x y a.1)

/-- The point of a flat nearest to `0`. -/
noncomputable def nearestPoint (a : Flat E k) : E :=
  haveI : Nonempty a.1 := a.2.1.to_subtype
  (EuclideanGeometry.orthogonalProjection a.1 0 : E)

/-- [kallenberg2021], proof of Theorem 30.18: the parametrization of a flat by its direction and its
perpendicular shift. The direction is given by the orthogonal projection on it, and the shift is the
point of the flat nearest to `0`. -/
noncomputable def coordinates (a : Flat E k) : (E →L[ℝ] E) × E := (a.direction.projection, a.nearestPoint)

theorem coordinates_injective : Function.Injective (coordinates (E := E) (k := k)) := by
  intro a b h
  have : Nonempty a.1 := a.2.1.to_subtype
  have : Nonempty b.1 := b.2.1.to_subtype
  have h1 : a.1.direction = b.1.direction :=
    congrArg Subtype.val (Submodule.Grassmannian.projection_injective (congrArg Prod.fst h))
  have h2 : a.nearestPoint = b.nearestPoint := congrArg Prod.snd h
  have ha : a.nearestPoint ∈ a.1 := EuclideanGeometry.orthogonalProjection_mem 0
  have hb : b.nearestPoint ∈ b.1 := EuclideanGeometry.orthogonalProjection_mem 0
  exact Subtype.ext (AffineSubspace.ext_of_direction_eq h1 ⟨a.nearestPoint, ha, h2 ▸ hb⟩)

/-- The distance of two flats is the maximum of the distance of the directions and of the distance
of the points nearest to `0`. A set of flats is bounded if and only if all its flats meet a common
ball, see `isBounded_flat_iff`. -/
noncomputable instance instMetricSpace : MetricSpace (Flat E k) := MetricSpace.induced coordinates coordinates_injective inferInstance

noncomputable instance instMeasurableSpace : MeasurableSpace (Flat E k) := borel _

instance instBorelSpace : BorelSpace (Flat E k) := ⟨rfl⟩

end AffineSubspace.Flat

end Flats

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace ProbabilityTheory

variable {Ω E S T : Type*} {m : MeasurableSpace Ω} [AddCommGroup E] [Module ℝ E] [VAdd E S]

/-- [kallenberg2021], before Theorem 30.18: a random measure `η` on a space `S` on which `E` acts by
shifts, such as a space of flats, is `u`-stationary if `θ_h η` has the law of `η` for every `h` in
the linear subspace `u`. For `u = ⊤` it is stationary, as before Theorem 30.17. -/
structure IsStationaryAlong [MeasurableSpace S] [Bornology S] (u : Submodule ℝ E) (η : Ω → Measure S) (P : Measure Ω) : Prop
    extends IsRandomMeasure η P where
  identDistrib_vadd : ∀ h ∈ u, IdentDistrib (fun ω ↦ (η ω).map (h +ᵥ ·)) η P P

/-- [kallenberg2021], before Theorem 30.18: a process `X` on `S`, such as a space of flats, is
`u`-stationary if the shifted process `a ↦ X (h +ᵥ a)` has the law of `X` on the product space
`S → T`, for every `h` in the linear subspace `u`. Meant for a probability measure `P` and a process
that is measurable at each point of `S`, where this agrees with the equality of the
finite-dimensional laws. -/
def IsStationaryProcessAlong [MeasurableSpace T] (u : Submodule ℝ E) (X : S → Ω → T) (P : Measure Ω) : Prop :=
  ∀ h ∈ u, IdentDistrib (fun ω a ↦ X (h +ᵥ a) ω) (fun ω a ↦ X a ω) P P

end ProbabilityTheory
