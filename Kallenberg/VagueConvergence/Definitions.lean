/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.PointProcesses.MarkedDefinitions

/-! # Definitions of vague and weak convergence

[kallenberg2021], Chapter 23.

The setting is a separable, complete metric space with its Borel σ-field; boundedness refers to the
metric. The vague topology is defined using bounded, continuous, nonnegative functions with bounded
support. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions -/

namespace MeasureTheory

section Topology

variable {S : Type*}

/-- [kallenberg2021], before Theorem 23.15: the class `Ĉ_S` of the bounded, continuous functions
`f ≥ 0` whose support is bounded. In a metric space the support is bounded for the metric; it need
not be relatively compact. -/
structure IsVagueTestFunction [TopologicalSpace S] [Bornology S] (f : S → ℝ≥0) : Prop where
  continuous : Continuous f
  exists_le : ∃ C : ℝ≥0, ∀ s, f s ≤ C
  isBounded_support : Bornology.IsBounded (Function.support f)

/-- [kallenberg2021], before Theorem 23.15: the vague topology on the space `𝓜_S` of the measures
that are finite on bounded sets. It is induced by the maps `μ ↦ μ f`, for `f` in `Ĉ_S`. The numbers
`μ f` are finite; they are written in `[0, ∞]`. It is a global instance, since neither Mathlib nor
the library has another topology on this type. -/
noncomputable instance BoundedlyFiniteMeasure.instTopologicalSpace [TopologicalSpace S] [MeasurableSpace S] [Bornology S] :
    TopologicalSpace (BoundedlyFiniteMeasure S) :=
  TopologicalSpace.induced
    (fun (μ : BoundedlyFiniteMeasure S) (f : {f : S → ℝ≥0 // IsVagueTestFunction f}) ↦ ∫⁻ s, f.1 s ∂(μ : Measure S)) inferInstance

open Classical in
/-- The version in `𝓜_S` of a measure on `S`: the measure itself if it is finite on bounded sets,
and `0` otherwise. -/
noncomputable def Measure.boundedlyFiniteVersion [MeasurableSpace S] [Bornology S] (μ : Measure S) : BoundedlyFiniteMeasure S :=
  if h : μ.IsBoundedlyFinite then ⟨μ, h⟩ else ⟨0, inferInstance⟩

open Classical in
/-- The version in the space `FiniteMeasure S` of a measure on `S`: the measure itself if it is
finite, and `0` otherwise. -/
noncomputable def Measure.finiteVersion [MeasurableSpace S] (μ : Measure S) : FiniteMeasure S :=
  if h : IsFiniteMeasure μ then ⟨μ, h⟩ else 0

/-- [kallenberg2021], before Lemma 1.9: a class `C` of bounded measurable sets is dissecting, in the
topological sense, if every open set is a countable union of sets of `C`, and every bounded
measurable set is covered by finitely many sets of `C`. This is stronger than the measurable
condition in `IsDissectingSemiring`, see `isDissectingSemiring_of_isTopologicallyDissecting` and
`exists_isDissectingRing_not_tendstoInLawVague`. -/
structure IsTopologicallyDissecting [TopologicalSpace S] [MeasurableSpace S] [Bornology S] (C : Set (Set S)) : Prop where
  measurableSet_and_isBounded : ∀ B ∈ C, MeasurableSet B ∧ Bornology.IsBounded B
  exists_countable_eq_sUnion : ∀ G : Set S, IsOpen G → ∃ A ⊆ C, A.Countable ∧ G = ⋃₀ A
  exists_finset_subset_sUnion : ∀ B, MeasurableSet B → Bornology.IsBounded B →
    ∃ J : Finset (Set S), (↑J : Set (Set S)) ⊆ C ∧ B ⊆ ⋃₀ (↑J : Set (Set S))

/-- [kallenberg2021], before Theorem 23.22: local convergence in total variation of measures,
`‖μ_i - ν‖_B → 0` for every bounded measurable set `B`. The distance `etvDist` is the full variation
of the difference, with values in `[0, ∞]`. -/
def Measure.TendstoLocallyInTotalVariation {ι : Type*} [MeasurableSpace S] [Bornology S] (μ : ι → Measure S) (l : Filter ι)
    (ν : Measure S) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → Tendsto (fun i ↦ etvDist ((μ i).restrict B) (ν.restrict B)) l (𝓝 0)

end Topology

end MeasureTheory

namespace ProbabilityTheory

section Convergence

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {Ω' : Type*} {m' : MeasurableSpace Ω'}

/-- [kallenberg2021], before Theorem 23.16: the class `Ŝ_ξ` of the bounded measurable sets `B` with
`ξ ∂B = 0` almost surely. -/
def boundedContinuitySets {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] (ξ : Ω' → Measure S) (P' : Measure Ω') :
    Set (Set S) :=
  {B | MeasurableSet B ∧ Bornology.IsBounded B ∧ ∀ᵐ ω ∂P', ξ ω (frontier B) = 0}

/-- Convergence in law in a topological space `E`: `E F(X_i) → E F(Z)` for every bounded continuous
`F : E → ℝ`. If the open sets of `E` are measurable, this is Mathlib's `TendstoInDistribution`, see
`tendstoInLaw_iff_tendstoInDistribution`. It is stated by the test functions so that the definition
does not contain the proof that the open sets of `𝓜_S` are measurable. Meant for maps `X_i`, `Z`
such that the variables `F(X_i)`, `F(Z)` are measurable. -/
def TendstoInLaw {E : Type*} [TopologicalSpace E] (X : ∀ i, Ω i → E) (l : Filter ι) (Z : Ω' → E) (P : ∀ i, Measure (Ω i))
    (P' : Measure Ω') : Prop :=
  ∀ F : E →ᵇ ℝ, Tendsto (fun i ↦ ∫ ω, F (X i ω) ∂P i) l (𝓝 (∫ ω, F (Z ω) ∂P'))

/-- [kallenberg2021], before Theorem 23.16: the convergence in distribution `ξ_i → ζ` of random
measures for the vague topology (`vd` in the book): the laws on `𝓜_S` converge weakly, where `𝓜_S`
has the vague topology. The older `TendstoVaguelyInDistribution` tests with compact supports only,
one function at a time; see `tendstoInLawVague_iff_tendstoVaguelyInDistribution`. -/
def TendstoInLawVague {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] (ξ : ∀ i, Ω i → Measure S) (l : Filter ι)
    (ζ : Ω' → Measure S) (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  TendstoInLaw (fun i ω ↦ (ξ i ω).boundedlyFiniteVersion) l (fun ω ↦ (ζ ω).boundedlyFiniteVersion) P P'

/-- [kallenberg2021], Theorem 23.20: the convergence in distribution `ξ_i → ζ` of almost surely
bounded random measures for the weak topology (`wd` in the book): the laws on the space of the
finite measures converge weakly, where this space has the weak topology. -/
def TendstoInLawWeak {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (ξ : ∀ i, Ω i → Measure S)
    (l : Filter ι) (ζ : Ω' → Measure S) (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  TendstoInLaw (fun i ω ↦ (ξ i ω).finiteVersion) l (fun ω ↦ (ζ ω).finiteVersion) P P'

/-- [kallenberg2021], Theorem 23.21: the joint convergence in distribution `(ξ_i, η_i) → (ζ, θ)` in
`𝓜_S × 𝓜_T`, for the product of the vague topologies. -/
def TendstoInLawVaguePair {S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] [TopologicalSpace T]
    [MeasurableSpace T] [Bornology T] (ξ : ∀ i, Ω i → Measure S) (η : ∀ i, Ω i → Measure T) (l : Filter ι) (ζ : Ω' → Measure S)
    (θ : Ω' → Measure T) (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  TendstoInLaw (fun i ω ↦ ((ξ i ω).boundedlyFiniteVersion, (η i ω).boundedlyFiniteVersion)) l
    (fun ω ↦ ((ζ ω).boundedlyFiniteVersion, (θ ω).boundedlyFiniteVersion)) P P'

/-- [kallenberg2021], Theorem 23.15: a family of random measures is vaguely tight if its laws on
`𝓜_S`, with the vague topology, form a tight set. The random measures may be defined on different
probability spaces. -/
def IsVaguelyTight {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] (ξ : ∀ i, Ω i → Measure S)
    (P : ∀ i, Measure (Ω i)) : Prop :=
  IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (ξ i ω).boundedlyFiniteVersion)

/-- [kallenberg2021], Theorem 23.15: a family of almost surely bounded random measures is weakly
tight if its laws on the space of the finite measures, with the weak topology, form a tight set. -/
def IsWeaklyTight {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (ξ : ∀ i, Ω i → Measure S)
    (P : ∀ i, Measure (Ω i)) : Prop :=
  IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (ξ i ω).finiteVersion)

/-- [kallenberg2021], before Theorem 23.22: convergence in total variation of the laws of random
measures (`ud` in the book). The laws are on `Measure S`. -/
def TendstoInLawTotalVariation {S : Type*} [MeasurableSpace S] (ξ : ∀ i, Ω i → Measure S) (l : Filter ι) (ζ : Ω' → Measure S)
    (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  Tendsto (fun i ↦ etvDist ((P i).map (ξ i)) (P'.map ζ)) l (𝓝 0)

/-- [kallenberg2021], before Theorem 23.22: local convergence in total variation of the laws of
random measures (`uld` in the book): for every bounded measurable set `B`, the laws of the
restrictions to `B` converge in total variation. -/
def TendstoInLawLocalTotalVariation {S : Type*} [MeasurableSpace S] [Bornology S] (ξ : ∀ i, Ω i → Measure S) (l : Filter ι)
    (ζ : Ω' → Measure S) (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B →
    TendstoInLawTotalVariation (fun i ω ↦ (ξ i ω).restrict B) l (fun ω ↦ (ζ ω).restrict B) P P'

/-- [kallenberg2021], before Theorem 23.22: local convergence in total variation, in probability
(`ulP` in the book): `‖η_i - θ‖_B → 0` in probability for every bounded measurable set `B`. All the
random measures are defined on the same probability space. -/
def TendstoInMeasureLocalTotalVariation {Ω₀ S : Type*} {m₀ : MeasurableSpace Ω₀} [MeasurableSpace S] [Bornology S]
    (η : ι → Ω₀ → Measure S) (l : Filter ι) (θ : Ω₀ → Measure S) (P : Measure Ω₀) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → ∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun i ↦ P {ω | ε ≤ etvDist ((η i ω).restrict B) ((θ ω).restrict B)}) l (𝓝 0)

end Convergence

end ProbabilityTheory
