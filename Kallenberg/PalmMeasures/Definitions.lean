/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.Measure.Definitions
public import Kallenberg.Invariance.Groups
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.VagueConvergence.Definitions

/-! # Definitions for Palm and Gibbs kernels

[kallenberg2021], Chapters 1 and 30 to 31.

The Campbell measure is defined for any measure `P`. Palm kernels name their supporting measure,
which need not always be a supporting measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: Campbell measures and Palm kernels -/

namespace ProbabilityTheory

section Palm

variable {Ω S T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], before Theorem 31.1: the Campbell measure `C_{ξ,η}` on `S × T`, with
`C_{ξ,η} f = E ∫ ξ(ds) f(s, η)`. The measure `P` need not be a probability measure. -/
noncomputable def campbellMeasure (ξ : Ω → Measure S) (η : Ω → T) (P : Measure Ω) : Measure (S × T) :=
  P.bind fun ω ↦ (ξ ω).map fun s ↦ (s, η ω)

/-- [kallenberg2021], after Theorem 31.1: a supporting measure of `ξ` is a σ-finite measure with the
same null sets as the intensity `E ξ`. -/
structure IsSupportingMeasure (ν : Measure S) (ξ : Ω → Measure S) (P : Measure Ω) : Prop where
  sigmaFinite : SigmaFinite ν
  absolutelyContinuous : ν ≪ P.bind ξ
  absolutelyContinuous_intensity : P.bind ξ ≪ ν

/-- [kallenberg2021], Theorem 31.1: `κ` is a Palm kernel of `η` with respect to `ξ`, for the
σ-finite measure `ν`, if `C_{ξ,η} = ν ⊗ κ`. The kernel is s-finite and jointly σ-finite, as Theorem
3.4 gives it. The measure `ν` need not be a supporting measure: only `E ξ ≪ ν` follows. This permits
`ν = λ` when `ξ = 0`; the statements that need a supporting measure say so. -/
structure IsPalmKernel (κ : Kernel S T) (ν : Measure S) (ξ : Ω → Measure S) (η : Ω → T) (P : Measure Ω) : Prop where
  sigmaFinite : SigmaFinite ν
  isSFiniteKernel : IsSFiniteKernel κ
  isJointlySigmaFinite : Kernel.IsJointlySigmaFinite κ
  campbellMeasure_eq : campbellMeasure ξ η P = ν ⊗ₘ κ

/-- [kallenberg2021], before Theorem 31.13: a version `ρ` of the conditional intensity `E(ξ | η)`,
as a kernel from `T` to `S`. It is defined by the disintegration
`C_{ξ,η}(ds dt) = P{η ∈ dt} ρ_t(ds)`. It then satisfies `ρ_η B = E(ξ B | η)` almost surely, for each
`B`; but when these variables are infinite they do not determine `ρ`, and the disintegration does.
-/
structure IsConditionalIntensity (ρ : Kernel T S) (ξ : Ω → Measure S) (η : Ω → T) (P : Measure Ω) : Prop where
  sFinite_map : SFinite (P.map η)
  isSFiniteKernel : IsSFiniteKernel ρ
  map_swap_campbellMeasure_eq : (campbellMeasure ξ η P).map Prod.swap = P.map η ⊗ₘ ρ

end Palm

end ProbabilityTheory

/-! ### Definitions: stationarity and Palm measures at the origin -/

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 31.2: the joint action `θ_r (μ, t) = (θ_r μ, r t)` on
`𝓜_S × T`, where `θ_r μ` is the image of `μ` under `s ↦ r s`. -/
@[to_additive /-- [kallenberg2021], before Theorems 31.2 and 31.3: the joint shift `θ_r (μ, t) = (θ_r μ, r + t)`
on `𝓜_S × T`, where `θ_r μ` is the image of `μ` under `s ↦ r + s`. -/]
noncomputable def Measure.smulPair {G S T : Type*} [MeasurableSpace S] [SMul G S] [SMul G T] (r : G) (z : Measure S × T) : Measure S × T :=
  (z.1.map (r • ·), r • z.2)

/-- [kallenberg2021], before Theorem 31.3: the Voronoi cell of `0` for a measure `μ` on `ℝ^d`: the
points `x` such that the open ball centred at `x` with radius `|x|` has no mass. -/
def voronoiCell {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) : Set E := {x | μ (Metric.ball x ‖x‖) = 0}

open Classical in
/-- [kallenberg2021], before Theorem 31.3: the points `… ≤ t_0 ≤ 0 < t_1 ≤ …` of a point measure on
`ℝ`, in increasing order, repeated according to their multiplicity. The value is `∞` or `-∞` if
there is no such point. -/
noncomputable def orderedPoint (μ : Measure ℝ) (n : ℤ) : EReal :=
  if 0 < n then sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 0 < t ∧ (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 t)})
  else sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | t ≤ 0 ∧ ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc t 0)})

/-- [kallenberg2021], Chapter 1, before Lemma 1.9, used in Theorem 31.9: a dissection system
`(I_{nj})`: nested partitions of the space into bounded measurable sets, which generate the σ-field,
such that every bounded set is covered by finitely many sets of each partition. Some sets can be
empty, so finite partitions are included. In a topological space the book also asks that the
`I_{nj}` contain arbitrarily small neighbourhoods of each point; no statement here needs it. -/
structure IsDissectionSystem {S : Type*} [MeasurableSpace S] [Bornology S] (I : ℕ → ℕ → Set S) : Prop where
  measurableSet : ∀ n j, MeasurableSet (I n j)
  isBounded : ∀ n j, Bornology.IsBounded (I n j)
  pairwise_disjoint : ∀ n, Pairwise (Function.onFun Disjoint (I n))
  iUnion_eq_univ : ∀ n, ⋃ j, I n j = Set.univ
  nested : ∀ n j, ∃ i, I (n + 1) j ⊆ I n i
  generateFrom_eq : MeasurableSpace.generateFrom {A | ∃ n j, A = I n j} = ‹MeasurableSpace S›
  exists_finset_cover : ∀ n B, Bornology.IsBounded B → ∃ J : Finset ℕ, B ⊆ ⋃ j ∈ J, I n j

end MeasureTheory

namespace ProbabilityTheory

section Stationary

variable {Ω S T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], before Theorem 31.2: the pair `(ξ, η)` is `G`-stationary if `θ_r (ξ, η)` has
the law of `(ξ, η)`, for every `r` in `G`. -/
@[to_additive /-- [kallenberg2021], before Theorems 31.2 and 31.3: the pair `(ξ, η)` is stationary under the
additive group `G` if `θ_r (ξ, η)` has the law of `(ξ, η)`, for every `r` in `G`. -/]
def IsSMulStationaryPair (G : Type*) [SMul G S] [SMul G T] (ξ : Ω → Measure S) (η : Ω → T) (P : Measure Ω) : Prop :=
  ∀ r : G, IdentDistrib (fun ω ↦ Measure.smulPair r (ξ ω, η ω)) (fun ω ↦ (ξ ω, η ω)) P P

/-- [kallenberg2021], Lemma 30.9: the law of the random measure `ξ` on an additive group is
invariant under the translations. Local finiteness is not part of the definition. -/
def IsTranslationStationary [Add S] (ξ : Ω → Measure S) (P : Measure Ω) : Prop :=
  ∀ r : S, IdentDistrib (fun ω ↦ (ξ ω).map (r + ·)) ξ P P

/-- [kallenberg2021], Lemma 30.9 (ii): a stationary random closed set `φ` in a topological additive
group. The sets `φ ω` are almost surely closed, the events `{φ ∩ G ≠ ∅}` are measurable for the open
sets `G`, and their joint laws are invariant under the translations. -/
structure IsStationaryRandomClosedSet {E : Type*} [TopologicalSpace E] [AddGroup E] (φ : Ω → Set E) (P : Measure Ω) : Prop where
  ae_isClosed : ∀ᵐ ω ∂P, IsClosed (φ ω)
  measurableSet_hit : ∀ U : Set E, IsOpen U → MeasurableSet {ω | (φ ω ∩ U).Nonempty}
  measure_hit_translate : ∀ (r : E) (F : Finset (Set E)), (∀ U ∈ F, IsOpen U) →
    P {ω | ∀ U ∈ F, (φ ω ∩ (r + ·) '' U).Nonempty} = P {ω | ∀ U ∈ F, (φ ω ∩ U).Nonempty}

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [AddAction E T]

/-- [kallenberg2021], Theorem 31.2 (ii), formula (1) at `r = 0`: the measure
`E ∫_B 1{θ_{-x} (ξ, η) ∈ ·} ξ(dx)` on `𝓜_E × T`. If `B` has volume `1`, it is the joint Palm measure
`𝓛(ξ, η ‖ ξ)_0` of a stationary pair, and it does not depend on `B`. -/
noncomputable def palmMeasureOn (B : Set E) (ξ : Ω → Measure E) (η : Ω → T) (P : Measure Ω) : Measure (Measure E × T) :=
  P.bind fun ω ↦ ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)

variable {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]

/-- [kallenberg2021], after Theorem 31.2: the joint Palm measure `𝓛(ξ, η ‖ ξ)_0` of a stationary
pair on `ℝ^d`, computed with the unit cube. Its mass is `E ξ [0, 1)^d`, which can be infinite. -/
noncomputable def palmMeasure (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (P : Measure Ω) :
    Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  palmMeasureOn (Kallenberg.euclideanCube 1) ξ η P

/-- [kallenberg2021], before Theorem 31.5: the Palm distribution, that is the Palm measure divided
by its mass. It is a probability measure when the intensity of `ξ` is finite and not `0`. -/
noncomputable def palmDistribution (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (P : Measure Ω) :
    Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  (palmMeasure ξ η P Set.univ)⁻¹ • palmMeasure ξ η P

end Stationary

section CycleStationary

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T]

/-- [kallenberg2021], before Theorem 31.4: `Q` is a time-stationary law, or pseudo-law, of a pair of
a simple point process on `ℝ` and an element of `T`: it is invariant under the shifts `θ_r`. -/
structure IsTimeStationaryLaw (Q : Measure (Measure ℝ × T)) : Prop where
  ae_isBoundedlyFinite : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite
  ae_isSimplePointMeasure : ∀ᵐ z ∂Q, z.1.IsSimplePointMeasure
  isStationary : IsVAddStationaryPair ℝ (Prod.fst : Measure ℝ × T → Measure ℝ) Prod.snd Q

/-- [kallenberg2021], before Theorem 31.4: `Q` is a cycle-stationary law, or pseudo-law, of a pair
of a simple point process on `ℝ` and an element of `T`: there are infinitely many points on both
sides of `0`, and `Q` is invariant under the random shifts `θ_{-t_n}` that move the point `t_n` to
`0`. -/
structure IsCycleStationaryLaw (Q : Measure (Measure ℝ × T)) : Prop where
  ae_isBoundedlyFinite : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite
  ae_isSimplePointMeasure : ∀ᵐ z ∂Q, z.1.IsSimplePointMeasure
  ae_eq_top : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞
  identDistrib : ∀ n : ℤ, IdentDistrib (fun z ↦ Measure.vaddPair (-(orderedPoint z.1 n).toReal) z) id Q Q

/-- [kallenberg2021], Theorem 31.4: the map from the time-stationary laws to the cycle-stationary
ones: the joint Palm measure at `0`. -/
noncomputable def timeToCycle (Q : Measure (Measure ℝ × T)) : Measure (Measure ℝ × T) :=
  palmMeasureOn (Set.Ico 0 1) Prod.fst Prod.snd Q

/-- [kallenberg2021], Theorem 31.4: the map from the cycle-stationary laws to the time-stationary
ones: `E ∫_0^{t_1(ξ)} 1{θ_{-r} (ξ, η) ∈ ·} dr`. -/
noncomputable def cycleToTime (Q : Measure (Measure ℝ × T)) : Measure (Measure ℝ × T) :=
  Q.bind fun z ↦ (volume.restrict {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}).map fun r ↦ Measure.vaddPair (-r) z

end CycleStationary

/-! ### Definitions: mixed Poisson and binomial laws -/

section Mixed

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 31.10: the law, or pseudo-law, of a mixed Poisson process based
on `λ`, where `m` is the law of the mixing variable `α`. In the notation of the book it is
`M(λ, φ)`, with `φ(t) = ∫ e^{-ta} m(da)`. -/
noncomputable def mixedPoissonLaw [Bornology S] (lam : Measure S) (m : Measure ℝ≥0) : Measure (Measure S) :=
  m.bind fun a ↦ poissonKernel S ((a : ℝ≥0∞) • lam)

/-- [kallenberg2021], before Theorem 31.10: the law, or pseudo-law, of a mixed binomial process
based on the probability measure `μ`, where `m` is the law of the number `κ` of points. In the
notation of the book it is `M(λ, φ)`, with `μ = λ / ‖λ‖` and `φ(t) = ∑ₙ m{n} (1 - t / ‖λ‖)ⁿ`. -/
noncomputable def mixedBinomialLaw (μ : Measure S) (m : Measure ℕ) : Measure (Measure S) := m.bind (binomialProcessLaw μ)

end Mixed

end ProbabilityTheory

/-! ### Definitions: compound Campbell measures, Gibbs and Papangelou kernels -/

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- [kallenberg2021], before Theorem 31.14: the ways to remove finitely many points from the point
measure `∑_i δ_{σ i}`. It is the counting measure on the finite sets `J` of indices, transported by
`J ↦ (∑_{i ∈ J} δ_{σ i}, ∑_{i ∉ J} δ_{σ i})`: first the points removed, then the remaining ones. -/
noncomputable def deletionsOfAtoms {ι : Type*} (σ : ι → S) : Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  Measure.sum fun J : Finset ι ↦ Measure.dirac
    ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion,
      (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion)

open Classical in
/-- [kallenberg2021], before Theorem 31.14: the measure `deletionsOfAtoms σ` for an enumeration `σ`
of the points of `μ`, counted with their multiplicity. It does not depend on `σ`, see
`finiteDeletions_sum_dirac`. If `μ` is not a point measure that is finite on bounded sets, the value
is `0`. -/
noncomputable def finiteDeletions (μ : Measure S) : Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  if h : μ.IsBoundedlyFinite ∧ ∃ (N : Set ℕ) (σ : N → S), μ = Measure.sum fun i ↦ Measure.dirac (σ i) then
    deletionsOfAtoms h.2.choose_spec.choose
  else 0

end MeasureTheory.Measure

namespace ProbabilityTheory

section Gibbs

variable {Ω S T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], before Theorem 31.14: the compound Campbell measure `C` of a point process
`ξ`, on `𝓜_S × 𝓜_S`: `C f = E ∑_{μ ≤ ξ} f(μ, ξ - μ)`, where the sum is over the finite sets of
points of `ξ`, counted with their multiplicity. -/
noncomputable def compoundCampbellMeasure [Bornology S] (ξ : Ω → Measure S) (P : Measure Ω) :
    Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  P.bind fun ω ↦ (ξ ω).finiteDeletions

/-- [kallenberg2021], before Theorem 31.10 and before Theorem 31.16: the reduced Campbell measure
`E ∫ ξ(ds) 1{(s, ξ - δ_s) ∈ ·}` of a point process, on `S × 𝓜_S`. -/
noncomputable def reducedCampbellMeasure [Bornology S] (ξ : Ω → Measure S) (P : Measure Ω) : Measure (S × BoundedlyFiniteMeasure S) :=
  P.bind fun ω ↦ (ξ ω).map fun s ↦ (s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion)

/-- [kallenberg2021], before Theorem 31.14: `κ` is the maximal kernel such that `ν ⊗ κ ≤ ρ`, up to a
`ν`-null set. -/
structure Kernel.IsMaximalPartialDisintegration (κ : Kernel S T) (ν : Measure S) (ρ : Measure (S × T)) : Prop where
  sFinite : SFinite ν
  isSFiniteKernel : IsSFiniteKernel κ
  compProd_le : ν ⊗ₘ κ ≤ ρ
  ae_le_of_compProd_le : ∀ κ' : Kernel S T, IsSFiniteKernel κ' → ν ⊗ₘ κ' ≤ ρ → ∀ᵐ s ∂ν, κ' s ≤ κ s

/-- [kallenberg2021], before Theorem 31.14: `G` is a Gibbs kernel of the point process `ξ`: the
maximal kernel `G` such that `E ∫ G(ξ, dμ) f(μ, ξ) ≤ E ∑_{μ ≤ ξ} f(μ, ξ - μ)` for all `f ≥ 0`. The
book writes `Γ = G(ξ, ·)`. -/
def IsGibbsKernel [Bornology S] (G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)) (ξ : Ω → Measure S) (P : Measure Ω) :
    Prop :=
  G.IsMaximalPartialDisintegration (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ((compoundCampbellMeasure ξ P).map Prod.swap)

/-- [kallenberg2021], before Theorem 31.16: `g` is a Papangelou kernel of the point process `ξ`: the
maximal kernel `g` such that `E ∫ g(ξ, ds) f(s, ξ) ≤ E ∫ ξ(ds) f(s, ξ - δ_s)` for all `f ≥ 0`. The
book writes `γ = g(ξ, ·)`. -/
def IsPapangelouKernel [Bornology S] (g : Kernel (BoundedlyFiniteMeasure S) S) (ξ : Ω → Measure S) (P : Measure Ω) : Prop :=
  g.IsMaximalPartialDisintegration (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ((reducedCampbellMeasure ξ P).map Prod.swap)

/-- [kallenberg2021], before Theorem 31.19: `Q` is a kernel of reduced, compound Palm measures of
the point process `ξ`, for the σ-finite measure `ν`: a disintegration `C = ν ⊗ Q` of the compound
Campbell measure with respect to the removed points. -/
structure IsReducedPalmKernel [Bornology S] (Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S))
    (ν : Measure (BoundedlyFiniteMeasure S)) (ξ : Ω → Measure S) (P : Measure Ω) : Prop where
  sigmaFinite : SigmaFinite ν
  isSFiniteKernel : IsSFiniteKernel Q
  isJointlySigmaFinite : Kernel.IsJointlySigmaFinite Q
  compoundCampbellMeasure_eq : compoundCampbellMeasure ξ P = ν ⊗ₘ Q

/-- [kallenberg2021], Theorem 31.15: the conditional probability `P(ξ B = 0 | 1_{Bᶜ} ξ)`, with
values in `[0, ∞]`. -/
noncomputable def condVoidProb (ξ : Ω → Measure S) (B : Set S) (P : Measure Ω) : Ω → ℝ≥0∞ :=
  P⁻[{ω | ξ ω B = 0}.indicator 1 | MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance]

/-- [kallenberg2021], before Theorem 31.17: condition (Σ): for every bounded measurable set `B`,
almost surely `P(ξ B = 0 | 1_{Bᶜ} ξ) > 0`. -/
def HasPosCondVoidProb [Bornology S] (ξ : Ω → Measure S) (P : Measure Ω) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → ∀ᵐ ω ∂P, 0 < condVoidProb ξ B P ω

end Gibbs

end ProbabilityTheory
