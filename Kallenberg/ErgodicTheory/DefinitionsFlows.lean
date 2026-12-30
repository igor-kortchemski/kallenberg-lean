/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.ErgodicTheory.Definitions

/-! # Invariant fields, stationary measures and information

[kallenberg2021], 25.16, 25.18, 25.25, 25.27, 25.29, 25.30.

The invariant σ-field of a random measure is the inverse image of the exactly invariant σ-field of
its shifts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

/-! ### Definitions: σ-fields and laws attached to the shifts -/

namespace MeasurableSpace

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 25.25: the tail σ-field `𝓣 = ⋂_t σ(θ_t)` of a family of maps
`θ t`, such as the shifts of a space of paths. A set is in `σ(θ_t)` if it is the inverse image under
`θ_t` of a measurable set. -/
@[instance_reducible]
def jointTail {A : Type*} (θ : A → S → S) : MeasurableSpace S := ⨅ t, MeasurableSpace.comap (θ t) ‹MeasurableSpace S›

/-- The measurable sets `I` such that, for every `t`, the symmetric difference of `(T t)⁻¹ I` and
`I` is `μ`-null. These are the sets of `jointAEInvariants T μ` that are measurable, and not only
measurable for the completion of `μ`. So the inverse image of this σ-field under a random element is
contained in the σ-field of the sample space, as conditional expectations require. -/
@[instance_reducible]
def measurableJointAEInvariants {A : Type*} (T : A → S → S) (μ : Measure S) : MeasurableSpace S :=
  ‹MeasurableSpace S› ⊓ jointAEInvariants T μ

end MeasurableSpace

namespace ProbabilityTheory

/-- [kallenberg2021], Corollary 25.18 and Lemma 27.1: the invariant σ-field `𝓘_X` of a process `X`,
in the almost sure sense. It consists of the events `{X ∈ I}`, for the measurable sets `I` of paths
such that, for every `t`, `{θ_t X ∈ I}` and `{X ∈ I}` differ by a null event. In continuous time the
exactly invariant sets of the space of all paths would give the trivial σ-field. -/
@[instance_reducible]
noncomputable def processInvariants {ι Ω S : Type*} [Add ι] [MeasurableSpace S] {m : MeasurableSpace Ω} (X : ι → Ω → S) (P : Measure Ω) :
    MeasurableSpace Ω :=
  (MeasurableSpace.measurableJointAEInvariants (fun t : ι ↦ shiftPath (S := S) t) (P.map fun ω t ↦ X t ω)).comap fun ω t ↦ X t ω

end ProbabilityTheory

namespace MeasureTheory

/-- [kallenberg2021], Theorem 25.25 and its use in Theorem 26.11: a set `U` of paths, with times in
`ι`, on which the shifts act measurably. It is stable under the shifts, and `(x, t) ↦ x t` is
measurable on `U × ι`, where `U` has the trace of the product σ-field. By `isMeasurableFlow_shift`
this is what makes the shifts of `U` a measurable flow. The set of all paths does not have this
property in continuous time. -/
structure IsMeasurablePathSpace {ι S : Type*} [Add ι] [MeasurableSpace ι] [MeasurableSpace S] (U : Set (ι → S)) : Prop where
  shift_mem : ∀ t, ∀ x ∈ U, shiftPath t x ∈ U
  measurable_eval : Measurable fun p : U × ι ↦ (p.1 : ι → S) p.2

/-- The shift `θ_t` on a set of paths that is stable under the shifts. -/
def IsMeasurablePathSpace.shift {ι S : Type*} [Add ι] [MeasurableSpace ι] [MeasurableSpace S] {U : Set (ι → S)}
    (hU : IsMeasurablePathSpace U) (t : ι) (x : U) : U :=
  ⟨shiftPath t x, hU.shift_mem t x x.2⟩

namespace Measure

/-- [kallenberg2021], Theorem 25.25 (iii') and Theorem 26.11: the law `∫_0^1 μ ∘ θ_{st}⁻¹ ds`, that
is the law of `θ_{ϑ t} x` for `x` of law `μ` and an independent uniform `ϑ`. In discrete time, use
`fun s ↦ θ ⌊s⌋₊` for `θ`. -/
noncomputable def timeAveragedMap {U : Type*} [MeasurableSpace U] (θ : ℝ≥0 → U → U) (μ : Measure U) (t : ℝ≥0) : Measure U :=
  (lebesgueNNReal.restrict (Set.Icc 0 1)).bind fun s ↦ μ.map (θ (s * t))

/-- [kallenberg2021], before Lemma 25.16, and Chapter 30: the shift `θ_s μ` of a measure on an
additive group, `(θ_s μ) B = μ (B - s)`. -/
noncomputable def translate {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd E] (s : E) (μ : Measure E) : Measure E := μ.map (· + s)

/-- [kallenberg2021], Theorem 25.27: the shift `θ_t μ` of a measure on `[0, ∞)`,
`(θ_t μ) B = μ (B + t)`. The mass of `[0, t)` is lost. -/
noncomputable def halfLineShift (t : ℝ≥0) (μ : Measure ℝ≥0) : Measure ℝ≥0 := μ.comap (· + t)

end Measure

/-- [kallenberg2021], Theorem 25.14, Lemma 25.23 and Theorem 30.10: bounded, convex, measurable sets
`B 0 ⊆ B 1 ⊆ …` whose inner radius tends to infinity: for every `R`, the set `B n` contains an open
ball of radius `R` when `n` is large. The book's `B_n` is `B (n - 1)`. The first sets may be empty
or have volume `0`. -/
structure IsConvexAveragingSequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (B : ℕ → Set E) : Prop where
  monotone : Monotone B
  convex : ∀ n, Convex ℝ (B n)
  measurableSet : ∀ n, MeasurableSet (B n)
  isBounded : ∀ n, Bornology.IsBounded (B n)
  eventually_ball_subset : ∀ R : ℝ, ∀ᶠ n in atTop, ∃ x, Metric.ball x R ⊆ B n

/-- [kallenberg2021], before Lemma 25.23: a class `C` of measurable sets is measure-determining if
two probability measures that agree on `C` are equal. -/
def IsMeasureDetermining {S : Type*} [MeasurableSpace S] (C : Set (Set S)) : Prop :=
  (∀ A ∈ C, MeasurableSet A) ∧
    ∀ μ ν : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν → (∀ A ∈ C, μ A = ν A) → μ = ν

end MeasureTheory

/-! ### Definitions: stationary random measures, sample intensity -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Lemma 25.16, and Chapter 30: a random measure `ξ` on an additive group
is stationary if `θ_s ξ` has the law of `ξ`, for every `s`. The group can be `ℝ^d`, `ℤ`, or the
circle `ℝ/ℤ`, which stands for `[0, 1)` with the addition modulo `1`. On the half-line the notion is
`IsStationaryOnHalfLine`. -/
structure IsStationaryRandomMeasure {Ω E : Type*} {m : MeasurableSpace Ω} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    [Bornology E] (ξ : Ω → Measure E) (P : Measure Ω) : Prop extends IsRandomMeasure ξ P where
  identDistrib_translate : ∀ s, IdentDistrib (fun ω ↦ (ξ ω).translate s) ξ P P

/-- [kallenberg2021], before Theorem 30.10: the sample intensity `E(ξ [0, 1)^d | 𝓘_ξ)` of a
stationary random measure on `ℝ^d`, with values in `[0, ∞]`. The unit cube can be replaced by any
set of finite positive volume, see `sampleIntensity_ae_eq_condLExp_div_volume`. -/
noncomputable def sampleIntensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (P : Measure Ω) : Ω → ℝ≥0∞ :=
  P⁻[fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) |
    (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ]

/-- [kallenberg2021], before Theorem 25.27: the sample intensity `E(ξ [0, 1] | 𝓘_ξ)` of a stationary
random measure on `[0, ∞)`, with values in `[0, ∞]`. -/
noncomputable def halfLineSampleIntensity {Ω : Type*} {m : MeasurableSpace Ω} (ξ : Ω → Measure ℝ≥0) (P : Measure Ω) : Ω → ℝ≥0∞ :=
  P⁻[fun ω ↦ ξ ω (Set.Icc 0 1) | (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ]

/-! ### Definitions: information and entropy -/

/-- [kallenberg2021], before Theorem 25.29: the information `I(X)`, the random variable `-log p_X`
with `p_j = P {X = j}`. Meant for `X` in a countable space. The value is in `[0, ∞]`, and it is
almost surely finite. -/
noncomputable def information {Ω S : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → S) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.negLog (P.real (X ⁻¹' {X ω}))

/-- [kallenberg2021], before Theorem 25.29: the conditional information `I(X | 𝓕)`, the random
variable whose value on `{X = j}` is `-log P(X = j | 𝓕)`. Meant for `X` in a countable space, where
it does not depend on the versions, up to a null event. -/
noncomputable def condInformation {Ω S : Type*} (𝓕 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → S) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.negLog ((P⟦X ⁻¹' {X ω} | 𝓕⟧) ω)

/-- [kallenberg2021], before Theorem 25.29: the entropy `H(X) = E I(X)`, in `[0, ∞]`. -/
noncomputable def entropy {Ω S : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → S) : ℝ≥0∞ := ∫⁻ ω, information P X ω ∂P

/-- [kallenberg2021], before Theorem 25.29: the conditional entropy `H(X | 𝓕) = E I(X | 𝓕)`, in
`[0, ∞]`. -/
noncomputable def condEntropy {Ω S : Type*} (𝓕 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → S) : ℝ≥0∞ :=
  ∫⁻ ω, condInformation 𝓕 P X ω ∂P

end ProbabilityTheory
