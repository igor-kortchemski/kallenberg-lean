/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.ParticleSystems.CompactContainment
public import Kallenberg.Internal.ParticleSystems.ConditionalVariation
public import Kallenberg.Internal.ParticleSystems.CoupledSequence
public import Kallenberg.Internal.ParticleSystems.CoxReconstruction
public import Kallenberg.Internal.ParticleSystems.MassComparison
public import Kallenberg.Internal.ParticleSystems.MassTightness
public import Kallenberg.Internal.ParticleSystems.ScatterExistence
public import Kallenberg.Internal.ParticleSystems.ScatterLimit
public import Kallenberg.Internal.ParticleSystems.StrongScatter
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.ParticleSystems.TransformLaws

/-! # Transforms of point processes by dissipative kernels

[kallenberg2021], 30.5, 30.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### 30.5 and 30.6: dissipative transforms -/

section Dissipative

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

section Vague

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S}
  {η : ∀ n, Ω n → Measure T}

/-- For the given-limit case of [kallenberg2021], Theorem 30.5 (i), let `ξ_n` be a `ν_n`-transform
of the point process `η_n` on `T`, for dissipative subprobability kernels `ν_n` from `T` to `S`. Let
`ζ` be a Cox process on `S` directed by `θ`. Then `ξ_n → ζ` in distribution for the vague topology
if and only if `η_n ν_n → θ` in distribution for the vague topology. It is not needed that
`ν_n t S = 1`. The missing mass allows a point to disappear, which covers thinnings. -/
theorem tendstoInLawVague_iff_of_isDissipativeAlong (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P') :
    TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_iff_of_isDissipativeAlong hν hξ hζ

/-- [kallenberg2021], Theorem 30.5 (i), existence of the other limit: let `ξ_n` be a `ν_n`-transform
of the point process `η_n` on `T`, for dissipative kernels `ν_n` from `T` to `S` with `ν_n t S ≤ 1`.
If one of the sequences `ξ_n` and `η_n ν_n` converges in distribution to some random measure `ζ`,
for the vague topology, then there are a random measure `θ₀` and a Cox process `ζ₀` directed by `θ₀`
such that `ξ_n → ζ₀` and `η_n ν_n → θ₀`, and `ζ` has the law of `ζ₀`, or of `θ₀`, respectively. In
the first case it is not assumed that `ζ` is a point process. -/
theorem exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) := by
  exact Kallenberg.Internal.ParticleSystems.exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong hν hξ hζ

end Vague

section Strong

variable {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Theorem 30.5 (ii), with a given limit: let `ξ_n` be a `ν_n`-transform of the
point process `η_n` on `T`, for dissipative kernels `ν_n` from `T` to `S` with `ν_n t S ≤ 1`. If
`‖η_n ν_n - θ‖_B → 0` in probability for every bounded measurable set `B`, then for every such `B`
the law of the restriction of `ξ_n` to `B` converges in total variation to that of `ζ`, for every
Cox process `ζ` directed by a random measure `θ'` with the law of `θ`. Here `ζ` may live on another
probability space, since there may be no such process on the given one. The space `S` is any
localized Borel space. -/
theorem tendstoInLawLocalTotalVariation_of_isDissipativeAlong [StandardBorelSpace S] {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop) {ξ : ℕ → Ω → Measure S} {η : ℕ → Ω → Measure T}
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) {ζ θ' : Ω' → Measure S}
    (hζ : IsCoxProcess ζ θ' P') (hθ : IdentDistrib θ' θ P' P) : TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawLocalTotalVariation_of_isDissipativeAlong hν hξ h hζ hθ

/-- [kallenberg2021], Theorem 30.5 (ii), existence of the limit: under the same hypotheses, for a
random measure `θ`, there is an extension of the probability space with a Cox process `ζ` directed
by `θ`, and `ξ_n` converges to `ζ` in distribution, locally in total variation. -/
theorem exists_extension_isCoxProcess_tendstoInLawLocalTotalVariation [StandardBorelSpace S] {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop) {ξ : ℕ → Ω → Measure S}
    {η : ℕ → Ω → Measure T} (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S} (hθ : IsRandomMeasure θ P)
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsCoxProcess ζ (fun ω ↦ θ (π ω)) P' ∧
        TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.exists_extension_isCoxProcess_tendstoInLawLocalTotalVariation hν hξ hθ h

/-- [kallenberg2021], Lemma 30.6 (i), for the masses of bounded sets: let `ξ_i` be a `ν_i`-transform
of the point process `η_i`, and `ζ_i` a Cox process directed by a random measure `θ_i` with the law
of `η_i ν_i`. Then the masses of `(ξ_i)`, of `(ζ_i)` and of `(η_i ν_i)` are simultaneously tight on
the bounded measurable sets. The kernels need not be dissipative, and the index set is arbitrary.
The processes `ζ_i` may live on other probability spaces than the `ξ_i`. -/
theorem hasTightBoundedMasses_tfae_of_isSubMarkovTransform {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)}
    {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)] {ν : ι → Kernel T S} {ξ : ∀ i, Ω i → Measure S}
    {η : ∀ i, Ω i → Measure T} (hξ : ∀ i, IsSubMarkovTransform (ξ i) (η i) (ν i) (P i)) {ζ θ : ∀ i, Ω' i → Measure S}
    (hζ : ∀ i, IsCoxProcess (ζ i) (θ i) (P' i)) (hθ : ∀ i, IdentDistrib (θ i) (fun ω ↦ (η i ω).bind (ν i)) (P' i) (P i)) :
    List.TFAE [
      HasTightBoundedMasses ξ P,
      HasTightBoundedMasses ζ P',
      HasTightBoundedMasses (fun i ω ↦ (η i ω).bind (ν i)) P] := by
  exact Kallenberg.Internal.ParticleSystems.hasTightBoundedMasses_tfae_of_isSubMarkovTransform hξ hζ hθ

/-- [kallenberg2021], Lemma 30.6 (i), for vague tightness: under the same hypotheses, on a
separable, complete metric space, the families `(ξ_i)`, `(ζ_i)` and `(η_i ν_i)` are simultaneously
tight for the vague topology. If the closed balls are not compact, this is not the same as the
tightness of the masses. -/
theorem isVaguelyTight_tfae_of_isSubMarkovTransform {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    [∀ i, IsProbabilityMeasure (P' i)] {ν : ι → Kernel T S} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω i → Measure T}
    (hξ : ∀ i, IsSubMarkovTransform (ξ i) (η i) (ν i) (P i)) {ζ θ : ∀ i, Ω' i → Measure S}
    (hζ : ∀ i, IsCoxProcess (ζ i) (θ i) (P' i)) (hθ : ∀ i, IdentDistrib (θ i) (fun ω ↦ (η i ω).bind (ν i)) (P' i) (P i)) :
    List.TFAE [
      IsVaguelyTight ξ P,
      IsVaguelyTight ζ P',
      IsVaguelyTight (fun i ω ↦ (η i ω).bind (ν i)) P] := by
  exact Kallenberg.Internal.ParticleSystems.isVaguelyTight_tfae_of_isSubMarkovTransform hξ hζ hθ

/-- [kallenberg2021], Lemma 30.6 (ii): let `ξ_n` be a `ν_n`-transform of the point process `η_n`,
for dissipative kernels `ν_n`, and `ζ_n` a Cox process directed by a random measure `θ_n` with the
law of `η_n ν_n`. If the masses of `(ξ_n)`, or those of `(ζ_n)`, are tight on the bounded measurable
sets, then for every such set `B` the distance in total variation between the laws of the
restrictions of `ξ_n` and `ζ_n` to `B` tends to `0`. Vague tightness implies this condition. -/
theorem equivInLawLocalTotalVariation_of_isDissipativeAlong {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop)
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n))
    {ζ θ : ∀ n, Ω' n → Measure S} (hζ : ∀ n, IsCoxProcess (ζ n) (θ n) (P' n))
    (hθ : ∀ n, IdentDistrib (θ n) (fun ω ↦ (η n ω).bind (ν n)) (P' n) (P n))
    (htight : HasTightBoundedMasses ξ P ∨ HasTightBoundedMasses ζ P') : EquivInLawLocalTotalVariation ξ ζ atTop P P' := by
  exact Kallenberg.Internal.ParticleSystems.equivInLawLocalTotalVariation_of_isDissipativeAlong hν hξ hζ hθ htight

end Strong

end Dissipative

end Kallenberg
