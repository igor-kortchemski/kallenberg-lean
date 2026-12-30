/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.ErgodicLimits
public import Kallenberg.Internal.PalmMeasures.InvariantBit
public import Kallenberg.Internal.PalmMeasures.PointIntensity
public import Kallenberg.Internal.PalmMeasures.PointStrong
public import Kallenberg.Internal.PalmMeasures.PointWeak
public import Kallenberg.Internal.PalmMeasures.ShiftDifference
public import Kallenberg.Internal.PalmMeasures.SignedAverages
public import Kallenberg.Internal.PalmMeasures.SignedIntensities
public import Kallenberg.Internal.PalmMeasures.SpatialStrong
public import Kallenberg.Internal.PalmMeasures.SpatialTransfer
public import Kallenberg.Internal.PalmMeasures.SpatialWeak
public import Kallenberg.Internal.PalmMeasures.WrongPointShift

/-! # Averages over large sets under a modified Palm distribution, and over the points

[kallenberg2021], 31.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Spatial averages, 31.6 -/

section PalmAveraging

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

/-- For the convergence in probability in [kallenberg2021], Theorem 31.6 (i), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, let `(ξ', η')` be a modified Palm version, and let the
probability measures `μ_n` be asymptotically invariant. For bounded measurable `f`,
`∫ f(θ_x (ξ', η')) μ_n(dx)` tends in probability to `g(ξ', η')`, where `g` is the conditional
expectation of `f` for the law of `(ξ, η)` given the invariant σ-field of the pairs. By
`modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants` the limit does not depend on
the choice of `g` among the versions measurable for the invariant σ-field. Under joint ergodicity
the limit is `E f(ξ, η)`, see `tendstoInMeasure_average_modifiedPalmVersion_integral`. Without joint
ergodicity that constant need not be the limit, see `exists_not_tendstoInMeasure_average_integral`.
-/
theorem tendstoInMeasure_average_modifiedPalmVersion_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P' (fun n ω ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop fun ω ↦
      (P.map fun ω ↦ (ξ ω, η ω))[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ' ω, η' ω) := by
  exact Kallenberg.Internal.PalmMeasures.tendstoInMeasure_average_modifiedPalmVersion_condExp hξ hst hpos hver hμ hf hfC

/-- For the almost sure convergence in [kallenberg2021], Theorem 31.6 (i), use the setup of
`tendstoInMeasure_average_modifiedPalmVersion_condExp` with normalized Lebesgue measure on bounded,
convex Borel sets `B_0 ⊆ B_1 ⊆ …` whose inner radius tends to infinity. The averages of
`f(θ_x (ξ', η'))` converge almost surely to the same conditional expectation evaluated at
`(ξ', η')`. -/
theorem ae_tendsto_average_modifiedPalmVersion_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P', Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂volume) atTop
      (𝓝 ((P.map fun ω ↦ (ξ ω, η ω))[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ' ω, η' ω))) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_average_modifiedPalmVersion_condExp hξ hst hpos hver hB hf hfC

/-- For the convergence in probability in [kallenberg2021], Theorem 31.6 (ii), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, and let the weight functions `p_n` be asymptotically
invariant. For bounded measurable `f`, the averages `(ξ p_n)⁻¹ ∫ f(θ_{-x} (ξ, η)) p_n(x) ξ(dx)` tend
in probability to `g(ξ, η)`, where `g` is the conditional expectation of `f` for the modified Palm
distribution given the invariant σ-field of the pairs. If `ξ p_n = 0` the average is `0`. For the
limit see also `condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity`. For the shift `θ_x`
see `exists_not_tendstoInMeasure_average_vadd_point`. Joint ergodicity guarantees a constant limit
for every bounded measurable `f`. Without joint ergodicity the limit may be nonconstant. -/
theorem tendstoInMeasure_average_point_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ⨍ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop fun ω ↦
      (modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
  exact Kallenberg.Internal.PalmMeasures.tendstoInMeasure_average_point_condExp hξ hst hpos hp hinv hf hfC

/-- For the almost sure convergence in [kallenberg2021], Theorem 31.6 (ii), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, and let `B_0 ⊆ B_1 ⊆ …` be bounded, convex Borel sets
whose inner radius tends to infinity. For bounded measurable `f`, the averages
`(ξ B_n)⁻¹ ∫_{B_n} f(θ_{-x} (ξ, η)) ξ(dx)` converge almost surely to the limit of
`tendstoInMeasure_average_point_condExp`. -/
theorem ae_tendsto_average_point_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) atTop
      (𝓝 ((modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω))) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_average_point_condExp hξ hst hpos hB hf hfC

/-! #### The ergodic case -/

/-- In the ergodic case of [kallenberg2021], Theorem 31.6 (i), let `(ξ', η')` be a modified Palm
version of `(ξ, η)`, with `0 < ξ̄ < ∞` almost surely. If the law of `(ξ, η)` is ergodic under the
joint shifts, the spatial averages of bounded measurable `f` along the shifts of `(ξ', η')`, for
asymptotically invariant probability measures, converge in probability to the constant `E f(ξ, η)`.
Joint ergodicity includes stationarity of the pair. -/
theorem tendstoInMeasure_average_modifiedPalmVersion_integral [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P' (fun n ω ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop fun _ ↦ ∫ ω, f (ξ ω, η ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.tendstoInMeasure_average_modifiedPalmVersion_integral hξ hη herg hpos hver hμ hf hfC

/-- [kallenberg2021], Theorem 31.6 (i), in the ergodic case, almost sure convergence, for the
averages over convex sets. -/
theorem ae_tendsto_average_modifiedPalmVersion_integral [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P', Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂volume) atTop (𝓝 (∫ ω, f (ξ ω, η ω) ∂P)) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_average_modifiedPalmVersion_integral hξ hη herg hpos hver hB hf hfC

/-- In the jointly ergodic case of [kallenberg2021], Theorem 31.6 (ii), suppose `0 < ξ̄ < ∞` almost
surely. For bounded measurable `f`, the point averages of `f(θ_{-x} (ξ, η))` with asymptotically
invariant weights converge in probability to the integral of `f` for the modified Palm distribution,
that is, `E f(ξ', η')` for every modified Palm version. In this case it is also the integral for the
Palm distribution, see `modifiedPalmDistribution_eq_palmDistribution_of_ae_eq_const`. -/
theorem tendstoInMeasure_average_point_integral [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ⨍ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
      fun _ ↦ ∫ z, f z ∂(modifiedPalmDistribution ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.tendstoInMeasure_average_point_integral hξ hη herg hpos hp hinv hf hfC

/-- In the jointly ergodic case of [kallenberg2021], Theorem 31.6 (ii), suppose `0 < ξ̄ < ∞` almost
surely. For bounded measurable `f`, the point averages of `f(θ_{-x} (ξ, η))` over increasing
bounded, convex Borel sets whose inner radius tends to infinity converge almost surely to the
integral of `f` for the modified Palm distribution. -/
theorem ae_tendsto_average_point_integral [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) atTop
      (𝓝 (∫ z, f z ∂(modifiedPalmDistribution ξ η P))) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_average_point_integral hξ hη herg hpos hB hf hfC

/-! #### Counterexamples for Palm averages -/

/-- A counterexample for [kallenberg2021], Theorem 31.6 (i) and (ii), for the reading in which the
limit is the unconditional mean without joint ergodicity. Let `ξ` be Lebesgue measure, let `η` be
`0` or `1` with probability `1/2`, let `ℝ^d` act trivially on `{0, 1}`, and let `f(1) = 1`,
`f(0) = 0`. The random measure `ξ` is ergodic, and `(ξ, η)` is its own modified Palm version. Both
the spatial averages and the point averages are `f(η)`, which does not converge in probability to
`E f(η) = 1/2`. This holds for all probability measures `μ_n` and all weight functions `p_n`. Either
sign of the point shift gives the same average because the action is trivial. -/
theorem exists_not_tendstoInMeasure_average_integral (d : ℕ) :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin d)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (f : T → ℝ),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧ IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P ∧
        ErgodicFamily (Measure.translate (E := EuclideanSpace ℝ (Fin d))) (P.map ξ) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ IsModifiedPalmVersion ξ η P ξ η P ∧
        Measurable f ∧ (∀ t, |f t| ≤ 1) ∧
        (∀ μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)), (∀ n, IsProbabilityMeasure (μ n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (x +ᵥ η ω) ∂μ n) atTop fun _ ↦ ∫ ω, f (η ω) ∂P) ∧
        ∀ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0, (∀ n, IsWeightFunction (p n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (-x +ᵥ η ω) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
            fun _ ↦ ∫ ω, f (η ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.exists_not_tendstoInMeasure_average_integral d

/-- A counterexample for the reading of [kallenberg2021], Theorem 31.6 (ii), with the shift `θ_x` in
the point averages, even under joint ergodicity. Take the circle `T = ℝ/ℤ`, let `η` be uniform on
`T`, and let `ξ` count the real numbers in the class `η`, as in
`exists_isModifiedPalmVersion_forall_not_identDistrib_vadd`. Let `f` be the indicator of `{0}`. At a
point `x` of `ξ`, the class of `x + η` is `2 η`, which is almost surely not `0`, so the point
average is almost surely `0` for every weight function `p_n`. The modified Palm version has
`η' = 0`, so `E f(η') = 1`. -/
theorem exists_not_tendstoInMeasure_average_vadd_point :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T) (f : T → ℝ),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧
        ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) × T → _)
          (P.map fun ω ↦ (ξ ω, η ω)) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ Measurable f ∧ (∀ t, |f t| ≤ 1) ∧
        ∀ p : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ≥0, (∀ n, IsWeightFunction (p n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (x +ᵥ η ω) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
            fun _ ↦ ∫ z, f z.2 ∂(modifiedPalmDistribution ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.exists_not_tendstoInMeasure_average_vadd_point

end PalmAveraging

end Kallenberg
