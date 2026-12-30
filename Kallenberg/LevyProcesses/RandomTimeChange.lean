/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping
public import Kallenberg.Internal.LevyProcesses.CompensatorClock
public import Kallenberg.Internal.LevyProcesses.ExtendedClockTimeChange
public import Kallenberg.Internal.LevyProcesses.ClockCounterexamples
public import Kallenberg.Internal.LevyProcesses.OrthogonalPoissonProcesses
public import Kallenberg.Internal.LevyProcesses.DeterministicPoissonCriterion
public import Kallenberg.Internal.LevyProcesses.CompensatorIndependenceCriteria
public import Kallenberg.Internal.LevyProcesses.InducedPoissonFiltration
public import Kallenberg.Internal.LevyProcesses.RandomizedPoissonClock
public import Kallenberg.Internal.LevyProcesses.RandomizedClockExtension

/-! # Time change of point processes

[kallenberg2021], 15.15 to 15.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 15.15: predictable mapping to Poisson -/

section PredictableMapping

variable {Ω : Type u} {S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]

/-- [kallenberg2021], Theorem 15.15: let `ξ` be a quasi-left-continuous `S`-marked point process on
`(0, ∞)` with compensator `ξh`, and let `Y` be a predictable map from `Ω × ℝ₊ × S` to `T`. If the
image of `ξh` under `Y` is almost surely the fixed σ-finite measure `μ`, then the image of `ξ` under
`Y` is a Poisson process with intensity `μ`. Quasi-left-continuity is that of the projection of `ξ`
on the times: `ξ ({τ} × S) = 0` almost surely for every predictable time `τ`. The spaces `S` and `T`
need not be Borel. -/
theorem isPoissonProcess_map_of_map_compensator_eq (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst) {Y : ℝ≥0 → Ω → S → T} (hY : IsPredictableOnMarks 𝓕 Y)
    {μ : Measure T} [SigmaFinite μ] (hμ : ∀ᵐ ω ∂P, (ξh ω).map (fun p ↦ Y p.1 ω p.2) = μ) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map fun p ↦ Y p.1 ω p.2) μ P := by
  exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_map_of_map_compensator_eq h𝓕 hξ hξh hql hY hμ

/-- [kallenberg2021], after Theorem 15.15: a simple, quasi-left-continuous point process `ξ` on
`(0, ∞)`, with a compensator `ξh` such that `ξh (0, ∞) = ∞` almost surely, is a unit rate Poisson
process on the time scale given by the compensator: the image of `ξ` under the clock `t ↦ ξh (0, t]`
is a Poisson process on `ℝ₊` with rate `1`. -/
theorem isPoissonProcess_map_clock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0} (hξ : IsTimeCompensator 𝓕 P ξ ξh)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ)
    (hunbdd : ∀ᵐ ω ∂P, ξh ω Set.univ = ∞) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω))) lebesgueNNReal P := by
  exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_map_clock h𝓕 hξ hsimple hql hunbdd

/-- [kallenberg2021], after Theorem 15.15, for any total mass of the compensator: on an extension of
the probability space there is a unit rate Poisson process `N` on `ℝ₊` such that, almost surely, the
image of `ξ` under the clock `t ↦ ξh (0, t]` is the restriction of `N` to the interval
`[0, ξh (0, ∞)]`. The right end is included where it is finite: the last point of `ξ` can be there.
-/
theorem exists_isPoissonProcess_restrict_eq_map_clock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0}
    (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (N : Ω' → Measure ℝ≥0),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsPoissonProcess N lebesgueNNReal P' ∧
        ∀ᵐ ω ∂P', (ξ (π ω)).map (Measure.clock (ξh (π ω))) = (N ω).restrict {t | (t : ℝ≥0∞) ≤ ξh (π ω) Set.univ} := by
  exact Kallenberg.Internal.LevyProcesses.exists_isPoissonProcess_restrict_eq_map_clock h𝓕 hξ hsimple hql

/-- [kallenberg2021], after Theorem 15.15, the claim can fail for a compensator of finite total
mass. There is a simple, quasi-left-continuous point process, with a compensator of finite total
mass, whose image under the clock of the compensator is not a unit rate Poisson process. An example
is one point at an exponential time. -/
theorem exists_not_isPoissonProcess_map_clock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ξ ξh : Ω → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsTimeCompensator 𝓕 P ξ ξh ∧
        (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsQuasiLeftContinuousMeasure 𝓕 P ξ ∧ (∀ᵐ ω ∂P, ξh ω Set.univ < ∞) ∧
          ¬ IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω))) lebesgueNNReal P := by
  exact Kallenberg.Internal.LevyProcesses.exists_not_isPoissonProcess_map_clock

end PredictableMapping

/-! ### 15.16: time-change reduction of orthogonal point processes -/

section OrthogonalPointProcesses

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 15.16 (Papangelou, Meyer): let `ξ_1, …, ξ_n` be
quasi-left-continuous point processes on `(0, ∞)`, orthogonal in the sense that `∑_k ξ_k {s} ≤ 1`
for all `s`, with compensators `ξh_k` for one filtration, of infinite total mass almost surely. Then
the images of the `ξ_k` under the clocks `t ↦ ξh_k (0, t]` are independent unit rate Poisson
processes on `ℝ₊`. These are the clocks themselves, not the inverse clocks `Y_k`, see
`exists_not_isPoissonProcess_map_inverseClock`. -/
theorem isPoissonProcess_and_iIndepFun_map_clock [Fintype ι] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : ι → Ω → Measure ℝ≥0}
    (hξ : ∀ k, IsTimeCompensator 𝓕 P (ξ k) (ξh k)) (hpoint : ∀ k, ∀ᵐ ω ∂P, (ξ k ω).IsPointMeasure)
    (horth : ∀ᵐ ω ∂P, ∀ s, ∑ k, ξ k ω {s} ≤ 1) (hql : ∀ k, IsQuasiLeftContinuousMeasure 𝓕 P (ξ k))
    (hunbdd : ∀ k, ∀ᵐ ω ∂P, ξh k ω Set.univ = ∞) :
    (∀ k, IsPoissonProcess (fun ω ↦ (ξ k ω).map (Measure.clock (ξh k ω))) lebesgueNNReal P) ∧
      iIndepFun (fun k ω ↦ (ξ k ω).map (Measure.clock (ξh k ω))) P := by
  exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_and_iIndepFun_map_clock h𝓕 hξ hpoint horth hql hunbdd

/-- [kallenberg2021], Corollary 15.16, the role of the inverse clock
`Y_t = inf {s > 0 ; ξh (0, s] > t}`: almost surely, for all `t`, the image of `ξ` under the clock
has the mass `ξ (0, Y_t]` on `[0, t]`. So the counting process of the unit rate Poisson process is
`ξ` taken at the inverse clock. -/
theorem ae_map_clock_Iic_eq_inverseClock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0}
    (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) (hunbdd : ∀ᵐ ω ∂P, ξh ω Set.univ = ∞) :
    ∀ᵐ ω ∂P, ∀ t, (ξ ω).map (Measure.clock (ξh ω)) (Set.Iic t) = ξ ω (Set.Ioc 0 (Measure.inverseClock (ξh ω) t)) := by
  exact Kallenberg.Internal.LevyProcesses.ae_map_clock_Iic_eq_inverseClock h𝓕 hξ hql hunbdd

/-- [kallenberg2021], Corollary 15.16, the reading with the inverse clocks does not hold, already
for one process: there is a simple, quasi-left-continuous point process, with a compensator of
infinite total mass, whose image under the inverse clock is not a unit rate Poisson process. For a
Poisson process of rate `2` the inverse clock is `t / 2`, and the image has rate `4`. -/
theorem exists_not_isPoissonProcess_map_inverseClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ξ ξh : Ω → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsTimeCompensator 𝓕 P ξ ξh ∧
        (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsQuasiLeftContinuousMeasure 𝓕 P ξ ∧ (∀ᵐ ω ∂P, ξh ω Set.univ = ∞) ∧
          ¬ IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.inverseClock (ξh ω))) lebesgueNNReal P := by
  exact Kallenberg.Internal.LevyProcesses.exists_not_isPoissonProcess_map_inverseClock

end OrthogonalPointProcesses

/-! ### 15.17: extended Poisson criterion -/

section ExtendedPoissonCriterion

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S]

/-- [kallenberg2021], Theorem 15.17 (Watanabe, Jacod), (i) implies (ii), for any filtration: if the
compensator of an adapted `S`-marked point process `ξ` on `(0, ∞)` is almost surely the fixed
measure `μ`, then `ξ` is an extended Poisson process with `E ξ = μ`, and its restriction to
`(t, ∞) × S` is independent of `𝓕 t`, for every `t`. -/
theorem isExtendedPoissonProcess_of_compensator_ae_eq [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) {μ : Measure (ℝ≥0 × S)} (hμ : ∀ᵐ ω ∂P, ξh ω = μ) :
    IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  exact Kallenberg.Internal.LevyProcesses.isExtendedPoissonProcess_of_compensator_ae_eq h𝓕 hξ hξh hμ

/-- [kallenberg2021], Theorem 15.17, for a general filtration: the compensator of an adapted
`S`-marked point process `ξ` on `(0, ∞)` is almost surely the fixed measure `μ` iff `ξ` is an
extended Poisson process with `E ξ = μ`, whose restriction to `(t, ∞) × S` is independent of `𝓕 t`
for every `t`. This independence cannot be omitted, see
`exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq`. -/
theorem compensator_ae_eq_iff_isExtendedPoissonProcess_and_indep [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (μ : Measure (ℝ≥0 × S)) :
    (∀ᵐ ω ∂P, ξh ω = μ) ↔ IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  exact Kallenberg.Internal.LevyProcesses.compensator_ae_eq_iff_isExtendedPoissonProcess_and_indep h𝓕 hξ hξh μ

/-- [kallenberg2021], Theorem 15.17, for the filtration induced by `ξ`: the compensator is almost
surely the fixed measure `μ` iff `ξ` is an extended Poisson process with `E ξ = μ`. The induced
filtration is the usual augmentation of the one generated by `ξ`, on the completed space. -/
theorem induced_compensator_ae_eq_iff_isExtendedPoissonProcess [StandardBorelSpace S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedPointProcess ξ P) {ξh : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S)}
    (hξh : IsCompensatorMeasure (Ω := NullMeasurableSpace Ω P) ((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P)
      P.completion ξ ξh) (μ : Measure (ℝ≥0 × S)) :
    (∀ᵐ ω ∂P, ξh ω = μ) ↔ IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ := by
  exact Kallenberg.Internal.LevyProcesses.induced_compensator_ae_eq_iff_isExtendedPoissonProcess hξ hξh μ

/-- [kallenberg2021], before Theorem 15.17: a quasi-left-continuous marked point process `ξ` has the
fixed compensator `μ` iff it is a Poisson process with intensity `μ` whose restriction to
`(t, ∞) × S` is independent of `𝓕 t` for every `t`. -/
theorem compensator_ae_eq_iff_isPoissonProcess_and_indep [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    (μ : Measure (ℝ≥0 × S)) :
    (∀ᵐ ω ∂P, ξh ω = μ) ↔ IsPoissonProcess ξ μ P ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  exact Kallenberg.Internal.LevyProcesses.compensator_ae_eq_iff_isPoissonProcess_and_indep h𝓕 hξ hξh hql μ

omit [MeasurableSpace S] [Bornology S] [LocalizedSpace S] in
/-- [kallenberg2021], Theorem 15.17, the implication from (ii) to (i) can fail for a general
filtration: there are an extended Poisson process `ξ`, adapted to a right-continuous and complete
filtration, and a compensator of `ξ` which is not almost surely a fixed measure. If all the σ-fields
of the filtration are equal, a Poisson process is its own compensator. -/
theorem exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (ξ ξh : Ω → Measure (ℝ≥0 × Unit)), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsExtendedPoissonProcess ξ P ∧ IsCompensatorMeasure 𝓕 P ξ ξh ∧ ¬ ∃ μ, ∀ᵐ ω ∂P, ξh ω = μ := by
  exact Kallenberg.Internal.LevyProcesses.exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq

end ExtendedPoissonCriterion

/-! ### 15.18: time-change reduction to Poisson beyond quasi-left-continuity -/

section RandomizedTimeChange

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 15.18: let `ξ = ∑_j δ_{τ_j}` be a point process on `(0, ∞)` with
infinitely many points `τ_0 < τ_1 < …`, adapted to `𝓕`, with compensator `η`. Let `ϑ_0, ϑ_1, …` be
i.i.d. uniform on `[0, 1]`, independent of the σ-field `⋁_t 𝓕 t`. Then the randomized clock
`Y_t = η^c (0, t] - ∑_{s ≤ t} log (1 - ρ_s η {s})`, with `ρ_t = 1 - ∑_j ϑ_j 1 {t = τ_j}`, is almost
surely finite for all `t`, and the image of `ξ` under `Y` is a unit rate Poisson process on `ℝ₊`.
The points tend to infinity because `ξ` is finite on bounded sets. -/
theorem isPoissonProcess_map_randomizedClock (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) {τ : ℕ → Ω → ℝ≥0}
    (hmono : ∀ᵐ ω ∂P, StrictMono fun j ↦ τ j ω) (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω))
    {ϑ : ℕ → Ω → unitInterval} (hϑ : ∀ j, Measurable (ϑ j)) (hunif : ∀ j, HasLaw (ϑ j) volume P) (hiid : iIndepFun ϑ P)
    (hindep : Indep (MeasurableSpace.comap (fun ω j ↦ ϑ j ω) inferInstance) (⨆ t, 𝓕 t) P) :
    (∀ᵐ ω ∂P, ∀ t, Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t < ∞) ∧
      IsPoissonProcess (fun ω ↦ (ξ ω).map fun t ↦
        (Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t).toNNReal) lebesgueNNReal P := by
  exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_map_randomizedClock h𝓕 hη hmono hsum hϑ hunif hiid hindep

/-- [kallenberg2021], Theorem 15.18, without assuming that the uniform variables exist on the given
space: they exist on an extension of the probability space, independent of the whole given σ-field,
and the image of `ξ` under the randomized clock is a unit rate Poisson process on the extension. -/
theorem exists_isPoissonProcess_map_randomizedClock (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) {τ : ℕ → Ω → ℝ≥0}
    (hmono : ∀ᵐ ω ∂P, StrictMono fun j ↦ τ j ω) (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ϑ : ℕ → Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ j, Measurable (ϑ j)) ∧
        (∀ j, HasLaw (ϑ j) volume P') ∧ iIndepFun ϑ P' ∧ IndepFun (fun ω j ↦ ϑ j ω) π P' ∧
          (∀ᵐ ω ∂P', ∀ t, Measure.randomizedClock (η (π ω)) (clockWeight (fun j ↦ τ j (π ω)) fun j ↦ ϑ j ω) t < ∞) ∧
            IsPoissonProcess (fun ω ↦ (ξ (π ω)).map fun t ↦
              (Measure.randomizedClock (η (π ω)) (clockWeight (fun j ↦ τ j (π ω)) fun j ↦ ϑ j ω) t).toNNReal) lebesgueNNReal P' := by
  exact Kallenberg.Internal.LevyProcesses.exists_isPoissonProcess_map_randomizedClock h𝓕 hη hmono hsum

end RandomizedTimeChange

end Kallenberg

