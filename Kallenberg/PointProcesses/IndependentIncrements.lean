/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.VoidProbabilityUniqueness
public import Kallenberg.Internal.PointProcesses.SimpleDiffuseUniqueness
public import Kallenberg.Internal.PointProcesses.PoissonProcessCharacterization
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.IndependentMassesRepresentation

/-! # Uniqueness and independent increments of random measures

[kallenberg2021], 15.8 to 15.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### 15.8: one-dimensional uniqueness criteria -/

section OneDimensional

variable {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ξ : Ω → Measure S} {η : Ω' → Measure S} {C : Set (Set S)}

/-- [kallenberg2021], Theorem 15.8 (i): for point processes `ξ`, `η` and a dissecting ring, the
simple versions `ξ*` and `η*` have the same law iff `P(ξ U = 0) = P(η U = 0)` for every `U` in the
ring. -/
theorem identDistrib_simpleVersion_iff (hC : IsDissectingRing C) (hξ : IsPointProcess ξ P) (hη : IsPointProcess η P') :
    IdentDistrib (fun ω ↦ (ξ ω).simpleVersion) (fun ω ↦ (η ω).simpleVersion) P P' ↔
      ∀ U ∈ C, P {ω | ξ ω U = 0} = P' {ω | η ω U = 0} := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_simpleVersion_iff hC hξ hη

/-- [kallenberg2021], Theorem 15.8 (ii), for simple point processes: for a fixed `c > 0`, `ξ` and
`η` have the same law iff `E e^{-c ξ U} = E e^{-c η U}` for every `U` in a dissecting ring. -/
theorem identDistrib_iff_integral_expNeg_of_simple (hC : IsDissectingRing C) (hξ : IsPointProcess ξ P)
    (hξs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : IsPointProcess η P') (hηs : ∀ᵐ ω ∂P', (η ω).IsSimplePointMeasure)
    {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_iff_integral_expNeg_of_simple hC hξ hξs hη hηs hc

/-- [kallenberg2021], Theorem 15.8 (ii), for diffuse random measures: for a fixed `c > 0`, `ξ` and
`η` have the same law iff `E e^{-c ξ U} = E e^{-c η U}` for every `U` in a dissecting ring. -/
theorem identDistrib_iff_integral_expNeg_of_diffuse (hC : IsDissectingRing C) (hξ : IsRandomMeasure ξ P)
    (hξd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω)) (hη : IsRandomMeasure η P') (hηd : ∀ᵐ ω ∂P', NullSingletonClass (η ω))
    {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_iff_integral_expNeg_of_diffuse hC hξ hξd hη hηd hc

/-- [kallenberg2021], Theorem 15.8 (ii): the two processes must be of the same kind. For every
`c > 0`, there are on `ℝ` a simple point process `ξ` and a diffuse random measure `η` with
`E e^{-c ξ U} = E e^{-c η U}` for all bounded measurable `U`, and with different laws. An example is
a Poisson process `ξ` with Lebesgue intensity `λ`, and the fixed measure `η = c⁻¹ (1 - e^{-c}) λ`.
-/
theorem exists_simple_diffuse_integral_expNeg_eq {c : ℝ≥0} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ η : Ω → Measure ℝ), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsRandomMeasure η P ∧ (∀ᵐ ω ∂P, NullSingletonClass (η ω)) ∧
        (∀ U, MeasurableSet U → Bornology.IsBounded U →
          ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P) ∧ ¬ IdentDistrib ξ η P P := by
  exact Kallenberg.Internal.PointProcesses.exists_simple_diffuse_integral_expNeg_eq hc

/-- [kallenberg2021], Theorem 15.8 (iii): let `ξ` be a simple point process or a diffuse random
measure, and `η` any random measure. Then `ξ` and `η` have the same law iff `ξ U` and `η U` have the
same law for every `U` in a dissecting ring. -/
theorem identDistrib_iff_identDistrib_apply (hC : IsDissectingRing C) (hξ : IsRandomMeasure ξ P)
    (hξsd : (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∨ ∀ᵐ ω ∂P, NullSingletonClass (ξ ω)) (hη : IsRandomMeasure η P') :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, IdentDistrib (fun ω ↦ ξ ω U) (fun ω ↦ η ω U) P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_iff_identDistrib_apply hC hξ hξsd hη

end OneDimensional

/-! ### 15.9: Rényi's criterion -/

section Renyi

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}

/-- [kallenberg2021], Corollary 15.9 (Rényi): let `ξ` be a random measure with `E ξ {s} = 0` for all
`s`. Then `ξ` is a Poisson process iff `ξ U` is Poisson distributed for every `U` in a dissecting
ring. The first two conditions both say that `ξ` is a Poisson process, with some intensity or with
the intensity `E ξ`. That `E ξ` is finite on bounded sets is a consequence of (ii), not a
hypothesis. -/
theorem isPoissonProcess_tfae_hasPoissonLaw (hξ : IsRandomMeasure ξ P) (h0 : ∀ s, P.bind ξ {s} = 0) {C : Set (Set S)}
    (hC : IsDissectingRing C) :
    [∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P,
      (P.bind ξ).IsBoundedlyFinite ∧ IsPoissonProcess ξ (P.bind ξ) P,
      ∀ U ∈ C, HasPoissonLaw (fun ω ↦ ξ ω U) P].TFAE := by
  exact Kallenberg.Internal.PointProcesses.isPoissonProcess_tfae_hasPoissonLaw hξ h0 hC

end Renyi

/-! ### 15.10: marked point processes with independent increments -/

section IndependentIncrements

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
  [LocalizedSpace T]

/-- [kallenberg2021], Theorem 15.10 (Bateman, Copeland and Regan, Itô, Kingman): a `T`-marked point
process on `S` has independent `S`-increments iff it is an extended Poisson process on `S × T`. The
book writes `T` for the space and `S` for the marks. Extended Poisson processes are those of
`IsExtendedPoissonProcess`. -/
theorem hasIndepMarkedMasses_iff_isExtendedPoissonProcess {ξ : Ω → Measure (S × T)} (hξ : IsMarkedPointProcess ξ P) :
    HasIndepMarkedMasses ξ P ↔ IsExtendedPoissonProcess ξ P := by
  exact Kallenberg.Internal.PointProcesses.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hξ

end IndependentIncrements

/-! ### 15.11: random measures with independent increments -/

section CompletelyRandom

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Corollary 15.11 (Kingman): a random measure `ξ` on `S` has independent
increments iff, almost surely, `ξ B = α B + ∫ x η (B × dx)` for all measurable `B` together, bounded
or not. Here `α` is a fixed measure, finite on bounded sets, and `η` is an extended Poisson process
on `S × (0, ∞)` with `∫ (x ∧ 1) E η (B × dx) < ∞` for all bounded `B`. The process `η` is on the
given probability space. In `(0, ∞)` a set is bounded if it keeps away from `0`. -/
theorem hasIndepMasses_iff_exists_extendedPoisson {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P) :
    HasIndepMasses ξ P ↔ ∃ (α : Measure S) (η : Ω → Measure (S × JumpSize)), α.IsBoundedlyFinite ∧
      IsExtendedPoissonProcess η P ∧
        (∀ B, MeasurableSet B → Bornology.IsBounded B →
          ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(P.bind η).marksOver B < ∞) ∧
          ∀ᵐ ω ∂P, ∀ B, MeasurableSet B → ξ ω B = α B + ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B := by
  exact Kallenberg.Internal.PointProcesses.hasIndepMasses_iff_exists_extendedPoisson hξ

/-- [kallenberg2021], proof of Corollary 15.11: for an extended Poisson process `η` on `S × (0, ∞)`
and a measurable set `B`, the integral `∫ x η (B × dx)` is almost surely finite iff
`∫ (x ∧ 1) E η (B × dx) < ∞`. -/
theorem ae_lintegral_marksOver_lt_top_iff {η : Ω → Measure (S × JumpSize)} (hη : IsExtendedPoissonProcess η P) {B : Set S}
    (hB : MeasurableSet B) :
    (∀ᵐ ω ∂P, ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B < ∞) ↔
      ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(P.bind η).marksOver B < ∞ := by
  exact Kallenberg.Internal.PointProcesses.ae_lintegral_marksOver_lt_top_iff hη hB

end CompletelyRandom

end Kallenberg

