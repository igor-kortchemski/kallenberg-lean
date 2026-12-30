/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.HittingLaws
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.RandomSets.UnionVersion

import Kallenberg.Internal.RandomSets.HitSubbasis
import Mathlib.Basic.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.OuterMeasure.AE

/-! # Auxiliary results: The Poisson avoidance probability

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.PoissonUnions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

section Poisson

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {η : Ω → Measure (FellCloseds S)} {ν : Measure (FellCloseds S)}

/-- [kallenberg2021], the display before Theorem 34.21: the void probability of the union of a
Poisson process of closed sets on a compact set equals both the probability that the process hits
that compact set zero times and the exponential of minus its hitting intensity. -/
theorem map_atomUnion_compl_hit_eq (hη : IsPoissonProcess η ν P) (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞)
    {K : Set S} (hK : IsCompact K) :
    P.map (fun ω ↦ FellCloseds.atomUnion (η ω)) (FellCloseds.hit K)ᶜ = P {ω | η ω (FellCloseds.hit K) = 0} ∧
      P {ω | η ω (FellCloseds.hit K) = 0} = ENNReal.ofReal (Real.exp (-(ν (FellCloseds.hit K)).toReal)) := by
  have hmeas : AEMeasurable (fun ω ↦ FellCloseds.atomUnion (η ω)) P :=
    (ae_coe_atomUnion_eq_and_aemeasurable hη hν).2
  have hhit : MeasurableSet (FellCloseds.hit K) := (HitSubbasis.closed_hit hK).measurableSet
  constructor
  · rw [Measure.map_apply_of_aemeasurable hmeas hhit.compl]
    apply measure_congr
    filter_upwards [UnionVersion.counts hη hν] with ω hω
    rw [Set.mem_preimage, Set.mem_compl_iff, hω K hhit]
    simp
  · have hLaw := hη.hasLaw_apply (FellCloseds.hit K) hhit (hν K hK).ne
    have hp : MeasurableSet {x : ℝ≥0∞ | x = 0} := measurableSet_singleton 0
    rw [hLaw.measure_eq (p := fun x : ℝ≥0∞ ↦ x = 0) hp]
    have hmap : Measurable (fun n : ℕ ↦ (n : ℝ≥0∞)) := measurable_of_countable _
    rw [Measure.map_apply hmap hp]
    have hpre : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {x : ℝ≥0∞ | x = 0} = {0} := by
      ext n
      simp
    rw [hpre, poissonMeasure_singleton]
    simp [ENNReal.coe_toNNReal_eq_toReal]

end Poisson

end Kallenberg.Internal.RandomSets
