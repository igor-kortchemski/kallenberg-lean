/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.RandomSets.PoissonAtoms
public import Kallenberg.Internal.RandomSets.UnionVersion
public import Kallenberg.Internal.RandomSets.VoidMass
public import Kallenberg.RandomSets.HittingLaws

/-! # The union of the closed sets of a Poisson process

[kallenberg2021], 34.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting functions -/

namespace Kallenberg

/-! ### Before 34.21: the union of a Poisson process of closed sets -/

section Poisson

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {η : Ω → Measure (FellCloseds S)} {ν : Measure (FellCloseds S)}

/-- In the setting before Theorem 34.21 of [kallenberg2021], let `η` be a Poisson process of closed
sets whose intensity `ν` is finite on the sets `{F ; F ∩ K ≠ ∅}` for compact `K`. The union of the
atoms of `η` is almost surely closed, and its closure is an almost everywhere measurable random
closed set. It is not needed that `ν {∅} = 0`. -/
theorem ae_coe_atomUnion_eq_and_aemeasurable (hη : IsPoissonProcess η ν P) (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞) :
    (∀ᵐ ω ∂P, (FellCloseds.atomUnion (η ω) : Set S) = ⋃ F ∈ {F : FellCloseds S | 0 < η ω {F}}, (F : Set S)) ∧
      AEMeasurable (fun ω ↦ FellCloseds.atomUnion (η ω)) P := by
  exact Kallenberg.Internal.RandomSets.ae_coe_atomUnion_eq_and_aemeasurable hη hν

/-- [kallenberg2021], before Theorem 34.21, the display: let `π_ν` be the law of the union `φ` of a
Poisson process `η` of closed sets, with intensity `ν`, which is finite on the sets
`{F ; F ∩ K ≠ ∅}` for compact `K`. For `K` compact,
`π_ν {F ; F ∩ K = ∅} = P {η {F ; F ∩ K ≠ ∅} = 0} = exp (-ν {F ; F ∩ K ≠ ∅})`. -/
theorem map_atomUnion_compl_hit_eq (hη : IsPoissonProcess η ν P) (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞)
    {K : Set S} (hK : IsCompact K) :
    P.map (fun ω ↦ FellCloseds.atomUnion (η ω)) (FellCloseds.hit K)ᶜ = P {ω | η ω (FellCloseds.hit K) = 0} ∧
      P {ω | η ω (FellCloseds.hit K) = 0} = ENNReal.ofReal (Real.exp (-(ν (FellCloseds.hit K)).toReal)) := by
  exact Kallenberg.Internal.RandomSets.map_atomUnion_compl_hit_eq hη hν hK

end Poisson

end Kallenberg
