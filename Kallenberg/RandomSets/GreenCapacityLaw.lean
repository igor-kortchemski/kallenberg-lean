/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.RandomSets.CapacityLimits
public import Kallenberg.Internal.RandomSets.CapacityVoids
public import Kallenberg.Internal.RandomSets.GreenIntensity
public import Kallenberg.Internal.RandomSets.LocalUniqueness
public import Kallenberg.Internal.RandomSets.RegularWindows
public import Kallenberg.Internal.RandomSets.TruncatedLaw
public import Kallenberg.RandomSets.PoissonUnions
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # The Green capacity as the mass of the closed sets that hit a compact set

[kallenberg2021], 34.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting functions -/

namespace Kallenberg

/-! ### 34.21: Green capacities and random closed sets

The closed subsets of `D` are those of the subspace `D`, that is, the elements of `FellCloseds D`.
For `K ⊆ D`, the set `Subtype.val ⁻¹' K` is `K` as a subset of this subspace. A measure on the
nonempty closed sets is a measure `ν` on `FellCloseds D` with `ν {∅} = 0`. -/

section Capacity

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- For the first equality in [kallenberg2021], Theorem 34.21, let `D` be Greenian and open. There
is exactly one measure `ν` on the closed subsets of `D` that gives zero mass to the empty closed set
and satisfies `C_K^D = ν {F ; F ∩ K ≠ ∅}` for every `K ∈ regularCompacts Q D`, the compact subsets
of `D` with regular boundary. The equality makes `ν` finite on each such hitting set. The total mass
of `ν` can be infinite. -/
theorem existsUnique_measure_greenCapacity_eq_hit (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    ∃! ν : Measure (FellCloseds D), ν {F | (F : Set D) = ∅} = 0 ∧
      ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K)) := by
  exact Kallenberg.Internal.RandomSets.existsUnique_measure_greenCapacity_eq_hit hQ hD hG

/-- [kallenberg2021], before Theorem 34.21: the measure `ν` of the theorem is finite on the sets
`{F ; F ∩ K ≠ ∅}` for every compact subset `K` of `D`, with regular boundary or not, and there is a
Poisson process with intensity `ν`. So the random closed set of the next statement exists. -/
theorem hit_lt_top_and_exists_isPoissonProcess_of_greenCapacity_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {ν : Measure (FellCloseds D)}
    (h0 : ν {F | (F : Set D) = ∅} = 0) (hν : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K))) :
    (∀ K : Set D, IsCompact K → ν (FellCloseds.hit K) < ∞) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure (FellCloseds D)), IsProbabilityMeasure P ∧ IsPoissonProcess η ν P := by
  exact Kallenberg.Internal.RandomSets.hit_lt_top_and_exists_isPoissonProcess_of_greenCapacity_eq hQ hD h0 hν

/-- [kallenberg2021], Theorem 34.21, second equality: let `ν` be the measure of the theorem, and
`π_ν` the law of the union of a Poisson process of closed sets with intensity `ν`. Then
`C_K^D = -log π_ν {F ; F ∩ K = ∅}` for all compact sets `K ⊆ D` with regular boundary. The logarithm
has values in `[-∞, ∞]`, with `log 0 = -∞`. -/
theorem greenCapacity_eq_neg_log_map_atomUnion (hQ : IsBrownianFamily Q) (hD : IsOpen D) {ν : Measure (FellCloseds D)}
    (hν : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K))) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → Measure (FellCloseds D)} (hη : IsPoissonProcess η ν P) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    ((greenCapacity Q D K : ℝ≥0∞) : EReal) =
      -ENNReal.log (P.map (fun ω ↦ FellCloseds.atomUnion (η ω)) (FellCloseds.hit (Subtype.val ⁻¹' K))ᶜ) := by
  exact Kallenberg.Internal.RandomSets.greenCapacity_eq_neg_log_map_atomUnion hQ hD hν hη hK

end Capacity

end Kallenberg
