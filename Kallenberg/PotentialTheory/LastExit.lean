/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.FiniteLastExit
public import Kallenberg.Internal.PotentialTheory.LastVisits
public import Kallenberg.Internal.PotentialTheory.RandomEvaluation
public import Kallenberg.Internal.PotentialTheory.RegularUnions

/-! # Last exit times and regular compact sets

[kallenberg2021], 34.14 to 34.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting and quitting during the successive excursions in a smaller domain -/

namespace Kallenberg

section Checks

/-! ### Checks of the definitions: last exit, quitting kernel -/

/-- Check of `lastExitTime`, for every path: the last exit time from `K` is positive iff `K` is hit,
at a positive time, before the exit from `D`. -/
theorem lastExitTime_pos_iff {E : Type*} [TopologicalSpace E] (D K : Set E) (ω : ContinuousPath E) :
    0 < lastExitTime D K ω ↔ hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω := by
  exact Kallenberg.Internal.PotentialTheory.lastExitTime_pos_iff D K ω

/-- Check of `lastExitTime`, for every path, an open set `D` and a closed set `K ⊆ D`: when the last
exit time from `K` is positive and finite, it is smaller than the exit time from `D`, the path is
then on the boundary of `K`, and it does not visit `K` between this time and the exit from `D`. -/
theorem lastExitTime_lt_domainExitTime_and_mem_frontier {E : Type*} [TopologicalSpace E] {D K : Set E} (hD : IsOpen D) (hK : IsClosed K)
    (hKD : K ⊆ D) {ω : ContinuousPath E} (h0 : 0 < lastExitTime D K ω) (htop : lastExitTime D K ω < ⊤) :
    lastExitTime D K ω < domainExitTime D ω ∧ ω.1 ((lastExitTime D K ω).untopD 0) ∈ frontier K ∧
      ∀ t : ℝ≥0, lastExitTime D K ω < t → (t : WithTop ℝ≥0) < domainExitTime D ω → ω.1 t ∉ K := by
  exact Kallenberg.Internal.PotentialTheory.lastExitTime_lt_domainExitTime_and_mem_frontier hD hK hKD h0 htop

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `lastExitTime`: if `D` is Greenian and `K` compact, the last exit time is finite almost
surely, from every starting point. For `d ≥ 3` and `D = ℝ^d` this is the transience of Brownian
motion. -/
theorem ae_lastExitTime_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂Q x, lastExitTime D K ω < ⊤ := by
  exact Kallenberg.Internal.PotentialTheory.ae_lastExitTime_lt_top hQ hD hG hK x

/-- Check of `quittingKernel`: for an open set `D` and a closed set `K`, it is
`P_x {0 < γ < ∞, X_γ ∈ dy}`, where `γ` is the last exit time. -/
theorem quittingKernel_apply (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (hD : IsOpen D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    quittingKernel Q D K x A =
      Q x {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤ ∧ ω.1 ((lastExitTime D K ω).untopD 0) ∈ A} := by
  exact Kallenberg.Internal.PotentialTheory.quittingKernel_apply Q hD hK x hA

/-! ### Checks of the definitions: regular closed and compact subsets -/

/-- Check of `IsRegularClosedIn`: the class contains `∅` and the open set `D` itself, whatever the
boundary of `D` is; it is closed under finite unions; and its elements are subsets `B` of `D` for
which `D \ B` is open. -/
theorem isRegularClosedIn_self_and_union {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E)) {D : Set E}
    (hD : IsOpen D) :
    IsRegularClosedIn Q D ∅ ∧ IsRegularClosedIn Q D D ∧
      (∀ B C, IsRegularClosedIn Q D B → IsRegularClosedIn Q D C → IsRegularClosedIn Q D (B ∪ C)) ∧
      ∀ B, IsRegularClosedIn Q D B → B ⊆ D ∧ IsOpen (D \ B) := by
  exact Kallenberg.Internal.PotentialTheory.isRegularClosedIn_self_and_union Q hD

/-- Check of `regularCompacts`: its elements are the compact sets `K ⊆ D` whose boundary is regular
in the sense of `HasRegularBoundary Q Kᶜ`. So the regularity of `K` does not depend on `D`. -/
theorem mem_regularCompacts_iff {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E))
    {D K : Set E} : K ∈ regularCompacts Q D ↔ IsCompact K ∧ K ⊆ D ∧ HasRegularBoundary Q Kᶜ := by
  exact Kallenberg.Internal.PotentialTheory.mem_regularCompacts_iff Q

/-- [kallenberg2021], before Corollary 34.16: the class of the compact subsets of `D` with regular
boundary contains `∅` and is closed under finite unions. So the notion of an alternating function
has a meaning on it. -/
theorem empty_mem_regularCompacts_and_union_mem {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E))
    (D : Set E) :
    ∅ ∈ regularCompacts Q D ∧ ∀ K ∈ regularCompacts Q D, ∀ L ∈ regularCompacts Q D, K ∪ L ∈ regularCompacts Q D := by
  exact Kallenberg.Internal.PotentialTheory.empty_mem_regularCompacts_and_union_mem Q D

end Checks

end Kallenberg
