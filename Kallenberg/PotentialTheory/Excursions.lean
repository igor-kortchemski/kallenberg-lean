/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.CountKernels
public import Kallenberg.Internal.PotentialTheory.ExcursionOrder
public import Kallenberg.Internal.PotentialTheory.ExcursionStops
public import Kallenberg.Internal.PotentialTheory.SingleExcursion

/-! # Excursions between two sets

[kallenberg2021], 34.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting and quitting during the successive excursions in a smaller domain -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `excursionHittingTime` and `excursionQuittingTime`, for every path: let `D ⊆ D'`, with
`D` open, and `K ⊆ D` closed. The `j`-th hitting time is at most the `j`-th quitting time; if it is
finite, the path is then in `K`, before the exit from `D'`; and between the `j`-th quitting time and
the next hitting time, if the latter is finite, the path leaves `D`. -/
theorem excursionHittingTime_le_and_exists_notMem (hD : IsOpen D) (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    (hKD : K ⊆ D) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    excursionHittingTime D D' K j ω ≤ excursionQuittingTime D D' K j ω ∧
      (excursionHittingTime D D' K j ω < ⊤ →
        ω.1 ((excursionHittingTime D D' K j ω).untopD 0) ∈ K ∧ excursionHittingTime D D' K j ω < domainExitTime D' ω) ∧
      (excursionHittingTime D D' K (j + 1) ω < ⊤ →
        ∃ s : ℝ≥0, excursionQuittingTime D D' K j ω < s ∧ (s : WithTop ℝ≥0) < excursionHittingTime D D' K (j + 1) ω ∧ ω.1 s ∉ D) := by
  exact Kallenberg.Internal.PotentialTheory.excursionHittingTime_le_and_exists_notMem hD hDD' hK hKD ω j

/-- [kallenberg2021], before Theorem 34.19: for open sets `D ⊆ D'` and a closed set `K ⊆ D`, the
hitting times `τ_j` are stopping times for the right-continuous filtration, although the quitting
times `γ_j` in their definition need not be: `τ_{j+1}` is the first visit to `K` after the first
exit from `D` after `τ_j`, if this is before `ζ_{D'}`. -/
theorem isStoppingTime_excursionHittingTime (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hKD : K ⊆ D) (j : ℕ) :
    IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (excursionHittingTime D D' K j) := by
  exact Kallenberg.Internal.PotentialTheory.isStoppingTime_excursionHittingTime hD hD' hDD' hK hKD j

/-- Check of the extended kernels: they are the expected numbers of the `j` for which `X(τ_j)`,
respectively `X(γ_j)`, is in the set `A`. -/
theorem extendedHittingKernel_apply_and_extendedQuittingKernel_apply
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (hD : IsOpen D) (hD' : IsOpen D')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    extendedHittingKernel Q D D' K x A =
        ∑' j, Q x {ω | excursionHittingTime D D' K j ω < ⊤ ∧ ω.1 ((excursionHittingTime D D' K j ω).untopD 0) ∈ A} ∧
      extendedQuittingKernel Q D D' K x A =
        ∑' j, Q x {ω | excursionQuittingTime D D' K j ω < ⊤ ∧ ω.1 ((excursionQuittingTime D D' K j ω).untopD 0) ∈ A} := by
  exact Kallenberg.Internal.PotentialTheory.extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD' hK x hA

/-- Check of the extended kernels: for `D' = D` they are the hitting kernel `H_K^D` and the quitting
kernel `L_K^D`. -/
theorem extendedHittingKernel_self_and_extendedQuittingKernel_self
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (hD : IsOpen D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (hKD : K ⊆ D) :
    extendedHittingKernel Q D D K = hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K ∧
      extendedQuittingKernel Q D D K = quittingKernel Q D K := by
  exact Kallenberg.Internal.PotentialTheory.extendedHittingKernel_self_and_extendedQuittingKernel_self Q hD hK hKD

end Green

end Kallenberg
