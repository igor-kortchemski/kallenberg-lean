/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.DomainOrder
public import Kallenberg.Internal.PotentialTheory.DomainTransfer
public import Kallenberg.Internal.PotentialTheory.ExcursionBind
public import Kallenberg.Internal.PotentialTheory.ExtendedLaw
public import Kallenberg.Internal.PotentialTheory.GrowingDomain
public import Kallenberg.Internal.PotentialTheory.MeanCount
public import Kallenberg.Internal.PotentialTheory.NeighborhoodCharge
public import Kallenberg.Internal.PotentialTheory.SegmentOccupation
public import Kallenberg.Internal.PotentialTheory.ShrinkingDomain
public import Kallenberg.Internal.PotentialTheory.VisitMatching
public import Kallenberg.Internal.PotentialTheory.VisitPartition

/-! # Equilibrium measures in two open sets

[kallenberg2021], 34.19, 34.20. -/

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

/-! ### 34.19, 34.20: dependence on the domain -/

/-- [kallenberg2021], the display in the proof of Theorem 34.19: for open sets `D ⊆ D'`, where `D'`
is Greenian, and a compact set `K ⊆ D`, `L_K^{D,D'}(x, dy) = g^{D'}(x, y) μ_K^D(dy)` for every
`x ∈ D'`. For `D' = D` it is Theorem 34.14 (i). -/
theorem extendedQuittingKernel_eq_withDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hG : IsGreenian Q D')
    (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D') :
    extendedQuittingKernel Q D D' K x = (equilibriumMeasure Q D K).withDensity (greenFunction Q D' x) := by
  exact Kallenberg.Internal.PotentialTheory.extendedQuittingKernel_eq_withDensity hQ hD hD' hG hDD' hK hKD hx

/-- [kallenberg2021], Theorem 34.19: let `D ⊆ D'` be open sets, `D'` Greenian, and let `K ⊆ K'` be
compact sets with regular boundary, `K ⊆ D` and `K' ⊆ D'`. Then
`μ_K^D = μ_{K'}^{D'} H_K^{D,D'} = μ_{K'}^{D'} L_K^{D,D'}`. That `D` is Greenian follows from the
hypotheses. -/
theorem equilibriumMeasure_eq_bind_extendedHittingKernel_and_eq_bind_extendedQuittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hD' : IsOpen D') (hG : IsGreenian Q D') (hDD' : D ⊆ D') {K K' : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D)
    (hK' : K' ∈ regularCompacts Q D') (hKK' : K ⊆ K') :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedHittingKernel Q D D' K) ∧
      equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedQuittingKernel Q D D' K) := by
  exact Kallenberg.Internal.PotentialTheory.equilibriumMeasure_eq_bind_extendedHittingKernel_and_eq_bind_extendedQuittingKernel hQ hD hD' hG hDD' hK hK' hKK'

/-- [kallenberg2021], Corollary 34.20, monotonicity: for open sets `D ⊆ D'`, `D'` Greenian, and a
compact set `K ⊆ D` with regular boundary, `μ_K^{D'} ≤ μ_K^D`, as measures. -/
theorem equilibriumMeasure_anti_domain (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hG : IsGreenian Q D') (hDD' : D ⊆ D')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) : equilibriumMeasure Q D' K ≤ equilibriumMeasure Q D K := by
  exact Kallenberg.Internal.PotentialTheory.equilibriumMeasure_anti_domain hQ hD hD' hG hDD' hK

/-- [kallenberg2021], Corollary 34.20, continuity from above: let the open sets `U_n` decrease, with
an intersection `D = ⋂ U_n` that is open, and let `U_0` be Greenian; then all these sets are
Greenian. For a compact set `K ⊆ D` with regular boundary, `μ_K^{U_n}(A) → μ_K^D(A)` for every set
`A`. In particular the capacities converge, and the measures converge weakly. The open set `D` is
the intersection itself. The statement does not cover the interior of an intersection that is not
open. -/
theorem tendsto_equilibriumMeasure_apply_of_antitone_domain (hQ : IsBrownianFamily Q) {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ n, IsOpen (U n)) (hanti : Antitone U) (hD : IsOpen (⋂ n, U n)) (hG : IsGreenian Q (U 0)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q (⋂ n, U n)) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ equilibriumMeasure Q (U n) K A) atTop (𝓝 (equilibriumMeasure Q (⋂ n, U n) K A)) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_equilibriumMeasure_apply_of_antitone_domain hQ hU hanti hD hG hK A

/-- [kallenberg2021], Corollary 34.20, continuity from below: let the open sets `U_n` increase to
`D = ⋃ U_n`, a Greenian set; then all the `U_n` are Greenian. For a compact set `K ⊆ D` with regular
boundary, `μ_K^{U_n}(A) → μ_K^D(A)` for every set `A`. In particular the capacities converge, and
the measures converge weakly. The set `K` is contained in `U_n` for all large `n`; the other terms
do not matter. -/
theorem tendsto_equilibriumMeasure_apply_of_monotone_domain (hQ : IsBrownianFamily Q) {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (hG : IsGreenian Q (⋃ n, U n)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q (⋃ n, U n)) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ equilibriumMeasure Q (U n) K A) atTop (𝓝 (equilibriumMeasure Q (⋃ n, U n) K A)) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_equilibriumMeasure_apply_of_monotone_domain hQ hU hmono hG hK A

end Green

end Kallenberg
