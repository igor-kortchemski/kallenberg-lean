/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.BirkhoffMaximalChecks

/-! # Positive contractions and maximal averages

[kallenberg2021], Chapter 26. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksContractions

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- Check of `IsPositiveLpContraction`: the second condition says that the operator norm is at most
`1`. -/
theorem isPositiveLpContraction_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} :
    IsPositiveLpContraction U ↔ (∀ f, 0 ≤ f → 0 ≤ U f) ∧ ‖U‖ ≤ 1 := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveLpContraction_iff

/-- Check of `birkhoffSum`, the operator `S_n` of the book: almost everywhere,
`S_n f = ∑_{k < n} T^k f` for all `n`, with the values of the functions `T^k f` at the point. -/
theorem ae_birkhoffSum_eq_sum (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ, (birkhoffSum T id n f : Lp ℝ 1 μ) s = ∑ k ∈ Finset.range n, (T^[k] f : Lp ℝ 1 μ) s := by
  exact Kallenberg.Internal.ErgodicTheory.ae_birkhoffSum_eq_sum f

/-- Check of `maximalAverage` and `maximalPartialSum`: almost everywhere, `M f > 0` if and only if
`S_n f > 0` for some `n ≥ 1`, and if and only if `M_n f > 0` for some `n`. -/
theorem ae_maximalAverage_pos_iff (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, (0 < maximalAverage T f s ↔ ∃ n : ℕ, 1 ≤ n ∧ 0 < (birkhoffSum T id n f : Lp ℝ 1 μ) s) ∧
      (0 < maximalAverage T f s ↔ ∃ n : ℕ, 0 < maximalPartialSum T n f s) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_maximalAverage_pos_iff f

end ChecksContractions

end Kallenberg

