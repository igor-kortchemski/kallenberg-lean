/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.DriftChangeExistence
public import Kallenberg.Internal.StochasticEquations.DriftChangeUniqueness
public import Kallenberg.Internal.StochasticEquations.TimeChangeEquations

/-! # Drift transformations and scaling for stochastic equations

[kallenberg2021], 32.12, 32.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### 32.12 and 32.13: transformation of the drift, scaling -/

section Transformations

variable {d r : ℕ}

/-- [kallenberg2021], Proposition 32.12 (i): let `σ`, `b` and `c` be progressive, with `c` bounded.
For every initial law, weak existence holds for the equation `(σ, b)` iff it holds for
`(σ, b + σ c)`. -/
theorem weakExistence_add_mulVec_iff {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ} (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) (hc : IsProgressiveFunctional c) (hbdd : ∃ K : ℝ, ∀ t x j, |c t x j| ≤ K)
    (μ : Measure (Fin d → ℝ)) :
    WeakExistence σ b μ ↔ WeakExistence σ (fun t x ↦ b t x + (σ t x).mulVec (c t x)) μ := by
  exact Kallenberg.Internal.StochasticEquations.weakExistence_add_mulVec_iff hσ hb hc hbdd μ

/-- [kallenberg2021], Proposition 32.12 (ii): let `σ`, `b` and `h` be progressive, such that
`c = σ' h` is bounded. For every initial law, uniqueness in law holds for the equation `(σ, b)` iff
it holds for `(σ, b + σ c)`. The function `h` need not be bounded. -/
theorem uniquenessInLaw_add_mulVec_iff {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hh : IsProgressiveFunctional h) (hbdd : ∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K) (μ : Measure (Fin d → ℝ)) :
    UniquenessInLaw σ b μ ↔ UniquenessInLaw σ (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) μ := by
  exact Kallenberg.Internal.StochasticEquations.uniquenessInLaw_add_mulVec_iff hσ hb hh hbdd μ

/-- [kallenberg2021], Proposition 32.13: let `σ`, `b` and `c` be measurable functions on `ℝ^d`,
where the values of `c` lie in a compact subset of `(0, ∞)`. For every initial law, weak existence
holds for the equation `(σ, b)` iff it holds for `(c σ, c² b)`, and so does uniqueness in law. -/
theorem weakExistence_iff_smul_and_uniquenessInLaw_iff_smul {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hσ : Measurable σ) (hb : Measurable b) (hc : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ x, ε ≤ c x ∧ c x ≤ K) (μ : Measure (Fin d → ℝ)) :
    (WeakExistence (stateFunctional σ) (stateFunctional b) μ ↔
      WeakExistence (stateFunctional fun x ↦ c x • σ x) (stateFunctional fun x ↦ c x ^ 2 • b x) μ) ∧
      (UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ ↔
        UniquenessInLaw (stateFunctional fun x ↦ c x • σ x) (stateFunctional fun x ↦ c x ^ 2 • b x) μ) := by
  exact Kallenberg.Internal.StochasticEquations.weakExistence_iff_smul_and_uniquenessInLaw_iff_smul hσ hb hc hrange μ

end Transformations

end Kallenberg

