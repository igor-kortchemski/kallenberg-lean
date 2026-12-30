/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.JumpProcess.Yaglom

/-! # Critical Bienaymé processes

[kallenberg2021], 13.18 and 13.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Bienayme

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m}

/-! ### 13.19 and 13.18: the critical case -/

/-- Check for 13.18 and 13.19: if `ν {0} ≠ 1`, in particular if `E X_1 = 1`, then `P(X_n > 0) > 0`
for every `n`, and `E s^{X_n} < 1` for `0 ≤ s < 1`. So the conditional probabilities of 13.18 and
the denominators of 13.19 are meaningful. -/
theorem measure_pos_and_pgf_lt_one (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1) (n : ℕ) :
    0 < P {ω | 0 < X n ω} ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, pgf (X n) P s < 1 := by
  exact Kallenberg.Internal.JumpProcess.measure_pos_and_pgf_lt_one hX hν0 n

/-- [kallenberg2021], Lemma 13.19: for a critical Bienaymé process with finite variance `σ² = 2c`,
let `f_n(s) = E s^{X_n}`. Then `n⁻¹ (1 / (1 - f_n(s)) - 1 / (1 - s)) → c`, uniformly in
`s ∈ [0, 1)`. The case `σ² = 0`, excluded in the book, is included: both sides are then `0`. The
denominators are not `0`, by `measure_pos_and_pgf_lt_one`. -/
theorem tendstoUniformlyOn_pgf (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {c : ℝ} (hc : Var[fun ω ↦ (X 1 ω : ℝ); P] = 2 * c) :
    TendstoUniformlyOn (fun (n : ℕ) (s : ℝ) ↦ (1 / (n : ℝ)) * (1 / (1 - pgf (X n) P s) - 1 / (1 - s)))
      (fun _ ↦ c) atTop (Set.Ico 0 1) := by
  exact Kallenberg.Internal.JumpProcess.tendstoUniformlyOn_pgf hX hμ hL2 hc

/-- [kallenberg2021], Theorem 13.18 (i) (Kolmogorov): for a critical Bienaymé process with variance
`σ² ∈ (0, ∞)`, `n P(X_n > 0) → 2 / σ²`. -/
theorem tendsto_mul_measureReal_pos (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) (hσ : 0 < Var[fun ω ↦ (X 1 ω : ℝ); P]) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 0 < X n ω}) atTop
      (𝓝 (2 / Var[fun ω ↦ (X 1 ω : ℝ); P])) := by
  exact Kallenberg.Internal.JumpProcess.tendsto_mul_measureReal_pos hX hμ hL2 hσ

/-- [kallenberg2021], Theorem 13.18 (ii) (Yaglom): for a critical Bienaymé process with variance
`σ² ∈ (0, ∞)`, `P(n⁻¹ X_n > r | X_n > 0) → exp (-2 r / σ²)` for every `r ≥ 0`. The conditional
probability is the elementary one, for an event of positive probability by
`measure_pos_and_pgf_lt_one`. -/
theorem tendsto_cond_measureReal_lt (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) (hσ : 0 < Var[fun ω ↦ (X 1 ω : ℝ); P]) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.cond P {ω | 0 < X n ω}).real {ω | r < (X n ω : ℝ) / n}) atTop
      (𝓝 (Real.exp (-2 * r / Var[fun ω ↦ (X 1 ω : ℝ); P]))) := by
  exact Kallenberg.Internal.JumpProcess.tendsto_cond_measureReal_lt hX hμ hL2 hσ hr

end Bienayme

end Kallenberg

