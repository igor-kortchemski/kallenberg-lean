/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.RatioErgodicTerms
public import Kallenberg.Internal.ErgodicTheory.FillingOperatorPositivity
public import Kallenberg.Internal.ErgodicTheory.FillingFunctionalComparison
public import Kallenberg.Internal.ErgodicTheory.RatioErgodicBounds

/-! # The ratio ergodic theorem

[kallenberg2021], 26.4 to 26.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### The ratio ergodic theorem, 26.4 to 26.7 -/

section Ratio

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], Theorem 26.4 (Chacon and Ornstein): for a positive `L¹`-contraction on any
measure space, `f` in `L¹` and `g ≥ 0` in `L¹`, the ratio `S_n f / S_n g` converges to a finite
limit almost everywhere on the set where `S_∞ g > 0`. -/
theorem ae_exists_tendsto_birkhoffSum_div (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) atTop (𝓝 c) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_exists_tendsto_birkhoffSum_div hT f hg

/-- [kallenberg2021], Lemma 26.5: under the assumptions of Theorem 26.4, `T^n f / S_{n+1} g → 0`
almost everywhere on the set where `S_∞ g > 0`. -/
theorem ae_tendsto_iterate_div_birkhoffSum_zero (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      Tendsto (fun n : ℕ ↦ (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_iterate_div_birkhoffSum_zero hT f hg

/-- [kallenberg2021], Lemma 26.6: for `h` in `L¹` and `n ≥ 1`, `F^{n-1} h ≥ 0` almost everywhere on
the set where `M_n h > 0`, where `F` is the filling operator. Only the positivity of `T` is needed.
For `n = 0` the set is empty and the statement says nothing. -/
theorem ae_fillingOperator_iterate_nonneg (hT : ∀ f, 0 ≤ f → 0 ≤ T f) (h : Lp ℝ 1 μ) (n : ℕ) :
    ∀ᵐ s ∂μ, 0 < maximalPartialSum T n h s → 0 ≤ ((fillingOperator T)^[n - 1] h : Lp ℝ 1 μ) s := by
  exact Kallenberg.Internal.ErgodicTheory.ae_fillingOperator_iterate_nonneg hT h n

/-- [kallenberg2021], Lemma 26.7: for a positive `L¹`-contraction, `f, g ≥ 0` in `L¹` and a
measurable set `B`, if `limsup_n S_n (f - g) > 0` almost everywhere on `B`, then `ψ_B f ≥ ψ_B g`.
The upper limit is taken in `EReal`. The inclusion of `B` is asked up to a null set, since the
functions are classes. -/
theorem fillingFunctional_le_of_limsup_birkhoffSum_pos (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) {B : Set S}
    (hB : MeasurableSet B)
    (h : ∀ᵐ s ∂μ, s ∈ B → 0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (f - g) : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop) :
    fillingFunctional T B g ≤ fillingFunctional T B f := by
  exact Kallenberg.Internal.ErgodicTheory.fillingFunctional_le_of_limsup_birkhoffSum_pos hT hf hg hB h

end Ratio

end Kallenberg

