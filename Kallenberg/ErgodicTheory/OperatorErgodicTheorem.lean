/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.ErgodicTheory.OperatorErgodic
public import Kallenberg.ErgodicTheory.L1LinftyContractions
public import Kallenberg.Internal.ErgodicTheory.WeakMaximalInequality
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionLpBounds
public import Kallenberg.Internal.ErgodicTheory.HopfDunfordSchwartzConvergence

/-! # The operator ergodic theorem and maximal inequalities

[kallenberg2021], 26.2, 26.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

section OnL1

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], Theorem 26.2 (Hopf, Dunford and Schwartz), generalized to operators that
satisfy the condition on `L¹` alone: for `f` in `L¹`, the averages `A_n f` converge almost
everywhere to a function `A f` in `L¹` with `T (A f) = A f`. The measure space is arbitrary. For the
theorem of the book, see `exists_map_eq_self_ae_tendsto_birkhoffAverage`. -/
theorem exists_map_eq_self_ae_tendsto_birkhoffAverage_of_onL1 (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ) :
    ∃ Af : Lp ℝ 1 μ, T Af = Af ∧
      ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ T id n f : Lp ℝ 1 μ) s) atTop (𝓝 (Af s)) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_map_eq_self_ae_tendsto_birkhoffAverage_of_onL1 hT f

/-- [kallenberg2021], Lemma 26.3 (ii), generalized to operators that satisfy the condition on `L¹`
alone: for `f` in `L¹` and `r > 0`, one has `r μ{M f > 2r} ≤ μ(f ; f > r)`. Both sides are written
in `[0, ∞]`, and the right-hand side is finite. -/
theorem mul_measure_maximalAverage_gt_le_of_onL1 (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage T f s} ≤
      ∫⁻ s in {s | r < f s}, ENNReal.ofReal (f s) ∂μ := by
  exact Kallenberg.Internal.ErgodicTheory.mul_measure_maximalAverage_gt_le_of_onL1 hT f hr

/-- [kallenberg2021], Lemma 26.3 (iii), for `1 < p < ∞`, generalized to operators that satisfy the
condition on `L¹` alone, with action `Tp` on `L^p`: for any `f` in `L^p`, one has
`‖M f‖_p ≤ C_p ‖f‖_p`. The book leaves the constant implicit. Here `C_p = 2 (p / (p - 1))^{1/p}`,
which depends only on `p`, as (ii) gives. The operator `Tp` exists and is unique by
`existsUnique_isLpVersion`. -/
theorem eLpNorm_maximalAverage_le_of_onL1 (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    {Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hTp : IsLpVersion T Tp) (f : Lp ℝ p μ) :
    eLpNorm (fun s ↦ (maximalAverage Tp f s).abs) p μ ≤ 2 * (p / (p - 1)) ^ (p.toReal)⁻¹ * eLpNorm f p μ := by
  exact Kallenberg.Internal.ErgodicTheory.eLpNorm_maximalAverage_le_of_onL1 hT hp1 hp hTp f

end OnL1

section AllLp

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ}

/-- [kallenberg2021], Theorem 26.2 (Hopf, Dunford and Schwartz): for a positive
`L¹`-`L^∞`-contraction `T` on any measure space and `f` in `L¹`, the averages `A_n f` converge
almost everywhere to a function `A f` in `L¹` with `T (A f) = A f`. -/
theorem exists_map_eq_self_ae_tendsto_birkhoffAverage (hT : IsPositiveL1LinftyContraction T) (f : Lp ℝ 1 μ) :
    ∃ Af : Lp ℝ 1 μ, T 1 Af = Af ∧
      ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ (T 1) id n f : Lp ℝ 1 μ) s) atTop (𝓝 (Af s)) :=
  exists_map_eq_self_ae_tendsto_birkhoffAverage_of_onL1 (isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction hT) f

/-- [kallenberg2021], Lemma 26.3 (ii): for a positive `L¹`-`L^∞`-contraction, `f` in `L¹` and
`r > 0`, one has `r μ{M f > 2r} ≤ μ(f ; f > r)`. Both sides are written in `[0, ∞]`, and the
right-hand side is finite. -/
theorem mul_measure_maximalAverage_gt_le (hT : IsPositiveL1LinftyContraction T) (f : Lp ℝ 1 μ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage (T 1) f s} ≤
      ∫⁻ s in {s | r < f s}, ENNReal.ofReal (f s) ∂μ :=
  mul_measure_maximalAverage_gt_le_of_onL1 (isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction hT) f hr

/-- [kallenberg2021], Lemma 26.3 (iii): for a positive `L¹`-`L^∞`-contraction, `1 < p ≤ ∞` and `f`
in `L^p`, one has `‖M f‖_p ≤ C_p ‖f‖_p`. The book leaves the constant implicit. Here
`C_p = 2 (p / (p - 1))^{1/p}` for `p < ∞`, and `C_∞ = 1`. -/
theorem eLpNorm_maximalAverage_le (hT : IsPositiveL1LinftyContraction T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (f : Lp ℝ p μ) :
    eLpNorm (fun s ↦ (maximalAverage (T p) f s).abs) p μ ≤
      (if p = ∞ then 1 else 2 * (p / (p - 1)) ^ (p.toReal)⁻¹) * eLpNorm f p μ := by
  split_ifs with hp
  · subst hp
    rw [one_mul]
    exact Kallenberg.eLpNorm_top_maximalAverage_le (hT.isPositiveLpContraction ∞).norm_le f
  · exact eLpNorm_maximalAverage_le_of_onL1 (isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction hT) hp1 hp
      (isLpVersion_of_isPositiveL1LinftyContraction hT p) f

end AllLp

end Kallenberg
