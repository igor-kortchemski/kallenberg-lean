/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem

/-! # Auxiliary results: Small translation error for varying bounded tests

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

namespace ShiftDifference

/-- For uniformly bounded measurable functions `g n`, the difference between their integrals after
translation by `a` and their integrals tends to zero when the probability measures `μ n` are
asymptotically invariant. -/
theorem moving {d : ℕ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariant μ atTop) (a : EuclideanSpace ℝ (Fin d))
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ n, Measurable (g n)) {C : ℝ} (hb : ∀ n x, |g n x| ≤ C) :
    Tendsto (fun n ↦ (∫ x, g n (x + a) ∂μ n) - ∫ x, g n x ∂μ n) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n ↦ ENNReal.ofReal (2 * C) * etvDist (μ n) (μ n ∗ Measure.dirac a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C)) (hμ.2 a) (Or.inr ENNReal.ofReal_ne_top)
  have hbound : ∀ n, ‖(∫ x, g n (x + a) ∂μ n) - ∫ x, g n x ∂μ n‖ₑ ≤
      ENNReal.ofReal (2 * C) * etvDist (μ n) (μ n ∗ Measure.dirac a) := by
    intro n
    have hint : ∫ x, g n (x + a) ∂μ n = ∫ x, g n x ∂(μ n ∗ Measure.dirac a) := by
      rw [Measure.conv_dirac]
      exact (integral_map (measurable_add_const a).aemeasurable (hg n).aestronglyMeasurable).symm
    have hle := Kallenberg.Internal.ErgodicTheory.enorm_integral_sub_integral_le_mul_etvDist
      (μ n) (μ n ∗ Measure.dirac a) (hg n) (hb n)
    rw [hint]
    rw [← neg_sub (∫ x, g n x ∂μ n) (∫ x, g n x ∂(μ n ∗ Measure.dirac a)), enorm_neg]
    exact hle
  have hconv : Tendsto (fun n ↦ ‖(∫ x, g n (x + a) ∂μ n) - ∫ x, g n x ∂μ n‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound
  exact tendsto_zero_iff_enorm_tendsto_zero.mpr hconv

end ShiftDifference

end Kallenberg.Internal.PalmMeasures
