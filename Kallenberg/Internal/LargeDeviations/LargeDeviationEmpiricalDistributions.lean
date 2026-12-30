/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions

/-! # Large deviations helpers: empirical distributions

The empirical distribution of the first `n + 1` terms of a sequence depends only on these terms, and
it is a measurable function of the sequence. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.LargeDeviations

/-- The empirical distribution of `n + 1` terms depends only on those terms. -/
theorem empiricalDistribution_congr {S : Type*} [MeasurableSpace S] {x y : ℕ → S} {n : ℕ}
    (h : ∀ k ∈ Finset.range (n + 1), x k = y k) : empiricalDistribution x n = empiricalDistribution y n := by
  apply Subtype.ext
  simp only [empiricalDistribution]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k hk]

/-- The empirical distribution of the first `n + 1` terms is a measurable function of the sequence.
-/
theorem measurable_empiricalDistribution {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (fun x : ℕ → S ↦ empiricalDistribution x n) := by
  apply Measurable.subtype_mk
  have hdirac : ∀ k : ℕ, Measurable (fun x : ℕ → S => Measure.dirac (x k)) :=
    fun k => Measure.measurable_dirac.comp (measurable_pi_apply k)
  have hsum : Measurable (fun x : ℕ → S => ∑ k ∈ Finset.range (n + 1), Measure.dirac (x k)) :=
    Finset.measurable_sum _ (fun k _ => hdirac k)
  have hsmul : Measurable (fun x : ℕ → S => ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (x k)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp hsum)
  convert hsmul using 1

/-- The empirical distribution of an almost everywhere measurable sequence is almost everywhere
measurable in the space of probability measures. -/
lemma aemeasurable_empiricalDistribution {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → S} (hξ : ∀ k, AEMeasurable (ξ k) P) (n : ℕ) :
    AEMeasurable (fun ω : Ω => empiricalDistribution (fun k => ξ k ω) n) P :=
  (measurable_empiricalDistribution n).comp_aemeasurable (aemeasurable_pi_iff.mpr hξ)

end Kallenberg.Internal.LargeDeviations
