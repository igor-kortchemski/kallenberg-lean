/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Rational times in the half-line

Density of the nonnegative rational numbers in `ℝ≥0`, and the filters of rational times to the right
of a time. -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The nonnegative rational numbers are dense in `ℝ≥0`. -/
lemma denseRange_nnratCast : DenseRange (fun q : ℚ≥0 ↦ (q : ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  lift q to ℚ≥0 using hq
  have h3 : (q : ℝ≥0) = Real.toNNReal ((q : ℚ) : ℝ) := by
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_cast
  rw [← h3] at h1 h2
  exact ⟨_, ⟨q, rfl⟩, h1, h2⟩

/-- A rational number strictly between two nonnegative reals. -/
lemma exists_nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq
  have he : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_cast
  exact ⟨q, he ▸ h1, he ▸ h2⟩

/-- Every time is a limit of strictly larger rational times. -/
theorem neBot_comap_nnratCast_nhdsGT (t : ℝ≥0) :
    NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
  refine comap_neBot_iff.2 fun O hO ↦ ?_
  obtain ⟨v, hv, hvO⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hO
  obtain ⟨q, h1, h2⟩ := exists_nnrat_btwn hv
  exact ⟨q, hvO ⟨h1, h2⟩⟩

/-- A nonnegative rational number, read in `ℝ≥0`, is its numerator times the inverse of its
denominator. -/
lemma nnratCast_eq_mul_inv (q : ℚ≥0) :
    (q : ℝ≥0) = (q.num : ℝ≥0) * (q.den : ℝ≥0)⁻¹ := by
  calc
    (q : ℝ≥0) = ((NNRat.divNat q.num q.den : ℚ≥0) : ℝ≥0) := by rw [NNRat.num_divNat_den]
    _ = (q.num : ℝ≥0) / (q.den : ℝ≥0) := NNRat.cast_divNat _ _
    _ = (q.num : ℝ≥0) * (q.den : ℝ≥0)⁻¹ := div_eq_mul_inv _ _

end Kallenberg.Internal.LevyProcesses
