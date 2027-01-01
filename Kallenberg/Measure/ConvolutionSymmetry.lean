/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Prod

/-! # Symmetry of the convolution of two functions

[kallenberg2021], 1.30.

On a commutative measurable group with an s-finite invariant measure `λ`, the convolution integral
of two nonnegative functions does not depend on their order, at every point. -/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- An s-finite invariant measure on a commutative measurable group is invariant under `x ↦ -x`. -/
private theorem isNegInvariant_of_isAddLeftInvariant {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    (lam : Measure G) [SFinite lam] [lam.IsAddLeftInvariant] : lam.IsNegInvariant := by
  have key : ∀ A B : Set G, MeasurableSet A → MeasurableSet B →
      lam A * lam B = lam A * lam (-B) := by
    intro A B hA hB
    have h := (measurePreserving_add_prod_neg lam lam).measure_preimage (hA.prod hB).nullMeasurableSet
    rw [Measure.prod_prod, Measure.prod_apply ((measurePreserving_add_prod_neg lam lam).measurable (hA.prod hB))] at h
    rw [← h]
    have : ∀ x : G, lam (Prod.mk x ⁻¹' ((fun z : G × G ↦ (z.2 + z.1, -z.1)) ⁻¹' A ×ˢ B)) =
        (-B).indicator (fun _ ↦ lam A) x := by
      intro x
      by_cases hx : -x ∈ B
      · rw [Set.indicator_of_mem (by simpa using hx)]
        have : Prod.mk x ⁻¹' ((fun z : G × G ↦ (z.2 + z.1, -z.1)) ⁻¹' A ×ˢ B) = (fun y ↦ x + y) ⁻¹' A := by
          ext y; simp [hx, add_comm]
        rw [this, measure_preimage_add]
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        have : Prod.mk x ⁻¹' ((fun z : G × G ↦ (z.2 + z.1, -z.1)) ⁻¹' A ×ˢ B) = ∅ := by
          ext y; simp [hx]
        rw [this, measure_empty]
    simp only [this]
    rw [lintegral_indicator_const hB.neg]
  refine ⟨Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.neg_apply]
  have h1 := key B B hB hB
  have h2 := key (-B) B hB.neg hB
  have h3 : lam B * lam B = lam (-B) * lam (-B) := by rw [h1, mul_comm, h2]
  rcases lt_trichotomy (lam B) (lam (-B)) with h | h | h
  · exact absurd h3 (ENNReal.mul_lt_mul h h).ne
  · exact h.symm
  · exact absurd h3 (ENNReal.mul_lt_mul h h).ne'

/-- [kallenberg2021], Lemma 1.30 (ii), equality of the two integrals: if `λ` is an s-finite
invariant measure on a commutative measurable group, then
`∫ f (s - t) g t λ(dt) = ∫ f t g (s - t) λ(dt)` for every `s` and for all functions `f, g ≥ 0`,
finite or not. -/
theorem lintegral_sub_mul_eq_lintegral_mul_sub {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    (lam : Measure G) [SFinite lam] [lam.IsAddLeftInvariant] (f g : G → ℝ≥0∞) (s : G) :
    (∫⁻ t, f (s - t) * g t ∂lam) = ∫⁻ t, f t * g (s - t) ∂lam := by
  have := isNegInvariant_of_isAddLeftInvariant lam
  rw [← lintegral_sub_left_eq_self _ s]
  simp

end MeasureTheory
