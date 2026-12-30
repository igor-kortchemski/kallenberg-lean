/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.Measure.AsymptoticInvariance

/-! # Translations of measures, and the unit cube

Shared lemmas of the proofs of Chapter 31 for stationary random measures:

* the translations keep the bounded sets, the boundedly finite measures and the simple point
  measures;
* for a boundedly finite measure on `ℝ`, the infinite mass of a half-line does not depend on its end
  point;
* the unit cube `[0, 1)^d` is bounded, with volume `1`;
* the set of nonzero measures is measurable. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

/-! ### Translations of bounded sets and of measures -/

section Translations

/-- The translations of a normed group map bounded sets to bounded sets. -/
theorem isBounded_image_add_left {E : Type*} [NormedAddCommGroup E] (a : E) {B : Set E} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded ((a + ·) '' B) :=
  (isometry_add_left a).lipschitzWith.isBounded_image hB

/-- In a normed group, the preimage of a bounded set under a translation is bounded. -/
theorem isBounded_preimage_add_left {E : Type*} [NormedAddCommGroup E] (a : E) {B : Set E} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded ((a + ·) ⁻¹' B) := by
  simpa only [Set.image_add_left, neg_neg] using isBounded_image_add_left (-a) hB

/-- If the translations of a group keep the bounded sets, then they keep the boundedly finite
measures. In a normed group the hypothesis always holds, see `isBoundedlyFinite_map_add_left`. -/
theorem isBoundedlyFinite_map_add_left_of_isBounded_image {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    [Bornology E] [LocalizedSpace E] {μ : Measure E} (hμ : μ.IsBoundedlyFinite)
    (hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B)) (a : E) :
    (μ.map (a + ·)).IsBoundedlyFinite := by
  refine Measure.isBoundedlyFinite_iff_measurable.2 fun B hB hBb ↦ ?_
  rw [Measure.map_apply (measurable_const_add a) hB]
  have h := hborn (-a) hBb
  rw [Set.image_add_left, neg_neg] at h
  exact hμ.measure_lt_top_of_isBounded h

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}

/-- A translation of a boundedly finite measure on a normed group is boundedly finite. -/
theorem isBoundedlyFinite_map_add_left [LocalizedSpace E] (hμ : μ.IsBoundedlyFinite) (a : E) :
    (μ.map (a + ·)).IsBoundedlyFinite :=
  isBoundedlyFinite_map_add_left_of_isBounded_image hμ (fun a _ hB ↦ isBounded_image_add_left a hB) a

/-- A translation of a point measure on a normed group is a point measure. -/
theorem isPointMeasure_map_add_left (hμ : μ.IsPointMeasure) (a : E) : (μ.map (a + ·)).IsPointMeasure := by
  intro B hB hBb
  rw [Measure.map_apply (measurable_const_add a) hB]
  exact hμ _ (measurable_const_add a hB) (isBounded_preimage_add_left a hBb)

/-- A translation of a simple point measure on a normed group is a simple point measure. -/
theorem isSimplePointMeasure_map_add_left [MeasurableSingletonClass E] (hμ : μ.IsSimplePointMeasure) (a : E) :
    (μ.map (a + ·)).IsSimplePointMeasure := by
  refine ⟨isPointMeasure_map_add_left hμ.1 a, fun s ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_add a) (measurableSet_singleton s), Set.preimage_add_left_singleton]
  exact hμ.2 _

end Translations

/-! ### Half-lines of infinite mass -/

section HalfLines

variable {μ : Measure ℝ}

/-- If a boundedly finite measure on `ℝ` has infinite mass on a half-line `[a, ∞)`, then it has
infinite mass on every half-line `(b, ∞)`. -/
theorem measure_Ioi_eq_top_of_measure_Ici_eq_top (hμ : μ.IsBoundedlyFinite) {a : ℝ} (h : μ (Set.Ici a) = ∞) (b : ℝ) :
    μ (Set.Ioi b) = ∞ := by
  have hsub : Set.Ici a ⊆ Set.Icc a b ∪ Set.Ioi b := fun x hx ↦ (le_or_gt x b).imp (fun hxb ↦ ⟨hx, hxb⟩) id
  have hle := (measure_mono hsub).trans (measure_union_le (μ := μ) _ _)
  rw [h, top_le_iff, ENNReal.add_eq_top] at hle
  exact hle.resolve_left (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Icc a b)).ne

/-- If a boundedly finite measure on `ℝ` has infinite mass on a half-line `(-∞, a]`, then it has
infinite mass on every half-line `(-∞, b]`. -/
theorem measure_Iic_eq_top_of_measure_Iic_eq_top (hμ : μ.IsBoundedlyFinite) {a : ℝ} (h : μ (Set.Iic a) = ∞) (b : ℝ) :
    μ (Set.Iic b) = ∞ := by
  have hsub : Set.Iic a ⊆ Set.Icc b a ∪ Set.Iic b := fun x hx ↦ (le_total b x).imp (fun hxb ↦ ⟨hxb, hx⟩) id
  have hle := (measure_mono hsub).trans (measure_union_le (μ := μ) _ _)
  rw [h, top_le_iff, ENNReal.add_eq_top] at hle
  exact hle.resolve_left (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Icc b a)).ne

/-- The translations of a boundedly finite measure on `ℝ` keep the infinite mass of `(0, ∞)`. -/
theorem measure_Ioi_map_add_eq_top (hμ : μ.IsBoundedlyFinite) (r : ℝ) (h : μ (Set.Ioi 0) = ∞) :
    (μ.map (r + ·)) (Set.Ioi 0) = ∞ := by
  rw [Measure.map_apply (measurable_const_add r) measurableSet_Ioi, Set.preimage_const_add_Ioi]
  exact measure_Ioi_eq_top_of_measure_Ici_eq_top hμ (top_unique (h ▸ measure_mono Set.Ioi_subset_Ici_self)) _

/-- The translations of a boundedly finite measure on `ℝ` keep the infinite mass of `(-∞, 0]`. -/
theorem measure_Iic_map_add_eq_top (hμ : μ.IsBoundedlyFinite) (r : ℝ) (h : μ (Set.Iic 0) = ∞) :
    (μ.map (r + ·)) (Set.Iic 0) = ∞ := by
  rw [Measure.map_apply (measurable_const_add r) measurableSet_Iic, Set.preimage_const_add_Iic]
  exact measure_Iic_eq_top_of_measure_Iic_eq_top hμ h _

end HalfLines

/-! ### Stationary pairs and nonzero measures -/

/-- The first coordinate of a pair that is stationary under a group is stationary under the
translations. -/
theorem isTranslationStationary_of_isVAddStationaryPair {Ω E T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddGroup E]
    [MeasurableSpace E] [MeasurableSpace T] [AddAction E T] {ξ : Ω → Measure E} {η : Ω → T} (hst : IsVAddStationaryPair E ξ η P) :
    IsTranslationStationary ξ P :=
  fun r ↦ (hst r).comp measurable_fst

/-- The set of nonzero measures is measurable. -/
theorem measurableSet_measure_ne_zero {E : Type*} [MeasurableSpace E] : MeasurableSet {μ : Measure E | μ ≠ 0} := by
  have h : {μ : Measure E | μ ≠ 0} = (fun μ ↦ μ Set.univ) ⁻¹' {0}ᶜ := by
    ext μ
    simp
  rw [h]
  exact Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0).compl

/-! ### The unit cube -/

/-- The unit cube `[0, 1)^d` has volume `1`. -/
theorem volume_euclideanCube_one (d : ℕ) : volume (Kallenberg.euclideanCube (d := d) 1) = 1 := by
  have h := Kallenberg.Internal.Measure.volume_neg_euclideanCube (d := d) (h := 1) zero_le_one
  rw [Measure.measure_preimage_neg] at h
  exact h.trans (by simp)

/-- The unit cube `[0, 1)^d` is bounded. -/
theorem isBounded_euclideanCube_one (d : ℕ) : Bornology.IsBounded (Kallenberg.euclideanCube (d := d) 1) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).2 ⟨Real.sqrt d, fun x hx ↦ ?_⟩
  have hx' : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [(hx' i).1, (hx' i).2]
    _ = (d : ℝ) := by simp

end Kallenberg.Internal.PalmMeasures
