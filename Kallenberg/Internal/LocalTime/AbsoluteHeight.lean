/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.PositiveHeight
public import Kallenberg.Internal.LocalTime.BrownianSymmetry
public import Kallenberg.Internal.LocalTime.BrownianSupport
import all Kallenberg.Internal.LocalTime.PositiveHeight

/-! # Auxiliary results: Two disjoint height tails

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- A continuous excursion path starting at `0` cannot cross both `h` and `-h`: between an
exceedance of `h` and an exceedance of `-h` there is a positive zero, while both exceedances occur
strictly before the lifetime of the excursion. -/
private lemma not_mem_heightSet_inter_reflect {h : ℝ≥0} {u : CadlagPath ℝ}
    (hcont : Continuous u.1) (hu0 : u.1 0 = 0) (hexc : u ∈ excursionPaths 0) :
    u ∉ heightSet h ∩ CadlagPath.reflect ⁻¹' heightSet h := by
  rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
  change (h : ℝ) < -u.1 s at hs
  have ht_ne : u.1 t ≠ 0 := by
    intro h0
    rw [h0] at ht
    exact (not_lt_of_ge (NNReal.coe_nonneg h)) ht
  have ht_lt_l : (t : ℝ≥0∞) < u.excursionLength 0 := by
    by_contra hnot
    exact ht_ne (hexc.2 t (le_of_not_gt hnot))
  have hs_ne : u.1 s ≠ 0 := by
    intro h0
    rw [h0] at hs
    linarith [NNReal.coe_nonneg h]
  have hs_lt_l : (s : ℝ≥0∞) < u.excursionLength 0 := by
    by_contra hnot
    exact hs_ne (hexc.2 s (le_of_not_gt hnot))
  have ht_pos : 0 < t := by
    rcases eq_or_ne t 0 with rfl | hne
    · rw [hu0] at ht
      linarith [NNReal.coe_nonneg h]
    · exact lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm hne)
  have hs_pos : 0 < s := by
    rcases eq_or_ne s 0 with rfl | hne
    · rw [hu0] at hs
      linarith [NNReal.coe_nonneg h]
    · exact lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ s) (Ne.symm hne)
  have ht_val : 0 < u.1 t := lt_of_le_of_lt (NNReal.coe_nonneg h) ht
  have hs_val : u.1 s < 0 := by
    linarith [hs, NNReal.coe_nonneg h]
  have hzero_mem : ∀ r : ℝ≥0, 0 < r → u.1 r = 0 →
      u.excursionLength 0 ≤ (r : ℝ≥0∞) := by
    intro r hr0 hr
    rw [CadlagPath.excursionLength]
    unfold gapEnd
    exact sInf_le ⟨r, ⟨hr0, by simpa [CadlagPath.timesAt] using hr⟩, rfl⟩
  have hcontra : ∀ a b : ℝ≥0, 0 < a → 0 < b →
      (a : ℝ≥0∞) < u.excursionLength 0 → (b : ℝ≥0∞) < u.excursionLength 0 →
      u.1 a > 0 → u.1 b < 0 → False := by
    intro a b ha hb hal hbl hapos hbneg
    rcases lt_or_gt_of_ne (show a ≠ b from fun hab => by
      have h := congrArg (fun x : ℝ≥0 => u.1 x) hab
      linarith) with hab | hba
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hab.le hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (u.1 b) (u.1 a) from ⟨hbneg, hapos⟩)
      have hrpos : 0 < r := ha.trans hr.1
      have hle := hzero_mem r hrpos hr0
      have hlt : (r : ℝ≥0∞) < u.excursionLength 0 :=
        lt_trans (ENNReal.coe_lt_coe.2 hr.2) hbl
      exact not_lt_of_ge hle hlt
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hba.le hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (u.1 b) (u.1 a) from ⟨hbneg, hapos⟩)
      have hrpos : 0 < r := hb.trans hr.1
      have hle := hzero_mem r hrpos hr0
      have hlt : (r : ℝ≥0∞) < u.excursionLength 0 :=
        lt_trans (ENNReal.coe_lt_coe.2 hr.2) hal
      exact not_lt_of_ge hle hlt
  exact hcontra t s ht_pos hs_pos ht_lt_l hs_lt_l ht_val hs_val

/-- Check of the constant in Lemma 29.16: under the normalized excursion law `ν` of Brownian motion,
the set of the excursions `u` with `sup_t |u_t| > h` has the measure `h⁻¹`, for every `h > 0`. -/
theorem measure_exists_lt_abs_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)}
    (hν : IsBrownianExcursionLaw ν) {h : ℝ≥0} (hh : 0 < h) :
    ν {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < |u.1 t|} = (h : ℝ≥0∞)⁻¹ := by
  classical
  let A : Set (CadlagPath ℝ) := heightSet h ∪ CadlagPath.reflect ⁻¹' heightSet h
  have hA_eq : {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < |u.1 t|} = excursionPaths 0 ∩ A := by
    ext u
    constructor
    · rintro ⟨hexc, t, ht⟩
      refine ⟨hexc, ?_⟩
      by_cases hneg : u.1 t < 0
      · refine Or.inr ⟨t, ?_⟩
        change (h : ℝ) < -(u.1 t)
        rw [abs_of_neg hneg] at ht
        linarith
      · refine Or.inl ⟨t, ?_⟩
        rw [abs_of_nonneg (le_of_not_gt hneg)] at ht
        exact ht
    · rintro ⟨hexc, hmem⟩
      refine ⟨hexc, ?_⟩
      change (∃ t : ℝ≥0, (h : ℝ) < u.1 t) ∨
        (∃ t : ℝ≥0, (h : ℝ) < (CadlagPath.reflect u).1 t) at hmem
      rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨t, ?_⟩
        rw [abs_of_pos (lt_trans (NNReal.coe_pos.2 hh) ht)]
        exact ht
      · change (h : ℝ) < -(u.1 t) at ht
        refine ⟨t, ?_⟩
        have hneg : u.1 t < 0 := by linarith [NNReal.coe_pos.2 hh]
        rw [abs_of_neg hneg]
        exact ht
  have hexc_null : ν (excursionPaths 0)ᶜ = 0 := support_excursion hν
  have hae : ∀ᵐ u ∂ν, Continuous u.1 ∧ u.1 0 = 0 := ae_continuous_of_isBrownianExcursionLaw hν
  have hae' : ν {u : CadlagPath ℝ | ¬ (Continuous u.1 ∧ u.1 0 = 0)} = 0 := ae_iff.1 hae
  have hinter_zero : ν (heightSet h ∩ CadlagPath.reflect ⁻¹' heightSet h) = 0 := by
    refine measure_mono_null (t := (excursionPaths 0)ᶜ ∪
      {u : CadlagPath ℝ | ¬ (Continuous u.1 ∧ u.1 0 = 0)}) ?_ ?_
    · intro u hu
      by_cases hexc : u ∈ excursionPaths 0
      · by_cases hcont : Continuous u.1 ∧ u.1 0 = 0
        · exact absurd hu (not_mem_heightSet_inter_reflect hcont.1 hcont.2 hexc)
        · exact Or.inr hcont
      · exact Or.inl hexc
    · have hle : ν ((excursionPaths 0)ᶜ ∪
          {u : CadlagPath ℝ | ¬ (Continuous u.1 ∧ u.1 0 = 0)}) ≤ 0 := by
        calc ν ((excursionPaths 0)ᶜ ∪ {u : CadlagPath ℝ | ¬ (Continuous u.1 ∧ u.1 0 = 0)})
              ≤ ν (excursionPaths 0)ᶜ + ν {u : CadlagPath ℝ | ¬ (Continuous u.1 ∧ u.1 0 = 0)} :=
                measure_union_le _ _
            _ = 0 := by rw [hexc_null, hae', add_zero]
      exact le_antisymm hle bot_le
  have hP : ν (heightSet h) = (2 * h : ℝ≥0∞)⁻¹ := by
    have htarget := measure_exists_lt_of_isBrownianExcursionLaw hν hh
    have hset : {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < u.1 t} =
        excursionPaths 0 ∩ heightSet h := by
      ext u
      constructor
      · rintro ⟨h1, t, h2⟩
        exact ⟨h1, t, h2⟩
      · rintro ⟨h1, t, h2⟩
        exact ⟨h1, t, h2⟩
    rw [hset, measure_inter_excursionPaths hν (heightSet h)] at htarget
    exact htarget
  have hR : ν (CadlagPath.reflect ⁻¹' heightSet h) = (2 * h : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply measurable_reflect (measurableSet_heightSet h)]
    rw [BrownianSymmetry.reflect_eq hν]
    exact hP
  have hA : ν A = (2 * h : ℝ≥0∞)⁻¹ + (2 * h : ℝ≥0∞)⁻¹ := by
    change ν (heightSet h ∪ CadlagPath.reflect ⁻¹' heightSet h) = _
    have h := measure_union_add_inter (μ := ν) (heightSet h)
      (measurable_reflect (measurableSet_heightSet h) :
        MeasurableSet (CadlagPath.reflect ⁻¹' heightSet h))
    rw [hinter_zero, add_zero] at h
    rw [h, hP, hR]
  have hsum : (2 * h : ℝ≥0∞)⁻¹ + (2 * h : ℝ≥0∞)⁻¹ = (h : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  rw [hA_eq, measure_inter_excursionPaths hν A, hA, hsum]

end Kallenberg.Internal.LocalTime
