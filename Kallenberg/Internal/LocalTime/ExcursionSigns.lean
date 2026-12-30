/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.UnitLaw
public import Kallenberg.Internal.LocalTime.UnitPaths
public import Kallenberg.Internal.LocalTime.BrownianSymmetry
public import Kallenberg.Internal.LocalTime.PathScaling
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Symmetry and splitting by sign

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Reflection of unit excursion paths -/

/-- Reflection of paths is an involution. -/
private lemma reflect_involutive : Function.Involutive CadlagPath.reflect := by
  intro u
  ext t
  simp [CadlagPath.reflect]

/-- Reflection as a measurable equivalence. -/
private noncomputable def reflectEquiv : CadlagPath ℝ ≃ᵐ CadlagPath ℝ :=
  MeasurableEquiv.ofInvolutive CadlagPath.reflect reflect_involutive measurable_reflect

/-- The measurable equivalence of reflection agrees with `CadlagPath.reflect`. -/
private lemma reflectEquiv_coe : (reflectEquiv : CadlagPath ℝ → CadlagPath ℝ) = CadlagPath.reflect := rfl

/-- The measurable equivalence of reflection is reflection. -/
private lemma reflectEquiv_apply (u : CadlagPath ℝ) : reflectEquiv u = u.reflect := rfl

/-- Reflection preserves the value zero at a time. -/
private lemma timesAt_reflect (u : CadlagPath ℝ) (t : ℝ≥0) :
    (u.reflect).1 t = 0 ↔ u.1 t = 0 := by
  simp [CadlagPath.reflect]

/-- Reflection preserves the excursion length from zero. -/
private lemma excursionLength_reflect (u : CadlagPath ℝ) :
    (u.reflect).excursionLength 0 = u.excursionLength 0 := by
  unfold CadlagPath.excursionLength
  have htimes : (u.reflect).timesAt 0 = u.timesAt 0 := by
    ext t
    exact timesAt_reflect u t
  rw [htimes]

/-- Reflection preserves the unit excursion paths. -/
private lemma mem_excursionPathsOfLength_reflect_iff (u : CadlagPath ℝ) :
    u.reflect ∈ excursionPathsOfLength 0 1 ↔ u ∈ excursionPathsOfLength 0 1 := by
  change (u.reflect ∈ excursionPaths 0 ∧ (u.reflect).excursionLength 0 = 1) ↔
    (u ∈ excursionPaths 0 ∧ u.excursionLength 0 = 1)
  rw [excursionLength_reflect]
  have hmem : u.reflect ∈ excursionPaths 0 ↔ u ∈ excursionPaths 0 := by
    change (0 < (u.reflect).excursionLength 0 ∧
        ∀ t : ℝ≥0, (u.reflect).excursionLength 0 ≤ (t : ℝ≥0∞) → (u.reflect).1 t = 0) ↔
      (0 < u.excursionLength 0 ∧
        ∀ t : ℝ≥0, u.excursionLength 0 ≤ (t : ℝ≥0∞) → u.1 t = 0)
    rw [excursionLength_reflect]
    constructor
    · rintro ⟨hpos, htail⟩
      refine ⟨hpos, fun t ht ↦ ?_⟩
      have h := htail t ht
      exact (timesAt_reflect u t).1 (by simpa [CadlagPath.timesAt] using h)
    · rintro ⟨hpos, htail⟩
      refine ⟨hpos, fun t ht ↦ ?_⟩
      have h := htail t ht
      exact (timesAt_reflect u t).2 (by simpa [CadlagPath.timesAt] using h)
  rw [hmem]

/-! ### Reflection commutes with scaling and the scale mixture -/

/-- Reflection commutes with Brownian scaling. -/
private lemma brownianScale_reflect (u : CadlagPath ℝ) (r : ℝ≥0) :
    (u.brownianScale r).reflect = (u.reflect).brownianScale r := by
  ext t
  simp only [CadlagPath.reflect, CadlagPath.brownianScale, mul_neg]

/-- Brownian scaling is measurable for a fixed scale. -/
private lemma measurable_brownianScale_fixed (r : ℝ≥0) :
    Measurable (CadlagPath.brownianScale r : CadlagPath ℝ → CadlagPath ℝ) :=
  measurable_scale.comp (measurable_const.prodMk measurable_id)

/-- Reflection commutes with the Brownian scale mixture. -/
private lemma brownianScaleMixture_map_reflect {ρ : Measure (CadlagPath ℝ)} [SFinite ρ] :
    brownianScaleMixture (ρ.map CadlagPath.reflect) =
      (brownianScaleMixture ρ).map CadlagPath.reflect := by
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet (CadlagPath.reflect ⁻¹' A) := measurable_reflect hA
  rw [brownianScaleMixture_apply (ρ.map CadlagPath.reflect) hA]
  rw [Measure.map_apply measurable_reflect hA]
  rw [brownianScaleMixture_apply ρ hA']
  congr 1
  apply lintegral_congr
  intro r
  rw [Measure.map_apply measurable_reflect (measurable_brownianScale_fixed r hA)]
  have hpre : CadlagPath.reflect ⁻¹' (CadlagPath.brownianScale r ⁻¹' A) =
      CadlagPath.brownianScale r ⁻¹' (CadlagPath.reflect ⁻¹' A) := by
    ext u
    simp only [Set.mem_preimage]
    rw [brownianScale_reflect]
  rw [hpre]

/-- The reflected image of a unit Brownian excursion law is a unit Brownian excursion law. -/
private lemma reflect_isUnitBrownianExcursionLaw {ρ : Measure (CadlagPath ℝ)}
    (hρ : IsUnitBrownianExcursionLaw ρ) :
    IsUnitBrownianExcursionLaw (ρ.map CadlagPath.reflect) := by
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hR : (reflectEquiv : CadlagPath ℝ → CadlagPath ℝ) = CadlagPath.reflect := reflectEquiv_coe
  have hprob : IsProbabilityMeasure (ρ.map CadlagPath.reflect) := by
    constructor
    rw [← hR, reflectEquiv.map_apply, Set.preimage_univ, measure_univ]
  have hunit : (ρ.map CadlagPath.reflect) (excursionPathsOfLength 0 1)ᶜ = 0 := by
    rw [← hR, reflectEquiv.map_apply]
    have hpreS : reflectEquiv ⁻¹' excursionPathsOfLength 0 1 = excursionPathsOfLength 0 1 := by
      ext u
      rw [Set.mem_preimage, reflectEquiv_apply]
      exact mem_excursionPathsOfLength_reflect_iff u
    have hpre : reflectEquiv ⁻¹' (excursionPathsOfLength 0 1)ᶜ =
        (excursionPathsOfLength 0 1)ᶜ := by
      rw [Set.preimage_compl, hpreS]
    rw [hpre]
    exact hρ.measure_compl
  have hlaw : IsBrownianExcursionLaw (brownianScaleMixture (ρ.map CadlagPath.reflect)) := by
    rw [brownianScaleMixture_map_reflect]
    rw [BrownianSymmetry.reflect_eq hρ.isBrownianExcursionLaw]
    exact hρ.isBrownianExcursionLaw
  exact ⟨hprob, hunit, hlaw⟩

/-! ### Sign dichotomy of unit excursion paths -/

/-- A unit excursion path with continuous coordinates has a constant strict sign on `(0, 1)`. -/
private lemma sign_constant_inside_of_unit {u : CadlagPath ℝ} (hcont : Continuous u.1)
    (hunit : u ∈ excursionPathsOfLength 0 1) :
    (∀ t : ℝ≥0, 0 < t → t < 1 → 0 < u.1 t) ∨
      (∀ t : ℝ≥0, 0 < t → t < 1 → u.1 t < 0) := by
  have hlen : u.excursionLength 0 = 1 := hunit.2
  have hne : ∀ t : ℝ≥0, 0 < t → t < 1 → u.1 t ≠ 0 :=
    fun t ht0 ht1 ↦ UnitPaths.interior_nonzero hlen ht0 ht1
  by_cases hpos : ∃ t : ℝ≥0, 0 < t ∧ t < 1 ∧ 0 < u.1 t
  · obtain ⟨t0, ht00, ht01, ht0pos⟩ := hpos
    refine Or.inl fun t ht0 ht1 ↦ ?_
    by_contra hnot
    have hneg : u.1 t < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hne t ht0 ht1)
    rcases lt_trichotomy t0 t with hlt | heq | hgt
    · have hcontOn : ContinuousOn u.1 (Set.Icc t0 t) := hcont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo (u.1 t) (u.1 t0) := ⟨hneg, ht0pos⟩
      obtain ⟨c, hc, hc0⟩ := (intermediate_value_Ioo' (le_of_lt hlt) hcontOn) hmem
      exact hne c (lt_trans ht00 hc.1) (lt_trans hc.2 ht1) hc0
    · subst heq
      linarith
    · have hcontOn : ContinuousOn u.1 (Set.Icc t t0) := hcont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo (u.1 t) (u.1 t0) := ⟨hneg, ht0pos⟩
      obtain ⟨c, hc, hc0⟩ := (intermediate_value_Ioo (le_of_lt hgt) hcontOn) hmem
      exact hne c (lt_trans ht0 hc.1) (lt_trans hc.2 ht01) hc0
  · refine Or.inr fun t ht0 ht1 ↦ lt_of_le_of_ne ?_ (hne t ht0 ht1)
    by_contra hnot
    exact hpos ⟨t, ht0, ht1, not_le.mp hnot⟩

/-- A continuous unit excursion path starting at zero is either nonnegative or nonpositive. -/
private lemma nonneg_or_nonpos_of_unit {u : CadlagPath ℝ} (hcont : Continuous u.1)
    (hzero : u.1 0 = 0) (hunit : u ∈ excursionPathsOfLength 0 1) :
    (∀ t : ℝ≥0, 0 ≤ u.1 t) ∨ (∀ t : ℝ≥0, u.1 t ≤ 0) := by
  have hlen : u.excursionLength 0 = 1 := hunit.2
  have htail : ∀ t : ℝ≥0, u.excursionLength 0 ≤ (t : ℝ≥0∞) → u.1 t = 0 := hunit.1.2
  rcases sign_constant_inside_of_unit hcont hunit with hsign | hsign
  · refine Or.inl fun t ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0
      exact le_of_eq hzero.symm
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      by_cases ht1 : t < 1
      · exact le_of_lt (hsign t htpos ht1)
      · have hge : 1 ≤ t := le_of_not_gt ht1
        exact le_of_eq (htail t (by rw [hlen]; exact_mod_cast hge)).symm
  · refine Or.inr fun t ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0
      exact le_of_eq hzero
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      by_cases ht1 : t < 1
      · exact le_of_lt (hsign t htpos ht1)
      · have hge : 1 ≤ t := le_of_not_gt ht1
        exact le_of_eq (htail t (by rw [hlen]; exact_mod_cast hge))

/-- A path that is both nonnegative and nonpositive is zero, so it cannot be a unit excursion path.
-/
private lemma measure_inter_nonneg_nonpos_eq_zero {ρ : Measure (CadlagPath ℝ)}
    (hρ : IsUnitBrownianExcursionLaw ρ) :
    ρ ({u : CadlagPath ℝ | ∀ t : ℝ≥0, 0 ≤ u.1 t} ∩
      {u : CadlagPath ℝ | ∀ t : ℝ≥0, u.1 t ≤ 0}) = 0 := by
  refine measure_mono_null (t := (excursionPathsOfLength 0 1)ᶜ) ?_ hρ.measure_compl
  intro u hu
  rw [Set.mem_compl_iff, excursionPathsOfLength, Set.mem_ofPred_eq]
  rintro ⟨-, hlen⟩
  have hzero : ∀ t : ℝ≥0, u.1 t = 0 := fun t ↦ le_antisymm (hu.2 t) (hu.1 t)
  have hmem : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∈
      (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | 0 < t ∧ t ∈ u.timesAt 0} :=
    ⟨1 / 2, ⟨by norm_num, by simpa [CadlagPath.timesAt] using hzero (1 / 2)⟩, rfl⟩
  have hle : u.excursionLength 0 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := sInf_le hmem
  rw [hlen] at hle
  norm_num at hle

/-- From `2 * x = 1` in `ℝ≥0∞`, deduce `x = 1/2`. -/
private lemma eq_half_of_two_mul {x : ℝ≥0∞} (h : (2 : ℝ≥0∞) * x = 1) : x = 1 / 2 := by
  rw [one_div]
  have h' : x * 2 = 1 := by rw [mul_comm]; exact h
  exact ENNReal.eq_inv_of_mul_eq_one_left h'

/-! ### The target -/

/-- [kallenberg2021], after Theorem 29.15: an excursion of length one is almost surely positive or
negative, with probability `1/2` each, and `ν̂ = (ν̂₊ + ν̂₋) / 2`. By symmetry, `ν̂₋` is the image
of `ν̂₊` by `u ↦ -u`. -/
theorem eq_half_smul_positiveExcursionPart_add_negativeExcursionPart {ρ : Measure (CadlagPath ℝ)} (hρ : IsUnitBrownianExcursionLaw ρ) :
    ρ {u | ∀ t, 0 ≤ u.1 t} = 1 / 2 ∧ ρ {u | ∀ t, u.1 t ≤ 0} = 1 / 2 ∧
      ρ = (1 / 2 : ℝ≥0∞) • (positiveExcursionPart ρ + negativeExcursionPart ρ) ∧
      negativeExcursionPart ρ = (positiveExcursionPart ρ).map CadlagPath.reflect := by
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hR : (reflectEquiv : CadlagPath ℝ → CadlagPath ℝ) = CadlagPath.reflect := reflectEquiv_coe
  let P : Set (CadlagPath ℝ) := {u | ∀ t : ℝ≥0, 0 ≤ u.1 t}
  let N : Set (CadlagPath ℝ) := {u | ∀ t : ℝ≥0, u.1 t ≤ 0}
  have hP_meas : MeasurableSet P := UnitPaths.measurableSet_nonneg
  have hN_meas : MeasurableSet N := UnitPaths.measurableSet_nonpos
  have hRpreP : reflectEquiv ⁻¹' N = P := by
    ext u
    simp only [Set.mem_preimage, P, N, Set.mem_ofPred_eq, reflectEquiv_apply, CadlagPath.reflect]
    exact forall_congr' fun t ↦ by constructor <;> intro h <;> linarith [h]
  have hRpreN : reflectEquiv ⁻¹' P = N := by
    ext u
    simp only [Set.mem_preimage, P, N, Set.mem_ofPred_eq, reflectEquiv_apply, CadlagPath.reflect]
    exact forall_congr' fun t ↦ by constructor <;> intro h <;> linarith [h]
  have hmap_eq : ρ.map reflectEquiv = ρ := by
    obtain ⟨ρ₀, -, huniq⟩ := existsUnique_isUnitBrownianExcursionLaw
    have hunitR : IsUnitBrownianExcursionLaw (ρ.map reflectEquiv) := by
      rw [hR]
      exact reflect_isUnitBrownianExcursionLaw hρ
    rw [huniq (ρ.map reflectEquiv) hunitR, huniq ρ hρ]
  have hreflect_inv : ∀ A : Set (CadlagPath ℝ), ρ (reflectEquiv ⁻¹' A) = ρ A := by
    intro A
    rw [← reflectEquiv.map_apply, hmap_eq]
  have hcover_ae : ∀ᵐ u ∂ρ, u ∈ P ∪ N := by
    filter_upwards [UnitPaths.unit_continuous hρ, UnitPaths.unit_event hρ] with u hcont hunit
    exact nonneg_or_nonpos_of_unit hcont.1 hcont.2 hunit
  have hcompl : ρ (P ∪ N)ᶜ = 0 := by
    have h := ae_iff.1 hcover_ae
    convert h using 2
  have hunion : ρ (P ∪ N) = 1 := by
    have h := measure_add_measure_compl (μ := ρ) (hP_meas.union hN_meas)
    rw [hcompl, add_zero, measure_univ] at h
    exact h
  have hPN_null : ρ (P ∩ N) = 0 :=
    measure_inter_nonneg_nonpos_eq_zero hρ
  have hsplit : ρ P + ρ N = 1 := by
    have h := measure_union_add_inter (μ := ρ) P hN_meas
    rw [hunion, hPN_null, add_zero] at h
    exact h.symm
  have hmasse : ρ P = ρ N := by
    calc ρ P = ρ (reflectEquiv ⁻¹' N) := by rw [hRpreP]
      _ = ρ N := hreflect_inv N
  have hsum : ρ P + ρ P = 1 :=
    (congrArg (fun y ↦ ρ P + y) hmasse).trans hsplit
  have hρP : ρ P = 1 / 2 := by
    apply eq_half_of_two_mul
    rw [two_mul, hsum]
  have hρN : ρ N = 1 / 2 := hmasse.symm.trans hρP
  have hinvhalf : (1 / 2 : ℝ≥0∞)⁻¹ = 2 := by
    rw [one_div, inv_inv]
  have hmulhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  have hhalf_sum : ρ = (1 / 2 : ℝ≥0∞) • (positiveExcursionPart ρ + negativeExcursionPart ρ) := by
    apply Measure.ext
    intro A hA
    have hPcond : positiveExcursionPart ρ A = 2 * ρ (P ∩ A) := by
      unfold positiveExcursionPart
      rw [cond_apply hP_meas ρ A, hρP, hinvhalf]
    have hNcond : negativeExcursionPart ρ A = 2 * ρ (N ∩ A) := by
      unfold negativeExcursionPart
      rw [cond_apply hN_meas ρ A, hρN, hinvhalf]
    rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, hPcond, hNcond]
    have hsplitA : ρ (P ∩ A) + ρ (N ∩ A) = ρ A := by
      have h := measure_union_add_inter (μ := ρ) (P ∩ A) (hN_meas.inter hA)
      have hu : (P ∩ A) ∪ (N ∩ A) = (P ∪ N) ∩ A := by
        ext u
        simp only [Set.mem_union, Set.mem_inter_iff]
        tauto
      have hi : (P ∩ A) ∩ (N ∩ A) = (P ∩ N) ∩ A := by
        ext u
        simp only [Set.mem_inter_iff]
        tauto
      have hnullA : ρ ((P ∩ N) ∩ A) = 0 :=
        measure_mono_null Set.inter_subset_left hPN_null
      rw [hu, hi, hnullA, add_zero] at h
      have hcoverA : ρ ((P ∪ N) ∩ A) = ρ A := by
        refine le_antisymm (measure_mono Set.inter_subset_right) ?_
        calc ρ A ≤ ρ (((P ∪ N) ∩ A) ∪ (P ∪ N)ᶜ) :=
              measure_mono (by
                intro u hu
                by_cases hmem : u ∈ P ∪ N
                · exact Or.inl ⟨hmem, hu⟩
                · exact Or.inr hmem)
          _ ≤ ρ ((P ∪ N) ∩ A) + ρ ((P ∪ N)ᶜ) := measure_union_le _ _
          _ = ρ ((P ∪ N) ∩ A) := by rw [hcompl, add_zero]
      rw [← hcoverA]
      exact h.symm
    rw [mul_add, ← mul_assoc, ← mul_assoc, hmulhalf, one_mul, one_mul, hsplitA]
  have hcond_reflect : negativeExcursionPart ρ =
      (positiveExcursionPart ρ).map CadlagPath.reflect := by
    apply Measure.ext
    intro A hA
    have hPcond : positiveExcursionPart ρ (reflectEquiv ⁻¹' A) = 2 * ρ (P ∩ reflectEquiv ⁻¹' A) := by
      unfold positiveExcursionPart
      rw [cond_apply hP_meas ρ (reflectEquiv ⁻¹' A), hρP, hinvhalf]
    have hNcond : negativeExcursionPart ρ A = 2 * ρ (N ∩ A) := by
      unfold negativeExcursionPart
      rw [cond_apply hN_meas ρ A, hρN, hinvhalf]
    have hRmap : ((positiveExcursionPart ρ).map CadlagPath.reflect) A =
        positiveExcursionPart ρ (reflectEquiv ⁻¹' A) := by
      rw [← hR]
      exact reflectEquiv.map_apply (μ := positiveExcursionPart ρ) A
    rw [hNcond, hRmap, hPcond]
    have hpre : reflectEquiv ⁻¹' (N ∩ A) = P ∩ reflectEquiv ⁻¹' A := by
      rw [Set.preimage_inter, hRpreP]
    have hEq : ρ (N ∩ A) = ρ (P ∩ reflectEquiv ⁻¹' A) := by
      rw [← hreflect_inv (N ∩ A), hpre]
    rw [hEq]
  refine ⟨?_, ?_, hhalf_sum, hcond_reflect⟩
  · simpa [P] using hρP
  · simpa [N] using hρN

end Kallenberg.Internal.LocalTime
