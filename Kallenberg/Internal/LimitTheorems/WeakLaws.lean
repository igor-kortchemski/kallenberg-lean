/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Layercake
public import Kallenberg.Internal.Process.HewittSavage
public import Kallenberg.LimitTheorems.Series
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.LimitTheorems.CharacteristicFunctions

/-! # Auxiliary results ([kallenberg2021], 6.17)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Attraction`. -/

@[expose] public section

set_option maxHeartbeats 800000

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems

/-- A finite-measure tail is antitone in its threshold. -/
lemma antitone_measureReal_abs_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) :
    Antitone (fun r : ℝ ↦ P.real {ω | r < |X ω|}) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ hab.trans_lt hω)

/-- The rescaled tail is uniformly bounded as soon as it tends to zero. -/
lemma exists_forall_scaled_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ^ p * P.real {ω | r < |X ω|} ≤ B := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds one_pos))
  let R := max 1 R₀
  refine ⟨max 2 (R ^ p), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro r hr
  by_cases hrR : R ≤ r
  · calc r ^ p * P.real {ω | r < |X ω|} ≤ 1 :=
        (hR₀ r ((le_max_right 1 R₀).trans hrR)).le
      _ ≤ max 2 (R ^ p) := le_trans (by norm_num) (le_max_left _ _)
  · have hrR' : r ≤ R := le_of_not_ge hrR
    calc r ^ p * P.real {ω | r < |X ω|} ≤ r ^ p * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (Real.rpow_nonneg hr.le _)
      _ = r ^ p := mul_one _
      _ ≤ R ^ p := Real.rpow_le_rpow hr.le hrR' hp.le
      _ ≤ max 2 (R ^ p) := le_max_right _ _

/-- The rescaled tail at `r * t` is dominated by a power of `t`. -/
lemma scaled_tail_mul_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p B r t : ℝ}
    (hp : 0 < p) (hB : 1 ≤ B)
    (hBtail : ∀ s : ℝ, 0 < s → s ^ p * P.real {ω | s < |X ω|} ≤ B)
    (hr : 0 < r) (ht : 0 < t) :
    r ^ p * P.real {ω | r * t < |X ω|} ≤ B * t ^ (-p) := by
  have _ := hp
  have _ := hB
  have hrt : 0 < r * t := mul_pos hr ht
  have hq := hBtail (r * t) hrt
  have he : (r * t) ^ p = r ^ p * t ^ p := Real.mul_rpow hr.le ht.le
  have ht0 : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have heq : r ^ p * P.real {ω | r * t < |X ω|} =
      t ^ (-p) * ((r * t) ^ p * P.real {ω | r * t < |X ω|}) := by
    rw [he, Real.rpow_neg ht.le]
    field_simp
  rw [heq]
  calc t ^ (-p) * ((r * t) ^ p * P.real {ω | r * t < |X ω|})
      ≤ t ^ (-p) * B := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg ht.le _)
    _ = B * t ^ (-p) := mul_comm _ _

/-- Pointwise convergence of the rescaled tail after multiplication by a positive scale. -/
lemma tendsto_scaled_tail_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p t : ℝ} (ht : 0 < t)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * t < |X ω|}) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℝ ↦ r * t) atTop atTop := by
    simpa only [Function.id_def, mul_comm] using tendsto_id.const_mul_atTop ht
  have hh := (htail.comp hs).const_mul (t ^ (-p))
  have hh0 : Tendsto (fun r : ℝ ↦ t ^ (-p) * ((r * t) ^ p * P.real {ω | r * t < |X ω|}))
      atTop (𝓝 0) := by simpa using hh
  apply hh0.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.mul_rpow hr.le ht.le, Real.rpow_neg ht.le]
  field_simp

/-- Bounded nonnegative functions have a finite-interval layer-cake formula with strict tails. -/
lemma integral_eq_integral_Ioc_meas_lt_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : Integrable f P) (hnonneg : 0 ≤ᵐ[P] f) (hbdd : f ≤ᵐ[P] fun _ ↦ M) :
    ∫ ω, f ω ∂P = ∫ t in Set.Ioc 0 M, P.real {ω | t < f ω} := by
  rw [hf.integral_eq_integral_meas_lt hnonneg]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Set.Ioc_subset_Ioi_self ?_]
  apply Eventually.of_forall (fun t ht ↦ ?_)
  have htM : M < t := by
    simp_all only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le]
  have obs : P {ω | M < f ω} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hbdd] with ω hω using not_lt.mpr hω
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact Or.inl <| measure_mono_null (fun ω hω ↦ htM.trans hω) obs

/-- Layer cake for the capped absolute value, after rescaling the tail interval. -/
lemma integral_min_abs_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, min (X ω ^ 2) (r ^ 2) ∂P =
      r ^ 2 * ∫ u in (0 : ℝ)..1, P.real {ω | r * Real.sqrt u < |X ω|} := by
  let f : Ω → ℝ := fun ω ↦ min (X ω ^ 2) (r ^ 2)
  have hfm : Measurable f := (hX.pow_const 2).min measurable_const
  have hf0 : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω ↦ le_min (sq_nonneg _) (sq_nonneg _)
  have hfb : f ≤ᵐ[P] fun _ ↦ r ^ 2 := Eventually.of_forall fun ω ↦ min_le_right _ _
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable (r ^ 2) (by
    filter_upwards [hf0, hfb] with ω h0 hb
    rwa [Real.norm_of_nonneg h0])
  have hlayer := integral_eq_integral_Ioc_meas_lt_of_bounded hfi hf0 hfb
  have hset : (fun t : ℝ ↦ P.real {ω | t < f ω}) = fun t : ℝ ↦
      P.real {ω | t < min (X ω ^ 2) (r ^ 2)} := rfl
  rw [hset] at hlayer
  have hsubst := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ ↦ P.real {ω | t < min (X ω ^ 2) (r ^ 2)}) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := r ^ 2)
  simp only [smul_eq_mul, mul_zero, mul_one] at hsubst
  rw [hlayer, ← intervalIntegral.integral_of_le (sq_nonneg r), ← hsubst]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  apply congrArg (fun s : Set Ω ↦ P.real s)
  ext ω
  have hsq : (r * Real.sqrt u) ^ 2 = r ^ 2 * u := by
    rw [mul_pow, Real.sq_sqrt hu.1.le]
  have hrs : 0 ≤ r * Real.sqrt u := mul_nonneg hr.le (Real.sqrt_nonneg _)
  simp only [Set.mem_ofPred_eq, lt_min_iff]
  rw [← sq_lt_sq₀ hrs (abs_nonneg _), hsq]
  constructor
  · exact fun h ↦ by simpa only [sq_abs] using h.1
  · intro h
    exact ⟨by simpa only [sq_abs] using h, (by simpa using mul_lt_mul_of_pos_left hu.2 (sq_pos_of_pos hr))⟩

/-- Layer cake for the capped first absolute moment, after rescaling the tail interval. -/
lemma integral_min_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, min |X ω| r ∂P = r * ∫ u in (0 : ℝ)..1, P.real {ω | r * u < |X ω|} := by
  let f : Ω → ℝ := fun ω ↦ min |X ω| r
  have habs : Measurable (fun ω ↦ |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have hfm : Measurable f := habs.min measurable_const
  have hf0 : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω ↦ le_min (abs_nonneg _) hr.le
  have hfb : f ≤ᵐ[P] fun _ ↦ r := Eventually.of_forall fun ω ↦ min_le_right _ _
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable r (by
    filter_upwards [hf0, hfb] with ω h0 hb
    rwa [Real.norm_of_nonneg h0])
  have hlayer := integral_eq_integral_Ioc_meas_lt_of_bounded hfi hf0 hfb
  rw [hlayer]
  change (∫ t in Set.Ioc 0 r, P.real {ω | t < min |X ω| r}) = _
  rw [← intervalIntegral.integral_of_le hr.le]
  have hsubst := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ ↦ P.real {ω | t < f ω}) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := r)
  simp only [smul_eq_mul, mul_zero, mul_one] at hsubst
  rw [← hsubst]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  apply congrArg (fun s : Set Ω ↦ P.real s)
  ext ω
  simp only [Set.mem_ofPred_eq, f, lt_min_iff]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, by simpa using mul_lt_mul_of_pos_left hu.2 hr⟩

/-- The unit-integral of the rescaled tail vanishes under the tail criterion for `p < 1`. -/
lemma tendsto_integral_scaled_tail_unit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1, r ^ p * P.real {ω | r * u < |X ω|})
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hBd⟩ := exists_forall_scaled_tail_le P X hp htail
  have hq : Measurable (fun s : ℝ ↦ P.real {ω | s < |X ω|}) :=
    (antitone_measureReal_abs_lt P X).measurable
  have hbound : IntervalIntegrable (fun u : ℝ ↦ B * u ^ (-p)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < -p by linarith)).const_mul B
  have hmeas : ∀ᶠ r : ℝ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|})
        (volume.restrict (Set.Ioc 0 1)) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (hq.comp (measurable_const.mul measurable_id)).const_mul _ |>.aestronglyMeasurable
  have hle : ∀ᶠ r : ℝ in atTop, ∀ᵐ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      ‖r ^ p * P.real {ω | r * u < |X ω|}‖ ≤ B * u ^ (-p) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact Eventually.of_forall fun u hu ↦ by
      calc
        ‖r ^ p * P.real {ω | r * u < |X ω|}‖ = r ^ p * P.real {ω | r * u < |X ω|} :=
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg)
        _ ≤ B * u ^ (-p) := scaled_tail_mul_le P X hp hB hBd hr hu.1
  have hlim : ∀ᵐ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|}) atTop (𝓝 0) :=
    Eventually.of_forall fun u hu ↦ tendsto_scaled_tail_mul P X hu.1 htail
  have hle' : ∀ᶠ r : ℝ in atTop, ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioc 0 1)),
      ‖r ^ p * P.real {ω | r * u < |X ω|}‖ ≤ B * u ^ (-p) := by
    filter_upwards [hle] with r hr
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem measurableSet_Ioc] with u hru hu
    exact hru hu
  have hlim' : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioc 0 1)),
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|}) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioc] with u hlimu hu
    exact hlimu hu
  have hbound' : IntegrableOn (fun u : ℝ ↦ B * u ^ (-p)) (Set.Ioc 0 1) := hbound.1
  have hresult := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc 0 1)) (l := atTop) (f := fun _ : ℝ ↦ (0 : ℝ))
    (F := fun r u : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|})
    (fun u : ℝ ↦ B * u ^ (-p)) hmeas hle' hbound' hlim'
  have hresult0 : Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioc 0 1,
      r ^ p * P.real {ω | r * u < |X ω|}) atTop (𝓝 0) := by
    simpa only [integral_zero] using hresult
  simpa only [← intervalIntegral.integral_of_le zero_le_one] using hresult0

/-- The square-root unit-integral of the rescaled tail vanishes for `p < 2`. -/
lemma tendsto_integral_scaled_tail_sqrt_unit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1, r ^ p * P.real {ω | r * Real.sqrt u < |X ω|})
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hBd⟩ := exists_forall_scaled_tail_le P X hp htail
  have hq : Measurable (fun s : ℝ ↦ P.real {ω | s < |X ω|}) :=
    (antitone_measureReal_abs_lt P X).measurable
  have hbound : IntervalIntegrable (fun u : ℝ ↦ B * u ^ (-p / 2)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < -p / 2 by linarith)).const_mul B
  have hmeas : ∀ᶠ r : ℝ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ r ^ p * P.real {ω | r * Real.sqrt u < |X ω|})
        (volume.restrict (Set.Ioc 0 1)) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (hq.comp (measurable_const.mul Real.continuous_sqrt.measurable)).const_mul _ |>.aestronglyMeasurable
  have hle : ∀ᶠ r : ℝ in atTop, ∀ᵐ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      ‖r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}‖ ≤ B * u ^ (-p / 2) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact Eventually.of_forall fun u hu ↦ by
      have he : (Real.sqrt u) ^ (-p) = u ^ (-p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.1.le]
        congr 1
        ring
      rw [← he]
      calc
        ‖r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}‖ =
            r ^ p * P.real {ω | r * Real.sqrt u < |X ω|} :=
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg)
        _ ≤ B * (Real.sqrt u) ^ (-p) :=
          scaled_tail_mul_le P X hp hB hBd hr (Real.sqrt_pos.2 hu.1)
  have hlim : ∀ᵐ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}) atTop (𝓝 0) :=
    Eventually.of_forall fun u hu ↦ tendsto_scaled_tail_mul P X (Real.sqrt_pos.2 hu.1) htail
  have hle' : ∀ᶠ r : ℝ in atTop, ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioc 0 1)),
      ‖r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}‖ ≤ B * u ^ (-p / 2) := by
    filter_upwards [hle] with r hr
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem measurableSet_Ioc] with u hru hu
    exact hru hu
  have hlim' : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioc 0 1)),
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioc] with u hlimu hu
    exact hlimu hu
  have hbound' : IntegrableOn (fun u : ℝ ↦ B * u ^ (-p / 2)) (Set.Ioc 0 1) := hbound.1
  have hresult := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc 0 1)) (l := atTop) (f := fun _ : ℝ ↦ (0 : ℝ))
    (F := fun r u : ℝ ↦ r ^ p * P.real {ω | r * Real.sqrt u < |X ω|})
    (fun u : ℝ ↦ B * u ^ (-p / 2)) hmeas hle' hbound' hlim'
  have hresult0 : Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioc 0 1,
      r ^ p * P.real {ω | r * Real.sqrt u < |X ω|}) atTop (𝓝 0) := by
    simpa only [integral_zero] using hresult
  simpa only [← intervalIntegral.integral_of_le zero_le_one] using hresult0

/-- The infinite-integral of the rescaled tail vanishes for `p > 1`. -/
lemma tendsto_integral_scaled_tail_Ioi {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioi 1, r ^ p * P.real {ω | r * u < |X ω|})
      atTop (𝓝 0) := by
  have hp : 0 < p := zero_lt_one.trans hp1
  obtain ⟨B, hB, hBd⟩ := exists_forall_scaled_tail_le P X hp htail
  have hq : Measurable (fun s : ℝ ↦ P.real {ω | s < |X ω|}) :=
    (antitone_measureReal_abs_lt P X).measurable
  have hbound : IntegrableOn (fun u : ℝ ↦ B * u ^ (-p)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show -p < -1 by linarith) zero_lt_one).const_mul B
  have hmeas : ∀ᶠ r : ℝ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|})
        (volume.restrict (Set.Ioi 1)) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (hq.comp (measurable_const.mul measurable_id)).const_mul _ |>.aestronglyMeasurable
  have hle : ∀ᶠ r : ℝ in atTop, ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioi 1)),
      ‖r ^ p * P.real {ω | r * u < |X ω|}‖ ≤ B * u ^ (-p) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    calc
      ‖r ^ p * P.real {ω | r * u < |X ω|}‖ = r ^ p * P.real {ω | r * u < |X ω|} :=
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg)
      _ ≤ B * u ^ (-p) := scaled_tail_mul_le P X hp hB hBd hr (zero_lt_one.trans hu)
  have hlim : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioi 1)),
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|}) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tendsto_scaled_tail_mul P X (zero_lt_one.trans hu) htail
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 1)) (l := atTop) (f := fun _ : ℝ ↦ (0 : ℝ))
    (F := fun r u : ℝ ↦ r ^ p * P.real {ω | r * u < |X ω|})
    (fun u : ℝ ↦ B * u ^ (-p)) hmeas hle hbound hlim

/-- The capped second moment, rescaled by `r ^ (p - 2)`, tends to zero for `0 < p < 2`. -/
lemma tendsto_scaled_capped_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 2) * ∫ ω, min (X ω ^ 2) (r ^ 2) ∂P) atTop (𝓝 0) := by
  apply (tendsto_integral_scaled_tail_sqrt_unit P X hp hp2 htail).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [integral_min_abs_sq P X hX hr]
  calc
    (∫ u in (0 : ℝ)..1, r ^ p * P.real {ω | r * Real.sqrt u < |X ω|})
        = r ^ p * ∫ u in (0 : ℝ)..1, P.real {ω | r * Real.sqrt u < |X ω|} := by
          rw [intervalIntegral.integral_const_mul]
    _ = r ^ (p - 2) * (r ^ 2 * ∫ u in (0 : ℝ)..1,
        P.real {ω | r * Real.sqrt u < |X ω|}) := by
      rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hr]
      congr 2
      ring

/-- Bounded truncations are integrable on a finite measure space. -/
lemma integrable_indicator_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X) (r : ℝ) :
    Integrable ({ω | |X ω| ≤ r}.indicator X) P := by
  have hs : MeasurableSet {ω | |X ω| ≤ r} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
  rw [integrable_indicator_iff hs]
  apply Integrable.of_bound hX.aestronglyMeasurable (max |r| 1)
  filter_upwards [ae_restrict_mem hs] with ω hω
  exact hω.trans ((le_abs_self r).trans (le_max_left _ _))

/-- Bounded truncations of squares are integrable on a finite measure space. -/
lemma integrable_indicator_abs_le_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X) {r : ℝ}
    (hr : 0 < r) :
    Integrable ({ω | |X ω| ≤ r}.indicator (fun ω ↦ X ω ^ 2)) P := by
  have hs : MeasurableSet {ω | |X ω| ≤ r} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
  rw [integrable_indicator_iff hs]
  apply Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (r ^ 2)
  filter_upwards [ae_restrict_mem hs] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) hr.le).2 hω

/-- The truncated second moment has the same vanishing rescaling as the capped second moment. -/
lemma tendsto_scaled_truncated_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 2) * ∫ ω in {ω | |X ω| ≤ r}, X ω ^ 2 ∂P)
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun r : ℝ ↦ r ^ (p - 2) * ∫ ω, min (X ω ^ 2) (r ^ 2) ∂P)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _)
      (integral_nonneg_of_ae (Eventually.of_forall fun ω ↦ sq_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with r hr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    have hs : MeasurableSet {ω | |X ω| ≤ r} := by
      simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
    rw [← integral_indicator hs]
    apply integral_mono (integrable_indicator_abs_le_sq P X hX hr)
    · exact Integrable.of_bound ((hX.pow_const 2).min measurable_const).aestronglyMeasurable
        (r ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
          exact min_le_right _ _)
    · intro ω
      by_cases hω : |X ω| ≤ r
      · rw [Set.indicator_of_mem (s := {ω | |X ω| ≤ r}) hω]
        change X ω ^ 2 ≤ min (X ω ^ 2) (r ^ 2)
        have hsquare : X ω ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hr.le).2 hω
        rw [min_eq_left hsquare]
      · rw [Set.indicator_of_notMem (s := {ω | |X ω| ≤ r}) hω]
        change 0 ≤ min (X ω ^ 2) (r ^ 2)
        exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact tendsto_scaled_capped_second P X hX hp hp2 htail

/-- The capped absolute first moment has vanishing rescaling for `0 < p < 1`. -/
lemma tendsto_scaled_capped_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * ∫ ω, min |X ω| r ∂P) atTop (𝓝 0) := by
  apply (tendsto_integral_scaled_tail_unit P X hp hp1 htail).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [integral_min_abs P X hX hr]
  calc
    (∫ u in (0 : ℝ)..1, r ^ p * P.real {ω | r * u < |X ω|})
        = r ^ p * ∫ u in (0 : ℝ)..1, P.real {ω | r * u < |X ω|} := by
          rw [intervalIntegral.integral_const_mul]
    _ = r ^ (p - 1) * (r * ∫ u in (0 : ℝ)..1, P.real {ω | r * u < |X ω|}) := by
      rw [← mul_assoc]
      congr 1
      calc
        r ^ p = r ^ (p - 1) * r ^ (1 : ℝ) := by
          rw [← Real.rpow_add hr]
          congr 2
          ring
        _ = r ^ (p - 1) * r := by rw [Real.rpow_one]

/-- Bounded absolute truncations are integrable on a finite measure space. -/
lemma integrable_indicator_abs_le_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X) {r : ℝ}
    (hr : 0 < r) :
    Integrable ({ω | |X ω| ≤ r}.indicator (fun ω ↦ |X ω|)) P := by
  have _ := hr
  have hs : MeasurableSet {ω | |X ω| ≤ r} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
  rw [integrable_indicator_iff hs]
  apply Integrable.of_bound hX.norm.aestronglyMeasurable r
  filter_upwards [ae_restrict_mem hs] with ω hω
  simpa only [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hω

/-- The truncated absolute first moment has vanishing rescaling for `0 < p < 1`. -/
lemma tendsto_scaled_truncated_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | |X ω| ≤ r}, |X ω| ∂P)
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun r : ℝ ↦ r ^ (p - 1) * ∫ ω, min |X ω| r ∂P)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _)
      (integral_nonneg_of_ae (Eventually.of_forall fun ω ↦ abs_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with r hr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    have hs : MeasurableSet {ω | |X ω| ≤ r} := by
      simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
    rw [← integral_indicator hs]
    apply integral_mono (integrable_indicator_abs_le_abs P X hX hr)
    · have habs : Measurable (fun ω ↦ |X ω|) := by
        simpa only [Real.norm_eq_abs] using hX.norm
      exact Integrable.of_bound (habs.min measurable_const).aestronglyMeasurable r
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hr.le)]
          exact min_le_right _ _)
    · intro ω
      by_cases hω : |X ω| ≤ r
      · rw [Set.indicator_of_mem (s := {ω | |X ω| ≤ r}) hω]
        change |X ω| ≤ min |X ω| r
        rw [min_eq_left hω]
      · rw [Set.indicator_of_notMem (s := {ω | |X ω| ≤ r}) hω]
        change 0 ≤ min |X ω| r
        exact le_min (abs_nonneg _) hr.le
  · exact tendsto_scaled_capped_abs P X hX hp hp1 htail

/-- The truncated signed mean has vanishing rescaling for `0 < p < 1`. -/
lemma tendsto_scaled_truncated_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | |X ω| ≤ r}, X ω ∂P)
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (g := fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | |X ω| ≤ r}, |X ω| ∂P)
  · exact Eventually.of_forall fun _ ↦ abs_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with r hr
    change |r ^ (p - 1) * ∫ ω in {ω | |X ω| ≤ r}, X ω ∂P| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := P.restrict {ω | |X ω| ≤ r}) (f := X))
  · exact tendsto_scaled_truncated_abs P X hX hp hp1 htail

/-- The tail criterion with exponent greater than one implies integrability. -/
lemma integrable_of_scaled_tail_gt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Integrable X P := by
  have hp : 0 < p := zero_lt_one.trans hp1
  obtain ⟨B, hB, hBd⟩ := exists_forall_scaled_tail_le P X hp htail
  have hseries : Summable (fun n : ℕ ↦ B * (n : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow.mpr (show -p < -1 by linarith)).mul_left B
  have hshiftseries : Summable (fun n : ℕ ↦ B * ((n : ℝ) + 1) ^ (-p)) := by
    have heq : (fun n : ℕ ↦ B * ((n : ℝ) + 1) ^ (-p)) =
        fun n : ℕ ↦ B * ((n + 1 : ℕ) : ℝ) ^ (-p) := by
      funext n
      norm_num
    rw [heq]
    exact (summable_nat_add_iff 1).2 hseries
  have hpoint (n : ℕ) : P.real {ω | ((n : ℝ) + 1) < |X ω|} ≤
      B * ((n : ℝ) + 1) ^ (-p) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hh := scaled_tail_mul_le P X hp hB hBd (r := (1 : ℝ)) (t := (n : ℝ) + 1)
      one_pos hn
    simpa only [one_mul, Real.one_rpow] using hh
  have hs : Summable (fun n : ℕ ↦ P.real {ω | ((n : ℝ) + 1) < |X ω|}) :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hpoint hshiftseries
  have hs' : Summable (fun n : ℕ ↦ P.real {ω | ((n + 1 : ℕ) : ℝ) < |X ω|}) := by
    apply hs.congr
    intro n
    norm_num
  have hsfull : Summable (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|}) :=
    (summable_nat_add_iff 1).1 hs'
  have htop : ∑' n : ℕ, P {ω | (n : ℝ) < |X ω|} < ∞ := by
    have hs0 := hsfull.tsum_ofReal_ne_top
    have heq : (∑' n : ℕ, P {ω | (n : ℝ) < |X ω|}) =
        ∑' n : ℕ, ENNReal.ofReal (P.real {ω | (n : ℝ) < |X ω|}) := by
      apply tsum_congr
      intro n
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    exact lt_top_iff_ne_top.2 (heq ▸ hs0)
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  exact (ProbabilityTheory.lintegral_ofReal_le_tsum_measure_lt
    (by simpa only [Real.norm_eq_abs] using hX.norm)).trans_lt htop

/-- The tail function is integrable on the positive half-line whenever the variable is integrable.
-/
lemma integrableOn_measureReal_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hint : Integrable X P) :
    IntegrableOn (fun t : ℝ ↦ P.real {ω | t < |X ω|}) (Set.Ioi 0) := by
  have hq : Measurable (fun t : ℝ ↦ P.real {ω | t < |X ω|}) :=
    (antitone_measureReal_abs_lt P X).measurable
  refine ⟨hq.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq0 : (fun t : ℝ ↦ ‖P.real {ω | t < |X ω|}‖ₑ) =
      fun t : ℝ ↦ ENNReal.ofReal (P.real {ω | t < |X ω|}) := by
    funext t
    exact Real.enorm_of_nonneg ENNReal.toReal_nonneg
  rw [heq0]
  have heq : (fun t : ℝ ↦ ENNReal.ofReal (P.real {ω | t < |X ω|})) =
      fun t : ℝ ↦ P {ω | t < |X ω|} := by
    funext t
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [heq]
  have hlayer := lintegral_eq_lintegral_meas_lt P (f := fun ω ↦ ‖X ω‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hint.aemeasurable.norm
  have hnorm : (∫⁻ t in Set.Ioi 0, P {ω | t < |X ω|}) =
      ∫⁻ t in Set.Ioi 0, P {ω | t < ‖X ω‖} := by
    simp only [Real.norm_eq_abs]
  rw [hnorm, ← hlayer]
  simpa only [Real.norm_eq_abs] using hint.norm.lintegral_lt_top

/-- The discarded absolute first moment has an explicit rescaled tail-integral formula. -/
lemma scaled_tail_abs_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hint : Integrable X P) {p r : ℝ} (hr : 0 < r) :
    r ^ (p - 1) * ∫ ω in {ω | r < |X ω|}, |X ω| ∂P =
      r ^ p * P.real {ω | r < |X ω|} +
        ∫ u in Set.Ioi 1, r ^ p * P.real {ω | r * u < |X ω|} := by
  let q : ℝ → ℝ := fun t : ℝ ↦ P.real {ω | t < |X ω|}
  have hqi : IntegrableOn q (Set.Ioi 0) := integrableOn_measureReal_tail P X hint
  have hqir : IntegrableOn q (Set.Ioi r) := hqi.mono_set (Set.Ioi_subset_Ioi hr.le)
  have habsint : Integrable (fun ω ↦ |X ω|) P := by
    simpa only [Real.norm_eq_abs] using hint.norm
  have hcapI : Integrable (fun ω ↦ min |X ω| r) P := by
    have habs : Measurable (fun ω ↦ |X ω|) := by
      simpa only [Real.norm_eq_abs] using hX.norm
    apply Integrable.of_bound (habs.min measurable_const).aestronglyMeasurable r
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hr.le)]
    exact min_le_right _ _
  have hcap : ∫ ω, min |X ω| r ∂P = ∫ t in Set.Ioc 0 r, q t := by
    rw [integral_min_abs P X hX hr]
    simpa only [q, smul_eq_mul, mul_zero, mul_one, ← intervalIntegral.integral_of_le hr.le] using
      (intervalIntegral.smul_integral_comp_mul_left q (a := (0 : ℝ)) (b := (1 : ℝ)) (c := r))
  have hfull : ∫ ω, |X ω| ∂P = ∫ t in Set.Ioi 0, q t := by
    simpa only [q, Real.norm_eq_abs] using
      hint.norm.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have htailset : ∫ t in Set.Ioi r, q t = r * ∫ u in Set.Ioi 1, q (r * u) := by
    simpa only [smul_eq_mul, mul_one] using
      (MeasureTheory.integral_comp_mul_left_Ioi' q 1 hr).symm
  have hdiff : ∫ a, ((fun ω ↦ |X ω|) - fun ω ↦ min |X ω| r) a ∂P =
      r * ∫ u in Set.Ioi 1, q (r * u) := by
    have hsub := integral_sub habsint hcapI
    change (∫ a, (|X a| - min |X a| r) ∂P) = _
    rw [hsub, hcap, hfull]
    have hh := intervalIntegral.integral_Ioi_sub_Ioi hqi hr.le
    rw [intervalIntegral.integral_of_le hr.le] at hh
    linarith [htailset, hh]
  have hs : MeasurableSet {ω | r < |X ω|} := measurableSet_lt measurable_const hX.norm
  have hfun : {ω | r < |X ω|}.indicator (fun ω ↦ |X ω|) =
      fun ω ↦ (|X ω| - min |X ω| r) + {ω | r < |X ω|}.indicator (fun _ ↦ r) ω := by
    funext ω
    by_cases hω : r < |X ω|
    · rw [Set.indicator_of_mem (s := {ω | r < |X ω|}) hω]
      rw [Set.indicator_of_mem (s := {ω | r < |X ω|}) hω, min_eq_right hω.le]
      ring
    · rw [Set.indicator_of_notMem (s := {ω | r < |X ω|}) hω]
      rw [Set.indicator_of_notMem (s := {ω | r < |X ω|}) hω]
      have hle : |X ω| ≤ r := le_of_not_gt hω
      rw [min_eq_left hle]
      simp
  have hadd := integral_add (habsint.sub hcapI) ((integrable_indicator_iff hs).2 (integrable_const r))
  rw [← integral_indicator hs, hfun]
  change r ^ (p - 1) * (∫ a, ((fun ω ↦ |X ω|) - fun ω ↦ min |X ω| r) a +
    {ω | r < |X ω|}.indicator (fun _ ↦ r) a ∂P) = _
  rw [hadd, hdiff, integral_indicator hs, setIntegral_const]
  have hpow : r ^ (p - 1) * r = r ^ p := by
    calc
      r ^ (p - 1) * r = r ^ (p - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ p := by
        rw [← Real.rpow_add hr]
        congr 2
        ring
  simp only [smul_eq_mul]
  change r ^ (p - 1) * ((r * ∫ u in Set.Ioi 1, q (r * u)) +
    P.real {ω | r < |X ω|} * r) = _
  rw [mul_add]
  have he1 : r ^ (p - 1) * (r * ∫ u in Set.Ioi 1, q (r * u)) =
      r ^ p * ∫ u in Set.Ioi 1, q (r * u) := by
    rw [← mul_assoc, hpow]
  have he2 : r ^ (p - 1) * (P.real {ω | r < |X ω|} * r) =
      P.real {ω | r < |X ω|} * r ^ p := by
    calc
      r ^ (p - 1) * (P.real {ω | r < |X ω|} * r) =
          P.real {ω | r < |X ω|} * (r ^ (p - 1) * r) := by ring
      _ = P.real {ω | r < |X ω|} * r ^ p := by rw [hpow]
  rw [he1, he2, add_comm, MeasureTheory.integral_const_mul,
    mul_comm (P.real {ω | r < |X ω|}) (r ^ p)]

/-- The discarded absolute first moment has vanishing rescaling for `p > 1`. -/
lemma tendsto_scaled_tail_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | r < |X ω|}, |X ω| ∂P)
      atTop (𝓝 0) := by
  have hint : Integrable X P := integrable_of_scaled_tail_gt_one P X hX hp1 htail
  have hh := htail.add (tendsto_integral_scaled_tail_Ioi P X hp1 htail)
  have hh0 : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|} +
      ∫ u in Set.Ioi 1, r ^ p * P.real {ω | r * u < |X ω|}) atTop (𝓝 0) := by
    simpa using hh
  apply hh0.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (scaled_tail_abs_eq P X hX hint hr).symm

/-- Addition preserves convergence in measure on a real normed space. -/
lemma MeasureTheory.TendstoInMeasure.add_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure μ f l F) (hg : TendstoInMeasure μ g l G) :
    TendstoInMeasure μ (fun i ω ↦ f i ω + g i ω) l (fun ω ↦ F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hh := (hf (ε / 2) hε2).add (hg (ε / 2) hε2)
  have hh0 : Tendsto (fun i ↦ μ {ω | ε / 2 ≤ dist (f i ω) (F ω)} +
    μ {ω | ε / 2 ≤ dist (g i ω) (G ω)}) l (𝓝 0) := by simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh0
  · intro i
    exact zero_le
  · intro i
    calc μ {ω | ε ≤ dist (f i ω + g i ω) (F ω + G ω)}
        ≤ μ ({ω | ε / 2 ≤ dist (f i ω) (F ω)} ∪ {ω | ε / 2 ≤ dist (g i ω) (G ω)}) := by
          apply measure_mono
          intro ω hω
          by_cases hf : ε / 2 ≤ dist (f i ω) (F ω)
          · exact Or.inl hf
          · by_cases hg : ε / 2 ≤ dist (g i ω) (G ω)
            · exact Or.inr hg
            · exfalso
              change ε ≤ dist (f i ω + g i ω) (F ω + G ω) at hω
              have ht := dist_add_add_le (f i ω) (g i ω) (F ω) (G ω)
              have hf' := lt_of_not_ge hf
              have hg' := lt_of_not_ge hg
              linarith
      _ ≤ μ {ω | ε / 2 ≤ dist (f i ω) (F ω)} + μ {ω | ε / 2 ≤ dist (g i ω) (G ω)} :=
        measure_union_le _ _

/-- Real subtraction preserves convergence in measure. -/
lemma MeasureTheory.TendstoInMeasure.sub_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure μ f l F) (hg : TendstoInMeasure μ g l G) :
    TendstoInMeasure μ (fun i ω ↦ f i ω - g i ω) l (fun ω ↦ F ω - G ω) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hh := (hf (ε / 2) hε2).add (hg (ε / 2) hε2)
  have hh0 : Tendsto (fun i ↦ μ {ω | ε / 2 ≤ dist (f i ω) (F ω)} +
    μ {ω | ε / 2 ≤ dist (g i ω) (G ω)}) l (𝓝 0) := by simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh0
  · intro i
    exact zero_le
  · intro i
    calc μ {ω | ε ≤ dist (f i ω - g i ω) (F ω - G ω)}
        ≤ μ ({ω | ε / 2 ≤ dist (f i ω) (F ω)} ∪ {ω | ε / 2 ≤ dist (g i ω) (G ω)}) := by
          apply measure_mono
          intro ω hω
          by_cases hf : ε / 2 ≤ dist (f i ω) (F ω)
          · exact Or.inl hf
          · by_cases hg : ε / 2 ≤ dist (g i ω) (G ω)
            · exact Or.inr hg
            · exfalso
              change ε ≤ dist (f i ω - g i ω) (F ω - G ω) at hω
              have ht := dist_sub_sub_le (f i ω) (g i ω) (F ω) (G ω)
              have hf' := lt_of_not_ge hf
              have hg' := lt_of_not_ge hg
              linarith
      _ ≤ μ {ω | ε / 2 ≤ dist (f i ω) (F ω)} + μ {ω | ε / 2 ≤ dist (g i ω) (G ω)} :=
        measure_union_le _ _

/-- The discarded signed mean has the same vanishing rescaling as its absolute version. -/
lemma tendsto_scaled_tail_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X ω|}) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | r < |X ω|}, X ω ∂P)
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (g := fun r : ℝ ↦ r ^ (p - 1) * ∫ ω in {ω | r < |X ω|}, |X ω| ∂P)
  · exact Eventually.of_forall fun _ ↦ abs_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with r hr
    change |r ^ (p - 1) * ∫ ω in {ω | r < |X ω|}, X ω ∂P| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := P.restrict {ω | r < |X ω|}) (f := X))
  · exact tendsto_scaled_tail_abs P X hX hp1 htail

/-- On the event where no observation crosses the truncation level, the original and truncated
normalized sums coincide. The exceptional event has vanishing probability. -/
lemma tendstoInMeasure_iid_sum_sub_trunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      ((n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) -
        ((n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n,
          {ω | |X k ω| ≤ (n : ℝ) ^ (1 / p)}.indicator (X k) ω)) atTop (fun _ ↦ 0) := by
  have _ := hX
  have _ := hind
  let T : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω
  let U : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n,
    {ω | |X k ω| ≤ (n : ℝ) ^ (1 / p)}.indicator (X k) ω
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hp)).comp tendsto_natCast_atTop_atTop
  have hdisc : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) ^ (1 / p) < |X 0 ω|})
      atTop (𝓝 0) := by
    apply (htail.comp ha).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ((n : ℝ) ^ (1 / p)) ^ p * P.real {ω | (n : ℝ) ^ (1 / p) < |X 0 ω|} = _
    rw [← Real.rpow_mul (Nat.cast_nonneg _), show 1 / p * p = 1 by field_simp, Real.rpow_one]
  change TendstoInMeasure P (fun n ω ↦ T n ω - U n ω) atTop (fun _ ↦ 0)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hdisc' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((n : ℝ) * P.real {ω | (n : ℝ) ^ (1 / p) < |X 0 ω|})) atTop (𝓝 0) :=
    by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdisc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdisc'
    (fun n ↦ zero_le) (fun n ↦ ?_)
  let A : Set Ω := {ω | ∃ k ∈ Finset.range n, (n : ℝ) ^ (1 / p) < |X k ω|}
  have hsub : {ω | ε ≤ dist (T n ω - U n ω) 0} ⊆ A := by
      intro ω hω
      by_contra hk
      change ¬ ∃ k ∈ Finset.range n, (n : ℝ) ^ (1 / p) < |X k ω| at hk
      push Not at hk
      have heq : T n ω = U n ω := by
        dsimp [T, U]
        apply congrArg (fun y : ℝ ↦ (n : ℝ) ^ (-1 / p) * y)
        apply Finset.sum_congr rfl
        intro k hk'
        rw [Set.indicator_of_mem (s := {ω | |X k ω| ≤ (n : ℝ) ^ (1 / p)}) (hk k hk')]
      change ε ≤ dist (T n ω - U n ω) 0 at hω
      rw [heq] at hω
      simp only [sub_self, dist_self] at hω
      exact (not_le_of_gt hε) hω
  calc P {ω | ε ≤ dist (T n ω - U n ω) 0} ≤ P A := measure_mono hsub
      _ ≤ ∑ k ∈ Finset.range n, P {ω | (n : ℝ) ^ (1 / p) < |X k ω|} := by
        have hAU : A = ⋃ k ∈ Finset.range n, {ω | (n : ℝ) ^ (1 / p) < |X k ω|} := by
          ext ω
          simp [A]
        rw [hAU]
        exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((n : ℝ) * P.real {ω | (n : ℝ) ^ (1 / p) < |X 0 ω|}) := by
        rw [show (∑ k ∈ Finset.range n, P {ω | (n : ℝ) ^ (1 / p) < |X k ω|}) =
          ∑ k ∈ Finset.range n, P {ω | (n : ℝ) ^ (1 / p) < |X 0 ω|} by
            apply Finset.sum_congr rfl
            intro k hk
            exact (hid k).measure_mem_eq (s := {x : ℝ | (n : ℝ) ^ (1 / p) < |x|})
              (measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ ↦ |x|)))]
        simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), measureReal_def]

/-- Centered normalized truncated sums converge to zero in probability under the tail criterion. -/
lemma tendstoInMeasure_iid_trunc_sub_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      ((n : ℝ) ^ (1 / p))⁻¹ * (∑ k ∈ Finset.range n,
        {ω | |X k ω| ≤ (n : ℝ) ^ (1 / p)}.indicator (X k) ω) -
        (n : ℝ) * ((n : ℝ) ^ (1 / p))⁻¹ *
          (∫ ω in {ω | |X 0 ω| ≤ (n : ℝ) ^ (1 / p)}, X 0 ω ∂P)) atTop (fun _ ↦ 0) := by
  let a : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) ^ (1 / p)
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ {ω | |X k ω| ≤ a n}.indicator (X k) ω
  let m : ℕ → ℝ := fun n ↦ ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P
  let U : ℕ → Ω → ℝ := fun n ω ↦ (a n)⁻¹ * ∑ k ∈ Finset.range n, Y n k ω
  let V : ℕ → Ω → ℝ := fun n ω ↦ U n ω - (n : ℝ) * (a n)⁻¹ * m n
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hp)).comp tendsto_natCast_atTop_atTop
  have hm (n : ℕ) : MeasurableSet {y : ℝ | |y| ≤ a n} :=
    measurableSet_le (by fun_prop : Measurable (fun y : ℝ ↦ |y|)) measurable_const
  have hsecond : Tendsto (fun n : ℕ ↦ a n ^ (p - 2) * ∫ ω, Y n 0 ω ^ 2 ∂P)
      atTop (𝓝 0) := by
    apply (tendsto_scaled_truncated_second P (X 0) (hX 0) hp hp2 htail).comp ha |>.congr'
    filter_upwards [] with n
    dsimp [Y]
    rw [← integral_indicator (by
      simpa only [Real.norm_eq_abs] using measurableSet_le (hX 0).norm measurable_const)]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : |X 0 ω| ≤ a n
    · simp only [Set.indicator_of_mem (s := {ω | |X 0 ω| ≤ a n}) hω]
    · simp only [Set.indicator_of_notMem (s := {ω | |X 0 ω| ≤ a n}) hω, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hYm (n k : ℕ) : Measurable (Y n k) := by
    apply (hX k).indicator
    simpa only [Real.norm_eq_abs] using measurableSet_le (hX k).norm measurable_const
  have hYid (n k : ℕ) : IdentDistrib (Y n k) (Y n 0) P P := by
    exact (hid k).comp (measurable_id.indicator (hm n))
  have hYInd (n : ℕ) : iIndepFun (Y n) P := by
    apply hind.comp (fun _ x ↦ {y : ℝ | |y| ≤ a n}.indicator id x)
    intro k
    exact measurable_id.indicator (hm n)
  have hYL2 : ∀ᶠ n in atTop, ∀ k, MemLp (fun ω ↦ (a n)⁻¹ * Y n k ω) 2 P := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    intro k
    apply MemLp.of_bound ((hYm n k).aestronglyMeasurable.const_mul (a n)⁻¹)
      ((a n)⁻¹ * a n)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 han.le)]
    have hb : ‖Y n k ω‖ ≤ a n := by
      by_cases hω : |X k ω| ≤ a n
      · dsimp [Y]
        rw [Set.indicator_of_mem (s := {ω | |X k ω| ≤ a n}) hω]
        exact hω
      · simp [Y, Set.indicator_of_notMem (s := {ω | |X k ω| ≤ a n}) hω, han.le]
    gcongr
    exact hb
  have hUi : ∀ᶠ n in atTop, MemLp (U n) 2 P := by
    filter_upwards [hYL2, eventually_gt_atTop 0] with n hn hn0
    have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
    have hY2 (k : ℕ) : MemLp (Y n k) 2 P := by
      apply MemLp.of_bound (hYm n k).aestronglyMeasurable (a n)
      filter_upwards [] with ω
      by_cases hω : |X k ω| ≤ a n
      · dsimp [Y]
        rw [Set.indicator_of_mem (s := {ω | |X k ω| ≤ a n}) hω]
        exact hω
      · simp [Y, Set.indicator_of_notMem (s := {ω | |X k ω| ≤ a n}) hω, han.le]
    dsimp [U]
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum' _ (fun k hk ↦ hY2 k)).const_mul ((a n)⁻¹)
  have hmean : ∀ n, ∫ ω, V n ω ∂P = 0 := by
    intro n
    have hUi1 : Integrable (U n) P := by
      have hY2 (k : ℕ) : MemLp (Y n k) 2 P := by
        apply MemLp.of_bound (hYm n k).aestronglyMeasurable (|a n| + 1)
        filter_upwards [] with ω
        by_cases hω : |X k ω| ≤ a n
        · dsimp [Y]
          rw [Set.indicator_of_mem (s := {ω | |X k ω| ≤ a n}) hω]
          have ha0 : 0 ≤ a n := (abs_nonneg (X k ω)).trans hω
          rw [abs_of_nonneg ha0]
          linarith
        · simp [Y, Set.indicator_of_notMem (s := {ω | |X k ω| ≤ a n}) hω]
          positivity
      dsimp [U]
      simpa only [Finset.sum_apply] using
        ((memLp_finsetSum' _ (fun k hk ↦ hY2 k)).integrable one_le_two).const_mul ((a n)⁻¹)
    have hUint : ∫ ω, U n ω ∂P = (n : ℝ) * (a n)⁻¹ * m n := by
      have hYint (k : ℕ) : Integrable (Y n k) P := integrable_indicator_abs_le P (X k) (hX k) (a n)
      dsimp [U]
      rw [integral_const_mul, integral_finsetSum _ (fun k hk ↦ hYint k)]
      simp only [(hYid n _).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [m]
      rw [← integral_indicator (by
        simpa only [Real.norm_eq_abs] using measurableSet_le (hX 0).norm measurable_const)]
      ring
    dsimp [V]
    rw [integral_sub hUi1 (integrable_const ((n : ℝ) * (a n)⁻¹ * m n) : Integrable (fun _ : Ω ↦
      (n : ℝ) * (a n)⁻¹ * m n) P), hUint]
    simp
  have hvar : Tendsto (fun n ↦ variance (V n) P) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n : ℕ ↦ a n ^ (p - 2) * ∫ ω, Y n 0 ω ^ 2 ∂P)
    · exact Eventually.of_forall fun n ↦ variance_nonneg _ _
    · filter_upwards [hYL2, hUi, eventually_gt_atTop 0] with n hnL2 hnUi hn
      have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have hV : variance (V n) P = variance (U n) P := by
        dsimp [V]
        exact variance_sub_const hnUi.aestronglyMeasurable ((n : ℝ) * (a n)⁻¹ * m n)
      rw [hV]
      have hY2 (k : ℕ) : MemLp (Y n k) 2 P := by
        have hh := (hnL2 k).const_mul (a n)
        simpa [← mul_assoc, han.ne'] using hh
      have hsum := IndepFun.variance_sum (X := Y n) (s := Finset.range n)
        (fun k hk ↦ hY2 k) (fun i hi j hj hij ↦ (hYInd n).indepFun hij)
      calc
        variance (U n) P = ((a n)⁻¹) ^ 2 * ∑ k ∈ Finset.range n, variance (Y n k) P := by
          dsimp [U]
          rw [variance_const_mul]
          congr 1
          simpa only [← Finset.sum_apply] using hsum
        _ = ((a n)⁻¹) ^ 2 * ∑ k ∈ Finset.range n, variance (Y n 0) P := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          exact (hYid n k).variance_eq
        _ ≤ (n : ℝ) * (((a n)⁻¹) ^ 2 * ∫ ω, Y n 0 ω ^ 2 ∂P) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc
            ((a n)⁻¹) ^ 2 * ((n : ℝ) * variance (Y n 0) P) =
                (n : ℝ) * (((a n)⁻¹) ^ 2 * variance (Y n 0) P) := by ring
            _ ≤ (n : ℝ) * (((a n)⁻¹) ^ 2 * ∫ ω, Y n 0 ω ^ 2 ∂P) := by
              gcongr
              exact variance_le_expectation_sq (hYm n 0).aestronglyMeasurable
        _ = a n ^ (p - 2) * ∫ ω, Y n 0 ω ^ 2 ∂P := by
          have haP : (a n) ^ p = (n : ℝ) := by
            dsimp [a]
            rw [← Real.rpow_mul (Nat.cast_nonneg _), show 1 / p * p = 1 by field_simp,
              Real.rpow_one]
          have hinv : (a n)⁻¹ ^ 2 = (a n) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast, Real.inv_rpow han.le, ← Real.rpow_neg han.le]
            norm_cast
          rw [hinv]
          calc
            (n : ℝ) * ((a n) ^ (-2 : ℝ) * ∫ ω, Y n 0 ω ^ 2 ∂P) =
                (a n) ^ p * ((a n) ^ (-2 : ℝ) * ∫ ω, Y n 0 ω ^ 2 ∂P) := by rw [haP]
            _ = a n ^ (p - 2) * ∫ ω, Y n 0 ω ^ 2 ∂P := by
              rw [← mul_assoc, ← Real.rpow_add han]
              congr 2
    · exact hsecond
  show TendstoInMeasure P V atTop (fun _ ↦ 0)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hcheb : ∀ᶠ n in atTop, P {ω | ε ≤ dist (V n ω) 0} ≤
      ENNReal.ofReal (variance (V n) P / ε ^ 2) := by
    filter_upwards [hUi] with n hn
    have hVi : MemLp (V n) 2 P := hn.sub (memLp_const ((n : ℝ) * (a n)⁻¹ * m n))
    have hc := meas_ge_le_variance_div_sq hVi (c := ε) hε
    simpa only [dist_zero_right, hmean n, sub_zero, Real.norm_eq_abs] using hc
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (variance (V n) P / ε ^ 2)) atTop (𝓝 0) := by
    have hh := hvar.div_const (ε ^ 2)
    simpa only [ENNReal.ofReal_zero, zero_div] using ENNReal.tendsto_ofReal hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ zero_le) hcheb

/-- The normalized iid sums minus their normalized truncated means tend to zero in probability. -/
lemma tendstoInMeasure_iid_sum_sub_trunc_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      ((n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) -
        (n : ℝ) * ((n : ℝ) ^ (1 / p))⁻¹ *
          (∫ ω in {ω | |X 0 ω| ≤ (n : ℝ) ^ (1 / p)}, X 0 ω ∂P)) atTop (fun _ ↦ 0) := by
  let a : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) ^ (1 / p)
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ {ω | |X k ω| ≤ a n}.indicator (X k) ω
  let T : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω
  let U : ℕ → Ω → ℝ := fun n ω ↦ (a n)⁻¹ * ∑ k ∈ Finset.range n, Y n k ω
  let V : ℕ → Ω → ℝ := fun n ω ↦ U n ω - (n : ℝ) * (a n)⁻¹ *
    ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P
  have hb : TendstoInMeasure P (fun n ω ↦ T n ω - U n ω) atTop (fun _ ↦ 0) := by
    have hh := tendstoInMeasure_iid_sum_sub_trunc hX hind hid hp htail
    apply hh.congr_left
    intro n
    filter_upwards [] with ω
    dsimp [T, U, a, Y]
    rw [show (n : ℝ) ^ (-1 / p) = (a n)⁻¹ by
      dsimp [a]
      rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]]
  have hc : TendstoInMeasure P V atTop (fun _ ↦ 0) := by
    simpa only [V, U, a, Y] using tendstoInMeasure_iid_trunc_sub_mean hX hind hid hp hp2 htail
  have hh := MeasureTheory.TendstoInMeasure.add_real hb hc
  simp only [zero_add] at hh
  convert hh using 1
  funext n ω
  dsimp [T, U, V, a, Y]
  ring

/-- The `0 < p < 1` weak law with the correct zero centering. -/
lemma tendstoInMeasure_iid_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ 0) := by
  let a : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) ^ (1 / p)
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) * (a n)⁻¹ *
    ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P
  have hD : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_scaled_truncated_mean P (X 0) (hX 0) hp hp1 htail).comp
      ((tendsto_rpow_atTop (one_div_pos.2 hp)).comp tendsto_natCast_atTop_atTop) |>.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    dsimp [D]
    have haP : (a n) ^ p = (n : ℝ) := by
      dsimp [a]
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show 1 / p * p = 1 by field_simp,
        Real.rpow_one]
    have hid : D n = a n ^ (p - 1) *
        ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P := by
      dsimp [D]
      rw [← haP, ← Real.rpow_neg_one, ← Real.rpow_add han]
      congr 2
    exact hid.symm
  have hmain := tendstoInMeasure_iid_sum_sub_trunc_mean hX hind hid hp (hp1.trans_le (by norm_num)) htail
  have hDc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ D n) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ (fun _ ↦ hD))
  have hh := MeasureTheory.TendstoInMeasure.add_real hmain hDc
  simpa only [D, a, sub_add_cancel, zero_add] using hh

/-- The `p = 1` weak law with the limiting truncated mean as its probability limit. -/
lemma tendstoInMeasure_iid_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {c : ℝ}
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0))
    (hmean : Tendsto (fun r : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ r}, X 0 ω ∂P) atTop (𝓝 c)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ c) := by
  let a : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 : ℝ))
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) * (a n)⁻¹ *
    ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P
  have htail' : Tendsto (fun r : ℝ ↦ r ^ (1 : ℝ) * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
    simpa using htail
  have hD : Tendsto D atTop (𝓝 c) := by
    apply hmean.comp ((tendsto_rpow_atTop one_pos).comp tendsto_natCast_atTop_atTop) |>.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    dsimp [D, a]
    rw [div_one, Real.rpow_one, mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn : (n : ℝ) ≠ 0), one_mul]
  have hmain := tendstoInMeasure_iid_sum_sub_trunc_mean hX hind hid one_pos (by norm_num) htail'
  have hDc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ D n) atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ (fun _ ↦ hD))
  have hh := MeasureTheory.TendstoInMeasure.add_real hmain hDc
  simpa only [D, a, div_one, Real.rpow_one, Real.rpow_neg_one, sub_add_cancel, zero_add] using hh

/-- The `1 < p < 2` weak law with zero mean. -/
lemma tendstoInMeasure_iid_gt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0))
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ 0) := by
  have hp : 0 < p := zero_lt_one.trans hp1
  let a : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) ^ (1 / p)
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) * (a n)⁻¹ *
    ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P
  have hint : Integrable (X 0) P := integrable_of_scaled_tail_gt_one P (X 0) (hX 0) hp1 htail
  have hD : Tendsto D atTop (𝓝 0) := by
    have hh := (tendsto_scaled_tail_mean P (X 0) (hX 0) hp1 htail).neg.comp
      ((tendsto_rpow_atTop (one_div_pos.2 hp)).comp tendsto_natCast_atTop_atTop)
    have hh0 : Tendsto (fun n : ℕ ↦ -((a n) ^ (p - 1) *
        ∫ ω in {ω | a n < |X 0 ω|}, X 0 ω ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, a, neg_zero] using hh
    apply hh0.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have han : 0 < a n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hs : MeasurableSet {ω | |X 0 ω| ≤ a n} := by
      simpa only [Real.norm_eq_abs] using measurableSet_le (hX 0).norm measurable_const
    have hsplit : (∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P) +
        ∫ ω in {ω | a n < |X 0 ω|}, X 0 ω ∂P = 0 := by
      have hbase := integral_add_compl hs hint
      have hset : {ω | |X 0 ω| ≤ a n}ᶜ = {ω | a n < |X 0 ω|} := by
        ext ω
        simp [not_le]
      rw [hset] at hbase
      exact hbase.trans hmean
    dsimp [D]
    have haP : (a n) ^ p = (n : ℝ) := by
      dsimp [a]
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show 1 / p * p = 1 by field_simp,
        Real.rpow_one]
    have hid : D n = a n ^ (p - 1) *
        ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P := by
      dsimp [D]
      rw [← haP, ← Real.rpow_neg_one, ← Real.rpow_add han]
      congr 2
    have hsign : (a n) ^ (p - 1) * ∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P =
        -(a n) ^ (p - 1) * ∫ ω in {ω | a n < |X 0 ω|}, X 0 ω ∂P := by
      have htr : (∫ ω in {ω | |X 0 ω| ≤ a n}, X 0 ω ∂P) =
          -∫ ω in {ω | a n < |X 0 ω|}, X 0 ω ∂P := by
        linarith [hsplit]
      rw [htr]
      ring
    simpa only [neg_mul] using hsign.symm.trans hid.symm
  have hmain := tendstoInMeasure_iid_sum_sub_trunc_mean hX hind hid hp hp2 htail
  have hDc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ D n) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ (fun _ ↦ hD))
  have hh := MeasureTheory.TendstoInMeasure.add_real hmain hDc
  simpa only [D, a, sub_add_cancel, zero_add] using hh

/-- Every probability limit of deterministically normalized iid sums is almost surely
constant. A subsequential almost sure limit is invariant under finite permutations. -/
lemma exists_ae_eq_const_of_tendstoInMeasure_iid_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {a : ℕ → ℝ} {Z : Ω → ℝ}
    (hlim : TendstoInMeasure P
      (fun n ω ↦ a n * ∑ k ∈ Finset.range n, X k ω) atTop Z) :
    ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c := by
  obtain ⟨s, hs, hsa⟩ := hlim.exists_seq_tendsto_ae
  let Φ : (ℕ → ℝ) → EReal := fun x ↦
    limsup (fun n ↦ ((a (s n) * ∑ k ∈ Finset.range (s n), x k : ℝ) : EReal)) atTop
  have hΦ : Measurable Φ := Measurable.limsup fun n ↦
    measurable_coe_real_ereal.comp ((Finset.measurable_sum _
      (fun k _ ↦ measurable_pi_apply k)).const_mul _)
  have hinv (π : Equiv.Perm ℕ) (hπ : {n | π n ≠ n}.Finite) (x : ℕ → ℝ) :
      Φ (x ∘ π) = Φ x := by
    apply limsup_congr
    obtain ⟨N, hN⟩ := hπ.bddAbove
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop (N + 1))] with n hn
    congr 2
    exact Equiv.Perm.sum_comp π _ x fun k hk ↦ by
      have := hN hk
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  obtain ⟨c, hc⟩ := Kallenberg.Internal.Process.exists_ae_eq_const_of_perm_invariant
    hX hind hid hΦ hinv
  have he : ∀ᵐ ω ∂P, (Z ω : EReal) = c := by
    filter_upwards [hsa, hc] with ω hω hcω
    exact ((continuous_coe_real_ereal.tendsto (Z ω)).comp hω).limsup_eq.symm.trans hcω
  refine ⟨c.toReal, ?_⟩
  filter_upwards [he] with ω hω
  simpa using congrArg EReal.toReal hω

/-- Convergence of normalized iid sums to a constant forces the symmetrized capped
second moments, multiplied by the row length, to vanish. -/
lemma tendsto_symmetrized_capped_second_of_iid_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {a : ℕ → ℝ} {c : ℝ}
    (hlim : TendstoInMeasure P
      (fun n ω ↦ a n * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ z, min
      (((a n * X 0 z.1 - a n * X 0 z.2) / 2) ^ 2) 1 ∂(P.prod P)) atTop (𝓝 0) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ a n * ∑ k ∈ Finset.range n, X k ω
  have hS (n : ℕ) : Measurable (S n) :=
    (Finset.measurable_sum _ (fun k _ ↦ hX k)).const_mul _
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (S n), inferInstance⟩
  have hpoint (t : ℝ) : Tendsto (fun n ↦ charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (Measure.dirac c) t)) := by
    simpa only [μ, S, ProbabilityMeasure.coe_mk, Measure.map_const, measure_univ, one_smul] using
      (hlim.tendstoInDistribution (fun n ↦ (hS n).aemeasurable)).tendsto_charFun t
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hpoint
  have hu : TendstoUniformlyOn (fun n ↦ charFun (μ n : Measure ℝ))
      (charFun (Measure.dirac c)) atTop (Set.Icc (0 : ℝ) 1) := by
    apply tendstoUniformlyOn_of_equicontinuousOn_of_isBounded
      isCompact_Icc.isBounded isClosed_univ (Set.subset_univ _)
    · exact (uniformEquicontinuous_charFun_of_isTightMeasureSet μ htight).equicontinuous.equicontinuousOn _
    · intro t _
      exact hpoint t
  have hnlim (t : ℝ) : Tendsto (fun n ↦ ‖charFun (μ n : Measure ℝ) t‖) atTop (𝓝 1) := by
    simpa [charFun_dirac, Complex.norm_exp] using (hpoint t).norm
  have hhalf : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ ‖charFun (μ n : Measure ℝ) t‖ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) (1 / 2) (by norm_num)] with n hn t ht
    have h := hn t ht
    have hb := norm_sub_norm_le (charFun (Measure.dirac c) t) (charFun (μ n : Measure ℝ) t)
    have he : ‖charFun (Measure.dirac c) t‖ = 1 := by simp [charFun_dirac, Complex.norm_exp]
    rw [dist_eq_norm] at h
    rw [he] at hb
    linarith
  let Y : ℕ → Ω × Ω → ℝ := fun n z ↦ (a n * X 0 z.1 - a n * X 0 z.2) / 2
  let F : ℕ → ℝ → ℝ := fun n t ↦ (n : ℝ) * ThreeSeries.sinSqMoment (P.prod P) (Y n) t
  have hYm (n : ℕ) : Measurable (Y n) := by dsimp [Y]; fun_prop
  have hFc (n : ℕ) : Continuous (F n) :=
    (ThreeSeries.continuous_sinSqMoment (hYm n)).const_mul _
  have hF0 (n : ℕ) (t : ℝ) : 0 ≤ F n t :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hlogbound (n : ℕ) (t : ℝ) (hn : 0 < ‖charFun (μ n : Measure ℝ) t‖) :
      F n t ≤ -Real.log ‖charFun (μ n : Measure ℝ) t‖ := by
    have hpow : ‖charFun (μ n : Measure ℝ) t‖ ^ 2 =
        (‖charFun (P.map (fun ω ↦ a n * X 0 ω)) t‖ ^ 2) ^ n := by
      have he : S n = fun ω ↦ ∑ k ∈ Finset.range n, a n * X k ω := by
        funext ω; exact Finset.mul_sum _ _ _
      change ‖charFun (P.map (S n)) t‖ ^ 2 = _
      rw [he, (iIndepFun_iff_finset.mp (hind.comp (fun _ x ↦ a n * x) (fun _ ↦ measurable_const.mul measurable_id)) (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun k _ ↦ ((hX k).const_mul _).aemeasurable), Finset.prod_apply, norm_prod]
      have hid' (k : ℕ) : P.map (fun ω ↦ a n * X k ω) =
          P.map (fun ω ↦ a n * X 0 ω) :=
        ((hid k).comp (measurable_const.mul measurable_id)).map_eq
      simp_rw [hid']
      simp only [Finset.prod_const, Finset.card_range, pow_right_comm]
    have he : ‖charFun (P.map (fun ω ↦ a n * X 0 ω)) t‖ ^ 2 ≤
        Real.exp (-(2 * ThreeSeries.sinSqMoment (P.prod P) (Y n) t)) := by
      rw [ThreeSeries.sq_norm_charFun_map_eq_one_sub ((hX 0).const_mul _)]
      have := Real.add_one_le_exp (-(2 * ThreeSeries.sinSqMoment (P.prod P) (Y n) t))
      dsimp [Y] at *
      linarith
    have hb : ‖charFun (μ n : Measure ℝ) t‖ ^ 2 ≤ Real.exp (-(2 * F n t)) := by
      rw [hpow]
      calc
        _ ≤ (Real.exp (-(2 * ThreeSeries.sinSqMoment (P.prod P) (Y n) t))) ^ n :=
          pow_le_pow_left₀ (sq_nonneg _) he _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [F]; ring
    have hh := Real.log_le_log (sq_pos_of_pos hn) hb
    rw [Real.log_exp, Real.log_pow] at hh
    norm_num at hh
    linarith
  have hFlim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ hF0 n t)
    · filter_upwards [hhalf] with n hn
      exact hlogbound n t (lt_of_lt_of_le (by norm_num) (hn t ht))
    · simpa using ((hnlim t).log (by norm_num)).neg
  have hFb : ∀ᶠ n in atTop, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖F n t‖ ≤ Real.log 2 := by
    filter_upwards [hhalf] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hl := hn t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_of_nonneg (hF0 n t)]
    calc
      F n t ≤ -Real.log ‖charFun (μ n : Measure ℝ) t‖ :=
        hlogbound n t (lt_of_lt_of_le (by norm_num) hl)
      _ ≤ Real.log 2 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hl
        rw [one_div, Real.log_inv] at this
        linarith
  have hInt : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, F n t) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (l := atTop)
      (F := F) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ Real.log 2)
      (Eventually.of_forall fun n ↦ (hFc n).aestronglyMeasurable) hFb
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hFlim t ⟨ht.1.le, ht.2⟩)
    simpa only [integral_zero, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_zero] using hh
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun z ↦
    le_min (sq_nonneg _) zero_le_one)) (g := fun n ↦ 12 * ∫ t in (0 : ℝ)..1, F n t)
  · intro n
    have hb := ThreeSeries.mul_integral_min_sq_le_integral_sinSqMoment (P := P.prod P) (hYm n) zero_lt_one
    norm_num at hb
    have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    dsimp [Y] at hh
    nlinarith
  · simpa using hInt.const_mul 12

/-- Vanishing symmetrized capped moments imply vanishing tails of the original
variable along any cutoff tending to infinity. -/
lemma tendsto_nat_mul_tail_of_symmetrized_capped_second
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ z, min
      ((((r n)⁻¹ * X z.1 - (r n)⁻¹ * X z.2) / 2) ^ 2) 1 ∂(P.prod P)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 4 * r n < |X ω|}) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < P.real {ω | |X ω| ≤ R} := by
    by_contra h
    push Not at h
    have hz (n : ℕ) : P {ω | |X ω| ≤ n} = 0 :=
      (measureReal_eq_zero_iff).mp (le_antisymm (h n) measureReal_nonneg)
    have hu : (⋃ n : ℕ, {ω | |X ω| ≤ n}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    have hh := measure_iUnion_null hz
    rw [hu, measure_univ] at hh
    exact one_ne_zero hh
  let B : Set Ω := {ω | |X ω| ≤ R}
  let M : ℕ → Ω × Ω → ℝ := fun n z ↦ min
    ((((r n)⁻¹ * X z.1 - (r n)⁻¹ * X z.2) / 2) ^ 2) 1
  have hM0 (n : ℕ) (z : Ω × Ω) : 0 ≤ M n z := le_min (sq_nonneg _) zero_le_one
  have hMi (n : ℕ) : Integrable (M n) (P.prod P) := by
    apply Integrable.of_bound (by dsimp [M]; fun_prop) 1
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hM0 n z)]
      exact min_le_right _ _
  have hb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * P.real {ω | 4 * r n < |X ω|} ≤
        (P.real B)⁻¹ * ((n : ℝ) * ∫ z, M n z ∂(P.prod P)) := by
    filter_upwards [hr.eventually (eventually_ge_atTop (max 1 (R : ℝ)))] with n hn
    have hr0 : 0 < r n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn)
    have hrR : (R : ℝ) ≤ r n := (le_max_right _ _).trans hn
    have hsub : {ω | 4 * r n < |X ω|} ×ˢ B ⊆ {z | 1 ≤ M n z} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : 4 < |(r n)⁻¹ * X x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0), ← div_eq_inv_mul]
        exact (lt_div_iff₀ hr0).mpr hx
      have hy' : |(r n)⁻¹ * X y| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr0), ← div_eq_inv_mul]
        exact (div_le_one hr0).mpr (hy.trans hrR)
      have hd := abs_sub_abs_le_abs_sub ((r n)⁻¹ * X x) ((r n)⁻¹ * X y)
      have hhalf : 1 ≤ |((r n)⁻¹ * X x - (r n)⁻¹ * X y) / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      change 1 ≤ min _ 1
      apply le_min _ le_rfl
      nlinarith [sq_abs (((r n)⁻¹ * X x - (r n)⁻¹ * X y) / 2)]
    have hm : P.real {ω | 4 * r n < |X ω|} * P.real B ≤ ∫ z, M n z ∂(P.prod P) := by
      rw [← measureReal_prod_prod]
      exact (measureReal_mono hsub).trans (by
        simpa only [one_mul] using mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ (hM0 n)) (hMi n) 1)
    have hm' := (le_div_iff₀ hR).mpr hm
    calc
      (n : ℝ) * P.real {ω | 4 * r n < |X ω|} ≤
          (n : ℝ) * ((∫ z, M n z ∂(P.prod P)) / P.real B) :=
        mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
      _ = _ := by ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hb (by simpa [M] using hc.const_mul (P.real B)⁻¹)

/-- For an antitone nonnegative tail, a vanishing power-scaled tail along power
cutoffs implies the corresponding limit along all real cutoffs. -/
lemma tendsto_rpow_mul_of_nat_mul_rpow {q : ℝ → ℝ} (hq : Antitone q)
    (hq0 : ∀ x, 0 ≤ q x) {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * q (C * (n : ℝ) ^ (1 / p))) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ p * q r) atTop (𝓝 0) := by
  let k : ℝ → ℕ := fun r ↦ ⌊(r / C) ^ p⌋₊
  have hs : Tendsto (fun r : ℝ ↦ r / C) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.id_def] using tendsto_id.atTop_mul_const (inv_pos.mpr hC)
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hp).comp hs)
  have hb : ∀ᶠ r in atTop, r ^ p * q r ≤
      (2 * C ^ p) * ((k r : ℝ) * q (C * (k r : ℝ) ^ (1 / p))) := by
    filter_upwards [eventually_gt_atTop 0, hk.eventually (eventually_ge_atTop 1)] with r hr hkr
    have hy : 0 < r / C := div_pos hr hC
    have hk0 : (1 : ℝ) ≤ k r := by exact_mod_cast hkr
    have hkle : (k r : ℝ) ≤ (r / C) ^ p := Nat.floor_le (Real.rpow_nonneg hy.le _)
    have hklt : (r / C) ^ p < (k r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcut : C * (k r : ℝ) ^ (1 / p) ≤ r := by
      have hh := Real.rpow_le_rpow (Nat.cast_nonneg (k r)) hkle (one_div_pos.mpr hp).le
      rw [← Real.rpow_mul hy.le, show p * (1 / p) = 1 by field_simp, Real.rpow_one] at hh
      exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (mul_div_cancel₀ r hC.ne')
    have hpow : r ^ p ≤ 2 * C ^ p * (k r : ℝ) := by
      have he : r ^ p = C ^ p * (r / C) ^ p := by
        rw [← Real.mul_rpow hC.le hy.le, mul_div_cancel₀ r hC.ne']
      rw [he]
      have hh : (r / C) ^ p ≤ 2 * (k r : ℝ) := by linarith
      calc
        _ ≤ C ^ p * (2 * (k r : ℝ)) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hC.le _)
        _ = _ := by ring
    calc
      r ^ p * q r ≤ (2 * C ^ p * (k r : ℝ)) * q (C * (k r : ℝ) ^ (1 / p)) :=
        mul_le_mul hpow (hq hcut) (hq0 _) (by positivity)
      _ = _ := by ring
  exact squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (hq0 r))
    hb (by simpa using (h.comp hk).const_mul (2 * C ^ p))

/-- The rescaled tail condition is necessary for convergence in probability of iid
power-normalized sums. -/
lemma tendsto_scaled_tail_of_tendstoInMeasure_iid_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) {Z : Ω → ℝ}
    (hlim : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop Z) :
    Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_tendstoInMeasure_iid_sum hX hind hid hlim
  have hconst := MeasureTheory.TendstoInMeasure.congr_right hc hlim
  have hcap := tendsto_symmetrized_capped_second_of_iid_sum hX hind hid hconst
  have hdisc := tendsto_nat_mul_tail_of_symmetrized_capped_second (hX 0)
    ((tendsto_rpow_atTop (one_div_pos.mpr hp)).comp tendsto_natCast_atTop_atTop)
    (by simpa only [Function.comp_def, neg_div, Real.rpow_neg (Nat.cast_nonneg _)] using hcap)
  exact tendsto_rpow_mul_of_nat_mul_rpow (antitone_measureReal_abs_lt P (X 0))
    (fun _ ↦ measureReal_nonneg) hp (by norm_num) hdisc

/-- Integrability and convergence in probability at an exponent greater than one
force zero mean, by comparison with the ordinary strong law. -/
lemma integral_eq_zero_of_tendstoInMeasure_iid_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 1 < p)
    (hint : Integrable (X 0) P) {Z : Ω → ℝ}
    (hlim : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop Z) :
    ∫ ω, X 0 ω ∂P = 0 := by
  obtain ⟨s, hs, hsa⟩ := hlim.exists_seq_tendsto_ae
  have hsl := Kallenberg.strongLaw_one_limit X hX hind hid hint
  obtain ⟨ω, hω, hωsl⟩ := (hsa.and hsl).exists
  have hp0 : 0 < p := zero_lt_one.trans hp
  have he : 0 < 1 - 1 / p := by
    have := (div_lt_one hp0).mpr hp
    linarith
  have hcoef : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hz := (hcoef.comp hs.tendsto_atTop).mul hω
  simp only [zero_mul] at hz
  have hz' : Tendsto (fun n ↦ (s n : ℝ)⁻¹ * ∑ k ∈ Finset.range (s n), X k ω)
      atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
    have hn0 : (0 : ℝ) < s n := by exact_mod_cast hn
    rw [Function.comp_apply, ← mul_assoc, ← Real.rpow_add hn0,
      show 1 / p - 1 + -1 / p = (-1 : ℝ) by ring, Real.rpow_neg_one]
  exact tendsto_nhds_unique (hωsl.comp hs.tendsto_atTop) hz'

/-- On a probability space, convergence in measure of constant functions implies
ordinary convergence of their values. -/
lemma tendsto_of_tendstoInMeasure_const
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} {b : ι → ℝ} {c : ℝ}
    (h : TendstoInMeasure P (fun i (_ : Ω) ↦ b i) l (fun _ ↦ c)) :
    Tendsto b l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (tendstoInMeasure_iff_dist.mp h ε hε).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))
  filter_upwards [hh] with i hi
  by_contra hn
  have he : {ω : Ω | ε ≤ dist (b i) c} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_of_not_gt hn
  rw [he, measure_univ] at hi
  exact lt_irrefl _ hi

/-- Under the exponent-one tail condition, convergence of the truncated means at
integer cutoffs extends to all real cutoffs. -/
lemma tendsto_truncated_mean_of_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X)
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X ω|}) atTop (𝓝 0))
    {c : ℝ} (hm : Tendsto (fun n : ℕ ↦ ∫ ω in {ω | |X ω| ≤ n}, X ω ∂P) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ ↦ ∫ ω in {ω | |X ω| ≤ r}, X ω ∂P) atTop (𝓝 c) := by
  let m : ℝ → ℝ := fun r ↦ ∫ ω in {ω | |X ω| ≤ r}, X ω ∂P
  have hs (r : ℝ) : MeasurableSet {ω | |X ω| ≤ r} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
  have hb : ∀ᶠ r : ℝ in atTop,
      |m r - m (⌊r⌋₊ : ℝ)| ≤ 2 * ((⌊r⌋₊ : ℝ) * P.real {ω | (⌊r⌋₊ : ℝ) < |X ω|}) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hkr : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
    have hk1 : (1 : ℝ) ≤ ⌊r⌋₊ := by
      have hh : (1 : ℕ) ≤ ⌊r⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hr)
      exact_mod_cast hh
    have hrk : r ≤ 2 * (⌊r⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one r]
    let A : Set Ω := {ω | |X ω| ≤ r} \ {ω | |X ω| ≤ (⌊r⌋₊ : ℝ)}
    have hdiff : m r - m (⌊r⌋₊ : ℝ) = ∫ ω in A, X ω ∂P := by
      apply (setIntegral_sdiff (hs _) ?_ (fun ω hω ↦ hω.trans hkr)).symm
      exact (integrable_indicator_iff (hs r)).mp (integrable_indicator_abs_le P X hX r)
    rw [hdiff, ← Real.norm_eq_abs]
    have hbound : ‖∫ ω in A, X ω ∂P‖ ≤ r * P.real A := by
      have hh := norm_integral_le_of_norm_le_const (μ := P.restrict A) (f := X) (C := r) (by
        filter_upwards [ae_restrict_mem ((hs r).diff (hs _))] with ω hω
        exact hω.1)
      simpa only [Measure.real, Measure.restrict_apply_univ] using hh
    have hsub : A ⊆ {ω | (⌊r⌋₊ : ℝ) < |X ω|} := by
      intro ω hω
      exact not_le.mp (show ¬ |X ω| ≤ (⌊r⌋₊ : ℝ) from hω.2)
    calc
      _ ≤ r * P.real A := hbound
      _ ≤ (2 * (⌊r⌋₊ : ℝ)) * P.real {ω | (⌊r⌋₊ : ℝ) < |X ω|} :=
        mul_le_mul hrk (measureReal_mono hsub) measureReal_nonneg (by positivity)
      _ = _ := by ring
  have htailNat := htail.comp (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))
  have hd : Tendsto (fun r ↦ m r - m (⌊r⌋₊ : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hb
      (by simpa only [mul_zero, Function.comp_def] using htailNat.const_mul 2)
  have hh := hd.add (hm.comp tendsto_nat_floor_atTop)
  simpa only [m, Function.comp_def, sub_add_cancel, zero_add] using hh

/-- Convergent iid sample averages have convergent truncated means, provided the
necessary tail condition holds. -/
lemma exists_tendsto_truncated_mean_of_tendstoInMeasure_iid_average
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0))
    {Z : Ω → ℝ} (hlim : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop Z) :
    ∃ c : ℝ, Tendsto (fun r : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ r}, X 0 ω ∂P) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_tendstoInMeasure_iid_sum hX hind hid hlim
  have hconst := MeasureTheory.TendstoInMeasure.congr_right hc hlim
  have hmain := tendstoInMeasure_iid_sum_sub_trunc_mean hX hind hid
    (p := 1) one_pos (by norm_num) (by simpa only [Real.rpow_one] using htail)
  simp only [div_one, Real.rpow_one, Real.rpow_neg_one] at hmain
  have hh := MeasureTheory.TendstoInMeasure.sub_real hconst hmain
  simp only [sub_sub_cancel, sub_zero] at hh
  have hdet := tendsto_of_tendstoInMeasure_const hh
  refine ⟨c, tendsto_truncated_mean_of_nat (hX 0) htail (hdet.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn : (n : ℝ) ≠ 0), one_mul]

end Kallenberg.Internal.LimitTheorems
