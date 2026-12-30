/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.ErgodicTheory.CouplingENNReal
public import Kallenberg.Internal.ErgodicTheory.SingularMeasureContactSet
public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields

/-! # The periodic measure on the half-line of a measure on the circle

A measure on the circle `ℝ/ℤ` is unrolled to a periodic measure on `[0, ∞)`. For a singular measure,
this gives the Lebesgue measure of the set of the contact times in one period. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The measurable equivalence between the circle `ℝ/ℤ` and the interval `(0, 1]`. -/
noncomputable def circleIocEquiv : UnitAddCircle ≃ᵐ ↥(Set.Ioc (0 : ℝ) (0 + 1)) :=
  AddCircle.measurableEquivIoc (T := (1 : ℝ)) 0

/-- The map from the circle to `(0, 1]` is measurable. -/
lemma measurable_circleIocEquiv : Measurable circleIocEquiv :=
  circleIocEquiv.measurable

/-- The translation by `n` of the interval `(0, 1]`, with values in `[0, ∞)`. -/
noncomputable def circleIocShift (n : ℕ) : ↥(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ≥0 :=
  fun x ↦ ((x : ℝ) + n).toNNReal

private lemma measurable_circleIocShift (n : ℕ) : Measurable (circleIocShift n) := by
  unfold circleIocShift
  exact continuous_real_toNNReal.measurable.comp
    (measurable_subtype_coe.add_const (n : ℝ))

private lemma circleIocShift_coe (n : ℕ) (x : ↥(Set.Ioc (0 : ℝ) (0 + 1))) :
    (circleIocShift n x : ℝ) = (x : ℝ) + n := by
  unfold circleIocShift
  exact Real.coe_toNNReal _ (add_nonneg x.2.1.le (Nat.cast_nonneg n))

private lemma range_circleIocShift (n : ℕ) :
    Set.range (circleIocShift n) = Set.Ioc (n : ℝ≥0) ((n : ℝ≥0) + 1) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, circleIocShift_coe]
      push_cast
      linarith [x.2.1]
    · rw [← NNReal.coe_le_coe, circleIocShift_coe]
      push_cast
      linarith [show (x : ℝ) ≤ 1 by simpa using x.2.2]
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨(y : ℝ) - n, ?_, ?_⟩, ?_⟩
    · linarith [show (n : ℝ) < (y : ℝ) by exact_mod_cast hlo]
    · linarith [show (y : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hhi]
    · apply NNReal.coe_injective
      rw [circleIocShift_coe]
      simp [sub_add_cancel]

/-- The periodic measure on `[0, ∞)` attached to a measure `μ` on the circle: on each interval
`(n, n + 1]` it is the image of `μ`. -/
noncomputable def circlePeriodMeasure (μ : Measure UnitAddCircle) : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ (μ.map circleIocEquiv).map (circleIocShift n)

private lemma circlePeriodMeasure_apply (μ : Measure UnitAddCircle) {B : Set ℝ≥0}
    (hB : MeasurableSet B) :
    circlePeriodMeasure μ B =
      ∑' n : ℕ, (μ.map circleIocEquiv) (circleIocShift n ⁻¹' B) := by
  unfold circlePeriodMeasure
  rw [Measure.sum_apply _ hB]
  exact tsum_congr fun n ↦ Measure.map_apply (measurable_circleIocShift n) hB

private lemma circleIocShift_mem_Ioc (n : ℕ) (x : ↥(Set.Ioc (0 : ℝ) (0 + 1))) :
    circleIocShift n x ∈ Set.Ioc (n : ℝ≥0) ((n : ℝ≥0) + 1) := by
  rw [← range_circleIocShift]
  exact Set.mem_range_self x

private lemma preimage_circleIocShift_Ioc_nat_eq_univ {n N : ℕ} (hn : n < N) :
    circleIocShift n ⁻¹' (Set.Ioc (0 : ℝ≥0) (N : ℝ≥0)) = Set.univ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_univ, iff_true]
  have hx := circleIocShift_mem_Ioc n x
  constructor
  · have : (0 : ℝ≥0) ≤ (n : ℝ≥0) := bot_le
    exact lt_of_le_of_lt this hx.1
  · exact hx.2.trans (by exact_mod_cast Nat.succ_le_of_lt hn)

private lemma preimage_circleIocShift_Ioc_nat_eq_empty {n N : ℕ} (hn : N ≤ n) :
    circleIocShift n ⁻¹' (Set.Ioc (0 : ℝ≥0) (N : ℝ≥0)) = ∅ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' := circleIocShift_mem_Ioc n x
  exact (not_lt_of_ge hn) (by exact_mod_cast (lt_of_lt_of_le hx'.1 hx.2))

private lemma circlePeriodMeasure_singleton_zero (μ : Measure UnitAddCircle) :
    circlePeriodMeasure μ ({0} : Set ℝ≥0) = 0 := by
  rw [circlePeriodMeasure_apply _ (measurableSet_singleton (0 : ℝ≥0))]
  have hzero : ∀ n : ℕ, (μ.map circleIocEquiv) (circleIocShift n ⁻¹' ({0} : Set ℝ≥0)) = 0 := by
    intro n
    have hpre : circleIocShift n ⁻¹' ({0} : Set ℝ≥0) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hpos : (0 : ℝ) < (circleIocShift n x : ℝ) := by
        rw [circleIocShift_coe]
        have hxpos : (0 : ℝ) < (x : ℝ) := x.2.1
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hval0 : (circleIocShift n x : ℝ) = 0 := by
        rw [hx]
        simp
      linarith
    rw [hpre, measure_empty]
  simp_rw [hzero]
  simp

private lemma circlePeriodMeasure_Ioc_nat (μ : Measure UnitAddCircle) (N : ℕ) :
    circlePeriodMeasure μ (Set.Ioc (0 : ℝ≥0) (N : ℝ≥0)) =
      (N : ℝ≥0∞) * μ Set.univ := by
  rw [circlePeriodMeasure_apply _ measurableSet_Ioc]
  have hterms : ∀ n : ℕ,
      (μ.map circleIocEquiv) (circleIocShift n ⁻¹' Set.Ioc (0 : ℝ≥0) (N : ℝ≥0)) =
        if n < N then μ Set.univ else 0 := by
    intro n
    by_cases hn : n < N
    · rw [ite_eq_left hn, preimage_circleIocShift_Ioc_nat_eq_univ hn,
        Measure.map_apply measurable_circleIocEquiv MeasurableSet.univ]
      simp
    · rw [ite_eq_right hn, preimage_circleIocShift_Ioc_nat_eq_empty (le_of_not_gt hn),
        measure_empty]
  simp_rw [hterms]
  rw [tsum_eq_sum (s := Finset.range N) (f := fun n : ℕ ↦ if n < N then μ Set.univ else 0)]
  · trans ∑ _b ∈ Finset.range N, μ Set.univ
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp [Finset.mem_range.mp hb]
    · simp [Finset.sum_const, nsmul_eq_mul]
  · intro b hb
    rw [Finset.mem_range] at hb
    simp [hb]

private lemma circlePeriodMeasure_Ioc_le (μ : Measure UnitAddCircle) (t : ℝ≥0) :
    circlePeriodMeasure μ (Set.Ioc 0 t) ≤
      ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0∞) * μ Set.univ := by
  rw [← circlePeriodMeasure_Ioc_nat μ (⌊t⌋₊ + 1)]
  refine measure_mono ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hlt : (t : ℝ≥0) < ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  exact hx.2.trans hlt.le

private lemma le_circlePeriodMeasure_Ioc (μ : Measure UnitAddCircle) (t : ℝ≥0) :
    (⌊t⌋₊ : ℝ≥0∞) * μ Set.univ ≤ circlePeriodMeasure μ (Set.Ioc 0 t) := by
  rw [← circlePeriodMeasure_Ioc_nat μ ⌊t⌋₊]
  refine measure_mono ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  exact hx.2.trans (Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ t))

/-- The periodic measure of a finite measure on the circle is finite on bounded sets. -/
lemma circlePeriodMeasure_isBoundedlyFinite (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite] :
    (circlePeriodMeasure μ).IsBoundedlyFinite := by
  have hμbf : μ.IsBoundedlyFinite := inferInstance
  have hc : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact hμbf.measure_lt_top_of_isBounded hb
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)).1 hB
  let r : ℝ := max R 0
  have hr0 : 0 ≤ r := le_max_right R 0
  have hRr : B ⊆ Metric.closedBall (0 : ℝ≥0) r :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  let ρ : ℝ≥0 := r.toNNReal
  set N : ℕ := ⌊ρ⌋₊ + 1
  have hρN : ρ < (N : ℝ≥0) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ρ
  have hsub : B ⊆ Set.Ioc (0 : ℝ≥0) (N : ℝ≥0) ∪ ({0} : Set ℝ≥0) := by
    intro x hx
    have hx' := hRr hx
    rw [NNReal.closedBall_zero_eq_Icc hr0] at hx'
    rcases eq_or_lt_of_le hx'.1 with h0 | hpos
    · exact Or.inr (by simp [← h0])
    · refine Or.inl ⟨hpos, ?_⟩
      exact hx'.2.trans hρN.le
  have hNfin : ((N : ℝ≥0∞) * μ Set.univ) < ∞ := ENNReal.mul_lt_top (by simp) hc
  have hle : circlePeriodMeasure μ B ≤
      circlePeriodMeasure μ (Set.Ioc (0 : ℝ≥0) (N : ℝ≥0)) +
        circlePeriodMeasure μ ({0} : Set ℝ≥0) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [circlePeriodMeasure_singleton_zero, add_zero, circlePeriodMeasure_Ioc_nat] at hle
  exact hle.trans_lt hNfin

private lemma circlePeriodMeasure_real_Ioc_bounds (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (t : ℝ≥0) :
    (⌊t⌋₊ : ℝ) * μ.real Set.univ ≤ (circlePeriodMeasure μ).real (Set.Ioc 0 t) ∧
      (circlePeriodMeasure μ).real (Set.Ioc 0 t) ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * μ.real Set.univ := by
  have hμbf : μ.IsBoundedlyFinite := inferInstance
  have hμfin : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact hμbf.measure_lt_top_of_isBounded hb
  have hRHS : ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0∞) * μ Set.univ ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) hμfin.ne
  have hPfin : circlePeriodMeasure μ (Set.Ioc 0 t) ≠ ∞ :=
    ne_top_of_le_ne_top hRHS (circlePeriodMeasure_Ioc_le μ t)
  constructor
  · have h := le_circlePeriodMeasure_Ioc μ t
    have h' := ENNReal.toReal_mono hPfin h
    rw [measureReal_def, measureReal_def]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h'
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using h'
  · have h := circlePeriodMeasure_Ioc_le μ t
    have h' := ENNReal.toReal_mono hRHS h
    rw [measureReal_def, measureReal_def]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h'
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using h'

private lemma tendsto_circlePeriodMeasure_real_Ioc_div (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite] :
    Tendsto (fun t : ℝ≥0 ↦ (circlePeriodMeasure μ).real (Set.Ioc 0 t) / (t : ℝ)) atTop
      (𝓝 (μ.real Set.univ)) := by
  let c : ℝ := μ.real Set.univ
  have hfloor_eq : ∀ t : ℝ≥0, ⌊(t : ℝ)⌋₊ = ⌊t⌋₊ := by
    intro t
    rw [Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ (t : ℝ))]
    constructor
    · have h := Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ t)
      exact_mod_cast h
    · have h := Nat.lt_floor_add_one t
      have h' : (t : ℝ) < (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast h
      exact h'
  have hfloor : Tendsto (fun t : ℝ≥0 ↦ (⌊t⌋₊ : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine h.congr' ?_
    filter_upwards with t
    simp [hfloor_eq t]
  have hfloor1 : Tendsto (fun t : ℝ≥0 ↦ ((⌊t⌋₊ + 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hsum := hfloor.add h1
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with t
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hlow : Tendsto (fun t : ℝ≥0 ↦ c * ((⌊t⌋₊ : ℝ) / (t : ℝ))) atTop (𝓝 c) := by
    simpa using hfloor.const_mul c
  have hup : Tendsto (fun t : ℝ≥0 ↦ c * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / (t : ℝ))) atTop (𝓝 c) := by
    simpa using hfloor1.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have hb := (circlePeriodMeasure_real_Ioc_bounds μ t).1
    have hb' : c * (⌊t⌋₊ : ℝ) ≤ (circlePeriodMeasure μ).real (Set.Ioc 0 t) := by
      simpa [c, mul_comm] using hb
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    calc c * ((⌊t⌋₊ : ℝ) / (t : ℝ)) = c * (⌊t⌋₊ : ℝ) / (t : ℝ) :=
          (mul_div_assoc _ _ _).symm
      _ ≤ (circlePeriodMeasure μ).real (Set.Ioc 0 t) / (t : ℝ) :=
          div_le_div_of_nonneg_right hb' htpos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have hb := (circlePeriodMeasure_real_Ioc_bounds μ t).2
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    calc (circlePeriodMeasure μ).real (Set.Ioc 0 t) / (t : ℝ)
        ≤ (((⌊t⌋₊ + 1 : ℕ) : ℝ) * μ.real Set.univ) / (t : ℝ) :=
          div_le_div_of_nonneg_right hb htpos.le
      _ = c * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / (t : ℝ)) := by
          rw [mul_comm (((⌊t⌋₊ + 1 : ℕ) : ℝ)) (μ.real Set.univ), ← mul_div_assoc]

private lemma circleIocShift_circle (n : ℕ) (x : ↥(Set.Ioc (0 : ℝ) (0 + 1))) :
    ((circleIocShift n x : ℝ) : UnitAddCircle) = ((x : ℝ) : UnitAddCircle) := by
  rw [circleIocShift_coe, AddCircle.coe_add]
  have hn : ((n : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨(n : ℤ), by simp⟩
  rw [hn, add_zero]

/-- The class of a point `x` of `(0, 1]` is sent to `x`. -/
lemma circleIocEquiv_coe_eq (x : ↥(Set.Ioc (0 : ℝ) (0 + 1))) :
    circleIocEquiv ((x : ℝ) : UnitAddCircle) = x := by
  change (AddCircle.equivIoc (1 : ℝ) 0) ((x : ℝ) : UnitAddCircle) = x
  exact AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) x.2

/-- The class of a real number `s` with `0 < s ≤ 1` is sent to `s`. -/
lemma circleIocEquiv_apply_of_mem {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    circleIocEquiv ((s : ℝ) : UnitAddCircle) = ⟨s, h0, by simpa using h1⟩ := by
  change (AddCircle.equivIoc (1 : ℝ) 0) ((s : ℝ) : UnitAddCircle) =
    ⟨s, h0, by simpa using h1⟩
  exact AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) (x := s) ⟨h0, by simpa using h1⟩

private lemma map_circleIocEquiv_apply (μ : Measure UnitAddCircle)
    {A : Set ↥(Set.Ioc (0 : ℝ) (0 + 1))} (hA : MeasurableSet A) :
    (μ.map circleIocEquiv) A = μ ((fun x : ↥(Set.Ioc (0 : ℝ) (0 + 1)) ↦ (x : UnitAddCircle)) '' A) := by
  rw [Measure.map_apply measurable_circleIocEquiv hA]
  congr 1
  ext y
  constructor
  · intro hy
    refine ⟨circleIocEquiv y, hy, ?_⟩
    change (((AddCircle.equivIoc (1 : ℝ) 0) y : ℝ) : UnitAddCircle) = y
    exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := y)
  · rintro ⟨x, hx, rfl⟩
    change circleIocEquiv ((x : ℝ) : UnitAddCircle) ∈ A
    rw [circleIocEquiv_coe_eq]
    exact hx

private lemma exists_nat_Ioc_of_pos {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, r ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
  let k : ℕ := ⌈r⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hr
  refine ⟨k - 1, ?_, ?_⟩
  · have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : 1 ≤ k := hk
      rw [Nat.cast_sub this]
      norm_num
    have hceil : (k : ℝ) < r + 1 := by simpa [k] using Nat.ceil_lt_add_one hr.le
    linarith
  · have hle : r ≤ (k : ℝ) := by simpa [k] using Nat.le_ceil r
    have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : 1 ≤ k := hk
      rw [Nat.cast_sub this]
      norm_num
    linarith

private lemma volume_preimage_addCircle_compl_inter_Ici_eq_zero {s : Set UnitAddCircle}
    (hs : MeasurableSet s) (hvol : volume sᶜ = 0) :
    volume ((fun r : ℝ ↦ (r : UnitAddCircle)) ⁻¹' sᶜ ∩ Set.Ici (0 : ℝ)) = 0 := by
  let q : ℝ → UnitAddCircle := fun r ↦ (r : UnitAddCircle)
  have hq : Measurable q := AddCircle.measurable_mk'
  have hU (n : ℕ) : volume (q ⁻¹' sᶜ ∩ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) = 0 := by
    have hmp := UnitAddCircle.measurePreserving_mk (n : ℝ)
    have hmeasB : MeasurableSet (q ⁻¹' sᶜ) := hs.compl.preimage hq
    have h := hmp.quasiMeasurePreserving.preimage_null hvol
    rw [Measure.restrict_apply hmeasB] at h
    simpa [Set.inter_comm] using h
  have hcover : q ⁻¹' sᶜ ∩ Set.Ici (0 : ℝ) ⊆ ({0} : Set ℝ) ∪
      ⋃ n : ℕ, q ⁻¹' sᶜ ∩ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
    rintro r ⟨hrs, hr0⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr0) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      obtain ⟨n, hn⟩ := exists_nat_Ioc_of_pos hpos
      exact Set.mem_iUnion.2 ⟨n, hrs, hn⟩
  have hnull : volume (({0} : Set ℝ) ∪
      ⋃ n : ℕ, q ⁻¹' sᶜ ∩ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨measure_singleton 0, measure_iUnion_null fun n ↦ hU n⟩
  exact measure_mono_null hcover hnull

private lemma circlePeriodMeasure_mutuallySingular (μ : Measure UnitAddCircle)
    (hsing : μ ⟂ₘ volume) :
    circlePeriodMeasure μ ⟂ₘ lebesgueNNReal := by
  obtain ⟨s, hs, hμs, hvols⟩ := hsing
  let qNN : ℝ≥0 → UnitAddCircle := fun x ↦ ((x : ℝ) : UnitAddCircle)
  have hqNN : Measurable qNN := AddCircle.measurable_mk'.comp measurable_subtype_coe
  let T : Set ℝ≥0 := qNN ⁻¹' s
  have hTmeas : MeasurableSet T := hs.preimage hqNN
  refine ⟨T, hTmeas, ?_, ?_⟩
  · rw [circlePeriodMeasure_apply _ hTmeas]
    have hterm : ∀ n : ℕ, (μ.map circleIocEquiv) (circleIocShift n ⁻¹' T) = 0 := by
      intro n
      have hpre : circleIocShift n ⁻¹' T = circleIocEquiv '' s := by
        ext x
        constructor
        · intro hx
          refine ⟨((x : ℝ) : UnitAddCircle), ?_, ?_⟩
          · have hx' : qNN (circleIocShift n x) ∈ s := hx
            simpa [qNN, circleIocShift_circle n x] using hx'
          · exact circleIocEquiv_coe_eq x
        · rintro ⟨y, hy, rfl⟩
          change qNN (circleIocShift n (circleIocEquiv y)) ∈ s
          have h1 : qNN (circleIocShift n (circleIocEquiv y)) = y := by
            have hshift := circleIocShift_circle n (circleIocEquiv y)
            have hcoe : ((circleIocEquiv y : ℝ) : UnitAddCircle) = y := by
              change (((AddCircle.equivIoc (1 : ℝ) 0) y : ℝ) : UnitAddCircle) = y
              exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := y)
            simp [qNN, hshift, hcoe]
          rw [h1]
          exact hy
      rw [hpre]
      have hImgMeas : MeasurableSet (circleIocEquiv '' s) :=
        circleIocEquiv.measurableEmbedding.measurableSet_image.mpr hs
      rw [Measure.map_apply measurable_circleIocEquiv hImgMeas,
        Set.preimage_image_eq s circleIocEquiv.injective]
      exact hμs
    simp_rw [hterm]
    simp
  · rw [lebesgueNNReal, Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply]
    refine measure_mono_null ?_ (volume_preimage_addCircle_compl_inter_Ici_eq_zero hs hvols)
    rintro r ⟨x, hx, rfl⟩
    refine ⟨?_, x.2⟩
    have hx' : ¬ qNN x ∈ s := by simpa [T] using hx
    simpa [qNN] using hx'

/-- For `0 < θ ≤ 1` and `u ≤ 1`, the mass of `(θ, θ + u]` for the periodic measure is the mass of
its image in the circle. -/
lemma circlePeriodMeasure_Ioc_of_le_one (μ : Measure UnitAddCircle) {θ u : ℝ≥0}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hu1 : u ≤ 1) :
    circlePeriodMeasure μ (Set.Ioc θ (θ + u)) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (θ : ℝ) ((θ : ℝ) + u)) := by
  let A0 : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) :=
    {x | (θ : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (θ : ℝ) + (u : ℝ)}
  let A1 : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) :=
    {x | (x : ℝ) ≤ (θ : ℝ) + (u : ℝ) - 1}
  have hpre0 : circleIocShift 0 ⁻¹' (Set.Ioc θ (θ + u)) = A0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, A0, Set.mem_ofPred_eq]
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    simp only [circleIocShift_coe]
    push_cast
    ring_nf
  have hpre1 : circleIocShift 1 ⁻¹' (Set.Ioc θ (θ + u)) = A1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, A1, Set.mem_ofPred_eq]
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    simp only [circleIocShift_coe]
    push_cast
    have hx0 : (0 : ℝ) < (x : ℝ) := x.2.1
    have hθ1r : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
    constructor
    · intro h
      linarith
    · intro h
      constructor <;> linarith
  have hpre_ge2 : ∀ n : ℕ, 2 ≤ n →
      circleIocShift n ⁻¹' (Set.Ioc θ (θ + u)) = ∅ := by
    intro n hn
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' := circleIocShift_mem_Ioc n x
    have h2n : (2 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    have hθu2 : (θ + u : ℝ≥0) ≤ 2 := by
      have : (θ : ℝ≥0) ≤ 1 := hθ1
      have : (u : ℝ≥0) ≤ 1 := hu1
      calc θ + u ≤ 1 + 1 := add_le_add hθ1 hu1
        _ = 2 := by norm_num
    have hle : circleIocShift n x ≤ (2 : ℝ≥0) := hx.2.trans hθu2
    exact (not_lt_of_ge h2n) (lt_of_lt_of_le hx'.1 hle)
  have hA0_meas : MeasurableSet A0 := by
    have h1 : MeasurableSet {x : ℝ | (θ : ℝ) < x} := measurableSet_Ioi
    have h2 : MeasurableSet {x : ℝ | x ≤ (θ : ℝ) + (u : ℝ)} := measurableSet_Iic
    exact (h1.inter h2).preimage (measurable_subtype_coe (p := fun x : ℝ ↦ x ∈ Set.Ioc (0:ℝ) (0+1)))
  have hA1_meas : MeasurableSet A1 := by
    have h1 : MeasurableSet {x : ℝ | x ≤ (θ : ℝ) + (u : ℝ) - 1} := measurableSet_Iic
    exact h1.preimage (measurable_subtype_coe (p := fun x : ℝ ↦ x ∈ Set.Ioc (0:ℝ) (0+1)))
  have hA12_disj : Disjoint A0 A1 := by
    refine Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    have hu1r : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
    have hx0' : (θ : ℝ) < (x : ℝ) := hx0.1
    have hx1' : (x : ℝ) ≤ (θ : ℝ) + (u : ℝ) - 1 := hx1
    linarith
  have hAunion : A0 ∪ A1 =
      circleIocEquiv '' ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (θ : ℝ) ((θ : ℝ) + u)) := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · refine ⟨((x : ℝ) : UnitAddCircle), ?_, circleIocEquiv_coe_eq x⟩
        exact ⟨(x : ℝ), ⟨hx.1, hx.2⟩, rfl⟩
      · refine ⟨((((x : ℝ) + 1 : ℝ)) : UnitAddCircle), ?_, ?_⟩
        · refine ⟨(x : ℝ) + 1, ⟨?_, ?_⟩, rfl⟩
          · have hx0 : (0 : ℝ) < (x : ℝ) := x.2.1
            have hθ1r : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
            linarith
          · have hxval : (x : ℝ) ≤ (θ : ℝ) + (u : ℝ) - 1 := hx
            linarith
        · have h := AddCircle.coe_add_period (p := (1 : ℝ)) (x := (x : ℝ))
          rw [h]
          exact circleIocEquiv_coe_eq x
    · rintro ⟨y, ⟨s, hs, rfl⟩, hxeq⟩
      have hsθ : (θ : ℝ) < s := hs.1
      have hsu : s ≤ (θ : ℝ) + (u : ℝ) := hs.2
      have hs0 : (0 : ℝ) < s := lt_trans (by exact_mod_cast hθ0) hsθ
      have hu1r : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
      have hθ1r : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
      rw [← hxeq]
      by_cases hs1 : s ≤ 1
      · left
        rw [circleIocEquiv_apply_of_mem hs0 hs1]
        exact ⟨hsθ, hsu⟩
      · right
        have hs1' : 1 < s := lt_of_not_ge hs1
        have hs'0 : (0 : ℝ) < s - 1 := by linarith
        have hs'1 : s - 1 ≤ 1 := by linarith
        have hqx : ((s : ℝ) : UnitAddCircle) = ((s - 1 : ℝ) : UnitAddCircle) := by
          rw [← AddCircle.coe_add_period (p := (1 : ℝ)) (x := s - 1), sub_add_cancel]
        change circleIocEquiv ((s : ℝ) : UnitAddCircle) ∈ A1
        rw [hqx, circleIocEquiv_apply_of_mem hs'0 hs'1]
        exact (by linarith : s - 1 ≤ (θ : ℝ) + (u : ℝ) - 1)
  have hμunion : (μ.map circleIocEquiv) (A0 ∪ A1) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (θ : ℝ) ((θ : ℝ) + u)) := by
    rw [hAunion]
    have hmeas : MeasurableSet (circleIocEquiv ''
        ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (θ : ℝ) ((θ : ℝ) + u))) := by
      rw [← hAunion]
      exact hA0_meas.union hA1_meas
    rw [Measure.map_apply measurable_circleIocEquiv hmeas]
    rw [Set.preimage_image_eq _ circleIocEquiv.injective]
  have hμsum : (μ.map circleIocEquiv) (circleIocShift 0 ⁻¹' Set.Ioc θ (θ + u)) +
      (μ.map circleIocEquiv) (circleIocShift 1 ⁻¹' Set.Ioc θ (θ + u)) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (θ : ℝ) ((θ : ℝ) + u)) := by
    rw [hpre0, hpre1, ← hμunion]
    exact (measure_union hA12_disj hA1_meas).symm
  rw [circlePeriodMeasure_apply _ measurableSet_Ioc]
  have hsum : (∑' n : ℕ, (μ.map circleIocEquiv) (circleIocShift n ⁻¹' Set.Ioc θ (θ + u))) =
      (μ.map circleIocEquiv) (circleIocShift 0 ⁻¹' Set.Ioc θ (θ + u)) +
      (μ.map circleIocEquiv) (circleIocShift 1 ⁻¹' Set.Ioc θ (θ + u)) := by
    rw [tsum_eq_sum (s := Finset.range 2) (f := fun n : ℕ ↦
      (μ.map circleIocEquiv) (circleIocShift n ⁻¹' Set.Ioc θ (θ + u)))]
    · simp [Finset.sum_range_succ]
    · intro b hb
      rw [Finset.mem_range] at hb
      have hb2 : 2 ≤ b := Nat.le_of_not_gt hb
      rw [hpre_ge2 b hb2, measure_empty]
  rw [hsum, hμsum]

private lemma measurableSet_circle_image_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasurableSet ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc a b) := by
  let A : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) := {x | (x : ℝ) ∈ Set.Ioc a b}
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_subtype_coe
  have hS : ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc a b) =
      circleIocEquiv.symm '' A := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := lt_of_le_of_lt ha hs.1
      have hs1 : s ≤ 1 := hs.2.trans hb
      refine ⟨⟨s, hs0, by simpa using hs1⟩, hs, ?_⟩
      have h := circleIocEquiv_apply_of_mem hs0 hs1
      have h2 : circleIocEquiv.symm (⟨s, hs0, by simpa using hs1⟩) =
          circleIocEquiv.symm (circleIocEquiv ((s:ℝ):UnitAddCircle)) := by rw [h]
      rw [h2, MeasurableEquiv.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : ℝ) ∈ Set.Ioc a b := hx
      have hx0 : 0 < (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := by simpa using x.2.2
      refine ⟨(x : ℝ), hx', ?_⟩
      have h := circleIocEquiv_apply_of_mem hx0 hx1
      have h2 : circleIocEquiv ((x : ℝ) : UnitAddCircle) = x := by
        simpa using h
      have h3 := congrArg circleIocEquiv.symm h2
      simpa using h3
  rw [hS]
  exact circleIocEquiv.symm.measurableEmbedding.measurableSet_image.mpr hA

/-- The image of `(0, 1]` is the whole circle. -/
lemma circle_image_Ioc_zero_one :
    ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (0 : ℝ) 1) = Set.univ := by
  ext y
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  let x : ↥(Set.Ioc (0 : ℝ) (0 + 1)) := circleIocEquiv y
  refine ⟨(x : ℝ), ?_, ?_⟩
  · refine ⟨x.2.1, ?_⟩
    simpa using x.2.2
  · change (((circleIocEquiv y : ℝ) : UnitAddCircle)) = y
    change (((AddCircle.equivIoc (1 : ℝ) 0) y : ℝ) : UnitAddCircle) = y
    exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := y)

private lemma circlePeriodMeasure_Ioc_subset_unit (μ : Measure UnitAddCircle) {a b : ℝ≥0}
    (h : b ≤ 1) :
    circlePeriodMeasure μ (Set.Ioc a b) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (a : ℝ) (b : ℝ)) := by
  let A : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) := {x | (a : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)}
  have hA : MeasurableSet A := by
    exact (measurableSet_Ioi.inter measurableSet_Iic).preimage measurable_subtype_coe
  have hpre0 : circleIocShift 0 ⁻¹' (Set.Ioc a b) = A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, A, Set.mem_ofPred_eq]
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    simp only [circleIocShift_coe]
    push_cast
    ring_nf
  have hpre_ge1 : ∀ n : ℕ, 1 ≤ n → circleIocShift n ⁻¹' (Set.Ioc a b) = ∅ := by
    intro n hn
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' := circleIocShift_mem_Ioc n x
    have h1n : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    have hb1 : (b : ℝ≥0) ≤ 1 := h
    have hle : circleIocShift n x ≤ 1 := hx.2.trans hb1
    have hnlt : (n : ℝ≥0) < 1 := lt_of_lt_of_le hx'.1 hle
    exact (not_lt_of_ge h1n) hnlt
  have hmap : (μ.map circleIocEquiv) A =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (a : ℝ) (b : ℝ)) := by
    rw [map_circleIocEquiv_apply μ hA]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : ℝ), ⟨hx.1, hx.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := lt_of_le_of_lt a.2 hs.1
      have hs1 : s ≤ 1 := hs.2.trans h
      refine ⟨⟨s, hs0, by simpa using hs1⟩, ?_, rfl⟩
      exact hs
  rw [circlePeriodMeasure_apply _ measurableSet_Ioc]
  have htsum : (∑' n : ℕ, (μ.map circleIocEquiv) (circleIocShift n ⁻¹' Set.Ioc a b)) =
      (μ.map circleIocEquiv) (circleIocShift 0 ⁻¹' Set.Ioc a b) := by
    rw [tsum_eq_sum (s := {0}) (f := fun n : ℕ ↦
      (μ.map circleIocEquiv) (circleIocShift n ⁻¹' Set.Ioc a b))]
    · simp
    · intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      rw [hpre_ge1 n hn1, measure_empty]
  rw [htsum, hpre0, hmap]

private lemma circlePeriodMeasure_Ioc_shift_nat (μ : Measure UnitAddCircle) (n : ℕ) {a b : ℝ≥0}
    (h : b ≤ 1) :
    circlePeriodMeasure μ (Set.Ioc ((n : ℝ≥0) + a) ((n : ℝ≥0) + b)) =
      circlePeriodMeasure μ (Set.Ioc a b) := by
  let A : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) :=
    {x | (a : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)}
  have hA : MeasurableSet A :=
    (measurableSet_Ioi.inter measurableSet_Iic).preimage measurable_subtype_coe
  have hpre_shift (k : ℕ) :
      circleIocShift k ⁻¹' Set.Ioc ((n : ℝ≥0) + a) ((n : ℝ≥0) + b) =
        if k = n then A else ∅ := by
    by_cases hkn : k = n
    · rw [ite_eq_left hkn]
      subst k
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, A, Set.mem_ofPred_eq]
      rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
      simp only [circleIocShift_coe]
      push_cast
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    · rw [ite_eq_right hkn]
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' := circleIocShift_mem_Ioc k x
      rcases lt_or_gt_of_ne hkn with hlt | hgt
      · -- k < n
        have hk1 : (k : ℝ≥0) + 1 ≤ (n : ℝ≥0) := by
          have : k + 1 ≤ n := Nat.succ_le_of_lt hlt
          exact_mod_cast this
        have hle : circleIocShift k x ≤ (n : ℝ≥0) := hx'.2.trans hk1
        have hlo : (n : ℝ≥0) ≤ (n : ℝ≥0) + a := le_add_right le_rfl
        have : (n : ℝ≥0) + a < circleIocShift k x := hx.1
        exact not_lt_of_ge (hle.trans hlo) this
      · -- n < k
        have hk1 : (n : ℝ≥0) + 1 ≤ (k : ℝ≥0) := by
          have : n + 1 ≤ k := Nat.succ_le_of_lt hgt
          exact_mod_cast this
        have hb1 : (n : ℝ≥0) + b ≤ (n : ℝ≥0) + 1 := add_le_add (le_refl (n : ℝ≥0)) h
        have hle : (n : ℝ≥0) + b ≤ (k : ℝ≥0) := hb1.trans hk1
        have : (k : ℝ≥0) < circleIocShift k x := hx'.1
        have : (n : ℝ≥0) + b < circleIocShift k x := lt_of_le_of_lt hle this
        exact not_lt_of_ge hx.2 this
  have hpre0 : circleIocShift 0 ⁻¹' (Set.Ioc a b) = A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, A, Set.mem_ofPred_eq]
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    simp only [circleIocShift_coe]
    push_cast
    ring_nf
  rw [circlePeriodMeasure_apply _ measurableSet_Ioc,
      circlePeriodMeasure_apply _ measurableSet_Ioc]
  have hsum1 : (∑' k : ℕ, (μ.map circleIocEquiv)
      (circleIocShift k ⁻¹' Set.Ioc ((n : ℝ≥0) + a) ((n : ℝ≥0) + b))) =
      (μ.map circleIocEquiv) A := by
    have hterm : ∀ k : ℕ, (μ.map circleIocEquiv)
        (circleIocShift k ⁻¹' Set.Ioc ((n : ℝ≥0) + a) ((n : ℝ≥0) + b)) =
        if k = n then (μ.map circleIocEquiv) A else 0 := by
      intro k
      rw [hpre_shift k]
      by_cases hk : k = n <;> simp [hk]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := {n}) (f := fun k : ℕ ↦
      if k = n then (μ.map circleIocEquiv) A else 0)]
    · simp
    · intro k hk
      have hkn : ¬ k = n := by simpa using hk
      simp [hkn]
  have hsum2 : (∑' k : ℕ, (μ.map circleIocEquiv) (circleIocShift k ⁻¹' Set.Ioc a b)) =
      (μ.map circleIocEquiv) A := by
    have hterm : ∀ k : ℕ, (μ.map circleIocEquiv) (circleIocShift k ⁻¹' Set.Ioc a b) =
        if k = 0 then (μ.map circleIocEquiv) A else 0 := by
      intro k
      by_cases hk : k = 0
      · subst k
        simp [hpre0]
      · simp only [hk, ite_false]
        have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
        have hpre : circleIocShift k ⁻¹' (Set.Ioc a b) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro hx
          have hx' := circleIocShift_mem_Ioc k x
          have h1k : (1 : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hk1
          have hle : circleIocShift k x ≤ 1 := hx.2.trans h
          exact (not_lt_of_ge h1k) (lt_of_lt_of_le hx'.1 hle)
        rw [hpre, measure_empty]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := {0}) (f := fun k : ℕ ↦
      if k = 0 then (μ.map circleIocEquiv) A else 0)]
    · simp
    · intro k hk
      have hk0 : ¬ k = 0 := by simpa using hk
      simp [hk0]
  rw [hsum1, hsum2]

/-- Every interval `(x, x + 1]` has the total mass of `μ` for the periodic measure. -/
lemma circlePeriodMeasure_Ioc_add_one (μ : Measure UnitAddCircle) (x : ℝ≥0) :
    circlePeriodMeasure μ (Set.Ioc x (x + 1)) = μ Set.univ := by
  let n : ℕ := ⌊x⌋₊
  let r : ℝ≥0 := x - (n : ℝ≥0)
  have hnx : (n : ℝ≥0) ≤ x := Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ x)
  have hxeq : x = (n : ℝ≥0) + r := by
    dsimp [r]
    rw [add_comm, tsub_add_cancel_of_le hnx]
  have hxlt : x < (n : ℝ≥0) + 1 := by
    simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hr1 : r < 1 := by
    dsimp [r]
    refine (tsub_lt_iff_right hnx).2 ?_
    simpa [add_comm] using hxlt
  have hsplit : Set.Ioc x (x + 1) =
      Set.Ioc ((n : ℝ≥0) + r) ((n : ℝ≥0) + 1) ∪
        Set.Ioc ((n : ℝ≥0) + 1) ((n : ℝ≥0) + 1 + r) := by
    have hx1' : (n : ℝ≥0) + r + 1 = (n : ℝ≥0) + 1 + r := by ring
    rw [hxeq, hx1']
    ext y
    simp only [Set.mem_Ioc, Set.mem_union]
    have hlt : (n : ℝ≥0) + r < (n : ℝ≥0) + 1 := by
      simpa [add_comm] using add_lt_add_left hr1 (n : ℝ≥0)
    constructor
    · intro hy
      rcases le_or_gt y ((n : ℝ≥0) + 1) with hle | hgt
      · exact Or.inl ⟨hy.1, hle⟩
      · exact Or.inr ⟨hgt, hy.2⟩
    · rintro (hy | hy)
      · exact ⟨hy.1, hy.2.trans (le_add_of_nonneg_right r.2)⟩
      · exact ⟨hlt.trans hy.1, hy.2⟩
  have hPsplit : circlePeriodMeasure μ (Set.Ioc x (x + 1)) =
      circlePeriodMeasure μ (Set.Ioc ((n : ℝ≥0) + r) ((n : ℝ≥0) + 1)) +
      circlePeriodMeasure μ (Set.Ioc ((n : ℝ≥0) + 1) ((n : ℝ≥0) + 1 + r)) := by
    rw [hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hP1 : circlePeriodMeasure μ (Set.Ioc ((n : ℝ≥0) + r) ((n : ℝ≥0) + 1)) =
      circlePeriodMeasure μ (Set.Ioc r 1) :=
    circlePeriodMeasure_Ioc_shift_nat μ n (a := r) (b := 1) le_rfl
  have hP2 : circlePeriodMeasure μ (Set.Ioc ((n : ℝ≥0) + 1) ((n : ℝ≥0) + 1 + r)) =
      circlePeriodMeasure μ (Set.Ioc 0 r) := by
    have h := circlePeriodMeasure_Ioc_shift_nat μ (n + 1) (a := (0 : ℝ≥0)) (b := r) hr1.le
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  have hS0 : circlePeriodMeasure μ (Set.Ioc 0 r) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (0 : ℝ) (r : ℝ)) :=
    circlePeriodMeasure_Ioc_subset_unit μ (a := (0 : ℝ≥0)) (b := r) hr1.le
  have hS1 : circlePeriodMeasure μ (Set.Ioc r 1) =
      μ ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (r : ℝ) 1) :=
    circlePeriodMeasure_Ioc_subset_unit μ (a := r) (b := (1 : ℝ≥0)) le_rfl
  let S0 : Set UnitAddCircle := (fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (0 : ℝ) (r : ℝ)
  let S1 : Set UnitAddCircle := (fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (r : ℝ) 1
  have hS0_meas : MeasurableSet S0 :=
    measurableSet_circle_image_Ioc (by positivity) hr1.le
  have hS1_meas : MeasurableSet S1 :=
    measurableSet_circle_image_Ioc r.2 le_rfl
  have hdisj : Disjoint S0 S1 := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨s0, hs0, rfl⟩ ⟨s1, hs1, hq⟩
    have hmem0 : s0 ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
      ⟨hs0.1, by simpa using hs0.2.trans hr1.le⟩
    have hmem1 : s1 ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
      ⟨lt_of_le_of_lt r.2 hs1.1, by simpa using hs1.2⟩
    have heq : s0 = s1 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc hmem0 hmem1).mp hq.symm
    linarith [hs0.2, hs1.1, heq]
  have hS_union : S0 ∪ S1 = Set.univ := by
    have hu : Set.Ioc (0 : ℝ) (r : ℝ) ∪ Set.Ioc (r : ℝ) 1 = Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_union_Ioc_eq_Ioc r.2 hr1.le
    calc S0 ∪ S1 = (fun s : ℝ ↦ (s : UnitAddCircle)) ''
          (Set.Ioc (0 : ℝ) (r : ℝ) ∪ Set.Ioc (r : ℝ) 1) := by
          dsimp [S0, S1]
          rw [Set.image_union]
      _ = (fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Ioc (0 : ℝ) 1 := by rw [hu]
      _ = Set.univ := circle_image_Ioc_zero_one
  have hPadd : circlePeriodMeasure μ (Set.Ioc r 1) +
      circlePeriodMeasure μ (Set.Ioc 0 r) = μ Set.univ := by
    rw [hS1, hS0]
    change μ S1 + μ S0 = μ Set.univ
    rw [add_comm, ← measure_union hdisj hS1_meas, hS_union]
  rw [hPsplit, hP1, hP2, hPadd]

private lemma lebesgueNNReal_image_add (S : Set ℝ≥0) (t : ℝ≥0) :
    lebesgueNNReal ((fun x : ℝ≥0 ↦ x + t) '' S) = lebesgueNNReal S := by
  have hsub : ((fun x : ℝ≥0 ↦ x + t) '' S : Set ℝ≥0) ⊆ Set.Ici t := by
    rintro _ ⟨x, _, rfl⟩
    exact (le_add_self : t ≤ x + t)
  rw [← Set.inter_eq_left.2 hsub, ← lebesgueNNReal_preimage_add]
  congr 1
  ext s
  simp

private lemma circlePeriodMeasure_Ioc_period (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (x : ℝ≥0) :
    (circlePeriodMeasure μ).real (Set.Ioc 0 (x + 1)) =
      (circlePeriodMeasure μ).real (Set.Ioc 0 x) + μ.real Set.univ := by
  let P := circlePeriodMeasure μ
  have hPbf : P.IsBoundedlyFinite := circlePeriodMeasure_isBoundedlyFinite μ
  have hmu_fin : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  have hPx_fin : P (Set.Ioc 0 x) < ∞ := by
    refine (circlePeriodMeasure_Ioc_le μ x).trans_lt ?_
    have hRHS : ((⌊x⌋₊ + 1 : ℕ) : ℝ≥0∞) * μ Set.univ < ∞ :=
      ENNReal.mul_lt_top (by simp) hmu_fin
    exact hRHS
  have hsplit : Set.Ioc 0 (x + 1) = Set.Ioc 0 x ∪ Set.Ioc x (x + 1) := by
    symm
    exact Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ x) (le_add_of_nonneg_right (zero_le_one : (0 : ℝ≥0) ≤ 1))
  have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioc x (x + 1)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hmeas : P (Set.Ioc 0 (x + 1)) =
      P (Set.Ioc 0 x) + P (Set.Ioc x (x + 1)) := by
    rw [hsplit, measure_union hdisj measurableSet_Ioc]
  have hseg : P (Set.Ioc x (x + 1)) = μ Set.univ := circlePeriodMeasure_Ioc_add_one μ x
  have hENN : P (Set.Ioc 0 (x + 1)) = P (Set.Ioc 0 x) + μ Set.univ := by
    rw [hmeas, hseg]
  have hPx1_fin : P (Set.Ioc 0 (x + 1)) < ∞ := by
    rw [hENN]
    exact ENNReal.add_lt_top.2 ⟨hPx_fin, hmu_fin⟩
  rw [measureReal_def, measureReal_def, measureReal_def, hENN]
  rw [ENNReal.toReal_add hPx_fin.ne hmu_fin.ne]

/-- The mass of `(s, s + u]` for the periodic measure, as a difference of two masses of intervals
from `0`. -/
lemma circlePeriodMeasure_real_Ioc_sub (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (s u : ℝ≥0) :
    (circlePeriodMeasure μ).real (Set.Ioc 0 (s + u)) -
      (circlePeriodMeasure μ).real (Set.Ioc 0 s) =
        (circlePeriodMeasure μ).real (Set.Ioc s (s + u)) := by
  let P := circlePeriodMeasure μ
  have hPbf : P.IsBoundedlyFinite := circlePeriodMeasure_isBoundedlyFinite μ
  have h1 : P (Set.Ioc 0 (s + u)) < ∞ :=
    hPbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 (s + u))
  have h2 : P (Set.Ioc 0 s) < ∞ :=
    hPbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 s)
  have h3 : P (Set.Ioc s (s + u)) < ∞ :=
    hPbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc s (s + u))
  have hunion : Set.Ioc 0 s ∪ Set.Ioc s (s + u) = Set.Ioc 0 (s + u) :=
    Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ s) (le_add_right le_rfl)
  have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s (s + u)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hsum : P (Set.Ioc 0 (s + u)) = P (Set.Ioc 0 s) + P (Set.Ioc s (s + u)) := by
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  have hreal : P.real (Set.Ioc 0 (s + u)) =
      P.real (Set.Ioc 0 s) + P.real (Set.Ioc s (s + u)) := by
    rw [measureReal_def, measureReal_def, measureReal_def, hsum,
      ENNReal.toReal_add h2.ne h3.ne]
  linarith

private lemma circlePeriodMeasure_contact_measure_lt (μ : Measure UnitAddCircle)
    [μ.IsBoundedlyFinite] (hsing : μ ⟂ₘ volume) (r : ℝ) (hr : 0 < r)
    (hcr : μ Set.univ < ENNReal.ofReal r) :
    lebesgueNNReal {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
        ENNReal.ofReal (r * (u : ℝ))} =
      ENNReal.ofReal (1 - μ.real Set.univ / r) := by
  let P := circlePeriodMeasure μ
  have hPbf : P.IsBoundedlyFinite := circlePeriodMeasure_isBoundedlyFinite μ
  have hPsing : P ⟂ₘ lebesgueNNReal := circlePeriodMeasure_mutuallySingular μ hsing
  have hmu_fin : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  let D : Set ℝ≥0 := {s | ∀ u : ℝ≥0, P.real (Set.Ioc 0 (s + u)) - P.real (Set.Ioc 0 s) ≤ r * u}
  have hDmeas : MeasurableSet D := measurableSet_contact (μ := P) hPbf hr.le
  have hDperiod : ∀ s : ℝ≥0, s ∈ D ↔ s + 1 ∈ D := by
    intro s
    have hc := circlePeriodMeasure_Ioc_period μ
    simp only [D, Set.mem_ofPred_eq]
    constructor <;> intro h u
    · have hh := h u
      have h1 := hc (s + u)
      have h2 := hc s
      have heq : (s + 1) + u = (s + u) + 1 := by ac_rfl
      rw [heq, h1, h2]
      linarith
    · have hh := h u
      have h1 := hc (s + u)
      have h2 := hc s
      have heq : (s + 1) + u = (s + u) + 1 := by ac_rfl
      rw [heq, h1, h2] at hh
      linarith
  have hDshift : ∀ (N : ℕ) (s : ℝ≥0), s + (N : ℝ≥0) ∈ D ↔ s ∈ D := by
    intro N
    induction N with
    | zero => intro s; simp
    | succ N ih =>
      intro s
      have hstep : s + ((N + 1 : ℕ) : ℝ≥0) = (s + (N : ℝ≥0)) + 1 := by
        push_cast; ring
      rw [hstep, ← hDperiod (s + (N : ℝ≥0)), ih s]
  have hVnat : ∀ N : ℕ, lebesgueNNReal (D ∩ Set.Ioc 0 (N : ℝ≥0)) =
      (N : ℝ≥0∞) * lebesgueNNReal (D ∩ Set.Ioc 0 1) := by
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      have hsplit_union : Set.Ioc 0 ((N : ℝ≥0) + 1) =
          Set.Ioc 0 (N : ℝ≥0) ∪ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1) :=
        (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ (N : ℝ≥0))
          (le_add_of_nonneg_right (zero_le_one : (0 : ℝ≥0) ≤ 1))).symm
      have hsplit : D ∩ Set.Ioc 0 ((N : ℝ≥0) + 1) =
          (D ∩ Set.Ioc 0 (N : ℝ≥0)) ∪ (D ∩ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1)) := by
        rw [hsplit_union, Set.inter_union_distrib_left]
      have hdisj : Disjoint (D ∩ Set.Ioc 0 (N : ℝ≥0))
          (D ∩ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1)) :=
        (Set.Ioc_disjoint_Ioc_of_le le_rfl).mono Set.inter_subset_right Set.inter_subset_right
      have hmeas2 : MeasurableSet (D ∩ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1)) :=
        hDmeas.inter measurableSet_Ioc
      have hshiftseg : D ∩ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1) =
          (fun x : ℝ≥0 ↦ x + (N : ℝ≥0)) '' (D ∩ Set.Ioc 0 1) := by
        ext y
        constructor
        · rintro ⟨hyD, hyIoc⟩
          have hyN : (N : ℝ≥0) ≤ y := hyIoc.1.le
          refine ⟨y - (N : ℝ≥0), ⟨?_, ?_⟩, ?_⟩
          · have hyD' : (y - (N : ℝ≥0)) + (N : ℝ≥0) ∈ D := by
              rw [tsub_add_cancel_of_le hyN]
              exact hyD
            exact (hDshift N (y - (N : ℝ≥0))).1 hyD'
          · constructor
            · exact tsub_pos_of_lt hyIoc.1
            · exact tsub_le_iff_right.2 (by simpa [add_comm] using hyIoc.2)
          · exact tsub_add_cancel_of_le hyN
        · rintro ⟨x, ⟨hxD, hxIoc⟩, rfl⟩
          refine ⟨(hDshift N x).2 hxD, ?_⟩
          constructor
          · have : (N : ℝ≥0) < (N : ℝ≥0) + x := lt_add_of_pos_right _ hxIoc.1
            simpa [add_comm] using this
          · have hle : x ≤ 1 := hxIoc.2
            have : (N : ℝ≥0) + x ≤ (N : ℝ≥0) + 1 := by
              simpa [add_comm] using add_le_add_left hle (N : ℝ≥0)
            simpa [add_comm] using this
      have hsegval : lebesgueNNReal (D ∩ Set.Ioc (N : ℝ≥0) ((N : ℝ≥0) + 1)) =
          lebesgueNNReal (D ∩ Set.Ioc 0 1) := by
        rw [hshiftseg, lebesgueNNReal_image_add]
      have hNcast : ((N + 1 : ℕ) : ℝ≥0) = (N : ℝ≥0) + 1 := by push_cast; ring
      rw [hNcast, hsplit, measure_union hdisj hmeas2, ih, hsegval]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let V := lebesgueNNReal (D ∩ Set.Ioc 0 1)
  have hcontact : {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      ∀ u : ℝ≥0, P (Set.Ioc s (s + u)) ≤ ENNReal.ofReal (r * (u : ℝ))} =
      D ∩ Set.Ioc 0 1 := by
    ext s
    constructor
    · rintro ⟨hsIoc, hs⟩
      refine ⟨?_, hsIoc⟩
      exact (contact_iff_measure_Ioc_le (μ := P) hPbf hr.le s).2 hs
    · rintro ⟨hsD, hsIoc⟩
      exact ⟨hsIoc, (contact_iff_measure_Ioc_le (μ := P) hPbf hr.le s).1 hsD⟩
  rw [hcontact]
  have hcr_real : μ.real Set.univ < r := by
    have hc_enn_eq : ENNReal.ofReal (μ.real Set.univ) = μ Set.univ :=
      ENNReal.ofReal_toReal hmu_fin.ne
    have h1 : ENNReal.ofReal (μ.real Set.univ) < ENNReal.ofReal r := by
      simpa [hc_enn_eq] using hcr
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 h1
  have hclim := tendsto_circlePeriodMeasure_real_Ioc_div μ
  have hlimD := tendsto_lebesgueNNReal_contact_div hPbf hPsing hr hcr_real hclim
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ≥0)) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNlim := hlimD.comp hnat
  have hNconst : Tendsto (fun N : ℕ ↦ V) atTop (𝓝 (ENNReal.ofReal (1 - μ.real Set.univ / r))) := by
    refine hNlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hNpos
    change ((N : ℝ≥0) : ℝ≥0∞)⁻¹ * lebesgueNNReal (D ∩ Set.Ioc 0 (N : ℝ≥0)) = V
    rw [hVnat N]
    change ((N : ℝ≥0∞))⁻¹ * ((N : ℝ≥0∞) * V) = V
    have hNe : ((N : ℝ≥0∞)) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hNpos)
    have hNtop : ((N : ℝ≥0∞)) ≠ ∞ := by simp
    rw [← mul_assoc, ENNReal.inv_mul_cancel hNe hNtop, one_mul]
  have hVeq : V = ENNReal.ofReal (1 - μ.real Set.univ / r) :=
    tendsto_nhds_unique tendsto_const_nhds hNconst
  change V = ENNReal.ofReal (1 - μ.real Set.univ / r)
  exact hVeq

/-- Let `μ` be a finite measure on the circle, singular with respect to Lebesgue measure. The set of
the times `s ∈ (0, 1]` such that the periodic measure of `(s, s + u]` is at most `r u` for every `u`
has Lebesgue measure `1 - (μ(ℝ/ℤ) / r) ∧ 1`. -/
lemma circlePeriodMeasure_contact_measure (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (hsing : μ ⟂ₘ volume) (r : ℝ) (hr : 0 < r) :
    lebesgueNNReal {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
        ENNReal.ofReal (r * (u : ℝ))} =
      1 - min (μ Set.univ / ENNReal.ofReal r) 1 := by
  let S : Set ℝ≥0 := {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
        ENNReal.ofReal (r * (u : ℝ))}
  have hmu_fin : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  have hc_enn_eq : ENNReal.ofReal (μ.real Set.univ) = μ Set.univ := ENNReal.ofReal_toReal hmu_fin.ne
  rcases lt_or_ge (μ Set.univ) (ENNReal.ofReal r) with hlt | hge
  · rw [circlePeriodMeasure_contact_measure_lt μ hsing r hr hlt, measureReal_def]
    exact ofReal_one_sub_toReal_div_eq_one_sub_min hr hlt
  · have hVzero : lebesgueNNReal S = 0 := by
      by_cases heq : μ Set.univ = ENNReal.ofReal r
      · have hcr_eq : μ.real Set.univ = r := by
          have h1 : ENNReal.ofReal (μ.real Set.univ) = ENNReal.ofReal r := by
            simpa [hc_enn_eq] using heq
          exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg hr.le).1 h1
        have hbound : ∀ δ : ℝ, 0 < δ → lebesgueNNReal S ≤ ENNReal.ofReal (δ / (r + δ)) := by
          intro δ hδ
          let r' := r + δ
          have hr' : 0 < r' := by positivity
          have hlt' : μ Set.univ < ENNReal.ofReal r' := by
            rw [heq, ENNReal.ofReal_lt_ofReal_iff hr']
            linarith
          have hSsub : S ⊆ {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
              ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
                ENNReal.ofReal (r' * (u : ℝ))} := by
            rintro s ⟨hsIoc, hs⟩
            refine ⟨hsIoc, fun u ↦ ?_⟩
            refine (hs u).trans ?_
            rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
            have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
            nlinarith
          refine (measure_mono hSsub).trans ?_
          rw [circlePeriodMeasure_contact_measure_lt μ hsing r' hr' hlt']
          have hsub : 1 - μ.real Set.univ / r' = δ / (r + δ) := by
            rw [hcr_eq]
            field_simp [hr'.ne']
            ring
          rw [hsub]
        have hlim0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ / (r + δ))) (𝓝[>] 0) (𝓝 0) := by
          have hreal : Tendsto (fun δ : ℝ ↦ δ / (r + δ)) (𝓝[>] 0) (𝓝 0) := by
            have hnum : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            have hden : Tendsto (fun δ : ℝ ↦ r + δ) (𝓝[>] (0:ℝ)) (𝓝 r) := by
              have h1 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
                tendsto_id.mono_left nhdsWithin_le_nhds
              simpa using (tendsto_const_nhds (x := r)).add h1
            have hdiv' : Tendsto ((fun δ : ℝ ↦ δ) / (fun δ : ℝ ↦ r + δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
              simpa [zero_div] using hnum.div hden hr.ne'
            exact hdiv'.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
          have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
        have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), lebesgueNNReal S ≤ ENNReal.ofReal (δ / (r + δ)) := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact hbound δ hδ
        have hle0 : lebesgueNNReal S ≤ 0 := ge_of_tendsto hlim0 hle
        exact le_antisymm hle0 bot_le
      · have hgt : ENNReal.ofReal r < μ Set.univ := lt_of_le_of_ne hge (Ne.symm heq)
        have hempty : S = ∅ := by
          ext s
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨hsIoc, hs⟩
          have h1 := hs 1
          have hone : ENNReal.ofReal (r * ((1 : ℝ≥0) : ℝ)) = ENNReal.ofReal r := by norm_num
          rw [hone] at h1
          have hPseg : (circlePeriodMeasure μ) (Set.Ioc s (s + 1)) = μ Set.univ :=
            circlePeriodMeasure_Ioc_add_one μ s
          rw [hPseg] at h1
          exact (not_lt_of_ge h1) hgt
        rw [hempty, measure_empty]
    rw [hVzero]
    have hmin : min (μ Set.univ / ENNReal.ofReal r) 1 = 1 := by
      refine min_eq_right ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      simpa using hge
    rw [hmin, tsub_self]

/-- Adding `k` periods to `(0, x]` adds `k` times the total mass of `μ`. -/
lemma circlePeriodMeasure_Ioc_period_nat (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (k : ℕ) (x : ℝ≥0) :
    (circlePeriodMeasure μ).real (Set.Ioc 0 (x + (k : ℝ≥0))) =
      (circlePeriodMeasure μ).real (Set.Ioc 0 x) + (k : ℝ) * μ.real Set.univ := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    have hx : x + ((k + 1 : ℕ) : ℝ≥0) = (x + (k : ℝ≥0)) + 1 := by
      push_cast; ring
    rw [hx, circlePeriodMeasure_Ioc_period μ (x + (k : ℝ≥0)), ih x]
    push_cast; ring

end Kallenberg.Internal.ErgodicTheory
