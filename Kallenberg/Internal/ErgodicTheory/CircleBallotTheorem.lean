/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.CouplingCirclePeriodicMeasure
public import Kallenberg.Internal.ErgodicTheory.CouplingUniformExtension
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: The ballot theorem on the circle

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.BallotTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

/-- The image in the circle of the interval `[0, t]`. -/
private noncomputable def circleArcImage (t : ℝ) : Set UnitAddCircle :=
  (fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Icc 0 t

private lemma circleArcImage_eq_univ_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    circleArcImage t = Set.univ := by
  rw [circleArcImage]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rw [← circle_image_Ioc_zero_one]
  exact Set.image_mono fun x hx ↦ ⟨le_of_lt hx.1, hx.2.trans ht⟩

private lemma image_circleIocEquiv_arcImage {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    circleIocEquiv '' circleArcImage t =
      {x : ↥(Set.Ioc (0 : ℝ) (0 + 1)) | (x : ℝ) ≤ t} ∪
        ({⟨1, by norm_num⟩} : Set ↥(Set.Ioc (0 : ℝ) (0 + 1))) := by
  ext x
  constructor
  · rintro ⟨y, ⟨s, hs, hys⟩, hxy⟩
    subst y
    have hsq := hxy
    by_cases hs0 : s = 0
    · subst s
      right
      simp only [Set.mem_singleton_iff]
      rw [← hsq]
      change circleIocEquiv ((0 : ℝ) : UnitAddCircle) = ⟨1, by norm_num⟩
      have hq0 : ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_period]
        simp
      rw [hq0]
      exact circleIocEquiv_apply_of_mem (by norm_num) le_rfl
    · left
      have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs1 : s ≤ 1 := hs.2.trans h1
      have hxeq : circleIocEquiv ((s : ℝ) : UnitAddCircle) = ⟨s, hspos, by simpa using hs1⟩ :=
        circleIocEquiv_apply_of_mem hspos hs1
      rw [← hsq, hxeq]
      exact hs.2
  · intro hx
    rcases hx with hx | hx
    · refine ⟨((x : ℝ) : UnitAddCircle), ⟨(x : ℝ), ⟨?_, hx⟩, rfl⟩, ?_⟩
      · exact le_of_lt x.2.1
      · exact circleIocEquiv_coe_eq x
    · rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨((0 : ℝ) : UnitAddCircle), ⟨(0 : ℝ), ⟨le_refl 0, h0⟩, rfl⟩, ?_⟩
      have hq0 : ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_period]
        simp
      rw [hq0]
      exact circleIocEquiv_apply_of_mem (by norm_num) le_rfl

/-- The supremum over the real `t > 0` of the averages `t⁻¹ μ [0, t]` of a measure on the circle. -/
private noncomputable def circleMaxAverage (μ : Measure UnitAddCircle) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), (ENNReal.ofReal t)⁻¹ * μ (circleArcImage t)

/-- The supremum over the rational `t > 0` of the averages `t⁻¹ μ [0, t]` of a measure on the
circle. -/
private noncomputable def circleMaxAverageRat (μ : Measure UnitAddCircle) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : 0 < q), (ENNReal.ofReal (q : ℝ))⁻¹ * μ (circleArcImage (q : ℝ))

private lemma circleArcImage_measure_tendsto_nhdsWithin (μ : Measure UnitAddCircle)
    [μ.IsBoundedlyFinite] {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun s : ℝ ↦ μ (circleArcImage s)) (𝓝[>] t) (𝓝 (μ (circleArcImage t))) := by
  let e := circleIocEquiv
  let ν : Measure ↥(Set.Ioc (0 : ℝ) (0 + 1)) := μ.map e
  have hc : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  have hνc : ν Set.univ < ∞ := by
    have h := Measure.map_apply measurable_circleIocEquiv MeasurableSet.univ (μ := μ)
    have h' : ν Set.univ = μ Set.univ := by
      dsimp [ν, e]
      rw [h]
      simp
    rw [h']
    exact hc
  let C : ℝ → Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) := fun r ↦ {x | (x : ℝ) ≤ r}
  have hCmeas : ∀ r : ℝ, MeasurableSet (C r) := fun r ↦
    measurableSet_Iic.preimage measurable_subtype_coe
  have htend : Tendsto (fun s : ℝ ↦ ν (C s)) (𝓝[>] t) (𝓝 (ν (C t))) := by
    have hbi := tendsto_measure_biInter_gt (μ := ν) (s := C) (a := t)
      (fun r _ ↦ (hCmeas r).nullMeasurableSet)
      (fun i j hi hij x hx ↦ by
        change (x : ℝ) ≤ j
        exact hx.trans hij)
      ⟨1, ht1, by
        have hC1 : C 1 = Set.univ := by
          ext x
          simp only [C, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          simpa using x.2.2
        rw [hC1]
        exact hνc.ne⟩
    have hinter : (⋂ r : ℝ, ⋂ (_ : r > t), C r) = C t := by
      ext x
      simp only [C, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx
        by_contra hxt
        have hxt' : t < (x : ℝ) := lt_of_not_ge hxt
        have h := hx ((t + (x : ℝ)) / 2) (by linarith)
        linarith
      · intro hx r hr
        exact hx.trans hr.le
    rw [hinter] at hbi
    exact hbi
  let one : ↥(Set.Ioc (0 : ℝ) (0 + 1)) := ⟨1, by norm_num⟩
  have hνone : ν {one} ≠ ∞ := ne_top_of_le_ne_top hνc.ne (measure_mono (Set.singleton_subset_iff.2 (Set.mem_univ _)))
  have harc_eq : ∀ s : ℝ, 0 ≤ s → s < 1 → μ (circleArcImage s) = ν (C s) + ν {one} := by
    intro s hs0 hs1
    have himg := image_circleIocEquiv_arcImage (t := s) hs0 hs1.le
    have hCdisj : Disjoint (C s) ({one} : Set ↥(Set.Ioc (0 : ℝ) (0 + 1))) := by
      refine Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
      rw [Set.mem_singleton_iff] at hx1
      subst x
      have : (one : ℝ) ≤ s := hx0
      norm_num [one] at this
      linarith
    have hCs : MeasurableSet (C s) := hCmeas s
    have hνeq : ν (C s ∪ {one}) = μ (circleArcImage s) := by
      rw [← himg]
      change (μ.map circleIocEquiv) (circleIocEquiv '' circleArcImage s) = μ (circleArcImage s)
      rw [Measure.map_apply measurable_circleIocEquiv]
      · rw [Set.preimage_image_eq _ circleIocEquiv.injective]
      · rw [himg]
        exact (hCmeas s).union (by simp)
    rw [← hνeq, measure_union hCdisj (by simp)]
  have htend' := htend.add (tendsto_const_nhds (x := ν {one}))
  rw [← harc_eq t ht0.le ht1] at htend'
  refine htend'.congr' ?_
  have hIio : Set.Iio (1 : ℝ) ∈ 𝓝[>] t := nhdsWithin_le_nhds (Iio_mem_nhds ht1)
  filter_upwards [self_mem_nhdsWithin, hIio] with s hs hs1
  exact (harc_eq s (le_of_lt (lt_trans ht0 hs)) hs1).symm

private lemma circleArcImage_measure_lt_top (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (t : ℝ) : μ (circleArcImage t) < ∞ := by
  have hc : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  exact (measure_mono (Set.subset_univ _)).trans_lt hc

private lemma ofReal_circleMaxAverage_term (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (μ.real (circleArcImage t) / t) =
      (ENNReal.ofReal t)⁻¹ * μ (circleArcImage t) := by
  have hfin := circleArcImage_measure_lt_top μ t
  rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv]
  change ENNReal.ofReal (μ (circleArcImage t)).toReal * (ENNReal.ofReal t)⁻¹ = _
  rw [ENNReal.ofReal_toReal hfin.ne, mul_comm]

private lemma circleArcImage_real_div_tendsto (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun s : ℝ ↦ μ.real (circleArcImage s) / s) (𝓝[>] t)
      (𝓝 (μ.real (circleArcImage t) / t)) := by
  have hfin := circleArcImage_measure_lt_top μ t
  have hμ := circleArcImage_measure_tendsto_nhdsWithin μ ht0 ht1
  have hreal : Tendsto (fun s : ℝ ↦ μ.real (circleArcImage s)) (𝓝[>] t)
      (𝓝 (μ.real (circleArcImage t))) := by
    have h := (ENNReal.tendsto_toReal hfin.ne).comp hμ
    change Tendsto (fun s : ℝ ↦ (μ (circleArcImage s)).toReal) (𝓝[>] t)
      (𝓝 (μ (circleArcImage t)).toReal)
    exact h
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact hreal.div hid ht0.ne'

private lemma circleMaxAverage_rat_le (μ : Measure UnitAddCircle) :
    circleMaxAverageRat μ ≤ circleMaxAverage μ := by
  refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact le_iSup₂_of_le (q : ℝ) hq' (le_refl _)

private lemma circleMaxAverage_le_rat (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite] :
    circleMaxAverage μ ≤ circleMaxAverageRat μ := by
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  rcases le_or_gt 1 t with ht1 | ht1
  · -- t ≥ 1
    have hArc : circleArcImage t = Set.univ := circleArcImage_eq_univ_of_one_le ht1
    have hArc1 : circleArcImage (1 : ℝ) = Set.univ := circleArcImage_eq_univ_of_one_le le_rfl
    have hinv : (ENNReal.ofReal t)⁻¹ ≤ 1 := by
      refine ENNReal.inv_le_one.2 ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht1
    have hle : (ENNReal.ofReal t)⁻¹ * μ (circleArcImage t) ≤ μ Set.univ := by
      rw [hArc]
      calc (ENNReal.ofReal t)⁻¹ * μ Set.univ ≤ 1 * μ Set.univ :=
            mul_le_mul_left hinv (μ Set.univ)
        _ = μ Set.univ := one_mul _
    have hterm1 : (ENNReal.ofReal ((1 : ℚ) : ℝ))⁻¹ * μ (circleArcImage ((1 : ℚ) : ℝ)) =
        μ Set.univ := by
      have hArc1' : circleArcImage ((1 : ℚ) : ℝ) = Set.univ := by
        simpa using hArc1
      have hq1 : ((1 : ℚ) : ℝ) = 1 := by norm_num
      rw [hArc1', hq1, ENNReal.ofReal_one, inv_one, one_mul]
    calc (ENNReal.ofReal t)⁻¹ * μ (circleArcImage t)
        ≤ μ Set.univ := hle
      _ = (ENNReal.ofReal ((1 : ℚ) : ℝ))⁻¹ * μ (circleArcImage ((1 : ℚ) : ℝ)) := hterm1.symm
      _ ≤ circleMaxAverageRat μ := le_iSup₂_of_le (1 : ℚ) (by norm_num) (le_refl _)
  · -- 0 < t < 1
    have hR_tend := circleArcImage_real_div_tendsto μ ht ht1
    rw [← ofReal_circleMaxAverage_term μ ht]
    refine le_of_forall_lt fun r hr ↦ ?_
    have hr_ne : r ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hr le_top)
    have hrt : r.toReal < μ.real (circleArcImage t) / t :=
      (ENNReal.lt_ofReal_iff_toReal_lt hr_ne).1 hr
    obtain ⟨a, hra, hat⟩ := exists_rat_btwn hrt
    have ha_pos : (0 : ℝ) < (a : ℝ) :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hra
    have hU : ∀ᶠ s : ℝ in 𝓝[>] t, (a : ℝ) < μ.real (circleArcImage s) / s :=
      hR_tend.eventually (Ioi_mem_nhds hat)
    have hIio : ∀ᶠ s : ℝ in 𝓝[>] t, s < 1 := nhdsWithin_le_nhds (Iio_mem_nhds ht1)
    have hIoi0 : ∀ᶠ s : ℝ in 𝓝[>] t, 0 < s := nhdsWithin_le_nhds (Ioi_mem_nhds ht)
    have hboth : ∀ᶠ s : ℝ in 𝓝[>] t,
        (a : ℝ) < μ.real (circleArcImage s) / s ∧ s < 1 ∧ 0 < s := by
      filter_upwards [hU, hIio, hIoi0] with s h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨b, htb, hbsub⟩ := (nhdsGT_basis (t : ℝ)).mem_iff.1 hboth
    have hmin_gt : t < min b 1 := lt_min htb ht1
    obtain ⟨q, htq, hqmin⟩ := exists_rat_btwn hmin_gt
    have hq_in : (q : ℝ) ∈ Set.Ioo t b :=
      ⟨htq, lt_of_lt_of_le hqmin (min_le_left _ _)⟩
    have hq_mem := hbsub hq_in
    have hq_R : (a : ℝ) < μ.real (circleArcImage (q : ℝ)) / (q : ℝ) := hq_mem.1
    have hq_pos : (0 : ℝ) < (q : ℝ) := hq_mem.2.2
    have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
    have h1 : r < ENNReal.ofReal (a : ℝ) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hr_ne).2 hra
    have h2 : ENNReal.ofReal (a : ℝ) <
        ENNReal.ofReal (μ.real (circleArcImage (q : ℝ)) / (q : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_pos.le).2 hq_R
    have h3 : ENNReal.ofReal (μ.real (circleArcImage (q : ℝ)) / (q : ℝ)) =
        (ENNReal.ofReal ((q : ℚ) : ℝ))⁻¹ * μ (circleArcImage ((q : ℚ) : ℝ)) :=
      ofReal_circleMaxAverage_term μ hq_pos
    have h4 : (ENNReal.ofReal ((q : ℚ) : ℝ))⁻¹ * μ (circleArcImage ((q : ℚ) : ℝ)) ≤
        circleMaxAverageRat μ :=
      le_iSup₂_of_le q hq_pos_q (le_refl _)
    exact lt_of_lt_of_le (h1.trans h2) (h3 ▸ h4)

private lemma circleMaxAverage_eq_rat (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite] :
    circleMaxAverage μ = circleMaxAverageRat μ :=
  le_antisymm (circleMaxAverage_le_rat μ) (circleMaxAverage_rat_le μ)

private lemma measurableSet_circleArcImage (t : ℝ) : MeasurableSet (circleArcImage t) := by
  have hcont : Continuous (fun s : ℝ ↦ (s : UnitAddCircle)) :=
    AddCircle.continuous_mk' (1 : ℝ)
  exact ((isCompact_Icc.image hcont).isClosed).measurableSet

private lemma lebesgueNNReal_bad_atoms_eq_zero (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite] :
    lebesgueNNReal {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      μ {(((s : ℝ) : UnitAddCircle))} ≠ 0} = 0 := by
  have hσ : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  let A : Set UnitAddCircle := Measure.atoms μ
  have hA : A.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (As := fun y : UnitAddCircle ↦ ({y} : Set UnitAddCircle))
      (fun y ↦ measurableSet_singleton y)
      (fun a b hab ↦ Set.disjoint_singleton.mpr hab)
    simpa [A, Measure.atoms] using h
  let B : Set ↥(Set.Ioc (0 : ℝ) (0 + 1)) :=
    {x | μ {(((x : ℝ) : UnitAddCircle))} ≠ 0}
  have hBsub : B ⊆ circleIocEquiv '' A := by
    intro x hx
    refine ⟨((x : ℝ) : UnitAddCircle), ?_, circleIocEquiv_coe_eq x⟩
    have hpos : 0 < μ {(((x : ℝ) : UnitAddCircle))} := bot_lt_iff_ne_bot.mpr hx
    simpa [A, Measure.atoms] using hpos
  have hB : B.Countable := (hA.image circleIocEquiv).mono hBsub
  let toNN : ↥(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ≥0 := fun x ↦ ⟨(x : ℝ), x.2.1.le⟩
  have hset : {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      μ {(((s : ℝ) : UnitAddCircle))} ≠ 0} = toNN '' B := by
    ext s
    constructor
    · rintro ⟨hsIoc, hsatom⟩
      refine ⟨⟨(s : ℝ), ?_, ?_⟩, ?_, ?_⟩
      · exact hsIoc.1
      · have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hsIoc.2
        simpa using hs1
      · exact hsatom
      · exact Subtype.ext rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x.2.1, ?_⟩, hx⟩
      have hx1 : (x : ℝ) ≤ 1 := by simpa using x.2.2
      exact_mod_cast hx1
  rw [hset]
  have : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  exact (hB.image toNN).measure_zero lebesgueNNReal

private lemma measure_circle_image_Icc_eq_Ioc (μ : Measure UnitAddCircle) {s u : ℝ}
    (hatom : μ {(((s : ℝ) : UnitAddCircle))} = 0) :
    μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc s (s + u)) =
      μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) := by
  have hsub : ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc s (s + u)) ⊆
      ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) ∪
        ({(((s : ℝ) : UnitAddCircle))} : Set UnitAddCircle) := by
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with h | h
    · right
      rw [Set.mem_singleton_iff]
      rw [← h]
    · left
      exact ⟨r, ⟨h, hr.2⟩, rfl⟩
  have hsub2 : ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) ⊆
      ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc s (s + u)) := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
  apply le_antisymm
  · calc μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc s (s + u))
        ≤ μ (((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) ∪
            ({(((s : ℝ) : UnitAddCircle))} : Set UnitAddCircle)) := measure_mono hsub
      _ ≤ μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) +
            μ ({(((s : ℝ) : UnitAddCircle))} : Set UnitAddCircle) := measure_union_le _ _
      _ = μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Ioc s (s + u)) := by rw [hatom, add_zero]
  · exact measure_mono hsub2

private lemma translate_circleArcImage (μ : Measure UnitAddCircle) (s t : ℝ) :
    μ.translate (-(((s : ℝ) : UnitAddCircle))) (circleArcImage t) =
      μ ((fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc s (s + t)) := by
  rw [Measure.translate, Measure.map_apply (measurable_add_const _) (measurableSet_circleArcImage t)]
  congr 1
  ext y
  constructor
  · rintro ⟨r, hr, hry⟩
    refine ⟨r + s, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    have hy : y = (r : UnitAddCircle) + ((s : ℝ) : UnitAddCircle) :=
      sub_eq_iff_eq_add.mp hry.symm
    rw [hy, ← AddCircle.coe_add]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r - s, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    have hsum : (((r - s) + s : ℝ) : UnitAddCircle) = ((r : ℝ) : UnitAddCircle) := by
      rw [sub_add_cancel]
    rw [AddCircle.coe_add] at hsum
    exact eq_sub_iff_add_eq.2 hsum

private lemma circleMaxAverage_translate_le_iff_contact (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    {s : ℝ≥0} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hatom : μ {(((s : ℝ) : UnitAddCircle))} = 0) {r : ℝ} (hr : 0 < r) :
    circleMaxAverage (μ.translate (-(((s : ℝ) : UnitAddCircle)))) ≤ ENNReal.ofReal r ↔
      ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
        ENNReal.ofReal (r * (u : ℝ)) := by
  let P := circlePeriodMeasure μ
  let ν := μ.translate (-(((s : ℝ) : UnitAddCircle)))
  have hPbf : P.IsBoundedlyFinite := circlePeriodMeasure_isBoundedlyFinite μ
  have hmu_fin : μ Set.univ < ∞ := by
    have hb : Bornology.IsBounded (Set.univ : Set UnitAddCircle) :=
      Bornology.isBounded_univ.mpr inferInstance
    exact (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded hb
  have hP_eq_ν : ∀ u : ℝ≥0, u ≤ 1 → P (Set.Ioc s (s + u)) = ν (circleArcImage (u : ℝ)) := by
    intro u hu
    have hIoc := circlePeriodMeasure_Ioc_of_le_one μ hs0 hs1 hu
    have htrans := translate_circleArcImage μ (s : ℝ) (u : ℝ)
    have hatom_u := measure_circle_image_Icc_eq_Ioc μ (s := (s : ℝ)) (u := (u : ℝ)) hatom
    rw [htrans, hIoc]
    exact hatom_u.symm
  constructor
  · intro hM
    have harc_le : ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
        ν (circleArcImage (t : ℝ)) ≤ ENNReal.ofReal (r * (t : ℝ)) := by
      intro t ht0 ht1
      have ht0r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
      have hterm : (ENNReal.ofReal (t : ℝ))⁻¹ * ν (circleArcImage (t : ℝ)) ≤ ENNReal.ofReal r :=
        (le_iSup₂_of_le (t : ℝ) ht0r le_rfl).trans hM
      have hmul := mul_le_mul_right hterm (ENNReal.ofReal (t : ℝ))
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht0r).ne'
        ENNReal.ofReal_ne_top, one_mul] at hmul
      rw [← ENNReal.ofReal_mul ht0r.le] at hmul
      simpa [mul_comm] using hmul
    have hc_le : μ.real Set.univ ≤ r := by
      have h1 : P (Set.Ioc s (s + 1)) = μ Set.univ := circlePeriodMeasure_Ioc_add_one μ s
      have hν1 : P (Set.Ioc s (s + 1)) = ν (circleArcImage 1) := hP_eq_ν 1 le_rfl
      have harc1 : circleArcImage (1 : ℝ) = Set.univ := circleArcImage_eq_univ_of_one_le le_rfl
      have hleν : ν Set.univ ≤ ENNReal.ofReal r := by
        have := harc_le 1 (by norm_num) le_rfl
        simpa [harc1, mul_one] using this
      have hleμ : μ Set.univ ≤ ENNReal.ofReal r := by
        rw [← h1, hν1]
        simpa [harc1, mul_one] using hleν
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hleμ
      simpa [Measure.real_def, ENNReal.toReal_ofReal hr.le] using this
    intro u
    by_cases hu1 : u ≤ 1
    · rw [hP_eq_ν u hu1]
      by_cases hu0 : u = 0
      · subst u
        change ν (circleArcImage (0 : ℝ)) ≤ ENNReal.ofReal (r * ((0 : ℝ≥0) : ℝ))
        rw [translate_circleArcImage μ (s : ℝ) 0]
        have hset : (fun r : ℝ ↦ (r : UnitAddCircle)) '' Set.Icc (s : ℝ) ((s : ℝ) + 0) =
            {(((s : ℝ) : UnitAddCircle))} := by
          ext y
          constructor
          · rintro ⟨r, hr, rfl⟩
            have hr' : r = (s : ℝ) := by
              simpa using hr
            rw [hr']
            simp
          · intro hy
            rw [Set.mem_singleton_iff] at hy
            subst y
            exact ⟨(s : ℝ), by simp, rfl⟩
        rw [hset, hatom]
        simp
      · exact harc_le u (pos_iff_ne_zero.mpr hu0) hu1
    · have hu_gt1 : 1 < u := lt_of_not_ge hu1
      let k : ℕ := ⌊u⌋₊
      let v : ℝ≥0 := u - (k : ℝ≥0)
      have hku : (k : ℝ≥0) ≤ u := Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ u)
      have hv_add : v + (k : ℝ≥0) = u := tsub_add_cancel_of_le hku
      have hv_lt1 : v < 1 := by
        have hu_lt : u < (k : ℝ≥0) + 1 := by
          simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
        dsimp [v]
        refine (tsub_lt_iff_right hku).2 ?_
        simpa [add_comm] using hu_lt
      have hPv_le : P.real (Set.Ioc s (s + v)) ≤ r * (v : ℝ) := by
        by_cases hv0 : v = 0
        · rw [hv0]
          have hzero : Set.Ioc s (s + 0) = ∅ := by simp
          rw [hzero]
          simp
        · have hvpos : 0 < v := pos_iff_ne_zero.mpr hv0
          have hENN : P (Set.Ioc s (s + v)) ≤ ENNReal.ofReal (r * (v : ℝ)) := by
            rw [hP_eq_ν v hv_lt1.le]
            exact harc_le v hvpos hv_lt1.le
          have hfin : P (Set.Ioc s (s + v)) < ∞ :=
            hPbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc _ _)
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
          rw [Measure.real_def]
          calc (P (Set.Ioc s (s + v))).toReal ≤ (ENNReal.ofReal (r * (v : ℝ))).toReal := h2
            _ = r * (v : ℝ) := ENNReal.toReal_ofReal (by positivity)
      have hsv_u : s + u = (s + v) + (k : ℝ≥0) := by rw [add_assoc, hv_add]
      have hper := circlePeriodMeasure_Ioc_period_nat μ k (s + v)
      have hsub_u := circlePeriodMeasure_real_Ioc_sub μ s u
      have hsub_v := circlePeriodMeasure_real_Ioc_sub μ s v
      have hper' : P.real (Set.Ioc 0 (s + u)) =
          P.real (Set.Ioc 0 (s + v)) + (k : ℝ) * μ.real Set.univ := by
        rw [hsv_u]
        exact hper
      have hreal_eq : P.real (Set.Ioc s (s + u)) =
          P.real (Set.Ioc s (s + v)) + (k : ℝ) * μ.real Set.univ := by
        linarith [hsub_u, hsub_v, hper']
      have hreal_le : P.real (Set.Ioc s (s + u)) ≤ r * (u : ℝ) := by
        rw [hreal_eq]
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (k : ℝ) * μ.real Set.univ ≤ (k : ℝ) * r :=
          mul_le_mul_of_nonneg_left hc_le hk_nonneg
        have hvu : (v : ℝ) + (k : ℝ) = (u : ℝ) := by exact_mod_cast hv_add
        nlinarith [hPv_le, h1, hvu]
      have hfin : P (Set.Ioc s (s + u)) < ∞ :=
        hPbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc _ _)
      rw [ENNReal.le_ofReal_iff_toReal_le hfin.ne (by positivity)]
      simpa [Measure.real_def] using hreal_le
  · intro hcontact
    have hν_arc_le : ∀ t : ℝ, 0 < t → ν (circleArcImage t) ≤ ENNReal.ofReal (r * t) := by
      intro t ht
      rcases le_or_gt t 1 with ht1 | ht1
      · let tt : ℝ≥0 := ⟨t, ht.le⟩
        have htt1 : tt ≤ 1 := by exact_mod_cast ht1
        have hPeq := hP_eq_ν tt htt1
        change ν (circleArcImage (tt : ℝ)) ≤ ENNReal.ofReal (r * (tt : ℝ))
        rw [← hPeq]
        exact hcontact tt
      · have harc : circleArcImage t = Set.univ := circleArcImage_eq_univ_of_one_le ht1.le
        have hνuniv : ν Set.univ = P (Set.Ioc s (s + 1)) := by
          have hP1 : P (Set.Ioc s (s + 1)) = ν (circleArcImage (1 : ℝ)) := hP_eq_ν 1 le_rfl
          have harc1 : circleArcImage (1 : ℝ) = Set.univ := circleArcImage_eq_univ_of_one_le le_rfl
          rw [hP1, harc1]
        have hc_le : P (Set.Ioc s (s + 1)) ≤ ENNReal.ofReal r := by
          have h1 := hcontact 1
          have hone : ENNReal.ofReal (r * ((1 : ℝ≥0) : ℝ)) = ENNReal.ofReal r := by norm_num
          simpa [hone] using h1
        have hr_le : ENNReal.ofReal r ≤ ENNReal.ofReal (r * t) := by
          rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
          nlinarith [ht1, hr]
        rw [harc, hνuniv]
        exact hc_le.trans hr_le
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht
    have hle := hν_arc_le t ht0
    have hmul := mul_le_mul_right hle (ENNReal.ofReal t)⁻¹
    have hRHS : (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (r * t) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t⁻¹)]
      congr 1
      field_simp [ht0.ne']
    rw [hRHS] at hmul
    exact hmul

private lemma circleMaxAverage_translate_contact_measure (μ : Measure UnitAddCircle)
    [μ.IsBoundedlyFinite] (hsing : μ ⟂ₘ volume) (r : ℝ) (hr : 0 < r) :
    lebesgueNNReal {s : ℝ≥0 | s ∈ Set.Ioc 0 1 ∧
      circleMaxAverage (μ.translate (-(((s : ℝ) : UnitAddCircle)))) ≤ ENNReal.ofReal r} =
      1 - min (μ Set.univ / ENNReal.ofReal r) 1 := by
  let S : Set ℝ≥0 := {s | s ∈ Set.Ioc 0 1 ∧
    circleMaxAverage (μ.translate (-(((s : ℝ) : UnitAddCircle)))) ≤ ENNReal.ofReal r}
  let T : Set ℝ≥0 := {s | s ∈ Set.Ioc 0 1 ∧
    ∀ u : ℝ≥0, (circlePeriodMeasure μ) (Set.Ioc s (s + u)) ≤
      ENNReal.ofReal (r * (u : ℝ))}
  let bad : Set ℝ≥0 := {s | s ∈ Set.Ioc 0 1 ∧
    μ {(((s : ℝ) : UnitAddCircle))} ≠ 0}
  have hbad : lebesgueNNReal bad = 0 := lebesgueNNReal_bad_atoms_eq_zero μ
  have hSsub : S ⊆ T ∪ bad := by
    intro s hs
    by_cases hsatom : μ {(((s : ℝ) : UnitAddCircle))} = 0
    · exact Or.inl ⟨hs.1, (circleMaxAverage_translate_le_iff_contact μ hs.1.1 hs.1.2 hsatom hr).1 hs.2⟩
    · exact Or.inr ⟨hs.1, hsatom⟩
  have hTsub : T ⊆ S ∪ bad := by
    intro s hs
    by_cases hsatom : μ {(((s : ℝ) : UnitAddCircle))} = 0
    · exact Or.inl ⟨hs.1, (circleMaxAverage_translate_le_iff_contact μ hs.1.1 hs.1.2 hsatom hr).2 hs.2⟩
    · exact Or.inr ⟨hs.1, hsatom⟩
  have hleST : lebesgueNNReal S ≤ lebesgueNNReal T := by
    calc lebesgueNNReal S ≤ lebesgueNNReal (T ∪ bad) := measure_mono hSsub
      _ ≤ lebesgueNNReal T + lebesgueNNReal bad := measure_union_le _ _
      _ = lebesgueNNReal T := by rw [hbad, add_zero]
  have hleTS : lebesgueNNReal T ≤ lebesgueNNReal S := by
    calc lebesgueNNReal T ≤ lebesgueNNReal (S ∪ bad) := measure_mono hTsub
      _ ≤ lebesgueNNReal S + lebesgueNNReal bad := measure_union_le _ _
      _ = lebesgueNNReal S := by rw [hbad, add_zero]
  exact (le_antisymm hleST hleTS).trans (circlePeriodMeasure_contact_measure μ hsing r hr)

private lemma measurable_circleMaxAverageRat :
    Measurable (circleMaxAverageRat : Measure UnitAddCircle → ℝ≥0∞) := by
  unfold circleMaxAverageRat
  refine Measurable.iSup fun q : ℚ ↦ ?_
  by_cases hq : 0 < q
  · have hEq : (fun μ : Measure UnitAddCircle ↦
        ⨆ (_ : 0 < q), (ENNReal.ofReal (q : ℝ))⁻¹ * μ (circleArcImage (q : ℝ))) =
        fun μ ↦ (ENNReal.ofReal (q : ℝ))⁻¹ * μ (circleArcImage (q : ℝ)) := by
      funext μ
      simp [hq]
    rw [hEq]
    exact measurable_const.mul (Measure.measurable_coe (measurableSet_circleArcImage _))
  · have hEq : (fun μ : Measure UnitAddCircle ↦
        ⨆ (_ : 0 < q), (ENNReal.ofReal (q : ℝ))⁻¹ * μ (circleArcImage (q : ℝ))) =
        fun _ ↦ 0 := by
      funext μ
      simp [hq]
    rw [hEq]
    exact measurable_const

private lemma measurableSet_circleMaxAverageRat_le (r : ℝ) :
    MeasurableSet {μ : Measure UnitAddCircle | circleMaxAverageRat μ ≤ ENNReal.ofReal r} :=
  measurable_circleMaxAverageRat measurableSet_Iic

private lemma circle_invariant_inter_translate_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} (ξ : Ω → Measure UnitAddCircle)
    (hξ : IsStationaryRandomMeasure ξ P) {r : ℝ}
    {A : Set Ω} (hA : MeasurableSet[
      (MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap ξ] A)
    (s : UnitAddCircle) :
    P (A ∩ {ω | circleMaxAverageRat ((ξ ω).translate (-s)) ≤ ENNReal.ofReal r}) =
      P (A ∩ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) := by
  obtain ⟨J, hJ, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let B : Set (Measure UnitAddCircle) := {μ | circleMaxAverageRat μ ≤ ENNReal.ofReal r}
  have hB : MeasurableSet B := measurableSet_circleMaxAverageRat_le r
  have hJm : MeasurableSet J := (measurableSet_jointInvariants_iff.1 hJ).1
  have hJinv : (fun μ : Measure UnitAddCircle ↦ μ.translate (-s)) ⁻¹' J = J :=
    (measurableSet_jointInvariants_iff.1 hJ).2 (-s)
  have hpreJ : (fun ω ↦ (ξ ω).translate (-s)) ⁻¹' J = ξ ⁻¹' J := by
    ext ω
    have hmem := congrArg (fun A : Set (Measure UnitAddCircle) ↦ ξ ω ∈ A) hJinv
    simpa [Set.mem_preimage] using hmem
  have hpre : (ξ ⁻¹' J) ∩ ((fun ω ↦ (ξ ω).translate (-s)) ⁻¹' B) =
      (fun ω ↦ (ξ ω).translate (-s)) ⁻¹' (J ∩ B) := by
    rw [← hpreJ, Set.preimage_inter]
  have htrans_ae : AEMeasurable (fun ω ↦ (ξ ω).translate (-s)) P :=
    (hξ.identDistrib_translate (-s)).aemeasurable_fst
  have hξ_ae : AEMeasurable ξ P := hξ.measurable.aemeasurable
  have hJB : MeasurableSet (J ∩ B) := hJm.inter hB
  calc
    P ((ξ ⁻¹' J) ∩ {ω | circleMaxAverageRat ((ξ ω).translate (-s)) ≤ ENNReal.ofReal r})
        = P ((ξ ⁻¹' J) ∩ ((fun ω ↦ (ξ ω).translate (-s)) ⁻¹' B)) := rfl
    _ = P ((fun ω ↦ (ξ ω).translate (-s)) ⁻¹' (J ∩ B)) := by rw [hpre]
    _ = (P.map (fun ω ↦ (ξ ω).translate (-s))) (J ∩ B) := by
        rw [Measure.map_apply_of_aemeasurable htrans_ae hJB]
    _ = (P.map ξ) (J ∩ B) := by rw [(hξ.identDistrib_translate (-s)).map_eq]
    _ = P (ξ ⁻¹' (J ∩ B)) := by rw [Measure.map_apply_of_aemeasurable hξ_ae hJB]
    _ = P ((ξ ⁻¹' J) ∩ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) := by
        rw [Set.preimage_inter]; rfl

private lemma measurableSet_circleMaxAverageRat_translate_le {Ω : Type u} {m : MeasurableSpace Ω}
    (ξ : Ω → BoundedlyFiniteMeasure UnitAddCircle) (hξ : Measurable ξ) (r : ℝ) :
    MeasurableSet {p : Ω × UnitAddCircle |
      circleMaxAverageRat ((ξ p.1).1.translate (-p.2)) ≤ ENNReal.ofReal r} := by
  have hpair : Measurable (fun p : Ω × UnitAddCircle ↦ (ξ p.1, -p.2)) :=
    (hξ.comp measurable_fst).prodMk measurable_snd.neg
  have hjoint : Measurable fun q : BoundedlyFiniteMeasure UnitAddCircle × UnitAddCircle ↦
      (q.1.1).translate q.2 :=
    measurable_translate_boundedlyFiniteMeasure_of_addGroup
  exact (hjoint.comp hpair) (measurableSet_circleMaxAverageRat_le r)

private lemma isBoundedlyFinite_translate_circle (μ : Measure UnitAddCircle) [μ.IsBoundedlyFinite]
    (s : UnitAddCircle) : (μ.translate s).IsBoundedlyFinite := by
  have hc : μ Set.univ < ∞ :=
    (inferInstance : μ.IsBoundedlyFinite).measure_lt_top_of_isBounded
      (Bornology.isBounded_univ.mpr inferInstance)
  refine ⟨fun B _ ↦ (measure_mono (Set.subset_univ B)).trans_lt ?_⟩
  rw [Measure.translate, Measure.map_apply (measurable_add_const s) MeasurableSet.univ, Set.preimage_univ]
  exact hc

private lemma measure_inter_circleMaxAverageRat_le {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure UnitAddCircle} (hξ : IsStationaryRandomMeasure ξ P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ volume) {r : ℝ} (hr : 0 < r) {A : Set Ω} (hA : MeasurableSet[
      (MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap ξ] A) :
    P (A ∩ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) =
      ∫⁻ ω in A, (1 - min (ξ ω Set.univ / ENNReal.ofReal r) 1) ∂P := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hAm : MeasurableSet A := by
    obtain ⟨J, hJ, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact hξ.measurable (jointInvariants_le _ J hJ)
  have hζξ : ∀ᵐ ω ∂P, (ξ ω).boundedlyFiniteVersion.1 = ξ ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω h
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite h
  let Λ : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Ioc 0 1)
  have hΛ : Λ Set.univ = 1 := by
    simp [Λ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  let E : Set (Ω × ℝ≥0) := {p | p.1 ∈ A ∧
    circleMaxAverageRat ((ξ p.1).boundedlyFiniteVersion.1.translate (-(((p.2 : ℝ) : UnitAddCircle)))) ≤ ENNReal.ofReal r}
  have hcoe : Measurable fun s : ℝ≥0 ↦ ((s : ℝ) : UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp NNReal.continuous_coe.measurable
  have hE : MeasurableSet E :=
    (measurable_fst hAm).inter
      (((measurable_fst.prodMk (hcoe.comp measurable_snd)) :
        Measurable fun p : Ω × ℝ≥0 ↦ (p.1, ((p.2 : ℝ) : UnitAddCircle)))
        (measurableSet_circleMaxAverageRat_translate_le _ (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable) r))
  have h1 : (P.prod Λ) E = ∫⁻ ω in A, (1 - min (ξ ω Set.univ / ENNReal.ofReal r) 1) ∂P := by
    rw [Measure.prod_apply hE, ← lintegral_indicator hAm]
    refine lintegral_congr_ae ?_
    filter_upwards [hζξ, hsing, hξ.ae_isBoundedlyFinite] with ω h1 h2 h3
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← circleMaxAverage_translate_contact_measure (ξ ω) h2 r hr,
        Measure.restrict_apply (measurable_prodMk_left hE)]
      congr 1
      ext s
      have hb := isBoundedlyFinite_translate_circle (ξ ω) (-(((s : ℝ) : UnitAddCircle)))
      change ((ω ∈ A ∧ circleMaxAverageRat ((ξ ω).boundedlyFiniteVersion.1.translate _) ≤ _) ∧ s ∈ Set.Ioc 0 1) ↔
        (s ∈ Set.Ioc 0 1 ∧ circleMaxAverage _ ≤ _)
      rw [h1, circleMaxAverage_eq_rat]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hω, h.2⟩, h.1⟩⟩
    · rw [Set.indicator_of_notMem hω]
      have hempty : Prod.mk ω ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦ hω hs.1
      rw [hempty, measure_empty]
  have h2 : (P.prod Λ) E = P (A ∩ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) := by
    have hs : ∀ s : ℝ≥0, P ((fun ω ↦ (ω, s)) ⁻¹' E) =
        P (A ∩ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) := by
      intro s
      rw [← circle_invariant_inter_translate_le ξ hξ hA ((s : ℝ) : UnitAddCircle)]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hζξ] with ω h
      change (ω ∈ A ∧ circleMaxAverageRat ((ξ ω).boundedlyFiniteVersion.1.translate _) ≤ _) ↔
        (ω ∈ A ∧ circleMaxAverageRat ((ξ ω).translate _) ≤ _)
      rw [h]
    rw [Measure.prod_apply_symm hE, lintegral_congr hs, lintegral_const, hΛ, mul_one]
  exact h2.symm.trans h1

private lemma measure_inter_lt_circleMaxAverageRat {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure UnitAddCircle} (hξ : IsStationaryRandomMeasure ξ P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ volume) {r : ℝ} (hr : 0 < r) {A : Set Ω} (hA : MeasurableSet[
      (MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap ξ] A) :
    P (A ∩ {ω | ENNReal.ofReal r < circleMaxAverageRat (ξ ω)}) =
      ∫⁻ ω in A, min (ξ ω Set.univ / ENNReal.ofReal r) 1 ∂P := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ min (ξ ω Set.univ / ENNReal.ofReal r) 1
  have hf : Measurable f :=
    (((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable).div_const _).min measurable_const
  have hB : MeasurableSet {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} :=
    hξ.measurable (measurableSet_circleMaxAverageRat_le r)
  have hsum := measure_inter_add_sdiff (μ := P) A hB
  have hdiff : A \ {ω | circleMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} =
      A ∩ {ω | ENNReal.ofReal r < circleMaxAverageRat (ξ ω)} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_le]
  have hint : (∫⁻ ω in A, (1 - f ω) ∂P) + ∫⁻ ω in A, f ω ∂P = P A := by
    rw [← lintegral_add_right _ hf, ← setLIntegral_one]
    exact lintegral_congr fun ω ↦ tsub_add_cancel_of_le (min_le_right _ _)
  have hle := measure_inter_circleMaxAverageRat_le hξ hsing hr hA
  rw [hdiff, ← hint, hle] at hsum
  refine (ENNReal.add_right_inj ?_).1 hsum
  rw [← hle]
  exact measure_ne_top P _

private lemma measurable_apply_univ_jointInvariants :
    Measurable[MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))]
      fun μ : Measure UnitAddCircle ↦ μ Set.univ := by
  intro B hB
  have hm : MeasurableSet ((fun μ : Measure UnitAddCircle ↦ μ Set.univ) ⁻¹' B) :=
    Measure.measurable_coe MeasurableSet.univ hB
  refine MeasurableSpace.measurableSet_inf.2 ⟨hm, MeasurableSpace.measurableSet_iInf.2 fun s ↦ ?_⟩
  refine MeasurableSpace.measurableSet_invariants.2 ⟨hm, ?_⟩
  ext μ
  have h : μ.translate s Set.univ = μ Set.univ := by
    rw [Measure.translate, Measure.map_apply (measurable_add_const s) MeasurableSet.univ, Set.preimage_univ]
  change μ.translate s Set.univ ∈ B ↔ μ Set.univ ∈ B
  rw [h]

/-- [kallenberg2021], Theorem 25.27 (ballot theorem), in the cyclic case: let `ξ` be a random
measure on `[0, 1)`, stationary for the addition modulo `1`, and almost surely singular. On an
extension of the probability space there is a uniform variable `σ`, independent of `𝓘_ξ`, with
`σ sup_{t > 0} t⁻¹ ξ [0, t] = ξ [0, 1)` almost surely. The interval `[0, 1)` is represented by the
circle `ℝ/ℤ`, and `[0, t]` by its image, which is the whole circle for `t ≥ 1`. -/
theorem exists_extension_uniform_mul_iSup_eq_apply_univ_of_unitAddCircle {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure UnitAddCircle} (hξ : IsStationaryRandomMeasure ξ P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ volume) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap fun ω ↦ ξ (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) *
            ⨆ (t : ℝ) (_ : 0 < t), (ENNReal.ofReal t)⁻¹ * ξ (π ω) ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Icc 0 t) =
          ξ (π ω) Set.univ := by
  have h𝓖 : (MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap ξ ≤ m :=
    (MeasurableSpace.comap_mono (jointInvariants_le _)).trans hξ.measurable.comap_le
  obtain ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, hind, hmul⟩ :=
    exists_extension_uniform_mul_eq_of_tail_eq h𝓖 (P := P) (Y := fun ω ↦ ξ ω Set.univ)
      (measurable_apply_univ_jointInvariants.comp (comap_measurable ξ))
      (M := fun ω ↦ circleMaxAverageRat (ξ ω)) (measurable_circleMaxAverageRat.comp hξ.measurable)
      fun A hA r hr ↦ measure_inter_lt_circleMaxAverageRat hξ hsing hr hA
  refine ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, ?_, ?_⟩
  · rw [MeasurableSpace.comap_comp] at hind
    exact hind
  · filter_upwards [hmul, hπ.quasiMeasurePreserving.ae hξ.ae_isBoundedlyFinite] with ω h1 h2
    rw [← circleMaxAverage_eq_rat] at h1
    exact h1

end Kallenberg.Internal.ErgodicTheory
