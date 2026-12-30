/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceDiffusion
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Martingale.OptionalTimes
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-! # Auxiliary results: An undetermined absorbing atom

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace FreeAtom

/-- The sequence of atoms `2⁻ⁿ⁻¹`, decreasing to `0`. -/
private noncomputable def atomPoints (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (n + 1)

/-- The measure `dx` on `[0, 1]` plus a unit mass at every `2⁻ⁿ⁻¹`. -/
private noncomputable def freeAtomMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1) + Measure.sum (fun n : ℕ ↦ Measure.dirac (atomPoints n))

/-- The previous measure with an extra unit mass at `0`. -/
private noncomputable def freeAtomMeasure' : Measure ℝ :=
  freeAtomMeasure + Measure.dirac 0

/-- The points `2⁻ⁿ⁻¹` are positive. -/
private lemma atomPoints_pos (n : ℕ) : 0 < atomPoints n := by
  unfold atomPoints
  positivity

/-- The points `2⁻ⁿ⁻¹` lie in `[0, 1]`. -/
private lemma atomPoints_mem_Icc (n : ℕ) : atomPoints n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(atomPoints_pos n).le, ?_⟩
  unfold atomPoints
  have h : ((2 : ℝ)⁻¹) ≤ 1 := by norm_num
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) h

/-- The points `2⁻ⁿ⁻¹` are at most `1/2`. -/
private lemma atomPoints_le_half (n : ℕ) : atomPoints n ≤ 1 / 2 := by
  unfold atomPoints
  have h : ((2 : ℝ)⁻¹) ^ (n + 1) ≤ ((2 : ℝ)⁻¹) ^ 1 := by
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  simpa using h

/-- The points `2⁻ⁿ⁻¹` tend to `0`. -/
private lemma atomPoints_tendsto_zero : Tendsto atomPoints atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have h' : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 1)
  exact h'

/-- The clock of the measure `dx` on `[0, 1]` plus the Dirac atoms, written as a sum. -/
private lemma lintegral_freeAtomMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂freeAtomMeasure = (∫⁻ y in Set.Icc 0 1, f y ∂volume) + ∑' n : ℕ, f (atomPoints n) := by
  unfold freeAtomMeasure
  rw [lintegral_add_measure, lintegral_sum_measure]
  congr 1
  simp only [lintegral_dirac]

/-- The clock of the measure with the extra atom at `0`. -/
private lemma lintegral_freeAtomMeasure' (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂freeAtomMeasure' = (∫⁻ y, f y ∂freeAtomMeasure) + f 0 := by
  unfold freeAtomMeasure'
  rw [lintegral_add_measure, lintegral_dirac]

/-- The measure `dx` on `[0, 1]` plus the Dirac atoms is carried by `[0, 1]`. -/
private lemma freeAtomMeasure_compl_Icc : freeAtomMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
  unfold freeAtomMeasure
  rw [Measure.add_apply, Measure.sum_apply _ hmeas]
  have h1 : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply hmeas, Set.compl_inter_self, measure_empty]
  have h2 : (∑' n : ℕ, Measure.dirac (atomPoints n) (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun n ↦ ?_
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    exact fun h => h (atomPoints_mem_Icc n)
  rw [h1, h2, zero_add]

/-- The atom sequence is summable in `ℝ`. -/
private lemma summable_atomPoints_real : Summable atomPoints := by
  have hg : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (summable_nat_add_iff 1).2 hg

/-- The sum of the norms of the atom points is finite in `[0, ∞]`. -/
private lemma tsum_enorm_atomPoints_lt_top : (∑' n : ℕ, ‖atomPoints n‖ₑ) < ∞ := by
  have h : (fun n : ℕ => ‖atomPoints n‖ₑ) = fun n => ENNReal.ofReal (atomPoints n) := by
    funext n
    exact Real.enorm_eq_ofReal (atomPoints_pos n).le
  rw [h]
  exact summable_atomPoints_real.tsum_ofReal_lt_top

/-- The measure `freeAtomMeasure` satisfies the static conditions of a speed measure on `[0, 1]`. -/
private lemma base_freeAtomMeasure : SpeedSupport.Base (Set.Icc (0 : ℝ) 1) freeAtomMeasure := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  · rw [closure_Icc]
    exact freeAtomMeasure_compl_Icc
  · intro a ha b hb hab
    rw [interior_Icc] at ha hb
    have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1.le hb.2.le
    have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc a b) = ENNReal.ofReal (b - a) := by
      rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    have hdirac : (∑' n : ℕ, Measure.dirac (atomPoints n) (Set.Icc a b)) < ∞ := by
      have hge : ∀ᶠ n : ℕ in atTop, atomPoints n < a :=
        atomPoints_tendsto_zero.eventually (Iio_mem_nhds ha.1)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hge
      have hsum_eq : (∑' n : ℕ, Measure.dirac (atomPoints n) (Set.Icc a b)) =
          ∑ n ∈ Finset.range N, Measure.dirac (atomPoints n) (Set.Icc a b) := by
        rw [tsum_eq_sum]
        intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        have hlt : atomPoints n < a := hN n hn
        rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
        intro hmem
        exact not_le_of_gt hlt hmem.1
      rw [hsum_eq]
      have hle : (∑ n ∈ Finset.range N, Measure.dirac (atomPoints n) (Set.Icc a b)) ≤
          ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun n _ => by
          rw [Measure.dirac_apply' _ hmeas]
          exact Set.indicator_le_self _ _ _
      refine hle.trans_lt ?_
      simp
    have hval : freeAtomMeasure (Set.Icc a b) =
        ENNReal.ofReal (b - a) + ∑' n : ℕ, Measure.dirac (atomPoints n) (Set.Icc a b) := by
      unfold freeAtomMeasure
      rw [Measure.add_apply, Measure.sum_apply _ hmeas, hvol]
    rw [hval]
    constructor
    · exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).trans_le le_self_add
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hdirac⟩

/-- The integral of `1` against Lebesgue measure on `[0, 1]` is finite. -/
private lemma setLIntegral_Icc_one_lt_top : (∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume) < ∞ := by
  rw [← lintegral_indicator measurableSet_Icc]
  simp [Real.volume_Icc]

/-- The measure `freeAtomMeasure` has finite first moment near the endpoints of `[0, 1]`. -/
private lemma mem_freeAtomMeasure :
    ∀ e ∈ Set.Icc (0 : ℝ) 1 \ interior (Set.Icc (0 : ℝ) 1),
      ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂freeAtomMeasure < ∞ := by
  have hdiff : Set.Icc (0 : ℝ) 1 \ interior (Set.Icc (0 : ℝ) 1) = {0, 1} := by
    rw [interior_Icc]
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hnot⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hxpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx0)
        by_contra hx1
        exact hnot ⟨hxpos, lt_of_le_of_ne h1 hx1⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simp⟩
  intro e he
  rw [hdiff] at he
  rcases he with rfl | rfl
  · refine ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, ?_⟩
    let f : ℝ → ℝ≥0∞ := fun y => ‖y‖ₑ
    have hUmeas : MeasurableSet (Set.Ioo (-1 : ℝ) 1) := measurableSet_Ioo
    calc
      ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ‖y - (0 : ℝ)‖ₑ ∂freeAtomMeasure
          = ∫⁻ y in Set.Ioo (-1 : ℝ) 1, f y ∂freeAtomMeasure := by simp [f]
      _ = ∫⁻ y, (Set.Ioo (-1 : ℝ) 1).indicator f y ∂freeAtomMeasure :=
            (lintegral_indicator hUmeas f).symm
      _ = (∫⁻ y in Set.Icc (0 : ℝ) 1, (Set.Ioo (-1 : ℝ) 1).indicator f y ∂volume) +
              ∑' n : ℕ, (Set.Ioo (-1 : ℝ) 1).indicator f (atomPoints n) :=
            lintegral_freeAtomMeasure _
      _ ≤ (∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume) +
              ∑' n : ℕ, f (atomPoints n) := by
            refine add_le_add ?_ ?_
            · refine setLIntegral_mono measurable_const fun y hy => ?_
              by_cases hU : y ∈ Set.Ioo (-1 : ℝ) 1
              · rw [Set.indicator_of_mem hU]
                have hyabs : |y| ≤ 1 := by
                  rw [abs_of_nonneg hy.1]
                  exact hy.2
                simpa [f, Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_one.2 hyabs
              · rw [Set.indicator_of_notMem hU]
                exact zero_le
            · exact ENNReal.tsum_le_tsum fun n => Set.indicator_le_self _ _ _
      _ < ∞ := by
            refine ENNReal.add_lt_top.2 ⟨setLIntegral_Icc_one_lt_top, ?_⟩
            have h : (fun n : ℕ => f (atomPoints n)) = fun n => ‖atomPoints n‖ₑ := rfl
            rw [h]
            exact tsum_enorm_atomPoints_lt_top
  · refine ⟨Set.Ioo (1 / 2 : ℝ) 2, isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, ?_⟩
    have hUmeas : MeasurableSet (Set.Ioo (1 / 2 : ℝ) 2) := measurableSet_Ioo
    have hnotmem : ∀ n : ℕ, atomPoints n ∉ Set.Ioo (1 / 2 : ℝ) 2 := by
      intro n hmem
      exact not_lt_of_ge (atomPoints_le_half n) hmem.1
    calc
      ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 2, ‖y - (1 : ℝ)‖ₑ ∂freeAtomMeasure
          = ∫⁻ y, (Set.Ioo (1 / 2 : ℝ) 2).indicator (fun y => ‖y - 1‖ₑ) y ∂freeAtomMeasure :=
            (lintegral_indicator hUmeas (fun y : ℝ => ‖y - 1‖ₑ)).symm
      _ = (∫⁻ y in Set.Icc (0 : ℝ) 1, (Set.Ioo (1 / 2 : ℝ) 2).indicator (fun y => ‖y - 1‖ₑ) y ∂volume) +
              ∑' n : ℕ, (Set.Ioo (1 / 2 : ℝ) 2).indicator (fun y => ‖y - 1‖ₑ) (atomPoints n) :=
            lintegral_freeAtomMeasure _
      _ = ∫⁻ y in Set.Icc (0 : ℝ) 1, (Set.Ioo (1 / 2 : ℝ) 2).indicator (fun y => ‖y - 1‖ₑ) y ∂volume := by
            have hsum0 : (∑' n : ℕ,
                (Set.Ioo (1 / 2 : ℝ) 2).indicator (fun y => ‖y - 1‖ₑ) (atomPoints n)) = 0 := by
              rw [ENNReal.tsum_eq_zero]
              intro n
              rw [Set.indicator_of_notMem (hnotmem n)]
            rw [hsum0, add_zero]
      _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by
            refine setLIntegral_mono measurable_const fun y hy => ?_
            by_cases hU : y ∈ Set.Ioo (1 / 2 : ℝ) 2
            · rw [Set.indicator_of_mem hU]
              have hyabs : |y - 1| ≤ 1 := by
                rw [abs_le]
                constructor <;> linarith [hy.1, hy.2]
              simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_one.2 hyabs
            · rw [Set.indicator_of_notMem hU]
              exact zero_le
      _ < ∞ := setLIntegral_Icc_one_lt_top

/-- Up to and including the first hitting time of `0`, the occupation density at `0` vanishes. -/
private lemma occDensity_zero_le_firstHitTime {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ firstHitTime (0 : ℝ) w.1) :
    Internal.LocalTime.occDensity 0 s w = 0 := by
  rcases eq_or_lt_of_le hs with heq | hlt
  · by_cases hs0 : s = 0
    · subst hs0
      exact Internal.LocalTime.occDensity_zero_time 0 w
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
      have hcont := Internal.LocalTime.continuous_occDensity_time hw (0 : ℝ)
      have hlim : Tendsto (fun r : ℝ≥0 ↦ Internal.LocalTime.occDensity 0 r w) (𝓝[<] s)
          (𝓝 (Internal.LocalTime.occDensity 0 s w)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r : ℝ≥0 in 𝓝[<] s, Internal.LocalTime.occDensity 0 r w = 0 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hnot : (0 : ℝ) ∉ w.1 '' Set.Iic r := by
          rintro ⟨u, hu, hu0⟩
          have hle : firstHitTime (0 : ℝ) w.1 ≤ (u : WithTop ℝ≥0) := sInf_le ⟨u, hu0, rfl⟩
          have hle1 : (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hu
          have hlt2 : (r : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hr
          have hτs : firstHitTime (0 : ℝ) w.1 = (s : WithTop ℝ≥0) := heq.symm
          rw [hτs] at hle
          exact (lt_irrefl _) ((hle.trans hle1).trans_lt hlt2)
        exact Internal.LocalTime.occDensity_eq_zero_of_not_mem_image hw hnot
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm))
  · have hnot : (0 : ℝ) ∉ w.1 '' Set.Iic s := by
      rintro ⟨u, hu, hu0⟩
      have hle : firstHitTime (0 : ℝ) w.1 ≤ (u : WithTop ℝ≥0) := sInf_le ⟨u, hu0, rfl⟩
      have hle1 : (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hu
      exact (lt_irrefl _) (lt_of_lt_of_le hlt (le_trans hle hle1))
    exact Internal.LocalTime.occDensity_eq_zero_of_not_mem_image hw hnot

/-- There is a strictly positive rational in `(0, u)` for every `u > 0`. -/
private lemma exists_nnrat_pos_lt {u : ℝ≥0} (hu : 0 < u) :
    ∃ q : ℚ≥0, 0 < (q : ℝ≥0) ∧ (q : ℝ≥0) < u := by
  obtain ⟨q, hq0, hqu⟩ := exists_rat_btwn (show (0 : ℝ) < (u : ℝ) from NNReal.coe_lt_coe.2 hu)
  have hqnn : 0 ≤ q := by exact_mod_cast hq0.le
  refine ⟨⟨q, hqnn⟩, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    exact hq0
  · rw [← NNReal.coe_lt_coe]
    exact hqu

/-- After the first hitting time of `0`, the occupation density at `0` of the shifted Brownian path
is positive. -/
private lemma ae_occDensity_shift_firstHitTime_pos {W : Kernel ℝ (ContinuousPath ℝ)}
    (hW : IsRealBrownianFamily W) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ u : ℝ≥0, 0 < u →
      0 < Internal.LocalTime.occDensity 0 u (w.shift ((firstHitTime (0 : ℝ) w.1).untopD 0)) := by
  classical
  let T : ContinuousPath ℝ → WithTop ℝ≥0 := fun w ↦ firstHitTime (0 : ℝ) w.1
  have hT : IsStoppingTime (Filtration.pathRightCont Continuous) T :=
    HitEvents.stop (isClosed_singleton (x := (0 : ℝ)))
  let G : Set (ContinuousPath ℝ) :=
    {w | ∀ q : ℚ≥0, 0 < (q : ℝ≥0) → 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w}
  have hG : MeasurableSet G := by
    have hm (u : ℝ≥0) : Measurable fun w : ContinuousPath ℝ ↦ Internal.LocalTime.occDensity 0 u w :=
      Measurable.mono (Internal.LocalTime.adapted_occDensity 0 u)
        ((Filtration.pathRightCont (S := ℝ) Continuous).le u) le_rfl
    have hqmeas (q : ℚ≥0) : MeasurableSet
        {w : ContinuousPath ℝ | 0 < (q : ℝ≥0) → 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w} := by
      by_cases hq : 0 < (q : ℝ≥0)
      · have : {w : ContinuousPath ℝ | 0 < (q : ℝ≥0) → 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w} =
            {w | 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w} := by
          ext w
          simp [hq]
        rw [this]
        exact measurableSet_lt measurable_const (hm (q : ℝ≥0))
      · have : {w : ContinuousPath ℝ | 0 < (q : ℝ≥0) → 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w} =
            Set.univ := by
          ext w
          simp [hq]
        rw [this]
        exact MeasurableSet.univ
    have he : G = ⋂ q : ℚ≥0,
        {w : ContinuousPath ℝ | 0 < (q : ℝ≥0) → 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) w} := by
      ext w
      simp [G]
    rw [he]
    exact MeasurableSet.iInter hqmeas
  have hGy : W 0 Gᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [BrownianLevels.start hW 0] with w hw
    intro hGc
    exact hGc fun q hq => hw.1 q hq
  let F : Set (ContinuousPath ℝ) := {w | T w ≠ ⊤}
  have hF : MeasurableSet[hT.ambientSpace] F :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hT (measurableSet_singleton ⊤).compl
  have hFm : MeasurableSet F := hF.1
  have hhit (w : ContinuousPath ℝ) (hw : w ∈ F) : w.1 ((T w).untopD 0) = 0 := by
    cases h : firstHitTime (0 : ℝ) w.1 with
    | top => exact absurd h hw
    | coe t =>
      have h' : T w = t := h
      rw [h']
      exact ((firstHitTime_eq_coe_iff w.2 (0 : ℝ) t).1 h).1
  have hσ : Measurable fun w : ContinuousPath ℝ => (T w).untopD 0 := hT.measurable'.untopD 0
  have hTfam := Internal.LocalTime.isTranslationFamily_of_isRealBrownianFamily hW
  have hint : ∫⁻ w in F, Gᶜ.indicator (1 : ContinuousPath ℝ → ℝ≥0∞) (w.shift ((T w).untopD 0)) ∂W x = 0 := by
    rw [hTfam.setLIntegral_shift x hT hF (fun _ h => h) (measurable_one.indicator hG.compl)]
    rw [setLIntegral_congr_fun (g := fun _ => 0) hFm fun w hw => ?_]
    · simp
    · simp only
      rw [hhit w hw, lintegral_indicator_one hG.compl, hGy]
  have hshift : ∀ᵐ w ∂W x, w ∈ F → w.shift ((T w).untopD 0) ∈ G := by
    have hm : Measurable fun w : ContinuousPath ℝ =>
        Gᶜ.indicator (1 : ContinuousPath ℝ → ℝ≥0∞) (w.shift ((T w).untopD 0)) :=
      (measurable_one.indicator hG.compl).comp (Internal.LocalTime.measurable_continuousPath_shift hσ)
    filter_upwards [(ae_restrict_iff' hFm).1 ((lintegral_eq_zero_iff hm).1 hint)] with w hw hwF
    by_contra hn
    have h := hw hwF
    rw [Set.indicator_of_mem (show w.shift ((T w).untopD 0) ∈ Gᶜ from hn)] at h
    exact one_ne_zero h
  filter_upwards [hshift, BrownianLevels.start hW x, Internal.LocalTime.ae_isOccGood hW x]
    with w hw hstart_w hgood
  intro u hu
  have hwF : w ∈ F := by
    obtain ⟨t, ht⟩ := hstart_w.2.2 0
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t, ht, rfl⟩)
  obtain ⟨q, hq, hqu⟩ := exists_nnrat_pos_lt hu
  have hpos_q : 0 < Internal.LocalTime.occDensity 0 (q : ℝ≥0) (w.shift ((T w).untopD 0)) := hw hwF q hq
  have hwgood : LocalTime.IsOccGood (w.shift ((T w).untopD 0)) :=
    Internal.LocalTime.isOccGood_shift hgood ((T w).untopD 0)
  exact lt_of_lt_of_le hpos_q (Internal.LocalTime.occDensity_mono hwgood 0 hqu.le)

/-- After the first hitting time of `0`, the clock of `freeAtomMeasure` is infinite. -/
private lemma levelClock_freeAtomMeasure_eq_top_of_firstHitTime_lt {w : ContinuousPath ℝ}
    (hw : LocalTime.IsOccGood w) {t : ℝ≥0} (hτ : (t : WithTop ℝ≥0) = firstHitTime (0 : ℝ) w.1)
    (hpos : ∀ u : ℝ≥0, 0 < u → 0 < Internal.LocalTime.occDensity 0 u (w.shift t))
    {s : ℝ≥0} (hst : t < s) :
    levelClock freeAtomMeasure Internal.LocalTime.occDensity s w = ∞ := by
  have hpos_s : 0 < Internal.LocalTime.occDensity 0 s w := by
    have hadd := Internal.LocalTime.occDensity_add hw 0 t (s - t)
    have hzero : Internal.LocalTime.occDensity 0 t w = 0 :=
      occDensity_zero_le_firstHitTime hw (le_of_eq hτ)
    have hts : t + (s - t) = s := add_tsub_cancel_of_le hst.le
    rw [← hts, hadd, hzero, zero_add]
    exact hpos (s - t) (tsub_pos_of_lt hst)
  have hcont := Internal.LocalTime.continuous_occDensity_spatial hw s
  let c : ℝ := Internal.LocalTime.occDensity 0 s w / 2
  have hc : 0 < c := half_pos hpos_s
  have hev : {y : ℝ | c < Internal.LocalTime.occDensity y s w} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const hcont).mem_nhds (half_lt_self hpos_s)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hle_c : ∀ y ∈ Metric.ball (0 : ℝ) ε, c ≤ Internal.LocalTime.occDensity y s w := fun y hy =>
    (hball hy).le
  have hge : ∀ᶠ n : ℕ in atTop, atomPoints n < ε :=
    atomPoints_tendsto_zero.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hge
  have hNmem : ∀ n ≥ N, atomPoints n ∈ Metric.ball (0 : ℝ) ε := by
    intro n hn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (atomPoints_pos n)]
    exact hN n hn
  have hsum_top : (∑' n : ℕ, ENNReal.ofReal (Internal.LocalTime.occDensity (atomPoints n) s w)) = ∞ := by
    let S : Set ℕ := {n : ℕ | N ≤ n}
    have hSinf : S.Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ => N + k)
        (fun a b h => Nat.add_left_cancel h) (fun k => by simp [S])
    let infiniteS : Infinite S := hSinf.to_subtype
    have hconst_top : (∑' _ : S, ENNReal.ofReal c) = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hc).ne'
    have hle_tsum : (∑' _ : S, ENNReal.ofReal c) ≤
        ∑' n : ℕ, ENNReal.ofReal (Internal.LocalTime.occDensity (atomPoints n) s w) := by
      calc (∑' _ : S, ENNReal.ofReal c)
          = ∑' n : ℕ, S.indicator (fun _ : ℕ => ENNReal.ofReal c) n := tsum_subtype S (fun _ : ℕ => ENNReal.ofReal c)
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (Internal.LocalTime.occDensity (atomPoints n) s w) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            by_cases hn : n ∈ S
            · rw [Set.indicator_of_mem hn]
              exact ENNReal.ofReal_le_ofReal (hle_c (atomPoints n) (hNmem n hn))
            · rw [Set.indicator_of_notMem hn]
              exact zero_le
    exact top_unique (hconst_top ▸ hle_tsum)
  have hclock : levelClock freeAtomMeasure Internal.LocalTime.occDensity s w =
      (∫⁻ y in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂volume) +
        ∑' n : ℕ, ENNReal.ofReal (Internal.LocalTime.occDensity (atomPoints n) s w) := by
    unfold levelClock
    exact lintegral_freeAtomMeasure _
  rw [hclock, hsum_top, add_top]

/-- The two clocks of `freeAtomMeasure` and `freeAtomMeasure'` agree almost surely, for all times
together. -/
private lemma ae_clockChangedProcess_eq {W : Kernel ℝ (ContinuousPath ℝ)}
    {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} (hW : IsRealBrownianFamily W)
    (hL : IsOccupationDensityField W L) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ t : ℝ≥0,
      clockChangedProcess (levelClock freeAtomMeasure' L) (fun s ω => ω.1 s) t w =
      clockChangedProcess (levelClock freeAtomMeasure L) (fun s ω => ω.1 s) t w := by
  have hocc : IsOccupationDensityField W Internal.LocalTime.occDensity :=
    { ae_nonneg := fun x ↦ (Internal.LocalTime.ae_isOccGood hW x).mono fun w hw y t ↦
        Internal.LocalTime.occDensity_nonneg y t w
      ae_continuous := fun x ↦ (Internal.LocalTime.ae_isOccGood hW x).mono fun w hw ↦
        Internal.LocalTime.continuous_occDensity_uncurry hw
      ae_map_eq_withDensity := fun x ↦ (Internal.LocalTime.ae_isOccGood hW x).mono fun w hw t ↦
        ((Internal.LocalTime.isOccGood_iff w).1 hw).2.2 t }
  have hL_eq := (Internal.LocalTime.exists_isOccupationDensityField_and_unique hW).2 L Internal.LocalTime.occDensity hL hocc x
  filter_upwards [hL_eq, Internal.LocalTime.ae_isOccGood hW x, BrownianLevels.start hW x,
    ae_occDensity_shift_firstHitTime_pos hW x]
    with w hLw hgood hstart hshiftpos
  intro t
  let τ : WithTop ℝ≥0 := firstHitTime (0 : ℝ) w.1
  have hτfin : τ < ⊤ := by
    obtain ⟨r, hr⟩ := hstart.2.2 0
    exact lt_of_le_of_lt (sInf_le ⟨r, hr, rfl⟩) (WithTop.coe_lt_top r)
  have hL_clock (s : ℝ≥0) : levelClock freeAtomMeasure' L s w = levelClock freeAtomMeasure L s w := by
    have hc_eq : ∀ (ν : Measure ℝ) (s : ℝ≥0),
        levelClock ν L s w = levelClock ν Internal.LocalTime.occDensity s w := by
      intro ν s
      unfold levelClock
      refine lintegral_congr fun y => ?_
      rw [hLw y s]
    rw [hc_eq freeAtomMeasure' s, hc_eq freeAtomMeasure s]
    have hsplit : levelClock freeAtomMeasure' Internal.LocalTime.occDensity s w =
        levelClock freeAtomMeasure Internal.LocalTime.occDensity s w +
          ENNReal.ofReal (Internal.LocalTime.occDensity 0 s w) := by
      unfold levelClock
      rw [lintegral_freeAtomMeasure' (fun y => ENNReal.ofReal (Internal.LocalTime.occDensity y s w))]
    rw [hsplit]
    rcases lt_or_ge τ (s : WithTop ℝ≥0) with hlt | hle
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτfin.ne
      have hrs : r < s := by
        have hlt' : (r : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by
          rw [hr]
          exact hlt
        exact WithTop.coe_lt_coe.1 hlt'
      have hshiftpos_r : ∀ u : ℝ≥0, 0 < u → 0 < Internal.LocalTime.occDensity 0 u (w.shift r) := by
        intro u hu
        have h := hshiftpos u hu
        have hτr : firstHitTime (0 : ℝ) w.1 = (r : WithTop ℝ≥0) := hr.symm
        rw [hτr, WithTop.untopD_coe] at h
        exact h
      have hinfinite : levelClock freeAtomMeasure Internal.LocalTime.occDensity s w = ∞ :=
        levelClock_freeAtomMeasure_eq_top_of_firstHitTime_lt hgood hr hshiftpos_r hrs
      rw [hinfinite]
      simp
    · have hzero : Internal.LocalTime.occDensity 0 s w = 0 := occDensity_zero_le_firstHitTime hgood hle
      rw [hzero, ENNReal.ofReal_zero, add_zero]
  have hinv (u : ℝ≥0∞) : inverseRate (levelClock freeAtomMeasure' L) u w =
      inverseRate (levelClock freeAtomMeasure L) u w := by
    have hset : {s : ℝ≥0 | (s, w) ∈ {p : ℝ≥0 × ContinuousPath ℝ |
        u < levelClock freeAtomMeasure' L p.1 p.2}} =
        {s : ℝ≥0 | (s, w) ∈ {p : ℝ≥0 × ContinuousPath ℝ |
          u < levelClock freeAtomMeasure L p.1 p.2}} := by
      ext s
      simp only [Set.mem_ofPred_eq, hL_clock s]
    unfold inverseRate debut
    rw [hset]
  unfold clockChangedProcess
  rw [hinv (t : ℝ≥0∞)]

/-- The measure `freeAtomMeasure` gives mass `0` to the singleton `{0}`. -/
private lemma freeAtomMeasure_singleton_zero : freeAtomMeasure ({0} : Set ℝ) = 0 := by
  have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  unfold freeAtomMeasure
  rw [Measure.add_apply, Measure.sum_apply _ hmeas]
  have h1 : volume.restrict (Set.Icc (0 : ℝ) 1) {0} = 0 := by
    rw [Measure.restrict_apply hmeas]
    simp
  have h2 : (∑' n : ℕ, Measure.dirac (atomPoints n) {0}) = 0 := by
    rw [ENNReal.tsum_eq_zero]
    intro n
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    intro hmem
    have hpos := atomPoints_pos n
    rw [Set.mem_singleton_iff] at hmem
    linarith
  rw [h1, h2, zero_add]

/-- The measure `freeAtomMeasure'` gives mass `1` to the singleton `{0}`. -/
private lemma freeAtomMeasure'_singleton_zero : freeAtomMeasure' ({0} : Set ℝ) = 1 := by
  unfold freeAtomMeasure'
  rw [Measure.add_apply, freeAtomMeasure_singleton_zero, zero_add]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton 0)

/-- The measure `freeAtomMeasure'` is carried by `[0, 1]`. -/
private lemma freeAtomMeasure'_compl_closure :
    freeAtomMeasure' (closure (Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
  rw [closure_Icc]
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
  unfold freeAtomMeasure'
  rw [Measure.add_apply, freeAtomMeasure_compl_Icc, zero_add]
  rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
  intro hmem
  exact hmem ⟨le_rfl, zero_le_one⟩

/-- On segments of `(0, 1)`, the measure `freeAtomMeasure'` agrees with `freeAtomMeasure`. -/
private lemma freeAtomMeasure'_apply_Icc {a b : ℝ} (ha : 0 < a) :
    freeAtomMeasure' (Set.Icc a b) = freeAtomMeasure (Set.Icc a b) := by
  unfold freeAtomMeasure'
  rw [Measure.add_apply, Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_notMem]
  · simp
  · intro hmem
    exact not_le_of_gt ha hmem.1

/-- The measure `freeAtomMeasure'` is also a time-change measure for the same diffusion. -/
private lemma isTimeChangeMeasure_freeAtomMeasure' {P : Kernel EReal (ContinuousPath EReal)}
    (hPν : IsTimeChangeMeasure (Set.Icc (0 : ℝ) 1) P freeAtomMeasure) :
    IsTimeChangeMeasure (Set.Icc (0 : ℝ) 1) P freeAtomMeasure' where
  measure_compl_closure := freeAtomMeasure'_compl_closure
  measure_Icc := by
    intro a ha b hb hab
    rw [interior_Icc] at ha hb
    rw [freeAtomMeasure'_apply_Icc ha.1]
    exact hPν.measure_Icc a (by rwa [interior_Icc]) b (by rwa [interior_Icc]) hab
  map_eq := by
    intro W L hW hL x hx
    rw [hPν.map_eq W L hW hL x hx]
    refine Measure.map_congr ?_
    filter_upwards [ae_clockChangedProcess_eq hW hL x] with w hw
    funext t
    exact congrArg (fun r : ℝ => (r : EReal)) (hw t).symm

end FreeAtom

/-- A counterexample to uniqueness in [kallenberg2021], Theorem 33.9 (i), without a convention for
the mass at absorbing endpoints. On `I = [0, 1]`, let `ν` be Lebesgue measure on `[0, 1]` plus a
unit mass at each `2⁻ⁿ⁻¹` for `n ≥ 0`. The measures `ν` and `ν + δ₀` give the same regular diffusion
on a natural scale and have different masses at the absorbing endpoint `0`. -/
theorem exists_isTimeChangeMeasure_ne :
    ∃ P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Icc 0 1) P ∧ IsOnNaturalScale (Set.Icc 0 1) P ∧
      ∃ ν ν' : Measure ℝ, IsTimeChangeMeasure (Set.Icc 0 1) P ν ∧ IsTimeChangeMeasure (Set.Icc 0 1) P ν' ∧ ν {0} ≠ ν' {0} := by
  have hI : (Set.Icc (0 : ℝ) 1).OrdConnected := inferInstance
  have hI₀ : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hBase := FreeAtom.base_freeAtomMeasure
  have hnot : ∀ e ∈ closure (Set.Icc (0 : ℝ) 1) \ Set.Icc (0 : ℝ) 1, e ∈ FreeAtom.freeAtomMeasure.singularitySet := by
    intro e he
    rw [closure_Icc] at he
    exact absurd he.1 he.2
  obtain ⟨P, ⟨hPreg, hPnat, hPν⟩, -⟩ :=
    Kallenberg.Internal.OneDimensionalDiffusions.existsUnique_isRegularDiffusion_of_measure
      hI hI₀ hBase.2.2.1 hBase.2.2.2 FreeAtom.mem_freeAtomMeasure hnot
  have hPν' : IsTimeChangeMeasure (Set.Icc (0 : ℝ) 1) P FreeAtom.freeAtomMeasure' :=
    FreeAtom.isTimeChangeMeasure_freeAtomMeasure' hPν
  refine ⟨P, hPreg, hPnat, FreeAtom.freeAtomMeasure, FreeAtom.freeAtomMeasure', hPν, hPν', ?_⟩
  rw [FreeAtom.freeAtomMeasure_singleton_zero, FreeAtom.freeAtomMeasure'_singleton_zero]
  exact zero_ne_one

end Kallenberg.Internal.OneDimensionalDiffusions
