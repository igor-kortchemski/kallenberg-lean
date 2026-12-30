/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule

/-! # Auxiliary results: Deterministic calculus of the measure of a path

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- A measure without mass at `0` that agrees with `pathMeasure a` on every interval `(0, t]` equals
`pathMeasure a`, for a nondecreasing continuous path `a` starting from an arbitrary value. -/
theorem pathMeasure_eq_of_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    {ν : Measure ℝ≥0} (hν0 : ν {0} = 0)
    (hν : ∀ t, ν (Set.Ioc 0 t) = ENNReal.ofReal (a t - a 0)) :
    pathMeasure a = ν := by
  have hrc : IsRightContinuous a := hac.isRightContinuous
  refine Kallenberg.Internal.PointProcesses.measure_ext_Ioc_zero
    (Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha hrc) hν0 ?_ ?_
  · intro t
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).1 0 t]
    exact ENNReal.ofReal_ne_top
  · intro t
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).1 0 t, hν t]

/-- A nondecreasing continuous path is determined by its path measure and its value at `0`. -/
theorem eq_of_pathMeasure_eq {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (hb : Monotone b) (hbc : Continuous b) (h0 : a 0 = b 0) (h : pathMeasure a = pathMeasure b) :
    a = b := by
  funext t
  have ha_spec := (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 0 t
  have hb_spec := (Kallenberg.Internal.Compensator.pathMeasure_spec hb hbc.isRightContinuous).1 0 t
  have hof : ENNReal.ofReal (a t - a 0) = ENNReal.ofReal (b t - b 0) := by
    rw [← ha_spec, ← hb_spec, h]
  have hsub : a t - a 0 = b t - b 0 :=
    (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (ha zero_le))
      (sub_nonneg.2 (hb zero_le))).1 hof
  linarith

/-- The image of the path measure of the shifted path by `t ↦ s + t` is the restriction of
`pathMeasure a` to `(s, ∞)`. -/
private lemma pathMeasure_shift_map {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (s : ℝ≥0) :
    (pathMeasure (fun t ↦ a (s + t) - a s)).map (fun t : ℝ≥0 ↦ s + t) =
      (pathMeasure a).restrict (Set.Ioi s) := by
  let b : ℝ≥0 → ℝ := fun t ↦ a (s + t) - a s
  let hshift : ℝ≥0 → ℝ≥0 := fun t ↦ s + t
  have hshifttop : Continuous hshift := continuous_const.add continuous_id
  have hbm : Monotone b := fun x y hxy ↦
    sub_le_sub_right (ha (add_le_add_right hxy s)) (a s)
  have hbc : Continuous b := (hac.comp hshifttop).sub continuous_const
  have hb0 : pathMeasure b {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hbm hbc.isRightContinuous
  have hright (t : ℝ≥0) :
      ((pathMeasure a).restrict (Set.Ioi s)) (Set.Ioc 0 t) = ENNReal.ofReal (a t - a s) := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    by_cases hts : t ≤ s
    · have hempty : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioi s = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxt⟩, hxs⟩
        exact (not_lt_of_ge (hxt.trans hts)) hxs
      rw [hempty, measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.2 (ha hts))]
    · push Not at hts
      have hset : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioi s = Set.Ioc s t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨⟨_, hxt⟩, hxs⟩
          exact ⟨hxs, hxt⟩
        · rintro ⟨hxs, hxt⟩
          exact ⟨⟨lt_of_le_of_lt zero_le hxs, hxt⟩, hxs⟩
      rw [hset, (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 s t]
  have hleft (t : ℝ≥0) :
      ((pathMeasure b).map hshift) (Set.Ioc 0 t) = ENNReal.ofReal (a t - a s) := by
    rw [Measure.map_apply hshifttop.measurable measurableSet_Ioc]
    by_cases hts : t ≤ s
    · have hsubset : hshift ⁻¹' Set.Ioc (0 : ℝ≥0) t ⊆ ({0} : Set ℝ≥0) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_Ioc, hshift] at hx
        by_contra hx0
        have hxpos : 0 < x := pos_iff_ne_zero.mpr hx0
        exact (not_lt_of_ge (hx.2.trans hts)) (lt_add_of_pos_right s hxpos)
      rw [measure_mono_null hsubset (by simpa using hb0),
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.2 (ha hts))]
    · push Not at hts
      have hIoc_sub : Set.Ioc (0 : ℝ≥0) (t - s) ⊆ hshift ⁻¹' Set.Ioc (0 : ℝ≥0) t := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_Ioc, hshift]
        refine ⟨?_, ?_⟩
        · exact lt_of_lt_of_le hx.1 (le_add_of_nonneg_left (α := ℝ≥0) zero_le)
        · rw [← add_tsub_cancel_of_le hts.le]
          exact add_le_add_right hx.2 s
      have hpre_sub : hshift ⁻¹' Set.Ioc (0 : ℝ≥0) t ⊆
          ({0} : Set ℝ≥0) ∪ Set.Ioc 0 (t - s) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_Ioc, hshift] at hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          refine ⟨pos_iff_ne_zero.mpr hx0, ?_⟩
          exact (le_tsub_iff_right hts.le).2 (by simpa [add_comm] using hx.2)
      have hmeas_eq : (pathMeasure b) (hshift ⁻¹' Set.Ioc (0 : ℝ≥0) t) =
          (pathMeasure b) (Set.Ioc 0 (t - s)) := by
        refine le_antisymm ?_ (measure_mono hIoc_sub)
        calc (pathMeasure b) (hshift ⁻¹' Set.Ioc (0 : ℝ≥0) t)
            ≤ (pathMeasure b) (({0} : Set ℝ≥0) ∪ Set.Ioc 0 (t - s)) := measure_mono hpre_sub
          _ ≤ (pathMeasure b) ({0} : Set ℝ≥0) + (pathMeasure b) (Set.Ioc 0 (t - s)) :=
              measure_union_le _ _
          _ = (pathMeasure b) (Set.Ioc 0 (t - s)) := by rw [hb0, zero_add]
      rw [hmeas_eq, (Kallenberg.Internal.Compensator.pathMeasure_spec hbm hbc.isRightContinuous).1 0 (t - s)]
      have hbt : b (t - s) = a t - a s := by
        dsimp only [b]
        rw [add_tsub_cancel_of_le hts.le]
      have hb_zero : b 0 = 0 := by
        dsimp only [b]
        simp
      rw [hbt, hb_zero, sub_zero]
  have hfin (t : ℝ≥0) : ((pathMeasure b).map hshift) (Set.Ioc 0 t) ≠ ∞ := by
    rw [hleft t]
    exact ENNReal.ofReal_ne_top
  have hmap0 : ((pathMeasure b).map hshift) {0} = 0 := by
    rw [Measure.map_apply hshifttop.measurable (measurableSet_singleton 0)]
    refine measure_mono_null ?_ (by simpa using hb0)
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hshift] at hx
    have hxle : x ≤ 0 := hx ▸ le_add_of_nonneg_left (α := ℝ≥0) zero_le
    exact le_antisymm hxle zero_le
  have hρ0 : ((pathMeasure a).restrict (Set.Ioi s)) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
    have hempty : ({0} : Set ℝ≥0) ∩ Set.Ioi s = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h⟩
      exact (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ s)) h
    rw [hempty, measure_empty]
  refine Kallenberg.Internal.PointProcesses.measure_ext_Ioc_zero hmap0 hρ0 hfin ?_
  intro t
  rw [hleft t, hright t]

/-- Changing variables by a deterministic shift for the path measure of a nondecreasing continuous
path: `∫ g (s + t) d(pathMeasure (a (s + ·) - a s)) = ∫_{(s, ∞)} g d(pathMeasure a)`. -/
theorem lintegral_pathMeasure_shift {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (s : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (s + t) ∂pathMeasure (fun t ↦ a (s + t) - a s) =
      ∫⁻ t in Set.Ioi s, g t ∂pathMeasure a := by
  have hshift : Measurable (fun t : ℝ≥0 ↦ s + t) :=
    (continuous_const.add continuous_id).measurable
  calc
    ∫⁻ t, g (s + t) ∂pathMeasure (fun t ↦ a (s + t) - a s)
        = ∫⁻ t, g t ∂((pathMeasure (fun t ↦ a (s + t) - a s)).map (fun t : ℝ≥0 ↦ s + t)) := by
          rw [lintegral_map hg hshift]
    _ = ∫⁻ t, g t ∂((pathMeasure a).restrict (Set.Ioi s)) := by
          rw [pathMeasure_shift_map ha hac s]
    _ = ∫⁻ t in Set.Ioi s, g t ∂pathMeasure a := rfl

/-- The restricted form of the shift formula:
`∫_{(0, t]} g (s + u) d(pathMeasure (a (s + ·) - a s)) = ∫_{(s, s + t]} g d(pathMeasure a)`. -/
theorem lintegral_pathMeasure_shift_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (s t : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in Set.Ioc 0 t, g (s + u) ∂pathMeasure (fun u ↦ a (s + u) - a s) =
      ∫⁻ u in Set.Ioc s (s + t), g u ∂pathMeasure a := by
  let F : ℝ≥0 → ℝ≥0∞ := (Set.Ioc s (s + t)).indicator g
  have hF : Measurable F := hg.indicator measurableSet_Ioc
  have h := lintegral_pathMeasure_shift ha hac s hF
  have hL : ∫⁻ u, F (s + u) ∂pathMeasure (fun u ↦ a (s + u) - a s) =
      ∫⁻ u in Set.Ioc 0 t, g (s + u) ∂pathMeasure (fun u ↦ a (s + u) - a s) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u ↦ ?_
    simp only [F, Set.indicator_apply]
    by_cases hu : u ∈ Set.Ioc (0 : ℝ≥0) t
    · have hmem : s + u ∈ Set.Ioc s (s + t) :=
        ⟨by simpa using (add_lt_add_iff_left s).mpr hu.1, by simpa using (add_le_add_iff_left s).mpr hu.2⟩
      simp [hmem, hu]
    · have hnot : s + u ∉ Set.Ioc s (s + t) := by
        intro hsu
        exact hu ⟨(add_lt_add_iff_left s).1 (by simpa using hsu.1), (add_le_add_iff_left s).1 hsu.2⟩
      simp [hnot, hu]
  have hR : ∫⁻ u in Set.Ioi s, F u ∂pathMeasure a =
      ∫⁻ u in Set.Ioc s (s + t), g u ∂pathMeasure a := by
    change ∫⁻ u in Set.Ioi s, (Set.Ioc s (s + t)).indicator g u ∂pathMeasure a =
      ∫⁻ u in Set.Ioc s (s + t), g u ∂pathMeasure a
    rw [setLIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc s (s + t) ∩ Set.Ioi s = Set.Ioc s (s + t) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, h.1⟩
    rw [hinter]
  exact hL.symm.trans (h.trans hR)

/-- The path measure of the integral of a measurable density with respect to the path measure
of a nondecreasing continuous path is the weighted path measure. The resulting path is monotone,
continuous, and vanishes at `0`. -/
theorem pathMeasure_setLIntegral {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    {k : ℝ≥0 → ℝ≥0∞} (hk : Measurable k)
    (hfin : ∀ t, ∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a < ∞) :
    Monotone (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a).toReal) ∧
      Continuous (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a).toReal) ∧
      (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a).toReal) 0 = 0 ∧
      pathMeasure (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a).toReal) =
        (pathMeasure a).withDensity k := by
  let c : ℝ≥0 → ℝ := fun t ↦ (∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a).toReal
  let ν : Measure ℝ≥0 := (pathMeasure a).withDensity k
  have ha_rc : IsRightContinuous a := hac.isRightContinuous
  have hμ0 : pathMeasure a {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha ha_rc
  have hμatom : ∀ t, pathMeasure a {t} = 0 :=
    (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton ha ha_rc).1 hac
  have hν0 : ν {0} = 0 := by
    dsimp only [ν]
    rw [withDensity_apply_eq_zero hk]
    exact measure_mono_null (fun x hx ↦ hx.2) hμ0
  have hνfin : ∀ t, ν (Set.Ioc 0 t) ≠ ∞ := by
    intro t
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Ioc]
    exact (hfin t).ne
  obtain ⟨hmonoν, hrcν, hpathν⟩ :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc hν0 hνfin
  have hfun : (fun t : ℝ≥0 ↦ (ν (Set.Ioc 0 t)).toReal) = c := by
    funext t
    dsimp only [ν, c]
    rw [withDensity_apply _ measurableSet_Ioc]
  have hmono : Monotone c := by
    rw [← hfun]
    exact hmonoν
  have hrc : IsRightContinuous c := by
    rw [← hfun]
    exact hrcν
  have hpath : pathMeasure c = (pathMeasure a).withDensity k := by
    rw [← hfun]
    exact hpathν
  have hcont : Continuous c :=
    (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton hmono hrc).2 fun t ↦ by
      rw [hpath]
      rw [withDensity_apply _ (measurableSet_singleton t)]
      have hres : (pathMeasure a).restrict ({t} : Set ℝ≥0) = 0 :=
        Measure.restrict_eq_zero.2 (hμatom t)
      simp [hres]
  have hc0 : c 0 = 0 := by
    dsimp only [c]
    simp
  exact ⟨hmono, hcont, hc0, hpath⟩

/-- A nonnegative bounded measurable function on `ℝ≥0` is integrable on every interval `(0, t]`. -/
private lemma integrableOn_Ioc_of_bounded_nnreal {y : ℝ≥0 → ℝ≥0} (hy : Measurable y)
    {C : ℝ≥0} (hC : ∀ s, y s ≤ C) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ (y s : ℝ)) (Set.Ioc 0 t) lebesgueNNReal := by
  have hmeaslt : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  refine IntegrableOn.of_bound hmeaslt (hy.coe_nnreal_real.aestronglyMeasurable) (C : ℝ) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (y s))]
  exact_mod_cast hC s

/-- The integral over `[0, t]` of a bounded nonnegative measurable function on `ℝ≥0` is
monotone in `t`. -/
theorem pathMeasure_setIntegral_monotone {y : ℝ≥0 → ℝ≥0} (hy : Measurable y)
    (hb : ∃ C, ∀ s, y s ≤ C) :
    Monotone (fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal) := by
  intro s t hst
  have hsub : Set.Iic s ⊆ Set.Iic t := Set.Iic_subset_Iic.mpr hst
  have hmeaslt : lebesgueNNReal (Set.Iic t) < ∞ := Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top t
  obtain ⟨C, hC⟩ := hb
  have hint : IntegrableOn (fun u ↦ (y u : ℝ)) (Set.Iic t) lebesgueNNReal := by
    refine IntegrableOn.of_bound hmeaslt hy.coe_nnreal_real.aestronglyMeasurable (C : ℝ) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (y u))]
    exact_mod_cast hC u
  exact setIntegral_mono_set hint (ae_of_all _ fun u ↦ NNReal.coe_nonneg (y u)) hsub.eventuallySubset

/-- The integral over `[0, t]` of a bounded nonnegative measurable function on `ℝ≥0` is
continuous in `t`. -/
theorem pathMeasure_setIntegral_continuous {y : ℝ≥0 → ℝ≥0} (hy : Measurable y)
    (hb : ∃ C, ∀ s, y s ≤ C) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal) := by
  obtain ⟨C, hC⟩ := hb
  have hbound : ∀ s, |(y s : ℝ)| ≤ (C : ℝ) := fun s ↦ by
    rw [abs_of_nonneg (NNReal.coe_nonneg (y s))]
    exact_mod_cast hC s
  exact Kallenberg.Internal.Feller.continuous_setIntegral_Iic (y := fun s ↦ (y s : ℝ))
    hy.coe_nnreal_real (C := (C : ℝ)) hbound

/-- The integral over `[0, 0]` of any function against Lebesgue measure on `ℝ≥0` is zero. -/
theorem pathMeasure_setIntegral_zero (z : ℝ≥0 → ℝ) :
    ∫ s in Set.Iic (0 : ℝ≥0), z s ∂lebesgueNNReal = 0 := by
  have hset : Set.Iic (0 : ℝ≥0) = ({0} : Set ℝ≥0) := by
    ext s
    simp only [Set.mem_Iic, Set.mem_singleton_iff, nonpos_iff_eq_zero]
  rw [hset]
  have hres : lebesgueNNReal.restrict ({0} : Set ℝ≥0) = 0 :=
    Measure.restrict_eq_zero.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
  simp [hres]

/-- For a bounded measurable nonnegative density `y`, the path measure of
`t ↦ ∫_0^t y(s) ds` is `lebesgueNNReal.withDensity y`. Its monotonicity, continuity,
and value at `0` are recorded in `pathMeasure_setIntegral_monotone`,
`pathMeasure_setIntegral_continuous`, and `pathMeasure_setIntegral_zero`. -/
theorem pathMeasure_setIntegral_eq_withDensity {y : ℝ≥0 → ℝ≥0} (hy : Measurable y)
    (hb : ∃ C, ∀ s, y s ≤ C) :
    pathMeasure (fun t ↦ ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal) =
      lebesgueNNReal.withDensity (fun s ↦ (y s : ℝ≥0∞)) := by
  let F : ℝ≥0 → ℝ := fun t ↦ ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal
  let ν : Measure ℝ≥0 := lebesgueNNReal.withDensity (fun s ↦ (y s : ℝ≥0∞))
  obtain ⟨C, hC⟩ := hb
  have hν0 : ν {0} = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_singleton (0 : ℝ≥0))]
    have hres : lebesgueNNReal.restrict ({0} : Set ℝ≥0) = 0 :=
      Measure.restrict_eq_zero.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    simp [hres]
  have hIoc_eq_Iic (t : ℝ≥0) :
      ∫ s in Set.Ioc 0 t, (y s : ℝ) ∂lebesgueNNReal =
        ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal := by
    refine (setIntegral_congr_set ?_).symm
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
      intro s hs
      rcases hs with ⟨hsi, hsnot⟩
      by_contra hs0
      exact hsnot ⟨pos_iff_ne_zero.mpr hs0, hsi⟩
    · have hempty : Set.Ioc (0 : ℝ≥0) t \ Set.Iic t = ∅ := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hst⟩, hnot⟩
        exact hnot hst
      rw [hempty, measure_empty]
  have hνIoc (t : ℝ≥0) : ν (Set.Ioc 0 t) =
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, (y s : ℝ) ∂lebesgueNNReal) := by
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Ioc]
    have hlin := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioc_of_bounded_nnreal hy hC t)
      (ae_of_all _ fun s ↦ NNReal.coe_nonneg (y s))
    have hcoe : (∫⁻ s in Set.Ioc 0 t, (y s : ℝ≥0∞) ∂lebesgueNNReal) =
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (y s : ℝ) ∂lebesgueNNReal :=
      setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ← hlin]
  have hνfin : ∀ t, ν (Set.Ioc 0 t) ≠ ∞ := by
    intro t
    rw [hνIoc t]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hmonoν, _, hpathν⟩ :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc hν0 hνfin
  have hGF : (fun t : ℝ≥0 ↦ (ν (Set.Ioc 0 t)).toReal) = F := by
    funext t
    rw [hνIoc t, ENNReal.toReal_ofReal]
    · exact hIoc_eq_Iic t
    · exact integral_nonneg fun s ↦ NNReal.coe_nonneg (y s)
  have hpathF : pathMeasure F = ν := by
    rw [← hGF]
    exact hpathν
  dsimp only [F, ν] at hpathF ⊢
  exact hpathF

/-- The path measure of the truncated path `t ↦ min (a t) N` is the restriction of the path
measure of `a` to `{t | a t ≤ N}`, for `N ≥ 0`. -/
private lemma pathMeasure_min_of_nonneg {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (ha0 : a 0 = 0) {N : ℝ} (hN : 0 ≤ N) :
    pathMeasure (fun t ↦ min (a t) N) = (pathMeasure a).restrict {t | a t ≤ N} := by
  let b : ℝ≥0 → ℝ := fun t ↦ min (a t) N
  have hbmono : Monotone b := ha.min monotone_const
  have hbcont : Continuous b := hac.min continuous_const
  have hb0 : b 0 = 0 := by
    dsimp only [b]
    rw [ha0, min_eq_left hN]
  have ha_rc : IsRightContinuous a := hac.isRightContinuous
  have hμ0 := Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha ha_rc
  have hbm_rc : IsRightContinuous b := hbcont.isRightContinuous
  have hb_measure0 : pathMeasure b {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hbmono hbm_rc
  have hν0 : ((pathMeasure a).restrict {t | a t ≤ N}) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
    exact measure_mono_null (by intro x hx; exact hx.1) (by simpa using hμ0)
  refine Kallenberg.Internal.PointProcesses.measure_ext_Ioc_zero hb_measure0 hν0 ?_ ?_
  · intro t
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hbmono hbm_rc).1 0 t]
    exact ENNReal.ofReal_ne_top
  · intro t
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hbmono hbm_rc).1 0 t, hb0, sub_zero]
    dsimp only [b]
    by_cases hat : a t ≤ N
    · have hsub : Set.Ioc (0 : ℝ≥0) t ⊆ {s | a s ≤ N} := by
        intro s hs
        exact (ha hs.2).trans hat
      rw [Measure.restrict_apply measurableSet_Ioc]
      have hinter : Set.Ioc (0 : ℝ≥0) t ∩ {s | a s ≤ N} = Set.Ioc 0 t :=
        Set.inter_eq_left.mpr hsub
      rw [hinter, (Kallenberg.Internal.Compensator.pathMeasure_spec ha ha_rc).1 0 t, ha0, sub_zero,
        min_eq_left hat]
    · push Not at hat
      let K : Set ℝ≥0 := Set.Icc 0 t ∩ {s | a s ≤ N}
      have hKcompact : IsCompact K :=
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).inter_right (isClosed_le hac continuous_const)
      have hKne : K.Nonempty := by
        refine ⟨0, ⟨⟨le_rfl, zero_le⟩, ?_⟩⟩
        simpa [ha0] using hN
      obtain ⟨d, hdK, hdmax⟩ := hKcompact.exists_isMaxOn hKne continuousOn_id
      have hd_le_t : d ≤ t := hdK.1.2
      have had_le_N : a d ≤ N := hdK.2
      have hd_ne_t : d ≠ t := by
        intro hdt
        have hle_t : a t ≤ N := hdt ▸ had_le_N
        exact (not_lt_of_ge hle_t) hat
      have hd_lt_t : d < t := lt_of_le_of_ne hd_le_t hd_ne_t
      have hnotS_of_gt : ∀ s, d < s → N < a s := by
        intro s hds
        by_contra hle
        push Not at hle
        by_cases hst : s ≤ t
        · have hsK : s ∈ K := ⟨⟨zero_le, hst⟩, hle⟩
          exact not_lt_of_ge (hdmax hsK) hds
        · push Not at hst
          have hle_t : a t ≤ N := le_trans (ha hst.le) hle
          exact (not_lt_of_ge hle_t) hat
      have hN_le_ad : N ≤ a d := by
        have htend : Tendsto a (𝓝[>] d) (𝓝 (a d)) :=
          hac.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[>] d, N ≤ a s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hnotS_of_gt s hs).le
        exact ge_of_tendsto htend hev
      have had_eq : a d = N := le_antisymm had_le_N hN_le_ad
      have hinter : Set.Ioc (0 : ℝ≥0) t ∩ {s | a s ≤ N} = Set.Ioc 0 d := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h0, hst⟩, has⟩
          refine ⟨h0, ?_⟩
          by_contra hsd
          push Not at hsd
          have hsdK : s ∈ K := ⟨⟨zero_le, hst⟩, has⟩
          exact not_lt_of_ge (hdmax hsdK) hsd
        · rintro ⟨h0, hsd⟩
          exact ⟨⟨h0, hsd.trans hd_le_t⟩, (ha hsd).trans had_eq.le⟩
      rw [Measure.restrict_apply measurableSet_Ioc, hinter,
        (Kallenberg.Internal.Compensator.pathMeasure_spec ha ha_rc).1 0 d, ha0, sub_zero, had_eq,
        min_eq_right hat.le]
/-- The path measure of the truncated path `t ↦ min (a t) N` is the restriction of the path
measure of `a` to `{t | a t ≤ N}`. -/
theorem pathMeasure_min {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (ha0 : a 0 = 0) {N : ℝ} (hN : 0 < N) :
    pathMeasure (fun t ↦ min (a t) N) = (pathMeasure a).restrict {t | a t ≤ N} :=
  pathMeasure_min_of_nonneg ha hac ha0 hN.le

/-- The integrals against the path measures of the truncations `t ↦ min (a t) n`
increase to the integral against `pathMeasure a`. -/
theorem iSup_lintegral_pathMeasure_min {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (ha0 : a 0 = 0) (g : ℝ≥0 → ℝ≥0∞) :
    ⨆ n : ℕ, ∫⁻ s, g s ∂pathMeasure (fun t ↦ min (a t) (n : ℝ)) =
      ∫⁻ s, g s ∂pathMeasure a := by
  let S : ℕ → Set ℝ≥0 := fun n ↦ {s | a s ≤ (n : ℝ)}
  have hterm (n : ℕ) :
      ∫⁻ s, g s ∂pathMeasure (fun t ↦ min (a t) (n : ℝ)) =
        ∫⁻ s in S n, g s ∂pathMeasure a := by
    rw [pathMeasure_min_of_nonneg ha hac ha0 (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  have hSmono : Monotone S := by
    intro m n hmn s hs
    change a s ≤ (m : ℝ) at hs
    change a s ≤ (n : ℝ)
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact hs.trans hcast
  have hunion : (⋃ n : ℕ, S n) = Set.univ := by
    ext s
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_ge (a s)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change a s ≤ (n : ℝ)
      exact_mod_cast hn
  calc
    ⨆ n : ℕ, ∫⁻ s, g s ∂pathMeasure (fun t ↦ min (a t) (n : ℝ))
        = ⨆ n : ℕ, ∫⁻ s in S n, g s ∂pathMeasure a := by
          simp_rw [hterm]
    _ = ∫⁻ s in ⋃ n : ℕ, S n, g s ∂pathMeasure a :=
          (setLIntegral_iUnion_of_directed g hSmono.directed_le).symm
    _ = ∫⁻ s in Set.univ, g s ∂pathMeasure a := by rw [hunion]
    _ = ∫⁻ s, g s ∂pathMeasure a := by rw [setLIntegral_univ]

/-- For a nondecreasing continuous path `a` starting at `0`, the integral of `exp (a s)`
against `pathMeasure a` over `(0, t]` is at most `exp (a t)`. -/
theorem lintegral_exp_le {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (ha0 : a 0 = 0) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (a s)) ∂pathMeasure a ≤
      ENNReal.ofReal (Real.exp (a t)) := by
  have hEq := Kallenberg.Internal.StochasticCalculus.lintegral_exp_mul_pathMeasure hac ha 1 zero_lt_one
    (r := 0) (t := t) zero_le
  have hEq' : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (a s)) ∂pathMeasure a =
      ENNReal.ofReal (Real.exp (a t) - 1) := by
    simpa [ha0] using hEq
  rw [hEq']
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Kallenberg.Internal.LocalTime
