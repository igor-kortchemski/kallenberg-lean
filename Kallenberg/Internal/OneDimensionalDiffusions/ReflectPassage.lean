/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `firstHitTime_le`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Auxiliary results: Leaving a reflecting end with finite mean

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: from a
reflecting end of a regular diffusion the path leaves immediately, reaches levels of the interval in
finite time with positive probability, and the passage to such a level has a finite mean, uniformly
over the points between the end and the level. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {e b : ℝ}

/-- Under a reflecting point `e` of a regular diffusion, the path leaves `e` immediately: almost
surely there is a positive time at which the path is not at `e`. -/
private lemma ae_exists_eval_ne_of_isReflectingPoint (hP : IsRegularDiffusion I P) (hr : IsReflectingPoint P (e : EReal)) :
    ∀ᵐ w ∂P (e : EReal), ∃ t : ℝ≥0, 0 < t ∧ w.1 t ≠ (e : EReal) := by
  have hne : ¬ IsAbsorbingPoint P (e : EReal) := (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).1.mp hr
  filter_upwards [NoHolding.immediate hP.toIsDiffusion hne] with w hw
  by_contra h
  push Not at h
  have hemp : {t : ℝ≥0 | 0 < t ∧ w.1 t ∈ ({(e : EReal)}ᶜ : Set EReal)} = ∅ := by
    ext t
    exact ⟨fun ht => (ht.2 (h t ht.1)).elim, fun ht => ht.elim⟩
  rw [hittingPos, hemp, Set.image_empty, sInf_empty] at hw
  exact ENNReal.top_ne_zero hw

/-- At an endpoint `e` of the interval of a diffusion, one of the two ends `lo < hi` of its closure,
a value `y` of a path in the closed interval different from `e` lies beyond a rational level
strictly between `e` and any state `b ∈ [lo, hi]` different from `e`. -/
private lemma exists_rat_mem_uIcc_of_endpoint {lo hi : EReal} {y : EReal}
    (he' : (e : EReal) = lo ∨ (e : EReal) = hi) (hy : y ∈ Set.Icc lo hi) (hye : y ≠ (e : EReal))
    (hb' : (b : EReal) ∈ Set.Icc lo hi) (hne : e ≠ b) :
    ∃ c : ℚ, (c : ℝ) ∈ Set.Ioo (min e b) (max e b) ∧ ((c : ℝ) : EReal) ∈ Set.uIcc (e : EReal) y := by
  have hbe : (b : EReal) ≠ (e : EReal) := fun h => hne (EReal.coe_injective h.symm)
  rcases he' with he' | he'
  · have hey : (e : EReal) < y := lt_of_le_of_ne (by rw [he']; exact hy.1) hye.symm
    have heb : e < b := EReal.coe_lt_coe_iff.1 (lt_of_le_of_ne (by rw [he']; exact hb'.1) hbe.symm)
    have hkey : ∃ c : ℚ, e < (c : ℝ) ∧ (c : ℝ) < b ∧ ((c : ℝ) : EReal) ≤ y := by
      rcases eq_or_ne y ⊤ with hy_top | hy_top
      · subst hy_top
        obtain ⟨c, hc⟩ := exists_rat_btwn heb
        exact ⟨c, hc.1, hc.2, le_top⟩
      · have hy_ne_bot : y ≠ ⊥ := fun hbot => not_lt_bot (hbot ▸ hey)
        have hyc : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy_ne_bot
        have hye' : e < y.toReal := EReal.coe_lt_coe_iff.1 (by rw [hyc]; exact hey)
        obtain ⟨c, hc⟩ := exists_rat_btwn (lt_min hye' heb)
        exact ⟨c, hc.1, hc.2.trans_le (min_le_right _ _), by
          rw [← hyc]; exact EReal.coe_le_coe_iff.2 (hc.2.trans_le (min_le_left _ _)).le⟩
    obtain ⟨c, hc1, hc2, hcu⟩ := hkey
    refine ⟨c, ?_, ?_⟩
    · rw [min_eq_left heb.le, max_eq_right heb.le]
      exact ⟨hc1, hc2⟩
    · rw [Set.uIcc_of_le hey.le, Set.mem_Icc]
      exact ⟨EReal.coe_le_coe_iff.2 hc1.le, hcu⟩
  · have hye2 : y < (e : EReal) := lt_of_le_of_ne (by rw [he']; exact hy.2) hye
    have hbe2 : (b : EReal) < (e : EReal) := lt_of_le_of_ne (by rw [he']; exact hb'.2) hbe
    have heb : b < e := EReal.coe_lt_coe_iff.1 hbe2
    have hkey : ∃ c : ℚ, b < (c : ℝ) ∧ (c : ℝ) < e ∧ y ≤ ((c : ℝ) : EReal) := by
      rcases eq_or_ne y ⊥ with hy_bot | hy_bot
      · subst hy_bot
        obtain ⟨c, hc⟩ := exists_rat_btwn heb
        exact ⟨c, hc.1, hc.2, bot_le⟩
      · have hy_ne_top : y ≠ ⊤ := fun htop => not_top_lt (htop ▸ hye2)
        have hyc : (y.toReal : EReal) = y := EReal.coe_toReal hy_ne_top hy_bot
        have hye' : y.toReal < e := EReal.coe_lt_coe_iff.1 (by rw [hyc]; exact hye2)
        obtain ⟨c, hc⟩ := exists_rat_btwn (max_lt hye' heb)
        exact ⟨c, (le_max_right _ _).trans_lt hc.1, hc.2, by
          rw [← hyc]; exact EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans hc.1.le)⟩
    obtain ⟨c, hc1, hc2, hcu⟩ := hkey
    refine ⟨c, ?_, ?_⟩
    · rw [min_eq_right heb.le, max_eq_left heb.le]
      exact ⟨hc1, hc2⟩
    · rw [Set.uIcc_of_ge hye2.le, Set.mem_Icc]
      exact ⟨hcu, EReal.coe_le_coe_iff.2 hc2.le⟩

/-- A real level strictly between `e` and `b` lies in the unordered interval with endpoints `e` and
`b`. -/
private lemma coe_mem_uIcc_of_mem_Ioo_min_max {c : ℝ} (hc : c ∈ Set.Ioo (min e b) (max e b)) :
    (c : EReal) ∈ Set.uIcc (e : EReal) (b : EReal) := by
  rcases le_total e b with heb | hbe
  · rw [min_eq_left heb, max_eq_right heb] at hc
    rw [Set.uIcc_of_le (EReal.coe_le_coe_iff.2 heb), Set.mem_Icc]
    exact ⟨EReal.coe_le_coe_iff.2 hc.1.le, EReal.coe_le_coe_iff.2 hc.2.le⟩
  · rw [min_eq_right hbe, max_eq_left hbe] at hc
    rw [Set.uIcc_comm, Set.uIcc_of_le (EReal.coe_le_coe_iff.2 hbe), Set.mem_Icc]
    exact ⟨EReal.coe_le_coe_iff.2 hc.1.le, EReal.coe_le_coe_iff.2 hc.2.le⟩

/-- A real level strictly between `e` and `b`, both in the closed interval with ends `lo < hi`,
belongs to the interior of `I`. -/
private lemma mem_interior_of_mem_Ioo_min_max {lo hi : EReal}
    (heIcc : (e : EReal) ∈ Set.Icc lo hi) (hbIcc : (b : EReal) ∈ Set.Icc lo hi)
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi)
    {x : ℝ} (hx : x ∈ Set.Ioo (min e b) (max e b)) : x ∈ interior I := by
  have hE : (x : EReal) ∈ Set.Ioo lo hi := by
    rcases le_total e b with heb | hbe
    · rw [min_eq_left heb, max_eq_right heb] at hx
      exact ⟨lt_of_le_of_lt heIcc.1 (EReal.coe_lt_coe_iff.2 hx.1),
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hx.2) hbIcc.2⟩
    · rw [min_eq_right hbe, max_eq_left hbe] at hx
      exact ⟨lt_of_le_of_lt hbIcc.1 (EReal.coe_lt_coe_iff.2 hx.1),
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hx.2) heIcc.2⟩
  rw [← hint] at hE
  obtain ⟨y, hy, hyx⟩ := hE
  rwa [EReal.coe_injective hyx] at hy

/-- From a reflecting endpoint of a regular diffusion, a state of the interval is reached in finite
time with positive probability. -/
private lemma exists_measure_firstHitTime_le_ne_zero (hP : IsRegularDiffusion I P)
    (he : e ∈ closure I \ interior I) (hr : IsReflectingPoint P (e : EReal)) (hb : b ∈ I) (hne : e ≠ b) :
    ∃ r : ℝ≥0, P (e : EReal) {w | firstHitTime (b : EReal) w.1 ≤ r} ≠ 0 := by
  have heI : e ∈ I := by
    obtain ⟨z, hz, hze⟩ := (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).2 hr
    rwa [EReal.coe_injective hze] at hz
  obtain ⟨lo, hi, _hlt, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have heIcc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure heI
    rw [hclI] at h
    simpa using h
  have hbIcc : (b : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure hb
    rw [hclI] at h
    simpa using h
  have heends : (e : EReal) = lo ∨ (e : EReal) = hi := by
    have h1 : (e : EReal) ∈ intervalEndpoints I := by
      rw [intervalEndpoints]
      refine ⟨?_, ?_⟩
      · rw [hcl]
        exact heIcc
      · rintro ⟨x, hx, hxe⟩
        exact he.2 (by rwa [EReal.coe_injective hxe] at hx)
    rw [hends] at h1
    simpa using h1
  have hstay : ∀ᵐ w ∂P (e : EReal), ∀ t, w.1 t ∈ Set.Icc lo hi := by
    filter_upwards [hP.ae_mem_closure e heI] with w hw t
    have h := hw t
    rwa [hcl] at h
  have hhit : ∀ᵐ w ∂P (e : EReal),
      ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤ := by
    filter_upwards [hstay, ae_exists_eval_ne_of_isReflectingPoint hP hr, hP.ae_eval_zero (e : EReal)] with
      w hstw hleav hw0
    obtain ⟨t, _ht0, htne⟩ := hleav
    obtain ⟨c, hcJ, hcu⟩ := exists_rat_mem_uIcc_of_endpoint (y := w.1 t) heends (hstw t) htne hbIcc hne
    refine ⟨⟨c, hcJ⟩, ?_⟩
    have hmem : ((c : ℝ) : EReal) ∈ Set.uIcc (w.1 0) (w.1 t) := by rw [hw0]; exact hcu
    have h1 : firstHitTime ((c : ℝ) : EReal) w.1 ≤ firstHitTime (w.1 t) w.1 := HitEvents.cross w hmem
    have h2 : firstHitTime (w.1 t) w.1 ≤ t := HitEvents.firstHitTime_le rfl
    exact lt_of_le_of_lt (h1.trans h2) (WithTop.coe_lt_top t)
  obtain ⟨c, hc⟩ : ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
      P (e : EReal) {w | firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : P (e : EReal) (⋃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        {w : ContinuousPath EReal | firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤}) = 0 :=
      (measure_iUnion_null_iff).2 h
    have hsub : {w : ContinuousPath EReal | ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} ⊆ ⋃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        {w : ContinuousPath EReal | firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} :=
      fun w hw => Set.mem_iUnion.2 ⟨hw.choose, hw.choose_spec⟩
    have h1 : P (e : EReal) {w : ContinuousPath EReal | ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} = 0 := measure_mono_null hsub h0
    have h2 : P (e : EReal) {w : ContinuousPath EReal | ¬ ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
        firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} = 0 := ae_iff.1 hhit
    have h3 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = P (e : EReal) Set.univ :=
            (hP.isMarkovKernel.isProbabilityMeasure (e : EReal)).measure_univ.symm
        _ ≤ P (e : EReal) ({w : ContinuousPath EReal | ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
              firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} ∪
            {w : ContinuousPath EReal | ¬ ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
              firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤}) :=
            measure_mono fun w _ => by
              by_cases hh : ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
                firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤
              · exact Or.inl hh
              · exact Or.inr hh
        _ ≤ P (e : EReal) {w : ContinuousPath EReal | ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
              firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} +
            P (e : EReal) {w : ContinuousPath EReal | ¬ ∃ c : {c : ℚ // (c : ℝ) ∈ Set.Ioo (min e b) (max e b)},
              firstHitTime (((c : ℚ) : ℝ) : EReal) w.1 < ⊤} := measure_union_le _ _
        _ = 0 := by rw [h1, h2, add_zero]
    exact one_ne_zero (le_zero_iff.1 h3)
  have hcJ : (c : ℝ) ∈ Set.Ioo (min e b) (max e b) := c.2
  obtain ⟨n, hn⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hc
  have hcI : (c : ℝ) ∈ interior I := mem_interior_of_mem_Ioo_min_max heIcc hbIcc hint hcJ
  have hcb : P (((c : ℚ) : ℝ) : EReal) {w | firstHitTime (b : EReal) w.1 < ⊤} ≠ 0 :=
    hP.measure_firstHitTime_ne_zero (c : ℝ) hcI b hb
  obtain ⟨m, hm⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hcb
  refine ⟨n + m, ne_of_gt ?_⟩
  let τc : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTime (((c : ℚ) : ℝ) : EReal) w.1
  have hτc : IsStoppingTime (Filtration.pathRightCont Continuous) τc := HitEvents.hit (((c : ℚ) : ℝ) : EReal)
  let A : Set (ContinuousPath EReal) := {w | firstHitTime (b : EReal) w.1 ≤ (m : WithTop ℝ≥0)}
  have hAm : MeasurableSet A := (HitEvents.hit (b : EReal)).measurable' measurableSet_Iic
  let F : Set (ContinuousPath EReal) := {w | τc w ≤ (n : WithTop ℝ≥0)}
  have hFm : MeasurableSet F := hτc.measurable' measurableSet_Iic
  have hFamb : MeasurableSet[hτc.ambientSpace] F := Kallenberg.Internal.Martingale.measurable_ambientSpace hτc measurableSet_Iic
  have hfF : ∀ w ∈ F, τc w ≠ ⊤ := fun _ hw => ne_top_of_le_ne_top WithTop.coe_ne_top hw
  have hgA : Measurable (A.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hAm
  have key := Restart.restart hP.toIsDiffusion (e : EReal) hτc hFamb hfF hgA
  simp only [lintegral_indicator_const hAm, one_mul] at key
  have hcongr : ∫⁻ w in F, P (w.1 ((τc w).untopD 0)) A ∂P (e : EReal) =
      P (e : EReal) F * P (((c : ℚ) : ℝ) : EReal) A := by
    have h1 : ∫⁻ w in F, P (w.1 ((τc w).untopD 0)) A ∂P (e : EReal) =
        ∫⁻ _ in F, P (((c : ℚ) : ℝ) : EReal) A ∂P (e : EReal) := by
      refine setLIntegral_congr_fun hFm fun w hw => ?_
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hfF w hw)
      rw [show (τc w).untopD 0 = s from by rw [← hs]; rfl,
        ((firstHitTime_eq_coe_iff w.2 (((c : ℚ) : ℝ) : EReal) s).1 hs.symm).1]
    rw [h1, setLIntegral_const, mul_comm]
  have hbound : ∫⁻ w in F, A.indicator (fun _ => (1 : ℝ≥0∞)) (w.shift ((τc w).untopD 0)) ∂P (e : EReal) ≤
      P (e : EReal) {w | firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)} := by
    have hbig : MeasurableSet {w : ContinuousPath EReal |
        firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)} :=
      (HitEvents.hit (b : EReal)).measurable' measurableSet_Iic
    calc ∫⁻ w in F, A.indicator (fun _ => (1 : ℝ≥0∞)) (w.shift ((τc w).untopD 0)) ∂P (e : EReal)
        = ∫⁻ w, F.indicator (fun w => A.indicator (fun _ => (1 : ℝ≥0∞))
            (w.shift ((τc w).untopD 0))) w ∂P (e : EReal) := (lintegral_indicator hFm _).symm
      _ ≤ ∫⁻ w, ({w : ContinuousPath EReal |
            firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)}).indicator
            (fun _ => (1 : ℝ≥0∞)) w ∂P (e : EReal) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hP.ae_eval_zero (e : EReal)] with w hw0
          by_cases hwF : w ∈ F
          · rw [Set.indicator_of_mem hwF]
            by_cases hsh : w.shift ((τc w).untopD 0) ∈ A
            · have hτn : τc w ≤ (n : WithTop ℝ≥0) := hwF
              obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hτn)
              have hs_le : s ≤ n := WithTop.coe_le_coe.1 (by rw [hs]; exact hτn)
              have hun : (τc w).untopD 0 = s := by rw [← hs]; rfl
              rw [hun] at hsh
              rw [hun]
              have hcmem : (((c : ℚ) : ℝ) : EReal) ∈ Set.uIcc (w.1 0) (b : EReal) := by
                rw [hw0]
                exact coe_mem_uIcc_of_mem_Ioo_min_max hcJ
              have hres := HitEvents.residual w (b : EReal) s (by rw [hs]; exact HitEvents.cross w hcmem)
              have hbigmem : w ∈ {w : ContinuousPath EReal |
                  firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)} := by
                change firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)
                calc firstHitTime (b : EReal) w.1 = (s : WithTop ℝ≥0) +
                      firstHitTime (b : EReal) (w.shift s).1 := hres
                  _ ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0) := add_le_add (WithTop.coe_le_coe.2 hs_le) hsh
              rw [Set.indicator_of_mem hsh, Set.indicator_of_mem hbigmem]
            · rw [Set.indicator_of_notMem hsh]
              exact zero_le
          · rw [Set.indicator_of_notMem hwF]
            exact zero_le
      _ = P (e : EReal) {w : ContinuousPath EReal |
            firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)} := by
          rw [lintegral_indicator_const hbig, one_mul]
  have hpos : 0 < P (e : EReal) F * P (((c : ℚ) : ℝ) : EReal) A := ENNReal.mul_pos hn hm
  calc (0 : ℝ≥0∞) < P (e : EReal) F * P (((c : ℚ) : ℝ) : EReal) A := hpos
    _ = ∫⁻ w in F, A.indicator (fun _ => (1 : ℝ≥0∞)) (w.shift ((τc w).untopD 0)) ∂P (e : EReal) :=
        (key.trans hcongr).symm
    _ ≤ P (e : EReal) {w | firstHitTime (b : EReal) w.1 ≤ (n : WithTop ℝ≥0) + (m : WithTop ℝ≥0)} := hbound
    _ = P (e : EReal) {w | firstHitTime (b : EReal) w.1 ≤ (n + m : ℝ≥0)} := by rw [← WithTop.coe_add]

/-- The image under the coercion of the unordered interval of two reals is the unordered interval in
the extended line. -/
private lemma coe_image_uIcc : ((↑) '' Set.uIcc e b : Set EReal) = Set.uIcc (e : EReal) (b : EReal) := by
  rcases le_total e b with heb | hbe
  · rw [Set.uIcc_of_le heb, Set.uIcc_of_le (EReal.coe_le_coe_iff.2 heb), EReal.image_coe_Icc]
  · rw [Set.uIcc_of_ge hbe, Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 hbe), EReal.image_coe_Icc]

/-- The map from extended nonnegative times to `[0, ∞]` is finite exactly on the finite times. -/
private lemma timeToENNReal_lt_top_iff (t : WithTop ℝ≥0) : timeToENNReal t < ∞ ↔ t < ⊤ := by
  cases t using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe s => exact Iff.rfl

/-- Helper for the proof of [kallenberg2021], Theorem 33.15: leaving a reflecting end `e` of the
interval of a regular diffusion, the passage to a state `b` of the interval has a finite mean,
uniformly over the starting points between `e` and `b`. -/
theorem ReflectPassage.mean (hP : IsRegularDiffusion I P) (he : e ∈ closure I \ interior I)
    (hr : IsReflectingPoint P e) (hb : b ∈ I) (hne : e ≠ b) :
    ∃ C : ℝ≥0, ∀ x ∈ Set.uIcc e b, (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (x : EReal)) ≤ C := by
  have heI : e ∈ I := by
    obtain ⟨z, hz, hze⟩ := (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).2 hr
    rwa [EReal.coe_injective hze] at hz
  obtain ⟨lo, hi, _hlt, hcl, _hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have heIcc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure heI
    rw [hclI] at h
    simpa using h
  have hbIcc : (b : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure hb
    rw [hclI] at h
    simpa using h
  have heends : (e : EReal) = lo ∨ (e : EReal) = hi := by
    have h1 : (e : EReal) ∈ intervalEndpoints I := by
      rw [intervalEndpoints]
      refine ⟨?_, ?_⟩
      · rw [hcl]
        exact heIcc
      · rintro ⟨x, hx, hxe⟩
        exact he.2 (by rwa [EReal.coe_injective hxe] at hx)
    rw [hends] at h1
    simpa using h1
  let D : Set EReal := (↑) '' Set.uIcc e b
  have hcoe : D = Set.uIcc (e : EReal) (b : EReal) := coe_image_uIcc
  have ht : IsStoppingTime (Filtration.pathRightCont Continuous) (fun w : ContinuousPath EReal ↦ firstHitTime (b : EReal) w.1) :=
    HitEvents.hit (b : EReal)
  have hs : ∀ x ∈ D, ∀ᵐ w ∂P x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < firstHitTime (b : EReal) w.1 →
      w.1 t ∈ D ∧ firstHitTime (b : EReal) w.1 = (t : WithTop ℝ≥0) + firstHitTime (b : EReal) (w.shift t).1 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    have hx₀I : x₀ ∈ I := by
      rcases le_total e b with heb | hbe
      · exact hP.ordConnected.out heI hb (by rwa [Set.uIcc_of_le heb] at hx₀)
      · exact hP.ordConnected.out hb heI (by rwa [Set.uIcc_of_ge hbe] at hx₀)
    filter_upwards [hP.ae_eval_zero (x₀ : EReal), hP.ae_mem_closure x₀ hx₀I] with w hw0 hwcl t htbt
    have hstay : ∀ s, w.1 s ∈ Set.Icc lo hi := fun s => by
      have h := hwcl s
      rwa [hcl] at h
    refine ⟨?_, HitEvents.residual w (b : EReal) t htbt.le⟩
    rw [hcoe]
    rcases le_total e b with heb | hbe
    · rw [Set.uIcc_of_le heb] at hx₀
      rw [Set.uIcc_of_le (EReal.coe_le_coe_iff.2 heb), Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · rcases heends with h | h
        · rw [h]
          exact (hstay t).1
        · exact absurd (EReal.coe_injective (le_antisymm (EReal.coe_le_coe_iff.2 heb) (by rw [h]; exact hbIcc.2))) hne
      · by_contra hcon
        push Not at hcon
        have hbx : (b : EReal) ∈ Set.uIcc (w.1 0) (w.1 t) := by
          rw [hw0, Set.uIcc_of_le ((EReal.coe_le_coe_iff.2 hx₀.2).trans hcon.le), Set.mem_Icc]
          exact ⟨EReal.coe_le_coe_iff.2 hx₀.2, hcon.le⟩
        exact absurd ((HitEvents.cross w hbx).trans (HitEvents.firstHitTime_le rfl)) (not_le.2 htbt)
    · rw [Set.uIcc_of_ge hbe] at hx₀
      rw [Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 hbe), Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        have hbx : (b : EReal) ∈ Set.uIcc (w.1 0) (w.1 t) := by
          rw [hw0, Set.uIcc_of_ge (hcon.le.trans (EReal.coe_le_coe_iff.2 hx₀.1)), Set.mem_Icc]
          exact ⟨hcon.le, EReal.coe_le_coe_iff.2 hx₀.1⟩
        exact absurd ((HitEvents.cross w hbx).trans (HitEvents.firstHitTime_le rfl)) (not_le.2 htbt)
      · rcases heends with h | h
        · exact absurd (EReal.coe_injective (le_antisymm (by rw [h]; exact hbIcc.1) (EReal.coe_le_coe_iff.2 hbe))) hne
        · rw [h]
          exact (hstay t).2
  have hp : ∃ r : ℝ≥0, ∃ d : ℝ≥0∞, 0 < d ∧ ∀ x ∈ D, d ≤ P x {w | firstHitTime (b : EReal) w.1 ≤ r} := by
    obtain ⟨r, hr0⟩ := exists_measure_firstHitTime_le_ne_zero hP he hr hb hne
    refine ⟨r, P (e : EReal) {w | firstHitTime (b : EReal) w.1 ≤ r}, pos_iff_ne_zero.2 hr0, fun x hx => ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    exact UniformTrials.pass hP.toIsDiffusion (x := (e : EReal)) (y := (x₀ : EReal)) (z := (b : EReal))
      (by rw [← hcoe]; exact ⟨x₀, hx₀, rfl⟩) r
  obtain ⟨C, hC⟩ := UniformTrials.bound hP.toIsDiffusion (D := D) ht hs hp
  exact ⟨C, fun x hx => hC (x : EReal) ⟨x, hx, rfl⟩⟩

/-- Helper for the proof of [kallenberg2021], Theorem 33.15: leaving a reflecting end `e` of the
interval of a regular diffusion, a state `b` of the interval is reached almost surely, from `e`
itself. -/
theorem ReflectPassage.finite (hP : IsRegularDiffusion I P) (he : e ∈ closure I \ interior I)
    (hr : IsReflectingPoint P e) (hb : b ∈ I) (hne : e ≠ b) :
    ∀ᵐ w ∂P (e : EReal), firstHitTime (b : EReal) w.1 < ⊤ := by
  obtain ⟨C, hC⟩ := ReflectPassage.mean hP he hr hb hne
  have hbound : ∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal) ≤ (C : ℝ≥0∞) :=
    hC e (Set.left_mem_uIcc)
  have hmeas : Measurable fun w : ContinuousPath EReal ↦ timeToENNReal (firstHitTime (b : EReal) w.1) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit (b : EReal)).measurable' measurableSet_Ioi
  have hne_top : ∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hbound
  filter_upwards [ae_lt_top hmeas hne_top] with w hw
  exact (timeToENNReal_lt_top_iff _).1 hw

end Internal.OneDimensionalDiffusions
end Kallenberg

