/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-! # Auxiliary results: Continuity at ordinary and accessible states

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`: the
mean of a continuous function of the state at a fixed time is continuous in the starting point, from
the interior of the interval, at every accessible state. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The mean of the function `f` of the state at the time `t`, under the law `P z` of the paths
started at `z`. -/
noncomputable def StateContinuity.obs (P : Kernel EReal (ContinuousPath EReal)) (f : EReal → ℝ) (t : ℝ≥0) (z : EReal) : ℝ :=
  ∫ w, f (w.1 t) ∂P z

namespace StateContinuity

/-- A state is hit no later than `s` only if it is visited at the hitting time, which is at most
`s`. -/
private lemma exists_of_firstHitTime_le (w : ContinuousPath EReal) {y : EReal} {s : ℝ≥0} (h : firstHitTime y w.1 ≤ s) :
    ∃ u ≤ s, firstHitTime y w.1 = u ∧ w.1 u = y := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  rw [← hu] at h
  exact ⟨u, WithTop.coe_le_coe.1 h, hu.symm, ((firstHitTime_eq_coe_iff w.2 y u).1 hu.symm).1⟩

/-- If a path has not hit `e` up to the time `s`, then it has not hit the states close to `e`
either. -/
private lemma eventually_lt_firstHitTime (w : ContinuousPath EReal) {e : EReal} {s : ℝ≥0} (h : (s : WithTop ℝ≥0) < firstHitTime e w.1) :
    ∀ᶠ y in 𝓝 e, (s : WithTop ℝ≥0) < firstHitTime y w.1 := by
  have hK : IsClosed (w.1 '' Set.Icc 0 s) := (isCompact_Icc.image w.2).isClosed
  have he : e ∉ w.1 '' Set.Icc 0 s := by
    rintro ⟨u, hu, hue⟩
    exact h.not_ge ((sInf_le ⟨u, hue, rfl⟩ : firstHitTime e w.1 ≤ u).trans (WithTop.coe_le_coe.2 hu.2))
  filter_upwards [hK.isOpen_compl.mem_nhds he] with y hy
  by_contra! hc
  obtain ⟨u, hu, -, huy⟩ := exists_of_firstHitTime_le w hc
  exact hy ⟨u, ⟨zero_le, hu⟩, huy⟩

/-- The function of the path in the numerator: `f` at the time `t` after the hitting time of `y`, if
this one is at most `r`, and `0` otherwise. -/
private noncomputable def numer (f : EReal → ℝ) (t r : ℝ≥0) (y : EReal) : ContinuousPath EReal → ℝ :=
  {w | firstHitTime y w.1 ≤ r}.indicator fun w ↦ f (w.1 (t + (firstHitTime y w.1).untopD 0))

/-- The numerator on the event that `y` is hit before the time `r`. -/
private lemma numer_of_le (f : EReal → ℝ) (t : ℝ≥0) {r : ℝ≥0} {y : EReal} {w : ContinuousPath EReal} (h : firstHitTime y w.1 ≤ r) :
    numer f t r y w = f (w.1 (t + (firstHitTime y w.1).untopD 0)) :=
  Set.indicator_of_mem (s := {w : ContinuousPath EReal | firstHitTime y w.1 ≤ r}) h _

/-- The numerator vanishes if `y` is not hit before the time `r`. -/
private lemma numer_of_lt (f : EReal → ℝ) (t : ℝ≥0) {r : ℝ≥0} {y : EReal} {w : ContinuousPath EReal} (h : r < firstHitTime y w.1) :
    numer f t r y w = 0 :=
  Set.indicator_of_notMem (s := {w : ContinuousPath EReal | firstHitTime y w.1 ≤ r}) (not_le.2 h) _

/-- Along a path started at `z`, the numerator is continuous at `e` from the side of `z`. -/
private lemma tendsto_numer (f : C(EReal, ℝ)) (t r : ℝ≥0) {z e : EReal} (w : ContinuousPath EReal) (hw : w.1 0 = z) :
    Tendsto (fun y ↦ numer f t r y w) (𝓝[Set.uIcc z e] e) (𝓝 (numer f t r e w)) := by
  by_cases hr : firstHitTime e w.1 ≤ r
  · obtain ⟨T, hT, hTe, -⟩ := exists_of_firstHitTime_le w hr
    have hle : ∀ᶠ y in 𝓝[Set.uIcc z e] e, firstHitTime y w.1 ≤ T := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← hTe]
      exact HitEvents.cross w (hw ▸ hy)
    have hlim : Tendsto (fun y ↦ (firstHitTime y w.1).untopD 0) (𝓝[Set.uIcc z e] e) (𝓝 T) := by
      refine tendsto_order.2 ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have h1 : (s : WithTop ℝ≥0) < firstHitTime e w.1 := by
          rw [hTe]
          exact WithTop.coe_lt_coe.2 hs
        filter_upwards [hle, nhdsWithin_le_nhds (eventually_lt_firstHitTime w h1)] with y hy hsy
        obtain ⟨u, -, hu, -⟩ := exists_of_firstHitTime_le w hy
        rw [hu] at hsy ⊢
        exact WithTop.coe_lt_coe.1 hsy
      · filter_upwards [hle] with y hy
        obtain ⟨u, huT, hu, -⟩ := exists_of_firstHitTime_le w hy
        rw [hu]
        exact huT.trans_lt hs
    have h2 : numer f t r e w = f (w.1 (t + T)) := by
      rw [numer_of_le f t hr, hTe, WithTop.untopD_coe]
    rw [h2]
    refine (((f.continuous.comp w.2).tendsto (t + T)).comp (hlim.const_add t)).congr' ?_
    filter_upwards [hle] with y hy
    exact (numer_of_le f t (hy.trans (WithTop.coe_le_coe.2 hT))).symm
  · rw [numer_of_lt f t (not_le.1 hr)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_firstHitTime w (not_le.1 hr))] with y hy
    exact (numer_of_lt f t hy).symm

/-- The event that a state is hit before the time `r` is measurable. -/
private lemma measurableSet_hit (y : EReal) (r : ℝ≥0) : MeasurableSet {w : ContinuousPath EReal | firstHitTime y w.1 ≤ r} :=
  (HitEvents.hit y).measurable' measurableSet_Iic

/-- The numerator is measurable. -/
private lemma measurable_numer (f : C(EReal, ℝ)) (t r : ℝ≥0) (y : EReal) : Measurable (numer f t r y) := by
  refine Measurable.indicator (f.continuous.measurable.comp ?_) (measurableSet_hit y r)
  exact TimeValues.joint.comp ((measurable_const.add ((HitEvents.hit y).measurable'.untopD 0)).prodMk measurable_id)

/-- On the event that `y` is hit before the time `r`, the path after the hitting time has the law
`P y`. -/
private lemma map_shift (h : IsDiffusion I P) (z y : EReal) (r : ℝ≥0) :
    ((P z).restrict {w | firstHitTime y w.1 ≤ r}).map (fun w ↦ w.shift ((firstHitTime y w.1).untopD 0)) =
      P z {w | firstHitTime y w.1 ≤ r} • P y := by
  have hτ := HitEvents.hit y
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((firstHitTime y w.1).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have hF := measurableSet_hit y r
  refine Measure.ext fun A hA ↦ ?_
  have h1 := Restart.restart h z hτ (F := {w | firstHitTime y w.1 ≤ r})
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iic)
    (fun w hw ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hw) (measurable_one.indicator hA)
  rw [← lintegral_map (measurable_one.indicator hA) hθ, lintegral_indicator_one hA] at h1
  rw [h1, Measure.smul_apply, smul_eq_mul, mul_comm, ← setLIntegral_const]
  refine setLIntegral_congr_fun hF fun w hw ↦ ?_
  obtain ⟨u, -, hu, huy⟩ := exists_of_firstHitTime_le w hw
  simp only [hu, WithTop.untopD_coe, huy]
  exact lintegral_indicator_one hA

/-- The integral of the numerator is the probability to hit `y` before the time `r`, times the mean
from `y`. -/
private lemma integral_numer (h : IsDiffusion I P) (f : C(EReal, ℝ)) (t r : ℝ≥0) (z y : EReal) :
    ∫ w, numer f t r y w ∂P z = (P z).real {w | firstHitTime y w.1 ≤ r} * obs P f t y := by
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((firstHitTime y w.1).untopD 0) :=
    TimeValues.shift.comp (((HitEvents.hit y).measurable'.untopD 0).prodMk measurable_id)
  have hm : Measurable fun w : ContinuousPath EReal ↦ f (w.1 t) :=
    f.continuous.measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  have h1 := integral_map (μ := (P z).restrict {w | firstHitTime y w.1 ≤ r}) hθ.aemeasurable hm.aestronglyMeasurable
  rw [map_shift h, integral_smul_measure] at h1
  exact (integral_indicator (measurableSet_hit y r)).trans h1.symm

/-- The integral of the numerator is continuous at `e` from the side of the starting point `z`. -/
private lemma tendsto_integral_numer (h : IsDiffusion I P) (f : C(EReal, ℝ)) (t r : ℝ≥0) (z e : EReal) :
    Tendsto (fun y ↦ ∫ w, numer f t r y w ∂P z) (𝓝[Set.uIcc z e] e) (𝓝 (∫ w, numer f t r e w ∂P z)) := by
  have := h.isMarkovKernel
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun y ↦ (measurable_numer f t r y).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ae_of_all _ fun w ↦ ?_) (integrable_const _) ?_
  · exact (norm_indicator_le_norm_self _ _).trans (f.norm_coe_le_norm _)
  · filter_upwards [h.ae_eval_zero z] with w hw
    exact tendsto_numer f t r w hw

/-- If `e` is hit with positive probability from `z`, then the mean of `f` at the time `t` is
continuous at `e` from the side of `z`. -/
private lemma tendsto_side (h : IsDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) {z e : EReal}
    (hz : P z {w | firstHitTime e w.1 < ⊤} ≠ 0) : Tendsto (obs P f t) (𝓝[Set.uIcc z e] e) (𝓝 (obs P f t e)) := by
  have := h.isMarkovKernel
  obtain ⟨r, hr⟩ : ∃ r : ℕ, P z {w | firstHitTime e w.1 ≤ ((r : ℝ≥0) : WithTop ℝ≥0)} ≠ 0 := by
    by_contra! hc
    refine hz (measure_mono_null (fun w hw ↦ ?_) (measure_iUnion_null hc))
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (show firstHitTime e w.1 < ⊤ from hw).ne
    obtain ⟨n, hn⟩ := exists_nat_ge u
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    rw [Set.mem_ofPred_eq, ← hu]
    exact WithTop.coe_le_coe.2 hn
  have hpos : (P z).real {w | firstHitTime e w.1 ≤ ((r : ℝ≥0) : WithTop ℝ≥0)} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hr
  have hone (y : EReal) : ∫ w, numer (ContinuousMap.const EReal (1 : ℝ)) t r y w ∂P z =
      (P z).real {w | firstHitTime y w.1 ≤ ((r : ℝ≥0) : WithTop ℝ≥0)} := by
    rw [integral_numer h]
    simp [obs]
  have hd := tendsto_integral_numer h (ContinuousMap.const EReal (1 : ℝ)) t r z e
  simp only [hone] at hd
  have hn := tendsto_integral_numer h f t r z e
  simp only [integral_numer h] at hn
  have hq := hn.div hd hpos
  rw [mul_div_cancel_left₀ _ hpos] at hq
  refine hq.congr' ?_
  filter_upwards [hd.eventually_ne hpos] with y hy
  exact mul_div_cancel_left₀ _ hy

/-- For a regular diffusion, the mean of a continuous function of the state at a fixed time is
continuous in the starting point, along the interior of the interval, at every accessible state.
Every interior state is accessible, so that this contains the continuity inside the interval. -/
theorem limit (hp : IsRegularDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) {e : EReal} (he : IsAccessiblePoint I P e) :
    Tendsto (obs P f t) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 (obs P f t e)) := by
  have hd := hp.toIsDiffusion
  obtain ⟨a, b, -, -, hab, -, -⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  rw [hab]
  by_cases hmem : e ∈ Set.Ioo a b
  · -- an interior state is hit from both sides, by regularity
    have hside {z : EReal} (hz : z ∈ Set.Ioo a b) : P z {w | firstHitTime e w.1 < ⊤} ≠ 0 := by
      rw [← hab] at hz hmem
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨y, hy, rfl⟩ := hmem
      exact hp.measure_firstHitTime_ne_zero x hx y (interior_subset hy)
    obtain ⟨z, haz, hze⟩ := exists_between hmem.1
    obtain ⟨z', hez, hzb⟩ := exists_between hmem.2
    have h1 := (tendsto_side hd f t (hside ⟨haz, hze.trans hmem.2⟩)).sup
      (tendsto_side hd f t (hside ⟨hmem.1.trans hez, hzb⟩))
    rw [← nhdsWithin_union] at h1
    refine h1.mono_left (nhdsWithin_le_iff.2 (nhdsWithin_le_nhds ?_))
    filter_upwards [Ioo_mem_nhds hze hez] with y hy
    rcases le_total y e with hye | hye
    · exact Or.inl (Set.mem_uIcc.2 (Or.inl ⟨hy.1.le, hye⟩))
    · exact Or.inr (Set.mem_uIcc.2 (Or.inr ⟨hye, hy.2.le⟩))
  · -- otherwise the interior lies on one side of `e`, that of the starting point given by the accessibility
    obtain ⟨x, hx, hxe⟩ := he
    have hxab : (x : EReal) ∈ Set.Ioo a b := hab ▸ Set.mem_image_of_mem _ hx
    refine (tendsto_side hd f t hxe).mono_left (nhdsWithin_le_iff.2 ?_)
    rcases lt_trichotomy (x : EReal) e with hlt | heq | hlt
    · have hbe : b ≤ e := not_lt.1 fun hc ↦ hmem ⟨hxab.1.trans hlt, hc⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with y hy hxy
      exact Set.mem_uIcc.2 (Or.inl ⟨le_of_lt hxy, hy.2.le.trans hbe⟩)
    · exact absurd (heq ▸ hxab) hmem
    · have hea : e ≤ a := not_lt.1 fun hc ↦ hmem ⟨hc, hlt.trans hxab.2⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy hxy
      exact Set.mem_uIcc.2 (Or.inr ⟨hea.trans hy.1.le, le_of_lt hxy⟩)

end StateContinuity
end Internal.OneDimensionalDiffusions
end Kallenberg
