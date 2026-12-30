/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.StateContinuity
public import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `firstHitTime_le`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.OrderClosed

/-! # Auxiliary results: Vanishing transition from a remote end

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open StateContinuity

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace RemoteEnd

/-- Hitting an intermediate level postpones the hitting time: the time to reach `a` is at most the
time to reach an intermediate level `c` plus the additional time needed from `c` to reach `a`. -/
private lemma firstHitTime_le_add (w : ContinuousPath EReal) (c a : EReal) (s t : ℝ≥0)
    (hw : firstHitTime c w.1 ≤ s)
    (h : firstHitTime a (w.shift ((firstHitTime c w.1).untopD 0)).1 ≤ t) :
    firstHitTime a w.1 ≤ s + t := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hw)
  have hrt : (firstHitTime c w.1).untopD 0 = r := by rw [← hr, WithTop.untopD_coe]
  have hh : firstHitTime a (w.shift r).1 ≤ t := by rw [← hrt]; exact h
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hh)
  have hwu : w.1 (u + r) = a := ((firstHitTime_eq_coe_iff (w.shift r).2 a u).1 hu.symm).1
  have hu' : u ≤ t := by rw [← WithTop.coe_le_coe, hu]; exact hh
  have hr' : r ≤ s := by rw [← WithTop.coe_le_coe, hr]; exact hw
  calc firstHitTime a w.1 ≤ (u + r : ℝ≥0) := HitEvents.firstHitTime_le hwu
    _ ≤ s + t := by
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.2 (by rw [add_comm u r]; exact add_le_add hr' hu')

/-- The probability of reaching `a` within `s + t` is at least the probability of reaching an
intermediate state `c` within `s` times the probability of reaching `a` from `c` within `t`. -/
private lemma measure_mul_le (h : IsDiffusion I P) (x c a : EReal) (s t : ℝ≥0) :
    P x {w | firstHitTime c w.1 ≤ s} * P c {w | firstHitTime a w.1 ≤ t}
      ≤ P x {w | firstHitTime a w.1 ≤ s + t} := by
  have := h.isMarkovKernel
  have hτ := HitEvents.hit c
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime a w.1 ≤ t} :=
    (HitEvents.hit a).measurable' measurableSet_Iic
  have hA' : MeasurableSet {w : ContinuousPath EReal | firstHitTime a w.1 ≤ s + t} :=
    (HitEvents.hit a).measurable' measurableSet_Iic
  have hF : MeasurableSet[hτ.ambientSpace] {w : ContinuousPath EReal | firstHitTime c w.1 ≤ s} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iic
  have hF' : MeasurableSet {w : ContinuousPath EReal | firstHitTime c w.1 ≤ s} := hF.1
  have hf : ∀ w ∈ {w : ContinuousPath EReal | firstHitTime c w.1 ≤ s}, firstHitTime c w.1 ≠ ⊤ :=
    fun w hw => ne_top_of_le_ne_top WithTop.coe_ne_top hw
  have hg : Measurable ({w : ContinuousPath EReal | firstHitTime a w.1 ≤ t}.indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hs := Restart.restart h x hτ hF hf hg
  simp only [lintegral_indicator_const hA, one_mul] at hs
  calc P x {w | firstHitTime c w.1 ≤ s} * P c {w | firstHitTime a w.1 ≤ t}
      = ∫⁻ _ in {w | firstHitTime c w.1 ≤ s}, P c {w | firstHitTime a w.1 ≤ t} ∂P x := by
        rw [setLIntegral_const]
        exact mul_comm _ _
    _ = ∫⁻ w in {w | firstHitTime c w.1 ≤ s},
          P (w.1 ((firstHitTime c w.1).untopD 0)) {w | firstHitTime a w.1 ≤ t} ∂P x := by
        refine setLIntegral_congr_fun hF' fun w hw => ?_
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hf w hw)
        have hrt : (firstHitTime c w.1).untopD 0 = r := by rw [← hr, WithTop.untopD_coe]
        rw [hrt, ((firstHitTime_eq_coe_iff w.2 c r).1 hr.symm).1]
    _ = ∫⁻ w in {w | firstHitTime c w.1 ≤ s},
          {w | firstHitTime a w.1 ≤ t}.indicator (fun _ => (1 : ℝ≥0∞))
            (w.shift ((firstHitTime c w.1).untopD 0)) ∂P x := hs.symm
    _ ≤ ∫⁻ w, {w | firstHitTime a w.1 ≤ s + t}.indicator (fun _ => (1 : ℝ≥0∞)) w ∂P x := by
        rw [← lintegral_indicator hF']
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ {w : ContinuousPath EReal | firstHitTime c w.1 ≤ s}
        · by_cases ha : w.shift ((firstHitTime c w.1).untopD 0) ∈ {w : ContinuousPath EReal | firstHitTime a w.1 ≤ t}
          · have hmem : w ∈ {w : ContinuousPath EReal | firstHitTime a w.1 ≤ s + t} :=
              firstHitTime_le_add w c a s t hw ha
            simp only [Set.indicator_of_mem hw, Set.indicator_of_mem ha, Set.indicator_of_mem hmem]
            exact le_rfl
          · simp only [Set.indicator_of_mem hw, Set.indicator_of_notMem ha]
            exact zero_le
        · simp only [Set.indicator_of_notMem hw]
          exact zero_le
    _ = P x {w | firstHitTime a w.1 ≤ s + t} := by
        rw [lintegral_indicator_const hA', one_mul]

/-- Betweenness is transitive for unordered closed intervals. -/
private lemma uIcc_trans {x y z e : EReal} (hxy : y ∈ Set.uIcc x e) (hyz : z ∈ Set.uIcc y e) :
    y ∈ Set.uIcc x z := by
  simp only [Set.mem_uIcc] at hxy hyz ⊢
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inl ⟨h1, h2.trans h3⟩
  · exact Or.inr ⟨h4.trans h1, h2⟩
  · exact Or.inr ⟨h4, h2⟩

/-- A point of the interior of `I` defines a relative neighbourhood of an endpoint `e` of `I` whose
points lie between it and `e`. -/
private lemma uIcc_mem_nhdsWithin (hI : I.OrdConnected) (hne : (interior I).Nonempty)
    {e y : EReal} (he : e ∈ intervalEndpoints I) (hy : y ∈ ((↑) '' interior I : Set EReal)) :
    Set.uIcc y e ∈ 𝓝[((↑) '' interior I : Set EReal)] e := by
  obtain ⟨a, b, hab, -, hint, -, hends⟩ := IntervalEnds.ends hI hne
  rw [hint] at hy ⊢
  rw [hends] at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Iic_mem_nhds hy.1)) self_mem_nhdsWithin) ?_
    intro z hz
    exact Set.mem_uIcc.2 (Or.inr ⟨hz.2.1.le, hz.1⟩)
  · refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hy.2)) self_mem_nhdsWithin) ?_
    intro z hz
    exact Set.mem_uIcc.2 (Or.inl ⟨hz.1, hz.2.2.le⟩)

/-- At an endpoint which is neither accessible nor an entrance boundary, some interior state is
reached before any fixed time with a probability that vanishes as the starting point tends to the
endpoint. -/
private lemma exists_anchor (hp : IsRegularDiffusion I P) {e : EReal} (he : e ∈ intervalEndpoints I) (ha : ¬ IsAccessiblePoint I P e)
    (hn : ¬ IsEntranceBoundary I P e) :
    ∃ x ∈ interior I, ∀ r : ℝ≥0, Tendsto (fun z ↦ P z {w | firstHitTime (x : EReal) w.1 ≤ r}) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 0) := by
  obtain ⟨x, hx, hr⟩ : ∃ x ∈ interior I, ∀ r : ℝ≥0,
      ¬ 0 < ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
        P (y : EReal) {w | firstHitTime (x : EReal) w.1 ≤ r} := by
    by_contra! hc
    exact hn ⟨he, ha, hc⟩
  refine ⟨x, hx, fun r ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_⟩
  have h0 := (not_lt.1 (hr r)).trans_lt hδ
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 h0
  obtain ⟨⟨hyI, hyx⟩, hyδ⟩ := iInf_lt_iff.1 hy
  filter_upwards [uIcc_mem_nhdsWithin hp.ordConnected hp.nonempty_interior he (Set.mem_image_of_mem _ hyI)] with z hz
  have hyz : (y : EReal) ∈ Set.uIcc z x := by
    rw [Set.uIcc_comm]
    exact uIcc_trans (Set.Ioo_subset_Icc_self hyx) hz
  exact (UniformTrials.pass hp.toIsDiffusion hyz r).trans hyδ.le

/-- At an endpoint which is neither accessible nor an entrance boundary, every interior state is
reached before any fixed time with a probability that vanishes as the starting point tends to the
endpoint. -/
private lemma tendsto_hit (hp : IsRegularDiffusion I P) {e : EReal} (he : e ∈ intervalEndpoints I) (ha : ¬ IsAccessiblePoint I P e)
    (hn : ¬ IsEntranceBoundary I P e) {c : ℝ} (hc : c ∈ interior I) (t : ℝ≥0) :
    Tendsto (fun z ↦ P z {w | firstHitTime (c : EReal) w.1 ≤ t}) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 0) := by
  have := hp.isMarkovKernel
  obtain ⟨x, hx, hlim⟩ := exists_anchor hp he ha hn
  obtain ⟨r, hr⟩ : ∃ r : ℕ, P c {w | firstHitTime (x : EReal) w.1 ≤ ((r : ℝ≥0) : WithTop ℝ≥0)} ≠ 0 := by
    by_contra! h0
    refine hp.measure_firstHitTime_ne_zero c hc x (interior_subset hx) (measure_mono_null (fun w hw ↦ ?_) (measure_iUnion_null h0))
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (show firstHitTime (x : EReal) w.1 < ⊤ from hw).ne
    obtain ⟨n, hn⟩ := exists_nat_ge u
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    rw [Set.mem_ofPred_eq, ← hu]
    exact WithTop.coe_le_coe.2 hn
  have h1 := ENNReal.Tendsto.div_const (hlim (t + r)) (Or.inr hr)
  rw [ENNReal.zero_div] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun z ↦ ?_
  refine (ENNReal.le_div_iff_mul_le (Or.inl hr) (Or.inl (measure_ne_top _ _))).2 ?_
  simpa only [WithTop.coe_add] using measure_mul_le hp.toIsDiffusion z c x t r

/-- A path started between `c` and `e` which hits neither `c` nor `e` up to the time `t` is still
between them at the time `t`. -/
private lemma mem_uIcc_of_lt (w : ContinuousPath EReal) {c e : EReal} {t : ℝ≥0} (h0 : w.1 0 ∈ Set.uIcc c e)
    (hc : (t : WithTop ℝ≥0) < firstHitTime c w.1) (he : (t : WithTop ℝ≥0) < firstHitTime e w.1) : w.1 t ∈ Set.uIcc c e := by
  rcases le_total c e with h | h
  · rw [Set.uIcc_of_le h] at h0 ⊢
    exact Set.Ioo_subset_Icc_self (HitEvents.inside w h0 (lt_min hc he))
  · rw [Set.uIcc_of_ge h] at h0 ⊢
    exact Set.Ioo_subset_Icc_self (HitEvents.inside w h0 (lt_min he hc))

/-- For a regular diffusion and an endpoint `e` which is neither accessible nor an entrance
boundary, the mean of a continuous function `f` of the state at a fixed time tends to `f e` as the
starting point tends to `e` from the interior of the interval. -/
theorem limit (hp : IsRegularDiffusion I P) {e : EReal} (he : e ∈ intervalEndpoints I) (ha : ¬ IsAccessiblePoint I P e)
    (hn : ¬ IsEntranceBoundary I P e) (f : C(EReal, ℝ)) (t : ℝ≥0) :
    Tendsto (obs P f t) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 (f e)) := by
  have := hp.isMarkovKernel
  have hbot : (𝓝[((↑) '' interior I : Set EReal)] e).NeBot := by
    obtain ⟨a, b, hab, hcl, hint, -, -⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
    rw [← mem_closure_iff_nhdsWithin_neBot, hint, closure_Ioo hab.ne, ← hcl]
    exact he.1
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- an interior state `c` such that `f` is close to `f e` between `c` and `e`
  have hV : ∀ᶠ z in 𝓝 e, ‖f z - f e‖ < ε / 2 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (f.continuous.tendsto e) (ε / 2) (half_pos hε)
  have hU : Tendsto (fun c : EReal ↦ Set.uIcc c e) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 e).smallSets :=
    Tendsto.uIcc (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  obtain ⟨_, hcV, c, hc, rfl⟩ := ((hU.eventually (eventually_smallSets_subset.2 hV)).and self_mem_nhdsWithin).exists
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t} := (HitEvents.hit _).measurable' measurableSet_Iic
  have hlim : Tendsto (fun z ↦ (P z).real {w | firstHitTime (c : EReal) w.1 ≤ t} * (2 * ‖f‖)) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_hit hp he ha hn hc t)
    simpa only [ENNReal.toReal_zero, zero_mul, Function.comp_def, measureReal_def] using h1.mul_const (2 * ‖f‖)
  filter_upwards [uIcc_mem_nhdsWithin hp.ordConnected hp.nonempty_interior he (Set.mem_image_of_mem _ hc), self_mem_nhdsWithin,
    hlim.eventually_lt_const (half_pos hε)] with z hz hzI hzA
  have hm : Measurable fun w : ContinuousPath EReal ↦ f (w.1 t) :=
    f.continuous.measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  have hi : Integrable (fun w : ContinuousPath EReal ↦ f (w.1 t)) (P z) :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖ (ae_of_all _ fun w ↦ f.norm_coe_le_norm _)
  have hind : Integrable ({w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t}.indicator fun _ ↦ 2 * ‖f‖) (P z) :=
    (integrable_const _).indicator hA
  have hze : ∀ᵐ w ∂P z, firstHitTime e w.1 = ⊤ := by
    obtain ⟨x, hx, rfl⟩ := hzI
    have h0 : P (x : EReal) {w | firstHitTime e w.1 < ⊤} = 0 := by
      by_contra h0
      exact ha ⟨x, hx, h0⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact not_lt_top_iff.1 hw
  have hbound : ∀ᵐ w ∂P z, ‖f (w.1 t) - f e‖ ≤
      ε / 2 + {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t}.indicator (fun _ ↦ 2 * ‖f‖) w := by
    filter_upwards [hze, hp.ae_eval_zero z] with w hw hw0
    by_cases hwA : firstHitTime (c : EReal) w.1 ≤ t
    · rw [Set.indicator_of_mem (show w ∈ {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t} from hwA)]
      have h1 := norm_sub_le (f (w.1 t)) (f e)
      have h2 := f.norm_coe_le_norm (w.1 t)
      have h3 := f.norm_coe_le_norm e
      linarith
    · rw [Set.indicator_of_notMem (show w ∉ {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t} from hwA), add_zero]
      exact (hcV (mem_uIcc_of_lt w (hw0 ▸ hz) (not_le.1 hwA) (hw ▸ WithTop.coe_lt_top t))).le
  calc dist (obs P f t z) (f e) = ‖∫ w, (f (w.1 t) - f e) ∂P z‖ := by
        rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, dist_eq_norm, obs]
    _ ≤ ∫ w, ‖f (w.1 t) - f e‖ ∂P z := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (ε / 2 + {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 ≤ t}.indicator (fun _ ↦ 2 * ‖f‖) w) ∂P z :=
        integral_mono_ae (hi.sub (integrable_const _)).norm ((integrable_const _).add hind) hbound
    _ = ε / 2 + (P z).real {w | firstHitTime (c : EReal) w.1 ≤ t} * (2 * ‖f‖) := by
        rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul]
    _ < ε := by linarith

end RemoteEnd
end Internal.OneDimensionalDiffusions
end Kallenberg
