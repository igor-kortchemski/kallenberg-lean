/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.DescentChain
-- `import all` for the private `descend`, `map_descend`, `measurable_descend`, `measurable_hit`
import all Kallenberg.Internal.OneDimensionalDiffusions.DescentChain
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LeftRightNhds

/-! # Auxiliary results: Concatenate descents at time zero

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`.

The coupled descents towards an entrance boundary are concatenated, with the time `0` at the
boundary: this gives the law of a continuous path that starts at the boundary, leaves it at once,
does not come back, and has the law of the diffusion after its first hit of every interior point. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {e : EReal}

namespace DescentPath

/-- A path that starts between `c` and `e` and avoids `e` stays between them before it hits `c`. -/
private lemma mem_uIcc_of_lt {c : EReal} {w : ContinuousPath EReal} (h0 : w.1 0 ∈ Set.uIcc c e) (hne : ∀ t, w.1 t ≠ e) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < firstHitTime c w.1) : w.1 s ∈ Set.uIcc c e := by
  have he : firstHitTime e w.1 = ⊤ := by
    by_contra h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    exact hne t ((firstHitTime_eq_coe_iff w.2 e t).1 ht.symm).1
  rcases le_total c e with h | h
  · rw [Set.uIcc_of_le h] at h0 ⊢
    exact Set.Ioo_subset_Icc_self (HitEvents.inside w h0 (lt_min hs (he ▸ WithTop.coe_lt_top s)))
  · rw [Set.uIcc_of_ge h] at h0 ⊢
    exact Set.Ioo_subset_Icc_self (HitEvents.inside w h0 (lt_min (he ▸ WithTop.coe_lt_top s) hs))

/-- The deterministic concatenation: paths `w n` that start at `a n`, avoid `e`, and are each the
next one shifted to its first hit of `a n`, are the pieces after the times `T n` of one continuous
path that starts at `e`, if the `T n` are the tail sums of these hitting times and tend to `0`. -/
private lemma glue {a : ℕ → EReal} {w : ℕ → ContinuousPath EReal} {d T : ℕ → ℝ≥0} (ha : ∀ n, a (n + 1) ∈ Set.uIoo (a n) e)
    (hlim : Tendsto a atTop (𝓝 e)) (h0 : ∀ n, (w n).1 0 = a n) (hne : ∀ n t, (w n).1 t ≠ e)
    (hd : ∀ n, firstHitTime (a n) (w (n + 1)).1 = d n) (hw : ∀ n, w n = (w (n + 1)).shift (d n))
    (hT : ∀ n, T n = d n + T (n + 1)) (hT0 : Tendsto T atTop (𝓝 0)) :
    ∃ X : ContinuousPath EReal, X.1 0 = e ∧ (∀ n, X.shift (T n) = w n) ∧ ∀ n t, t < T n → X.1 t ∈ Set.uIcc (a n) e := by
  classical
  have hdpos : ∀ n, 0 < d n := by
    intro n
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    have h1 := ((firstHitTime_eq_coe_iff (w (n + 1)).2 (a n) (d n)).1 (hd n)).1
    rw [h, h0] at h1
    have h2 := ha n
    rw [h1] at h2
    rcases le_total (a n) e with h3 | h3
    · rw [Set.uIoo_of_le h3] at h2
      exact lt_irrefl _ h2.1
    · rw [Set.uIoo_of_ge h3] at h2
      exact lt_irrefl _ h2.2
  have hTpos : ∀ n, 0 < T n := fun n ↦ by
    rw [hT n]
    exact add_pos_of_pos_of_nonneg (hdpos n) zero_le
  have hanti : Antitone T := antitone_nat_of_succ_le fun n ↦ by
    rw [hT n]
    exact le_add_of_nonneg_left zero_le
  have hsub : ∀ n m, n ≤ m → Set.uIcc (a m) e ⊆ Set.uIcc (a n) e := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih =>
      exact (Set.uIcc_subset_uIcc (Set.Ioo_subset_Icc_self (ha m)) Set.right_mem_uIcc).trans ih
  -- the pieces are consistent
  have hcons : ∀ t n m, n ≤ m → T n ≤ t → (w n).1 (t - T n) = (w m).1 (t - T m) := by
    intro t n m hnm hn
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih, hw m]
      change (w (m + 1)).1 (t - T m + d m) = _
      have h1 : T m ≤ t := (hanti hm).trans hn
      have h2 := hT m
      rw [h2] at h1 ⊢
      have h3 : t - T (m + 1) = t - (d m + T (m + 1)) + d m := tsub_eq_of_eq_add (by rw [add_assoc, tsub_add_cancel_of_le h1])
      exact congrArg (w (m + 1)).1 h3.symm
  let x : ℝ≥0 → EReal := fun t ↦ if h : ∃ n, T n ≤ t then (w (Nat.find h)).1 (t - T (Nat.find h)) else e
  have hx0 : x 0 = e := dite_eq_right (by
    rintro ⟨n, hn⟩
    exact (hTpos n).not_ge hn)
  have hx : ∀ t n, T n ≤ t → x t = (w n).1 (t - T n) := by
    intro t n hn
    have h : ∃ n, T n ≤ t := ⟨n, hn⟩
    have h1 : x t = (w (Nat.find h)).1 (t - T (Nat.find h)) := dite_eq_left h
    rw [h1]
    exact hcons t _ n (Nat.find_min' h hn) (Nat.find_spec h)
  have hbox : ∀ n t, t < T n → x t ∈ Set.uIcc (a n) e := by
    intro n t ht
    by_cases h : ∃ n, T n ≤ t
    · have hspec := Nat.find_spec h
      have hnlt : n < Nat.find h := by
        by_contra! hle
        exact ((hanti hle).trans hspec).not_gt ht
      obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := ⟨Nat.find h - 1, by lia⟩
      have hkt : t < T k := not_le.1 (Nat.find_min h (by lia))
      rw [hk] at hspec
      rw [hx t (k + 1) hspec]
      refine hsub n k (by lia) (mem_uIcc_of_lt ?_ (hne (k + 1)) ?_)
      · rw [h0]
        exact Set.Ioo_subset_Icc_self (ha k)
      · rw [hd k]
        refine WithTop.coe_lt_coe.2 ?_
        rw [hT k] at hkt
        exact (tsub_lt_iff_right hspec).2 hkt
    · have h1 : x t = e := dite_eq_right h
      rw [h1]
      exact Set.right_mem_uIcc
  have hcont : Continuous x := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · rw [ContinuousAt, hx0]
      intro U hU
      obtain ⟨n, hn⟩ := (tendsto_smallSets_iff.1 (hlim.uIcc (tendsto_const_nhds (x := e))) U hU).exists
      refine mem_map.2 (mem_of_superset (Iio_mem_nhds (hTpos n)) ?_)
      exact fun s hs ↦ hn (hbox n s hs)
    · obtain ⟨n, hn⟩ := (hT0.eventually (Iio_mem_nhds (pos_iff_ne_zero.2 ht))).exists
      have h1 : Continuous fun s ↦ (w n).1 (s - T n) := (w n).2.comp (continuous_id.sub continuous_const)
      refine h1.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hn] with s hs
      exact (hx s n (le_of_lt hs)).symm
  refine ⟨⟨x, hcont⟩, hx0, fun n ↦ Subtype.ext (funext fun s ↦ ?_), hbox⟩
  change x (s + T n) = _
  rw [hx _ n le_add_self, add_tsub_cancel_right]

/-- If the path does not hit `y` before the time `s`, the descent to `y` is that of the path shifted
by `s`. -/
private lemma descend_shift {y : EReal} {X : ContinuousPath EReal} {s : ℝ≥0} (hs : ∀ t < s, X.1 t ≠ y)
    (hf : firstHitTime y (X.shift s).1 ≠ ⊤) :
    firstHitTime y X.1 < ⊤ ∧ DescentChain.descend y X = DescentChain.descend y (X.shift s) := by
  have hle : (s : WithTop ℝ≥0) ≤ firstHitTime y X.1 := by
    by_contra! h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← ht] at h
    exact hs t (WithTop.coe_lt_coe.1 h) ((firstHitTime_eq_coe_iff X.2 y t).1 ht.symm).1
  have h := HitEvents.residual X y s hle
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hf
  rw [← ht, ← WithTop.coe_add] at h
  refine ⟨h ▸ WithTop.coe_lt_top _, ?_⟩
  rw [DescentChain.descend, DescentChain.descend, h, ← ht, WithTop.untopD_coe, WithTop.untopD_coe]
  refine Subtype.ext (funext fun u ↦ congrArg X.1 ?_)
  rw [add_assoc, add_comm t s]

/-- Along a sequence of interior points with limit an endpoint `e`, some point is strictly between
`y` and `e`, and `y` is not between it and `e`. -/
private lemma exists_beyond (hI : I.OrdConnected) (hne : (interior I).Nonempty) (he : e ∈ intervalEndpoints I) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ interior I) (hlim : Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 e)) {y : ℝ} (hy : y ∈ interior I) :
    ∃ n, (a n : EReal) ∈ Set.uIoo (y : EReal) e ∧ (y : EReal) ∉ Set.uIcc (a n : EReal) e := by
  obtain ⟨l, r, -, -, himg, -, hends⟩ := IntervalEnds.ends hI hne
  have hmem : ∀ z ∈ interior I, (z : EReal) ∈ Set.Ioo l r := fun z hz ↦ himg ▸ Set.mem_image_of_mem _ hz
  rw [hends] at he
  rcases he with rfl | he
  · obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds (hmem y hy).1)).exists
    refine ⟨n, ?_, ?_⟩
    · rw [Set.uIoo_of_ge (hmem y hy).1.le]
      exact ⟨(hmem _ (ha n)).1, hn⟩
    · rw [Set.uIcc_of_ge (hmem _ (ha n)).1.le]
      exact fun h ↦ h.2.not_gt hn
  · obtain rfl : e = r := he
    obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds (hmem y hy).2)).exists
    refine ⟨n, ?_, ?_⟩
    · rw [Set.uIoo_of_le (hmem y hy).2.le]
      exact ⟨hn, (hmem _ (ha n)).2⟩
    · rw [Set.uIcc_of_le (hmem _ (ha n)).2.le]
      exact fun h ↦ h.1.not_gt hn

/-- To stay in a closed set and to avoid `e` at all positive times is, for the paths that start at
`e` in this set, an almost sure property of an image law as soon as it is one before the map. -/
private lemma ae_map_avoid {Ω : Type*} {m : MeasurableSpace Ω} {R : Measure Ω} {F : Ω → ContinuousPath EReal} (hF : Measurable F) {D : Set EReal}
    (hD : IsClosed D) (heD : e ∈ D) (h : ∀ᵐ ω ∂R, (F ω).1 0 = e ∧ ∀ t, 0 < t → (F ω).1 t ∈ D ∧ (F ω).1 t ≠ e) :
    ∀ᵐ x ∂R.map F, x.1 0 = e ∧ ∀ t, 0 < t → x.1 t ∈ D ∧ x.1 t ≠ e := by
  have hev : ∀ t : ℝ≥0, Measurable fun x : ContinuousPath EReal ↦ x.1 t := fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hsh : ∀ s : ℝ≥0, Measurable fun x : ContinuousPath EReal ↦ firstHitTime e (x.shift s).1 := fun s ↦
    (HitEvents.hit e).measurable'.comp (TimeValues.shift.comp (measurable_const.prodMk measurable_id))
  have h1 : ∀ᵐ x ∂R.map F, x.1 0 = e :=
    (ae_map_iff hF.aemeasurable (hev 0 (measurableSet_singleton e))).2 (h.mono fun _ hω ↦ hω.1)
  have h2 : ∀ᵐ x ∂R.map F, ∀ k, x.1 (TopologicalSpace.denseSeq ℝ≥0 k) ∈ D := by
    refine ae_all_iff.2 fun k ↦ (ae_map_iff hF.aemeasurable (hev _ hD.measurableSet)).2 (h.mono fun ω hω ↦ ?_)
    rcases eq_or_ne (TopologicalSpace.denseSeq ℝ≥0 k) 0 with h0 | h0
    · change (F ω).1 _ ∈ D
      rw [h0, hω.1]
      exact heD
    · exact (hω.2 _ (pos_iff_ne_zero.2 h0)).1
  have h3 : ∀ᵐ x ∂R.map F, ∀ k : ℕ, firstHitTime e (x.shift (1 / ((k : ℝ≥0) + 1))).1 = ⊤ := by
    refine ae_all_iff.2 fun k ↦ (ae_map_iff hF.aemeasurable (hsh _ (measurableSet_singleton ⊤))).2 (h.mono fun ω hω ↦ ?_)
    by_contra hk
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hk
    have h4 := ((firstHitTime_eq_coe_iff ((F ω).shift _).2 e t).1 ht.symm).1
    exact (hω.2 (t + 1 / ((k : ℝ≥0) + 1)) (by positivity)).2 h4
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  refine ⟨hx1, fun t ht ↦ ⟨?_, fun hte ↦ ?_⟩⟩
  · exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on (p := fun t ↦ x.1 t ∈ D) t (hD.preimage x.2) hx2
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ≥0) ht
    have h4 : firstHitTime e (x.shift (1 / ((k : ℝ≥0) + 1))).1 ≤ ((t - 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) := by
      refine sInf_le ⟨_, ?_, rfl⟩
      change x.1 (t - 1 / ((k : ℝ≥0) + 1) + 1 / ((k : ℝ≥0) + 1)) = e
      rw [tsub_add_cancel_of_le hk.le, hte]
    rw [hx3 k] at h4
    exact WithTop.coe_ne_top (top_le_iff.1 h4)

/-- For an entrance boundary `e` of a regular diffusion there is a law on the continuous paths,
under which the path starts at `e`, is in the closure of the interval and different from `e` at all
positive times, and reaches almost surely every interior point `y`, with the law of the diffusion
started at `y` after the first hit of `y`. -/
theorem sew (hp : IsRegularDiffusion I P) (he : IsEntranceBoundary I P e) :
    ∃ μ : Measure (ContinuousPath EReal), IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.1 0 = e ∧ ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e) ∧
      ∀ y ∈ interior I, (∀ᵐ w ∂μ, firstHitTime (y : EReal) w.1 < ⊤) ∧
        μ.map (fun w ↦ w.shift ((firstHitTime (y : EReal) w.1).untopD 0)) = P (y : EReal) := by
  classical
  have := hp.isMarkovKernel
  obtain ⟨a, R, ha, hlim, hR, hmarg, hchain⟩ := DescentChain.chain hp he
  have hev : ∀ n, Measurable fun w : ℕ → ContinuousPath EReal ↦ w n := fun n ↦ measurable_pi_apply n
  -- the tail sums of the durations
  let f : ℕ → (ℕ → ContinuousPath EReal) → ℝ≥0∞ := fun n w ↦ timeToENNReal (firstHitTime (a n : EReal) (w (n + 1)).1)
  let T : ℕ → (ℕ → ContinuousPath EReal) → ℝ≥0 := fun n w ↦ (∑' k, f (k + n) w).toNNReal
  have hf : ∀ n, Measurable (f n) := fun n ↦ (DescentChain.measurable_hit _).comp (hev (n + 1))
  have hTm : ∀ n, Measurable (T n) := fun n ↦ (Measurable.tsum fun k ↦ hf (k + n)).ennreal_toNNReal
  -- almost surely the pieces can be concatenated
  have hpiece : ∀ᵐ w ∂R, ∀ n, (w n).1 0 = (a n : EReal) ∧ ∀ t, (w n).1 t ∈ closure ((↑) '' I : Set EReal) ∧ (w n).1 t ≠ e := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hna : ∀ᵐ v ∂P (a n : EReal), ¬ firstHitTime e v.1 < ⊤ := by
      refine measure_eq_zero_iff_ae_notMem.1 ?_
      by_contra h
      exact he.not_isAccessiblePoint ⟨a n, (ha n).1, h⟩
    have h : ∀ᵐ v ∂P (a n : EReal), v.1 0 = (a n : EReal) ∧ ∀ t, v.1 t ∈ closure ((↑) '' I : Set EReal) ∧ v.1 t ≠ e := by
      filter_upwards [hp.ae_eval_zero (a n : EReal), hp.ae_mem_closure (a n) (interior_subset (ha n).1), hna] with v h1 h2 h3
      refine ⟨h1, fun t ↦ ⟨h2 t, fun h4 ↦ h3 ?_⟩⟩
      exact lt_of_le_of_lt (sInf_le ⟨t, h4, rfl⟩) (WithTop.coe_lt_top t)
    rw [← hmarg n] at h
    exact ae_of_ae_map (hev n).aemeasurable h
  have hgood : ∀ᵐ w ∂R, ∃ X : ContinuousPath EReal, X.1 0 = e ∧ (∀ n, X.shift (T n w) = w n) ∧
      (∀ n t, t < T n w → X.1 t ∈ Set.uIcc (a n : EReal) e) ∧ (∀ n, (w n).1 0 = (a n : EReal)) ∧ Tendsto (fun n ↦ T n w) atTop (𝓝 0) ∧
      ∀ t, 0 < t → X.1 t ∈ closure ((↑) '' I : Set EReal) ∧ X.1 t ≠ e := by
    filter_upwards [hpiece, hchain] with w h1 h2
    obtain ⟨h2, h3⟩ := h2
    choose d hd using fun n ↦ WithTop.ne_top_iff_exists.1 (h2 n).1
    have hfd : ∀ n, f n w = d n := fun n ↦ by
      change timeToENNReal _ = _
      rw [← hd n]
      rfl
    have htail : ∀ n, ∑' k, f (k + n) w ≠ ∞ := fun n ↦
      ne_top_of_le_ne_top h3.ne (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) fun k ↦ f k w)
    have hT0 : Tendsto (fun n ↦ T n w) atTop (𝓝 0) :=
      (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_sum_nat_add (fun k ↦ f k w) h3.ne)
    have hT : ∀ n, T n w = d n + T (n + 1) w := by
      intro n
      have h4 : ∑' k, f (k + n) w = d n + ∑' k, f (k + (n + 1)) w := by
        rw [tsum_eq_zero_add' ENNReal.summable, zero_add, hfd]
        simp only [add_assoc, add_comm 1 n]
      change (∑' k, f (k + n) w).toNNReal = _
      rw [h4, ENNReal.toNNReal_add ENNReal.coe_ne_top (htail (n + 1)), ENNReal.toNNReal_coe]
    obtain ⟨X, hX0, hX, hXb⟩ := glue (a := fun n ↦ (a n : EReal)) (w := w) (d := d) (T := fun n ↦ T n w) (fun n ↦ (ha n).2) hlim
      (fun n ↦ (h1 n).1) (fun n t ↦ ((h1 n).2 t).2) (fun n ↦ (hd n).symm)
      (fun n ↦ by have h4 := (h2 n).2; rwa [← hd n, WithTop.untopD_coe] at h4) hT hT0
    refine ⟨X, hX0, hX, hXb, fun n ↦ (h1 n).1, hT0, fun t ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hT0.eventually (Iio_mem_nhds ht)).exists
    have h5 : X.1 t = (w n).1 (t - T n w) := by
      rw [← hX n]
      change _ = X.1 (t - T n w + T n w)
      rw [tsub_add_cancel_of_le (le_of_lt hn)]
    rw [h5]
    exact (h1 n).2 _
  -- the path map, on a measurable set of full measure
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hG : ∀ w, w ∉ N → _ := fun w hw ↦ not_not.1 fun h ↦ hw (hsubN h)
  let F : (ℕ → ContinuousPath EReal) → ContinuousPath EReal := fun w ↦
    if h : w ∈ N then ⟨fun _ ↦ e, continuous_const⟩ else (hG w h).choose
  have hFs : ∀ w (h : w ∉ N), F w = (hG w h).choose := fun w h ↦ dite_eq_right h
  have hF : Measurable F := by
    suffices h : ∀ t, Measurable fun w ↦ (F w).1 t from
      Measurable.subtype_mk (f := fun w ↦ (F w).1) (h := fun w ↦ (F w).2) (measurable_pi_iff.2 h)
    intro t
    have hg : ∀ n, Measurable fun w : ℕ → ContinuousPath EReal ↦ if w ∈ N then e else (w n).1 (t - T n w) := fun n ↦
      Measurable.ite hNm measurable_const (TimeValues.joint.comp ((measurable_const.sub (hTm n)).prodMk (hev n)))
    refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun w ↦ ?_)
    by_cases h : w ∈ N
    · have h1 : (F w).1 t = e := by rw [show F w = _ from dite_eq_left h]
      simp only [ite_eq_left h]
      rw [h1]
      exact tendsto_const_nhds
    · simp only [ite_eq_right h]
      obtain ⟨h0, h1, -, h3, h4, -⟩ := (hG w h).choose_spec
      rw [← hFs w h] at h0 h1
      rcases eq_or_ne t 0 with rfl | ht
      · rw [h0]
        simpa only [zero_tsub, h3] using hlim
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h4.eventually (Iio_mem_nhds (pos_iff_ne_zero.2 ht))] with n hn
        rw [← h1 n]
        change _ = (F w).1 (t - T n w + T n w)
        rw [tsub_add_cancel_of_le (le_of_lt hn)]
  have hNae : ∀ᵐ w ∂R, w ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨R.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hR, ?_, fun y hy ↦ ?_⟩
  · refine ae_map_avoid hF isClosed_closure he.mem_intervalEndpoints.1 ?_
    filter_upwards [hNae] with w h
    obtain ⟨h0, -, -, -, -, h5⟩ := (hG w h).choose_spec
    rw [← hFs w h] at h0 h5
    exact ⟨h0, h5⟩
  · obtain ⟨n, hn1, hn2⟩ := exists_beyond hp.ordConnected hp.nonempty_interior he.mem_intervalEndpoints (fun n ↦ (ha n).1) hlim hy
    have hfin : ∀ᵐ v ∂P (a n : EReal), firstHitTime (y : EReal) v.1 ≠ ⊤ :=
      ((ae_firstHitTime_lt_top_of_isEntranceBoundary hp he hy).1 (a n) (ha n).1 hn1).mono fun _ h ↦ h.ne
    have hkey : ∀ᵐ w ∂R, firstHitTime (y : EReal) (F w).1 < ⊤ ∧
        DescentChain.descend (y : EReal) (F w) = DescentChain.descend (y : EReal) (w n) := by
      have hfin' : ∀ᵐ w ∂R, firstHitTime (y : EReal) (w n).1 ≠ ⊤ := by
        rw [← hmarg n] at hfin
        exact ae_of_ae_map (hev n).aemeasurable hfin
      filter_upwards [hNae, hfin'] with w h h'
      obtain ⟨-, h1, h2, -⟩ := (hG w h).choose_spec
      rw [← hFs w h] at h1 h2
      have h3 := descend_shift (y := (y : EReal)) (X := F w) (s := T n w) (fun t ht hty ↦ hn2 (hty ▸ h2 n t ht))
        (by rw [h1 n]; exact h')
      rwa [h1 n] at h3
    constructor
    · exact (ae_map_iff hF.aemeasurable ((HitEvents.hit (y : EReal)).measurable' measurableSet_Iio)).2 (hkey.mono fun _ h ↦ h.1)
    · have h1 : (R.map F).map (DescentChain.descend (y : EReal)) = R.map fun w ↦ DescentChain.descend (y : EReal) (w n) :=
        (Measure.map_map (DescentChain.measurable_descend _) hF).trans (Measure.map_congr (hkey.mono fun _ h ↦ h.2))
      have h2 : (R.map fun w ↦ w n).map (DescentChain.descend (y : EReal)) = R.map fun w ↦ DescentChain.descend (y : EReal) (w n) :=
        Measure.map_map (DescentChain.measurable_descend _) (hev n)
      rw [hmarg n, DescentChain.map_descend hp.toIsDiffusion hfin] at h2
      exact h1.trans h2.symm

end DescentPath

end Kallenberg.Internal.OneDimensionalDiffusions
