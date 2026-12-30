/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.PathFunctionalMeasurability

/-! # Auxiliary results: continuity of the last opposite time

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

private noncomputable def plainLastOppositeTime (x : CadlagMap I ℝ) : ℝ :=
  sSup ((↑) '' {t : I | x t * x 1 ≤ 0} : Set ℝ)

private lemma plainLastOppositeTime_le (x : CadlagMap I ℝ) :
    plainLastOppositeTime x ≤ x.lastOppositeTime := by
  refine Real.sSup_le ?_ (sSup_image_unitInterval_nonneg _)
  rintro _ ⟨t, ht, rfl⟩
  exact le_csSup (bddAbove_image_unitInterval _) ⟨t, Or.inl ht, rfl⟩

private lemma lowerSemicontinuous_min_leftLim (x : CadlagMap I ℝ) :
    LowerSemicontinuous fun t ↦ min (x t) (Function.leftLim x t) := by
  intro t b hb
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have h := eventually_mem_of_isOpen x (t := t) (U := Set.Ioi c) isOpen_Ioi
    (hc.trans_le (min_le_left _ _)) (hc.trans_le (min_le_right _ _))
  filter_upwards [h.eventually_nhds] with s hs
  refine hbc.trans_le (le_min hs.self_of_nhds.le ?_)
  rcases eq_or_neBot (𝓝[<] s) with h' | h'
  · rw [leftLim_eq_of_eq_bot _ h']
    exact hs.self_of_nhds.le
  · refine ge_of_tendsto (x.isCadlag.tendsto_nhdsLT_leftLim s) ?_
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with u hu using hu.le

private lemma isClosed_oppositeTimes_of_pos {x : CadlagMap I ℝ} (hx1 : 0 < x 1) :
    IsClosed {t : I | x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0} := by
  have h := (lowerSemicontinuous_min_leftLim x).isClosed_preimage 0
  convert h using 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
  constructor
  · rintro (ht | ht)
    · exact (min_le_left _ _).trans (nonpos_of_mul_nonpos_left ht hx1)
    · exact (min_le_right _ _).trans (nonpos_of_mul_nonpos_left ht hx1)
  · intro ht
    rcases min_le_iff.1 ht with h | h
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg h hx1.le)
    · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg h hx1.le)

private lemma exists_lt_near {f : I → ℝ} {t : I} (hf : ¬ IsLocalMin f t)
    {ε : ℝ} (hε : 0 < ε) : ∃ s, f s < f t ∧ dist s t < ε := by
  have hfreq : ∃ᶠ s in 𝓝 t, f s < f t := by
    simpa only [not_le] using (Filter.not_eventually.1 hf)
  obtain ⟨s, hs, hdist⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds t hε)).exists
  exact ⟨s, hs, Metric.mem_ball.1 hdist⟩

private lemma exists_gt_near {f : I → ℝ} {t : I} (hf : ¬ IsLocalMax f t)
    {ε : ℝ} (hε : 0 < ε) : ∃ s, f t < f s ∧ dist s t < ε := by
  have hfreq : ∃ᶠ s in 𝓝 t, f t < f s := by
    simpa only [not_le] using (Filter.not_eventually.1 hf)
  obtain ⟨s, hs, hdist⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds t hε)).exists
  exact ⟨s, hs, Metric.mem_ball.1 hdist⟩

private lemma exists_negative_near {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0)
    (hx1 : 0 < x 1) {t : I} (ht0 : 0 < t)
    (ht : x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, dist s t < ε ∧ x s < 0 := by
  rcases ht with hxt | hll
  · have hxt : x t ≤ 0 := nonpos_of_mul_nonpos_left hxt hx1
    rcases eq_or_lt_of_le hxt with hxz | hxneg
    · have hnmin : ¬ IsLocalMin x t := fun hmin ↦ hx t ht0 (Or.inl hmin) hxz
      obtain ⟨s, hs, hdist⟩ := exists_lt_near hnmin hε
      rw [hxz] at hs
      exact ⟨s, hdist, hs⟩
    · exact ⟨t, by simpa using hε, hxneg⟩
  · have hll : Function.leftLim x t ≤ 0 := nonpos_of_mul_nonpos_left hll hx1
    rcases eq_or_lt_of_le hll with hllz | hllneg
    · have hnmin : ¬ IsLocalMin (Function.leftLim x) t := fun hmin ↦ hx' t ht0 (Or.inl hmin) hllz
      have hr : 0 < min (ε / 2) (t : ℝ) := lt_min (half_pos hε) ht0
      obtain ⟨s, hs, hdist⟩ := exists_lt_near hnmin hr
      rw [hllz] at hs
      have hdistε : dist s t < ε / 2 := hdist.trans_le (min_le_left _ _)
      have hdistt : dist s t < (t : ℝ) := hdist.trans_le (min_le_right _ _)
      have habs : |(s : ℝ) - (t : ℝ)| < (t : ℝ) := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hdistt
      have hs0 : 0 < s := by
        have hlo := (abs_lt.1 habs).1
        show (0 : ℝ) < s
        linarith
      let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
      have h1 : ∀ᶠ u in 𝓝[<] s, x u < 0 :=
        (x.isCadlag.tendsto_nhdsLT_leftLim s).eventually (isOpen_Iio.mem_nhds hs)
      have h2 : ∀ᶠ u in 𝓝[<] s, u ∈ Metric.ball s (ε / 2) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds s (half_pos hε))
      obtain ⟨u, hu, hud⟩ := (h1.and h2).exists
      refine ⟨u, ?_, hu⟩
      calc
        dist u t ≤ dist u s + dist s t := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.1 hud) hdistε
        _ = ε := by ring
    · let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      have h1 : ∀ᶠ s in 𝓝[<] t, x s < 0 :=
        (x.isCadlag.tendsto_nhdsLT_leftLim t).eventually (isOpen_Iio.mem_nhds hllneg)
      have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Metric.ball t ε :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)
      obtain ⟨s, hs, hdist⟩ := (h1.and h2).exists
      exact ⟨s, Metric.mem_ball.1 hdist, hs⟩

private lemma lastOppositeTime_le_add_of_pos (x : CadlagMap I ℝ) (hx1 : 0 < x 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y : CadlagMap I ℝ,
      (∀ t, dist (y t) (x t) < δ) → y.lastOppositeTime ≤ x.lastOppositeTime + ε := by
  by_cases hbig : 1 ≤ x.lastOppositeTime + ε
  · refine ⟨1, zero_lt_one, fun y _ ↦ (sSup_image_unitInterval_le_one _).trans hbig⟩
  have hlt : x.lastOppositeTime + ε < 1 := lt_of_not_ge hbig
  have hT0 : 0 ≤ x.lastOppositeTime := sSup_image_unitInterval_nonneg _
  have ha0 : 0 ≤ x.lastOppositeTime + ε / 2 := by positivity
  have ha1 : x.lastOppositeTime + ε / 2 ≤ 1 := by linarith
  have hb0 : 0 ≤ x.lastOppositeTime + ε := by positivity
  have hb1 : x.lastOppositeTime + ε ≤ 1 := hlt.le
  let a : I := ⟨x.lastOppositeTime + ε / 2, ha0, ha1⟩
  let b : I := ⟨x.lastOppositeTime + ε, hb0, hb1⟩
  have hab : a < b := by
    show x.lastOppositeTime + ε / 2 < x.lastOppositeTime + ε
    linarith
  have hpos (t : I) (ht : a ≤ t) : 0 < min (x t) (Function.leftLim x t) := by
    have hTt : x.lastOppositeTime < (t : ℝ) := by
      change x.lastOppositeTime + ε / 2 ≤ (t : ℝ) at ht
      linarith
    have hnot : ¬ (x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0) := by
      intro hmem
      exact (not_le.2 hTt) (le_csSup (bddAbove_image_unitInterval _) ⟨t, hmem, rfl⟩)
    push Not at hnot
    exact lt_min (pos_of_mul_pos_left hnot.1 hx1.le) (pos_of_mul_pos_left hnot.2 hx1.le)
  obtain ⟨u, hu, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (f := fun t : I ↦ min (x t) (Function.leftLim x t)) Set.nonempty_Ici isClosed_Ici.isCompact
    ((lowerSemicontinuous_min_leftLim x).lowerSemicontinuousOn _)
  let c : ℝ := min (x u) (Function.leftLim x u)
  have hc : 0 < c := hpos u hu
  have hxc (s : I) (hs : a ≤ s) : c ≤ x s := (hmin hs).trans (min_le_left _ _)
  let δ : ℝ := min (x 1) c / 2
  have hδ : 0 < δ := half_pos (lt_min hx1 hc)
  have hδx1 : δ < x 1 := by
    dsimp only [δ]
    linarith [min_le_left (x 1) c, half_lt_self hx1]
  have hδc : δ < c := by
    dsimp only [δ]
    linarith [min_le_right (x 1) c, half_lt_self hc]
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdist (t : I) : |y t - x t| < δ := by simpa only [Real.dist_eq] using hy t
  have hy1 : 0 < y 1 := by
    have hlo := (abs_lt.1 (hdist 1)).1
    linarith
  have hyval {s : I} (hs : a ≤ s) : c - δ < y s := by
    have hlo := (abs_lt.1 (hdist s)).1
    have hbound := hxc s hs
    linarith
  have hypos {s : I} (hs : a ≤ s) : 0 < y s := by
    have h := hyval hs
    have hcd : 0 < c - δ := sub_pos.2 hδc
    linarith
  have hyll {t : I} (ht : b ≤ t) : 0 < Function.leftLim y t := by
    have hcd : 0 < c - δ := sub_pos.2 hδc
    have hat : a < t := hab.trans_le ht
    have hev : ∀ᶠ s in 𝓝[<] t, a < s :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hat)
    have hle : c - δ ≤ Function.leftLim y t := by
      rcases eq_or_neBot (𝓝[<] t) with h' | h'
      · rw [leftLim_eq_of_eq_bot _ h']
        exact (hyval (hab.le.trans ht)).le
      · refine ge_of_tendsto (y.isCadlag.tendsto_nhdsLT_leftLim t) ?_
        filter_upwards [hev] with s hs using (hyval hs.le).le
    exact hcd.trans_le hle
  have hno (t : I) (ht : b ≤ t) :
      ¬ (y t * y 1 ≤ 0 ∨ Function.leftLim y t * y 1 ≤ 0) := by
    push Not
    exact ⟨mul_pos (hypos (hab.le.trans ht)) hy1, mul_pos (hyll ht) hy1⟩
  refine Real.sSup_le ?_ b.2.1
  rintro _ ⟨t, ht, rfl⟩
  by_contra! hbt
  exact hno t hbt.le ht

private lemma lastOppositeTime_mem_of_pos (x : CadlagMap I ℝ) (hx1 : 0 < x 1)
    (hT : 0 < x.lastOppositeTime) :
    ∃ t : I, (x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0) ∧
      (t : ℝ) = x.lastOppositeTime := by
  change 0 < sSup ((↑) '' {t : I | x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0} : Set ℝ) at hT
  have hne : ((↑) '' {t : I | x t * x 1 ≤ 0 ∨ Function.leftLim x t * x 1 ≤ 0} : Set ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hT
    exact lt_irrefl 0 hT
  obtain ⟨t, ht, hval⟩ := ((isClosed_oppositeTimes_of_pos hx1).isCompact.image
    continuous_subtype_val).sSup_mem hne
  exact ⟨t, ht, hval⟩

private lemma sub_lastOppositeTime_le_plain_of_pos {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0)
    (hx1 : 0 < x 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y : CadlagMap I ℝ,
      (∀ t, dist (y t) (x t) < δ) → x.lastOppositeTime - ε ≤ plainLastOppositeTime y := by
  by_cases hεT : ε ≤ x.lastOppositeTime
  · have hT : 0 < x.lastOppositeTime := hε.trans_le hεT
    obtain ⟨t, ht, hval⟩ := lastOppositeTime_mem_of_pos x hx1 hT
    have ht0 : 0 < t := by
      show (0 : ℝ) < t
      rw [hval]
      exact hT
    obtain ⟨s, hdist, hsneg⟩ := exists_negative_near hx hx' hx1 ht0 ht hε
    let δ : ℝ := min (x 1) (-x s) / 2
    have hδ : 0 < δ := half_pos (lt_min hx1 (neg_pos.2 hsneg))
    have hδx1 : δ < x 1 := by
      dsimp only [δ]
      linarith [min_le_left (x 1) (-x s), half_lt_self hx1]
    have hδneg : δ < -x s := by
      dsimp only [δ]
      linarith [min_le_right (x 1) (-x s), half_lt_self (neg_pos.2 hsneg)]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hdist1 : |y 1 - x 1| < δ := by simpa only [Real.dist_eq] using hy 1
    have hy1 : 0 < y 1 := by
      have hlo := (abs_lt.1 hdist1).1
      linarith
    have hdists : |y s - x s| < δ := by simpa only [Real.dist_eq] using hy s
    have hys : y s < 0 := by
      have hhi := (abs_lt.1 hdists).2
      linarith
    have hle : (s : ℝ) ≤ plainLastOppositeTime y :=
      le_csSup (bddAbove_image_unitInterval _) ⟨s, mul_nonpos_of_nonpos_of_nonneg hys.le hy1.le, rfl⟩
    have habs : |(s : ℝ) - (t : ℝ)| < ε := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hdist
    have hlo := (abs_lt.1 habs).1
    rw [hval] at hlo
    linarith
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hnon := sSup_image_unitInterval_nonneg {t : I | y t * y 1 ≤ 0}
    have hTε : x.lastOppositeTime < ε := lt_of_not_ge hεT
    exact (sub_nonpos.2 hTε.le).trans hnon

private lemma continuousAt_pair_of_estimates {x : CadlagMap I ℝ}
    (heq : plainLastOppositeTime x = x.lastOppositeTime)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ y : CadlagMap I ℝ,
      (∀ t, dist (y t) (x t) < δ) → y.lastOppositeTime ≤ x.lastOppositeTime + ε)
    (hl : ∀ ε > 0, ∃ δ > 0, ∀ y : CadlagMap I ℝ,
      (∀ t, dist (y t) (x t) < δ) → x.lastOppositeTime - ε ≤ plainLastOppositeTime y) :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
      @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ plainLastOppositeTime x := by
  constructor
  · rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    obtain ⟨δu, hδu, hu'⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨δl, hδl, hl'⟩ := hl (ε / 2) (half_pos hε)
    refine ⟨min δu δl, lt_min hδu hδl, fun y hy ↦ ?_⟩
    have huy := hu' y fun t ↦ (hy t).trans_le (min_le_left _ _)
    have hly := hl' y fun t ↦ (hy t).trans_le (min_le_right _ _)
    have hcomp := plainLastOppositeTime_le y
    rw [abs_lt]
    constructor <;> linarith
  · rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    obtain ⟨δu, hδu, hu'⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨δl, hδl, hl'⟩ := hl (ε / 2) (half_pos hε)
    refine ⟨min δu δl, lt_min hδu hδl, fun y hy ↦ ?_⟩
    have huy := hu' y fun t ↦ (hy t).trans_le (min_le_left _ _)
    have hly := hl' y fun t ↦ (hy t).trans_le (min_le_right _ _)
    have hcomp := plainLastOppositeTime_le y
    rw [heq, abs_lt]
    constructor <;> linarith

private lemma continuousAt_pair_of_pos {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0)
    (hx1 : 0 < x 1) :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
      @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ plainLastOppositeTime x := by
  apply continuousAt_pair_of_estimates
  · refine le_antisymm (plainLastOppositeTime_le x) ?_
    refine le_of_forall_sub_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := sub_lastOppositeTime_le_plain_of_pos hx hx' hx1 hε
    exact h x fun t ↦ by simp [hδ]
  · exact fun _ hε ↦ lastOppositeTime_le_add_of_pos x hx1 hε
  · exact fun _ hε ↦ sub_lastOppositeTime_le_plain_of_pos hx hx' hx1 hε

private lemma lastOppositeTime_eq_one_of_terminal_zero {x : CadlagMap I ℝ} (hx1 : x 1 = 0) :
    x.lastOppositeTime = 1 := by
  apply le_antisymm (sSup_image_unitInterval_le_one _)
  exact le_csSup (bddAbove_image_unitInterval _) ⟨1, Or.inl (by simp [hx1]), rfl⟩

private lemma plainLastOppositeTime_eq_one_of_terminal_zero {x : CadlagMap I ℝ} (hx1 : x 1 = 0) :
    plainLastOppositeTime x = 1 := by
  apply le_antisymm (sSup_image_unitInterval_le_one _)
  exact le_csSup (bddAbove_image_unitInterval _) ⟨1, by simp [hx1], rfl⟩

private lemma one_sub_le_plain_of_terminal_zero {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0) (hx1 : x 1 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y : CadlagMap I ℝ,
      (∀ t, dist (y t) (x t) < δ) → 1 - ε ≤ plainLastOppositeTime y := by
  have hne : ¬ IsLocalExtr x 1 := fun h ↦ hx 1 (by simp) h hx1
  obtain ⟨sneg, hsneg, hdistneg⟩ := exists_lt_near (fun h ↦ hne (Or.inl h)) hε
  obtain ⟨spos, hspos, hdistpos⟩ := exists_gt_near (fun h ↦ hne (Or.inr h)) hε
  rw [hx1] at hsneg hspos
  let δ : ℝ := min (x spos) (-x sneg) / 2
  have hδ : 0 < δ := half_pos (lt_min hspos (neg_pos.2 hsneg))
  have hδpos : δ < x spos := by
    dsimp only [δ]
    linarith [min_le_left (x spos) (-x sneg), half_lt_self hspos]
  have hδneg : δ < -x sneg := by
    dsimp only [δ]
    linarith [min_le_right (x spos) (-x sneg), half_lt_self (neg_pos.2 hsneg)]
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdist1 (s : I) : |y s - x s| < δ := by simpa only [Real.dist_eq] using hy s
  have hypos : 0 < y spos := by
    have hlo := (abs_lt.1 (hdist1 spos)).1
    linarith
  have hyneg : y sneg < 0 := by
    have hhi := (abs_lt.1 (hdist1 sneg)).2
    linarith
  have htime_neg : 1 - ε < (sneg : ℝ) := by
    have habs : |(sneg : ℝ) - 1| < ε := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdistneg
    have hlo := (abs_lt.1 habs).1
    linarith
  have htime_pos : 1 - ε < (spos : ℝ) := by
    have habs : |(spos : ℝ) - 1| < ε := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdistpos
    have hlo := (abs_lt.1 habs).1
    linarith
  by_cases hy1 : 0 ≤ y 1
  · have hle : (sneg : ℝ) ≤ plainLastOppositeTime y :=
      le_csSup (bddAbove_image_unitInterval _) ⟨sneg, mul_nonpos_of_nonpos_of_nonneg hyneg.le hy1, rfl⟩
    linarith
  · have hle : (spos : ℝ) ≤ plainLastOppositeTime y :=
      le_csSup (bddAbove_image_unitInterval _) ⟨spos,
        mul_nonpos_of_nonneg_of_nonpos hypos.le (le_of_not_ge hy1), rfl⟩
    linarith

private lemma continuousAt_pair_of_terminal_zero {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0) (hx1 : x 1 = 0) :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
      @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ plainLastOppositeTime x := by
  have hlast := lastOppositeTime_eq_one_of_terminal_zero hx1
  have hplain := plainLastOppositeTime_eq_one_of_terminal_zero hx1
  apply continuousAt_pair_of_estimates
  · rw [hlast, hplain]
  · intro ε hε
    refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [hlast]
    exact (sSup_image_unitInterval_le_one _).trans (by linarith)
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := one_sub_le_plain_of_terminal_zero hx hx1 hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [hlast]
    exact h y hy

private def negPath (x : CadlagMap I ℝ) : CadlagMap I ℝ :=
  ⟨fun t ↦ -x t, by simpa only [Function.comp_def] using x.isCadlag.continuous_comp continuous_neg⟩

private lemma negPath_apply (x : CadlagMap I ℝ) (t : I) : negPath x t = -x t := rfl

private lemma leftLim_negPath (x : CadlagMap I ℝ) (t : I) :
    Function.leftLim (negPath x) t = -Function.leftLim x t := by
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
    rfl
  · have h2 : Tendsto (fun s ↦ -x s) (𝓝[<] t) (𝓝 (-Function.leftLim x t)) :=
      (continuous_neg.tendsto _).comp (x.isCadlag.tendsto_nhdsLT_leftLim t)
    exact tendsto_nhds_unique ((negPath x).isCadlag.tendsto_nhdsLT_leftLim t) (by
      change Tendsto (fun s ↦ -x s) (𝓝[<] t) (𝓝 (-Function.leftLim x t))
      exact h2)

private lemma lastOppositeTime_negPath (x : CadlagMap I ℝ) :
    (negPath x).lastOppositeTime = x.lastOppositeTime := by
  simp only [CadlagMap.lastOppositeTime, negPath_apply, leftLim_negPath, neg_mul_neg]

private lemma plainLastOppositeTime_negPath (x : CadlagMap I ℝ) :
    plainLastOppositeTime (negPath x) = plainLastOppositeTime x := by
  simp only [plainLastOppositeTime, negPath_apply, neg_mul_neg]

private lemma negPath_regular {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0) :
    (∀ t : I, 0 < t → IsLocalExtr (negPath x) t → negPath x t ≠ 0) ∧
      (∀ t : I, 0 < t → IsLocalExtr (Function.leftLim (negPath x)) t →
        Function.leftLim (negPath x) t ≠ 0) := by
  constructor
  · intro t ht hext
    have hext' : IsLocalExtr x t := by simpa only [negPath_apply, neg_neg] using hext.neg
    simpa only [negPath_apply, neg_ne_zero] using hx t ht hext'
  · intro t ht hext
    have hext' : IsLocalExtr (Function.leftLim x) t := by
      simpa only [leftLim_negPath, neg_neg] using hext.neg
    simpa only [leftLim_negPath, neg_ne_zero] using hx' t ht hext'

private lemma continuousAt_pair_of_neg {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0)
    (hx1 : x 1 < 0) :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
      @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ plainLastOppositeTime x := by
  obtain ⟨hnx, hnx'⟩ := negPath_regular hx hx'
  have hx1' : 0 < negPath x 1 := by simpa only [negPath_apply, neg_pos] using hx1
  have h := continuousAt_pair_of_pos hnx hnx' hx1'
  constructor
  · rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := (continuousAt_locallyUniformTopology_iff.1 h.1) ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hz := hδc (negPath y) fun t ↦ by simpa only [negPath_apply, dist_neg_neg] using hy t
    simpa only [lastOppositeTime_negPath] using hz
  · rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := (continuousAt_locallyUniformTopology_iff.1 h.2) ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hz := hδc (negPath y) fun t ↦ by simpa only [negPath_apply, dist_neg_neg] using hy t
    simpa only [plainLastOppositeTime_negPath] using hz

/-- [kallenberg2021], Lemma 22.12: continuity of the last opposite time. -/
theorem continuousAt_lastOppositeTime {x : CadlagMap I ℝ}
    (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0) :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
      @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _
        (fun y : CadlagMap I ℝ ↦ sSup ((↑) '' {t : I | y t * y 1 ≤ 0} : Set ℝ)) x := by
  change (@ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime x ∧
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ plainLastOppositeTime x)
  rcases lt_trichotomy (x 1) 0 with hx1 | hx1 | hx1
  · exact continuousAt_pair_of_neg hx hx' hx1
  · exact continuousAt_pair_of_terminal_zero hx hx1
  · exact continuousAt_pair_of_pos hx hx' hx1

end Kallenberg.Internal.FunctionalConvergence
