/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.SmallSetHittingProbability
public import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
public import Kallenberg.Internal.PointProcesses.Laws

/-! # Auxiliary results: Convergence of conditional means to the Palm mean

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

private noncomputable def shiftOsc {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ) (ε : ℝ)
    (z : Measure (EuclideanSpace ℝ (Fin d)) × T) : ℝ :=
  ⨆ n : ℕ, if ‖TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n‖ < ε then
    |f (Measure.vaddPair (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n) z) - f z| else 0

private lemma measurable_shiftOsc {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) (ε : ℝ) :
    Measurable (shiftOsc f ε) := by
  unfold shiftOsc
  refine Measurable.iSup fun n => ?_
  by_cases hn : ‖TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n‖ < ε
  · simp only [hn, ite_true]
    simpa only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using
      ((hf.comp (measurable_vaddPair_const _)).sub hf).norm
  · simp only [hn, ite_false]
    exact measurable_const

private lemma abs_sub_le_two_mul {Z : Type*} {f : Z → ℝ} {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) (z w : Z) : |f z - f w| ≤ 2 * C :=
  (abs_sub _ _).trans ((add_le_add (hfC z) (hfC w)).trans_eq (two_mul C).symm)

private lemma shiftOsc_nonneg {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ) {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (ε : ℝ) (z : Measure (EuclideanSpace ℝ (Fin d)) × T) : 0 ≤ shiftOsc f ε z := by
  let a : ℕ → ℝ := fun n => if ‖TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n‖ < ε then
    |f (Measure.vaddPair (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n) z) - f z| else 0
  have ha (n : ℕ) : 0 ≤ a n := by
    simp only [a]
    split <;> positivity
  have hb : BddAbove (Set.range a) := by
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [a]
    split
    · exact abs_sub_le_two_mul hfC _ _
    · exact mul_nonneg (by norm_num) ((abs_nonneg (f z)).trans (hfC z))
  change 0 ≤ ⨆ n, a n
  exact (ha 0).trans (le_ciSup hb 0)

private lemma shiftOsc_le {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ) {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (ε : ℝ) (z : Measure (EuclideanSpace ℝ (Fin d)) × T) : shiftOsc f ε z ≤ 2 * C := by
  unfold shiftOsc
  refine ciSup_le fun n => ?_
  split
  · exact abs_sub_le_two_mul hfC _ _
  · exact mul_nonneg (by norm_num) ((abs_nonneg (f z)).trans (hfC z))

private lemma continuous_shift {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    {z : Measure (EuclideanSpace ℝ (Fin d)) × T} (hz : z.1.IsBoundedlyFinite) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hzy : (Measure.vaddPair y z).1.IsBoundedlyFinite := by
    exact isBoundedlyFinite_map_add_left hz y
  have hlim := hfcont (Measure.vaddPair y z) hzy
  have hlim' : Tendsto (fun u : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair (u + y) z))
      (𝓝 0) (𝓝 (f (Measure.vaddPair y z))) := by
    simpa only [vaddPair_add] using hlim
  have hsub : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) => x - y) y :=
    continuousAt_id.sub continuousAt_const
  have hg : ContinuousAt (fun u : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair (u + y) z)) 0 := by
    rw [ContinuousAt]
    simpa only [zero_add] using hlim'
  have hcomp := hg.comp_of_eq hsub (sub_self y)
  simpa only [Function.comp_def, sub_add_cancel] using hcomp

private lemma abs_sub_shift_le_shiftOsc {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    {z : Measure (EuclideanSpace ℝ (Fin d)) × T} (hz : z.1.IsBoundedlyFinite)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 ε) :
    |f (Measure.vaddPair x z) - f z| ≤ shiftOsc f ε z := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : E → ℝ := fun y => |f (Measure.vaddPair y z) - f z|
  have ha_cont : Continuous a := (continuous_shift hfcont hz).sub continuous_const |>.norm
  have hd : ∀ n : ℕ, ∃ k : ℕ, dist x (TopologicalSpace.denseSeq E k) < 1 / (n + 1 : ℝ) := by
    intro n
    exact Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x _
      (one_div_pos.mpr (by positivity))
  choose u hu using hd
  have hu_lim : Tendsto (fun n => TopologicalSpace.denseSeq E (u n)) atTop (𝓝 x) := by
    apply Metric.tendsto_atTop.2
    intro δ hδ
    have hev' : ∀ᶠ n in atTop, dist (TopologicalSpace.denseSeq E (u n)) x < δ := by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (isOpen_Iio.mem_nhds hδ)] with n hn
      exact (dist_comm _ _).trans_lt ((hu n).trans hn)
    exact eventually_atTop.1 hev'
  have ha_lim : Tendsto (fun n => a (TopologicalSpace.denseSeq E (u n))) atTop (𝓝 (a x)) :=
    (ha_cont.tendsto x).comp hu_lim
  have hb : BddAbove (Set.range fun n : ℕ =>
      if ‖TopologicalSpace.denseSeq E n‖ < ε then a (TopologicalSpace.denseSeq E n) else 0) := by
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [a]
    split
    · exact abs_sub_le_two_mul hfC _ _
    · exact mul_nonneg (by norm_num) ((abs_nonneg (f z)).trans (hfC z))
  have hnorm : Tendsto (fun n => ‖TopologicalSpace.denseSeq E (u n)‖) atTop (𝓝 ‖x‖) :=
    (continuous_norm.tendsto x).comp hu_lim
  have hev : ∀ᶠ n in atTop, ‖TopologicalSpace.denseSeq E (u n)‖ < ε :=
    hnorm.eventually (isOpen_Iio.mem_nhds (by simpa only [Set.mem_Iio, Metric.mem_ball, dist_zero_right] using hx))
  refine le_of_tendsto ha_lim ?_
  filter_upwards [hev] with n hn
  have hle := le_ciSup hb (u n)
  simpa only [shiftOsc, hn, ite_true] using hle

private lemma tendsto_shiftOsc {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    {z : Measure (EuclideanSpace ℝ (Fin d)) × T} (hz : z.1.IsBoundedlyFinite) :
    Tendsto (fun k : ℕ => shiftOsc f (1 / (k + 1 : ℝ)) z) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by positivity
  have hev := (hfcont z hz).eventually (Metric.ball_mem_nhds (f z) hδ2)
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hev' : ∀ᶠ k : ℕ in atTop, dist (shiftOsc f (1 / (k + 1 : ℝ)) z) 0 < δ := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (isOpen_Iio.mem_nhds hr)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (shiftOsc_nonneg f hfC _ _)]
    unfold shiftOsc
    refine (ciSup_le (α := ℝ) (ι := ℕ) fun n => ?_).trans_lt (by linarith : δ / 2 < δ)
    split_ifs with hn
    · have hnball : TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hn.trans hk
      have hval := hsub _ hnball
      rw [Real.dist_eq] at hval
      exact hval.le
    · exact hδ2.le
  exact eventually_atTop.1 hev'
private lemma lintegral_shift_restrict_eq {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {F : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ∫⁻ x in B, F (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω) ∂P) =
      volume B * ∫⁻ z, F z ∂(palmMeasure ξ η P) := by
  let E := EuclideanSpace ℝ (Fin d)
  let hfun : (Measure E × T) × E → ℝ≥0∞ := fun p =>
    F (Measure.vaddPair (-p.2) (boundedlyFinitePair p.1)) * (B.indicator (1 : E → ℝ≥0∞)) p.2
  have hfun_meas : Measurable hfun :=
    (hF.comp (measurable_vaddPair_boundedlyFinitePair.comp (measurable_snd.neg.prodMk measurable_fst))).mul ((measurable_const.indicator hB).comp measurable_snd)
  have hmain := lintegral_palmMeasure_vaddPair (T := T) hξ hη hst hfun_meas
  have hborn : ∀ a : E, ∀ {A : Set E}, Bornology.IsBounded A → Bornology.IsBounded ((a + ·) '' A) :=
    fun a _ hA => isBounded_image_add_left a hA
  have hc : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hbfPalm : ∀ᵐ z ∂(palmMeasure ξ η P), z.1.IsBoundedlyFinite := by
    have h := ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ hη hborn hc
    simpa only [palmMeasure] using h
  have hL : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
      ∂(palmMeasure ξ η P)) = volume B * ∫⁻ z, F z ∂(palmMeasure ξ η P) := by
    calc
      _ = ∫⁻ z, F z * volume B ∂(palmMeasure ξ η P) := by
        apply lintegral_congr_ae
        filter_upwards [hbfPalm] with z hz
        have hpoint : ∀ x : E, hfun (Measure.vaddPair x z, x) =
            F z * (B.indicator (1 : E → ℝ≥0∞)) x := by
          intro x
          simp only [hfun]
          have hbf : (Measure.vaddPair x z).1.IsBoundedlyFinite := isBoundedlyFinite_map_add_left hz x
          have hpair : boundedlyFinitePair (Measure.vaddPair x z) = Measure.vaddPair x z := boundedlyFinitePair_eq_self hbf
          rw [hpair, vaddPair_neg]
        calc
          _ = ∫⁻ x, F z * (B.indicator (1 : E → ℝ≥0∞)) x ∂(volume : Measure E) :=
            lintegral_congr hpoint
          _ = F z * ∫⁻ x, (B.indicator (1 : E → ℝ≥0∞)) x ∂(volume : Measure E) :=
            lintegral_const_mul (F z) (measurable_const.indicator hB)
          _ = F z * volume B := by rw [lintegral_indicator_one hB]
      _ = volume B * ∫⁻ z, F z ∂(palmMeasure ξ η P) := by
        rw [lintegral_mul_const (volume B) hF]
        exact mul_comm _ _
  have hR : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
      ∫⁻ ω, ∫⁻ x in B, F (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hpair : boundedlyFinitePair (ξ ω, η ω) = (ξ ω, η ω) := boundedlyFinitePair_eq_self hω
    calc
      _ = ∫⁻ x, B.indicator (fun x => F (Measure.vaddPair (-x) (ξ ω, η ω))) x ∂(ξ ω) := by
        apply lintegral_congr
        intro x
        simp only [hfun, hpair]
        by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
      _ = _ := lintegral_indicator (μ := ξ ω) hB
        (fun x => F (Measure.vaddPair (-x) (ξ ω, η ω)))
  exact hR.symm.trans (hmain.symm.trans hL)

private lemma tendsto_integral_shiftOsc {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ζ : Z → Measure (EuclideanSpace ℝ (Fin d)) × T} (hζ : Measurable ζ)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    (hbf : ∀ᵐ w ∂ν, (ζ w).1.IsBoundedlyFinite) :
    Tendsto (fun k : ℕ => ∫ w, shiftOsc f (1 / (k + 1 : ℝ)) (ζ w) ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun k w => shiftOsc f (1 / (k + 1 : ℝ)) (ζ w)) (f := fun _ => 0)
    (bound := fun _ => 2 * C)
    (fun k => by
      have hm : AEMeasurable (fun w => shiftOsc f (1 / (k + 1 : ℝ)) (ζ w)) ν :=
        ((measurable_shiftOsc hf _).comp hζ).aemeasurable
      exact hm.aestronglyMeasurable) (integrable_const _) (fun k => .of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (shiftOsc_nonneg f hfC _ _)]
        exact shiftOsc_le f hfC _ _) (by
      filter_upwards [hbf] with w hw
      exact tendsto_shiftOsc hfC hfcont hw)
  simpa using h

private lemma integral_shift_restrict_eq_of_nonneg {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hvol : volume B ≠ ∞)
    (hpalm : palmMeasure ξ η P Set.univ ≠ ∞)
    {F : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hF : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) {K : ℝ} (hFK : ∀ z, F z ≤ K) :
    ((∫ ω, ∫ x in B, F (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω) ∂P) =
      (volume B).toReal * ∫ z, F z ∂(palmMeasure ξ η P)) ∧
      Integrable (fun ω => ∫ x in B, F (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let F' : Measure E × T → ℝ≥0∞ := fun z => ENNReal.ofReal (F z)
  have hF' : Measurable F' := ENNReal.measurable_ofReal.comp hF
  let H : (Measure E × T) × E → ℝ≥0∞ := fun p =>
    F' (Measure.vaddPair (-p.2) (boundedlyFinitePair p.1)) * (B.indicator (1 : E → ℝ≥0∞)) p.2
  have hH : Measurable H :=
    (hF'.comp (measurable_vaddPair_boundedlyFinitePair.comp (measurable_snd.neg.prodMk measurable_fst))).mul ((measurable_const.indicator hB).comp measurable_snd)
  let A : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in B, F' (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)
  let A' : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, H ((ξ ω, η ω), x) ∂(ξ ω)
  have hAA' : A =ᵐ[P] A' := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hpair : boundedlyFinitePair (ξ ω, η ω) = (ξ ω, η ω) := boundedlyFinitePair_eq_self hω
    change (∫⁻ x in B, F' (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) =
      ∫⁻ x, H ((ξ ω, η ω), x) ∂(ξ ω)
    rw [← lintegral_indicator (μ := ξ ω) hB
      (fun x => F' (Measure.vaddPair (-x) (ξ ω, η ω)))]
    apply lintegral_congr
    intro x
    simp only [H, hpair]
    by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
  have hpair_meas : Measurable (fun p : Ω × E => ((ξ p.1, η p.1), p.2)) :=
    ((hξ.measurable.prodMk hη).comp measurable_fst).prodMk measurable_snd
  have hA'meas : AEMeasurable A' P := aemeasurable_lintegral hξ (hH.comp hpair_meas)
  have hkey : (∫⁻ ω, A ω ∂P) = volume B * ∫⁻ z, F' z ∂(palmMeasure ξ η P) :=
    lintegral_shift_restrict_eq hξ hη hst hB hF'
  have hPalmL : (∫⁻ z, F' z ∂(palmMeasure ξ η P)) ≠ ∞ := by
    have hle : (∫⁻ z, F' z ∂(palmMeasure ξ η P)) ≤
        ∫⁻ _ : Measure E × T, ENNReal.ofReal K ∂(palmMeasure ξ η P) :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hFK z)
    have hconst : (∫⁻ _ : Measure E × T, ENNReal.ofReal K ∂(palmMeasure ξ η P)) =
        ENNReal.ofReal K * palmMeasure ξ η P Set.univ := lintegral_const _
    rw [hconst] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpalm) hle
  have htotal : (∫⁻ ω, A' ω ∂P) ≠ ∞ := by
    rw [← lintegral_congr_ae hAA', hkey]
    exact ENNReal.mul_ne_top hvol hPalmL
  have hA'fin : ∀ᵐ ω ∂P, A' ω < ∞ := ae_lt_top' hA'meas htotal
  have hinner : ∀ᵐ ω ∂P, (∫ x in B, F (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) =
      (A' ω).toReal := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hAA'] with ω hbf h_eq
    have hshift : Measurable (fun x : E => F' (Measure.vaddPair (-x) (ξ ω, η ω))) :=
      hF'.comp (measurable_vaddPair_neg_of_isBoundedlyFinite hbf)
    calc
      _ = ∫ x in B, (F' (Measure.vaddPair (-x) (ξ ω, η ω))).toReal ∂(ξ ω) := by
        apply integral_congr_ae
        exact .of_forall fun x => (ENNReal.toReal_ofReal (hF0 _)).symm
      _ = (∫⁻ x in B, F' (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)).toReal :=
        integral_toReal hshift.aemeasurable (.of_forall fun _ => ENNReal.ofReal_lt_top)
      _ = (A' ω).toReal := by rw [show (∫⁻ x in B, F' (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) = A ω from rfl, h_eq]
  have hPalmReal : (∫ z, F z ∂(palmMeasure ξ η P)) = (∫⁻ z, F' z ∂(palmMeasure ξ η P)).toReal := by
    calc
      _ = ∫ z, (F' z).toReal ∂(palmMeasure ξ η P) := by
        apply integral_congr_ae
        exact .of_forall fun z => (ENNReal.toReal_ofReal (hF0 z)).symm
      _ = _ := integral_toReal hF'.aemeasurable (ae_lt_top' hF'.aemeasurable hPalmL)
  have hbase : Integrable (fun ω => (A' ω).toReal) P :=
    ⟨hA'meas.ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top htotal⟩
  refine ⟨?_, hbase.congr (hinner.mono fun _ hω => hω.symm)⟩
  calc
    _ = ∫ ω, (A' ω).toReal ∂P := integral_congr_ae hinner
    _ = (∫⁻ ω, A' ω ∂P).toReal := integral_toReal hA'meas hA'fin
    _ = (volume B * ∫⁻ z, F' z ∂(palmMeasure ξ η P)).toReal := by
      rw [← lintegral_congr_ae hAA', hkey]
    _ = (volume B).toReal * (∫⁻ z, F' z ∂(palmMeasure ξ η P)).toReal := ENNReal.toReal_mul
    _ = _ := by rw [← hPalmReal]

private lemma integral_shift_restrict_eq {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hvol : volume B ≠ ∞)
    (hpalm : palmMeasure ξ η P Set.univ ≠ ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ((∫ ω, ∫ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω) ∂P) =
      (volume B).toReal * ∫ z, f z ∂(palmMeasure ξ η P)) ∧
      Integrable (fun ω => ∫ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let M := palmMeasure ξ η P
  let N : Ω → ℝ := fun ω => (ξ ω B).toReal
  let A : Ω → ℝ := fun ω => ∫ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)
  let A' : Ω → ℝ := fun ω => ∫ x in B, (f (Measure.vaddPair (-x) (ξ ω, η ω)) + C) ∂(ξ ω)
  have hF0 : ∀ z, 0 ≤ f z + C := by
    intro z
    have hz := abs_le.1 (hfC z)
    linarith
  have hFK : ∀ z, f z + C ≤ 2 * C := by
    intro z
    have hz := abs_le.1 (hfC z)
    linarith
  obtain ⟨hmain, hA'int⟩ := integral_shift_restrict_eq_of_nonneg hξ hη hst hB hvol hpalm
    (hf.add measurable_const) hF0 hFK
  simp only [Pi.add_apply] at hmain hA'int
  obtain ⟨hone, hNint₀⟩ := integral_shift_restrict_eq_of_nonneg hξ hη hst hB hvol hpalm
    (measurable_const : Measurable (fun _ : Measure E × T => (1 : ℝ)))
    (fun _ => zero_le_one) (fun _ => le_refl 1)
  have hNint : Integrable N P := by
    simpa only [N, integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
      mul_one] using hNint₀
  have hbind : P.bind ξ B = volume B * M Set.univ :=
    bind_apply_eq_mul_palmMass hξ hη hst hB
  have hcount_total : (∫⁻ ω, ξ ω B ∂P) ≠ ∞ := by
    rw [← Measure.bind_apply hB hξ.measurable.aemeasurable, hbind]
    exact ENNReal.mul_ne_top hvol hpalm
  have hcount_fin : ∀ᵐ ω ∂P, ξ ω B < ∞ :=
    ae_lt_top' ((Measure.measurable_coe hB).comp hξ.measurable).aemeasurable hcount_total
  have hadd : A' =ᵐ[P] fun ω => A ω + C * N ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hcount_fin] with ω hbf hfin
    have hshift : Measurable (fun x : E => f (Measure.vaddPair (-x) (ξ ω, η ω))) :=
      hf.comp (measurable_vaddPair_neg_of_isBoundedlyFinite hbf)
    have hfint : IntegrableOn (fun x : E => f (Measure.vaddPair (-x) (ξ ω, η ω))) B (ξ ω) :=
      IntegrableOn.of_bound hfin hshift.aemeasurable.aestronglyMeasurable C
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hfC _)
    change (∫ x in B, (f (Measure.vaddPair (-x) (ξ ω, η ω)) + C) ∂(ξ ω)) =
      (∫ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)) + C * (ξ ω B).toReal
    rw [integral_add hfint (integrableOn_const hfin.ne)]
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    ring
  have hAint : Integrable A P := by
    have h := hA'int.sub (hNint.const_mul C)
    apply h.congr
    filter_upwards [hadd] with ω hω
    change A' ω - C * N ω = A ω
    change A' ω = A ω + C * N ω at hω
    linarith
  have hMfin : IsFiniteMeasure M := ⟨lt_top_iff_ne_top.mpr hpalm⟩
  have hfPalm : Integrable f M := Integrable.of_bound hf.aemeasurable.aestronglyMeasurable C
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hfC z)
  have hPalmAdd : (∫ z, (f z + C) ∂M) = (∫ z, f z ∂M) + C * (M Set.univ).toReal := by
    rw [integral_add hfPalm (integrable_const C)]
    simp only [integral_const, measureReal_def, smul_eq_mul]
    ring
  have hone' : (∫ ω, N ω ∂P) = (volume B).toReal * (M Set.univ).toReal := by
    simpa only [N, integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
      mul_one, M] using hone
  rw [show (fun ω => ∫ x in B, (f (Measure.vaddPair (-x) (ξ ω, η ω)) + C) ∂(ξ ω)) = A' from rfl,
    integral_congr_ae hadd, integral_add hAint (hNint.const_mul C), integral_const_mul,
    hone', hPalmAdd] at hmain
  refine ⟨?_, hAint⟩
  change (∫ ω, A ω ∂P) = (volume B).toReal * ∫ z, f z ∂M
  dsimp only [M] at hmain ⊢
  linear_combination hmain

private lemma mem_of_restrict_eq_dirac {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {B : Set S} (hB : MeasurableSet B) {x : S}
    (hx : μ.restrict B = Measure.dirac x) (hμB : μ B = 1) : x ∈ B := by
  by_contra hxB
  have hzero : μ B = 0 := by
    calc
      μ B = (μ.restrict B) B := by simp [Measure.restrict_apply hB]
      _ = Measure.dirac x B := by rw [hx]
      _ = 0 := by rw [Measure.dirac_apply' _ hB]; simp [Set.indicator, hxB]
  rw [hμB] at hzero
  exact zero_ne_one hzero.symm

private lemma abs_indicator_sub_integral_shift_le {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {t : T}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hpt : μ.IsPointMeasure) (hbf : μ.IsBoundedlyFinite)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    {ε : ℝ} (hsub : B ⊆ Metric.ball 0 ε) :
    |(if 0 < μ B then f (μ, t) else 0) - ∫ x in B, f (Measure.vaddPair (-x) (μ, t)) ∂μ| ≤
      (∫ x in B, shiftOsc f ε (Measure.vaddPair (-x) (μ, t)) ∂μ) +
        if μ B = 1 then 0 else if 0 < μ B then C + C * (μ B).toReal else 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨k, hk⟩ := hpt B hB hBb
  rcases k with _ | _ | k
  · have hzero : μ B = 0 := by simpa using hk
    have hrestr : μ.restrict B = 0 := Measure.restrict_eq_zero.mpr hzero
    simp [hzero, hrestr, integral_zero_measure]
  · obtain ⟨x, hx⟩ := exists_restrict_eq_dirac_of_isPointMeasure hpt hB hBb (by simpa using hk)
    have hxB : x ∈ B := mem_of_restrict_eq_dirac hB hx (by simpa using hk)
    have hone : μ B = 1 := by simpa using hk
    have hcancel : Measure.vaddPair x (Measure.vaddPair (-x) (μ, t)) = (μ, t) := by
      simpa using vaddPair_neg (-x) (μ, t)
    have hosc := abs_sub_shift_le_shiftOsc (z := Measure.vaddPair (-x) (μ, t))
      hfC hfcont (isBoundedlyFinite_map_add_left hbf (-x)) (hsub hxB)
    rw [hcancel] at hosc
    simp only [hone, zero_lt_one, ite_true]
    rw [show (∫ y in B, f (Measure.vaddPair (-y) (μ, t)) ∂μ) =
      f (Measure.vaddPair (-x) (μ, t)) by rw [show μ.restrict B = Measure.dirac x from hx, integral_dirac]]
    rw [show (∫ y in B, shiftOsc f ε (Measure.vaddPair (-y) (μ, t)) ∂μ) =
      shiftOsc f ε (Measure.vaddPair (-x) (μ, t)) by
        rw [show μ.restrict B = Measure.dirac x from hx, integral_dirac]]
    simpa using hosc
  · have hcount : μ B = (k + 2 : ℕ) := hk
    have hpos : 0 < μ B := by rw [hcount]; exact_mod_cast Nat.zero_lt_succ (k + 1)
    have hne : μ B ≠ 1 := by
      rw [hcount]
      exact_mod_cast (by omega : k + 2 ≠ 1)
    have hfin : μ B < ∞ := by rw [hcount]; exact ENNReal.natCast_lt_top _
    have hshift : Measurable (fun x : E => f (Measure.vaddPair (-x) (μ, t))) :=
      hf.comp (measurable_vaddPair_neg_of_isBoundedlyFinite hbf)
    have hfint : IntegrableOn (fun x : E => f (Measure.vaddPair (-x) (μ, t))) B μ := by
      apply IntegrableOn.of_bound hfin (hshift.aemeasurable.aestronglyMeasurable) C
      exact .of_forall fun x => by simpa only [Real.norm_eq_abs] using hfC _
    have hA : |∫ x in B, f (Measure.vaddPair (-x) (μ, t)) ∂μ| ≤ C * (μ B).toReal := by
      calc
        _ ≤ ∫ x in B, |f (Measure.vaddPair (-x) (μ, t))| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ in B, C ∂μ := integral_mono_ae hfint.norm (integrableOn_const hfin.ne)
          (.of_forall fun x => hfC _)
        _ = C * (μ B).toReal := by
          simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
          ring
    have hmain : |(f (μ, t)) - ∫ x in B, f (Measure.vaddPair (-x) (μ, t)) ∂μ| ≤
        C + C * (μ B).toReal := by
      calc
        _ ≤ |f (μ, t)| + |∫ x in B, f (Measure.vaddPair (-x) (μ, t)) ∂μ| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (f (μ, t)) (-(∫ x in B, f (Measure.vaddPair (-x) (μ, t)) ∂μ))
        _ ≤ C + C * (μ B).toReal := add_le_add (hfC _) hA
    have hosc : 0 ≤ ∫ x in B, shiftOsc f ε (Measure.vaddPair (-x) (μ, t)) ∂μ :=
      integral_nonneg fun x => shiftOsc_nonneg f hfC _ _
    simp only [hpos, ite_true, hne, ite_false]
    exact hmain.trans (le_add_of_nonneg_left hosc)

private lemma bind_mul_integral_palmDistribution {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (h0 : P.bind ξ (Kallenberg.euclideanCube (d := d) 1) ≠ 0)
    (hpalm : palmMeasure ξ η P Set.univ ≠ ∞) (F : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ) :
    (P.bind ξ B).toReal * ∫ z, F z ∂(palmDistribution ξ η P) =
      (volume B).toReal * ∫ z, F z ∂(palmMeasure ξ η P) := by
  have hbind : P.bind ξ B = volume B * palmMeasure ξ η P Set.univ :=
    bind_apply_eq_mul_palmMass hξ hη hst hB
  have hmass : (palmMeasure ξ η P Set.univ).toReal ≠ 0 := by
    apply ENNReal.toReal_ne_zero.mpr
    refine ⟨?_, hpalm⟩
    rwa [palmMeasure_apply_univ_eq_bind_cube hξ hη]
  rw [palmDistribution, integral_smul_measure, ENNReal.toReal_inv, hbind, ENNReal.toReal_mul]
  calc
    _ = (volume B).toReal * (∫ z, F z ∂(palmMeasure ξ η P)) *
        ((palmMeasure ξ η P Set.univ).toReal * (palmMeasure ξ η P Set.univ).toReal⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hmass, mul_one]

private lemma abs_setIntegral_sub_palm_le {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsPointProcess ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hvol : volume B ≠ ∞)
    (hBb : Bornology.IsBounded B)
    (h0 : P.bind ξ (Kallenberg.euclideanCube (d := d) 1) ≠ 0)
    (hpalm : palmMeasure ξ η P Set.univ ≠ ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z)))
    {ε : ℝ} (hsub : B ⊆ Metric.ball 0 ε) :
    |(∫ ω in {ω | 0 < ξ ω B}, f (ξ ω, η ω) ∂P) -
        (P.bind ξ B).toReal * ∫ z, f z ∂(palmDistribution ξ η P)| ≤
      (P.bind ξ B).toReal * ∫ z, shiftOsc f ε z ∂(palmDistribution ξ η P) +
        (C * ((P {ω | 0 < ξ ω B}).toReal - (P {ω | ξ ω B = 1}).toReal) +
          C * ((P.bind ξ B).toReal - (P {ω | ξ ω B = 1}).toReal)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : Set Ω := {ω | 0 < ξ ω B}
  let J : Set Ω := {ω | ξ ω B = 1}
  let N : Ω → ℝ := fun ω => (ξ ω B).toReal
  let A : Ω → ℝ := fun ω => ∫ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)
  let O : Ω → ℝ := fun ω => ∫ x in B, shiftOsc f ε (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω)
  let R : Ω → ℝ := fun ω => C * (D.indicator (1 : Ω → ℝ) ω - J.indicator (1 : Ω → ℝ) ω) +
    C * (N ω - J.indicator N ω)
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((Measure.measurable_coe hB).comp hξ.measurable)
  have hJ : MeasurableSet J := ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 1)
  have hbind : P.bind ξ B = volume B * palmMeasure ξ η P Set.univ :=
    bind_apply_eq_mul_palmMass hξ.toIsRandomMeasure hη hst hB
  have hcount_total : (∫⁻ ω, ξ ω B ∂P) ≠ ∞ := by
    rw [← Measure.bind_apply hB hξ.measurable.aemeasurable, hbind]
    exact ENNReal.mul_ne_top hvol hpalm
  have hcount_fin : ∀ᵐ ω ∂P, ξ ω B < ∞ :=
    ae_lt_top' ((Measure.measurable_coe hB).comp hξ.measurable).aemeasurable hcount_total
  have hNint : Integrable N P :=
    ⟨((Measure.measurable_coe hB).comp hξ.measurable).aemeasurable.ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top hcount_total⟩
  have hN_eq : (∫ ω, N ω ∂P) = (P.bind ξ B).toReal := by
    calc
      _ = (∫⁻ ω, ξ ω B ∂P).toReal := integral_toReal
        ((Measure.measurable_coe hB).comp hξ.measurable).aemeasurable hcount_fin
      _ = _ := by rw [Measure.bind_apply hB hξ.measurable.aemeasurable]
  obtain ⟨hAeq, hAint⟩ := integral_shift_restrict_eq hξ.toIsRandomMeasure hη hst hB hvol hpalm hf hfC
  obtain ⟨hOeq, hOint⟩ := integral_shift_restrict_eq_of_nonneg hξ.toIsRandomMeasure hη hst hB hvol hpalm
    (measurable_shiftOsc hf ε) (shiftOsc_nonneg f hfC ε) (shiftOsc_le f hfC ε)
  have hfnorm := bind_mul_integral_palmDistribution hξ.toIsRandomMeasure hη hst hB h0 hpalm f
  have hOnorm := bind_mul_integral_palmDistribution hξ.toIsRandomMeasure hη hst hB h0 hpalm
    (shiftOsc f ε)
  have hD1 : Integrable (D.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hD
  have hJ1 : Integrable (J.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hJ
  have hJN : Integrable (J.indicator N) P := hNint.indicator hJ
  have hRint : Integrable R P := ((hD1.sub hJ1).const_mul C).add ((hNint.sub hJN).const_mul C)
  have hD1_eq : (∫ ω, D.indicator (1 : Ω → ℝ) ω ∂P) = (P D).toReal := by
    rw [integral_indicator hD]
    simp
    exact measureReal_def P D
  have hJ1_eq : (∫ ω, J.indicator (1 : Ω → ℝ) ω ∂P) = (P J).toReal := by
    rw [integral_indicator hJ]
    simp
    exact measureReal_def P J
  have hJN_eq : (∫ ω, J.indicator N ω ∂P) = (P J).toReal := by
    rw [integral_indicator hJ]
    calc
      _ = ∫ _ in J, (1 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hJ] with ω hω
        simp only [N, J, Set.mem_ofPred_eq] at hω ⊢
        rw [hω]
        simp
      _ = _ := by
        simp
        exact measureReal_def P J
  have hR_eq : (∫ ω, R ω ∂P) = C * ((P D).toReal - (P J).toReal) +
      C * ((P.bind ξ B).toReal - (P J).toReal) := by
    change (∫ ω, (C * (D.indicator (1 : Ω → ℝ) ω - J.indicator (1 : Ω → ℝ) ω) +
      C * (N ω - J.indicator N ω)) ∂P) = _
    calc
      _ = (∫ ω, C * (D.indicator (1 : Ω → ℝ) ω - J.indicator (1 : Ω → ℝ) ω) ∂P) +
          ∫ ω, C * (N ω - J.indicator N ω) ∂P :=
        integral_add ((hD1.sub hJ1).const_mul C) ((hNint.sub hJN).const_mul C)
      _ = _ := by rw [integral_const_mul, integral_sub hD1 hJ1, integral_const_mul,
        integral_sub hNint hJN, hD1_eq, hJ1_eq, hN_eq, hJN_eq]
  have hζ : Measurable (fun ω => (ξ ω, η ω)) := hξ.measurable.prodMk hη
  have hfind : Integrable (D.indicator (fun ω => f (ξ ω, η ω))) P :=
    (Integrable.of_bound (hf.comp hζ).aemeasurable.aestronglyMeasurable C
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hfC _)).indicator hD
  have hpoint : ∀ᵐ ω ∂P, |D.indicator (fun ω => f (ξ ω, η ω)) ω - A ω| ≤ O ω + R ω := by
    filter_upwards [hξ.ae_isPointMeasure, hξ.ae_isBoundedlyFinite] with ω hpt hbf
    have h := abs_indicator_sub_integral_shift_le (μ := ξ ω) (t := η ω) hB hBb hpt hbf
      hf hfC hfcont hsub
    have herr : (if ξ ω B = 1 then 0 else if 0 < ξ ω B then C + C * (ξ ω B).toReal else 0) = R ω := by
      by_cases h1 : ξ ω B = 1
      · simp [R, D, J, N, Set.indicator, h1]
      by_cases hp : 0 < ξ ω B
      · simp [R, D, J, N, Set.indicator, h1, hp]
      · have hz : ξ ω B = 0 := le_antisymm (le_of_not_gt hp) bot_le
        simp [R, D, J, N, Set.indicator, hz]
    change |D.indicator (fun ω => f (ξ ω, η ω)) ω - A ω| ≤ O ω + R ω
    rw [← herr]
    simpa only [D, A, O, Set.indicator, Set.mem_ofPred_eq] using h
  calc
    |(∫ ω in D, f (ξ ω, η ω) ∂P) - (P.bind ξ B).toReal * ∫ z, f z ∂(palmDistribution ξ η P)|
        = |∫ ω, (D.indicator (fun ω => f (ξ ω, η ω)) ω - A ω) ∂P| := by
          rw [integral_sub hfind hAint, integral_indicator hD, hfnorm, ← hAeq]
    _ ≤ ∫ ω, |D.indicator (fun ω => f (ξ ω, η ω)) ω - A ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (O ω + R ω) ∂P := integral_mono_ae (hfind.sub hAint).norm (hOint.add hRint) hpoint
    _ = (∫ ω, O ω ∂P) + ∫ ω, R ω ∂P := integral_add hOint hRint
    _ = _ := by rw [hR_eq, hOnorm, ← hOeq]

/-- [kallenberg2021], Theorem 31.5 (iii): conditional means on small occupied sets converge to
their Palm means for bounded measurable functions continuous along shifts. -/
theorem tendsto_integral_cond_apply_pos_palmDistribution {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0)
    (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z : Measure (EuclideanSpace ℝ (Fin d)) × T, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z))) :
    Tendsto (fun n => ∫ ω, f (ξ ω, η ω) ∂P[|{ω | 0 < ξ ω (B n)}]) atTop
      (𝓝 (∫ z, f z ∂(palmDistribution ξ η P))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν := palmDistribution ξ η P
  let q : ℕ → ℝ≥0∞ := fun n => P {ω | 0 < ξ ω (B n)}
  let p : ℕ → ℝ≥0∞ := fun n => P {ω | ξ ω (B n) = 1}
  let mm : ℕ → ℝ≥0∞ := fun n => P.bind ξ (B n)
  let μ : ℝ := ∫ z, f z ∂ν
  let O : ℕ → ℝ := fun k => ∫ z, shiftOsc f (1 / (k + 1 : ℝ)) z ∂ν
  let a : ℕ → ℝ := fun n => (mm n).toReal / (q n).toReal
  let b : ℕ → ℝ := fun n => (p n).toReal / (q n).toReal
  let R : ℕ → ℕ → ℝ := fun k n => a n * O k +
    (C * (1 - b n) + C * (a n - b n)) + |a n - 1| * |μ|
  have hpalm : palmMeasure ξ η P Set.univ ≠ ∞ :=
    palmMeasure_apply_univ_ne_top hξ.toIsRandomMeasure hη hst (hB 0) (hBpos 0) hfin
  have hcube0 : P.bind ξ (Kallenberg.euclideanCube (d := d) 1) ≠ 0 :=
    bind_euclideanCube_ne_zero hξ.toIsRandomMeasure (fun r => (hst r).comp measurable_fst) h0
  have hcubefin : P.bind ξ (Kallenberg.euclideanCube (d := d) 1) ≠ ∞ := by
    rwa [← palmMeasure_apply_univ_eq_bind_cube hξ.toIsRandomMeasure hη]
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_palmDistribution hξ.toIsRandomMeasure hη hcube0 hcubefin
  have hborn : ∀ r : E, ∀ {A : Set E}, Bornology.IsBounded A → Bornology.IsBounded ((r + ·) '' A) :=
    fun r _ hA => isBounded_image_add_left r hA
  have hc : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hbfPalm : ∀ᵐ z ∂(palmMeasure ξ η P), z.1.IsBoundedlyFinite := by
    have h := ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ.toIsRandomMeasure hη hborn hc
    simpa only [palmMeasure] using h
  have hbfν : ∀ᵐ z ∂ν, z.1.IsBoundedlyFinite := by
    exact Measure.ae_smul_measure hbfPalm (palmMeasure ξ η P Set.univ)⁻¹
  have hOsc : Tendsto O atTop (𝓝 0) := by
    have h := tendsto_integral_shiftOsc (ν := ν) (ζ := id) measurable_id hf hfC hfcont hbfν
    simpa only [O, id_eq] using h
  have hconv := tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div hξ hsimple
    (fun r => (hst r).comp measurable_fst) h0 hB hBpos hBlim hfin
  have hpq : Tendsto b atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hconv.1
    change Tendsto (fun n => (p n / q n).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) at h
    simpa only [b, ENNReal.toReal_div, ENNReal.toReal_one] using h
  have hqm : Tendsto (fun n => (q n).toReal / (mm n).toReal) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hconv.2
    change Tendsto (fun n => (q n / mm n).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) at h
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one] using h
  have ha : Tendsto a atTop (𝓝 1) := by
    have h := hqm.inv₀ one_ne_zero
    simpa only [a, inv_div, inv_one] using h
  have hRlim (k : ℕ) : Tendsto (R k) atTop (𝓝 (O k)) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h1 := ha.mul_const (O k)
    have h2 := (hOne.sub hpq).const_mul C
    have h3 := (ha.sub hpq).const_mul C
    have h4 := ((ha.sub hOne).abs).mul_const |μ|
    have h := (h1.add (h2.add h3)).add h4
    simpa only [R, sub_self, mul_zero, abs_zero, zero_mul, add_zero, one_mul] using h
  have hp_pos : ∀ᶠ n in atTop, 0 < p n := eventually_measure_apply_eq_one_pos hξ hsimple
    (fun r => (hst r).comp measurable_fst) h0 hB hBpos hBlim hfin
  have hp_le_q (n : ℕ) : p n ≤ q n := by
    apply measure_mono
    intro ω hω
    change ξ ω (B n) = 1 at hω
    change 0 < ξ ω (B n)
    rw [hω]
    exact zero_lt_one
  apply Metric.tendsto_atTop.2
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨k, hk⟩ := (hOsc.eventually (isOpen_Iio.mem_nhds hδ2)).exists
  have hε : 0 < 1 / (k + 1 : ℝ) := by positivity
  have hevR : ∀ᶠ n in atTop, R k n < δ :=
    (hRlim k).eventually (isOpen_Iio.mem_nhds (hk.trans (by linarith : δ / 2 < δ)))
  have hev_est : ∀ᶠ n in atTop,
      |(q n).toReal⁻¹ * (∫ ω in {ω | 0 < ξ ω (B n)}, f (ξ ω, η ω) ∂P) - μ| ≤ R k n := by
    filter_upwards [hBlim (1 / (k + 1 : ℝ)) hε, hp_pos] with n hsub hpn
    have hvol : volume (B n) ≠ ∞ := by
      exact (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top).ne
    have hBb : Bornology.IsBounded (B n) := Metric.isBounded_ball.subset hsub
    have hbase := abs_setIntegral_sub_palm_le hξ hη hst (hB n) hvol hBb hcube0 hpalm
      hf hfC hfcont hsub
    have hqn : 0 < q n := hpn.trans_le (hp_le_q n)
    have hq0 : (q n).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hqn.ne', measure_ne_top _ _⟩
    have hqnonneg : 0 ≤ (q n).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    let I : ℝ := ∫ ω in {ω | 0 < ξ ω (B n)}, f (ξ ω, η ω) ∂P
    have hdecomp : (q n).toReal⁻¹ * I - μ =
        (q n).toReal⁻¹ * (I - (mm n).toReal * μ) + (a n - 1) * μ := by
      simp only [a, div_eq_mul_inv]
      ring
    calc
      |(q n).toReal⁻¹ * I - μ|
          = |(q n).toReal⁻¹ * (I - (mm n).toReal * μ) + (a n - 1) * μ| := by rw [← hdecomp]
      _ ≤ |(q n).toReal⁻¹ * (I - (mm n).toReal * μ)| + |(a n - 1) * μ| := abs_add_le _ _
      _ = (q n).toReal⁻¹ * |I - (mm n).toReal * μ| + |a n - 1| * |μ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hqnonneg]
      _ ≤ (q n).toReal⁻¹ * ((mm n).toReal * O k +
          (C * ((q n).toReal - (p n).toReal) + C * ((mm n).toReal - (p n).toReal))) +
          |a n - 1| * |μ| := by
        exact add_le_add (mul_le_mul_of_nonneg_left hbase hqnonneg) le_rfl
      _ = R k n := by
        dsimp only [R, a, b, O, μ, mm, p, q, ν]
        field_simp [hq0]
        have hqq : (q n).toReal / (q n).toReal = 1 := div_self hq0
        linear_combination C * hqq
  have hev : ∀ᶠ n in atTop,
      dist (∫ ω, f (ξ ω, η ω) ∂P[|{ω | 0 < ξ ω (B n)}]) μ < δ := by
    filter_upwards [hev_est, hevR] with n hn hRn
    rw [Kallenberg.Internal.PointProcesses.integral_cond_eq]
    rw [Real.dist_eq]
    exact hn.trans_lt hRn
  exact eventually_atTop.1 hev

end Kallenberg.Internal.PalmMeasures
