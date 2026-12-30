/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness

/-! # Auxiliary results: Exponentially equivalent families

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal Topology

namespace Kallenberg.Internal.LargeDeviations

/-- If a function with values in `[-∞, ∞]` tends to `-∞` along a filter, then its limsup along that
filter is `-∞`. -/
private lemma limsup_eq_bot_of_tendsto_nhds_bot {α : Type*} {l : Filter α} {u : α → EReal}
    (h : Tendsto u l (𝓝 ⊥)) : limsup u l = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [limsup_le_iff']
  intro y hy
  cases y with
  | bot => exact (not_lt_bot hy).elim
  | top => exact .of_forall fun _ => le_top
  | coe z => exact (EReal.tendsto_nhds_bot_iff_real.1 h z).mono fun _ hlt => hlt.le

/-- Step for [kallenberg2021], Lemma 24.13: if `ξ i` and `η i` are exponentially equivalent and the
laws of `ξ i` satisfy the large deviation principle with the good rate `I`, then the laws of `η i`
do. -/
private lemma hasLargeDeviationPrinciple_map_of_areExponentiallyEquivalent {ι S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {ξ η : ∀ i, Ω i → S}
    (hξ : ∀ i, AEMeasurable (ξ i) (P i)) (hη : ∀ i, AEMeasurable (η i) (P i)) {ε : ι → ℝ} {l : Filter ι}
    (h : AreExponentiallyEquivalent ξ η P ε l) {I : S → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (hLDP : HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (η i)) ε l I := by
  have hε : Tendsto ε l (𝓝[>] 0) := hLDP.tendsto_speed
  refine ⟨hε, ?_, ?_⟩
  · intro G hG
    have hpoint : ∀ x ∈ G, -((I x : ℝ≥0∞) : EReal) ≤
        liminf (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (η i)) G)) l := by
      intro x hx
      by_cases hIx_top : I x = ⊤
      · simp [hIx_top]
      · rw [le_liminf_mul_log_iff hε]
        intro s hs
        obtain ⟨rad, hrpos, hrsub⟩ := Metric.isOpen_iff.1 hG x hx
        let hd : ℝ := rad / 2
        have hdpos : 0 < hd := by positivity
        have hball_sub : Metric.ball x (2 * hd) ⊆ G := by
          have h2 : 2 * hd = rad := by ring
          rwa [h2]
        have hx_ball : x ∈ Metric.ball x hd := Metric.mem_ball_self hdpos
        have hmeas : ∀ i, ((P i).map (ξ i)) (Metric.ball x hd) ≤
            ((P i).map (η i)) G + P i {ω | hd < dist (ξ i ω) (η i ω)} := by
          intro i
          rw [Measure.map_apply_of_aemeasurable (hξ i) Metric.isOpen_ball.measurableSet,
            Measure.map_apply_of_aemeasurable (hη i) hG.measurableSet]
          calc
            P i {ω | ξ i ω ∈ Metric.ball x hd}
                ≤ P i ({ω | η i ω ∈ G} ∪ {ω | hd < dist (ξ i ω) (η i ω)}) := by
                  refine measure_mono ?_
                  intro ω hω
                  by_contra hnot
                  simp only [Set.mem_union, not_or] at hnot
                  obtain ⟨hηG, hdist⟩ := hnot
                  have hdist_le : dist (ξ i ω) (η i ω) ≤ hd := le_of_not_gt hdist
                  have hξx : dist (ξ i ω) x < hd := Metric.mem_ball.1 hω
                  have hηx : dist (η i ω) x < 2 * hd := by
                    calc
                      dist (η i ω) x = dist x (η i ω) := dist_comm _ _
                      _ ≤ dist x (ξ i ω) + dist (ξ i ω) (η i ω) := dist_triangle _ _ _
                      _ = dist (ξ i ω) x + dist (ξ i ω) (η i ω) := by rw [dist_comm x (ξ i ω)]
                      _ < hd + hd := add_lt_add_of_lt_of_le hξx hdist_le
                      _ = 2 * hd := by ring
                  exact hηG (hball_sub (Metric.mem_ball.2 hηx))
            _ ≤ P i {ω | η i ω ∈ G} + P i {ω | hd < dist (ξ i ω) (η i ω)} :=
                  measure_union_le _ _
        have hlower_ball : -((⨅ y ∈ Metric.ball x hd, I y : ℝ≥0∞) : EReal) ≤
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (ξ i)) (Metric.ball x hd))) l :=
          hLDP.le_liminf_of_isOpen _ Metric.isOpen_ball
        have hiInf_le : (⨅ y ∈ Metric.ball x hd, I y : ℝ≥0∞) ≤ I x := iInf₂_le x hx_ball
        have hIx_le : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ y ∈ Metric.ball x hd, I y : ℝ≥0∞) : EReal) := by
          rw [EReal.neg_le_neg_iff]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hiInf_le
        have ha : -((I x : ℝ≥0∞) : EReal) ≤
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (ξ i)) (Metric.ball x hd))) l :=
          hIx_le.trans hlower_ball
        have hc_eq : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)})) l = ⊥ :=
          limsup_eq_bot_of_tendsto_nhds_bot (h hd hdpos)
        have hc : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)})) l <
            -((I x : ℝ≥0∞) : EReal) := by
          have hne : -((I x : ℝ≥0∞) : EReal) ≠ ⊥ := by
            intro heq
            apply hIx_top
            exact EReal.coe_ennreal_eq_top_iff.1 (EReal.neg_eq_bot_iff.1 heq)
          rw [hc_eq]
          exact bot_lt_iff_ne_bot.2 hne
        have hle := le_liminf_mul_log_of_le_add hε
          (a := fun i => ((P i).map (ξ i)) (Metric.ball x hd))
          (b := fun i => ((P i).map (η i)) G)
          (c := fun i => P i {ω | hd < dist (ξ i ω) (η i ω)})
          (Eventually.of_forall hmeas) hc ha
        exact (le_liminf_mul_log_iff hε).1 hle s hs
    exact neg_iInf_mem_le_iff.2 hpoint
  · intro F hF
    let m : ℝ≥0∞ := ⨅ y ∈ F, I y
    have happrox : ∀ r : ℝ, (r : EReal) < ((m : ℝ≥0∞) : EReal) →
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (η i)) F)) l ≤ -((r : ℝ) : EReal) := by
      intro r hr
      have hr' : (r : EReal) < ((⨅ y ∈ F, I y : ℝ≥0∞) : EReal) := by simpa [m] using hr
      obtain ⟨hd, hdpos, hr_le⟩ := exists_pos_le_iInf_cthickening_of_isGoodRateFunction hI hF (r := r) hr'
      have hmeas : ∀ i, ((P i).map (η i)) F ≤
          ((P i).map (ξ i)) (Metric.cthickening hd F) + P i {ω | hd < dist (ξ i ω) (η i ω)} := by
        intro i
        rw [Measure.map_apply_of_aemeasurable (hη i) hF.measurableSet,
          Measure.map_apply_of_aemeasurable (hξ i) Metric.isClosed_cthickening.measurableSet]
        calc
          P i {ω | η i ω ∈ F}
              ≤ P i ({ω | ξ i ω ∈ Metric.cthickening hd F} ∪ {ω | hd < dist (ξ i ω) (η i ω)}) := by
                refine measure_mono ?_
                intro ω hω
                by_contra hnot
                simp only [Set.mem_union, not_or] at hnot
                obtain ⟨hξ_not, hdist⟩ := hnot
                have hdist_le : dist (ξ i ω) (η i ω) ≤ hd := le_of_not_gt hdist
                have hmem : ξ i ω ∈ Metric.cthickening hd F :=
                  Metric.mem_cthickening_of_dist_le (ξ i ω) (η i ω) hd F hω hdist_le
                exact hξ_not hmem
          _ ≤ P i {ω | ξ i ω ∈ Metric.cthickening hd F} + P i {ω | hd < dist (ξ i ω) (η i ω)} :=
                measure_union_le _ _
      have hcth_upper : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (ξ i)) (Metric.cthickening hd F))) l ≤
          -((⨅ x ∈ Metric.cthickening hd F, I x : ℝ≥0∞) : EReal) :=
        hLDP.limsup_le_of_isClosed _ Metric.isClosed_cthickening
      have hneg_le : -((⨅ x ∈ Metric.cthickening hd F, I x : ℝ≥0∞) : EReal) ≤ -((r : ℝ) : EReal) := by
        rw [EReal.neg_le_neg_iff]
        exact hr_le
      have herr_eq : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)})) l = ⊥ :=
        limsup_eq_bot_of_tendsto_nhds_bot (h hd hdpos)
      have hstep1 : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (η i)) F)) l ≤
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log
            (((P i).map (ξ i)) (Metric.cthickening hd F) + P i {ω | hd < dist (ξ i ω) (η i ω)})) l :=
        limsup_mul_log_mono hε (Eventually.of_forall hmeas)
      have hstep2 : limsup (fun i ↦ (ε i : EReal) * ENNReal.log
            (((P i).map (ξ i)) (Metric.cthickening hd F) + P i {ω | hd < dist (ξ i ω) (η i ω)})) l ≤
          max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (ξ i)) (Metric.cthickening hd F))) l)
            (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)})) l) :=
        limsup_mul_log_add_le hε
      have hstep3 : max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (ξ i)) (Metric.cthickening hd F))) l)
            (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)})) l) ≤
          -((r : ℝ) : EReal) := by
        rw [herr_eq]
        exact max_le (hcth_upper.trans hneg_le) bot_le
      exact hstep1.trans (hstep2.trans hstep3)
    have hfinal : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (((P i).map (η i)) F)) l ≤
        -((m : ℝ≥0∞) : EReal) := by
      refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
      have hz' : -((m : ℝ≥0∞) : EReal) < (z : EReal) := hz
      have hrz : ((-z : ℝ) : EReal) < ((m : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_neg]
        exact EReal.neg_lt_comm.1 hz'
      have hb := happrox (-z) hrz
      rwa [EReal.coe_neg, neg_neg] at hb
    simpa [m] using hfinal

/-- [kallenberg2021], Lemma 24.13: if the random elements `ξ i` and `η i` of a metric space are
exponentially equivalent, then the `ξ i` satisfy the large deviation principle with the good rate
`I` iff the `η i` do. The space need not be separable, since the definition of exponential
equivalence uses the outer measure. -/
theorem hasLargeDeviationPrinciple_map_iff_of_areExponentiallyEquivalent {ι S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {ξ η : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i))
    (hη : ∀ i, AEMeasurable (η i) (P i)) {ε : ι → ℝ} {l : Filter ι} (h : AreExponentiallyEquivalent ξ η P ε l) {I : S → ℝ≥0∞}
    (hI : IsGoodRateFunction I) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I ↔ HasLargeDeviationPrinciple (fun i ↦ (P i).map (η i)) ε l I := by
  constructor
  · intro hLDP
    exact hasLargeDeviationPrinciple_map_of_areExponentiallyEquivalent hξ hη h hI hLDP
  · intro hLDP
    have h' : AreExponentiallyEquivalent η ξ P ε l := by
      intro hd hdpos
      simpa only [dist_comm] using h hd hdpos
    exact hasLargeDeviationPrinciple_map_of_areExponentiallyEquivalent hη hξ h' hI hLDP

end Kallenberg.Internal.LargeDeviations
