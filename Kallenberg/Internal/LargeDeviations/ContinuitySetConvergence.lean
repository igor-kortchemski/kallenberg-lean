/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.OrderClosed
public import Kallenberg.Internal.LargeDeviations.LowerSemicontinuousRates
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness

/-! # Auxiliary results: The principle as convergence on continuity sets

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology
open TopologicalSpace

namespace Kallenberg.Internal.LargeDeviations

/-- For a fixed set, the infimum of the rate over closed metric neighbourhoods is antitone in the
radius. -/
private lemma antitone_iInf_cthickening {S : Type*} [PseudoMetricSpace S] (F : Set S) (I : S → ℝ≥0∞) :
    Antitone (fun t : ℝ ↦ ⨅ x ∈ Metric.cthickening t F, I x) := by
  intro a b hab
  exact biInf_mono (Metric.cthickening_mono hab F)

/-- At a radius where the infimum over closed metric neighbourhoods is continuous, the closed
neighbourhood is a continuity set for the rate. -/
private lemma iInf_interior_eq_iInf_closure_cthickening {S : Type*} [PseudoMetricSpace S]
    {I : S → ℝ≥0∞} {F : Set S} {h : ℝ} (hh : 0 < h)
    (hcont : ContinuousAt (fun t : ℝ ↦ ⨅ x ∈ Metric.cthickening t F, I x) h) :
    (⨅ x ∈ interior (Metric.cthickening h F), I x) =
      (⨅ x ∈ closure (Metric.cthickening h F), I x) := by
  rw [Metric.isClosed_cthickening.closure_eq]
  refine le_antisymm ?_ (biInf_mono interior_subset)
  have hlim : Tendsto (fun t : ℝ ↦ ⨅ x ∈ Metric.cthickening t F, I x) (𝓝[<] h)
      (𝓝 (⨅ x ∈ Metric.cthickening h F, I x)) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  rw [eventually_nhdsWithin_iff]
  refine Eventually.of_forall fun t ht => ?_
  have hsub : Metric.cthickening t F ⊆ interior (Metric.cthickening h F) :=
    (Metric.cthickening_subset_thickening' hh ht F).trans
      (Metric.thickening_subset_interior_cthickening h F)
  exact biInf_mono hsub

/-- Every positive radius interval contains a radius at which the infimum over closed metric
neighbourhoods is continuous. -/
private lemma exists_continuousAt_cthickeningInf {S : Type*} [PseudoMetricSpace S]
    (F : Set S) (I : S → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ h < r ∧
      ContinuousAt (fun t : ℝ ↦ ⨅ x ∈ Metric.cthickening t F, I x) h := by
  let m : ℝ → ℝ≥0∞ := fun t ↦ ⨅ x ∈ Metric.cthickening t F, I x
  have hD : {t : ℝ | ¬ ContinuousAt m t}.Countable :=
    (antitone_iInf_cthickening F I).countable_not_continuousAt
  have hdense : Dense {t : ℝ | ¬ ContinuousAt m t}ᶜ := hD.dense_compl ℝ
  have hU : IsOpen (Set.Ioo (0 : ℝ) r) := isOpen_Ioo
  have hU' : (Set.Ioo (0 : ℝ) r).Nonempty := ⟨r / 2, by linarith, by linarith⟩
  obtain ⟨h, hhU, hhD⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) r) hU hU'
  have hcont : ContinuousAt m h := by simpa [Set.mem_compl_iff, not_not] using hhD
  exact ⟨h, hhU.1, hhU.2, by simpa [m] using hcont⟩

/-- [kallenberg2021], Lemma 24.9 (i), second part: for a good rate, the large deviation principle is
equivalent to the convergence (16) for all Borel sets `B` with `inf_{B°} I = inf_{B̄} I`. -/
theorem hasLargeDeviationPrinciple_iff_tendsto {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MetrizableSpace S] [OpensMeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}
    {I : S → ℝ≥0∞} (hε : Tendsto ε l (𝓝[>] 0)) (hI : IsGoodRateFunction I) :
    HasLargeDeviationPrinciple μ ε l I ↔
      ∀ B : Set S, MeasurableSet B → (⨅ x ∈ interior B, I x) = (⨅ x ∈ closure B, I x) →
        Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l
          (𝓝 (-((⨅ x ∈ B, I x : ℝ≥0∞) : EReal))) := by
  constructor
  · intro hLDP B _ hB
    exact tendsto_log_measure_of_iInf_interior_eq_iInf_closure hLDP hB
  · intro hcont
    by_cases hl : l = ⊥
    · subst l
      refine ⟨hε, ?_, ?_⟩
      · intro G hG
        simp [liminf_bot]
      · intro F hF
        simp [limsup_bot]
    · have hl' : NeBot l := ⟨hl⟩
      let dS : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
      refine ⟨hε, ?_, ?_⟩
      · intro G hG
        rw [neg_iInf_mem_le_iff]
        intro x hx
        obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hG x hx
        obtain ⟨h, hhpos, hhδ, hhcont⟩ :=
          exists_continuousAt_cthickeningInf (F := {x}) (I := I) hδpos
        let B : Set S := Metric.cthickening h {x}
        have hBsubG : B ⊆ G := by
          calc
            B = Metric.closedBall x h := by
              dsimp [B]
              exact Metric.cthickening_singleton x hhpos.le
            _ ⊆ Metric.ball x δ := Metric.closedBall_subset_ball hhδ
            _ ⊆ G := hδsub
        have hBmeas : MeasurableSet B := Metric.isClosed_cthickening.measurableSet
        have hBcont : (⨅ y ∈ interior B, I y) = (⨅ y ∈ closure B, I y) :=
          iInf_interior_eq_iInf_closure_cthickening hhpos hhcont
        have hconvB : Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l
            (𝓝 (-((⨅ y ∈ B, I y : ℝ≥0∞) : EReal))) :=
          hcont B hBmeas hBcont
        have hliminfB : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l =
            -((⨅ y ∈ B, I y : ℝ≥0∞) : EReal) := hconvB.liminf_eq
        have hmono : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l ≤
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l :=
          liminf_mul_log_measure_mono (μ := μ) hε hBsubG
        have hxB : x ∈ B := (Metric.self_subset_cthickening ({x} : Set S)) (Set.mem_singleton x)
        have hmin : (⨅ y ∈ B, I y : ℝ≥0∞) ≤ I x := iInf₂_le x hxB
        have hneg : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ y ∈ B, I y : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hmin)
        calc
          -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ y ∈ B, I y : ℝ≥0∞) : EReal) := hneg
          _ = liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l := hliminfB.symm
          _ ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l := hmono
      · intro F hF
        refine EReal.le_of_forall_lt_iff_le.1 ?_
        intro z hz
        have hz' : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) < (z : EReal) := hz
        have hrz : ((-z : ℝ) : EReal) < ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_neg]
          exact EReal.neg_lt_comm.1 hz'
        obtain ⟨δ, hδpos, hδle⟩ :=
          exists_pos_le_iInf_cthickening_of_isGoodRateFunction hI hF (r := -z) hrz
        obtain ⟨h, hhpos, hhδ, hhcont⟩ :=
          exists_continuousAt_cthickeningInf (F := F) (I := I) hδpos
        let B : Set S := Metric.cthickening h F
        have hBmeas : MeasurableSet B := Metric.isClosed_cthickening.measurableSet
        have hBcont : (⨅ x ∈ interior B, I x) = (⨅ x ∈ closure B, I x) :=
          iInf_interior_eq_iInf_closure_cthickening hhpos hhcont
        have hconvB : Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l
            (𝓝 (-((⨅ x ∈ B, I x : ℝ≥0∞) : EReal))) :=
          hcont B hBmeas hBcont
        have hlimsupB : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l =
            -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) := hconvB.limsup_eq
        have hsub : F ⊆ B := Metric.self_subset_cthickening F
        have hmono : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤
            limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l :=
          limsup_mul_log_measure_mono (μ := μ) hε hsub
        have hm : (⨅ x ∈ Metric.cthickening δ F, I x : ℝ≥0∞) ≤ (⨅ x ∈ B, I x : ℝ≥0∞) :=
          biInf_mono (Metric.cthickening_mono hhδ.le F)
        have hleB : ((-z : ℝ) : EReal) ≤ ((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) :=
          hδle.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 hm)
        have hneg_le : -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) ≤ ((z : ℝ) : EReal) := by
          calc
            -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) ≤ -((-z : ℝ) : EReal) :=
              EReal.neg_le_neg_iff.2 hleB
            _ = ((z : ℝ) : EReal) := by rw [EReal.coe_neg, neg_neg]
        calc
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l
              ≤ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l := hmono
          _ = -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) := hlimsupB
          _ ≤ ((z : ℝ) : EReal) := hneg_le

end Kallenberg.Internal.LargeDeviations
