/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.SmallCuts

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.LeftRight
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Countably many fixed discontinuities

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace FixedJumps

section Metric

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

private lemma dist_nnreal_bot (s : ℝ≥0) : dist s (⊥ : ℝ≥0) = (s : ℝ) := by
  simp [NNReal.dist_eq]

omit [SecondCountableTopology S] in
private lemma measurable_leftLim (t : ℝ≥0) :
    Measurable fun x : CadlagMap ℝ≥0 S => Function.leftLim x t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
  · subst ht
    have h : (fun x : CadlagMap ℝ≥0 S => Function.leftLim x 0) = fun x => x 0 := by
      funext x
      exact leftLim_eq_of_isBot (f := (x : ℝ≥0 → S)) (a := (0 : ℝ≥0)) (fun _ => bot_le)
    rw [h]
    exact measurable_cadlagMap_eval 0
  · let u : ℕ → ℝ≥0 := fun n => t - t / ((n + 2 : ℕ) : ℝ≥0)
    have hu_lt : ∀ n, u n < t := by
      intro n
      dsimp [u]
      exact tsub_lt_self ht (div_pos ht (by positivity))
    have hsmall : Tendsto (fun n : ℕ => t / ((n + 2 : ℕ) : ℝ≥0)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0) t).comp (tendsto_add_atTop_nat 2)
    have hu_tendsto : Tendsto u atTop (𝓝 t) := by
      have h := (tendsto_const_nhds (x := t)).sub hsmall
      simpa [u] using h
    have hu_within : Tendsto u atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto (Eventually.of_forall hu_lt)
    have hmeas : ∀ n, Measurable fun x : CadlagMap ℝ≥0 S => x (u n) :=
      fun n => measurable_cadlagMap_eval (u n)
    have hlim : Tendsto (fun n => fun x : CadlagMap ℝ≥0 S => x (u n)) atTop
        (𝓝 (fun x : CadlagMap ℝ≥0 S => Function.leftLim x t)) := by
      rw [tendsto_pi_nhds]
      intro x
      exact (x.isCadlag.tendsto_nhdsLT_leftLim t).comp hu_within
    exact measurable_of_tendsto_metrizable hmeas hlim

omit [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
private lemma continuousAt_iff_leftLim_eq {x : CadlagMap ℝ≥0 S} {t : ℝ≥0} (ht : 0 < t) :
    ContinuousAt x t ↔ Function.leftLim x t = x t := by
  constructor
  · intro h
    have h' : Tendsto (x : ℝ≥0 → S) (𝓝[<] t) (𝓝 (x t)) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    have hNeBot : (𝓝[<] t).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos ht
    exact leftLim_eq_of_tendsto h'
  · intro h
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, x.isCadlag.isRightContinuous t⟩
    have h0 := x.isCadlag.tendsto_nhdsLT_leftLim t
    simpa [ContinuousWithinAt, h] using h0

omit [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
private lemma exists_finset_jumps_gt (x : CadlagMap ℝ≥0 S) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : Finset ℝ≥0, ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) →
      b < dist (Function.leftLim x t) (x t) → t ∈ C := by
  classical
  obtain ⟨C, -, -, hC⟩ := SmallCuts.cuts (T := ℝ≥0) (S := S) (ClockFit.axis_nnreal).1 x (N : ℝ) b hb
  refine ⟨C, fun t htN hjt => ?_⟩
  by_contra htC
  have htN' : dist t (⊥ : ℝ≥0) ≤ (N : ℝ) := by
    rw [dist_nnreal_bot]
    exact_mod_cast htN
  have hle : dist (Function.leftLim x t) (x t) ≤ b := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
    · subst ht0
      rw [leftLim_eq_of_isBot (f := (x : ℝ≥0 → S)) (a := (0 : ℝ≥0)) (fun _ => bot_le), dist_self]
      exact hb.le
    · have h_event : ∀ᶠ s in 𝓝[<] t, ∀ c ∈ C, c ≤ s ↔ c ≤ t := by
        rw [eventually_all_finset]
        intro c hc
        have hne : c ≠ t := fun h => htC (h ▸ hc)
        rcases lt_or_gt_of_ne hne with hct | htc
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hct)] with s hs
          exact ⟨fun _ => hct.le, fun _ => hs.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htc)] with s hs
          exact ⟨fun hcs => absurd hcs (not_le_of_gt hs),
            fun hct' => absurd hct' (not_le_of_gt htc)⟩
      have hball : ∀ᶠ s in 𝓝[<] t, x s ∈ Metric.closedBall (x t) b := by
        filter_upwards [self_mem_nhdsWithin, h_event] with s hst hcuts
        have hsN : dist s (⊥ : ℝ≥0) ≤ (N : ℝ) := by
          rw [dist_nnreal_bot]
          have hs_le : s ≤ (N : ℝ≥0) := (le_of_lt hst).trans htN
          exact_mod_cast hs_le
        rw [Metric.mem_closedBall]
        exact hC s t hsN htN' hcuts
      have hNeBot : (𝓝[<] t).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos htpos
      have hlim : Tendsto (x : ℝ≥0 → S) (𝓝[<] t) (𝓝 (Function.leftLim x t)) :=
        x.isCadlag.tendsto_nhdsLT_leftLim t
      have hmem := Metric.isClosed_closedBall.mem_of_tendsto hlim hball
      simpa [Metric.mem_closedBall] using hmem
  linarith

private lemma finite_setOf_measure_ge {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → CadlagMap ℝ≥0 S} (hZ : Measurable Z) (N : ℕ) {b : ℝ} (hb : 0 < b)
    {c : ℝ≥0∞} (hc : 0 < c) :
    {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ c ≤ P {ω | b < dist (Function.leftLim (Z ω) t) (Z ω t)}}.Finite := by
  classical
  let Sset : Set ℝ≥0 :=
    {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ c ≤ P {ω | b < dist (Function.leftLim (Z ω) t) (Z ω t)}}
  by_contra hfin
  have hinf : Sset.Infinite := hfin
  obtain ⟨f, hf⟩ := Set.Infinite.natEmbedding Sset hinf
  let t : ℕ → ℝ≥0 := fun n => (f n : ℝ≥0)
  have ht_inj : Function.Injective t := fun m n h => hf (Subtype.ext h)
  have ht_mem : ∀ n, t n ∈ Sset := fun n => (f n).2
  let A : ℕ → Set Ω := fun n => {ω | b < dist (Function.leftLim (Z ω) (t n)) (Z ω (t n))}
  have hAmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    have hleft : Measurable fun ω => Function.leftLim (Z ω) (t n) :=
      (measurable_leftLim (t n)).comp hZ
    have heval : Measurable fun ω => Z ω (t n) :=
      (measurable_cadlagMap_eval (t n)).comp hZ
    simpa [A] using measurableSet_lt (measurable_const : Measurable fun _ : Ω => b) (hleft.dist heval)
  let F : ℕ → Ω → ℝ≥0∞ := fun n => (A n).indicator (1 : Ω → ℝ≥0∞)
  have hFmeas : ∀ᶠ n in atTop, AEMeasurable (F n) P :=
    Eventually.of_forall fun n => (measurable_const.indicator (hAmeas n)).aemeasurable
  let bound : Ω → ℝ≥0∞ := fun _ => 1
  have hbound : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, F n ω ≤ bound ω :=
    Eventually.of_forall fun n => Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A n <;> simp [F, bound, h]
  have hfin_bound : ∫⁻ ω, bound ω ∂P ≠ ∞ := by
    have h : ∫⁻ ω, bound ω ∂P = P Set.univ := by
      simp [bound]
    rw [h]
    exact (IsFiniteMeasure.measure_univ_lt_top (μ := P)).ne
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 ((fun _ => (0 : ℝ≥0∞)) ω)) := by
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨C, hC⟩ := exists_finset_jumps_gt (Z ω) N hb
    have hpre : {n : ℕ | t n ∈ (C : Set ℝ≥0)}.Finite :=
      C.finite_toSet.preimage ht_inj.injOn
    have hev : ∀ᶠ n in atTop, t n ∉ C := by
      have h := hpre.eventually_cofinite_notMem
      rwa [Nat.cofinite_eq_atTop] at h
    have heq : (fun n => F n ω) =ᶠ[atTop] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hev] with n hn
      have hnot : ¬ b < dist (Function.leftLim (Z ω) (t n)) (Z ω (t n)) :=
        fun hlt => hn (hC (t n) (ht_mem n).1 hlt)
      simp [F, A, hnot]
    exact tendsto_const_nhds.congr' heq.symm
  have hconv := tendsto_lintegral_filter_of_dominated_convergence' (μ := P) (l := atTop)
    (F := F) (f := fun _ => (0 : ℝ≥0∞)) (bound := bound) hFmeas hbound hfin_bound hlim
  have hlint : ∀ n, ∫⁻ ω, F n ω ∂P = P (A n) := fun n => lintegral_indicator_one (hAmeas n)
  simp_rw [hlint] at hconv
  have hconv' : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by simpa using hconv
  have hev_lt : ∀ᶠ n in atTop, P (A n) < c := hconv' (Iio_mem_nhds hc)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev_lt
  exact (not_lt_of_ge (ht_mem n).2) (hn n le_rfl)

end Metric

end FixedJumps

/-- [kallenberg2021], Theorem 23.9 (i): a càdlàg process `Z` is almost surely continuous at every
fixed time outside a countable set. So the times with `Z t = Z (t-)` almost surely form a dense set,
and the sets `A` of `tendstoInDistribution_cadlagMap_iff` exist. -/
theorem countable_setOf_not_ae_continuousAt {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {Z : Ω → CadlagMap ℝ≥0 S} (hZ : AEMeasurable Z P) :
    {t : ℝ≥0 | ¬ ∀ᵐ ω ∂P, ContinuousAt (Z ω) t}.Countable := by
  classical
  let metricSpaceS : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let Z' : Ω → CadlagMap ℝ≥0 S := hZ.mk Z
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hZeq : Z =ᵐ[P] Z' := hZ.ae_eq_mk
  have hset : {t : ℝ≥0 | ¬ ∀ᵐ ω ∂P, ContinuousAt (Z ω) t} =
      {t : ℝ≥0 | ¬ ∀ᵐ ω ∂P, ContinuousAt (Z' ω) t} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    have hcont : (∀ᵐ ω ∂P, ContinuousAt (Z ω) t) ↔ (∀ᵐ ω ∂P, ContinuousAt (Z' ω) t) := by
      constructor
      · intro h
        filter_upwards [hZeq, h] with ω hω hc
        rwa [hω] at hc
      · intro h
        filter_upwards [hZeq.symm, h] with ω hω hc
        rwa [hω] at hc
    exact not_congr hcont
  rw [hset]
  let b : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let c : ℕ → ℝ≥0∞ := fun l => (((l + 1 : ℕ) : ℝ≥0∞))⁻¹
  have hb_pos : ∀ k, 0 < b k := fun k => by
    dsimp [b]
    positivity
  have hc_pos : ∀ l, 0 < c l := fun l => by
    dsimp [c]
    exact ENNReal.inv_pos.2 (by simp)
  let A : ℝ≥0 → ℕ → Set Ω := fun t k =>
    {ω | b k < dist (Function.leftLim (Z' ω) t) (Z' ω t)}
  let B : ℕ → ℕ → ℕ → Set ℝ≥0 := fun N k l =>
    {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ c l ≤ P (A t k)}
  let Bad : Set ℝ≥0 := {0} ∪ ⋃ N : ℕ, ⋃ k : ℕ, ⋃ l : ℕ, B N k l
  have hBad_countable : Bad.Countable := by
    refine Set.Countable.union (Set.countable_singleton 0) ?_
    refine Set.countable_iUnion (fun N => ?_)
    refine Set.countable_iUnion (fun k => ?_)
    refine Set.countable_iUnion (fun l => ?_)
    exact (FixedJumps.finite_setOf_measure_ge hZ' N (hb_pos k) (hc_pos l)).countable
  refine hBad_countable.mono ?_
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    exact Set.mem_union_left _ (Set.mem_singleton _)
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    by_contra hnotBad
    have hcont : ∀ᵐ ω ∂P, ContinuousAt (Z' ω) t := by
      obtain ⟨N, hNreal⟩ := exists_nat_ge (t : ℝ)
      have hN : t ≤ (N : ℝ≥0) := by exact_mod_cast hNreal
      have ht_notB : ∀ N k l, t ∉ B N k l := by
        intro N k l hmem
        apply hnotBad
        refine Set.mem_union_right _ ?_
        refine Set.mem_iUnion.2 ⟨N, ?_⟩
        refine Set.mem_iUnion.2 ⟨k, ?_⟩
        exact Set.mem_iUnion.2 ⟨l, hmem⟩
      have hmeasure_zero : ∀ k : ℕ, P (A t k) = 0 := by
        intro k
        by_contra hne
        have hpos : 0 < P (A t k) := pos_iff_ne_zero.2 hne
        have hc_tend : Tendsto c atTop (𝓝 0) := by
          simpa [c, Function.comp_def] using
            ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        have hev : ∀ᶠ l in atTop, c l < P (A t k) := hc_tend (Iio_mem_nhds hpos)
        obtain ⟨l, hl⟩ := eventually_atTop.1 hev
        have hnotle : ¬ c l ≤ P (A t k) := by
          intro hle
          exact ht_notB N k l ⟨hN, hle⟩
        exact hnotle (hl l le_rfl).le
      have hUnion : {ω | 0 < dist (Function.leftLim (Z' ω) t) (Z' ω t)} = ⋃ k : ℕ, A t k := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hpos
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
          exact ⟨k, by simpa [A, b] using hk⟩
        · rintro ⟨k, hk⟩
          exact lt_trans (hb_pos k) hk
      have hjump0 : P {ω | 0 < dist (Function.leftLim (Z' ω) t) (Z' ω t)} = 0 := by
        rw [hUnion]
        exact measure_iUnion_null (fun k => hmeasure_zero k)
      rw [ae_iff]
      have hEqSet : {ω | ¬ ContinuousAt (Z' ω) t} =
          {ω | 0 < dist (Function.leftLim (Z' ω) t) (Z' ω t)} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [FixedJumps.continuousAt_iff_leftLim_eq htpos]
        exact (dist_pos).symm
      rw [hEqSet]
      exact hjump0
    exact ht hcont

end Kallenberg.Internal.FunctionalConvergence
