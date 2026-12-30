/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.BrownianCalculus.PlanarMaps
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Transience and finite lifetimes

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The last exit time from `K` before the exit from `D` does not exceed the exit time from `D`. -/
private lemma lastExitTime_le_domainExitTime {E : Type*} [TopologicalSpace E] (D K : Set E) (ω : ContinuousPath E) :
    lastExitTime D K ω ≤ domainExitTime D ω := by
  unfold lastExitTime
  refine sSup_le ?_
  rintro x ⟨t, ⟨ht, -⟩, rfl⟩
  exact ht.le

/-- If a path does not visit `K` at any time at or after `T`, then its last exit time from `K` is at
most `T`. -/
private lemma lastExitTime_le_of_forall_notMem {E : Type*} [TopologicalSpace E] {D K : Set E}
    (ω : ContinuousPath E) {T : ℝ≥0} (hT : ∀ t : ℝ≥0, T ≤ t → ω.1 t ∉ K) :
    lastExitTime D K ω ≤ (T : WithTop ℝ≥0) := by
  unfold lastExitTime
  refine sSup_le ?_
  rintro x ⟨t, ⟨-, htK⟩, rfl⟩
  by_contra hle
  have hlt : (T : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := lt_of_not_ge hle
  exact hT t (WithTop.coe_lt_coe.1 hlt).le htK

/-- If every point of `D` started from exits `D` almost surely, then so does every starting point,
even one outside `D`: a path with infinite exit time is in `D` at time `1`, and shifting by `1`
preserves an infinite exit time. -/
private lemma ae_domainExitTime_lt_top_of_forall_mem
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hfin : ∀ y ∈ D, ∀ᵐ ω ∂Q y, domainExitTime D ω < ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | ω.1 0 ∈ D ∧ domainExitTime D ω = ⊤}
  have hAeval : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ D} :=
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (0 : ℝ≥0)) hD.measurableSet
  have hAexit : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = ⊤} :=
    (measurable_domainExitTime hD) (measurableSet_singleton ⊤)
  have hA : MeasurableSet A := hAeval.inter hAexit
  have hzero : ∀ y : EuclideanSpace ℝ (Fin d), Q y A = 0 := by
    intro y
    rw [measure_eq_zero_iff_ae_notMem]
    by_cases hy : y ∈ D
    · filter_upwards [hfin y hy] with ω hlt hmem
      exact (ne_of_lt hlt) hmem.2
    · filter_upwards [hT.ae_eval_zero y] with ω h0 hmem
      exact hy (h0 ▸ hmem.1)
  have hξ : Measurable (A.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) :=
    measurable_one.indicator hA
  have hshift := hT.lintegral_shift x 1 hξ
  have hsh : Measurable (ContinuousPath.shift (1 : ℝ≥0) :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hpre : MeasurableSet (ContinuousPath.shift (1 : ℝ≥0) ⁻¹' A) := hsh hA
  have hcomp : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (A.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) (ω.shift 1)) =
      (ContinuousPath.shift (1 : ℝ≥0) ⁻¹' A).indicator
        (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
    funext ω
    rfl
  have hrhs : (∫⁻ ω, ∫⁻ ω',
      (A.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) ω' ∂Q (ω.1 1) ∂Q x) = 0 := by
    have hinner : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
        ∫⁻ ω', (A.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) ω' ∂Q (ω.1 1) = 0 := by
      intro ω
      rw [lintegral_indicator_one hA, hzero (ω.1 1)]
    simp [hinner]
  have hprezero : Q x (ContinuousPath.shift (1 : ℝ≥0) ⁻¹' A) = 0 := by
    rw [hcomp, lintegral_indicator_one hpre] at hshift
    rw [hshift, hrhs]
  have hmono : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = ⊤} ⊆
      ContinuousPath.shift (1 : ℝ≥0) ⁻¹' A := by
    intro ω hζ
    refine ⟨?_, ?_⟩
    · change ω.1 (0 + 1) ∈ D
      have hmem : ω.1 1 ∈ D :=
        domainExitTime_mem_of_lt ω (by norm_num) (by rw [hζ]; exact WithTop.coe_lt_top 1)
      simpa using hmem
    · have heq := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift 1 ω
        (by rw [hζ]; exact WithTop.coe_lt_top 1)
      rw [hζ] at heq
      exact WithTop.coe_add_eq_top_iff.mp heq.symm
  have hle : Q x {ω | domainExitTime D ω = ⊤} ≤
      Q x (ContinuousPath.shift (1 : ℝ≥0) ⁻¹' A) := measure_mono hmono
  rw [hprezero] at hle
  have hzero_exit : Q x {ω | domainExitTime D ω = ⊤} = 0 := le_antisymm hle zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero_exit] with ω hω
  exact lt_top_iff_ne_top.mpr hω

/-- Check of `lastExitTime`: if `D` is Greenian and `K` compact, the last exit time is finite almost
surely, from every starting point. For `d ≥ 3` and `D = ℝ^d` this is the transience of Brownian
motion. -/
theorem ae_lastExitTime_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, lastExitTime D K ω < ⊤ := by
  by_cases hd : 3 ≤ d
  · have hprob : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    have hlim : ∀ᵐ ω ∂Q x, Tendsto (fun t ↦ ‖ω.1 t - x‖) atTop atTop :=
      @Kallenberg.ae_tendsto_norm_brownian_atTop _ _ (Q x) hprob _ hd _ (hQ x)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    filter_upwards [hlim] with ω hω
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hω.eventually (eventually_gt_atTop (R + ‖x‖)))
    refine lt_of_le_of_lt (lastExitTime_le_of_forall_notMem (D := D) (K := K) ω ?_) (WithTop.coe_lt_top T)
    intro t ht hmemK
    have hk_norm : ‖ω.1 t‖ ≤ R := by
      have hk : dist (ω.1 t) (0 : EuclideanSpace ℝ (Fin d)) ≤ R :=
        Metric.mem_closedBall.1 (hR hmemK)
      simpa [dist_eq_norm] using hk
    have hdist : ‖ω.1 t - x‖ ≤ R + ‖x‖ := by
      calc
        ‖ω.1 t - x‖ ≤ ‖ω.1 t‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R + ‖x‖ := add_le_add hk_norm le_rfl
    exact not_lt_of_ge hdist (hT t ht)
  · have hfin_ae : ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
      rcases hG with hdG | hfin
      · exact absurd hdG hd
      · exact ae_domainExitTime_lt_top_of_forall_mem hQ hD hfin x
    filter_upwards [hfin_ae] with ω hω
    exact lt_of_le_of_lt (lastExitTime_le_domainExitTime D K ω) hω

end Kallenberg.Internal.PotentialTheory
