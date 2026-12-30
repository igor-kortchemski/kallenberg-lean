/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
import Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Kallenberg.Internal.Measure.TotalVariation
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Group.Measure

/-! # Auxiliary results: Uniform escape from bounded sets

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology
open scoped ProbabilityTheory

namespace Kallenberg.Internal.ParticleSystems.SmallArrivals

variable {d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Uniform escape from bounded sets: if a sequence of probability measures `ν n` on `ℝ^d`,
`d ≥ 1`, is weakly asymptotically invariant with respect to Lebesgue measure, or asymptotically
invariant, then the mass of every bounded measurable set translated by `x` tends to zero
uniformly in `x`. -/
theorem escape [NeZero d] {ν : ℕ → Measure D} [∀ n, IsProbabilityMeasure (ν n)]
    (h : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop ∨
      Measure.IsAsymptoticallyInvariant ν atTop)
    {B : Set D} (hm : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ⨆ x : D, ν n ((x + ·) ⁻¹' B)) atTop (𝓝 0) := by
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_ball (0 : D)).1 hb
  let σ : Measure D := ProbabilityTheory.cond volume (Metric.ball (0 : D) 1)
  have hball1_pos : volume (Metric.ball (0 : D) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : D) one_pos).ne'
  have hball1_top : volume (Metric.ball (0 : D) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hσ_prob : IsProbabilityMeasure σ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hball1_pos hball1_top
  let A : ℕ → Measure D := fun n ↦ ν n ∗ σ
  have hA_inv : Measure.IsAsymptoticallyInvariant A atTop := by
    rcases h with hw | hs
    · exact hw.2 σ inferInstance ProbabilityTheory.cond_absolutelyContinuous
    · exact Kallenberg.Internal.ErgodicTheory.isAsymptoticallyInvariant_conv_right hs σ
  have hunion : (⋃ m : ℕ, Metric.ball (0 : D) (m : ℝ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact Set.mem_iUnion.2 ⟨m, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hm⟩
  have hvol_univ : volume (Set.univ : Set D) = ∞ :=
    measure_univ_of_isAddLeftInvariant volume
  have hvol_ball :
      Tendsto (fun m : ℕ ↦ volume (Metric.ball (0 : D) (m : ℝ))) atTop (𝓝 ∞) := by
    have hmono : Monotone (fun m : ℕ ↦ Metric.ball (0 : D) (m : ℝ)) := fun a b hab ↦
      Metric.ball_subset_ball (Nat.cast_le.2 hab)
    have h' := tendsto_measure_iUnion_atTop (μ := volume)
      (s := fun m : ℕ ↦ Metric.ball (0 : D) (m : ℝ)) hmono
    rwa [hunion, hvol_univ] at h'
  have hc_top : volume (Metric.ball (0 : D) (R + 1)) ≠ ∞ := measure_ball_lt_top.ne
  refine Kallenberg.Internal.Measure.tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  by_cases hδtop : δ = ∞
  · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩
    simp [hδtop]
  · have hquot_top : volume (Metric.ball (0 : D) (R + 1)) / δ < ∞ :=
      ENNReal.div_lt_top hc_top hδ.ne'
    have hev : ∀ᶠ m : ℕ in atTop,
        volume (Metric.ball (0 : D) (R + 1)) / δ <
          volume (Metric.ball (0 : D) (m : ℝ)) :=
      hvol_ball.eventually (lt_mem_nhds hquot_top)
    obtain ⟨m, hmlt, hm1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    let v : ℝ≥0∞ := volume (Metric.ball (0 : D) (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hv0 : v ≠ 0 := (Metric.measure_ball_pos volume (0 : D) hm_pos).ne'
    have hvtop : v ≠ ∞ := measure_ball_lt_top.ne
    let τ : Measure D := ProbabilityTheory.cond volume (Metric.ball (0 : D) (m : ℝ))
    have hτ_prob : IsProbabilityMeasure τ :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv0 hvtop
    have hτ_apply (t : Set D) :
        τ t = v⁻¹ * volume (Metric.ball (0 : D) (m : ℝ) ∩ t) := by
      dsimp only [τ, v]
      rw [ProbabilityTheory.cond_apply measurableSet_ball]
    have hC_le : volume (Metric.ball (0 : D) (R + 1)) / v ≤ δ := by
      refine ENNReal.div_le_of_le_mul ?_
      calc volume (Metric.ball (0 : D) (R + 1))
          = (volume (Metric.ball (0 : D) (R + 1)) / δ) * δ :=
            (ENNReal.div_mul_cancel hδ.ne' hδtop).symm
        _ ≤ v * δ := by gcongr
        _ = δ * v := mul_comm _ _
    refine ⟨fun n ↦ etvDist (A n) (A n ∗ τ),
      Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv A hA_inv τ,
      Eventually.of_forall fun n ↦ ?_⟩
    have hbound : ∀ x : D, ν n ((x + ·) ⁻¹' B) ≤
        etvDist (A n) (A n ∗ τ) + δ := by
      intro x
      have h1 : ν n ((x + ·) ⁻¹' B) ≤ A n ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) := by
        refine Kallenberg.Internal.Measure.apply_le_conv_apply (ν n) σ
          (hm.preimage (measurable_const_add x))
          (measurableSet_ball.preimage (measurable_const_add x)) ?_
        intro w hw
        filter_upwards [ProbabilityTheory.ae_cond_mem (μ := volume)
          (s := Metric.ball (0 : D) 1) measurableSet_ball] with y hy
        have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hxw : ‖x + w‖ < R := by
          have : x + w ∈ Metric.ball (0 : D) R := hBR hw
          simpa [Metric.mem_ball, dist_zero_right] using this
        change x + (w + y) ∈ Metric.ball (0 : D) (R + 1)
        rw [Metric.mem_ball, dist_zero_right, ← add_assoc]
        calc ‖(x + w) + y‖ ≤ ‖x + w‖ + ‖y‖ := norm_add_le _ _
          _ < R + 1 := by linarith
      have h2 : A n ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) ≤
          (A n ∗ τ) ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) +
            etvDist (A n) (A n ∗ τ) :=
        Kallenberg.Internal.Measure.apply_le_add_etvDist
          (measurableSet_ball.preimage (measurable_const_add x))
      have h3 : (A n ∗ τ) ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) ≤
          volume (Metric.ball (0 : D) (R + 1)) / v := by
        have hE : MeasurableSet ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) :=
          measurableSet_ball.preimage (measurable_const_add x)
        rw [Kallenberg.Internal.Measure.conv_apply_eq_lintegral_left (A n) τ hE]
        calc ∫⁻ w, τ ((fun y ↦ w + y) ⁻¹' ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1))) ∂(A n)
            ≤ ∫⁻ _, volume (Metric.ball (0 : D) (R + 1)) / v ∂(A n) := by
              refine lintegral_mono fun w ↦ ?_
              rw [hτ_apply]
              calc v⁻¹ * volume (Metric.ball (0 : D) (m : ℝ) ∩
                      ((fun y : D ↦ w + y) ⁻¹' ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1))))
                  ≤ v⁻¹ * volume ((fun y : D ↦ w + y) ⁻¹'
                      ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1))) := by
                    gcongr
                    exact Set.inter_subset_right
                _ = v⁻¹ * volume (Metric.ball (0 : D) (R + 1)) := by
                    congr 1
                    have hset : (fun y : D ↦ w + y) ⁻¹'
                          ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) =
                        (fun y : D ↦ (x + w) + y) ⁻¹' Metric.ball (0 : D) (R + 1) := by
                      ext y
                      change x + (w + y) ∈ Metric.ball (0 : D) (R + 1) ↔
                        (x + w) + y ∈ Metric.ball (0 : D) (R + 1)
                      rw [add_assoc]
                    rw [hset, measure_preimage_add]
                _ = volume (Metric.ball (0 : D) (R + 1)) / v := by
                    rw [div_eq_mul_inv, mul_comm]
          _ = volume (Metric.ball (0 : D) (R + 1)) / v := by
              rw [lintegral_const, measure_univ, mul_one]
      calc ν n ((x + ·) ⁻¹' B)
          ≤ (A n ∗ τ) ((x + ·) ⁻¹' Metric.ball (0 : D) (R + 1)) +
              etvDist (A n) (A n ∗ τ) := le_trans h1 h2
        _ ≤ volume (Metric.ball (0 : D) (R + 1)) / v + etvDist (A n) (A n ∗ τ) := by gcongr
        _ ≤ δ + etvDist (A n) (A n ∗ τ) := by gcongr
        _ = etvDist (A n) (A n ∗ τ) + δ := add_comm _ _
    exact iSup_le hbound

end Kallenberg.Internal.ParticleSystems.SmallArrivals
