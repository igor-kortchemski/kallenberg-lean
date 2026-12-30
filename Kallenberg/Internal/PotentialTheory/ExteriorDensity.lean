/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.PotentialTheory.DynkinFormula
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Auxiliary results: Immediate exit at almost every exterior point

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- A lower bound for the Gaussian density at time `ρ ^ 2` on the closed ball of radius `ρ`. -/
private lemma brownianDensity_ge_of_mem_closedBall {d : ℕ} {ρ : ℝ≥0} (hρ : 0 < ρ)
    {y z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.closedBall y (ρ : ℝ)) :
    ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) ≤
      brownianDensity d (ρ ^ 2) (y - z) := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := hρ
  rw [brownianDensity]
  apply ENNReal.ofReal_le_ofReal
  have hnorm : ‖y - z‖ ≤ (ρ : ℝ) := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hz
  have hsq : ‖y - z‖ ^ 2 ≤ (ρ : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (y - z), hnorm]
  have hexp : Real.exp (-(1 / 2)) ≤
      Real.exp (-‖y - z‖ ^ 2 / (2 * ((ρ ^ 2 : ℝ≥0) : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, NNReal.coe_pow]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hrpow_nonneg : 0 ≤ (2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) :=
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ))
      (-(d : ℝ) / 2)).le
  exact mul_le_mul_of_nonneg_left hexp hrpow_nonneg

/-- Cancellation of the powers of `ρ` between the Gaussian density at time `ρ ^ 2` and the
Lebesgue measure of a closed ball of radius `ρ`. -/
private lemma density_scaling_coeff {d : ℕ} {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
        ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ρ : ℝ) ^ d)) =
      ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := hρ
  have hreal : ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
        ((ρ : ℝ) ^ d) = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2)) := by
    have h1 : (2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((ρ : ℝ) ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [NNReal.coe_pow, ← Real.mul_rpow (by positivity) (sq_nonneg (ρ : ℝ))]
    have h2 : ((ρ : ℝ) ^ 2) ^ (-(d : ℝ) / 2) = (ρ : ℝ) ^ (-(d : ℝ)) := by
      calc ((ρ : ℝ) ^ 2) ^ (-(d : ℝ) / 2)
          = ((ρ : ℝ) ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) := by rw [Real.rpow_two]
        _ = (ρ : ℝ) ^ ((2 : ℝ) * (-(d : ℝ) / 2)) := by rw [← Real.rpow_mul hρ0.le]
        _ = (ρ : ℝ) ^ (-(d : ℝ)) := by ring_nf
    have h3 : (ρ : ℝ) ^ (-(d : ℝ)) * (ρ : ℝ) ^ d = 1 := by
      rw [← Real.rpow_natCast (ρ : ℝ) d, ← Real.rpow_add hρ0]
      have hzero : -(d : ℝ) + (d : ℝ) = 0 := by ring
      rw [hzero, Real.rpow_zero]
    calc ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
          ((ρ : ℝ) ^ d)
        = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (((ρ : ℝ) ^ 2) ^ (-(d : ℝ) / 2) * (ρ : ℝ) ^ d) *
            Real.exp (-(1 / 2)) := by
          rw [h1]
          ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2)) := by
          rw [h2, h3]
          ring
  have hhalf : ENNReal.ofReal (2⁻¹) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hprod : ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) *
      Real.exp (-(1 / 2))) * ENNReal.ofReal ((ρ : ℝ) ^ d) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity), hreal]
  calc ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
        ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ρ : ℝ) ^ d))
      = (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) *
          Real.exp (-(1 / 2))) * ENNReal.ofReal ((ρ : ℝ) ^ d)) := by ring
    _ = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) := by
          rw [hprod]
    _ = ENNReal.ofReal (2⁻¹) * ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) := by
          rw [hhalf]
    _ = ENNReal.ofReal (2⁻¹ * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2)))) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    _ = ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) := by ring_nf

/-- If a closed ball of radius `ρ` has at least half of its mass in `Dᶜ`, then at time `ρ ^ 2`
the probability of being in `Dᶜ` is bounded below by a strictly positive constant independent
of `ρ`. -/
private lemma measure_eval_mem_compl_ge {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {y : EuclideanSpace ℝ (Fin d)} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hdens : (1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (ρ : ℝ)) ≤
      volume (Dᶜ ∩ Metric.closedBall y (ρ : ℝ))) :
    ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      Q y {ω | ω.1 (ρ ^ 2) ∈ Dᶜ} := by
  have hρ2 : (0 : ℝ≥0) < ρ ^ 2 := pow_pos hρ 2
  have hmeasA : MeasurableSet (Dᶜ : Set (EuclideanSpace ℝ (Fin d))) := hD.isClosed_compl.measurableSet
  have heval_meas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 (ρ ^ 2) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (ρ ^ 2)
  have hset_meas : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 (ρ ^ 2) ∈ Dᶜ} :=
    hmeasA.preimage heval_meas
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := (Dᶜ).indicator (fun _ => (1 : ℝ≥0∞))
  have hg_meas : Measurable g := measurable_one.indicator hmeasA
  have hleft : ∫⁻ ω, g (ω.1 (ρ ^ 2)) ∂Q y =
      Q y {ω | ω.1 (ρ ^ 2) ∈ Dᶜ} := by
    rw [← lintegral_indicator_one hset_meas]
    apply lintegral_congr
    intro ω
    by_cases hω : ω.1 (ρ ^ 2) ∈ Dᶜ <;> simp [g, Set.indicator, hω]
  have hright : ∫⁻ z, brownianDensity d (ρ ^ 2) (y - z) * g z ∂volume =
      ∫⁻ z in Dᶜ, brownianDensity d (ρ ^ 2) (y - z) ∂volume := by
    rw [← lintegral_indicator hmeasA]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ Dᶜ <;> simp [g, Set.indicator, hz]
  have hdensity_meas : Measurable (fun z => brownianDensity d (ρ ^ 2) (y - z)) :=
    (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d (ρ ^ 2)).comp
      (measurable_const.sub measurable_id)
  calc ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      = ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
          ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ρ : ℝ) ^ d)) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [density_scaling_coeff hρ]
    _ = ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
          ((1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (ρ : ℝ))) := by
          have hvol : ENNReal.ofReal ((ρ : ℝ) ^ d) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
              volume (Metric.closedBall y (ρ : ℝ)) := by
            have h := addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin d))) y
              (hρ.le : (0 : ℝ) ≤ (ρ : ℝ))
            rw [finrank_euclideanSpace_fin] at h
            exact h.symm
          calc ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) *
                Real.exp (-(1 / 2))) * ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((ρ : ℝ) ^ d)) *
                  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
              = ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) *
                  Real.exp (-(1 / 2))) * ((1 / 2 : ℝ≥0∞) * (ENNReal.ofReal ((ρ : ℝ) ^ d) *
                    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) := by ring
            _ = ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) *
                  Real.exp (-(1 / 2))) * ((1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (ρ : ℝ))) := by
                  rw [hvol]
    _ ≤ ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
          volume (Dᶜ ∩ Metric.closedBall y (ρ : ℝ)) := by
          exact mul_le_mul_right hdens _
    _ = ∫⁻ z in Dᶜ ∩ Metric.closedBall y (ρ : ℝ),
          ENNReal.ofReal ((2 * Real.pi * ((ρ ^ 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Dᶜ ∩ Metric.closedBall y (ρ : ℝ), brownianDensity d (ρ ^ 2) (y - z) ∂volume := by
          apply setLIntegral_mono hdensity_meas
          intro z hz
          exact brownianDensity_ge_of_mem_closedBall hρ hz.2
    _ ≤ ∫⁻ z in Dᶜ, brownianDensity d (ρ ^ 2) (y - z) ∂volume :=
          lintegral_mono_set (s := Dᶜ ∩ Metric.closedBall y (ρ : ℝ)) (t := Dᶜ) Set.inter_subset_left
    _ = ∫⁻ z, brownianDensity d (ρ ^ 2) (y - z) * g z ∂volume := by
          rw [← hright]
    _ = ∫⁻ ω, g (ω.1 (ρ ^ 2)) ∂Q y := by
          rw [← lintegral_brownianFamily_eval hQ hρ2 (g := g) hg_meas y]
    _ = Q y {ω | ω.1 (ρ ^ 2) ∈ Dᶜ} := hleft

namespace ExteriorDensity

/-- Almost every point in the complement of an open set `D` is irregular for Brownian motion:
under `Q y`, the exit time from `D` is almost surely zero. -/
theorem immediate {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ∀ᵐ y ∂volume.restrict Dᶜ, ∀ᵐ ω ∂Q y, domainExitTime D ω = 0 := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let ρ : ℕ → ℝ≥0 := fun n => ⟨δ n, by unfold δ; positivity⟩
  let t : ℕ → ℝ≥0 := fun n => ρ n ^ 2
  have hδ_lim : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards with n
      exact div_pos one_pos (by positivity)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by unfold δ; positivity
  have hρ_pos : ∀ n, 0 < ρ n := fun n => by
    change 0 < (⟨δ n, _⟩ : ℝ≥0)
    exact hδ_pos n
  have hρ_coe : ∀ n, ((ρ n : ℝ≥0) : ℝ) = δ n := fun n => rfl
  have ht_pos : ∀ n, 0 < t n := fun n => pow_pos (hρ_pos n) 2
  have ht_coe : ∀ n, ((t n : ℝ≥0) : ℝ) = (δ n) ^ 2 := fun n => by
    change (((ρ n) ^ 2 : ℝ≥0) : ℝ) = (δ n) ^ 2
    rw [NNReal.coe_pow, hρ_coe n]
  have hmono : Antitone t := by
    intro m n hmn
    have hρ_le : ρ n ≤ ρ m := by
      change δ n ≤ δ m
      unfold δ
      refine one_div_le_one_div_of_le ?_ ?_
      · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      · exact_mod_cast Nat.add_le_add_right hmn 1
    exact pow_le_pow_left₀ zero_le hρ_le 2
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (EuclideanSpace ℝ (Fin d))) Dᶜ (1 : ℝ)] with y hy
  have hδ_mem : ∀ᶠ n in atTop, y ∈ Metric.closedBall y (1 * δ n) := by
    filter_upwards with n
    rw [Metric.mem_closedBall, dist_self, one_mul]
    exact (hδ_pos n).le
  have hratio : Tendsto (fun n => volume (Dᶜ ∩ Metric.closedBall y (δ n)) /
      volume (Metric.closedBall y (δ n))) atTop (𝓝 (1 : ℝ≥0∞)) :=
    hy (ι := ℕ) (l := atTop) (fun _ : ℕ => y) δ hδ_lim hδ_mem
  have hevent : ∀ᶠ n in atTop,
      (1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (δ n)) <
        volume (Dᶜ ∩ Metric.closedBall y (δ n)) := by
    filter_upwards [hratio.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))]
      with n hn
    have hbpos : 0 < volume (Metric.closedBall y (δ n)) := by
      have hball : 0 < volume (Metric.ball y (δ n)) :=
        Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self (hδ_pos n)⟩
      exact lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall)
    have hbtop : volume (Metric.closedBall y (δ n)) ≠ ⊤ :=
      (measure_closedBall_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (x := y) (r := δ n)).ne
    have hratio_mul : (volume (Dᶜ ∩ Metric.closedBall y (δ n)) /
        volume (Metric.closedBall y (δ n))) * volume (Metric.closedBall y (δ n)) =
        volume (Dᶜ ∩ Metric.closedBall y (δ n)) :=
      ENNReal.div_mul_cancel hbpos.ne' hbtop
    have hlt := ENNReal.mul_lt_mul_left hbpos.ne' hbtop hn
    rwa [hratio_mul] at hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  let c : ℝ≥0∞ := ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) *
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc_pos : 0 < c := by
    have hcoeff_pos : 0 < 2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2)) := by
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      positivity
    have hcoeff_enn : 0 < ENNReal.ofReal (2⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2))) :=
      ENNReal.ofReal_pos.mpr hcoeff_pos
    have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hV_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.mul_pos hcoeff_enn.ne' hV_pos.ne'
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    fun n => {ω | domainExitTime D ω ≤ (t n : WithTop ℝ≥0)}
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    have hstop := isStoppingTime_domainExitTime hD (t n)
    exact (Filtration.pathRightCont Continuous).le (t n) _ hstop
  have hAnti : Antitone A := by
    intro m n hmn ω hω
    exact hω.trans (WithTop.coe_le_coe.2 (hmono hmn))
  have hA_ge : ∀ n, c ≤ Q y (A n) := by
    have hproj : ∀ n, {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 (t n) ∈ Dᶜ} ⊆ A n := by
      intro n ω hω
      have hnotlt : ¬ ((t n : WithTop ℝ≥0) < domainExitTime D ω) := fun hlt =>
        hω (domainExitTime_mem_of_lt ω (ht_pos n) hlt)
      exact le_of_not_gt hnotlt
    have hgeN : ∀ n ≥ N, c ≤ Q y (A n) := by
      intro n hn
      have hdens_n : (1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (δ n)) ≤
          volume (Dᶜ ∩ Metric.closedBall y (δ n)) := (hN n hn).le
      have hmain := measure_eval_mem_compl_ge hQ hD (hρ_pos n) (by
        change (1 / 2 : ℝ≥0∞) * volume (Metric.closedBall y (δ n)) ≤
          volume (Dᶜ ∩ Metric.closedBall y (δ n))
        exact hdens_n)
      exact hmain.trans (measure_mono (hproj n))
    intro n
    by_cases hn : N ≤ n
    · exact hgeN n hn
    · have hNn : n ≤ N := le_of_not_ge hn
      exact (hgeN N le_rfl).trans (measure_mono (hAnti hNn))
  have hInter : ⋂ n, A n = {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = 0} := by
    ext ω
    constructor
    · intro hω
      have hle : ∀ n : ℕ, domainExitTime D ω ≤ (t n : WithTop ℝ≥0) :=
        fun n => Set.mem_iInter.mp hω n
      by_contra hne
      have hne' : domainExitTime D ω ≠ 0 := by simpa using hne
      rcases WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hle 0)) with ⟨a, ha⟩
      have ha_lt : (0 : ℝ≥0) < a := by
        by_contra hle0
        have ha0 : a = 0 := le_antisymm (le_of_not_gt hle0) zero_le
        exact hne' (by rw [← ha, ha0]; rfl)
      have ht_lim : Tendsto (fun n : ℕ => (t n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ)) := hδ_lim.mono_right nhdsWithin_le_nhds
        have hsq : Tendsto (fun n : ℕ => (δ n) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hδ0.pow 2
        simpa [ht_coe] using hsq
      have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_lt
      obtain ⟨n, hn⟩ := (ht_lim.eventually (isOpen_Iio.mem_nhds ha_real)).exists
      have hlt : (t n : WithTop ℝ≥0) < (a : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe]
        exact_mod_cast hn
      have hge : (a : WithTop ℝ≥0) ≤ (t n : WithTop ℝ≥0) := by
        rw [ha]
        exact hle n
      exact not_lt_of_ge hge hlt
    · intro hω
      rw [Set.mem_iInter]
      intro n
      have hω' : domainExitTime D ω = 0 := by simpa using hω
      change domainExitTime D ω ≤ (t n : WithTop ℝ≥0)
      rw [hω']
      exact WithTop.coe_nonneg.2 zero_le
  have hQprob : IsProbabilityMeasure (Q y) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure y
  have hInter_pos : 0 < Q y {ω | domainExitTime D ω = 0} := by
    rw [← hInter]
    have hci := (hAnti.measure_iInter (μ := Q y)
      (fun n => (hA_meas n).nullMeasurableSet) ⟨0, measure_lt_top (Q y) (A 0) |>.ne⟩)
    rw [hci]
    exact hc_pos.trans_le (le_iInf hA_ge)
  have hzeroone := measure_domainExitTime_eq_zero_eq_zero_or_one hQ hD y
  have hEqOne : Q y {ω | domainExitTime D ω = 0} = 1 := by
    rcases hzeroone with h0 | h1
    · exact absurd h0 (hInter_pos.ne')
    · exact h1
  rw [ae_iff]
  have hset_meas : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = 0} := by
    have h0 : MeasurableSet[Filtration.pathRightCont Continuous 0] {ω | domainExitTime D ω = 0} := by
      have hEq : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = 0} =
          {ω | domainExitTime D ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} :=
        Set.ext fun ω => (nonpos_iff_eq_zero (a := domainExitTime D ω)).symm
      rw [hEq]
      exact isStoppingTime_domainExitTime hD 0
    exact (Filtration.pathRightCont Continuous).le 0 _ h0
  rw [show {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ¬ domainExitTime D ω = 0} =
      {ω | domainExitTime D ω = 0}ᶜ from rfl]
  rw [measure_compl hset_meas (measure_lt_top (Q y) _).ne, hEqOne]
  simp

end ExteriorDensity

end Kallenberg.Internal.PotentialTheory
