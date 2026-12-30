/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Bounded

/-! # Auxiliary results: Free domination and recurrence

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section GaussianPotential

variable {d : ℕ}

/-- In dimension at most two, the zero-potential density of Brownian motion is infinite everywhere.
-/
theorem FreeComparison.brownianPotentialDensity_zero_eq_top (hd : d ≤ 2) (z : EuclideanSpace ℝ (Fin d)) :
    brownianPotentialDensity d 0 z = ⊤ := by
  set p : ℝ := -(d : ℝ) / 2 with hp_def
  set C : ℝ := (2 * Real.pi) ^ p * Real.exp (-‖z‖ ^ 2 / 2) with hC_def
  have hCpos : 0 < C := by
    rw [hC_def]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) p) (Real.exp_pos _)
  have hbound (t : ℝ) (ht : 1 < t) :
      ENNReal.ofReal (C * t ^ p) ≤ brownianDensity d t.toNNReal z := by
    have ht0 : 0 < t := by linarith
    have hcoet : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0.le
    have h1 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) = (2 * Real.pi) ^ p * t ^ p := by
      rw [← hp_def]
      exact Real.mul_rpow (by positivity) ht0.le
    have h2 : Real.exp (-‖z‖ ^ 2 / 2) ≤ Real.exp (-‖z‖ ^ 2 / (2 * t)) := by
      apply Real.exp_le_exp.mpr
      have hpos : 0 < 2 * t := by positivity
      have hle : ‖z‖ ^ 2 / (2 * t) ≤ ‖z‖ ^ 2 / 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      rw [neg_div, neg_div]
      exact neg_le_neg hle
    have hnonneg : 0 ≤ (2 * Real.pi) ^ p * t ^ p :=
      mul_nonneg (Real.rpow_nonneg (by positivity) p) (Real.rpow_nonneg ht0.le p)
    have hreal : C * t ^ p ≤
        (2 * Real.pi * (t.toNNReal : ℝ)) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / (2 * (t.toNNReal : ℝ))) := by
      rw [hcoet]
      calc
        C * t ^ p = (2 * Real.pi) ^ p * Real.exp (-‖z‖ ^ 2 / 2) * t ^ p := by rw [hC_def]
        _ = (2 * Real.pi) ^ p * t ^ p * Real.exp (-‖z‖ ^ 2 / 2) := by ring
        _ ≤ (2 * Real.pi) ^ p * t ^ p * Real.exp (-‖z‖ ^ 2 / (2 * t)) :=
            mul_le_mul_of_nonneg_left h2 hnonneg
        _ = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t)) := by
            rw [h1]
    unfold brownianDensity
    exact ENNReal.ofReal_le_ofReal hreal
  have hsimp : brownianPotentialDensity d 0 z = ∫⁻ t : ℝ≥0, brownianDensity d t z ∂lebesgueNNReal := by
    unfold brownianPotentialDensity
    simp
  by_contra hne
  have hfin : brownianPotentialDensity d 0 z ≠ ⊤ := hne
  have hlow : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ p) ∂volume ≤
      brownianPotentialDensity d 0 z := by
    rw [hsimp]
    calc
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ p) ∂volume
          ≤ ∫⁻ t in Set.Ioi (1 : ℝ), brownianDensity d t.toNNReal z ∂volume := by
            exact setLIntegral_mono' measurableSet_Ioi (fun t ht => hbound t ht)
      _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), brownianDensity d t.toNNReal z ∂volume := by
            exact lintegral_mono_set (by
              intro t ht
              exact le_of_lt (zero_lt_one.trans (Set.mem_Ioi.mp ht)))
      _ = ∫⁻ t : ℝ≥0, brownianDensity d t z ∂lebesgueNNReal := by
            simpa [Real.toNNReal_coe] using
              (Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral
                (fun t : ℝ => brownianDensity d t.toNNReal z)).symm
  have hlow_ne : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ p) ∂volume ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hlow
  have hcont : ContinuousOn (fun t : ℝ => ENNReal.ofReal (C * t ^ p)) (Set.Ioi (1 : ℝ)) := by
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun t ht => Or.inl (by
      have ht' : (1 : ℝ) < t := Set.mem_Ioi.mp ht
      exact ne_of_gt (zero_lt_one.trans ht')))
  have hint_toReal : IntegrableOn (fun t : ℝ => (ENNReal.ofReal (C * t ^ p)).toReal)
      (Set.Ioi (1 : ℝ)) :=
    integrable_toReal_of_lintegral_ne_top (hcont.aemeasurable measurableSet_Ioi) hlow_ne
  have hint_C : IntegrableOn (fun t : ℝ => C * t ^ p) (Set.Ioi (1 : ℝ)) := by
    refine IntegrableOn.congr_fun hint_toReal (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have hnonneg : 0 ≤ C * t ^ p := mul_nonneg hCpos.le (Real.rpow_nonneg ht0.le p)
    exact ENNReal.toReal_ofReal hnonneg
  have hint_pow : IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioi (1 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => C⁻¹ * (C * t ^ p)) (Set.Ioi (1 : ℝ)) :=
      (show Integrable (fun t : ℝ => C * t ^ p) (volume.restrict (Set.Ioi (1 : ℝ))) from hint_C).const_mul C⁻¹
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  have hp : -1 ≤ p := by
    have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    rw [hp_def]
    linarith
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := (1 : ℝ)) hp hint_pow

/-- The Green function is dominated by the free zero-potential density. -/
theorem FreeComparison.greenFunction_le_brownianPotentialDensity
    {d : ℕ} (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) :
    greenFunction Q D x y ≤ brownianPotentialDensity d 0 (x - y) := by
  by_cases hy : y ∈ D
  · calc
      greenFunction Q D x y = ∫⁻ t, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal := rfl
      _ ≤ ∫⁻ t, brownianDensity d t (x - y) ∂lebesgueNNReal := by
            refine lintegral_mono fun t => ?_
            rw [← ENNReal.ofReal_toReal (brownianDensity_lt_top d t (x - y)).ne]
            exact ENNReal.ofReal_le_ofReal (killedDensity_le Q D t x y)
      _ = brownianPotentialDensity d 0 (x - y) := by
            unfold brownianPotentialDensity
            simp
  · have hzero : ∀ t : ℝ≥0, killedDensity Q D t x y = 0 := fun t => killedDensity_of_notMem_right x hy
    simp [greenFunction, hzero]

end GaussianPotential

section Comparison

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Proposition 34.32: if the free zero-potential of `ν.restrict D` is bounded for
every bounded domain `D`, then the Green potential of `ν` is bounded for every bounded open set. -/
theorem hasBoundedGreenPotentials_of_brownianPotential_le (hQ : IsBrownianFamily Q)
    (h : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → IsConnected D → Bornology.IsBounded D →
      ∃ C : ℝ≥0, ∀ x, brownianPotential 0 (ν.restrict D) x ≤ C) : HasBoundedGreenPotentials Q ν := by
  -- Use `hQ` as the Brownian-family hypothesis in the proof.
  have _ : IsBrownianFamily Q := hQ
  intro D _ hDbdd
  obtain ⟨R, hDR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin d))).1 hDbdd
  let R' : ℝ := max R 1
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R'
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDB : D ⊆ B := (hDR.trans (Metric.ball_subset_ball (le_max_left _ _)))
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBconn : IsConnected B := Metric.isConnected_ball hR'pos
  have hBbdd : Bornology.IsBounded B := Metric.isBounded_ball
  obtain ⟨C, hC⟩ := h B hBopen hBconn hBbdd
  refine ⟨C, fun x _ => ?_⟩
  have hpt : ∀ y, greenFunction Q D x y ≤ B.indicator (fun y => brownianPotentialDensity d 0 (x - y)) y := by
    intro y
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      exact FreeComparison.greenFunction_le_brownianPotentialDensity Q D x y
    · rw [Set.indicator_of_notMem hyB]
      have hyD : y ∉ D := fun h' => hyB (hDB h')
      have hzero : ∀ t : ℝ≥0, killedDensity Q D t x y = 0 := fun t => killedDensity_of_notMem_right x hyD
      simp [greenFunction, hzero]
  calc
    greenPotential Q D ν x = ∫⁻ y, greenFunction Q D x y ∂ν := rfl
    _ ≤ ∫⁻ y, B.indicator (fun y => brownianPotentialDensity d 0 (x - y)) y ∂ν :=
          lintegral_mono hpt
    _ = ∫⁻ y, brownianPotentialDensity d 0 (x - y) ∂(ν.restrict B) := by
          rw [lintegral_indicator measurableSet_ball]
    _ = brownianPotential 0 (ν.restrict B) x := rfl
    _ ≤ C := hC x

/-- [kallenberg2021], Proposition 34.32: in dimension at most two, boundedness of the free
zero-potential of `ν.restrict D` for every bounded domain `D` forces `ν = 0`. -/
theorem eq_zero_of_brownianPotential_le (hd : d ≤ 2)
    (h : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → IsConnected D → Bornology.IsBounded D →
      ∃ C : ℝ≥0, ∀ x, brownianPotential 0 (ν.restrict D) x ≤ C) : ν = 0 := by
  have hball (n : ℕ) : ν.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) = 0 := by
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 ((n : ℝ) + 1)
    have hBopen : IsOpen B := Metric.isOpen_ball
    have hBconn : IsConnected B := Metric.isConnected_ball (by positivity)
    have hBbdd : Bornology.IsBounded B := Metric.isBounded_ball
    obtain ⟨C, hC⟩ := h B hBopen hBconn hBbdd
    have hle : brownianPotential 0 (ν.restrict B) 0 ≤ C := hC 0
    have hle' : (⊤ : ℝ≥0∞) * (ν.restrict B) Set.univ ≤ C := by
      calc
        (⊤ : ℝ≥0∞) * (ν.restrict B) Set.univ = ∫⁻ y, (⊤ : ℝ≥0∞) ∂(ν.restrict B) := by
              rw [lintegral_const]
        _ = ∫⁻ y, brownianPotentialDensity d 0 (0 - y) ∂(ν.restrict B) := by
              congr 1
              funext y
              exact (FreeComparison.brownianPotentialDensity_zero_eq_top hd (0 - y)).symm
        _ = brownianPotential 0 (ν.restrict B) 0 := rfl
        _ ≤ C := hle
    have hmu : (ν.restrict B) Set.univ = 0 := by
      by_contra hne
      rw [ENNReal.top_mul hne] at hle'
      exact not_le_of_gt (ENNReal.coe_lt_top : (C : ℝ≥0∞) < ⊤) hle'
    exact Measure.measure_univ_eq_zero.mp hmu
  have hvan (n : ℕ) : ν (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) = 0 := by
    have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ Set.univ) (hball n)
    simpa [Measure.restrict_apply_univ] using this
  have hmono : Monotone (fun n : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) := by
    intro m n hmn
    apply Metric.ball_subset_ball
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hunion : (⋃ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hzero : ν Set.univ = 0 := by
    rw [← hunion, Monotone.measure_iUnion hmono]
    simp [hvan]
  exact Measure.measure_univ_eq_zero.mp hzero

end Comparison

end Kallenberg.Internal.PotentialTheory
