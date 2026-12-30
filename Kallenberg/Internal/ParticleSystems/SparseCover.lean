/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters

import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Auxiliary results: Dimension bound and two retained atoms

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- A finite cover of `closedBall 0 1` by balls of radius `1 / 2` induces, for `r > 0`, a cover
of `ball x r` by balls of radius `r / 2` centered at `x + r • v`. -/
private theorem ball_subset_iUnion_ball_of_finset {d : ℕ}
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋃ v ∈ T, Metric.ball v (1 / 2))
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.ball x r ⊆ ⋃ v ∈ T, Metric.ball (x + r • v) (r / 2) := by
  intro y hy
  have hy' : dist y x < r := Metric.mem_ball.mp hy
  let z : EuclideanSpace ℝ (Fin d) := r⁻¹ • (y - x)
  have hz_norm : ‖z‖ < 1 := by
    change ‖r⁻¹ • (y - x)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hdist : dist y x = ‖y - x‖ := dist_eq_norm y x
    rw [hdist] at hy'
    calc r⁻¹ * ‖y - x‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz_norm.le
  have hz_cover := hT hz_mem
  simp only [Set.mem_iUnion, exists_prop] at hz_cover
  obtain ⟨v, hvT, hzv⟩ := hz_cover
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨v, hvT, ?_⟩
  have hzv' : ‖z - v‖ < 1 / 2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hzv
  rw [Metric.mem_ball, dist_eq_norm]
  have hrewrite : y - (x + r • v) = r • (z - v) := by
    change y - (x + r • v) = r • (r⁻¹ • (y - x) - v)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h1 : r * ‖z - v‖ < r * (1 / 2) := mul_lt_mul_of_pos_left hzv' hr
  rw [div_eq_mul_one_div]
  exact h1

/-- Check of `sparsePart`: there is a constant `C`, which depends only on `d`, such that every ball
of radius `r` contains at most `C k` points of `χ^{r,k}`. -/
theorem exists_sparsePart_ball_le (d : ℕ) :
    ∃ C : ℕ, ∀ (χ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      χ.sparsePart r k (Metric.ball x r) ≤ C * k := by
  classical
  obtain ⟨t, -, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := htfin.toFinset
  have hT : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋃ v ∈ T, Metric.ball v (1 / 2) := by
    simpa [T, htfin.mem_toFinset] using hcover
  refine ⟨T.card, ?_⟩
  intro χ r k x
  by_cases hr : 0 < r
  · have hball_cover := ball_subset_iUnion_ball_of_finset T hT hr x
    rw [MeasureTheory.Measure.sparsePart, Measure.restrict_apply (Metric.isOpen_ball.measurableSet)]
    calc χ (Metric.ball x r ∩ {y | χ (Metric.ball y r) ≤ k})
        ≤ χ ((⋃ v ∈ T, Metric.ball (x + r • v) (r / 2)) ∩ {y | χ (Metric.ball y r) ≤ k}) :=
          measure_mono (Set.inter_subset_inter hball_cover (Set.Subset.refl _))
      _ = χ (⋃ v ∈ T, Metric.ball (x + r • v) (r / 2) ∩ {y | χ (Metric.ball y r) ≤ k}) := by
          simp_rw [Set.iUnion_inter]
      _ ≤ ∑ v ∈ T, χ (Metric.ball (x + r • v) (r / 2) ∩ {y | χ (Metric.ball y r) ≤ k}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ v ∈ T, (k : ℝ≥0∞) := Finset.sum_le_sum (fun v _hv ↦ by
          by_cases hne : (Metric.ball (x + r • v) (r / 2) ∩ {y | χ (Metric.ball y r) ≤ k}).Nonempty
          · obtain ⟨y, hyB, hyS⟩ := hne
            have hsub : Metric.ball (x + r • v) (r / 2) ∩ {y | χ (Metric.ball y r) ≤ k} ⊆ Metric.ball y r := by
              intro z hz
              have hzB : dist z (x + r • v) < r / 2 := Metric.mem_ball.mp hz.1
              rw [Metric.mem_ball]
              calc dist z y ≤ dist z (x + r • v) + dist (x + r • v) y := dist_triangle _ _ _
                _ = dist z (x + r • v) + dist y (x + r • v) := by rw [dist_comm (x + r • v) y]
                _ < r / 2 + r / 2 := add_lt_add hzB (Metric.mem_ball.mp hyB)
                _ = r := by ring
            exact (measure_mono hsub).trans hyS
          · rw [Set.not_nonempty_iff_eq_empty.mp hne]
            simp)
      _ = (T.card : ℝ≥0∞) * (k : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · have hball : Metric.ball x r = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    simp [hball]

/-- A counterexample for the bound in the setting of [kallenberg2021], proof of Theorem 30.20, with
constant `1` in `exists_sparsePart_ball_le`. Take the finite point measure `χ` with one point at
each of `-3/4` and `3/4` on the line. For `r = 1` and `k = 1`, both points are kept, and the ball
`B_0^1` contains both. Thus `χ.sparsePart 1 1` assigns mass `2` to `B_0^1`. -/
theorem exists_one_lt_sparsePart_ball :
    ∃ χ : Measure (EuclideanSpace ℝ (Fin 1)), IsFiniteMeasure χ ∧ χ.IsPointMeasure ∧ (1 : ℝ≥0∞) < χ.sparsePart 1 1 (Metric.ball 0 1) := by
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-3 / 4 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (3 / 4 : ℝ)
  have hda0 : dist a 0 < 1 := by
    simp only [a]
    norm_num
  have hdb0 : dist b 0 < 1 := by
    simp only [b]
    norm_num
  have hdab : dist a b = 3 / 2 := by
    simp only [a, b]
    rw [PiLp.dist_single_same, Real.dist_eq]
    norm_num
  have hba : ¬ dist b a < 1 := by
    rw [dist_comm, hdab]
    norm_num
  have hab' : ¬ dist a b < 1 := by
    rw [hdab]
    norm_num
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    {y | (Measure.dirac a + Measure.dirac b) (Metric.ball y 1) ≤ ((1 : ℕ) : ℝ≥0∞)}
  have haS : a ∈ S := by
    show (Measure.dirac a + Measure.dirac b) (Metric.ball a 1) ≤ ((1 : ℕ) : ℝ≥0∞)
    rw [Measure.add_apply]
    simp [Metric.mem_ball, hba]
  have hbS : b ∈ S := by
    show (Measure.dirac a + Measure.dirac b) (Metric.ball b 1) ≤ ((1 : ℕ) : ℝ≥0∞)
    rw [Measure.add_apply]
    simp [Metric.mem_ball, hab']
  have ha0 : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := Metric.mem_ball.mpr (by
    simpa [dist_comm] using hda0)
  have hb0 : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := Metric.mem_ball.mpr (by
    simpa [dist_comm] using hdb0)
  refine ⟨Measure.dirac a + Measure.dirac b, inferInstance, ?_, ?_⟩
  · let s : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![a, b]
    have hsum : (Measure.sum fun i : Fin 2 => Measure.dirac (s i)) = Measure.dirac a + Measure.dirac b := by
      rw [Measure.sum_fintype]
      simp [s, Fin.sum_univ_two]
    rw [← hsum]
    exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac s inferInstance
  · rw [MeasureTheory.Measure.sparsePart, Measure.restrict_apply (Metric.isOpen_ball.measurableSet)]
    have haS' : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩
        {y | (Measure.dirac a + Measure.dirac b) (Metric.ball y 1) ≤ ((1 : ℕ) : ℝ≥0∞)} := ⟨ha0, haS⟩
    have hbS' : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩
        {y | (Measure.dirac a + Measure.dirac b) (Metric.ball y 1) ≤ ((1 : ℕ) : ℝ≥0∞)} := ⟨hb0, hbS⟩
    rw [Measure.add_apply, Measure.dirac_apply_of_mem haS', Measure.dirac_apply_of_mem hbS']
    norm_num

end Kallenberg.Internal.ParticleSystems
