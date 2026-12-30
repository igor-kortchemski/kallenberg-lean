/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
-- `import all` for the private `ae_le_norm_eval_sub`, `measurableSet_domainExitTime_lt`
import all Kallenberg.Internal.PotentialTheory.KilledBrownianDensity

/-! # Auxiliary results: Short time positivity near the diagonal

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`: the killed
density is positive at short times, near the diagonal. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.LocalHeat

variable {d : ℕ}

/-- A lower bound for the Gaussian density at short times, near the center. -/
private lemma exp_le_toReal_brownianDensity {t : ℝ≥0} (ht : 0 < t) (ht1 : 2 * Real.pi * t ≤ 1) {r : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ r) : Real.exp (-(r ^ 2 / t)) ≤ (brownianDensity d t z).toReal := by
  have ht' : (0 : ℝ) < t := ht
  rw [toReal_brownianDensity]
  have h1 : (1 : ℝ) ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ht1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) zero_le_two)
  have h2 : -(r ^ 2 / t) ≤ -‖z‖ ^ 2 / (2 * (t : ℝ)) := by
    rw [neg_div, neg_le_neg_iff]
    have h3 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
    exact div_le_div₀ (sq_nonneg r) h3 ht' (by linarith)
  exact (Real.exp_le_exp.2 h2).trans (le_mul_of_one_le_left (Real.exp_pos _).le h1)

/-- Away from the center, the Gaussian density at the times `s ≤ t` has a Gaussian bound in `t`. -/
private lemma toReal_brownianDensity_le_mul_exp {r C : ℝ} (hr : 0 < r)
    (hC : ∀ (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)), r ≤ ‖z‖ → (brownianDensity d s z).toReal ≤ C)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) {z : EuclideanSpace ℝ (Fin d)} (hz : 3 * r ≤ ‖z‖) :
    (brownianDensity d s z).toReal ≤ C * Real.exp (-(2 * r ^ 2 / t)) := by
  have hs' : (0 : ℝ) < s := hs
  have hst' : (s : ℝ) ≤ t := hst
  have hn : ‖(2⁻¹ : ℝ) • z‖ = ‖z‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have h1 : (brownianDensity d s z).toReal =
      (brownianDensity d s ((2⁻¹ : ℝ) • z)).toReal * Real.exp (-(3 * ‖z‖ ^ 2 / (8 * s))) := by
    rw [toReal_brownianDensity, toReal_brownianDensity, mul_assoc _ (Real.exp _), ← Real.exp_add, hn]
    congr 2
    field_simp
    ring
  have h2 : 2 * r ^ 2 / t ≤ 3 * ‖z‖ ^ 2 / (8 * s) := by
    have h3 : (3 * r) ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    calc
      2 * r ^ 2 / (t : ℝ) ≤ 2 * r ^ 2 / s := by gcongr
      _ = 16 * r ^ 2 / (8 * s) := by
        field_simp
        norm_num
      _ ≤ 3 * ‖z‖ ^ 2 / (8 * s) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg r]
  have h4 := hC s ((2⁻¹ : ℝ) • z) (by rw [hn]; linarith)
  rw [h1]
  exact mul_le_mul h4 (Real.exp_le_exp.2 (neg_le_neg h2)) (Real.exp_pos _).le (ENNReal.toReal_nonneg.trans h4)

/-- The killed density of an open set `D` is positive at short times near the diagonal: for `x ∈ D`
and `y` near `x`, there is `a > 0` with `p_t^D(x, y) > 0` for `0 < t ≤ a`. -/
theorem eventually_exists_pos_killedDensity {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᶠ y in 𝓝 x, ∃ a : ℝ≥0, 0 < a ∧ ∀ t : ℝ≥0, 0 < t → t ≤ a → 0 < killedDensity Q D t x y := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hD x hx
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r = δ := ⟨δ / 4, by positivity, by ring⟩
  obtain ⟨C, hC0, hC⟩ := exists_forall_toReal_brownianDensity_le d hr
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hyx : dist y x < r := hy
  have hyD : Metric.ball y (3 * r) ⊆ D := (Metric.ball_subset_ball' (by linarith)).trans hδD
  have hyD' : y ∈ D := hyD (Metric.mem_ball_self (by positivity))
  have ha : 0 < min (2 * Real.pi)⁻¹ (r ^ 2 / (C + 1)) := lt_min (by positivity) (by positivity)
  refine ⟨⟨_, ha.le⟩, ha, fun t ht hta ↦ ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have hta' : (t : ℝ) ≤ min (2 * Real.pi)⁻¹ (r ^ 2 / (C + 1)) := hta
  have ht1 : 2 * Real.pi * t ≤ 1 := by
    have h := hta'.trans (min_le_left _ _)
    rwa [← one_div, le_div_iff₀' (by positivity)] at h
  have ht2 : C + 1 ≤ r ^ 2 / t := by
    have h := hta'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ ht']
    linarith
  have hfree : Real.exp (-(r ^ 2 / t)) ≤ (brownianDensity d t (x - y)).toReal :=
    exp_le_toReal_brownianDensity ht ht1 (by rw [← dist_eq_norm, dist_comm]; exact hyx.le)
  have hcorr : ‖∫ ω in {ω | domainExitTime D ω < t}, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
      (ω.1 ((domainExitTime D ω).untopD 0) - y)).toReal ∂Q x‖ ≤ C * Real.exp (-(2 * r ^ 2 / t)) := by
    refine (norm_integral_le_of_norm_le_const (C := C * Real.exp (-(2 * r ^ 2 / t))) ?_).trans ?_
    · filter_upwards [ae_le_norm_eval_sub hQ hD t hx, ae_restrict_mem (measurableSet_domainExitTime_lt hD t)] with ω hω hωt
      have hlt : (domainExitTime D ω).untopD 0 < t := by
        have h : domainExitTime D ω < t := hωt
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
        rw [← hs] at h ⊢
        exact WithTop.coe_lt_coe.1 h
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact toReal_brownianDensity_le_mul_exp hr hC (tsub_pos_of_lt hlt) tsub_le_self (hω (3 * r) y hyD)
    · refine mul_le_of_le_one_right (by positivity) ?_
      rw [measureReal_restrict_apply MeasurableSet.univ]
      exact measureReal_le_one
  have hlt : C * Real.exp (-(2 * r ^ 2 / t)) < Real.exp (-(r ^ 2 / t)) := by
    have h1 : -(2 * r ^ 2 / (t : ℝ)) = -(r ^ 2 / t) + -(r ^ 2 / t) := by ring
    have h2 : C < Real.exp (r ^ 2 / t) := by linarith [Real.add_one_le_exp (r ^ 2 / (t : ℝ))]
    have h3 : C * Real.exp (-(r ^ 2 / t)) < 1 := by
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    rw [h1, Real.exp_add, ← mul_assoc]
    exact mul_lt_of_lt_one_left (Real.exp_pos _) h3
  rw [killedDensity_of_mem hx hyD', sub_pos]
  exact ((Real.le_norm_self _).trans hcorr).trans_lt (hlt.trans_le hfree)

end Kallenberg.Internal.PotentialTheory.LocalHeat
