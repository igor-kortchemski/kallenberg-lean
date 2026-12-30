/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsInnerRadius

/-! # Auxiliary results: The boundary estimate in terms of the inner radius

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InnerRadius`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- Check of `Metric.innerRadius`: in a real normed space other than `{0}`, the inner radius of a
ball is its radius, or `0` if the ball is empty. -/
theorem innerRadius_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (x : E) (r : ℝ) :
    Metric.innerRadius (Metric.ball x r) = ENNReal.ofReal r := by
  refine le_antisymm (iSup_le fun y ↦ iSup_le fun s ↦ iSup_le fun h ↦ ?_) ?_
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hs' : 0 < (s : ℝ) := by positivity
    have hd := Metric.diam_mono h Metric.isBounded_ball
    have hr : 0 < r := by
      by_contra hr
      rw [Metric.ball_eq_empty.2 (not_lt.1 hr)] at h
      exact h (Metric.mem_ball_self hs')
    rw [Metric.diam_ball_eq y hs'.le, Metric.diam_ball_eq x hr.le] at hd
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine le_iSup_of_le x (le_iSup₂_of_le r.toNNReal ?_ le_rfl)
    rcases le_total 0 r with hr | hr
    · rw [Real.coe_toNNReal r hr]
    · rw [Real.toNNReal_of_nonpos hr]; simp

/-- For [kallenberg2021], Lemma A6.5 (ii), let `B` be convex in `ℝ^d` with inner radius
`0 < r_B < ∞`. For every `ε > 0`, `λ^d(∂_ε B) ≤ 2 {(1 + ε / r_B)^d - 1} λ^d B`. Here `λ^d` denotes
Lebesgue outer measure and `∂_ε B` is the closed `ε`-neighborhood of the boundary, which contains
the open `ε`-neighborhood. It is not needed that `B` be bounded, be Borel, or contain a ball of
radius `r_B`. For examples at `r_B = 0` and `r_B = ∞`, see
`exists_convex_not_volume_thickening_frontier_le_of_innerRadius`. -/
theorem volume_cthickening_frontier_le_of_convex_of_innerRadius {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B)
    (h0 : Metric.innerRadius B ≠ 0) (htop : Metric.innerRadius B ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.cthickening ε (frontier B)) ≤ 2 * ((1 + ENNReal.ofReal ε / Metric.innerRadius B) ^ d - 1) * volume B := by
  set R := Metric.innerRadius B with hR
  have key : ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) < R →
      volume (Metric.cthickening ε (frontier B)) ≤ 2 * ((1 + ENNReal.ofReal ε / r) ^ d - 1) * volume B := by
    intro r hr hrR
    rw [hR] at hrR
    simp only [Metric.innerRadius, lt_iSup_iff] at hrR
    obtain ⟨x, s, hs, hrs⟩ := hrR
    have h := volume_cthickening_frontier_le_of_convex hB (r := r) (by exact_mod_cast hr) hε
      (x := x) ((Metric.ball_subset_ball (by exact_mod_cast hrs.le)).trans hs)
    refine h.trans (le_of_eq ?_)
    congr 1
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_div_of_pos hr', ENNReal.ofReal_coe_nnreal]
    simp
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨x, s, hs, h⟩ : ∃ (x : EuclideanSpace ℝ (Fin 0)) (s : ℝ≥0), Metric.ball x s ⊆ B ∧ 0 < (s : ℝ≥0∞) := by
      have := pos_iff_ne_zero.2 h0
      rw [hR] at this
      simp only [Metric.innerRadius, lt_iSup_iff] at this
      obtain ⟨x, s, hs, h⟩ := this
      exact ⟨x, s, hs, h⟩
    apply htop
    rw [hR]
    refine ENNReal.eq_top_of_forall_nnreal_le fun t ↦ le_of_lt ?_
    have hB' : Metric.ball x (t + 1 : ℝ≥0) ⊆ B := fun y _ ↦ by
      rw [Subsingleton.elim y x]
      exact hs (Metric.mem_ball_self (by exact_mod_cast h))
    refine lt_of_lt_of_le ?_ (le_iSup_of_le x (le_iSup₂_of_le (t + 1) hB' le_rfl))
    exact_mod_cast lt_add_one t
  by_cases hv : volume B = ∞
  · have : 2 * ((1 + ENNReal.ofReal ε / R) ^ d - 1) ≠ 0 := by
      have h1 : 0 < ENNReal.ofReal ε / R := ENNReal.div_pos (by simpa using hε) htop
      have h2 : 1 < 1 + ENNReal.ofReal ε / R := ENNReal.lt_add_right ENNReal.one_ne_top h1.ne'
      have h3 : 1 < (1 + ENNReal.ofReal ε / R) ^ d := one_lt_pow₀ h2 hd
      exact mul_ne_zero two_ne_zero (tsub_pos_of_lt h3).ne'
    rw [hv, ENNReal.mul_top this]
    exact le_top
  · have hcont : Tendsto (fun r : ℝ≥0∞ ↦ 2 * ((1 + ENNReal.ofReal ε / r) ^ d - 1) * volume B) (𝓝[<] R)
        (𝓝 (2 * ((1 + ENNReal.ofReal ε / R) ^ d - 1) * volume B)) := by
      have h1 : Tendsto (fun r : ℝ≥0∞ ↦ (1 + ENNReal.ofReal ε / r) ^ d) (𝓝[<] R) (𝓝 ((1 + ENNReal.ofReal ε / R) ^ d)) := by
        refine (ENNReal.continuous_pow d).continuousAt.tendsto.comp (tendsto_const_nhds.add ?_)
        exact (ENNReal.Tendsto.const_div tendsto_id (Or.inr ENNReal.ofReal_ne_top)).mono_left nhdsWithin_le_nhds
      refine ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub h1 tendsto_const_nhds (Or.inr ENNReal.one_ne_top)) (Or.inr (by norm_num))) (Or.inr hv)
    have hne : (𝓝[<] R).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (pos_iff_ne_zero.2 h0)] with r hr
    lift r to ℝ≥0 using (hr.2.trans_le le_top).ne
    exact key r (by exact_mod_cast hr.1) hr.2

/-- Counterexamples for the bound in [kallenberg2021], Lemma A6.5 (ii), evaluated in `[0, ∞]`
without the condition `0 < r_B < ∞`. In dimension `1`, for `r_B = 0` take a singleton and for
`r_B = ∞` take a closed half-line. For every `ε > 0`, the open `ε`-neighborhood of the boundary in
each case has length `2 ε`. The right-hand side of the bound is `∞ * 0 = 0` for the singleton and
`0 * ∞ = 0` for the half-line. The closed `ε`-neighborhood also has positive measure in both cases.
-/
theorem exists_convex_not_volume_thickening_frontier_le_of_innerRadius {R : ℝ≥0∞} (hR : R = 0 ∨ R = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 1)), Convex ℝ B ∧ Metric.innerRadius B = R ∧
      ¬ volume (Metric.thickening ε (frontier B)) ≤ 2 * ((1 + ENNReal.ofReal ε / Metric.innerRadius B) ^ 1 - 1) * volume B := by
  rcases hR with rfl | rfl
  · refine ⟨{0}, convex_singleton 0, ?_, ?_⟩
    · refine le_antisymm (iSup_le fun y ↦ iSup_le fun s ↦ iSup_le fun h ↦ ?_) bot_le
      by_contra hs
      have hs' : 0 < (s : ℝ) := by
        have : s ≠ 0 := by rintro rfl; simp at hs
        positivity
      have h1 : volume (Metric.ball y (s : ℝ)) = 0 := measure_mono_null h (by simp)
      exact (Metric.measure_ball_pos volume y hs').ne' h1
    · have h : (frontier ({0} : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty := by
        rw [frontier, closure_singleton, interior_singleton]; simp
      simpa using (Metric.isOpen_thickening.measure_pos volume (h.mono (Metric.self_subset_thickening hε _))).ne'
  · let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
    have hin : Metric.innerRadius B = ∞ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun t ↦ le_of_lt ?_
      have hB' : Metric.ball (WithLp.toLp 2 (fun _ ↦ (t : ℝ) + 1) : EuclideanSpace ℝ (Fin 1)) (t + 1 : ℝ≥0) ⊆ B := fun y hy ↦ by
        rw [mem_ball_iff_norm] at hy
        have h1 := (PiLp.norm_apply_le (y - WithLp.toLp 2 (fun _ ↦ (t : ℝ) + 1)) 0).trans hy.le
        simp only [PiLp.sub_apply, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one] at h1
        have := (abs_le.1 h1).1
        change 0 ≤ y 0
        linarith
      refine lt_of_lt_of_le ?_ (le_iSup_of_le _ (le_iSup₂_of_le (t + 1) hB' le_rfl))
      exact_mod_cast lt_add_one t
    refine ⟨B, ?_, hin, ?_⟩
    · intro x hx y hy a b ha hb _
      change 0 ≤ (a • x + b • y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · have h : (frontier B).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty, isClopen_iff] at hne
        rcases hne with h | h
        · have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := by simp [B]
          rw [h] at this; exact this
        · have : (EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) ∈ B := by rw [h]; trivial
          norm_num [B] at this
      rw [hin]
      simpa using (Metric.isOpen_thickening.measure_pos volume (h.mono (Metric.self_subset_thickening hε _))).ne'

end Kallenberg.Internal.ErgodicTheory
