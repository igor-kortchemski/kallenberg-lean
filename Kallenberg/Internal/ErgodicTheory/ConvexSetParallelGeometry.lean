/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences

/-! # Auxiliary results: Uniform laws of convex sets, inner and outer parallel sets

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightFunctions`, and the inner
and outer parallel sets used in the proofs of Theorem 30.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology MeasureTheory

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Inner and outer parallel sets -/

section ParallelSets

variable {E : Type*} [PseudoMetricSpace E]

/-- The inner parallel set of a set `B` at distance `a`: the points whose open ball of radius `a` is
contained in `B`. -/
def innerParallel (a : ℝ) (B : Set E) : Set E := (Metric.thickening a Bᶜ)ᶜ

/-- The outer parallel set of a set `B` at distance `a`: the open `a`-thickening of `B`. -/
def outerParallel (a : ℝ) (B : Set E) : Set E := Metric.thickening a B

/-- Membership in the inner parallel set: the ball of radius `a` around the point is contained in
the set. -/
theorem mem_innerParallel {a : ℝ} {B : Set E} {x : E} :
    x ∈ innerParallel a B ↔ Metric.ball x a ⊆ B := by
  rw [innerParallel, Set.mem_compl_iff, Metric.mem_thickening_iff]
  simp only [not_exists, not_and]
  constructor
  · intro h z hz
    by_contra hzB
    exact h z hzB (Metric.mem_ball'.mp hz)
  · intro h z hzB hxz
    exact hzB (h (Metric.mem_ball'.mpr hxz))

/-- Membership in the outer parallel set. -/
theorem mem_outerParallel {a : ℝ} {B : Set E} {x : E} :
    x ∈ outerParallel a B ↔ ∃ y ∈ B, dist x y < a :=
  Metric.mem_thickening_iff

/-- The inner parallel set is monotone in the set. -/
theorem innerParallel_mono {a : ℝ} {B C : Set E} (h : B ⊆ C) :
    innerParallel a B ⊆ innerParallel a C := by
  intro x hx
  rw [mem_innerParallel] at hx ⊢
  exact fun y hy => h (hx hy)

/-- The outer parallel set is monotone in the set. -/
theorem outerParallel_mono {a : ℝ} {B C : Set E} (h : B ⊆ C) :
    outerParallel a B ⊆ outerParallel a C :=
  Metric.thickening_subset_of_subset a h

/-- For a positive radius, the inner parallel set is contained in the original set. -/
theorem innerParallel_subset_of_pos {a : ℝ} (ha : 0 < a) {B : Set E} :
    innerParallel a B ⊆ B := by
  intro x hx
  rw [mem_innerParallel] at hx
  exact hx (Metric.mem_ball_self ha)

/-- For a positive radius, the original set is contained in its outer parallel set. -/
theorem subset_outerParallel_of_pos {a : ℝ} (ha : 0 < a) {B : Set E} :
    B ⊆ outerParallel a B :=
  Metric.self_subset_thickening ha B

end ParallelSets

/-! ### Convex averaging sequences and the inner and outer parallel sets -/

section ParallelAveraging

private lemma exists_mem_frontier_of_segment {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ z ∈ frontier B, z ∈ segment ℝ x y := by
  by_contra hcon
  push Not at hcon
  let S : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ x y
  have hSpre : IsPreconnected S := (convex_segment x y).isPreconnected
  have hcover : S ⊆ interior B ∪ interior Bᶜ := by
    intro z hz
    by_contra hz'
    have hz'1 : z ∉ interior B := fun h => hz' (Or.inl h)
    have hz'2 : z ∉ interior Bᶜ := fun h => hz' (Or.inr h)
    have hclB : z ∈ closure B := by
      by_contra h
      exact hz'2 (by rw [interior_eq_compl_closure_compl]; simpa using h)
    have hclBc : z ∈ closure Bᶜ := by
      by_contra h
      exact hz'1 (by rw [interior_eq_compl_closure_compl]; simpa using h)
    have hzfront : z ∈ frontier B := by
      rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff]
      exact ⟨hclB, hclBc⟩
    exact hcon z hzfront hz
  have hdisj : Disjoint (interior B) (interior Bᶜ) := by
    rw [Set.disjoint_iff]
    intro z hz
    exact (interior_subset hz.2) (interior_subset hz.1)
  rcases hSpre.subset_or_subset isOpen_interior isOpen_interior hdisj hcover with hleft | hright
  · exact hy (interior_subset (hleft (right_mem_segment ℝ x y)))
  · exact (interior_subset (hright (left_mem_segment ℝ x y))) hx

/-- The inner parallel set of a convex set is convex. -/
private lemma convex_innerParallel {d : ℕ} {a : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Convex ℝ B) : Convex ℝ (innerParallel a B) := by
  intro x hx y hy α β hα hβ hαβ
  rw [mem_innerParallel] at hx hy ⊢
  intro z hz
  let v : EuclideanSpace ℝ (Fin d) := z - (α • x + β • y)
  have hxv : x + v ∈ Metric.ball x a := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : (x + v) - x = v := by abel
    rw [h1]
    simpa [v, dist_eq_norm] using Metric.mem_ball.mp hz
  have hyv : y + v ∈ Metric.ball y a := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : (y + v) - y = v := by abel
    rw [h1]
    simpa [v, dist_eq_norm] using Metric.mem_ball.mp hz
  have hxB : x + v ∈ B := hx hxv
  have hyB : y + v ∈ B := hy hyv
  have hsum : α • (x + v) + β • (y + v) = (α • x + β • y) + (α + β) • v := by
    rw [smul_add, smul_add, add_smul]
    abel
  have hz_eq : z = α • (x + v) + β • (y + v) := by
    rw [hsum, hαβ, one_smul]
    dsimp only [v]
    abel
  rw [hz_eq]
  exact hB hxB hyB hα hβ hαβ

/-- The inner parallel sets of a convex averaging sequence form a convex averaging sequence. -/
theorem isConvexAveragingSequence_innerParallel {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    IsConvexAveragingSequence fun n ↦ innerParallel a (B n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact innerParallel_mono (hB.monotone hmn)
  · intro n
    exact convex_innerParallel (hB.convex n)
  · intro n
    exact Metric.isOpen_thickening.measurableSet.compl
  · intro n
    exact (hB.isBounded n).subset (innerParallel_subset_of_pos ha)
  · intro R
    filter_upwards [hB.eventually_ball_subset (R + a)] with n hn
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, ?_⟩
    intro y hy
    rw [mem_innerParallel]
    intro z hz
    have hxy : dist x y < R := Metric.mem_ball'.mp hy
    have hzy : dist z y < a := Metric.mem_ball.mp hz
    have hxz : dist x z < R + a := by
      have h := dist_triangle x y z
      rw [dist_comm y z] at h
      linarith
    exact hx (Metric.mem_ball'.mpr hxz)

/-- The outer parallel sets of a convex averaging sequence form a convex averaging sequence. -/
theorem isConvexAveragingSequence_outerParallel {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    IsConvexAveragingSequence fun n ↦ outerParallel a (B n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact outerParallel_mono (hB.monotone hmn)
  · intro n
    exact (hB.convex n).thickening a
  · intro n
    exact Metric.isOpen_thickening.measurableSet
  · intro n
    exact (hB.isBounded n).thickening
  · intro R
    filter_upwards [hB.eventually_ball_subset R] with n hn
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx.trans (subset_outerParallel_of_pos ha)⟩

/-! ### Volume comparison with the inner and outer parallel sets -/

/-- The excess of the outer parallel set over the original set is contained in the closed
`a`-neighborhood of the frontier. -/
private lemma diff_outerParallel_subset_cthickening_frontier {d : ℕ} {a : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} :
    outerParallel a B \ B ⊆ Metric.cthickening a (frontier B) := by
  intro x hx
  rw [Set.mem_sdiff] at hx
  obtain ⟨hxout, hxnot⟩ := hx
  rw [mem_outerParallel] at hxout
  obtain ⟨y, hyB, hxy⟩ := hxout
  obtain ⟨z, hzfront, hzseg⟩ := exists_mem_frontier_of_segment hyB hxnot
  have hzseg' : z ∈ segment ℝ x y := by rwa [segment_symm] at hzseg
  have hxz : dist x z ≤ dist x y := Metric.mem_closedBall'.1 (segment_subset_closedBall_left x y hzseg')
  exact Metric.mem_cthickening_of_dist_le x z a (frontier B) hzfront (hxz.trans hxy.le)

/-- The deficit of the inner parallel set from the original set is contained in the closed
`a`-neighborhood of the frontier. -/
private lemma diff_innerParallel_subset_cthickening_frontier {d : ℕ} {a : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} :
    B \ innerParallel a B ⊆ Metric.cthickening a (frontier B) := by
  intro x hx
  rw [Set.mem_sdiff] at hx
  obtain ⟨hxB, hxnot⟩ := hx
  rw [mem_innerParallel, Set.not_subset] at hxnot
  obtain ⟨y, hyball, hyB⟩ := hxnot
  have hxy : dist x y < a := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hyball
  obtain ⟨z, hzfront, hzseg⟩ := exists_mem_frontier_of_segment hxB hyB
  have hxz : dist x z ≤ dist x y := Metric.mem_closedBall'.1 (segment_subset_closedBall_left x y hzseg)
  exact Metric.mem_cthickening_of_dist_le x z a (frontier B) hzfront (hxz.trans hxy.le)

private lemma volume_cthickening_frontier_lt_top {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) (a : ℝ) :
    volume (Metric.cthickening a (frontier B)) < ∞ := by
  have hfront : Bornology.IsBounded (frontier B) :=
    hB.closure.subset frontier_subset_closure
  exact hfront.cthickening.measure_lt_top

private lemma tendsto_two_mul_pow_sub_one_div_atTop {d : ℕ} (a : ℝ) :
    Tendsto (fun r : ℝ => 2 * ((1 + a / r) ^ d - 1)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ => a / r) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop) a
  have h1 : Tendsto (fun r : ℝ => 1 + a / r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have h2 : Tendsto (fun r : ℝ => (1 + a / r) ^ d) atTop (𝓝 1) := by
    simpa using h1.pow d
  have h3 : Tendsto (fun r : ℝ => (1 + a / r) ^ d - 1) atTop (𝓝 0) := by
    simpa using h2.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have h4 : Tendsto (fun r : ℝ => 2 * ((1 + a / r) ^ d - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h3
  exact h4

private lemma tendsto_volume_cthickening_frontier_toReal_div_volume_toReal {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Tendsto (fun n ↦
      (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := tendsto_two_mul_pow_sub_one_div_atTop (d := d) a
  have hevR : ∀ᶠ r : ℝ in atTop, 2 * ((1 + a / r) ^ d - 1) < ε := by
    have hdist := (Metric.tendsto_atTop.mp hlim) ε hε
    filter_upwards [Filter.eventually_atTop.mpr hdist] with r hr
    have habs : |2 * ((1 + a / r) ^ d - 1)| < ε := by
      simpa [Real.dist_eq] using hr
    exact lt_of_le_of_lt (le_abs_self _) habs
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hevR
  let r : ℝ := max R 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hεr : 2 * ((1 + a / r) ^ d - 1) < ε := hR r (le_max_left R 1)
  have hc_nonneg : 0 ≤ 2 * ((1 + a / r) ^ d - 1) := by
    have hratio : 0 ≤ a / r := div_nonneg ha.le hr.le
    have hpow : 1 ≤ (1 + a / r) ^ d := one_le_pow₀ (by linarith)
    have : 0 ≤ (1 + a / r) ^ d - 1 := sub_nonneg.mpr hpow
    positivity
  have hev : ∀ᶠ n in atTop,
      dist ((volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal) 0 < ε := by
    filter_upwards [hB.eventually_ball_subset r,
      isConvexAveragingSequence_eventually_volume_pos hB] with n hball hpos
    obtain ⟨x, hballx⟩ := hball
    have hBtop : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
    have hBreal_pos : 0 < (volume (B n)).toReal := ENNReal.toReal_pos hpos.ne' hBtop
    have hvol := volume_cthickening_frontier_le_of_convex (hB.convex n) hr ha hballx
    have hreal_le : (volume (Metric.cthickening a (frontier (B n)))).toReal ≤
        (2 * ((1 + a / r) ^ d - 1)) * (volume (B n)).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop) hvol
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] at h1
    have hratio_le : (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal ≤
        2 * ((1 + a / r) ^ d - 1) := by
      rw [div_le_iff₀ hBreal_pos]
      exact hreal_le
    have hnonneg : 0 ≤ (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal :=
      div_nonneg (by positivity) hBreal_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact lt_of_le_of_lt hratio_le hεr
  exact Filter.eventually_atTop.mp hev

/-- The real volume ratio of the outer parallel sets over the original sets tends to `1`. -/
theorem tendsto_volume_real_outerParallel_div_volume {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Tendsto (fun n ↦ (volume (outerParallel a (B n))).toReal / (volume (B n)).toReal)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcth := tendsto_volume_cthickening_frontier_toReal_div_volume_toReal ha hB
  have hevcth : ∀ᶠ n in atTop,
      (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal < ε := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcth) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have habs : |(volume (Metric.cthickening a (frontier (B n)))).toReal /
        (volume (B n)).toReal| < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) habs
  have hev : ∀ᶠ n in atTop,
      dist ((volume (outerParallel a (B n))).toReal / (volume (B n)).toReal) 1 < ε := by
    filter_upwards [hevcth, isConvexAveragingSequence_eventually_volume_pos hB] with n hcthε hpos
    have hBtop : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
    have hBreal_pos : 0 < (volume (B n)).toReal := ENNReal.toReal_pos hpos.ne' hBtop
    have hCtop : volume (Metric.cthickening a (frontier (B n))) ≠ ∞ :=
      (volume_cthickening_frontier_lt_top (hB.isBounded n) a).ne
    have hsub_set : outerParallel a (B n) ⊆ B n ∪ Metric.cthickening a (frontier (B n)) := by
      intro x hx
      by_cases hxB : x ∈ B n
      · exact Or.inl hxB
      · exact Or.inr (diff_outerParallel_subset_cthickening_frontier ⟨hx, hxB⟩)
    have hvol_sub : volume (outerParallel a (B n)) ≤
        volume (B n) + volume (Metric.cthickening a (frontier (B n))) :=
      (measure_mono hsub_set).trans (measure_union_le _ _)
    have hOuter_top : volume (outerParallel a (B n)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBtop, hCtop⟩) hvol_sub
    have hreal_sub : (volume (outerParallel a (B n))).toReal ≤
        (volume (B n)).toReal + (volume (Metric.cthickening a (frontier (B n)))).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBtop, hCtop⟩) hvol_sub
      rwa [ENNReal.toReal_add hBtop hCtop] at h1
    have hreal_ge : (volume (B n)).toReal ≤ (volume (outerParallel a (B n))).toReal :=
      ENNReal.toReal_mono hOuter_top (measure_mono (subset_outerParallel_of_pos ha (B := B n)))
    have hratio_ge : 1 ≤ (volume (outerParallel a (B n))).toReal / (volume (B n)).toReal := by
      rw [one_le_div hBreal_pos]
      exact hreal_ge
    have hratio_upper : (volume (outerParallel a (B n))).toReal / (volume (B n)).toReal ≤
        1 + (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal := by
      rw [div_le_iff₀ hBreal_pos]
      have hrewrite : (1 + (volume (Metric.cthickening a (frontier (B n)))).toReal /
          (volume (B n)).toReal) * (volume (B n)).toReal =
          (volume (B n)).toReal + (volume (Metric.cthickening a (frontier (B n)))).toReal := by
        field_simp [hBreal_pos.ne']
      rw [hrewrite]
      exact hreal_sub
    have hlt : (volume (outerParallel a (B n))).toReal / (volume (B n)).toReal < 1 + ε := by
      linarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact Filter.eventually_atTop.mp hev

/-- The real volume ratio of the inner parallel sets over the original sets tends to `1`. -/
theorem tendsto_volume_real_innerParallel_div_volume {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Tendsto (fun n ↦ (volume (innerParallel a (B n))).toReal / (volume (B n)).toReal)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcth := tendsto_volume_cthickening_frontier_toReal_div_volume_toReal ha hB
  have hevcth : ∀ᶠ n in atTop,
      (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal < ε := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcth) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have habs : |(volume (Metric.cthickening a (frontier (B n)))).toReal /
        (volume (B n)).toReal| < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) habs
  have hev : ∀ᶠ n in atTop,
      dist ((volume (innerParallel a (B n))).toReal / (volume (B n)).toReal) 1 < ε := by
    filter_upwards [hevcth, isConvexAveragingSequence_eventually_volume_pos hB] with n hcthε hpos
    have hBtop : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
    have hBreal_pos : 0 < (volume (B n)).toReal := ENNReal.toReal_pos hpos.ne' hBtop
    have hCtop : volume (Metric.cthickening a (frontier (B n))) ≠ ∞ :=
      (volume_cthickening_frontier_lt_top (hB.isBounded n) a).ne
    have hInner_top : volume (innerParallel a (B n)) ≠ ∞ :=
      ne_top_of_le_ne_top hBtop (measure_mono (innerParallel_subset_of_pos ha (B := B n)))
    have hsub_set : B n ⊆ innerParallel a (B n) ∪ Metric.cthickening a (frontier (B n)) := by
      intro x hx
      by_cases hxi : x ∈ innerParallel a (B n)
      · exact Or.inl hxi
      · exact Or.inr (diff_innerParallel_subset_cthickening_frontier ⟨hx, hxi⟩)
    have hvol_sub : volume (B n) ≤
        volume (innerParallel a (B n)) + volume (Metric.cthickening a (frontier (B n))) :=
      (measure_mono hsub_set).trans (measure_union_le _ _)
    have hreal_sub : (volume (B n)).toReal ≤
        (volume (innerParallel a (B n))).toReal +
          (volume (Metric.cthickening a (frontier (B n)))).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hInner_top, hCtop⟩) hvol_sub
      rwa [ENNReal.toReal_add hInner_top hCtop] at h1
    have hreal_le : (volume (innerParallel a (B n))).toReal ≤ (volume (B n)).toReal :=
      ENNReal.toReal_mono hBtop (measure_mono (innerParallel_subset_of_pos ha (B := B n)))
    have hratio_le_one : (volume (innerParallel a (B n))).toReal / (volume (B n)).toReal ≤ 1 := by
      rw [div_le_iff₀ hBreal_pos]
      simpa using hreal_le
    have hsum_le : 1 ≤ (volume (innerParallel a (B n))).toReal / (volume (B n)).toReal +
        (volume (Metric.cthickening a (frontier (B n)))).toReal / (volume (B n)).toReal := by
      rw [← add_div, one_le_div hBreal_pos]
      exact hreal_sub
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  exact Filter.eventually_atTop.mp hev

/-- The (extended nonnegative) volume ratio of the outer parallel sets over the original sets tends
to `1`. -/
theorem tendsto_volume_outerParallel_div_volume {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Tendsto (fun n ↦ volume (outerParallel a (B n)) / volume (B n)) atTop (𝓝 1) := by
  have hreal := tendsto_volume_real_outerParallel_div_volume ha hB
  have hof : Tendsto (fun n ↦ ENNReal.ofReal
      ((volume (outerParallel a (B n))).toReal / (volume (B n)).toReal)) atTop (𝓝 (ENNReal.ofReal 1)) :=
    ENNReal.tendsto_ofReal hreal
  have hof' : Tendsto (fun n ↦ ENNReal.ofReal
      ((volume (outerParallel a (B n))).toReal / (volume (B n)).toReal)) atTop (𝓝 1) := by
    simpa using hof
  refine hof'.congr' ?_
  filter_upwards [isConvexAveragingSequence_eventually_volume_pos hB] with n hpos
  have hBtop : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
  have hBreal_pos : 0 < (volume (B n)).toReal := ENNReal.toReal_pos hpos.ne' hBtop
  have hOuter_top : volume (outerParallel a (B n)) ≠ ∞ := by
    rw [outerParallel]
    exact (hB.isBounded n).thickening.measure_lt_top.ne
  rw [ENNReal.ofReal_div_of_pos hBreal_pos, ENNReal.ofReal_toReal hOuter_top,
    ENNReal.ofReal_toReal hBtop]

/-- The (extended nonnegative) volume ratio of the inner parallel sets over the original sets tends
to `1`. -/
theorem tendsto_volume_innerParallel_div_volume {d : ℕ} {a : ℝ} (ha : 0 < a)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Tendsto (fun n ↦ volume (innerParallel a (B n)) / volume (B n)) atTop (𝓝 1) := by
  have hreal := tendsto_volume_real_innerParallel_div_volume ha hB
  have hof : Tendsto (fun n ↦ ENNReal.ofReal
      ((volume (innerParallel a (B n))).toReal / (volume (B n)).toReal)) atTop (𝓝 (ENNReal.ofReal 1)) :=
    ENNReal.tendsto_ofReal hreal
  have hof' : Tendsto (fun n ↦ ENNReal.ofReal
      ((volume (innerParallel a (B n))).toReal / (volume (B n)).toReal)) atTop (𝓝 1) := by
    simpa using hof
  refine hof'.congr' ?_
  filter_upwards [isConvexAveragingSequence_eventually_volume_pos hB] with n hpos
  have hBtop : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
  have hBreal_pos : 0 < (volume (B n)).toReal := ENNReal.toReal_pos hpos.ne' hBtop
  have hInner_top : volume (innerParallel a (B n)) ≠ ∞ :=
    ne_top_of_le_ne_top hBtop (measure_mono (innerParallel_subset_of_pos ha (B := B n)))
  rw [ENNReal.ofReal_div_of_pos hBreal_pos, ENNReal.ofReal_toReal hInner_top,
    ENNReal.ofReal_toReal hBtop]

end ParallelAveraging

/-! ### Asymptotic invariance of the conditional uniform laws -/

/-- Used for [kallenberg2021], Theorem 30.10: the uniform laws on the sets of an averaging
sequence of convex sets are asymptotically invariant. -/
theorem isAsymptoticallyInvariant_cond_of_isConvexAveragingSequence {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Measure.IsAsymptoticallyInvariant
      (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))[|B n]) atTop := by
  obtain ⟨-, hinv⟩ := isAsymptoticallyInvariant_convexAverageMeasure hB
  refine ⟨⟨1, by simp, fun n ↦ ?_⟩, fun x ↦ ?_⟩
  · exact prob_le_one
  · refine (hinv x).congr' ?_
    filter_upwards [convexAverageMeasure_eventually_eq_cond hB] with n hn
    rw [hn]

end Kallenberg.Internal.ErgodicTheory
