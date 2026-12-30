/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ConvexBoundaryNeighborhoods
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Auxiliary results

Averaging sequences of convex sets, and the asymptotic invariance of their uniform laws.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology MeasureTheory symmDiff

namespace Kallenberg.Internal.ErgodicTheory

/-- Check of `IsConvexAveragingSequence`: the last condition says that the inner radius tends to
infinity, where the inner radius of a set is the supremum of the radii of the open balls that it
contains. -/
theorem eventually_ball_subset_iff_tendsto_iSup {d : ℕ} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} :
    (∀ R : ℝ, ∀ᶠ n in atTop, ∃ x, Metric.ball x R ⊆ B n) ↔
      Tendsto (fun n ↦ ⨆ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) (_ : Metric.ball x r ⊆ B n), (r : ℝ≥0∞)) atTop (𝓝 ∞) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro r
    filter_upwards [h ((r : ℝ) + 1)] with n hn
    obtain ⟨x, hx⟩ := hn
    have hball : Metric.ball x ((r + 1 : ℝ≥0) : ℝ) ⊆ B n := by simpa using hx
    have hle : ((r + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⨆ (x : EuclideanSpace ℝ (Fin d)) (r' : ℝ≥0)
        (_ : Metric.ball x r' ⊆ B n), (r' : ℝ≥0∞) :=
      le_iSup_of_le x (le_iSup₂_of_le (r + 1) hball le_rfl)
    have hlt : (r : ℝ≥0∞) < ((r + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe]
      exact lt_add_one r
    exact lt_of_lt_of_le hlt hle
  · intro h R
    by_cases hR : 0 < R
    · let r : ℝ≥0 := ⟨R, hR.le⟩
      have hev := (ENNReal.tendsto_nhds_top_iff_nnreal.mp h) r
      filter_upwards [hev] with n hn
      rw [lt_iSup_iff] at hn
      obtain ⟨x, hn⟩ := hn
      rw [lt_iSup_iff] at hn
      obtain ⟨r', hn⟩ := hn
      rw [lt_iSup_iff] at hn
      obtain ⟨hball, hlt⟩ := hn
      have hrr : (r : ℝ≥0) < r' := ENNReal.coe_lt_coe.mp hlt
      have hreal : R ≤ (r' : ℝ) := by
        change (r : ℝ) ≤ (r' : ℝ)
        exact_mod_cast hrr.le
      exact ⟨x, (Metric.ball_subset_ball hreal).trans hball⟩
    · filter_upwards with n
      refine ⟨0, ?_⟩
      rw [Metric.ball_eq_empty.mpr (by linarith)]
      exact Set.empty_subset _

/-- Check of `IsConvexAveragingSequence`: the balls of radius `n` with center `0` form such a
sequence. -/
theorem isConvexAveragingSequence_ball {d : ℕ} :
    IsConvexAveragingSequence fun n : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Metric.ball_subset_ball (by exact_mod_cast hmn)
  · intro n
    exact convex_ball 0 n
  · intro n
    exact measurableSet_ball
  · intro n
    exact Metric.isBounded_ball
  · intro R
    filter_upwards [eventually_ge_atTop (Nat.ceil R)] with n hn
    refine ⟨0, Metric.ball_subset_ball ?_⟩
    have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h2 : (Nat.ceil R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-! ### Geometric estimates for convex sets -/

/-- If a set contains `x` but not `y`, then the segment from `x` to `y` meets the frontier of the
set. -/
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

/-- For a convex set `B` and a translation `h`, the symmetric difference `B ∆ (B + h)` lies in the
closed `‖h‖`-neighborhood of `frontier B`. -/
private lemma symmDiff_translate_subset_cthickening_frontier {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d)} :
    B ∆ ((· + h) '' B) ⊆ Metric.cthickening ‖h‖ (frontier B) := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨hxB, hxnot⟩ | ⟨hxB, hxnot⟩
  · have hxh : x - h ∉ B := by
      intro hmem
      exact hxnot ⟨x - h, hmem, by simp⟩
    obtain ⟨z, hzfront, hzseg⟩ := exists_mem_frontier_of_segment hxB hxh
    exact Metric.mem_cthickening_of_dist_le x z ‖h‖ (frontier B) hzfront
      ((Metric.mem_closedBall'.1 (segment_subset_closedBall_left _ _ hzseg)).trans_eq (by rw [dist_eq_norm]; simp))
  · obtain ⟨b, hb, rfl⟩ := hxB
    have hbh : b + h - h ∈ B := by simpa using hb
    obtain ⟨z, hzfront, hzseg⟩ := exists_mem_frontier_of_segment hbh hxnot
    have hzseg' : z ∈ segment ℝ (b + h) (b + h - h) := by
      rwa [segment_symm]
    exact Metric.mem_cthickening_of_dist_le (b + h) z ‖h‖ (frontier B) hzfront
      ((Metric.mem_closedBall'.1 (segment_subset_closedBall_left _ _ hzseg')).trans_eq (by rw [dist_eq_norm]; simp))

/-- For a convex set `B` containing an open ball of radius `r > 0`, the volume of `B ∆ (B + h)` is
at most `2 ((1 + ‖h‖ / r)^d - 1)` times the volume of `B`. -/
private lemma volume_symmDiff_translate_le_of_convex {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Convex ℝ B) {h : EuclideanSpace ℝ (Fin d)} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin d)} (hball : Metric.ball a r ⊆ B) :
    volume (B ∆ ((· + h) '' B)) ≤
      ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) * volume B := by
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  exact (measure_mono symmDiff_translate_subset_cthickening_frontier).trans
    (volume_cthickening_frontier_le_of_convex hB hr hnorm hball)

/-! ### Volume and uniform laws on a convex averaging sequence -/

/-- For a convex averaging sequence `B`, eventually `volume (B n)` is positive. -/
theorem isConvexAveragingSequence_eventually_volume_pos {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    ∀ᶠ n in atTop, 0 < volume (B n) := by
  filter_upwards [hB.eventually_ball_subset 1] with n hn
  obtain ⟨x, hx⟩ := hn
  exact (Metric.measure_ball_pos volume x zero_lt_one).trans_le (measure_mono hx)

/-- For a convex averaging sequence `B`, `volume (B n)` is finite for every `n`. -/
theorem isConvexAveragingSequence_volume_lt_top {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) (n : ℕ) :
    volume (B n) < ∞ :=
  (hB.isBounded n).measure_lt_top

/-- For a convex averaging sequence `B`, eventually `volume.real (B n)` is positive. -/
theorem isConvexAveragingSequence_eventually_volume_real_pos {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    ∀ᶠ n in atTop, 0 < volume.real (B n) := by
  filter_upwards [isConvexAveragingSequence_eventually_volume_pos hB] with n hn
  exact ENNReal.toReal_pos hn.ne' (isConvexAveragingSequence_volume_lt_top hB n).ne

/-- The uniform law on `B n` when `B n` has positive volume, and the Dirac mass at `0` otherwise.
For a convex averaging sequence this is a probability measure for every `n`, and for large `n` it is
`(volume (B n))⁻¹ • volume.restrict (B n)`. -/
noncomputable def convexAverageMeasure {d : ℕ} (B : ℕ → Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  if volume (B n) = 0 then Measure.dirac 0 else ProbabilityTheory.cond volume (B n)

/-- The measures `convexAverageMeasure B n` attached to a convex averaging sequence are probability
measures. -/
theorem convexAverageMeasure_isProbabilityMeasure {d : ℕ} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) (n : ℕ) :
    IsProbabilityMeasure (convexAverageMeasure B n) := by
  unfold convexAverageMeasure
  split_ifs with h0
  · infer_instance
  · exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0
      (isConvexAveragingSequence_volume_lt_top hB n).ne

/-- For a convex averaging sequence, `convexAverageMeasure B n` is eventually
`(volume (B n))⁻¹ • volume.restrict (B n)`. -/
theorem convexAverageMeasure_eventually_eq_inv_smul_restrict {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    ∀ᶠ n in atTop, convexAverageMeasure B n = (volume (B n))⁻¹ • volume.restrict (B n) := by
  filter_upwards [isConvexAveragingSequence_eventually_volume_pos hB] with n hn
  simp [convexAverageMeasure, hn.ne', ProbabilityTheory.cond]

/-- For a convex averaging sequence, `convexAverageMeasure B n` is eventually the conditional
measure `ProbabilityTheory.cond volume (B n)`. -/
theorem convexAverageMeasure_eventually_eq_cond {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    ∀ᶠ n in atTop, convexAverageMeasure B n = ProbabilityTheory.cond volume (B n) := by
  filter_upwards [isConvexAveragingSequence_eventually_volume_pos hB] with n hn
  simp [convexAverageMeasure, hn.ne']

/-- For a convex averaging sequence `B`, the integral against `convexAverageMeasure B n` is
eventually the normalized integral over `B n`. -/
theorem integral_convexAverageMeasure_eventually {d : ℕ} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᶠ n in atTop, ∫ x, g x ∂(convexAverageMeasure B n) =
      (volume.real (B n))⁻¹ * ∫ x in B n, g x ∂volume := by
  filter_upwards [convexAverageMeasure_eventually_eq_inv_smul_restrict hB] with n hn
  rw [hn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real]

/-- The total-variation distance between the uniform law on a convex set `B` and its translate by
`h` is bounded by `2` times `2 ((1 + ‖h‖ / r)^d - 1)` when `B` contains an open ball of radius
`r > 0`. -/
private lemma etvDist_smul_restrict_conv_dirac_le {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Convex ℝ B) {h : EuclideanSpace ℝ (Fin d)} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin d)} (hball : Metric.ball a r ⊆ B)
    (hpos : volume B ≠ 0) (hfinite : volume B ≠ ∞) :
    etvDist ((volume B)⁻¹ • volume.restrict B)
      (Measure.conv ((volume B)⁻¹ • volume.restrict B) (Measure.dirac h)) ≤
      2 * ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume B)⁻¹ • volume.restrict B
  let T : Set (EuclideanSpace ℝ (Fin d)) := (· + h) '' B
  let c : ℝ≥0∞ := (volume B)⁻¹ * volume (B ∆ T)
  have hc_le : c ≤ ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) := by
    have hvol := volume_symmDiff_translate_le_of_convex hB hh hr hball
    calc c = (volume B)⁻¹ * volume (B ∆ T) := rfl
      _ ≤ (volume B)⁻¹ * (ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) * volume B) := by
          gcongr
      _ = ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) * ((volume B)⁻¹ * volume B) := by
          rw [mul_left_comm]
      _ = ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) := by
          rw [ENNReal.inv_mul_cancel hpos hfinite, mul_one]
  have hprob : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos hfinite
  have hadd : Measurable (fun y : EuclideanSpace ℝ (Fin d) => y + h) := measurable_add_const h
  have hTvol : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      volume (T ∩ s) = volume (B ∩ (· + h) ⁻¹' s) := by
    intro s
    have hpre : (· + h) ⁻¹' (T ∩ s) = B ∩ (· + h) ⁻¹' s := by
      ext y
      simp only [T, Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨b, hb, hb_eq⟩, hys⟩
        have : b = y := add_right_cancel hb_eq
        exact ⟨this ▸ hb, hys⟩
      · rintro ⟨hyB, hys⟩
        exact ⟨⟨y, hyB, rfl⟩, hys⟩
    rw [← measure_preimage_add_right volume h (T ∩ s), hpre]
  have hμ_apply : ∀ s, MeasurableSet s → μ s = (volume B)⁻¹ * volume (B ∩ s) := by
    intro s hs
    change ((volume B)⁻¹ • volume.restrict B) s = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm]
  have htrans_apply : ∀ s, MeasurableSet s →
      μ.translate h s = (volume B)⁻¹ * volume (B ∩ (· + h) ⁻¹' s) := by
    intro s hs
    rw [Measure.translate, Measure.map_apply hadd hs]
    change ((volume B)⁻¹ • volume.restrict B) ((· + h) ⁻¹' s) = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hadd hs), Set.inter_comm]
  have hconv : Measure.conv μ (Measure.dirac h) = μ.translate h := by
    rw [Measure.conv_dirac]
    rfl
  change etvDist μ (Measure.conv μ (Measure.dirac h)) ≤ _
  rw [hconv]
  have hle1 : ∀ s, MeasurableSet s → μ s ≤ μ.translate h s + c := by
    intro s hs
    have hsub : B ∩ s ⊆ (T ∩ s) ∪ (B ∆ T) := by
      intro x hx
      by_cases hxT : x ∈ T
      · exact Or.inl ⟨hxT, hx.2⟩
      · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx.1, hxT⟩))
    have hvol : volume (B ∩ s) ≤ volume (T ∩ s) + volume (B ∆ T) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hμ_apply s hs, htrans_apply s hs, ← hTvol s]
    calc (volume B)⁻¹ * volume (B ∩ s)
        ≤ (volume B)⁻¹ * (volume (T ∩ s) + volume (B ∆ T)) := by gcongr
      _ = (volume B)⁻¹ * volume (T ∩ s) + c := by rw [mul_add]
  have hle2 : ∀ s, MeasurableSet s → μ.translate h s ≤ μ s + c := by
    intro s hs
    have hsub : T ∩ s ⊆ (B ∩ s) ∪ (B ∆ T) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, hx.2⟩
      · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx.1, hxB⟩))
    have hvol : volume (T ∩ s) ≤ volume (B ∩ s) + volume (B ∆ T) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hμ_apply s hs, htrans_apply s hs, ← hTvol s]
    calc (volume B)⁻¹ * volume (T ∩ s)
        ≤ (volume B)⁻¹ * (volume (B ∩ s) + volume (B ∆ T)) := by gcongr
      _ = (volume B)⁻¹ * volume (B ∩ s) + c := by rw [mul_add]
  have hfin_trans : IsFiniteMeasure (μ.translate h) := by
    rw [Measure.translate]
    infer_instance
  calc etvDist μ (μ.translate h) ≤ 2 * c :=
        Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le hle1 hle2
    _ ≤ 2 * ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) := by gcongr

/-- The bound `2 * ofReal (2 * ((1 + h / r)^d - 1))` tends to `0` as `r → ∞`. -/
private lemma tendsto_two_mul_ofReal_one_add_div_pow_sub_one_atTop {d : ℕ} (h : ℝ) :
    Tendsto (fun r : ℝ => 2 * ENNReal.ofReal (2 * ((1 + h / r) ^ d - 1))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ => h / r) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop) h
  have h1 : Tendsto (fun r : ℝ => 1 + h / r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have h2 : Tendsto (fun r : ℝ => (1 + h / r) ^ d) atTop (𝓝 1) := by
    simpa using h1.pow d
  have h3 : Tendsto (fun r : ℝ => (1 + h / r) ^ d - 1) atTop (𝓝 0) := by
    simpa using h2.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have h4 : Tendsto (fun r : ℝ => 2 * ((1 + h / r) ^ d - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h3
  have h5 : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * ((1 + h / r) ^ d - 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h4
  simpa using ENNReal.Tendsto.const_mul h5 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))

/-- For a convex averaging sequence `B`, the uniform laws on `B n` are asymptotically invariant. -/
theorem isAsymptoticallyInvariant_convexAverageMeasure {d : ℕ}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Measure.IsAsymptoticallyInvariant (convexAverageMeasure B) atTop := by
  constructor
  · refine ⟨1, by simp, fun n => ?_⟩
    have hprob := convexAverageMeasure_isProbabilityMeasure hB n
    simp
  · intro h
    by_cases hh : h = 0
    · subst hh
      have hzero : ∀ n, etvDist (convexAverageMeasure B n)
          (Measure.conv (convexAverageMeasure B n) (Measure.dirac 0)) = 0 := by
        intro n
        have hprob := convexAverageMeasure_isProbabilityMeasure hB n
        rw [Measure.conv_dirac]
        have hmap : (convexAverageMeasure B n).map
            (fun y : EuclideanSpace ℝ (Fin d) => y + 0) = convexAverageMeasure B n := by
          simp
        rw [hmap, etvDist_self]
      simp [hzero]
    · rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hlim : ∀ᶠ r : ℝ in atTop,
          2 * ENNReal.ofReal (2 * ((1 + ‖h‖ / r) ^ d - 1)) ≤ ε :=
        (ENNReal.tendsto_nhds_zero.mp (tendsto_two_mul_ofReal_one_add_div_pow_sub_one_atTop (d := d) ‖h‖)) ε hε
      obtain ⟨r, hrε, hr1⟩ := (hlim.and (eventually_ge_atTop (1 : ℝ))).exists
      have hr : 0 < r := by linarith
      filter_upwards [hB.eventually_ball_subset r, isConvexAveragingSequence_eventually_volume_pos hB]
        with n hball hpos
      obtain ⟨a, hballa⟩ := hball
      have hpos' : volume (B n) ≠ 0 := hpos.ne'
      have hfinite : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
      have hcond : convexAverageMeasure B n = (volume (B n))⁻¹ • volume.restrict (B n) := by
        simp [convexAverageMeasure, hpos', ProbabilityTheory.cond]
      rw [hcond]
      exact (etvDist_smul_restrict_conv_dirac_le (hB.convex n) hh hr hballa hpos' hfinite).trans hrε

end Kallenberg.Internal.ErgodicTheory
