/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Auxiliary results: The volume of the neighborhood of the boundary of a convex set

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- Step for [kallenberg2021], Lemma A6.5 (ii): the bound for a convex set that contains the open
ball of center `0` and radius `r`. -/
private theorem volume_cthickening_frontier_le_of_convex_zero
    {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hx : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ B) :
    volume (Metric.cthickening ε (frontier B)) ≤
      ENNReal.ofReal (2 * ((1 + ε / r) ^ d - 1)) * volume B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hBuniv : B = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ B := hx (Metric.mem_ball_self hr)
      rwa [Subsingleton.elim y 0]
    simp [hBuniv]
  · let a : ℝ := ε / r
    have ha : 0 < a := div_pos hε hr
    let U : Set (EuclideanSpace ℝ (Fin d)) := interior B
    let F : Set (EuclideanSpace ℝ (Fin d)) := closure B
    have hFconv : Convex ℝ F := hB.closure
    have hfront : volume (frontier B) = 0 := hB.addHaar_frontier volume
    have hUvol : volume U = volume B := measure_interior_of_null_frontier hfront
    have hFvol : volume F = volume B := measure_closure_of_null_frontier hfront
    have houter : Metric.cthickening ε (frontier B) ⊆ (1 + a) • F := by
      rw [isClosed_frontier.cthickening_eq_biUnion_closedBall hε.le]
      rintro y hy
      simp only [Set.mem_iUnion, Metric.mem_closedBall] at hy
      obtain ⟨z, hzfront, hzy⟩ := hy
      have hfball : a⁻¹ • (y - z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖a⁻¹ • (y - z)‖ = a⁻¹ * ‖y - z‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
          _ = a⁻¹ * dist y z := by rw [dist_eq_norm]
          _ ≤ a⁻¹ * ε := mul_le_mul_of_nonneg_left hzy (inv_pos.mpr ha).le
          _ = r := by
              change (ε / r)⁻¹ * ε = r
              rw [inv_div, div_mul_cancel₀ _ hε.ne']
      have hfF : a⁻¹ • (y - z) ∈ F := by
        have hsubset : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ⊆ F := closure_mono hx
        apply hsubset
        rwa [closure_ball (0 : EuclideanSpace ℝ (Fin d)) hr.ne']
      have hy_eq : y = z + a • (a⁻¹ • (y - z)) := by
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
        abel
      rw [hy_eq, hFconv.add_smul zero_le_one ha.le, one_smul]
      exact Set.add_mem_add (frontier_subset_closure hzfront) (Set.smul_mem_smul_set hfF)
    have hinner : ∀ (_ha1 : a < 1), (1 - a) • U ⊆ (Metric.cthickening ε (frontier B))ᶜ := by
      intro ha1 y hy yct
      rw [Set.mem_smul_set] at hy
      obtain ⟨u, hu, huy⟩ := hy
      rw [isClosed_frontier.cthickening_eq_biUnion_closedBall hε.le] at yct
      simp only [Set.mem_iUnion, Metric.mem_closedBall] at yct
      obtain ⟨z, hzfront, hzy⟩ := yct
      have hfball : a⁻¹ • (y - z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖a⁻¹ • (y - z)‖ = a⁻¹ * ‖y - z‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
          _ = a⁻¹ * dist y z := by rw [dist_eq_norm]
          _ ≤ a⁻¹ * ε := mul_le_mul_of_nonneg_left hzy (inv_pos.mpr ha).le
          _ = r := by
              change (ε / r)⁻¹ * ε = r
              rw [inv_div, div_mul_cancel₀ _ hε.ne']
      have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ F := by
        rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) hr.ne']
        exact closure_mono hx
      have hfF : a⁻¹ • (y - z) ∈ F := hball_sub hfball
      have hfnegF : -(a⁻¹ • (y - z)) ∈ F := by
        apply hball_sub
        simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hfball
      have hzU : z ∈ U := by
        have hcomb := hB.combo_interior_closure_subset_interior (a := 1 - a) (b := a)
          (sub_pos.mpr ha1) ha.le (by ring)
        have hz_eq : z = (1 - a) • u + a • (-(a⁻¹ • (y - z))) := by
          have hf : a • (a⁻¹ • (y - z)) = y - z := by
            rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
          rw [huy, smul_neg, hf]
          abel
        rw [hz_eq]
        exact hcomb (Set.add_mem_add (Set.smul_mem_smul_set hu) (Set.smul_mem_smul_set hfnegF))
      exact (Set.disjoint_left.mp disjoint_interior_frontier) hzU hzfront
    by_cases htop : volume B = ∞
    · have hcoef_pos : 0 < 2 * ((1 + a) ^ d - 1) := by
        have h1a : (1 : ℝ) < 1 + a := by linarith
        have hpow : (1 : ℝ) < (1 + a) ^ d := one_lt_pow₀ h1a hd.ne'
        nlinarith
      have hcoef_ne : ENNReal.ofReal (2 * ((1 + a) ^ d - 1)) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]
        exact hcoef_pos
      rw [htop, ENNReal.mul_top hcoef_ne]
      exact le_top
    · have hsmulF : volume ((1 + a) • F) = ENNReal.ofReal ((1 + a) ^ d) * volume B := by
        calc volume ((1 + a) • F)
            = ENNReal.ofReal ((1 + a) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * volume F :=
              Measure.addHaar_smul_of_nonneg volume (by linarith) F
          _ = ENNReal.ofReal ((1 + a) ^ d) * volume B := by
              rw [finrank_euclideanSpace_fin, hFvol]
      have hsmulU (ha1 : a < 1) :
          volume ((1 - a) • U) = ENNReal.ofReal ((1 - a) ^ d) * volume B := by
        calc volume ((1 - a) • U)
            = ENNReal.ofReal ((1 - a) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * volume U :=
              Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ha1.le) U
          _ = ENNReal.ofReal ((1 - a) ^ d) * volume B := by
              rw [finrank_euclideanSpace_fin, hUvol]
      rcases lt_or_ge a 1 with ha1 | ha1
      · have hsub : (1 - a) • U ⊆ (1 + a) • F := by
          intro y hy
          rw [Set.mem_smul_set] at hy
          obtain ⟨u, hu, rfl⟩ := hy
          have h0F : (0 : EuclideanSpace ℝ (Fin d)) ∈ F := by
            exact subset_closure (hx (Metric.mem_ball_self hr))
          have hsmul_mem_F : (1 - a) • u ∈ F :=
            hFconv.smul_mem_of_zero_mem h0F (subset_closure (interior_subset hu))
              ⟨sub_nonneg.mpr ha1.le, sub_le_self 1 ha.le⟩
          exact hFconv.mem_smul_of_zero_mem h0F hsmul_mem_F (by linarith)
        have hU_null : NullMeasurableSet ((1 - a) • U) volume :=
          (isOpen_interior.smul₀ (sub_pos.mpr ha1).ne').measurableSet.nullMeasurableSet
        have hU_fin : volume ((1 - a) • U) ≠ ∞ := by
          rw [hsmulU ha1]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
        have hCsub : Metric.cthickening ε (frontier B) ⊆ (1 + a) • F \ (1 - a) • U :=
          fun y hy => ⟨houter hy, fun hyU => (hinner ha1 hyU) hy⟩
        have hgeom : 2 ≤ (1 + a) ^ d + (1 - a) ^ d := by
          have h1 := one_add_mul_le_pow (a := a) (show -2 ≤ a by linarith) d
          have h2 := one_add_mul_le_pow (a := -a) (show -2 ≤ -a by linarith) d
          have h2' : 1 - (d : ℝ) * a ≤ (1 - a) ^ d := by
            have h := h2
            rw [show (1 : ℝ) + (d : ℝ) * (-a) = 1 - (d : ℝ) * a by ring,
                show (1 : ℝ) + -a = 1 - a by ring] at h
            exact h
          linarith
        have hnum_real : (1 + a) ^ d - (1 - a) ^ d ≤ 2 * ((1 + a) ^ d - 1) := by
          linarith
        calc volume (Metric.cthickening ε (frontier B))
            ≤ volume ((1 + a) • F \ (1 - a) • U) := measure_mono hCsub
          _ = volume ((1 + a) • F) - volume ((1 - a) • U) :=
              measure_sdiff hsub hU_null hU_fin
          _ = ENNReal.ofReal ((1 + a) ^ d) * volume B -
                ENNReal.ofReal ((1 - a) ^ d) * volume B := by
              rw [hsmulF, hsmulU ha1]
          _ = ENNReal.ofReal ((1 + a) ^ d - (1 - a) ^ d) * volume B := by
              rw [← ENNReal.sub_mul (fun _ _ => htop),
                ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr ha1.le) d)]
          _ ≤ ENNReal.ofReal (2 * ((1 + a) ^ d - 1)) * volume B :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hnum_real) zero_le
      · have h2 : (2 : ℝ) ≤ (1 + a) ^ d := by
          have h1a : (2 : ℝ) ≤ 1 + a := by linarith
          have hpow : (2 : ℝ) ^ d ≤ (1 + a) ^ d := pow_le_pow_left₀ (by norm_num) h1a d
          have h2d : (2 : ℝ) ≤ 2 ^ d := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
            simpa using this
          exact h2d.trans hpow
        calc volume (Metric.cthickening ε (frontier B))
            ≤ volume ((1 + a) • F) := measure_mono houter
          _ = ENNReal.ofReal ((1 + a) ^ d) * volume B := hsmulF
          _ ≤ ENNReal.ofReal (2 * ((1 + a) ^ d - 1)) * volume B :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by nlinarith)) zero_le

/-- Translation commutes with closed metric thickening. -/
private lemma cthickening_vadd_eq_vadd_cthickening {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.cthickening ε ((-x) +ᵥ C) = (-x) +ᵥ Metric.cthickening ε C := by
  ext y
  rw [Metric.mem_cthickening_iff, Set.mem_vadd_set]
  constructor
  · intro hy
    refine ⟨y + x, ?_, by rw [vadd_eq_add]; abel⟩
    rw [Metric.mem_cthickening_iff]
    have h2 : Metric.infEDist y ((-x) +ᵥ C) = Metric.infEDist (y + x) C := by
      have h := Metric.infEDist_image (isometry_vadd (EuclideanSpace ℝ (Fin d)) (-x)) (x := y + x) (t := C)
      have hx' : (-x) +ᵥ (y + x) = y := by rw [vadd_eq_add]; abel
      rwa [hx'] at h
    rwa [← h2]
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_cthickening_iff] at hz
    have h := Metric.infEDist_image (isometry_vadd (EuclideanSpace ℝ (Fin d)) (-x)) (x := z) (t := C)
    rw [Set.image_vadd] at h
    rw [h]
    exact hz

/-- [kallenberg2021], Lemma A6.5 (ii): the volume of the points at distance at most `ε` from the
boundary of a convex set `B` containing an open ball of radius `r > 0` is at most
`2 ((1 + ε / r)^d - 1)` times the volume of `B`. -/
theorem volume_cthickening_frontier_le_of_convex
    {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : Metric.ball x r ⊆ B) :
    volume (Metric.cthickening ε (frontier B)) ≤
      ENNReal.ofReal (2 * ((1 + ε / r) ^ d - 1)) * volume B := by
  let B' : Set (EuclideanSpace ℝ (Fin d)) := (-x) +ᵥ B
  have hB' : Convex ℝ B' := hB.vadd (-x)
  have hx' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ B' := by
    let e : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) := IsometryEquiv.vaddConst (-x)
    have he_apply : ∀ y, e y = y - x := fun y => by simp [e, sub_eq_add_neg]
    have himg : e '' Metric.ball x r = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      have h := e.image_ball x r
      have hxe : e x = 0 := by simp [e]
      rwa [hxe] at h
    have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ e '' B := by
      rw [← himg]
      exact Set.image_mono hx
    intro y hy
    obtain ⟨b, hb, rfl⟩ := hmem hy
    rw [Set.mem_vadd_set]
    refine ⟨b, hb, ?_⟩
    rw [vadd_eq_add, he_apply]
    abel
  have hzero := volume_cthickening_frontier_le_of_convex_zero hB' hr hε hx'
  have hB'vol : volume B' = volume B := by
    dsimp [B']
    exact measure_vadd volume (-x) B
  have hcthick : volume (Metric.cthickening ε (frontier B)) =
      volume (Metric.cthickening ε (frontier B')) := by
    have hfront : frontier B' = (-x) +ᵥ frontier B := ((Homeomorph.vadd (-x)).image_frontier B).symm
    have hcth : Metric.cthickening ε (frontier B') = (-x) +ᵥ Metric.cthickening ε (frontier B) := by
      rw [hfront]
      exact cthickening_vadd_eq_vadd_cthickening x ε (frontier B)
    rw [hcth, measure_vadd volume (-x)]
  rw [hcthick, ← hB'vol]
  exact hzero

end Kallenberg.Internal.ErgodicTheory
