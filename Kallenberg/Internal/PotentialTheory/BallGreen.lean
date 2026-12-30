/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.GreenianDomains
-- `import all` for the private `not_exists_ae_domainExitTime_lt_top_fin_zero`
import all Kallenberg.Internal.PotentialTheory.GreenianDomains
public import Kallenberg.Internal.PotentialTheory.SphericalGreen
public import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.PotentialSphereUniform
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.MetricSpace.Thickening

/-! # Auxiliary results: Ball averages and separated bounds

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.BallGreen

/-- The Green potential of Lebesgue measure on a ball not containing the pole equals the volume
of the ball times the Green function at the centre. -/
theorem average {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (x y : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hc : Metric.closedBall y r ⊆ D) (hx : x ∉ Metric.ball y r) :
    greenPotential Q D (volume.restrict (Metric.ball y r)) x =
      volume (Metric.ball y r) * greenFunction Q D x y := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let φ : ℝ → ℝ≥0∞ := (Set.Iio r).indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator measurableSet_Iio
  let g : E → ℝ≥0∞ := fun z => greenFunction Q D z x
  have hg : Measurable g :=
    (measurable_greenFunction hQ hD).comp (measurable_id.prodMk measurable_const)
  have hshift : (∫⁻ z in Metric.ball y r, g z) =
      ∫⁻ w in Metric.ball (0 : E) r, g (y + w) := by
    have hmp : MeasurePreserving (fun w : E => y + w) volume volume :=
      measurePreserving_add_left volume y
    have hmeas_ball : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
    have h := hmp.setLIntegral_comp_preimage (s := Metric.ball y r) hmeas_ball hg
    have hpre : (fun w : E => y + w) ⁻¹' Metric.ball y r = Metric.ball (0 : E) r := by
      ext w
      simp [Metric.mem_ball]
    rw [hpre] at h
    exact h.symm
  have hball_eq : (∫⁻ w in Metric.ball (0 : E) r, g (y + w)) =
      ∫⁻ w : E, g (y + w) * φ ‖w‖ := by
    have hball_s : Metric.ball (0 : E) r = {w : E | ‖w‖ < r} := by
      ext w
      simp [Metric.mem_ball]
    have hs : MeasurableSet {w : E | ‖w‖ < r} :=
      measurableSet_lt continuous_norm.measurable measurable_const
    rw [hball_s, ← lintegral_indicator hs]
    refine lintegral_congr fun w => ?_
    by_cases hw : ‖w‖ < r <;> simp [φ, Set.indicator, hw]
  have hpolG := lintegral_polar_sphereUniform (E := E) y hg hφ
  let A : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1))
  have hA : Measurable A := (measurable_id.pow_const _).ennreal_ofReal
  have hsphere : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * φ s *
          (∫⁻ z, g z ∂sphereUniform y s) =
        ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * φ s * greenFunction Q D y x := by
    intro s hs
    by_cases hsr : s < r
    · have hcs : Metric.closedBall y s ⊆ D :=
        (Metric.closedBall_subset_closedBall hsr.le).trans hc
      have hxs : x ∉ Metric.ball y s := fun hmem => hx (Metric.ball_subset_ball hsr.le hmem)
      have hφs : φ s = 1 := by simp [φ, hsr]
      rw [hφs, mul_one]
      change ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) *
          (∫⁻ z, greenFunction Q D z x ∂sphereUniform y s) =
        ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * greenFunction Q D y x
      rw [SphericalGreen.lintegral_greenFunction_sphereUniform hQ hD y x hs hcs hxs]
    · have hφs : φ s = 0 := by simp [φ, hsr]
      rw [hφs]
      simp
  have hrad : (∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * φ s *
        (∫⁻ z, g z ∂sphereUniform y s) ∂volume) =
      (∫⁻ s in Set.Ioi (0 : ℝ), A s * φ s ∂volume) * greenFunction Q D y x := by
    calc
      (∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * φ s *
            (∫⁻ z, g z ∂sphereUniform y s) ∂volume)
          = ∫⁻ s in Set.Ioi (0 : ℝ),
              (A s * φ s) * greenFunction Q D y x ∂volume := by
                refine lintegral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                exact hsphere s hs
      _ = (∫⁻ s in Set.Ioi (0 : ℝ), A s * φ s ∂volume) * greenFunction Q D y x :=
                lintegral_mul_const _ (hA.mul hφ)
  have hinner_one (s : ℝ) :
      (∫⁻ z : E, (1 : ℝ≥0∞) ∂sphereUniform y s) = 1 := by
    rw [lintegral_const]
    have hprob : IsProbabilityMeasure (sphereUniform y s) :=
      isProbabilityMeasure_sphereUniform y s
    rw [measure_univ]
    simp
  have hvol0 : (∫⁻ w : E, φ ‖w‖) = volume (Metric.ball (0 : E) r) := by
    have hball_s : Metric.ball (0 : E) r = {w : E | ‖w‖ < r} := by
      ext w
      simp [Metric.mem_ball]
    have hpt : (fun w : E => φ ‖w‖) =
        ({w : E | ‖w‖ < r}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext w
      by_cases hw : ‖w‖ < r <;> simp [φ, Set.indicator, hw]
    rw [hpt, lintegral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
      setLIntegral_one, hball_s]
  have hvol_polar : volume (Metric.ball (0 : E) r) =
      (volume : Measure E).toSphere Set.univ *
        ∫⁻ s in Set.Ioi (0 : ℝ), A s * φ s ∂volume := by
    have hpol1 := lintegral_polar_sphereUniform (E := E) y
      (g := fun _ => (1 : ℝ≥0∞)) measurable_const hφ
    have hleft : (∫⁻ w : E, (1 : ℝ≥0∞) * φ ‖w‖) = volume (Metric.ball (0 : E) r) := by
      simpa only [one_mul] using hvol0
    rw [hleft] at hpol1
    rw [hpol1]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [hinner_one s, mul_one]
  have hball_y : volume (Metric.ball y r) = volume (Metric.ball (0 : E) r) :=
    Measure.addHaar_ball_center volume y r
  calc
    greenPotential Q D (volume.restrict (Metric.ball y r)) x
        = ∫⁻ z in Metric.ball y r, greenFunction Q D x z := by
            rw [greenPotential]
    _ = ∫⁻ z in Metric.ball y r, greenFunction Q D z x := by
            refine lintegral_congr fun z => ?_
            rw [greenFunction_comm hQ hD x z]
    _ = ∫⁻ z in Metric.ball y r, g z := by
            simp only [g]
    _ = ∫⁻ w in Metric.ball (0 : E) r, g (y + w) := hshift
    _ = ∫⁻ w : E, g (y + w) * φ ‖w‖ := hball_eq
    _ = (volume : Measure E).toSphere Set.univ *
          ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * φ s *
              (∫⁻ z, g z ∂sphereUniform y s) ∂volume := hpolG
    _ = (volume : Measure E).toSphere Set.univ *
          ((∫⁻ s in Set.Ioi (0 : ℝ), A s * φ s ∂volume) * greenFunction Q D y x) := by
            rw [hrad]
    _ = volume (Metric.ball (0 : E) r) * greenFunction Q D y x := by
            rw [← mul_assoc, ← hvol_polar]
    _ = volume (Metric.ball y r) * greenFunction Q D x y := by
            rw [← hball_y, greenFunction_comm hQ hD y x]

/-- Away from an open set containing a compact set, the Green function is uniformly bounded. -/
theorem separated {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D K B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (hK : IsCompact K) (hKD : K ⊆ D) (h : IsOpen B) (hKB : K ⊆ B) :
    ∃ C : ℝ≥0, ∀ x ∉ B, ∀ y ∈ K, greenFunction Q D x y ≤ C := by
  classical
  by_cases hKempty : K = ∅
  · refine ⟨0, ?_⟩
    intro x _ y hyK
    rw [hKempty] at hyK
    exact hyK.elim
  by_cases hd0 : d = 0
  · subst d
    exfalso
    rcases hG with h3 | hfin
    · omega
    · obtain ⟨y, hyK⟩ := Set.nonempty_iff_ne_empty.mpr hKempty
      have hyD : y ∈ D := hKD hyK
      exact (not_exists_ae_domainExitTime_lt_top_fin_zero hQ) ⟨y, hyD, hfin y hyD⟩
  let ballGreenNeZero : NeZero d := ⟨hd0⟩
  have hDB_open : IsOpen (D ∩ B) := hD.inter h
  have hKDB : K ⊆ D ∩ B := fun y hy => ⟨hKD hy, hKB hy⟩
  obtain ⟨δ, hδpos, hδsub⟩ := hK.exists_cthickening_subset_open hDB_open hKDB
  let r : ℝ := δ / 2
  have hrpos : 0 < r := half_pos hδpos
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + r + 1)
  have hS_bounded : Bornology.IsBounded S := Metric.isBounded_ball
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le (B := S) hQ hD hG hS_bounded
  let v : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hv0 : v ≠ 0 := by
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
      Metric.measure_ball_pos volume 0 hrpos
    exact ne_of_gt hpos
  have hvt : v ≠ ⊤ := by
    have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
      measure_ball_lt_top
    exact ne_of_lt hlt
  let C' : ℝ≥0 := C * v.toNNReal⁻¹
  have hC'_coe : (C' : ℝ≥0∞) = (C : ℝ≥0∞) / v := by
    have hdiv_ne_top : (C : ℝ≥0∞) / v ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.coe_ne_top hv0
    rw [← ENNReal.coe_toNNReal hdiv_ne_top]
    congr 1
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe]
    simp [C', div_eq_mul_inv]
  refine ⟨C', ?_⟩
  intro x hxB y hyK
  have hr_lt_delta : r < δ := by
    dsimp [r]
    linarith [hδpos]
  have hclosed_cthick : Metric.closedBall y r ⊆ Metric.cthickening δ K :=
    (Metric.closedBall_subset_cthickening hyK r).trans
      (Metric.cthickening_mono hr_lt_delta.le K)
  have hclosed_sub_D : Metric.closedBall y r ⊆ D :=
    hclosed_cthick.trans (hδsub.trans Set.inter_subset_left)
  have hx_not_ball : x ∉ Metric.ball y r := by
    intro hmem
    have hdist : dist x y < δ := by
      have hxy : dist x y < r := Metric.mem_ball.mp hmem
      dsimp [r] at hxy
      linarith [hδpos]
    have hx_cthick : x ∈ Metric.cthickening δ K :=
      Metric.mem_cthickening_of_dist_le x y δ K hyK hdist.le
    exact hxB (hδsub hx_cthick).2
  have hball_subset_S : Metric.ball y r ⊆ S := by
    intro z hz
    have hzy : dist z y < r := Metric.mem_ball.mp hz
    have hy0 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hKR hyK)
    have hz0 : dist z 0 < R + r + 1 := by
      calc
        dist z 0 ≤ dist z y + dist y 0 := dist_triangle z y 0
        _ < r + R := add_lt_add_of_lt_of_le hzy hy0
        _ ≤ R + r + 1 := by linarith
    exact Metric.mem_ball.mpr hz0
  have havg := average hQ hD x y hclosed_sub_D hx_not_ball
  have hmono : greenPotential Q D (volume.restrict (Metric.ball y r)) x ≤
      greenPotential Q D (volume.restrict S) x :=
    lintegral_mono' (Measure.restrict_mono hball_subset_S le_rfl) le_rfl
  have hGmul : greenFunction Q D x y * volume (Metric.ball y r) ≤ (C : ℝ≥0∞) := by
    calc
      greenFunction Q D x y * volume (Metric.ball y r)
          = volume (Metric.ball y r) * greenFunction Q D x y := mul_comm _ _
      _ = greenPotential Q D (volume.restrict (Metric.ball y r)) x := havg.symm
      _ ≤ greenPotential Q D (volume.restrict S) x := hmono
      _ ≤ (C : ℝ≥0∞) := hC x
  have hv_eq : volume (Metric.ball y r) = v := by
    simpa [v] using Measure.addHaar_ball_center volume y r
  have hGv : greenFunction Q D x y * v ≤ (C : ℝ≥0∞) := by
    rw [hv_eq] at hGmul
    exact hGmul
  have hGdiv : greenFunction Q D x y ≤ (C : ℝ≥0∞) / v :=
    (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt)).2 hGv
  calc
    greenFunction Q D x y ≤ (C : ℝ≥0∞) / v := hGdiv
    _ = (C' : ℝ≥0∞) := hC'_coe.symm

end Kallenberg.Internal.PotentialTheory.BallGreen
