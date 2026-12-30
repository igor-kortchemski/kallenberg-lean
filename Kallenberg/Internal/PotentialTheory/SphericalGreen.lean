/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation
-- `import all` for the private `domainExitTime_ball_lt_of_closedBall_subset`
import all Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation
import Kallenberg.Internal.PotentialTheory.GreenSplit
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.ConeBoundaryRegularity
import Kallenberg.Internal.PotentialTheory.PotentialBallMean
import Kallenberg.Internal.PotentialTheory.UniformSphereExit
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Mean over an interior sphere

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.SphericalGreen

/-- A point of the frontier of `D \ ball x r` inside `D` lies on the sphere. -/
private lemma mem_sphere_of_mem_frontier_diff_ball {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x a : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (ha : a ∈ frontier (D \ Metric.ball x r) ∩ D) :
    a ∈ Metric.sphere x r := by
  rw [Metric.mem_sphere]
  have ha_front : a ∈ frontier (D \ Metric.ball x r) := ha.1
  rw [frontier] at ha_front
  apply le_antisymm
  · by_contra hle
    rw [not_le] at hle
    have hopen : IsOpen (D ∩ {y : EuclideanSpace ℝ (Fin d) | r < dist y x}) := by
      refine hD.inter ?_
      exact isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hsub : D ∩ {y : EuclideanSpace ℝ (Fin d) | r < dist y x} ⊆
        D \ Metric.ball x r := by
      rintro y ⟨hyD, hyr⟩
      refine ⟨hyD, ?_⟩
      rw [Metric.mem_ball, not_lt]
      exact hyr.le
    have haU : a ∈ D ∩ {y : EuclideanSpace ℝ (Fin d) | r < dist y x} := ⟨ha.2, hle⟩
    exact ha_front.2 (mem_interior.2 ⟨_, hsub, hopen, haU⟩)
  · have hsub : D \ Metric.ball x r ⊆ (Metric.ball x r)ᶜ := fun y hy => hy.2
    have hcl : closure (D \ Metric.ball x r) ⊆ (Metric.ball x r)ᶜ :=
      closure_minimal hsub Metric.isOpen_ball.isClosed_compl
    have ha' : a ∈ (Metric.ball x r)ᶜ := hcl ha_front.1
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at ha'
    exact ha'

/-- The spherical cone around a point of the sphere points into the exterior of the ball. -/
private lemma sphericalCone_subset_compl_ball {d : ℕ}
    {x a : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ Metric.sphere x r) :
    sphericalCone a (a - x) (r / 2) ⊆ (Metric.ball x r)ᶜ := by
  intro y hy
  rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
  have hnormv : ‖a - x‖ = r := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.1 ha
  have hinner : 0 ≤ inner ℝ (y - a) (a - x) :=
    (mul_nonneg (by linarith) (norm_nonneg (y - a))).trans hy
  have hsq : r ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [← hnormv]
    have hdecomp : y - x = (y - a) + (a - x) := by abel
    rw [hdecomp, norm_add_sq_real]
    linarith [hinner, sq_nonneg (‖y - a‖)]
  have hle : |r| ≤ |‖y - x‖| := (sq_le_sq.mp hsq)
  simpa [abs_of_nonneg hr.le, abs_of_nonneg (norm_nonneg (y - x))] using hle

/-- Every point of the sphere is a regular boundary point of the ball. -/
private lemma isRegularBoundaryPoint_ball_of_mem_sphere {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {x a : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ Metric.sphere x r) :
    IsRegularBoundaryPoint Q (Metric.ball x r) a := by
  have hnormv : ‖a - x‖ = r := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.1 ha
  refine isRegularBoundaryPoint_of_sphericalCone hQ (D := Metric.ball x r) (x := a)
    (by rwa [frontier_ball x hr.ne']) (a := a - x) (c := r / 2) (by linarith)
    (by rw [hnormv]; linarith) ?_
  filter_upwards with y hy
  exact sphericalCone_subset_compl_ball hr ha hy

/-- The complement of a closed ball inside an open set is closed in the open set with regular
boundary. -/
private lemma isRegularClosedIn_diff_ball {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall x r ⊆ D) :
    IsRegularClosedIn Q D (D \ Metric.ball x r) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := D \ Metric.ball x r
  have hDB : D \ B = Metric.ball x r := by
    have hsub : Metric.ball x r ⊆ D := Metric.ball_subset_closedBall.trans hc
    ext z
    simp only [B, Set.mem_sdiff]
    constructor
    · rintro ⟨hzD, h⟩
      by_contra hzb
      exact h ⟨hzD, hzb⟩
    · intro hzb
      exact ⟨hsub hzb, fun h => h.2 hzb⟩
  refine ⟨⟨(Metric.ball x r)ᶜ, Metric.isOpen_ball.isClosed_compl, ?_⟩, ?_⟩
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  · intro a ha
    have ha_sphere : a ∈ Metric.sphere x r :=
      mem_sphere_of_mem_frontier_diff_ball hD ha
    have hreg := isRegularBoundaryPoint_ball_of_mem_sphere hQ hr ha_sphere
    have haD : a ∈ D := ha.2
    have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    filter_upwards [hreg.2, hT.ae_eval_zero a] with ω hτ hω0
    have hposD : 0 < domainExitTime D ω := by
      apply domainExitTime_pos_of_mem hD
      rw [hω0]
      exact haD
    have hmin := TraceHit.minExit D B ω
    rw [hDB] at hmin
    rw [hτ] at hmin
    by_contra hne
    have hposB : 0 < hittingPos
        (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) B ω :=
      bot_lt_iff_ne_bot.mpr hne
    have hminpos : 0 < min (domainExitTime D ω)
        (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) B ω) :=
      lt_min hposD hposB
    rw [← hmin] at hminpos
    exact lt_irrefl _ hminpos

/-- Supporting computation for the proof of [kallenberg2021], Theorem 34.8: the mean over an
interior sphere of the Green function is its value at the centre, for a second point outside the
open ball. -/
theorem lintegral_greenFunction_sphereUniform {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (x y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall x r ⊆ D) (hy : y ∉ Metric.ball x r) :
    (∫⁻ z, greenFunction Q D z y ∂sphereUniform x r) = greenFunction Q D x y := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin d)) := D \ Metric.ball x r
  have hB : IsRegularClosedIn Q D B := by
    simpa only [B] using isRegularClosedIn_diff_ball hQ hD hr hc
  have hDB : D \ B = Metric.ball x r := by
    have hsub : Metric.ball x r ⊆ D := Metric.ball_subset_closedBall.trans hc
    ext z
    simp only [B, Set.mem_sdiff]
    constructor
    · rintro ⟨hzD, h⟩
      by_contra hzb
      exact h ⟨hzD, hzb⟩
    · intro hzb
      exact ⟨hsub hzb, fun h => h.2 hzb⟩
  have hx : x ∈ D := hc (Metric.mem_closedBall_self hr.le)
  have hyDB : y ∉ D \ B := by
    rw [hDB]
    exact hy
  have hball_zero : greenFunction Q (D \ B) x y = 0 := by
    rw [greenFunction]
    have hzero : (fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q (D \ B) t x y)) = fun _ => 0 := by
      funext t
      rw [killedDensity_of_notMem_right (t := t) x hyDB, ENNReal.ofReal_zero]
    rw [hzero, lintegral_zero]
  have hsplit := greenFunction_eq_add_lintegral_hittingKernel hQ hD hB hx y
  rw [hball_zero, zero_add] at hsplit
  let κ : Measure (EuclideanSpace ℝ (Fin d)) :=
    hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x
  obtain ⟨hKsupp, -, hKlaw⟩ := TraceHit.law hQ hD hB hx
  have hKsupp' : κ Bᶜ = 0 := hKsupp
  have hKlaw' : κ =
      ((Q x).restrict {ω | domainExitTime (D \ B) ω < domainExitTime D ω}).map
        (fun ω => ω.1 ((domainExitTime (D \ B) ω).untopD 0)) := hKlaw
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hE_ae : ∀ᵐ ω ∂Q x,
      domainExitTime (Metric.ball x r) ω < domainExitTime D ω := by
    filter_upwards [ae_domainExitTime_ball_lt_top hQ x hr, hT.ae_eval_zero x] with ω hfin hω0
    have hlt := domainExitTime_ball_lt_of_closedBall_subset (D := D) hD hr hc hω0 hfin
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
    rw [← ht, WithTop.untopD_coe] at hlt
    simpa [ht] using hlt
  rw [hDB] at hKlaw'
  have hrestrict : (Q x).restrict
      {ω | domainExitTime (Metric.ball x r) ω < domainExitTime D ω} = Q x :=
    Measure.restrict_eq_self_of_ae_mem hE_ae
  have hKsphere : κ = sphereUniform x r := by
    rw [hKlaw', hrestrict]
    exact map_domainExitTime_ball_eq_sphereUniform hQ x hr
  have haeB : ∀ᵐ z ∂κ, z ∈ B := by
    rw [ae_iff]
    have hcomp : {z : EuclideanSpace ℝ (Fin d) | z ∉ B} = Bᶜ := by
      ext z
      simp
    rw [hcomp]
    exact hKsupp'
  have hrestrictK : κ.restrict B = κ := Measure.restrict_eq_self_of_ae_mem haeB
  have hsupp1 : (∫⁻ z in B, greenFunction Q D z y ∂κ) =
      ∫⁻ z, greenFunction Q D z y ∂κ := by
    rw [hrestrictK]
  have hsupp2 : (∫⁻ z, greenFunction Q D z y ∂κ) =
      ∫⁻ z, greenFunction Q D z y ∂ sphereUniform x r := by
    rw [hKsphere]
  have hsupp_eq := hsupp1.trans hsupp2
  calc
    (∫⁻ z, greenFunction Q D z y ∂ sphereUniform x r)
        = ∫⁻ z in B, greenFunction Q D z y ∂ κ := hsupp_eq.symm
    _ = greenFunction Q D x y := hsplit.symm

end Kallenberg.Internal.PotentialTheory.SphericalGreen
