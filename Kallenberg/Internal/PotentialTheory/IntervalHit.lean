/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits
-- `import all` for the private `not_ae_domainExitTime_pos_of_dim_one`
import all Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits
public import Kallenberg.Internal.LocalTime.PointHittingTimes
-- `import all` for the private `mem_closure_of_hittingPos`
import all Kallenberg.Internal.LocalTime.PointHittingTimes
import Kallenberg.Internal.PotentialTheory.UniformSphereExit
import Kallenberg.Internal.PotentialTheory.GreenianDomains
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Internal.PotentialTheory.HalfSpaceDirichlet
import Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness

/-! # Auxiliary results: Hitting the origin in the unit interval

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace IntervalHit

/-- Every open set in `ℝ¹` has a regular boundary for Brownian motion. -/
private lemma hasRegularBoundary_of_isOpen
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin 1))} (hD : IsOpen D) :
    HasRegularBoundary Q D := by
  intro a ha
  refine ⟨ha, ?_⟩
  have hm : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)) | domainExitTime D ω = 0} :=
    measurable_domainExitTime hD (measurableSet_singleton 0)
  have hQprob : IsProbabilityMeasure (Q a) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure a
  rcases measure_domainExitTime_eq_zero_eq_zero_or_one hQ hD a with h0 | h1
  · exfalso
    have hpos : ∀ᵐ ω ∂Q a, 0 < domainExitTime D ω :=
      (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω ↦ pos_iff_ne_zero.2 hω
    have haD : a ∉ D := by
      rw [hD.frontier_eq] at ha
      exact ha.2
    exact Kallenberg.Internal.PotentialTheory.not_ae_domainExitTime_pos_of_dim_one hQ haD hpos
  · exact (mem_ae_iff_prob_eq_one hm).2 h1

/-- The complement of a point in `ℝ¹` has frontier equal to that point. -/
private lemma frontier_compl_singleton :
    frontier ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = {0} := by
  rw [frontier_compl]
  have h : frontier ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
    rw [isClosed_singleton.frontier_eq, interior_singleton, Set.sdiff_empty]
  rw [h]

/-- The exit time from a union of two sets is the minimum of the exit times. -/
private lemma hittingPos_union {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B C : Set S} {ω : Ω} :
    hittingPos X (B ∪ C) ω = min (hittingPos X B ω) (hittingPos X C ω) := by
  have anti : ∀ {U V : Set S}, U ⊆ V → hittingPos X V ω ≤ hittingPos X U ω := by
    intro U V hUV
    unfold hittingPos
    refine le_sInf ?_
    rintro _ ⟨r, ⟨hr0, hrV⟩, rfl⟩
    exact sInf_le ⟨r, ⟨hr0, hUV hrV⟩, rfl⟩
  apply le_antisymm
  · exact le_min (anti Set.subset_union_left) (anti Set.subset_union_right)
  · unfold hittingPos
    refine le_sInf ?_
    rintro _ ⟨r, ⟨hr0, hrB | hrC⟩, rfl⟩
    · exact (min_le_left _ _).trans (sInf_le ⟨r, ⟨hr0, hrB⟩, rfl⟩)
    · exact (min_le_right _ _).trans (sInf_le ⟨r, ⟨hr0, hrC⟩, rfl⟩)

/-- The exit time of the punctured unit ball is the minimum of the exit time of the ball and
the hitting time of the origin. -/
private lemma domainExitTime_puncturedBall
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) :
    domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}) ω =
      min (domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ω)
        (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω) := by
  have hcompl : (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0})ᶜ =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ ∪ {0} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  unfold domainExitTime
  rw [hcompl]
  exact hittingPos_union

/-- A continuous path at a finite hitting time of the origin is at the origin. -/
private lemma eval_hittingPos_singleton_eq_zero
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)))
    (hfin : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω < ⊤) :
    ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω).untopD 0) = 0 := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  have hsub : (r : WithTop ℝ≥0) = hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω := hr
  have hrc : IsRightContinuous fun t : ℝ≥0 ↦ ω.1 t := ω.2.isRightContinuous
  have hmem : ω.1 r ∈ closure ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
    Kallenberg.Internal.LocalTime.mem_closure_of_hittingPos hrc hsub.symm
  rw [closure_singleton, Set.mem_singleton_iff] at hmem
  have harg : (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω).untopD 0 = r := by
    rw [← hsub, WithTop.untopD_coe]
  rw [harg]
  exact hmem

/-- The closure of the punctured unit ball is contained in the closed unit ball. -/
private lemma closure_puncturedBall_subset_closedBall :
    closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  calc
    closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0})
        ⊆ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
          closure_mono Set.sdiff_subset
    _ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := closure_ball 0 one_ne_zero

/-- The function `x ↦ 1 - ‖x‖` is harmonic on a neighborhood of the punctured unit ball. -/
private lemma harmonicOnNhd_one_sub_norm :
    InnerProductSpace.HarmonicOnNhd
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖y‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}) := by
  intro x hx
  have hxne : x ≠ 0 := hx.2
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hxne
    ext i
    rw [Fin.eq_zero i]
    exact h
  have hproj : InnerProductSpace.HarmonicAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x :=
    harmonicOnNhd_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) Set.univ x
      (Set.mem_univ x)
  have hconst : InnerProductSpace.HarmonicAt
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) x :=
    InnerProductSpace.harmonicAt_const 1
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs _
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hadd : InnerProductSpace.HarmonicAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 + y 0) x :=
      hconst.add hproj
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hadd
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hev : ∀ᶠ y in 𝓝 x, y 0 < 0 :=
      hcont.continuousAt.tendsto.eventually (eventually_lt_nhds hneg)
    filter_upwards [hev] with y hy
    rw [hnorm y, abs_of_neg hy]
    ring
  · have hsub : InnerProductSpace.HarmonicAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - y 0) x :=
      hconst.sub hproj
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hsub
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hev : ∀ᶠ y in 𝓝 x, 0 < y 0 :=
      hcont.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)
    filter_upwards [hev] with y hy
    rw [hnorm y, abs_of_pos hy]

/-- On the punctured unit ball, the exit payoff of `1 - ‖·‖` is the indicator of hitting the
origin before exiting the unit ball. -/
private lemma exitExpectation_puncturedBall
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    exitExpectation Q (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0})
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖y‖) x =
      (Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω <
          domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ω}).toReal := by
  let E := EuclideanSpace ℝ (Fin 1)
  let B : Set E := Metric.ball 0 1
  let D : Set E := B \ {0}
  let X : ℝ≥0 → ContinuousPath E → E := fun t ω ↦ ω.1 t
  let f : E → ℝ := fun y ↦ 1 - ‖y‖
  have hD : IsOpen D := Metric.isOpen_ball.sdiff isClosed_singleton
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hmeas : MeasurableSet {ω : ContinuousPath E |
      hittingPos X {0} ω < domainExitTime B ω} := by
    have hset : ({0} : Set E) ∩ B = {0} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Metric.mem_ball_self one_pos))
    have h := (measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval
      (d := 1) (D := B) hBopen (C := ({0} : Set E)) isClosed_singleton).1
    simpa [X, hset] using h
  have hae_start : ∀ᵐ ω ∂Q x, ω.1 0 = x :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x
  have hind_eq : ({ω : ContinuousPath E | domainExitTime D ω < ⊤}).indicator
        (fun ω ↦ f (ω.1 ((domainExitTime D ω).untopD 0))) =ᵐ[Q x]
      ({ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω}).indicator
        (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hae_start] with ω hωstart
    by_cases hσfin : domainExitTime D ω < ⊤
    · rw [Set.indicator_of_mem (show ω ∈ {ω : ContinuousPath E | domainExitTime D ω < ⊤} from hσfin)]
      by_cases hτlt : hittingPos X {0} ω < domainExitTime B ω
      · have hσeqτ : domainExitTime D ω = hittingPos X {0} ω := by
          rw [domainExitTime_puncturedBall ω]
          exact min_eq_right (le_of_lt hτlt)
        have hτfin : hittingPos X {0} ω < ⊤ := lt_of_lt_of_le hτlt le_top
        have hX0 : ω.1 ((hittingPos X {0} ω).untopD 0) = 0 :=
          eval_hittingPos_singleton_eq_zero ω hτfin
        have hval : f (ω.1 ((domainExitTime D ω).untopD 0)) = 1 := by
          rw [hσeqτ, hX0]
          simp [f]
        rw [Set.indicator_of_mem (show ω ∈ {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} from hτlt), hval]
      · have hζle : domainExitTime B ω ≤ hittingPos X {0} ω := le_of_not_gt hτlt
        have hσeqζ : domainExitTime D ω = domainExitTime B ω := by
          rw [domainExitTime_puncturedBall ω]
          exact min_eq_left hζle
        have hζfin : domainExitTime B ω < ⊤ := hσeqζ ▸ hσfin
        have hstart : ω.1 0 ∈ B := by
          rw [hωstart]
          exact hx
        have hfront := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hζfin
        have hsphere : ω.1 ((domainExitTime B ω).untopD 0) ∈ Metric.sphere (0 : E) 1 := by
          rwa [frontier_ball 0 one_ne_zero] at hfront
        have hnorm : ‖ω.1 ((domainExitTime B ω).untopD 0)‖ = 1 := by
          rw [Metric.mem_sphere, dist_eq_norm] at hsphere
          simpa using hsphere
        have hval : f (ω.1 ((domainExitTime D ω).untopD 0)) = 0 := by
          change 1 - ‖ω.1 ((domainExitTime D ω).untopD 0)‖ = 0
          rw [hσeqζ, hnorm]
          norm_num
        rw [Set.indicator_of_notMem (show ω ∉ {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} from hτlt), hval]
    · have hσtop : domainExitTime D ω = ⊤ := top_unique (le_of_not_gt hσfin)
      rw [Set.indicator_of_notMem (show ω ∉ {ω : ContinuousPath E | domainExitTime D ω < ⊤} from hσfin)]
      have hmin : min (domainExitTime B ω) (hittingPos X {0} ω) = ⊤ := by
        rw [← domainExitTime_puncturedBall ω, hσtop]
      have hζtop : domainExitTime B ω = ⊤ := top_le_iff.mp (hmin ▸ min_le_left _ _)
      have hτtop : hittingPos X {0} ω = ⊤ := top_le_iff.mp (hmin ▸ min_le_right _ _)
      have hnot : ¬ hittingPos X {0} ω < domainExitTime B ω := by
        rw [hτtop, hζtop]
        exact not_lt_of_ge le_rfl
      rw [Set.indicator_of_notMem (show ω ∉ {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} from hnot)]
  calc
    exitExpectation Q D f x
        = ∫ ω, ({ω : ContinuousPath E | domainExitTime D ω < ⊤}).indicator
            (fun ω ↦ f (ω.1 ((domainExitTime D ω).untopD 0))) ω ∂Q x :=
          (integral_indicator
            (measurableSet_lt (measurable_domainExitTime hD) measurable_const)).symm
    _ = ∫ ω, ({ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω}).indicator
            (fun _ ↦ (1 : ℝ)) ω ∂Q x := integral_congr_ae hind_eq
    _ = (Q x).real {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} :=
          integral_indicator_one hmeas
    _ = (Q x {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω}).toReal :=
          measureReal_def _ _

/-- In dimension one, the unit ball is Greenian and, for every `x` in the unit ball, the
probability that Brownian motion started at `x` hits the origin before leaving the ball is
`1 - ‖x‖`. -/
theorem interval
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) :
    IsGreenian Q (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) {0} ω <
            domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ω} =
          ENNReal.ofReal (1 - ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let B : Set E := Metric.ball 0 1
  let D : Set E := B \ {0}
  let X : ℝ≥0 → ContinuousPath E → E := fun t ω ↦ ω.1 t
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hDopen : IsOpen D := hBopen.sdiff isClosed_singleton
  have hG : IsGreenian Q B :=
    isGreenian_of_exists_ae_domainExitTime_lt_top hQ hBopen Metric.isPreconnected_ball
      ⟨0, Metric.mem_ball_self one_pos, ae_domainExitTime_ball_lt_top hQ 0 one_pos⟩
  have hζB : ∀ x ∈ B, ∀ᵐ ω ∂Q x, domainExitTime B ω < ⊤ := by
    rcases hG with h3 | hζ
    · omega
    · exact hζ
  refine ⟨hG, ?_⟩
  intro x hx
  have hQprob : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hmeas : MeasurableSet {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} := by
    have hset : ({0} : Set E) ∩ B = {0} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Metric.mem_ball_self one_pos))
    have h := (measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval
      (d := 1) (D := B) hBopen (C := ({0} : Set E)) isClosed_singleton).1
    simpa [X, hset] using h
  by_cases hx0 : x = 0
  · subst x
    have hreg0 : HasRegularBoundary Q ({0} : Set E)ᶜ :=
      hasRegularBoundary_of_isOpen hQ isClosed_singleton.isOpen_compl
    have hrp0 : IsRegularBoundaryPoint Q ({0} : Set E)ᶜ 0 :=
      hreg0 0 (by rw [frontier_compl_singleton]; exact Set.mem_singleton 0)
    have hae_hit0 : ∀ᵐ ω ∂Q 0, hittingPos X {0} ω = 0 := by
      filter_upwards [hrp0.2] with ω hω
      unfold domainExitTime at hω
      rw [compl_compl] at hω
      exact hω
    have hae_start : ∀ᵐ ω ∂Q 0, ω.1 0 = 0 :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero 0
    have hae_pos : ∀ᵐ ω ∂Q 0, 0 < domainExitTime B ω :=
      hae_start.mono fun ω hω ↦
        domainExitTime_pos_of_mem hBopen (by rw [hω]; exact Metric.mem_ball_self one_pos)
    have hae_event : ∀ᵐ ω ∂Q 0,
        hittingPos X {0} ω < domainExitTime B ω := by
      filter_upwards [hae_hit0, hae_pos] with ω h0 hpos
      rw [h0]
      exact hpos
    have hprob : Q 0 {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω} = 1 :=
      (mem_ae_iff_prob_eq_one (μ := Q 0) hmeas).1 hae_event
    rw [hprob]
    simp
  · have hxD : x ∈ D := ⟨hx, hx0⟩
    have hregD : HasRegularBoundary Q D := hasRegularBoundary_of_isOpen hQ hDopen
    have hζD : ∀ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
      intro y hy
      filter_upwards [hζB y hy.1] with ω hω
      exact lt_of_le_of_lt (domainExitTime_le_of_subset Set.sdiff_subset ω) hω
    let f : E → ℝ := fun y ↦ 1 - ‖y‖
    have hf_cont : Continuous f := continuous_const.sub continuous_norm
    have hsol : IsDirichletSolution D f f :=
      ⟨harmonicOnNhd_one_sub_norm, hf_cont.continuousOn, fun _ _ ↦ rfl⟩
    have hf_bound : ∃ C, ∀ y ∈ frontier D, |f y| ≤ C := by
      refine ⟨1, fun y hy ↦ ?_⟩
      have hcl : y ∈ closure D := frontier_subset_closure hy
      have hclosed : y ∈ Metric.closedBall (0 : E) 1 := closure_puncturedBall_subset_closedBall hcl
      have hnorm : ‖y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hclosed
      have hnonneg : 0 ≤ 1 - ‖y‖ := sub_nonneg.mpr hnorm
      rw [abs_of_nonneg hnonneg]
      linarith [norm_nonneg y]
    have hub : ∃ C, ∀ y ∈ closure D, |f y| ≤ C := by
      refine ⟨1, fun y hy ↦ ?_⟩
      have hclosed : y ∈ Metric.closedBall (0 : E) 1 := closure_puncturedBall_subset_closedBall hy
      have hnorm : ‖y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hclosed
      have hnonneg : 0 ≤ 1 - ‖y‖ := sub_nonneg.mpr hnorm
      rw [abs_of_nonneg hnonneg]
      linarith [norm_nonneg y]
    have hf_front : ContinuousOn f (frontier D) := hf_cont.continuousOn
    obtain ⟨-, heq_exit⟩ := eq_exitExpectation_of_isDirichletSolution_of_bounded
      hQ hDopen hregD hζD hf_front hf_bound
    have hxeq : f x = exitExpectation Q D f x := heq_exit f hsol hub x (subset_closure hxD)
    have hreal : exitExpectation Q D f x =
        (Q x {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω}).toReal :=
      exitExpectation_puncturedBall hQ hx
    calc
      Q x {ω : ContinuousPath E | hittingPos X {0} ω < domainExitTime B ω}
          = ENNReal.ofReal (Q x {ω : ContinuousPath E | hittingPos X {0} ω <
              domainExitTime B ω}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top (Q x) _)).symm
      _ = ENNReal.ofReal (exitExpectation Q D f x) := by rw [← hreal]
      _ = ENNReal.ofReal (f x) := by rw [← hxeq]
      _ = ENNReal.ofReal (1 - ‖x‖) := rfl

end IntervalHit

end Kallenberg.Internal.PotentialTheory
