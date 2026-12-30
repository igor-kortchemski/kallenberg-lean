/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.UniformSphereLaw
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
public import Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation
public import Kallenberg.BrownianCalculus.PlanarMaps

/-! # Auxiliary results: The Dirichlet problem with limit 0 at infinity, in dimension at least 3

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma nonpos_of_harmonicOnNhd_of_tendsto_cocompact [NeZero d]
    (hD : IsOpen D) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hharm : InnerProductSpace.HarmonicOnNhd w D) (hcont : ContinuousOn w (closure D))
    (hzero : ∀ x ∈ frontier D, w x = 0)
    (hw0 : Tendsto w (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure D) : w x ≤ 0 := by
  by_contra hxpos
  have hxpos' : 0 < w x := lt_of_not_ge hxpos
  obtain ⟨x₀, hx₀cl, hx₀max⟩ := hcont.exists_isMaxOn' isClosed_closure hx
    ((hw0.eventually (Iio_mem_nhds hxpos')).mono fun _ hy ↦ hy.le)
  have hMpos : 0 < w x₀ := hxpos'.trans_le (hx₀max hx)
  have hx₀D : x₀ ∈ D := by
    by_contra hx₀D
    have hx₀fr : x₀ ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hx₀cl, hx₀D⟩
    have := hzero x₀ hx₀fr
    linarith
  have hMVP : HasMeanValueProperty w D :=
    (harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hD w).1.1 hharm
  have hsphere (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ D) :
      ∀ z ∈ Metric.sphere x₀ r, w z = w x₀ := by
    apply eq_const_of_continuousOn_sphere_of_integral_sphereUniform_eq x₀ hr
    · exact hcont.mono ((Metric.sphere_subset_closedBall.trans hball).trans subset_closure)
    · intro z hz
      exact hx₀max (subset_closure (hball (Metric.sphere_subset_closedBall hz)))
    · exact hMVP.integral_eq x₀ r hr hball
  by_cases hDc : Dᶜ = ∅
  · have hDuniv : D = Set.univ := by
      apply Set.eq_univ_iff_forall.2
      intro y
      by_contra hy
      have hy' : y ∈ Dᶜ := hy
      rw [hDc] at hy'
      exact hy'
    have hwconst : ∀ z, w z = w x₀ := by
      intro z
      by_cases hz : z = x₀
      · simp [hz]
      · have hr : 0 < dist z x₀ := dist_pos.mpr hz
        apply hsphere (dist z x₀) hr (by simp [hDuniv])
        rw [Metric.mem_sphere, dist_comm]
    have hwfun : w = fun _ ↦ w x₀ := funext hwconst
    have ht0 : Tendsto (fun _ : EuclideanSpace ℝ (Fin d) ↦ w x₀)
        (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) := by
      rwa [← hwfun]
    have hMzero : w x₀ = 0 := by
      rw [hDuniv, closure_univ, principal_univ, inf_top_eq] at ht0
      let cocompactNeBot : NeBot (cocompact (EuclideanSpace ℝ (Fin d))) :=
        Filter.cocompact_neBot_iff.2 inferInstance
      exact tendsto_nhds_unique tendsto_const_nhds ht0
    linarith
  · obtain ⟨y, hyDc, hyρ⟩ :=
      hD.isClosed_compl.exists_infDist_eq_dist (Set.nonempty_iff_ne_empty.2 hDc) x₀
    have hxy : x₀ ≠ y := fun h ↦ hyDc (h ▸ hx₀D)
    have hρpos : 0 < Metric.infDist x₀ Dᶜ := by
      rw [hyρ]
      exact dist_pos.mpr hxy
    have hballρ : Metric.ball x₀ (Metric.infDist x₀ Dᶜ) ⊆ D := by
      intro z hz
      by_contra hzD
      have hzDc : z ∈ Dᶜ := hzD
      have hle := Metric.infDist_le_dist_of_mem (x := x₀) hzDc
      rw [Metric.mem_ball, dist_comm] at hz
      exact (not_lt_of_ge hle) hz
    have hsegball : openSegment ℝ x₀ y ⊆ Metric.ball x₀ (Metric.infDist x₀ Dᶜ) := by
      apply openSegment_subset_ball_of_ne (Metric.mem_closedBall_self hρpos.le) _ hxy
      rw [Metric.mem_closedBall, hyρ, dist_comm]
    have hseg : openSegment ℝ x₀ y ⊆ D := hsegball.trans hballρ
    have heqseg : ∀ z ∈ openSegment ℝ x₀ y, w z = w x₀ := by
      intro z hz
      have hzball := hsegball hz
      have hzx : z ≠ x₀ := by
        intro h
        subst z
        exact hxy (left_mem_openSegment_iff.1 hz)
      have hr : 0 < dist z x₀ := dist_pos.mpr hzx
      have hrρ : dist z x₀ < Metric.infDist x₀ Dᶜ := by
        rwa [Metric.mem_ball] at hzball
      apply hsphere (dist z x₀) hr ((Metric.closedBall_subset_ball hrρ).trans hballρ)
      rw [Metric.mem_sphere, dist_comm]
    have hyclseg : y ∈ closure (openSegment ℝ x₀ y) :=
      segment_subset_closure_openSegment (𝕜 := ℝ) (right_mem_segment ℝ x₀ y)
    have hyclD : y ∈ closure D := closure_mono hseg hyclseg
    have hyfr : y ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hyclD, hyDc⟩
    have hcontseg : ContinuousWithinAt w (openSegment ℝ x₀ y) y :=
      (hcont y hyclD).mono (hseg.trans subset_closure)
    have hwy : w y = w x₀ := by
      apply le_antisymm
      · exact ContinuousWithinAt.closure_le hyclseg hcontseg continuousWithinAt_const
          (fun z hz ↦ (heqseg z hz).le)
      · exact ContinuousWithinAt.closure_le hyclseg continuousWithinAt_const hcontseg
          (fun z hz ↦ (heqseg z hz).ge)
    have := hzero y hyfr
    linarith

private lemma eq_zero_of_harmonicOnNhd_of_tendsto_cocompact [NeZero d]
    (hD : IsOpen D) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hharm : InnerProductSpace.HarmonicOnNhd w D) (hcont : ContinuousOn w (closure D))
    (hzero : ∀ x ∈ frontier D, w x = 0)
    (hw0 : Tendsto w (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure D) : w x = 0 := by
  apply le_antisymm (nonpos_of_harmonicOnNhd_of_tendsto_cocompact hD hharm hcont hzero hw0 hx)
  have hneg := nonpos_of_harmonicOnNhd_of_tendsto_cocompact hD hharm.neg hcont.neg
    (fun y hy ↦ by simp [hzero y hy]) (by
    change Tendsto (fun y ↦ -w y) (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0)
    simpa using hw0.neg) hx
  exact neg_nonpos.mp hneg

private lemma exists_abs_le_of_continuousOn_frontier_of_tendsto
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    (hf0 : Tendsto f (cocompact _ ⊓ 𝓟 (frontier D)) (𝓝 0)) :
    ∃ C, ∀ x ∈ frontier D, |f x| ≤ C := by
  have hev : ∀ᶠ x in cocompact _ ⊓ 𝓟 (frontier D), |f x| < 1 := by
    have h := hf0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with x hx
    simpa [Real.norm_eq_abs, Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨K, hK, hKf⟩ :=
    (hasBasis_cocompact.inf_principal (frontier D)).eventually_iff.1 hev
  obtain ⟨C, hC⟩ := (hK.inter_right isClosed_frontier).exists_bound_of_continuousOn
    (hf.mono Set.inter_subset_right)
  refine ⟨max C 1, fun x hx ↦ ?_⟩
  by_cases hxK : x ∈ K
  · have hCx : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x ⟨hxK, hx⟩
    exact hCx.trans (le_max_left _ _)
  · exact (hKf ⟨hxK, hx⟩).le.trans (le_max_right _ _)

private lemma abs_exitExpectation_le_tail_add_measureReal_hitting
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    {C η R : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hgC : ∀ y, |g y| ≤ C)
    (hgtail : ∀ y ∉ Metric.closedBall 0 R, |g y| ≤ η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.closedBall 0 R) :
    |exitExpectation Q D g x| ≤ η + C * (Q x).real
      {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω < ⊤}
  let H : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) ω < ⊤}
  let V : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ω.1 ((domainExitTime D ω).untopD 0)
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hζ : Measurable (domainExitTime D) := measurable_domainExitTime hD
  have hS : MeasurableSet S := measurableSet_lt hζ measurable_const
  have hV : Measurable V :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0)
  have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.closedBall 0 R)) := by
    simpa using (measurable_hittingPos_inter (E := EuclideanSpace ℝ (Fin d))
      (D := Set.univ) (C := Metric.closedBall 0 R) isOpen_univ Metric.isClosed_closedBall)
  have hH : MeasurableSet H := measurableSet_lt hHit measurable_const
  have hleft : Integrable (fun ω ↦ ‖S.indicator (fun ω ↦ g (V ω)) ω‖) (Q x) := by
    apply Integrable.of_bound ((hg.comp hV).indicator hS).norm.aestronglyMeasurable C
    apply ae_of_all
    intro ω
    by_cases hω : ω ∈ S
    · simpa [Set.indicator_of_mem hω, Real.norm_eq_abs] using hgC (V ω)
    · simp [Set.indicator_of_notMem hω, hC]
  have hright : Integrable
      (fun ω ↦ η * S.indicator (fun _ ↦ (1 : ℝ)) ω + C * H.indicator (fun _ ↦ (1 : ℝ)) ω) (Q x) :=
    (((integrable_const (1 : ℝ)).indicator hS).const_mul η).add
      (((integrable_const (1 : ℝ)).indicator hH).const_mul C)
  have hpoint : ∀ᵐ ω ∂Q x, ‖S.indicator (fun ω ↦ g (V ω)) ω‖ ≤
      η * S.indicator (fun _ ↦ (1 : ℝ)) ω + C * H.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hT.ae_eval_zero x] with ω hω0
    by_cases hωS : ω ∈ S
    · rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS]
      simp only [Real.norm_eq_abs, mul_one]
      by_cases hy : V ω ∈ Metric.closedBall 0 R
      · have hωH : ω ∈ H := by
          change domainExitTime D ω < ⊤ at hωS
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hωS)
          have hτ : domainExitTime D ω = (t : WithTop ℝ≥0) := ht.symm
          have htpos : 0 < t := by
            by_contra ht0
            have htzero : t = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt ht0)
            subst t
            have hxball : V ω ∈ Metric.closedBall 0 R := hy
            change ω.1 ((domainExitTime D ω).untopD 0) ∈ Metric.closedBall 0 R at hxball
            rw [hτ, WithTop.untopD_coe] at hxball
            rw [hω0] at hxball
            exact hx hxball
          exact Kallenberg.Internal.Martingale.hittingPos_lt_iff.2
            ⟨t, htpos, by
              change ω.1 ((domainExitTime D ω).untopD 0) ∈ Metric.closedBall 0 R at hy
              rwa [hτ, WithTop.untopD_coe] at hy, WithTop.coe_lt_top t⟩
        rw [Set.indicator_of_mem hωH]
        simpa using (hgC (V ω)).trans (le_add_of_nonneg_left hη)
      · have hgt := hgtail (V ω) hy
        have hnonneg : 0 ≤ C * H.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg hC (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        exact hgt.trans (le_add_of_nonneg_right hnonneg)
    · rw [Set.indicator_of_notMem hωS, Set.indicator_of_notMem hωS]
      simpa using mul_nonneg hC (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  calc
    |exitExpectation Q D g x| = ‖∫ ω, S.indicator (fun ω ↦ g (V ω)) ω ∂Q x‖ := by
      rw [exitExpectation, integral_indicator hS]
      rfl
    _ ≤ ∫ ω, ‖S.indicator (fun ω ↦ g (V ω)) ω‖ ∂Q x := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (η * S.indicator (fun _ ↦ (1 : ℝ)) ω +
        C * H.indicator (fun _ ↦ (1 : ℝ)) ω) ∂Q x := integral_mono_ae hleft hright hpoint
    _ = (Q x).real S * η + C * (Q x).real H := by
      rw [integral_add (((integrable_const (1 : ℝ)).indicator hS).const_mul η)
        (((integrable_const (1 : ℝ)).indicator hH).const_mul C),
        integral_const_mul, integral_const_mul, integral_indicator hS, integral_indicator hH]
      simp [smul_eq_mul, mul_comm]
    _ ≤ η + C * (Q x).real H := by
      have hS1 : (Q x).real S ≤ 1 := measureReal_le_one
      nlinarith [mul_le_mul_of_nonneg_right hS1 hη]

private lemma measure_hittingPos_closedBall_eq_of_norm_eq
    (hQ : IsBrownianFamily Q) {R : ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} =
      Q y {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ℝ ∙ (x - y))ᗮ.reflection
  have hex : e x = y := by
    simpa [e] using Submodule.reflection_sub hxy
  let Φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ ⟨fun t ↦ e (ω.1 t), e.continuous.comp ω.2⟩
  let H : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) ω < ⊤}
  have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.closedBall 0 R)) := by
    simpa using (measurable_hittingPos_inter (E := EuclideanSpace ℝ (Fin d))
      (D := Set.univ) (C := Metric.closedBall 0 R) isOpen_univ Metric.isClosed_closedBall)
  have hH : MeasurableSet H := measurableSet_lt hHit measurable_const
  have hΦ : Measurable Φ := Kallenberg.Internal.LocalTime.measurable_continuousPath_of_eval fun t ↦
    e.continuous.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
  have hmap : (Q x).map Φ = Q y := by
    have h := map_brownianFamily_add_isometryEquiv hQ e x y
    convert h using 1
    congr 1
    funext ω
    apply Subtype.ext
    funext t
    dsimp [Φ]
    rw [← hex, map_sub]
    abel
  have hhit (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) (Φ ω) =
        hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) ω := by
    unfold hittingPos
    congr 1
    ext t
    simp [Φ, Metric.mem_closedBall, dist_zero_right, e.norm_map]
  have hpre : Φ ⁻¹' H = H := by
    ext ω
    change hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) (Φ ω) < ⊤ ↔
      hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) ω < ⊤
    rw [hhit]
  calc
    Q x H = (Q x).map Φ H := by rw [Measure.map_apply hΦ hH, hpre]
    _ = Q y H := by rw [hmap]

/-- The event that a path starting at the origin exits the ball of radius `r` and then meets the
closed ball of radius `R` at a positive time. -/
private noncomputable def postExitHitSet (R r : ℝ) : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
  {ω | ω.1 0 = 0} ∩ {ω | domainExitTime (Metric.ball 0 r) ω < ⊤} ∩
    {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (Metric.closedBall 0 R) (ω.shift ((domainExitTime (Metric.ball 0 r) ω).untopD 0)) < ⊤}

private lemma measurableSet_postExitHitSet (R r : ℝ) : MeasurableSet (postExitHitSet (d := d) R r) := by
  have hτ : Measurable (domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) :=
    measurable_domainExitTime Metric.isOpen_ball
  have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.closedBall 0 R)) := by
    simpa using (measurable_hittingPos_inter (E := EuclideanSpace ℝ (Fin d))
      (D := Set.univ) (C := Metric.closedBall 0 R) isOpen_univ Metric.isClosed_closedBall)
  exact ((measurableSet_eq_fun (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 0)
      measurable_const).inter (measurableSet_lt hτ measurable_const)).inter
    ((measurableSet_lt hHit measurable_const).preimage
      (Kallenberg.Internal.LocalTime.measurable_continuousPath_shift (hτ.untopD 0)))

private lemma postExitHitSet_subset_of_le {R r s : ℝ} (hrs : r ≤ s) :
    postExitHitSet (d := d) R s ⊆ postExitHitSet (d := d) R r := by
  rintro ω ⟨⟨hω0, hfinS⟩, hhitS⟩
  change domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) ω < ⊤ at hfinS
  have hτle : domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ω ≤
      domainExitTime (Metric.ball 0 s) ω :=
    domainExitTime_le_of_subset (Metric.ball_subset_ball hrs) ω
  have hfinR : domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ω < ⊤ :=
    hτle.trans_lt hfinS
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfinR)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfinS)
  have hτr : domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ω =
      (a : WithTop ℝ≥0) := ha.symm
  have hτs : domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) ω =
      (b : WithTop ℝ≥0) := hb.symm
  have hab : a ≤ b := by
    rw [hτr, hτs] at hτle
    exact WithTop.coe_le_coe.1 hτle
  refine ⟨⟨hω0, hfinR⟩, ?_⟩
  change hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
    (Metric.closedBall 0 R) (ω.shift ((domainExitTime (Metric.ball 0 r) ω).untopD 0)) < ⊤
  rw [hτr, WithTop.untopD_coe]
  change hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
    (Metric.closedBall 0 R) (ω.shift ((domainExitTime (Metric.ball 0 s) ω).untopD 0)) < ⊤ at hhitS
  rw [hτs, WithTop.untopD_coe] at hhitS
  obtain ⟨u, hu0, huBall, -⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hhitS
  apply Kallenberg.Internal.Martingale.hittingPos_lt_iff.2
  refine ⟨u + (b - a), add_pos_of_pos_of_nonneg hu0 zero_le, ?_, WithTop.coe_lt_top _⟩
  change ω.1 (u + (b - a) + a) ∈ Metric.closedBall 0 R
  have htime : u + (b - a) + a = u + b := by
    rw [add_assoc, tsub_add_cancel_of_le hab]
  rw [htime]
  exact huBall

private lemma measureReal_postExitHitSet_eq [NeZero d]
    (hQ : IsBrownianFamily Q) {R r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = r) :
    (Q 0).real (postExitHitSet R r) = (Q x).real
      {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball 0 r)
  let F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | τ ω < ⊤}
  let H : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | hittingPos (fun t ω ↦ ω.1 t) (Metric.closedBall 0 R) ω < ⊤}
  let ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := H.indicator 1
  let Sh : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    (fun ω ↦ ω.shift ((τ ω).untopD 0)) ⁻¹' H
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQ0Prob : IsProbabilityMeasure (Q (0 : EuclideanSpace ℝ (Fin d))) :=
    hT.isMarkovKernel.isProbabilityMeasure 0
  have hτstop : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  have hτmeas : Measurable τ := hτstop.measurable'
  have hF : MeasurableSet F := measurableSet_lt hτmeas measurable_const
  have hFtop : MeasurableSet[hτstop.ambientSpace] {ω | τ ω = ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτstop (measurableSet_singleton ⊤)
  have hFamb : MeasurableSet[hτstop.ambientSpace] F := by
    have heq : F = {ω | τ ω = ⊤}ᶜ := by ext ω; simp [F, lt_top_iff_ne_top]
    rw [heq]
    exact hFtop.compl
  have hFin : ∀ᵐ ω ∂Q (0 : EuclideanSpace ℝ (Fin d)), ω ∈ F := by
    simpa [F, τ] using ae_domainExitTime_ball_lt_top hQ (0 : EuclideanSpace ℝ (Fin d)) hr
  have hStart : ∀ᵐ ω ∂Q (0 : EuclideanSpace ℝ (Fin d)), ω.1 0 = 0 := by
    simpa using hT.ae_eval_zero (0 : EuclideanSpace ℝ (Fin d))
  have hFmeasure : Q (0 : EuclideanSpace ℝ (Fin d)) F = 1 := by
    calc
      Q (0 : EuclideanSpace ℝ (Fin d)) F = Q 0 Set.univ := by
        apply measure_congr
        filter_upwards [hFin] with ω hω
        simp [hω]
      _ = 1 := measure_univ
  have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.closedBall 0 R)) := by
    simpa using (measurable_hittingPos_inter (E := EuclideanSpace ℝ (Fin d))
      (D := Set.univ) (C := Metric.closedBall 0 R) isOpen_univ Metric.isClosed_closedBall)
  have hH : MeasurableSet H := measurableSet_lt hHit measurable_const
  have hShift : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.shift ((τ ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift (hτmeas.untopD 0)
  have hSh : MeasurableSet Sh := hH.preimage hShift
  have hξ : Measurable ξ := measurable_one.indicator hH
  have hsm := hT.setLIntegral_shift (0 : EuclideanSpace ℝ (Fin d)) hτstop hFamb
    (fun ω hω ↦ ne_of_lt hω) hξ
  have hleft : (∫⁻ ω in F, ξ (ω.shift ((τ ω).untopD 0)) ∂Q 0) =
      Q 0 (postExitHitSet R r) := by
    calc
      (∫⁻ ω in F, ξ (ω.shift ((τ ω).untopD 0)) ∂Q 0) =
          ∫⁻ ω in F, Sh.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Q 0 := rfl
      _ = (Q 0).restrict F Sh := by rw [lintegral_indicator hSh, setLIntegral_one]
      _ = Q 0 (Sh ∩ F) := Measure.restrict_apply hSh
      _ = Q 0 (postExitHitSet R r) := by
        apply measure_congr
        filter_upwards [hStart] with ω hω
        simp [postExitHitSet, F, Sh, τ, H, hω, Set.inter_assoc, Set.inter_comm]
  have hright : (∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q 0) =
      Q x H := by
    calc
      (∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q 0) =
          ∫⁻ _ω in F, Q x H ∂Q 0 := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hStart, ae_restrict_mem hF] with ω hω0 hωF
        have hstart : ω.1 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
          rw [hω0]
          exact Metric.mem_ball_self hr
        have hfin : τ ω < ⊤ := hωF
        have hmem := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hfin
        have hsph : ω.1 ((τ ω).untopD 0) ∈ Metric.sphere 0 r :=
          Metric.frontier_ball_subset_sphere hmem
        have hnorm : ‖ω.1 ((τ ω).untopD 0)‖ = r := by
          simpa [Metric.mem_sphere, dist_zero_right] using hsph
        rw [show (∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0))) =
          Q (ω.1 ((τ ω).untopD 0)) H from lintegral_indicator_one hH]
        exact measure_hittingPos_closedBall_eq_of_norm_eq hQ (hnorm.trans hx.symm)
      _ = Q x H * Q 0 F := by rw [setLIntegral_const]
      _ = Q x H := by rw [hFmeasure, mul_one]
  rw [hleft, hright] at hsm
  exact congrArg ENNReal.toReal hsm

private lemma measure_iInter_postExitHitSet_nat [NeZero d]
    (hd : 3 ≤ d) (hQ : IsBrownianFamily Q) {R : ℝ} (hR : 0 < R) :
    Q 0 (⋂ n : ℕ, postExitHitSet R (R + (n : ℝ) + 1)) = 0 := by
  let instQ0Prob : IsProbabilityMeasure (Q (0 : EuclideanSpace ℝ (Fin d))) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure 0
  have hfin : ∀ᵐ ω ∂Q (0 : EuclideanSpace ℝ (Fin d)), ∀ n : ℕ,
      domainExitTime (Metric.ball 0 (R + (n : ℝ) + 1)) ω < ⊤ := by
    apply ae_all_iff.2
    intro n
    exact ae_domainExitTime_ball_lt_top hQ 0 (by positivity)
  have hStart : ∀ᵐ ω ∂Q (0 : EuclideanSpace ℝ (Fin d)), ω.1 0 = 0 := by
    simpa using (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero
      (0 : EuclideanSpace ℝ (Fin d))
  have hEscape : ∀ᵐ ω ∂Q (0 : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t ↦ ‖ω.1 t‖) atTop atTop := by
    simpa using ae_tendsto_norm_brownian_atTop hd (hQ (0 : EuclideanSpace ℝ (Fin d)))
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hfin, hStart, hEscape] with ω hωfin hω0 hωlim
  intro hmem
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hωlim.eventually (eventually_gt_atTop R))
  have hTcompact : IsCompact (Set.Iic T) := by
    have heq : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext; simp
    rw [heq]
    exact isCompact_Icc
  obtain ⟨C, hC⟩ := hTcompact.exists_bound_of_continuousOn
    (continuous_norm.comp ω.2).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hrN : 0 < R + (N : ℝ) + 1 := by positivity
  have hbound : ∀ t ≤ T, ‖ω.1 t‖ < R + (N : ℝ) + 1 := by
    intro t ht
    have hct : ‖ω.1 t‖ ≤ C := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (ω.1 t))] using hC t ht
    linarith
  obtain ⟨⟨-, hfinN⟩, hhitN⟩ := Set.mem_iInter.1 hmem N
  change domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + (N : ℝ) + 1)) ω < ⊤ at hfinN
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfinN)
  have hτ : domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + (N : ℝ) + 1)) ω =
      (a : WithTop ℝ≥0) := ha.symm
  have haT : T ≤ a := by
    by_contra haT
    have haT' : a < T := lt_of_not_ge haT
    have hstart : ω.1 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + (N : ℝ) + 1) := by
      rw [hω0]
      exact Metric.mem_ball_self hrN
    have hmemexit := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hfinN
    have hsph := Metric.frontier_ball_subset_sphere hmemexit
    change ω.1 ((domainExitTime (Metric.ball 0 (R + (N : ℝ) + 1)) ω).untopD 0) ∈
      Metric.sphere 0 (R + (N : ℝ) + 1) at hsph
    rw [hτ, WithTop.untopD_coe] at hsph
    have hnorm : ‖ω.1 a‖ = R + (N : ℝ) + 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hsph
    have := hbound a haT'.le
    linarith
  change hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
    (Metric.closedBall 0 R) (ω.shift ((domainExitTime (Metric.ball 0 (R + (N : ℝ) + 1)) ω).untopD 0)) < ⊤ at hhitN
  rw [hτ, WithTop.untopD_coe] at hhitN
  obtain ⟨u, -, huBall, -⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hhitN
  have hvT : T ≤ u + a := haT.trans (le_add_of_nonneg_left zero_le)
  have hout := hT (u + a) hvT
  have hle : ‖ω.1 (u + a)‖ ≤ R := by
    simpa [ContinuousPath.shift, shiftPath, Metric.mem_closedBall, dist_zero_right] using huBall
  exact (not_lt_of_ge hle) hout

private lemma tendsto_measureReal_postExitHitSet_nat [NeZero d]
    (hd : 3 ≤ d) (hQ : IsBrownianFamily Q) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ (Q 0).real (postExitHitSet R (R + (n : ℝ) + 1))) atTop (𝓝 0) := by
  let instQ0Prob : IsProbabilityMeasure (Q (0 : EuclideanSpace ℝ (Fin d))) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure 0
  have hanti : Antitone (fun n : ℕ ↦ postExitHitSet (d := d) R (R + (n : ℝ) + 1)) := by
    intro n m hnm
    apply postExitHitSet_subset_of_le
    have hnreal : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := Q (0 : EuclideanSpace ℝ (Fin d)))
    (s := fun n : ℕ ↦ postExitHitSet R (R + (n : ℝ) + 1))
    (fun n ↦ (measurableSet_postExitHitSet R (R + (n : ℝ) + 1)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have ht0 : Tendsto (fun n : ℕ ↦ Q 0 (postExitHitSet R (R + (n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, measure_iInter_postExitHitSet_nat hd hQ hR] using ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0

/-- Used for [kallenberg2021], Theorem 34.5 (iii): for a Brownian family in dimension at least
three, the probability of ever hitting a fixed closed ball at a positive time tends to zero as the
starting point tends to infinity. -/
theorem tendsto_measureReal_hittingPos_closedBall_cocompact (hd : 3 ≤ d)
    (hQ : IsBrownianFamily Q) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun x ↦ (Q x).real
      {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤}) (cocompact _) (𝓝 0) := by
  let dirichletNeZero : NeZero d := ⟨by omega⟩
  let instQ0Prob : IsProbabilityMeasure (Q (0 : EuclideanSpace ℝ (Fin d))) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure 0
  have hseq := tendsto_measureReal_postExitHitSet_nat hd hQ hR
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually (Iio_mem_nhds hε))
  have hrN : 0 < R + (N : ℝ) + 1 := by positivity
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop (R + (N : ℝ) + 1))] with x hx
  have hrnorm : 0 < ‖x‖ := hrN.trans_le hx
  have hb : (Q x).real
      {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} = (Q 0).real (postExitHitSet R ‖x‖) :=
    (measureReal_postExitHitSet_eq hQ hrnorm rfl).symm
  have hle : (Q x).real
      {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.closedBall 0 R) ω < ⊤} ≤ (Q 0).real (postExitHitSet R (R + (N : ℝ) + 1)) := by
    rw [hb]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (postExitHitSet_subset_of_le hx))
  rw [Real.dist_eq, sub_zero]
  simp only [Measure.real, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hle.trans_lt (hN N le_rfl)

/-- [kallenberg2021], Theorem 34.5 (iii): existence and uniqueness of the Dirichlet solution with
zero limit at infinity in dimension at least three. -/
theorem tendsto_exitExpectation_cocompact_and_eq_of_isDirichletSolution (hd : 3 ≤ d)
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hreg : HasRegularBoundary Q D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    (hf0 : Tendsto f (cocompact _ ⊓ 𝓟 (frontier D)) (𝓝 0)) :
    IsDirichletSolution D f (exitExpectation Q D f) ∧
      Tendsto (exitExpectation Q D f) (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) ∧
      ∀ u, IsDirichletSolution D f u → Tendsto u (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) →
        ∀ x ∈ closure D, u x = exitExpectation Q D f x := by
  let dirichletNeZero : NeZero d := ⟨by omega⟩
  obtain ⟨C, hCf⟩ := exists_abs_le_of_continuousOn_frontier_of_tendsto hf hf0
  have hsol : IsDirichletSolution D f (exitExpectation Q D f) :=
    (isDirichletSolution_exitExpectation hQ hD hreg hf ⟨C, hCf⟩).1
  let C' : ℝ := max C 0
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator f
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hg : Measurable g := by
    classical
    have h := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (frontier D)ᶜ))
      isClosed_frontier.measurableSet
    have he : (frontier D).piecewise f (fun _ ↦ 0) = g := Set.piecewise_eq_indicator
    rwa [he] at h
  have hgC : ∀ y, |g y| ≤ C' := by
    intro y
    by_cases hy : y ∈ frontier D
    · simpa only [g, Set.indicator_of_mem hy] using (hCf y hy).trans (le_max_left _ _)
    · simp [g, Set.indicator_of_notMem hy, C']
  have hgeq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure D) :
      exitExpectation Q D f x = exitExpectation Q D g x :=
    exitExpectation_eq_indicator hQ hD hx
  have hg0 : Tendsto (exitExpectation Q D g) (cocompact _) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let η : ℝ := ε / 2
    have hη : 0 < η := by positivity
    have hev : ∀ᶠ x in cocompact _ ⊓ 𝓟 (frontier D), |f x| < η := by
      have h := hf0.eventually (Metric.ball_mem_nhds (0 : ℝ) hη)
      filter_upwards [h] with x hx
      simpa [Real.norm_eq_abs, Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨K, hK, hKf⟩ :=
      (hasBasis_cocompact.inf_principal (frontier D)).eventually_iff.1 hev
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max R0 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    have htail : ∀ y ∉ Metric.closedBall 0 R, |g y| ≤ η := by
      intro y hy
      by_cases hyfr : y ∈ frontier D
      · rw [show g y = f y from Set.indicator_of_mem hyfr f]
        apply (hKf ⟨?_, hyfr⟩).le
        intro hyK
        have hyR0 := hR0 hyK
        exact hy (Metric.closedBall_subset_closedBall (le_max_left _ _) hyR0)
      · simp [g, Set.indicator_of_notMem hyfr, hη.le]
    have hhit : Tendsto (fun x ↦ C' * (Q x).real
        {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
          (Metric.closedBall 0 R) ω < ⊤}) (cocompact _) (𝓝 0) := by
      simpa using (tendsto_measureReal_hittingPos_closedBall_cocompact hd hQ hR).const_mul C'
    have hsmall : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), C' * (Q x).real
        {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
          (Metric.closedBall 0 R) ω < ⊤} < η := hhit.eventually (Iio_mem_nhds hη)
    filter_upwards [hsmall, (isCompact_closedBall 0 R).compl_mem_cocompact] with x hxsmall hxball
    have hbound := abs_exitExpectation_le_tail_add_measureReal_hitting hQ hD hg hC0 hη.le
      hgC htail hxball
    rw [Real.dist_eq, sub_zero]
    exact hbound.trans_lt (by dsimp [η] at hxsmall ⊢; linarith)
  have hf_lim : Tendsto (exitExpectation Q D f) (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) := by
    apply (hg0.mono_left inf_le_left).congr'
    have hmem0 : ∀ᶠ x in 𝓟 (closure D), x ∈ closure D := by simp
    have hmem : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)) ⊓ 𝓟 (closure D), x ∈ closure D :=
      hmem0.filter_mono inf_le_right
    filter_upwards [hmem] with x hx
    exact (hgeq x hx).symm
  refine ⟨hsol, hf_lim, ?_⟩
  intro u hu hu0 x hx
  let w : EuclideanSpace ℝ (Fin d) → ℝ := u - exitExpectation Q D f
  have hw0 : Tendsto w (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) := by
    change Tendsto (fun x ↦ u x - exitExpectation Q D f x) (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0)
    simpa using hu0.sub hf_lim
  have hwharm : InnerProductSpace.HarmonicOnNhd w D := hu.harmonicOnNhd.sub hsol.harmonicOnNhd
  have hwcont : ContinuousOn w (closure D) := hu.continuousOn.sub hsol.continuousOn
  have hwzero : ∀ y ∈ frontier D, w y = 0 := by
    intro y hy
    simp [w, hu.eq_of_mem_frontier y hy, hsol.eq_of_mem_frontier y hy]
  have hwx := eq_zero_of_harmonicOnNhd_of_tendsto_cocompact hD hwharm hwcont hwzero hw0 hx
  change u x - exitExpectation Q D f x = 0 at hwx
  exact sub_eq_zero.mp hwx

end Kallenberg.Internal.PotentialTheory
