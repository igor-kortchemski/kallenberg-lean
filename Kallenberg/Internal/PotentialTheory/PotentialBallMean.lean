/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.UniformSphereExit
public import Kallenberg.Internal.PotentialTheory.PotentialLaplacian
public import Kallenberg.Internal.PotentialTheory.PotentialZeroExtension

/-! # Exit position from a ball and spherical means

Brownian motion started at the centre of a ball leaves it at a point with the uniform law on the
sphere. With Dynkin's formula this gives the difference between the mean of a `C²` function `u` over
a sphere and its value at the centre, in terms of the Laplacian of `u`, and the link between the
sign of the Laplacian and the mean inequality on spheres. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Brownian motion stopped at the first exit from a ball has law `sphereUniform`. -/
lemma map_domainExitTime_ball_eq_sphereUniform {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (Q x).map (fun ω ↦ ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) =
      sphereUniform x r := by
  rw [← hittingKernel_sphere_eq_sphereUniform hQ x hr, hittingKernel_sphere_eq_map hQ x hr]
  apply Measure.map_congr
  filter_upwards [Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ |>.ae_eval_zero x]
    with ω hω0
  exact congrArg (fun t : WithTop ℝ≥0 ↦ ω.1 (t.untopD 0))
    (hittingPos_sphere_eq_domainExitTime_ball x hr ω hω0).symm

/-- For Brownian motion started at the centre of a ball, the integral of a function of the exit
position is the mean of the function over the sphere. -/
lemma integral_exit_ball_eq_integral_sphereUniform {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : AEStronglyMeasurable v (sphereUniform x r)) :
    ∫ ω, v (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x =
      ∫ y, v y ∂sphereUniform x r := by
  have hlaw := map_domainExitTime_ball_eq_sphereUniform hQ x hr
  rw [← hlaw] at hv ⊢
  exact (integral_map (Internal.LocalTime.measurable_continuousPath_eval_time
    ((measurable_domainExitTime Metric.isOpen_ball).untopD 0)).aemeasurable hv).symm

/-- For Brownian motion started at the centre of a ball, the integral of a function of the exit
position is the mean of the function over the sphere: case of a function continuous on the sphere.
-/
lemma integral_exit_ball_eq_integral_sphereUniform_of_continuousOn {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v (Metric.sphere x r)) :
    ∫ ω, v (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x =
      ∫ y, v y ∂sphereUniform x r := by
  refine integral_exit_ball_eq_integral_sphereUniform hQ x hr ?_
  have h := hv.aestronglyMeasurable (μ := sphereUniform x r) Metric.isClosed_sphere.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (sphereUniform_apply_compl_sphere x hr))] at h

/-- Almost surely, Brownian motion started at the centre of a ball leaves the ball in finite time,
and it stays in the closed ball up to the exit time, included. -/
lemma ae_domainExitTime_ball_lt_top_and_mem_closedBall {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂Q x, domainExitTime (Metric.ball x r) ω < ⊤ ∧
      ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ domainExitTime (Metric.ball x r) ω →
        ω.1 s ∈ Metric.closedBall x r := by
  filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x,
    ae_domainExitTime_ball_lt_top hQ x hr] with ω hω0 hfin
  exact ⟨hfin, fun _ hs ↦ mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 hs⟩

/-- The real representative of the exit time from a ball is integrable under the Brownian law
started at its centre. -/
lemma integrable_untopD_domainExitTime_ball {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (((domainExitTime (Metric.ball x r) ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  let T : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦ ((τ ω).untopD 0 : ℝ≥0)
  have hTmeas : Measurable T :=
    measurable_subtype_coe.comp ((isStoppingTime_domainExitTime Metric.isOpen_ball).measurable'.untopD 0)
  have hlin : ∫⁻ ω, ENNReal.ofReal (T ω) ∂Q x =
      ∫⁻ ω, timeToENNReal (τ ω) ∂Q x := by
    apply lintegral_congr_ae
    filter_upwards [ae_domainExitTime_ball_lt_top hQ x hr] with ω hω
    exact (timeToENNReal_eq_ofReal_untopD_of_ne_top (ne_of_lt hω)).symm
  have hfin : ∫⁻ ω, ENNReal.ofReal (T ω) ∂Q x < ⊤ := by
    rw [hlin]
    exact (lintegral_timeToENNReal_domainExitTime_ball_le hQ x hr).trans_lt ENNReal.ofReal_lt_top
  exact (lintegral_ofReal_ne_top_iff_integrable hTmeas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _)).mp hfin.ne

/-- Dynkin's formula for a function of class `C²` on `D`, stopped at the exit from a ball
compactly contained in `D`. -/
lemma integral_exit_ball_eq_add_laplacian {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u D) :
    ∫ ω, u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x =
      u x + 1 / 2 * ∫ ω, ∫ s in
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
          Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x := by
  classical
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  have hτstop : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x r
  have hKcompact : IsCompact K := isCompact_closedBall x r
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hτfin : ∀ᵐ ω ∂Q x, τ ω < ⊤ := ae_domainExitTime_ball_lt_top hQ x hr
  have hKsubD : K ⊆ D := hball
  obtain ⟨Cu, hCu⟩ := hKcompact.exists_bound_of_continuousOn (hu.continuousOn.mono hKsubD)
  have hCu_nonneg : 0 ≤ Cu := (norm_nonneg (u x)).trans (hCu x (Metric.mem_closedBall_self hr.le))
  have hΔcontD : ContinuousOn (Laplacian.laplacian u) D :=
    continuousOn_laplacian_of_contDiffOn hD hu
  obtain ⟨CΔ, hCΔ⟩ := hKcompact.exists_bound_of_continuousOn (hΔcontD.mono hKsubD)
  have hCΔ_nonneg : 0 ≤ CΔ :=
    (norm_nonneg (Laplacian.laplacian u x)).trans (hCΔ x (Metric.mem_closedBall_self hr.le))
  let v : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator u
  have hv_meas : Measurable v :=
    measurable_indicator_of_subset_of_measurable_domRestrict hD.measurableSet hD.measurableSet
      (by intro y hy; exact hy) (continuousOn_iff_continuous_domRestrict.mp hu.continuousOn).measurable
  let w : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (Laplacian.laplacian u)
  have hw_meas : Measurable w :=
    measurable_indicator_of_subset_of_measurable_domRestrict hD.measurableSet
      hKcompact.isClosed.measurableSet hKsubD
      (continuousOn_iff_continuous_domRestrict.mp hΔcontD).measurable
  let τn : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    fun n ω ↦ min (τ ω) (((n : ℝ≥0) : WithTop ℝ≥0))
  have hDyn (n : ℕ) :
      ∫ ω, u (ω.1 ((τn n ω).untopD 0)) ∂Q x =
        u x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τn n ω},
            Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x := by
    have hτnstop : IsStoppingTime (Filtration.pathRightCont Continuous) (τn n) :=
      hτstop.min_const (n : ℝ≥0)
    have hbdd : IsAEBoundedTime (Q x) (τn n) :=
      ⟨(n : ℝ≥0), ae_of_all _ fun ω ↦ min_le_right _ _⟩
    exact integral_eval_stoppingTime_eq_of_contDiffOn hQ x hτnstop hbdd
      hKcompact hD hKsubD hu (ae_mem_closedBall_min_domainExitTime_ball hQ x hr n)
  have hLHS_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, u (ω.1 ((τn n ω).untopD 0)) ∂Q x) atTop
        (𝓝 (∫ ω, u (ω.1 ((τ ω).untopD 0)) ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cu) (fun n ↦ ?_)
      (integrable_const Cu) (fun n ↦ ?_) ?_
    · have hpath := ae_mem_closedBall_min_domainExitTime_ball hQ x hr n
      have heval_meas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          ω.1 ((τn n ω).untopD 0) :=
        Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
          ((hτstop.min_const (n : ℝ≥0)).measurable'.untopD 0)
      have hv_comp : AEStronglyMeasurable
          (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
            v (ω.1 ((τn n ω).untopD 0))) (Q x) :=
        (hv_meas.comp heval_meas).aestronglyMeasurable
      refine hv_comp.congr ?_
      filter_upwards [hpath] with ω hω
      have hmem : ω.1 ((τn n ω).untopD 0) ∈ K := hω _ (WithTop.coe_untopD_le _ _)
      change v (ω.1 ((τn n ω).untopD 0)) = u (ω.1 ((τn n ω).untopD 0))
      simp [v, Set.indicator_of_mem (hKsubD hmem)]
    · filter_upwards [ae_mem_closedBall_min_domainExitTime_ball hQ x hr n] with ω hω
      exact hCu _ (hω _ (WithTop.coe_untopD_le _ _))
    · filter_upwards [hτfin] with ω hfin
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      obtain ⟨N, hN⟩ := exists_nat_ge (m : ℝ)
      have hmin_ge : ∀ n : ℕ, N ≤ n → min (τ ω) (((n : ℝ≥0) : WithTop ℝ≥0)) = τ ω := by
        intro n hn
        rw [← hm]
        refine min_eq_left ?_
        have hmn : (m : ℝ) ≤ ((n : ℝ≥0) : ℝ) := by
          simpa using le_trans hN (by exact_mod_cast hn)
        exact WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hmn)
      have hev : (fun n : ℕ ↦ u (ω.1 ((τn n ω).untopD 0))) =ᶠ[atTop]
          fun _ ↦ u (ω.1 ((τ ω).untopD 0)) := by
        filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hmin_ge n hn⟩] with n hn
        simp only [τn]
        rw [hn]
      exact tendsto_const_nhds.congr' hev.symm
  have hτ_real_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (((τ ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := integrable_untopD_domainExitTime_ball hQ x hr
  have hbound_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      CΔ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := hτ_real_int.const_mul CΔ
  let Hn : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun n ω ↦
    ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τn n ω}, w (ω.1 s) ∂lebesgueNNReal
  let Hinf : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦
    ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, w (ω.1 s) ∂lebesgueNNReal
  have hHn_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, Hn n ω ∂Q x) atTop (𝓝 (∫ ω, Hinf ω ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ CΔ * (((τ ω).untopD 0 : ℝ≥0) : ℝ))
      (fun n ↦ ?_) hbound_int (fun n ↦ ?_) ?_
    · exact (stronglyMeasurable_setIntegral_eval
        (hτstop.min_const (n : ℝ≥0)) hw_meas).aestronglyMeasurable
    · filter_upwards [ae_mem_closedBall_min_domainExitTime_ball hQ x hr n, hτfin]
        with ω hpath hfin
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      have hτn_ne_top : τn n ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      have hfin_set : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < τn n ω} < ⊤ := by
        have hsub : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τn n ω} ⊆ Set.Iic (n : ℝ≥0) := by
          intro s hs
          exact Set.mem_Iic.2 (WithTop.coe_le_coe.1 (le_of_lt (hs.trans_le (min_le_right _ _))))
        exact (measure_mono hsub).trans_lt (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top (n : ℝ≥0))
      have hle := norm_setIntegral_le_of_norm_le_const (f := fun s : ℝ≥0 ↦ w (ω.1 s))
        (C := CΔ) hfin_set (fun s hs ↦ ?_)
      · rw [lebesgueNNReal_real_coe_lt_of_ne_top hτn_ne_top] at hle
        have hreal_le : ((τn n ω).untopD 0 : ℝ≥0) ≤ ((τ ω).untopD 0 : ℝ≥0) := by
          have h1 : (τn n ω).untopD 0 ≤ m := by
            rw [WithTop.untopD_le_iff (x := τn n ω) hτn_ne_top]
            rw [hm]
            exact min_le_left _ _
          rw [← hm, WithTop.untopD_coe]
          exact h1
        calc ‖Hn n ω‖ ≤ CΔ * (((τn n ω).untopD 0 : ℝ≥0) : ℝ) := hle
          _ ≤ CΔ * (((τ ω).untopD 0 : ℝ≥0) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hreal_le) hCΔ_nonneg
      · have hsK : ω.1 s ∈ K := hpath s (le_of_lt hs)
        have hw_eq : w (ω.1 s) = Laplacian.laplacian u (ω.1 s) := by
          change K.indicator (Laplacian.laplacian u) (ω.1 s) = _
          exact Set.indicator_of_mem hsK _
        rw [hw_eq]
        exact hCΔ _ hsK
    · filter_upwards [hτfin] with ω hfin
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      obtain ⟨N, hN⟩ := exists_nat_ge (m : ℝ)
      have hmin_ge : ∀ n : ℕ, N ≤ n → τn n ω = τ ω := by
        intro n hn
        dsimp [τn]
        rw [← hm]
        refine min_eq_left ?_
        have hmn : (m : ℝ) ≤ ((n : ℝ≥0) : ℝ) := by
          simpa using le_trans hN (by exact_mod_cast hn)
        exact WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hmn)
      have hev : (fun n : ℕ ↦ Hn n ω) =ᶠ[atTop] fun _ ↦ Hinf ω := by
        filter_upwards [eventually_atTop.2 ⟨N, hmin_ge⟩] with n hn
        dsimp [Hn, Hinf]
        rw [hn]
      exact tendsto_const_nhds.congr' hev.symm
  have hDynH (n : ℕ) :
      ∫ ω, u (ω.1 ((τn n ω).untopD 0)) ∂Q x =
        u x + 1 / 2 * ∫ ω, Hn n ω ∂Q x := by
    rw [hDyn n]
    congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_mem_closedBall_min_domainExitTime_ball hQ x hr n] with ω hpath
    apply setIntegral_congr_fun (Kallenberg.Internal.Feller.measurableSet_coe_lt (τn n ω))
    intro s hs
    have hsK : ω.1 s ∈ K := hpath s (le_of_lt hs)
    change Laplacian.laplacian u (ω.1 s) = K.indicator (Laplacian.laplacian u) (ω.1 s)
    exact (Set.indicator_of_mem hsK _).symm
  have hlimit_eq :
      Tendsto (fun n : ℕ ↦ ∫ ω, u (ω.1 ((τn n ω).untopD 0)) ∂Q x) atTop
        (𝓝 (u x + 1 / 2 * ∫ ω, Hinf ω ∂Q x)) := by
    have hfun : (fun n : ℕ ↦ ∫ ω, u (ω.1 ((τn n ω).untopD 0)) ∂Q x) =
        fun n : ℕ ↦ u x + 1 / 2 * ∫ ω, Hn n ω ∂Q x := funext hDynH
    rw [hfun]
    exact tendsto_const_nhds.add (hHn_tendsto.const_mul (1 / 2))
  have hEqH : ∫ ω, u (ω.1 ((τ ω).untopD 0)) ∂Q x =
      u x + 1 / 2 * ∫ ω, Hinf ω ∂Q x := tendsto_nhds_unique hLHS_tendsto hlimit_eq
  have hHinf_eq :
      ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
          Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x =
        ∫ ω, Hinf ω ∂Q x := by
    apply integral_congr_ae
    filter_upwards [hT.ae_eval_zero x] with ω hω0
    apply setIntegral_congr_fun (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω))
    intro s hs
    have hsK : ω.1 s ∈ K := mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)
    change Laplacian.laplacian u (ω.1 s) = K.indicator (Laplacian.laplacian u) (ω.1 s)
    exact (Set.indicator_of_mem hsK _).symm
  rw [hEqH, hHinf_eq]

/-- The Laplacian integral in Dynkin's formula for a `C²` function on `D` is integrable. -/
lemma integrable_setIntegral_laplacian_exit_ball {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u D) :
    Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
        Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal) (Q x) := by
  classical
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x r
  have hKcompact : IsCompact K := isCompact_closedBall x r
  have hτstop : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hτfin : ∀ᵐ ω ∂Q x, τ ω < ⊤ := ae_domainExitTime_ball_lt_top hQ x hr
  have hΔcontD : ContinuousOn (Laplacian.laplacian u) D :=
    continuousOn_laplacian_of_contDiffOn hD hu
  obtain ⟨CΔ, hCΔ⟩ := hKcompact.exists_bound_of_continuousOn (hΔcontD.mono hball)
  have hCΔ_nonneg : 0 ≤ CΔ :=
    (norm_nonneg (Laplacian.laplacian u x)).trans (hCΔ x (Metric.mem_closedBall_self hr.le))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (Laplacian.laplacian u)
  have hw_meas : Measurable w :=
    measurable_indicator_of_subset_of_measurable_domRestrict hD.measurableSet
      hKcompact.isClosed.measurableSet hball
      (continuousOn_iff_continuous_domRestrict.mp hΔcontD).measurable
  have hτ_real_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (((τ ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := integrable_untopD_domainExitTime_ball hQ x hr
  have hbound_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      CΔ * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := hτ_real_int.const_mul CΔ
  let H : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦
    ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, w (ω.1 s) ∂lebesgueNNReal
  have hH_sm : StronglyMeasurable H :=
    stronglyMeasurable_setIntegral_eval hτstop hw_meas
  have hH_bound : ∀ᵐ ω ∂Q x,
      ‖H ω‖ ≤ CΔ * (((τ ω).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [hT.ae_eval_zero x, hτfin] with ω hω0 hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
    have hfin_set : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} < ⊤ := by
      have hsub : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} ⊆ Set.Iic m := by
        intro s hs
        have hs' : (s : WithTop ℝ≥0) < (m : WithTop ℝ≥0) := by simpa [hm] using hs
        exact Set.mem_Iic.2 (WithTop.coe_le_coe.1 hs'.le)
      exact (measure_mono hsub).trans_lt (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top m)
    have hnorm := norm_setIntegral_le_of_norm_le_const (f := fun s : ℝ≥0 ↦ w (ω.1 s))
      (C := CΔ) hfin_set (fun s hs ↦ ?_)
    · rw [lebesgueNNReal_real_coe_lt_of_ne_top (ne_of_lt hfin)] at hnorm
      exact hnorm
    · have hsK : ω.1 s ∈ K := mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)
      have hw_eq : w (ω.1 s) = Laplacian.laplacian u (ω.1 s) := by
        change K.indicator (Laplacian.laplacian u) (ω.1 s) = _
        exact Set.indicator_of_mem hsK _
      rw [hw_eq]
      exact hCΔ _ hsK
  have hH_int : Integrable H (Q x) := by
    refine hbound_int.mono hH_sm.aestronglyMeasurable ?_
    filter_upwards [hH_bound] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg hCΔ_nonneg (NNReal.coe_nonneg _))]
    exact hω
  have hGH : H =ᵐ[Q x] fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
        Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal := by
    filter_upwards [hT.ae_eval_zero x] with ω hω0
    apply setIntegral_congr_fun (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω))
    intro s hs
    have hsK : ω.1 s ∈ K := mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)
    change K.indicator (Laplacian.laplacian u) (ω.1 s) = Laplacian.laplacian u (ω.1 s)
    exact Set.indicator_of_mem hsK _
  exact hH_int.congr hGH

/-- Dynkin's formula at the exit from a ball, for a function of class `C²` on the whole space, in
terms of the mean over the sphere. -/
lemma integral_sphereUniform_eq_add_integral_laplacian {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ y, u y ∂sphereUniform x r = u x +
      1 / 2 * ∫ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
        ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
          Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x := by
  rw [← integral_exit_ball_eq_integral_sphereUniform_of_continuousOn hQ x hr hu.continuous.continuousOn]
  exact integral_exit_ball_eq_add_laplacian hQ isOpen_univ x hr (Set.subset_univ _) hu.contDiffOn

/-- A `C²` function with nonpositive Laplacian on a closed ball has the spherical mean inequality
on that ball. -/
lemma integral_sphereUniform_le_of_laplacian_nonpos {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ y ∈ Metric.closedBall x r, Laplacian.laplacian u y ≤ 0) :
    ∫ y, u y ∂sphereUniform x r ≤ u x := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  have hpath : ∀ᵐ ω ∂Q x, τ ω < ⊤ ∧ ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      ω.1 s ∈ Metric.closedBall x r := ae_domainExitTime_ball_lt_top_and_mem_closedBall hQ x hr
  have hA : ∫ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
        Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hpath] with ω hω
    apply setIntegral_nonpos (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω))
    intro s hs
    exact hΔ _ (hω.2 s hs.le)
  have hdyn := integral_sphereUniform_eq_add_integral_laplacian hQ x hr hu
  rw [hdyn]
  have hmul : (1 / 2 : ℝ) * ∫ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
        Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hA
  linarith

/-- If a `C²` function satisfies the spherical mean inequality at a centre for all sufficiently
small radii, its Laplacian is nonpositive at that centre. -/
lemma laplacian_nonpos_of_integral_sphereUniform_le {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {ε : ℝ} (hε : 0 < ε)
    (hmean : ∀ r, 0 < r → r < ε → ∫ y, u y ∂sphereUniform x r ≤ u x) :
    Laplacian.laplacian u x ≤ 0 := by
  by_contra hnonpos
  have hxpos : 0 < Laplacian.laplacian u x := lt_of_not_ge hnonpos
  let c : ℝ := Laplacian.laplacian u x / 2
  have hc : 0 < c := half_pos hxpos
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | c < Laplacian.laplacian u y}
  have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_laplacian_of_contDiff hu)
  have hxU : x ∈ U := by exact half_lt_self hxpos
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hK : Metric.closedBall x r ⊆ U := by
    exact (Metric.closedBall_subset_ball hrδ).trans hδU
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  let T : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦ ((τ ω).untopD 0 : ℝ≥0)
  let A : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦
    ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
      Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal
  have hTfamily := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let _ : IsProbabilityMeasure (Q x) := hTfamily.isMarkovKernel.isProbabilityMeasure x
  have hpath : ∀ᵐ ω ∂Q x, τ ω < ⊤ ∧ ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      ω.1 s ∈ Metric.closedBall x r := ae_domainExitTime_ball_lt_top_and_mem_closedBall hQ x hr
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall x r).exists_bound_of_continuousOn
    (continuous_laplacian_of_contDiff hu).continuousOn
  have hTint : Integrable T (Q x) := integrable_untopD_domainExitTime_ball hQ x hr
  have hTpos : ∀ᵐ ω ∂Q x, 0 < T ω := by
    filter_upwards [hTfamily.ae_eval_zero x, hpath] with ω hω0 hω
    have hstart : ω.1 0 ∈ Metric.ball x r := by rw [hω0]; exact Metric.mem_ball_self hr
    have hpos := ((isTerminalTime_domainExitTime_and_mem_frontier Metric.isOpen_ball).2 ω hstart).1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hω.1)
    have hτ : τ ω = (t : WithTop ℝ≥0) := ht.symm
    change 0 < τ ω at hpos
    rw [hτ] at hpos
    have ht0 : 0 < t := WithTop.coe_pos.1 hpos
    change 0 < T ω
    simp only [T, hτ, WithTop.untopD_coe, NNReal.coe_pos]
    exact ht0
  have hTnonneg : 0 ≤ᵐ[Q x] T := hTpos.mono fun ω hω ↦ hω.le
  have hTintegral : 0 < ∫ ω, T ω ∂Q x := by
    have hne : (∫ ω, T ω ∂Q x) ≠ 0 := by
      intro hzero
      have hzeroae := (integral_eq_zero_iff_of_nonneg_ae hTnonneg hTint).mp hzero
      obtain ⟨ω, hω0, hωpos⟩ := (hzeroae.and hTpos).exists
      exact (ne_of_gt hωpos) hω0
    exact lt_of_le_of_ne (integral_nonneg_of_ae hTnonneg) (Ne.symm hne)
  have hinner : ∀ᵐ ω ∂Q x, c * T ω ≤ A ω := by
    filter_upwards [hpath] with ω hω
    have hmeasure : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} < ⊤ := by
      rw [Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hω.1)
      rw [← ht]
      exact ENNReal.coe_lt_top
    let _ : IsFiniteMeasure (lebesgueNNReal.restrict
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}) := isFiniteMeasure_restrict.2 hmeasure.ne
    have hΔint : IntegrableOn (fun s ↦ Laplacian.laplacian u (ω.1 s))
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} lebesgueNNReal := by
      refine Integrable.of_bound ((continuous_laplacian_of_contDiff hu).comp ω.2).aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω))] with s hs
      exact hC _ (hω.2 s hs.le)
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ c)
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} lebesgueNNReal := integrable_const c
    have hmono : (∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, c ∂lebesgueNNReal) ≤ A ω := by
      apply setIntegral_mono_on hconst hΔint (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω))
      intro s hs
      exact (hK (hω.2 s hs.le)).le
    have hconstVal : (∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, c ∂lebesgueNNReal) =
        c * T ω := by
      rw [setIntegral_const, lebesgueNNReal_real_coe_lt_of_ne_top (ne_of_lt hω.1), smul_eq_mul]
      ring
    rwa [hconstVal] at hmono
  have hAint : Integrable A (Q x) :=
    integrable_setIntegral_laplacian_exit_ball hQ isOpen_univ x hr (Set.subset_univ _) hu.contDiffOn
  have houter : c * ∫ ω, T ω ∂Q x ≤ ∫ ω, A ω ∂Q x := by
    have hcT : Integrable (fun ω ↦ c * T ω) (Q x) := hTint.const_mul c
    have hmono := integral_mono_ae hcT hAint hinner
    rwa [integral_const_mul] at hmono
  have hApos : 0 < ∫ ω, A ω ∂Q x := (mul_pos hc hTintegral).trans_le houter
  have hdyn := integral_sphereUniform_eq_add_integral_laplacian hQ x hr hu
  have hmeanr := hmean r hr hrε
  rw [hdyn] at hmeanr
  have hAle : (∫ ω, A ω ∂Q x) ≤ 0 := by
    have hmul : (1 / 2 : ℝ) * ∫ ω, A ω ∂Q x ≤ 0 := by linarith
    linarith
  exact (not_lt_of_ge hAle) hApos

end Kallenberg.Internal.PotentialTheory
