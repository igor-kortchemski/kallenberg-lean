/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialSphereUniform
public import Kallenberg.Internal.PotentialTheory.PotentialBallExit
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.PotentialTheory.HittingKernelChecks

/-! # Auxiliary results

Brownian motion leaves a ball at a uniform point; mean values and the Laplacian.

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SphereMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- The Laplacian of the squared distance to `x` is `2d`. -/
private lemma laplacian_norm_sq_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y ↦ ‖y - x‖ ^ 2) y = 2 * d := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hf : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have hdf (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2) z =
        2 • innerSL ℝ (z - x) := by
    simpa using ((hasFDerivAt_id z).sub_const x).norm_sq.fderiv
  have hterm (b : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)) y b b =
        2 * inner ℝ b b := by
    have hconv :
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2) z b) y b =
          fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)) y b b := by
      have h := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).fderiv
      have h' := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L b) h
      simpa using h'
    rw [← hconv]
    have heq : (fun z ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2) z b) =
        fun z ↦ 2 * inner ℝ (z - x) b := by
      funext z
      rw [hdf]
      simp [inner_sub_left, real_inner_comm]
    rw [heq]
    have hi := (((hasFDerivAt_id y).sub_const x).inner ℝ (hasFDerivAt_const b y)).const_mul (2 : ℝ)
    have hi' := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L b) hi.fderiv
    simpa [inner_sub_left, real_inner_comm] using hi'
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Dynkin's formula for squared distance, stopped at the exit from a ball and a deterministic time.
-/
private lemma integral_norm_sq_sub_min_domainExitTime_ball {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ ω, ‖ω.1 ((min (domainExitTime (Metric.ball x r) ω)
        (((n : ℝ≥0) : WithTop ℝ≥0))).untopD 0) - x‖ ^ 2 ∂Q x =
      (d : ℝ) * ∫ ω, (((min (domainExitTime (Metric.ball x r) ω)
        (((n : ℝ≥0) : WithTop ℝ≥0))).untopD 0 : ℝ≥0) : ℝ) ∂Q x := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := domainExitTime (Metric.ball x r)
  let σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (n : ℝ≥0)
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  have hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ := hτ.min_const (n : ℝ≥0)
  have hbdd : IsAEBoundedTime (Q x) σ := ⟨n, ae_of_all _ fun ω ↦ min_le_right _ _⟩
  have hσne (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : σ ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hσK : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω →
      ω.1 s ∈ Metric.closedBall x r :=
    ae_mem_closedBall_min_domainExitTime_ball hQ x hr n
  have hKU : Metric.closedBall x r ⊆ Metric.ball x (r + 1) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hf : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)
      (Metric.ball x (r + 1)) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn
  have hDyn := integral_eval_stoppingTime_eq_of_contDiffOn hQ x hσ hbdd
    (isCompact_closedBall x r) Metric.isOpen_ball hKU hf hσK
  have htime (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω},
        Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2) (ω.1 s)
          ∂lebesgueNNReal =
        (((σ ω).untopD 0 : ℝ≥0) : ℝ) * (2 * d) := by
    simp_rw [laplacian_norm_sq_sub]
    rw [setIntegral_const, measureReal_def, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt,
      toReal_timeToENNReal_of_ne_top (hσne ω), smul_eq_mul]
  simp_rw [htime] at hDyn
  change ∫ ω, ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2 ∂Q x =
    (d : ℝ) * ∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x
  calc
    ∫ ω, ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2 ∂Q x =
        1 / 2 * ∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) * (2 * d) ∂Q x := by
      simpa using hDyn
    _ = 1 / 2 * ((2 * d) * ∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x) := by
      rw [show (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          (((σ ω).untopD 0 : ℝ≥0) : ℝ) * (2 * d)) =
          fun ω ↦ (2 * d) * (((σ ω).untopD 0 : ℝ≥0) : ℝ) by
        funext ω
        ring]
      rw [integral_const_mul]
    _ = (d : ℝ) * ∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x := by ring

/-- Monotonicity of the conversion of an extended time to `[0, ∞]`. -/
private lemma timeToENNReal_mono {a b : WithTop ℝ≥0} (hab : a ≤ b) :
    timeToENNReal a ≤ timeToENNReal b := by
  induction a using WithTop.recTopCoe with
  | top =>
    rw [top_le_iff] at hab
    subst b
    exact le_rfl
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact ENNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 hab)

/-- The supremum of an extended time capped by the natural numbers is the original time. -/
private lemma iSup_timeToENNReal_min_nat (a : WithTop ℝ≥0) :
    (⨆ n : ℕ, timeToENNReal (min a (((n : ℝ≥0) : WithTop ℝ≥0)))) = timeToENNReal a := by
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro n
    exact timeToENNReal_mono (min_le_left _ _)
  · intro w hw
    induction w using ENNReal.recTopCoe with
    | top => exact ((not_lt_of_ge le_top) hw).elim
    | coe t =>
      have ht : (t : WithTop ℝ≥0) < a := (Kallenberg.Internal.Feller.coe_lt_timeToENNReal_iff t a).1 hw
      obtain ⟨n, hn⟩ := exists_nat_gt t
      refine ⟨n, (Kallenberg.Internal.Feller.coe_lt_timeToENNReal_iff t _).2 ?_⟩
      exact lt_min ht (WithTop.coe_lt_coe.2 hn)

/-- The mean exit time from a ball, started at its center, is at most `r² / d`. -/
theorem lintegral_timeToENNReal_domainExitTime_ball_le {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, timeToENNReal (domainExitTime (Metric.ball x r) ω) ∂Q x ≤ ENNReal.ofReal (r ^ 2 / d) := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := domainExitTime (Metric.ball x r)
  let f : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun n ω ↦ timeToENNReal (min (τ ω) (((n : ℝ≥0) : WithTop ℝ≥0)))
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let _ : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hbound (n : ℕ) : ∫⁻ ω, f n ω ∂Q x ≤ ENNReal.ofReal (r ^ 2 / d) := by
    let σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (n : ℝ≥0)
    have hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ :=
      (isStoppingTime_domainExitTime Metric.isOpen_ball).min_const (n : ℝ≥0)
    have hσne (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : σ ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        (((σ ω).untopD 0 : ℝ≥0) : ℝ) :=
      measurable_subtype_coe.comp (hσ.measurable'.untopD 0)
    have hale (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
        (((σ ω).untopD 0 : ℝ≥0) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (WithTop.untopD_le_iff (hσne ω)).2 (min_le_right _ _)
    have haInt : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        (((σ ω).untopD 0 : ℝ≥0) : ℝ)) (Q x) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact hale ω
    have hpath := ae_mem_closedBall_min_domainExitTime_ball hQ x hr n
    have hnormInt : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2) (Q x) := by
      have hm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2 :=
        (((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
          (hσ.measurable'.untopD 0)).sub_const x).norm.pow_const 2)
      refine Integrable.of_bound hm.aestronglyMeasurable (r ^ 2) (hpath.mono fun ω hω ↦ ?_)
      have hmem := hω ((σ ω).untopD 0) (WithTop.coe_untopD_le (σ ω) 0)
      have hdist : ‖ω.1 ((σ ω).untopD 0) - x‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hsq : ∫ ω, ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2 ∂Q x ≤ r ^ 2 := by
      calc
        ∫ ω, ‖ω.1 ((σ ω).untopD 0) - x‖ ^ 2 ∂Q x ≤ ∫ _ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
            r ^ 2 ∂Q x := by
          refine integral_mono_ae hnormInt (integrable_const _) (hpath.mono fun ω hω ↦ ?_)
          have hmem := hω ((σ ω).untopD 0) (WithTop.coe_untopD_le (σ ω) 0)
          have hdist : ‖ω.1 ((σ ω).untopD 0) - x‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
          exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
        _ = r ^ 2 := by simp
    have hid := integral_norm_sq_sub_min_domainExitTime_ball hQ x hr n
    have hmean : ∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x ≤ r ^ 2 / d := by
      rw [hid] at hsq
      rw [mul_comm] at hsq
      exact (le_div_iff₀ hd).2 hsq
    calc
      ∫⁻ ω, f n ω ∂Q x = ∫⁻ ω, ENNReal.ofReal (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x := by
        apply lintegral_congr
        intro ω
        exact timeToENNReal_eq_ofReal_untopD_of_ne_top (hσne ω)
      _ = ENNReal.ofReal (∫ ω, (((σ ω).untopD 0 : ℝ≥0) : ℝ) ∂Q x) :=
        (ofReal_integral_eq_lintegral_ofReal haInt (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _)).symm
      _ ≤ ENNReal.ofReal (r ^ 2 / d) := ENNReal.ofReal_le_ofReal hmean
  have hfmeas (n : ℕ) : Measurable (f n) := by
    apply Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
    intro t
    exact measurableSet_lt measurable_const
      (((isStoppingTime_domainExitTime Metric.isOpen_ball).min_const (n : ℝ≥0)).measurable')
  have hfmono : Monotone f := by
    intro n m hnm ω
    apply timeToENNReal_mono
    exact min_le_min_left _ (WithTop.coe_le_coe.2 (by exact_mod_cast hnm))
  calc
    ∫⁻ ω, timeToENNReal (τ ω) ∂Q x = ∫⁻ ω, ⨆ n, f n ω ∂Q x := by
      apply lintegral_congr
      intro ω
      exact (iSup_timeToENNReal_min_nat (τ ω)).symm
    _ = ⨆ n, ∫⁻ ω, f n ω ∂Q x := lintegral_iSup hfmeas hfmono
    _ ≤ ENNReal.ofReal (r ^ 2 / d) := iSup_le hbound

/-- Brownian motion started at the center of a ball exits it almost surely. -/
theorem ae_domainExitTime_ball_lt_top {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂Q x, domainExitTime (Metric.ball x r) ω < ⊤ := by
  have hfin := (lintegral_timeToENNReal_domainExitTime_ball_le hQ x hr).trans_lt ENNReal.ofReal_lt_top
  have hm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      timeToENNReal (domainExitTime (Metric.ball x r) ω) := by
    apply Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
    intro t
    exact measurableSet_lt measurable_const (measurable_domainExitTime Metric.isOpen_ball)
  filter_upwards [ae_lt_top hm hfin.ne] with ω hω
  by_contra h
  have htop : domainExitTime (Metric.ball x r) ω = ⊤ := top_unique (le_of_not_gt h)
  rw [htop] at hω
  exact (lt_irrefl _ hω).elim

/-- The hitting kernel of a sphere from its center is the unstopped Brownian law mapped by the
stopped evaluation. -/
lemma hittingKernel_sphere_eq_map {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) (Metric.sphere x r) x =
      (Q x).map fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
        ω.1 t) (Metric.sphere x r) ω).untopD 0) := by
  have hHit := measurable_hittingPos_sphere x r
  have hEvent : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      hittingPos (fun t ω ↦ ω.1 t) (Metric.sphere x r) ω < (⊤ : WithTop ℝ≥0)} :=
    measurableSet_lt hHit measurable_const
  have hEval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((hittingPos (fun t ω ↦ ω.1 t) (Metric.sphere x r) ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hHit.untopD 0)
  rw [hittingKernel_apply_of_measurable Q hEvent hEval x]
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hfin : ∀ᵐ ω ∂Q x,
      hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.sphere x r) ω < ⊤ := by
    filter_upwards [hT.ae_eval_zero x, ae_domainExitTime_ball_lt_top hQ x hr] with ω hω0 hω
    rw [hittingPos_sphere_eq_domainExitTime_ball x hr ω hω0]
    exact hω
  congr 1
  exact Measure.restrict_eq_self_of_ae_mem hfin

/-- The stopped Brownian law from the center of a sphere is carried by that sphere. -/
private lemma map_stopped_sphere_apply_compl {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ((Q x).map fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.sphere x r) ω).untopD 0)) (Metric.sphere x r)ᶜ = 0 := by
  have hHit := measurable_hittingPos_sphere x r
  have hEval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((hittingPos (fun t ω ↦ ω.1 t) (Metric.sphere x r) ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hHit.untopD 0)
  rw [Measure.map_apply hEval Metric.isClosed_sphere.measurableSet.compl]
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hmem : ∀ᵐ ω ∂Q x,
      ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.sphere x r) ω).untopD 0) ∈ Metric.sphere x r := by
    filter_upwards [hT.ae_eval_zero x, ae_domainExitTime_ball_lt_top hQ x hr] with ω hω0 hfin
    have hstart : ω.1 0 ∈ Metric.ball x r := by rw [hω0]; exact Metric.mem_ball_self hr
    rw [hittingPos_sphere_eq_domainExitTime_ball x hr ω hω0]
    exact Metric.frontier_ball_subset_sphere
      (domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hfin)
  change (Q x) {ω | ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
    ω.1 t) (Metric.sphere x r) ω).untopD 0) ∉ Metric.sphere x r} = 0
  exact ae_iff.1 hmem

/-- The stopped Brownian law on a sphere is invariant under every linear isometry fixing the
center. -/
private lemma map_stopped_sphere_invariant {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((Q x).map fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
      ω.1 t) (Metric.sphere x r) ω).untopD 0)).map (fun y ↦ x + e (y - x)) =
      (Q x).map fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
        ω.1 t) (Metric.sphere x r) ω).untopD 0) := by
  let Φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ ⟨fun t ↦ x + e (ω.1 t - x), by
      exact continuous_const.add (e.continuous.comp (ω.2.sub continuous_const))⟩
  let Z : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (Metric.sphere x r) ω).untopD 0)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ x + e (y - x)
  have hΦ : Measurable Φ :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_of_eval fun t ↦
      measurable_const.add (e.continuous.measurable.comp
        ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x))
  have hZ : Measurable Z :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
      ((measurable_hittingPos_sphere x r).untopD 0)
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have hhit (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.sphere x r) (Φ ω) =
      hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.sphere x r) ω := by
    have hset : {t : ℝ≥0 | 0 < t ∧ (Φ ω).1 t ∈ Metric.sphere x r} =
        {t : ℝ≥0 | 0 < t ∧ ω.1 t ∈ Metric.sphere x r} := by
      ext t
      simp [Φ]
      rw [← e.map_sub, e.norm_map]
      simp
    unfold hittingPos
    rw [hset]
  have hgZ : g ∘ Z = Z ∘ Φ := by
    funext ω
    simp only [Function.comp_apply, g, Z]
    rw [hhit]
  change ((Q x).map Z).map g = (Q x).map Z
  calc
    ((Q x).map Z).map g = (Q x).map (g ∘ Z) := Measure.map_map hg hZ
    _ = (Q x).map (Z ∘ Φ) := by rw [hgZ]
    _ = ((Q x).map Φ).map Z := (Measure.map_map hZ hΦ).symm
    _ = (Q x).map Z := by
      have hlaw : (Q x).map Φ = Q x := map_brownianFamily_add_isometryEquiv hQ e x x
      rw [hlaw]

/-- The hitting time of the empty set is infinite. -/
private lemma hittingPos_empty_path {d : ℕ} (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (∅ : Set (EuclideanSpace ℝ (Fin d))) ω = ⊤ := by
  unfold hittingPos
  have hset : {t : ℝ≥0 | 0 < t ∧ ω.1 t ∈ (∅ : Set (EuclideanSpace ℝ (Fin d)))} = ∅ := by
    ext t
    simp
  rw [hset, Set.image_empty, sInf_empty]

/-- Check of `hittingKernel` and of `sphereUniform`: Brownian motion started at the center of a
sphere hits it at a uniform point. -/
theorem hittingKernel_sphere_eq_sphereUniform {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) (Metric.sphere x r) x = sphereUniform x r := by
  by_cases hd : d = 0
  · subst d
    have hsphere : Metric.sphere x r = (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro y hy
      have hyx : y = x := Subsingleton.elim _ _
      rw [Metric.mem_sphere, hyx, dist_self] at hy
      exact hr.ne' hy.symm
    rw [hsphere, sphereUniform_eq_zero_of_eq_zero rfl]
    have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin 0))) ↦
        ω.1 t) (∅ : Set (EuclideanSpace ℝ (Fin 0)))) := by
      convert (measurable_const : Measurable fun _ : ContinuousPath (EuclideanSpace ℝ (Fin 0)) ↦
        (⊤ : WithTop ℝ≥0)) using 1
      funext ω
      exact hittingPos_empty_path ω
    have hEvent : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
        hittingPos (fun t ω ↦ ω.1 t) (∅ : Set (EuclideanSpace ℝ (Fin 0))) ω < (⊤ : WithTop ℝ≥0)} :=
      measurableSet_lt hHit measurable_const
    have hEval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) ↦
        ω.1 ((hittingPos (fun t ω ↦ ω.1 t) (∅ : Set (EuclideanSpace ℝ (Fin 0))) ω).untopD 0) :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hHit.untopD 0)
    rw [hittingKernel_apply_of_measurable Q hEvent hEval x]
    have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
        hittingPos (fun t ω ↦ ω.1 t) (∅ : Set (EuclideanSpace ℝ (Fin 0))) ω < (⊤ : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp [hittingPos_empty_path]
    rw [hset, Measure.restrict_empty, Measure.map_zero]
  · let _ : NeZero d := ⟨hd⟩
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (NeZero.pos d)
    let Z : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ ω.1 ((hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (Metric.sphere x r) ω).untopD 0)
    have hZ : Measurable Z :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
        ((measurable_hittingPos_sphere x r).untopD 0)
    have hrepr : hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) (Metric.sphere x r) x =
        (Q x).map Z := hittingKernel_sphere_eq_map hQ x hr
    rw [hrepr]
    let _ : IsProbabilityMeasure ((Q x).map Z) := by
      refine ⟨?_⟩
      rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ]
      have hp : IsProbabilityMeasure (Q x) :=
        (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
      exact hp.measure_univ
    apply eq_sphereUniform_of_isProbabilityMeasure_of_invariant x hr
    · exact map_stopped_sphere_apply_compl hQ x hr
    · intro e
      exact map_stopped_sphere_invariant hQ x r e

end Kallenberg.Internal.PotentialTheory
