/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UniformSphereExit
public import Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
public import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
public import Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits

/-! # Auxiliary results: The exit expectation solves the Dirichlet problem

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- On the closure of an open set, only the boundary values of the integrated function contribute to
the exit expectation. -/
lemma exitExpectation_eq_indicator (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure D) :
    exitExpectation Q D f x = exitExpectation Q D ((frontier D).indicator f) x := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω < ⊤} :=
    measurableSet_lt (measurable_domainExitTime hD) measurable_const
  unfold exitExpectation
  refine setIntegral_congr_ae hS ((hT.ae_eval_zero x).mono fun ω hω hωS ↦ ?_)
  have hfr := domainExitTime_mem_frontier_of_mem_closure hD (hω ▸ hx) hωS
  exact (Set.indicator_of_mem hfr f).symm

/-- The exit expectation is the integral against the hitting kernel of the complement, for every
starting point in the closure of the open set. -/
private lemma exitExpectation_eq_integral_hittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure D) :
    exitExpectation Q D f x = ∫ y, f y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator f
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hζ : Measurable (domainExitTime D) := measurable_domainExitTime hD
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω < ⊤} :=
    measurableSet_lt hζ measurable_const
  have hHit : Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) Dᶜ) := by
    change Measurable (domainExitTime D)
    exact hζ
  have hEvent : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      hittingPos (fun t ω ↦ ω.1 t) Dᶜ ω < (⊤ : WithTop ℝ≥0)} := measurableSet_lt hHit measurable_const
  have hEval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((hittingPos (fun t ω ↦ ω.1 t) Dᶜ ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hHit.untopD 0)
  have hg : Measurable g := by
    classical
    have h := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (frontier D)ᶜ))
      isClosed_frontier.measurableSet
    have he : (frontier D).piecewise f (fun _ ↦ 0) = g := Set.piecewise_eq_indicator
    rwa [he] at h
  have hpos : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) Dᶜ =
      domainExitTime D := rfl
  have hKernel : hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x =
      ((Q x).restrict {ω | domainExitTime D ω < ⊤}).map
        (fun ω ↦ ω.1 ((domainExitTime D ω).untopD 0)) := by
    simpa only [hpos] using hittingKernel_apply_of_measurable Q hEvent hEval x
  have hcarry : ∀ᵐ y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x, y ∈ frontier D := by
    apply ae_iff.2
    rw [hKernel]
    change (Measure.map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((domainExitTime D ω).untopD 0)) ((Q x).restrict {ω | domainExitTime D ω < ⊤}))
        (frontier D)ᶜ = 0
    rw [Measure.map_apply
      (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0))
      isClosed_frontier.measurableSet.compl,
      Measure.restrict_apply ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
        (hζ.untopD 0)) isClosed_frontier.measurableSet.compl)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hT.ae_eval_zero x] with ω hω
    intro hω'
    exact hω'.1 (domainExitTime_mem_frontier_of_mem_closure hD (hω ▸ hx) hω'.2)
  calc
    exitExpectation Q D f x = exitExpectation Q D g x := exitExpectation_eq_indicator hQ hD hx
    _ = ∫ ω in {ω | domainExitTime D ω < ⊤},
        g (ω.1 ((domainExitTime D ω).untopD 0)) ∂Q x := rfl
    _ = ∫ y, g y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x := by
      rw [hKernel, integral_map
        (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0)).aemeasurable
        hg.aestronglyMeasurable]
    _ = ∫ y, f y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x := by
      apply integral_congr_ae
      filter_upwards [hcarry] with y hy
      exact Set.indicator_of_mem hy f

/-- The exit expectation of a function bounded by `C` is bounded by `C`. -/
theorem abs_exitExpectation_le (hQ : IsBrownianFamily Q) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (hgC : ∀ y, |g y| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    |exitExpectation Q D g x| ≤ C := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let dirichletProbabilityMeasure : IsProbabilityMeasure (Q x) :=
    hT.isMarkovKernel.isProbabilityMeasure x
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hgC 0)
  have h := norm_setIntegral_le_of_norm_le_const (μ := Q x)
    (s := {ω | domainExitTime D ω < ⊤}) (measure_lt_top _ _)
    (fun ω _ ↦ show ‖g (ω.1 ((domainExitTime D ω).untopD 0))‖ ≤ C from hgC _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right hC0 measureReal_le_one)

/-- The nonnegative extended-real integral associated with an exit expectation. -/
private noncomputable def exitLintegral (Q : Kernel (EuclideanSpace ℝ (Fin d))
    (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (D : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | domainExitTime D ω < ⊤}.indicator
    (fun ω ↦ g (ω.1 ((domainExitTime D ω).untopD 0))) ω ∂Q x

/-- The nonnegative exit integral is measurable in its starting point. -/
private lemma measurable_exitLintegral (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (exitLintegral Q D g) := by
  have hζ := measurable_domainExitTime hD
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω < ⊤} :=
    measurableSet_lt hζ measurable_const
  exact ((hg.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
    (hζ.untopD 0))).indicator hS).lintegral_kernel

/-- For a nonnegative bounded measurable function, the nonnegative exit integral is `ENNReal.ofReal`
of the ordinary exit expectation. -/
private lemma exitLintegral_ofReal (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ} (hgC : ∀ y, g y ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    exitLintegral Q D (fun y ↦ ENNReal.ofReal (g y)) x = ENNReal.ofReal (exitExpectation Q D g x) := by
  have hζ := measurable_domainExitTime hD
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω < ⊤} :=
    measurableSet_lt hζ measurable_const
  have hV : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((domainExitTime D ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0)
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let dirichletProbabilityMeasure : IsProbabilityMeasure (Q x) :=
    hT.isMarkovKernel.isProbabilityMeasure x
  let dirichletFiniteMeasure : IsFiniteMeasure
      ((Q x).restrict {ω | domainExitTime D ω < ⊤}) := ⟨by simp⟩
  have hi : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      g (ω.1 ((domainExitTime D ω).untopD 0))) ((Q x).restrict {ω | domainExitTime D ω < ⊤}) := by
    apply Integrable.of_bound (hg.comp hV).aestronglyMeasurable (max C 0)
    apply ae_of_all
    intro ω
    change |g (ω.1 ((domainExitTime D ω).untopD 0))| ≤ max C 0
    rw [abs_of_nonneg (hg0 _)]
    exact (hgC _).trans (le_max_left _ _)
  rw [exitLintegral, lintegral_indicator hS]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ hg0 _)).symm

/-- If a closed ball around the starting point is contained in `D`, exit from its interior occurs
before exit from `D`, provided the former exit time is finite. -/
private lemma domainExitTime_ball_lt_of_closedBall_subset (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (hω0 : ω.1 0 = x) (hfin : domainExitTime (Metric.ball x r) ω < ⊤) :
    (((domainExitTime (Metric.ball x r) ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) <
      domainExitTime D ω := by
  have hstart : ω.1 0 ∈ Metric.ball x r := by rw [hω0]; exact Metric.mem_ball_self hr
  have hstartD : ω.1 0 ∈ D := hball (Metric.ball_subset_closedBall hstart)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
  have hτ : domainExitTime (Metric.ball x r) ω = (t : WithTop ℝ≥0) := ht.symm
  rw [hτ, WithTop.untopD_coe]
  apply (lt_domainExitTime_iff hD hstartD t).2
  intro s hs
  by_cases hst : s = t
  · subst s
    apply hball
    apply Metric.sphere_subset_closedBall
    apply Metric.frontier_ball_subset_sphere
    have hfr := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hfin
    simpa only [hτ, WithTop.untopD_coe] using hfr
  · have hslt : s < t := lt_of_le_of_ne hs hst
    by_cases hs0 : s = 0
    · subst s
      exact hball (Metric.ball_subset_closedBall hstart)
    · apply hball
      apply Metric.ball_subset_closedBall
      apply domainExitTime_mem_of_lt ω (pos_iff_ne_zero.2 hs0)
      rw [hτ]
      exact WithTop.coe_lt_coe.2 hslt

/-- Terminality of the exit time makes its stopped integrand invariant under a shift occurring
strictly before the exit. -/
private lemma exitLintegral_integrand_shift (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {t : ℝ≥0}
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (hlt : (t : WithTop ℝ≥0) < domainExitTime D ω) :
    {ω | domainExitTime D ω < ⊤}.indicator
        (fun ω ↦ g (ω.1 ((domainExitTime D ω).untopD 0))) (ω.shift t) =
      {ω | domainExitTime D ω < ⊤}.indicator
        (fun ω ↦ g (ω.1 ((domainExitTime D ω).untopD 0))) ω := by
  have h1 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift t ω hlt
  by_cases hfin : domainExitTime D (ω.shift t) = ⊤
  · have h2 : domainExitTime D ω = ⊤ := by rw [h1, hfin, WithTop.add_top]
    have h3nm : ω.shift t ∉ {ω | domainExitTime D ω < ⊤} := by
      change ¬domainExitTime D (ω.shift t) < ⊤
      rw [hfin]
      exact lt_irrefl _
    have h4nm : ω ∉ {ω | domainExitTime D ω < ⊤} := by
      change ¬domainExitTime D ω < ⊤
      rw [h2]
      exact lt_irrefl _
    rw [Set.indicator_of_notMem h3nm, Set.indicator_of_notMem h4nm]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin
    have h2 : domainExitTime D ω = ((t + r : ℝ≥0) : WithTop ℝ≥0) := by
      rw [h1, ← hr, WithTop.coe_add]
    have h3 : domainExitTime D (ω.shift t) < ⊤ := lt_top_iff_ne_top.2 hfin
    have h4 : domainExitTime D ω < ⊤ := by rw [h2]; exact WithTop.coe_lt_top _
    have h3' : ω.shift t ∈ {ω | domainExitTime D ω < ⊤} := h3
    have h4' : ω ∈ {ω | domainExitTime D ω < ⊤} := h4
    rw [Set.indicator_of_mem h3', Set.indicator_of_mem h4']
    congr 2
    change ω.1 ((domainExitTime D (ω.shift t)).untopD 0 + t) =
      ω.1 ((domainExitTime D ω).untopD 0)
    rw [h2, ← hr, WithTop.untopD_coe, WithTop.untopD_coe, add_comm]

/-- The strong-Markov identity for the nonnegative exit integral, stopped at the exit from a ball
whose closure lies in the domain. -/
private lemma exitLintegral_eq_lintegral_exit_ball [NeZero d] (hQ : IsBrownianFamily Q)
    (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    exitLintegral Q D g x = ∫⁻ ω, exitLintegral Q D g
      (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  let F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | τ ω < ⊤}
  let ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    {ω | domainExitTime D ω < ⊤}.indicator fun ω ↦ g (ω.1 ((domainExitTime D ω).untopD 0))
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  have hFm : MeasurableSet F := measurableSet_lt hτ.measurable' measurable_const
  have hFtop : MeasurableSet[hτ.ambientSpace] {ω | τ ω = ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤)
  have hF : MeasurableSet[hτ.ambientSpace] F := by
    have heq : F = {ω | τ ω = ⊤}ᶜ := by ext ω; simp [F, lt_top_iff_ne_top]
    rw [heq]
    exact hFtop.compl
  have hFt : ∀ ω ∈ F, τ ω ≠ ⊤ := fun ω hω ↦ ne_of_lt hω
  have hξ : Measurable ξ := (hg.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
    ((measurable_domainExitTime hD).untopD 0))).indicator
      (measurableSet_lt (measurable_domainExitTime hD) measurable_const)
  have hsm := hT.setLIntegral_shift x hτ hF hFt hξ
  have hfin : ∀ᵐ ω ∂Q x, ω ∈ F := ae_domainExitTime_ball_lt_top hQ x hr
  have hrestrict : (Q x).restrict F = Q x := Measure.restrict_eq_self_of_ae_mem hfin
  change ∫⁻ ω, ξ ω ∂Q x = ∫⁻ ω, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x
  calc
    (∫⁻ ω, ξ ω ∂Q x) = ∫⁻ ω in F, ξ ω ∂Q x := by rw [hrestrict]
    _ = ∫⁻ ω in F, ξ (ω.shift ((τ ω).untopD 0)) ∂Q x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (hT.ae_eval_zero x), ae_restrict_mem hFm] with ω hω0 hωF
      have hlt := domainExitTime_ball_lt_of_closedBall_subset hD hr hball hω0 hωF
      change (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω at hlt
      exact (exitLintegral_integrand_shift (D := D) (g := g) hD
        (t := (τ ω).untopD 0) (ω := ω) hlt).symm
    _ = ∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x := hsm
    _ = ∫⁻ ω, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x := by rw [hrestrict]

/-- The exit expectation of a nonnegative bounded measurable function is measurable and
nonnegative. -/
private lemma measurable_exitExpectation_of_nonneg (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ} (hgC : ∀ y, g y ≤ C) :
    Measurable (exitExpectation Q D g) ∧ ∀ x, 0 ≤ exitExpectation Q D g x := by
  have hu0 (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ exitExpectation Q D g x := by
    exact integral_nonneg (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ hg0 _)
  have huof : Measurable fun x ↦ ENNReal.ofReal (exitExpectation Q D g x) := by
    rw [← funext fun x ↦ exitLintegral_ofReal hQ hD hg hg0 hgC x]
    exact measurable_exitLintegral hD hg.ennreal_ofReal
  refine ⟨?_, hu0⟩
  convert huof.ennreal_toReal using 1
  ext x
  exact (ENNReal.toReal_ofReal (hu0 x)).symm

/-- The strong-Markov identity for the ordinary exit expectation of a nonnegative bounded
measurable function. -/
private lemma exitExpectation_eq_integral_exit_ball_of_nonneg [NeZero d]
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hgC : ∀ y, g y ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    exitExpectation Q D g x = ∫ ω, exitExpectation Q D g
      (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ := exitExpectation Q D g
  obtain ⟨hu, hu0⟩ := measurable_exitExpectation_of_nonneg hQ hD hg hg0 hgC
  have huC (y : EuclideanSpace ℝ (Fin d)) : u y ≤ C := by
    have h := abs_exitExpectation_le (D := D) hQ (fun y ↦ (abs_of_nonneg (hg0 y)).trans_le (hgC y)) y
    rwa [abs_of_nonneg (hu0 y)] at h
  have hτ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
      ((measurable_domainExitTime Metric.isOpen_ball).untopD 0)
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let dirichletProbabilityMeasure : IsProbabilityMeasure (Q x) :=
    hT.isMarkovKernel.isProbabilityMeasure x
  have hi : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0))) (Q x) := by
    apply Integrable.of_bound (hu.comp hτ).aestronglyMeasurable (max C 0)
    apply ae_of_all
    intro ω
    change |u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0))| ≤ max C 0
    rw [abs_of_nonneg (hu0 _)]
    exact (huC _).trans (le_max_left _ _)
  have hstrong := exitLintegral_eq_lintegral_exit_ball hQ hD hg.ennreal_ofReal x hr hball
  rw [exitLintegral_ofReal hQ hD hg hg0 hgC x] at hstrong
  have hpoint (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      exitLintegral Q D (fun y ↦ ENNReal.ofReal (g y))
          (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) =
        ENNReal.ofReal (u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0))) :=
    exitLintegral_ofReal hQ hD hg hg0 hgC _
  simp_rw [hpoint] at hstrong
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ hu0 _)] at hstrong
  have hint0 : 0 ≤ ∫ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x :=
    integral_nonneg (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ hu0 _)
  exact (ENNReal.ofReal_eq_ofReal_iff (hu0 x) hint0).1 hstrong

/-- The spherical mean-value identity for the exit expectation of nonnegative bounded measurable
boundary data. -/
private lemma integral_sphereUniform_exitExpectation_of_nonneg [NeZero d]
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hgC : ∀ y, g y ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    ∫ y, exitExpectation Q D g y ∂sphereUniform x r = exitExpectation Q D g x := by
  obtain ⟨hu, -⟩ := measurable_exitExpectation_of_nonneg hQ hD hg hg0 hgC
  rw [← integral_exit_ball_eq_integral_sphereUniform hQ x hr hu.aestronglyMeasurable]
  exact (exitExpectation_eq_integral_exit_ball_of_nonneg hQ hD hg hg0 hgC x hr hball).symm

/-- The exit expectation has the mean-value property for every bounded measurable function. -/
private lemma hasMeanValueProperty_exitExpectation [NeZero d] (hQ : IsBrownianFamily Q)
    (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    {C : ℝ} (hgC : ∀ y, |g y| ≤ C) : HasMeanValueProperty (exitExpectation Q D g) D := by
  let gp : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (g y) 0
  let gn : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (-g y) 0
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hgC 0)
  have hgp : Measurable gp := hg.max measurable_const
  have hgn : Measurable gn := hg.neg.max measurable_const
  have hgp0 (y) : 0 ≤ gp y := le_max_right _ _
  have hgn0 (y) : 0 ≤ gn y := le_max_right _ _
  have hgpC (y) : gp y ≤ C := max_le ((le_abs_self _).trans (hgC y)) hC0
  have hgnC (y) : gn y ≤ C := max_le ((neg_le_abs _).trans (hgC y)) hC0
  have hdecomp (y) : g y = gp y - gn y := by
    by_cases hy : 0 ≤ g y
    · simp [gp, gn, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    · have hy' : g y ≤ 0 := le_of_not_ge hy
      simp [gp, gn, max_eq_right hy', max_eq_left (neg_nonneg.mpr hy')]
  have hζ := measurable_domainExitTime hD
  have hV : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((domainExitTime D ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0)
  have hu_decomp (x : EuclideanSpace ℝ (Fin d)) :
      exitExpectation Q D g x = exitExpectation Q D gp x - exitExpectation Q D gn x := by
    have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    let dirichletProbabilityMeasure : IsProbabilityMeasure (Q x) :=
      hT.isMarkovKernel.isProbabilityMeasure x
    let dirichletFiniteMeasure : IsFiniteMeasure
        ((Q x).restrict {ω | domainExitTime D ω < ⊤}) := ⟨by simp⟩
    have hip : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        gp (ω.1 ((domainExitTime D ω).untopD 0)))
        ((Q x).restrict {ω | domainExitTime D ω < ⊤}) := by
      apply Integrable.of_bound (hgp.comp hV).aestronglyMeasurable C
      apply ae_of_all
      intro ω
      change |gp (ω.1 ((domainExitTime D ω).untopD 0))| ≤ C
      rw [abs_of_nonneg (hgp0 _)]
      exact hgpC _
    have hin : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        gn (ω.1 ((domainExitTime D ω).untopD 0)))
        ((Q x).restrict {ω | domainExitTime D ω < ⊤}) := by
      apply Integrable.of_bound (hgn.comp hV).aestronglyMeasurable C
      apply ae_of_all
      intro ω
      change |gn (ω.1 ((domainExitTime D ω).untopD 0))| ≤ C
      rw [abs_of_nonneg (hgn0 _)]
      exact hgnC _
    unfold exitExpectation
    simp_rw [hdecomp]
    exact integral_sub hip hin
  have hup := measurable_exitExpectation_of_nonneg hQ hD hgp hgp0 hgpC
  have hun := measurable_exitExpectation_of_nonneg hQ hD hgn hgn0 hgnC
  have hu : Measurable (exitExpectation Q D g) := by
    rw [funext hu_decomp]
    exact hup.1.sub hun.1
  refine ⟨hu.comp measurable_subtype_coe, ?_, ?_⟩
  · intro x _
    exact ⟨C, Filter.Eventually.of_forall fun y ↦ abs_exitExpectation_le hQ hgC y⟩
  · intro x r hr hball
    let dirichletSphereProbability : IsProbabilityMeasure (sphereUniform x r) :=
      isProbabilityMeasure_sphereUniform x r
    have hip : Integrable (exitExpectation Q D gp) (sphereUniform x r) := by
      apply Integrable.of_bound hup.1.aestronglyMeasurable C
      apply ae_of_all
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (hup.2 y)]
      have h := abs_exitExpectation_le (D := D) hQ
        (fun y ↦ (abs_of_nonneg (hgp0 y)).trans_le (hgpC y)) y
      rwa [abs_of_nonneg (hup.2 y)] at h
    have hin : Integrable (exitExpectation Q D gn) (sphereUniform x r) := by
      apply Integrable.of_bound hun.1.aestronglyMeasurable C
      apply ae_of_all
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (hun.2 y)]
      have h := abs_exitExpectation_le (D := D) hQ
        (fun y ↦ (abs_of_nonneg (hgn0 y)).trans_le (hgnC y)) y
      rwa [abs_of_nonneg (hun.2 y)] at h
    rw [funext hu_decomp]
    rw [integral_sub hip hin,
      integral_sphereUniform_exitExpectation_of_nonneg hQ hD hgp hgp0 hgpC x hr hball,
      integral_sphereUniform_exitExpectation_of_nonneg hQ hD hgn hgn0 hgnC x hr hball]

/-- Without boundary regularity, the exit expectation of bounded measurable data is harmonic on
an open subset of a positive-dimensional Euclidean space. -/
theorem harmonicOnNhd_exitExpectation [NeZero d] (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ y, |g y| ≤ C) :
    InnerProductSpace.HarmonicOnNhd (exitExpectation Q D g) D :=
  (harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hD _).1.2
    (hasMeanValueProperty_exitExpectation hQ hD hg hgC)

/-- At a regular boundary point, the exit expectation equals the prescribed boundary value. -/
private lemma exitExpectation_eq_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q)
    {a : EuclideanSpace ℝ (Fin d)} (ha : IsRegularBoundaryPoint Q D a)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} : exitExpectation Q D f a = f a := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let dirichletProbabilityMeasure : IsProbabilityMeasure (Q a) :=
    hT.isMarkovKernel.isProbabilityMeasure a
  have hmem : ∀ᵐ ω ∂Q a, domainExitTime D ω < ⊤ := by
    filter_upwards [ha.2] with ω hω
    rw [hω]
    exact WithTop.coe_lt_top _
  have hrestrict : (Q a).restrict {ω | domainExitTime D ω < ⊤} = Q a :=
    Measure.restrict_eq_self_of_ae_mem hmem
  unfold exitExpectation
  rw [hrestrict]
  apply integral_eq_const
  filter_upwards [ha.2, hT.ae_eval_zero a] with ω hζ hω0
  simp [hζ, hω0]

/-- Regularity of every boundary point gives continuity of the exit expectation on the closure. -/
private lemma continuousOn_exitExpectation (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hreg : HasRegularBoundary Q D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (frontier D)) (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C)
    (hharm : InnerProductSpace.HarmonicOnNhd (exitExpectation Q D f) D) :
    ContinuousOn (exitExpectation Q D f) (closure D) := by
  intro a ha
  by_cases haD : a ∈ D
  · exact (hharm a haD).1.continuousAt.continuousWithinAt
  · have hafr : a ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨ha, haD⟩
    have hval := exitExpectation_eq_of_isRegularBoundaryPoint hQ (hreg a hafr) (f := f)
    have hlim := tendsto_exitExpectation_of_isRegularBoundaryPoint hQ hD (hreg a hafr) hf hfb
    rwa [← hval] at hlim

/-- [kallenberg2021], Theorem 34.5 (i): the exit expectation solves the Dirichlet problem and agrees
with the hitting-kernel integral on the closure. -/
theorem isDirichletSolution_exitExpectation (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hreg : HasRegularBoundary Q D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (frontier D)) (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C) :
    IsDirichletSolution D f (exitExpectation Q D f) ∧
      ∀ x ∈ closure D, exitExpectation Q D f x =
        ∫ y, f y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x := by
  by_cases hd : d = 0
  · subst d
    have hfront : frontier D = ∅ := (isClopen_discrete D).frontier_eq
    have heq : exitExpectation Q D f = fun _ ↦ exitExpectation Q D f 0 := by
      funext x
      congr 1
      exact Subsingleton.elim _ _
    refine ⟨?_, fun x hx ↦ exitExpectation_eq_integral_hittingKernel hQ hD hf hx⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]
      exact InnerProductSpace.harmonicOnNhd_const _
    · rw [heq]
      exact continuousOn_const
    · intro x hx
      rw [hfront] at hx
      exact hx.elim
  · let dirichletNeZero : NeZero d := ⟨hd⟩
    obtain ⟨C, hC⟩ := hfb
    let g : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator f
    have hg : Measurable g := by
      classical
      have h := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (frontier D)ᶜ))
        isClosed_frontier.measurableSet
      have he : (frontier D).piecewise f (fun _ ↦ 0) = g := Set.piecewise_eq_indicator
      rwa [he] at h
    have hgC : ∀ y, |g y| ≤ max C 0 := by
      intro y
      by_cases hy : y ∈ frontier D
      · simpa only [g, Set.indicator_of_mem hy] using (hC y hy).trans (le_max_left _ _)
      · simp [g, Set.indicator_of_notMem hy]
    have hu_eq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure D) :
        exitExpectation Q D f x = exitExpectation Q D g x := exitExpectation_eq_indicator hQ hD hx
    have hgharm := harmonicOnNhd_exitExpectation hQ hD hg hgC
    have hharm : InnerProductSpace.HarmonicOnNhd (exitExpectation Q D f) D := by
      intro x hx
      apply (InnerProductSpace.harmonicAt_congr_nhds (f₁ := exitExpectation Q D g)
        (f₂ := exitExpectation Q D f) ?_).1 (hgharm x hx)
      filter_upwards [hD.mem_nhds hx] with y hy
      exact (hu_eq y (subset_closure hy)).symm
    refine ⟨?_, fun x hx ↦ exitExpectation_eq_integral_hittingKernel hQ hD hf hx⟩
    exact ⟨hharm, continuousOn_exitExpectation hQ hD hreg hf ⟨C, hC⟩ hharm,
      fun x hx ↦ exitExpectation_eq_of_isRegularBoundaryPoint hQ (hreg x hx)⟩

end Kallenberg.Internal.PotentialTheory
