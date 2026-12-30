/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialRadialMollifier
public import Kallenberg.Internal.PotentialTheory.PotentialBallMean
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UniformSphereExit

/-! # Auxiliary results: Harmonic functions and the mean-value property

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SphereMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Convolution BigOperators

namespace Kallenberg.Internal.PotentialTheory

/-! ### Measurability and boundedness from the mean-value property -/

/-- A function which is locally bounded on `D` is bounded on every compact subset of `D`. -/
private lemma exists_abs_le_of_isCompact_subset_of_locallyBounded {E : Type*} [MetricSpace E]
    {u : E → ℝ} {D K : Set E} (hK : IsCompact K) (hKD : K ⊆ D)
    (hB : ∀ x ∈ D, ∃ C, ∀ᶠ y in 𝓝 x, |u y| ≤ C) :
    ∃ C, ∀ y ∈ K, |u y| ≤ C := by
  classical
  have hloc : ∀ x : K, ∃ C : ℝ, ∀ᶠ y in 𝓝 (x : E), |u y| ≤ C :=
    fun x ↦ hB x (hKD x.2)
  choose C hC using hloc
  have hball : ∀ x : K, ∃ ε : ℝ, 0 < ε ∧ ∀ y : E, dist y (x : E) < ε → |u y| ≤ C x := by
    intro x
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hC x)
    exact ⟨ε, hε, h⟩
  choose ε hεpos hεbd using hball
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : E) (ε x) := by
    intro y hy
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hεpos ⟨y, hy⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : E) (ε x))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨∑ x ∈ t, max 0 (C x), ?_⟩
  intro y hy
  have hycover : y ∈ ⋃ x ∈ (t : Finset K), Metric.ball (x : E) (ε x) := by
    simpa only [Finset.set_biUnion_coe, Finset.mem_coe] using ht hy
  rw [Set.mem_iUnion₂] at hycover
  obtain ⟨x, hxt, hxy⟩ := hycover
  have h1 : |u y| ≤ C x := hεbd x y hxy
  have h2 : C x ≤ max 0 (C x) := le_max_right _ _
  have h3 : max 0 (C x) ≤ ∑ z ∈ t, max 0 (C z) := by
    refine Finset.single_le_sum (f := fun z : K ↦ max 0 (C z)) (fun z _ ↦ le_max_left _ _) hxt
  exact h1.trans (h2.trans h3)

/-- A function with the mean-value property on an open set is infinitely differentiable there. -/
private lemma hasMeanValueProperty_contDiffOn {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasMeanValueProperty u D) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u D := by
  classical
  intro x0 hx0
  rw [contDiffWithinAt_iff_contDiffAt (hD.mem_nhds hx0)]
  obtain ⟨ε, hε, hballsub⟩ := Metric.isOpen_iff.1 hD x0 hx0
  let h : ℝ := ε / 4
  have hh : 0 < h := by positivity
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x0 (2 * h)
  have hKsubD : K ⊆ D := by
    intro y hy
    apply hballsub
    rw [Metric.mem_ball]
    have hy' : dist y x0 ≤ 2 * h := Metric.mem_closedBall.1 hy
    have hlt : 2 * h < ε := by dsimp [h]; linarith
    linarith
  have hKcompact : IsCompact K := isCompact_closedBall x0 (2 * h)
  obtain ⟨C0, hC0⟩ := exists_abs_le_of_isCompact_subset_of_locallyBounded hKcompact hKsubD
    hu.exists_bound
  have hx0K : x0 ∈ K := Metric.mem_closedBall_self (by positivity)
  have hC0nonneg : 0 ≤ C0 := (abs_nonneg (u x0)).trans (hC0 x0 hx0K)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator u
  have hg_meas : Measurable g :=
    measurable_indicator_of_subset_of_measurable_domRestrict hD.measurableSet
      hKcompact.isClosed.measurableSet hKsubD hu.measurable
  have hg_bdd : ∀ y, |g y| ≤ C0 := by
    intro y
    by_cases hy : y ∈ K
    · simp only [g, Set.indicator_of_mem hy]
      exact hC0 y hy
    · simp only [g, Set.indicator_of_notMem hy, abs_zero]
      exact hC0nonneg
  have hreg : ∀ x' ∈ Metric.ball x0 h,
      u x' = ∫ y : EuclideanSpace ℝ (Fin d),
        g (x' + y) * radialMollifier (E := EuclideanSpace ℝ (Fin d)) h y ∂volume := by
    intro x' hx'
    have hx'h : dist x' x0 < h := Metric.mem_ball.1 hx'
    have hx'K : x' ∈ K := by
      rw [Metric.mem_closedBall]
      linarith
    have hg_at : g x' = u x' := by
      simp [g, Set.indicator_of_mem hx'K]
    have hsphere_sub : ∀ r : ℝ, 0 < r → r < h →
        Metric.sphere x' r ⊆ K := by
      intro r _ hrh y hy
      rw [Metric.mem_sphere] at hy
      rw [Metric.mem_closedBall]
      have htri : dist y x0 ≤ dist y x' + dist x' x0 := dist_triangle y x' x0
      have : dist y x' + dist x' x0 < h + h := by
        linarith
      linarith
    have hballD : Metric.closedBall x' h ⊆ D := by
      intro y hy
      apply hKsubD
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_closedBall]
      have htri : dist y x0 ≤ dist y x' + dist x' x0 := dist_triangle y x' x0
      linarith
    have hmean : ∀ r : ℝ, 0 < r → r < h →
        ∫ y, g y ∂sphereUniform x' r = g x' := by
      intro r hr hrh
      have hballr : Metric.closedBall x' r ⊆ D :=
        (Metric.closedBall_subset_closedBall hrh.le).trans hballD
      have huint := hu.integral_eq x' r hr hballr
      rw [hg_at, ← huint]
      have hae_sphere : ∀ᵐ y ∂sphereUniform x' r, y ∈ Metric.sphere x' r := by
        have hmem : (Metric.sphere x' r) ∈ ae (sphereUniform x' r) := by
          simpa using (compl_mem_ae_iff (μ := sphereUniform x' r)
            (s := (Metric.sphere x' r)ᶜ)).2 (sphereUniform_apply_compl_sphere x' hr)
        exact hmem
      apply integral_congr_ae
      filter_upwards [hae_sphere] with y hy
      change K.indicator u y = u y
      rw [Set.indicator_of_mem (hsphere_sub r hr hrh hy)]
    have hrad := integral_mul_radialMollifier_eq_of_forall_sphereUniform x' hh hg_meas hg_bdd hmean
    calc
      u x' = g x' := hg_at.symm
      _ = ∫ y, g (x' + y) * radialMollifier (E := EuclideanSpace ℝ (Fin d)) h y ∂volume := hrad.symm
  have hg_locint : LocallyIntegrable g (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [locallyIntegrable_iff]
    intro k hk
    refine IntegrableOn.of_bound hk.measure_lt_top
      (hg_meas.aestronglyMeasurable.restrict) C0 ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact hg_bdd y
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hconv_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (g ⋆[L, volume] radialMollifier (E := EuclideanSpace ℝ (Fin d)) h) :=
    (hasCompactSupport_radialMollifier hh).contDiff_convolution_right L hg_locint
      (contDiff_radialMollifier h)
  have heq_conv : ∀ x' ∈ Metric.ball x0 h,
      u x' = (g ⋆[L, volume] radialMollifier (E := EuclideanSpace ℝ (Fin d)) h) x' := by
    intro x' hx'
    rw [convolution_def]
    simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_add_left_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun t : EuclideanSpace ℝ (Fin d) ↦
        g t * radialMollifier (E := EuclideanSpace ℝ (Fin d)) h (x' - t)) x']
    simp_rw [sub_add_cancel_left, radialMollifier_neg]
    exact hreg x' hx'
  have huh_eventually : u =ᶠ[𝓝 x0]
      (g ⋆[L, volume] radialMollifier (E := EuclideanSpace ℝ (Fin d)) h) := by
    filter_upwards [Metric.ball_mem_nhds x0 hh] with x' hx'
    exact heq_conv x' hx'
  exact hconv_smooth.contDiffAt.congr_of_eventuallyEq huh_eventually

/-! ### Harmonic functions have the mean-value property -/

/-- A function harmonic in a neighborhood of `D` has the mean-value property on `D`. -/
private lemma harmonicOnNhd_hasMeanValueProperty {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u D) :
    HasMeanValueProperty u D := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp hu.continuousOn).measurable
  · intro x hx
    have hcont : ContinuousAt u x := (hu x hx).1.continuousAt
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
    refine ⟨|u x| + 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hdiff : |u y - u x| < 1 := by
      have h := hδball hy
      simpa [Real.dist_eq] using h
    calc |u y| = |(u y - u x) + u x| := by ring_nf
      _ ≤ |u y - u x| + |u x| := abs_add_le _ _
      _ ≤ 1 + |u x| := by linarith
      _ = |u x| + 1 := by ring
  · intro x r hr hball
    obtain ⟨Q, hQ⟩ := Kallenberg.Internal.LocalTime.exists_isBrownianFamily d
    have hΔzero := laplacian_eq_zero_of_harmonicOnNhd hu
    have hDyn := integral_exit_ball_eq_add_laplacian hQ hD x hr hball hu.contDiffOn
    let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
      domainExitTime (Metric.ball x r)
    have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have hinner_zero : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
        ω.1 0 = x →
        ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
            Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal = 0 := by
      intro ω hω0
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      have hsD : ω.1 s ∈ D :=
        hball (mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs))
      exact hΔzero _ hsD
    have houter_zero :
        ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω},
            Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hT.ae_eval_zero x] with ω hω0
      exact hinner_zero ω hω0
    have hExitU :
        ∫ ω, u (ω.1 ((τ ω).untopD 0)) ∂Q x = u x := by
      rw [hDyn, houter_zero]
      ring
    rw [← integral_exit_ball_eq_integral_sphereUniform_of_continuousOn hQ x hr
      (hu.contDiffOn.continuousOn.mono (Metric.sphere_subset_closedBall.trans hball))]
    exact hExitU

/-! ### Exit-time geometry and the Laplacian integral for mean-value functions -/

/-- For a function with the mean-value property, the integral at the exit from a ball equals its
value at the center. -/
private lemma integral_exit_ball_eq_of_hasMeanValueProperty {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hMVP : HasMeanValueProperty u D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    ∫ ω, u (ω.1 ((domainExitTime (Metric.ball x r) ω).untopD 0)) ∂Q x = u x := by
  rw [integral_exit_ball_eq_integral_sphereUniform_of_continuousOn hQ x hr
    ((hasMeanValueProperty_contDiffOn hD hMVP).continuousOn.mono
      (Metric.sphere_subset_closedBall.trans hball))]
  exact hMVP.integral_eq x r hr hball

/-- The Laplacian integral appearing in Dynkin's formula vanishes for a function with the
mean-value property. -/
private lemma hasMeanValueProperty_exit_ball_laplacian_integral_eq_zero {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hMVP : HasMeanValueProperty u D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    ∫ ω, ∫ s in
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
          Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
  have hInf := hasMeanValueProperty_contDiffOn hD hMVP
  have hle2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 le_top
  have hu2 : ContDiffOn ℝ 2 u D := hInf.of_le hle2
  have hDyn := integral_exit_ball_eq_add_laplacian hQ hD x hr hball hu2
  have hExit := integral_exit_ball_eq_of_hasMeanValueProperty hQ hD hMVP x hr hball
  rw [hExit] at hDyn
  linarith

/-- If a function is nonnegative on the closed ball, its time integral along the Brownian path
until exit is almost surely nonnegative. -/
private lemma exit_ball_setIntegral_nonneg_ae {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ z ∈ Metric.closedBall x r, 0 ≤ f z) :
    ∀ᵐ ω ∂Q x, 0 ≤ ∫ s in
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
        f (ω.1 s) ∂lebesgueNNReal := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  filter_upwards [hT.ae_eval_zero x] with ω hω0
  apply setIntegral_nonneg (Kallenberg.Internal.Feller.measurableSet_coe_lt _)
  intro s hs
  exact hf _ (mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs))

/-- If a continuous function is bounded below by a positive constant on the closed ball, its time
integral along the Brownian path until exit is almost surely positive. -/
private lemma exit_ball_setIntegral_pos_ae {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfcont : ContinuousOn f D) {c : ℝ} (hc : 0 < c)
    (hfge : ∀ z ∈ Metric.closedBall x r, c ≤ f z) :
    ∀ᵐ ω ∂Q x, 0 < ∫ s in
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
        f (ω.1 s) ∂lebesgueNNReal := by
  classical
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    domainExitTime (Metric.ball x r)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x r
  have hKcompact : IsCompact K := isCompact_closedBall x r
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn (hfcont.mono hball)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator f
  have hw_meas : Measurable w :=
    measurable_indicator_of_subset_of_measurable_domRestrict hD.measurableSet
      hKcompact.isClosed.measurableSet hball
      (continuousOn_iff_continuous_domRestrict.mp hfcont).measurable
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hτfin : ∀ᵐ ω ∂Q x, τ ω < ⊤ := ae_domainExitTime_ball_lt_top hQ x hr
  filter_upwards [hT.ae_eval_zero x, hτfin] with ω hω0 hfin
  have hstart : ω.1 0 ∈ Metric.ball x r := by
    rw [hω0]
    exact Metric.mem_ball_self hr
  have hτpos : 0 < τ ω := domainExitTime_pos_of_mem Metric.isOpen_ball hstart
  have hSmeas : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} :=
    Kallenberg.Internal.Feller.measurableSet_coe_lt (τ ω)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
  have hfin_set : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} < ⊤ := by
    have hsub : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} ⊆ Set.Iic m := by
      intro s hs
      have hs' : (s : WithTop ℝ≥0) < (m : WithTop ℝ≥0) := by simpa [hm] using hs
      exact Set.mem_Iic.2 (WithTop.coe_le_coe.1 hs'.le)
    exact (measure_mono hsub).trans_lt (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top m)
  have hInt_w : IntegrableOn (fun s : ℝ≥0 ↦ w (ω.1 s))
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} lebesgueNNReal := by
    refine IntegrableOn.of_bound hfin_set
      (hw_meas.comp ω.2.measurable).aestronglyMeasurable.restrict C ?_
    filter_upwards [ae_restrict_mem hSmeas] with s hs
    rw [Real.norm_eq_abs]
    have hsK : ω.1 s ∈ K := mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)
    change |K.indicator f (ω.1 s)| ≤ C
    rw [Set.indicator_of_mem hsK]
    exact hC _ hsK
  have hInt_f : IntegrableOn (fun s : ℝ≥0 ↦ f (ω.1 s))
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} lebesgueNNReal := by
    refine hInt_w.congr ?_
    filter_upwards [ae_restrict_mem hSmeas] with s hs
    have hsK : ω.1 s ∈ K := mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)
    change K.indicator f (ω.1 s) = f (ω.1 s)
    exact Set.indicator_of_mem hsK _
  have hInt_c : IntegrableOn (fun _ : ℝ≥0 ↦ c)
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} lebesgueNNReal :=
    integrableOn_const hfin_set.ne (by simp)
  have hmono := setIntegral_mono_on hInt_c hInt_f hSmeas
    (fun s hs ↦ hfge (ω.1 s) (mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (le_of_lt hs)))
  rw [setIntegral_const] at hmono
  simp only [smul_eq_mul] at hmono
  rw [lebesgueNNReal_real_coe_lt_of_ne_top (ne_of_lt hfin)] at hmono
  have hmpos : 0 < m := by
    have hposm : (0 : WithTop ℝ≥0) < (m : WithTop ℝ≥0) := by
      rw [hm]
      exact hτpos
    exact WithTop.coe_pos.1 hposm
  have hnnpos : 0 < ((τ ω).untopD 0 : ℝ≥0) := by
    rw [← hm, WithTop.untopD_coe]
    exact hmpos
  have hrealpos : 0 < (((τ ω).untopD 0 : ℝ≥0) : ℝ) := by exact_mod_cast hnnpos
  exact lt_of_lt_of_le (mul_pos hrealpos hc) hmono

/-- A strictly positive lower bound for a continuous time integral along Brownian paths
contradicts the vanishing of its expectation. -/
private lemma exit_ball_setIntegral_pos_contradicts_zero {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfcont : ContinuousOn f D) {c : ℝ} (hc : 0 < c)
    (hfge : ∀ z ∈ Metric.closedBall x r, c ≤ f z)
    (hF_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
        f (ω.1 s) ∂lebesgueNNReal) (Q x))
    (hF_zero : ∫ ω, ∫ s in
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
        f (ω.1 s) ∂lebesgueNNReal ∂Q x = 0) : False := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hpos := exit_ball_setIntegral_pos_ae hQ hD x hr hball hfcont hc hfge
  have hnonneg := exit_ball_setIntegral_nonneg_ae hQ x hr
    (fun z hz ↦ hc.le.trans (hfge z hz))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hF_int).1 hF_zero
  have hboth := hzero.and hpos
  rcases hboth.exists with ⟨ω, hωzero, hωpos⟩
  simp only [Pi.zero_apply] at hωzero
  linarith

/-- A local mean-value function has vanishing Laplacian at every point of the open set. This is the
`⇐` direction of the characterization of harmonic functions by the mean-value property. -/
private lemma laplacian_eq_zero_of_hasMeanValueProperty_at {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hMVP : HasMeanValueProperty u D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Laplacian.laplacian u x = 0 := by
  classical
  have hInf := hasMeanValueProperty_contDiffOn hD hMVP
  have hle2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 le_top
  have hu2 : ContDiffOn ℝ 2 u D := hInf.of_le hle2
  have hΔcontD : ContinuousOn (Laplacian.laplacian u) D :=
    continuousOn_laplacian_of_contDiffOn hD hu2
  have hΔcontAt : ContinuousAt (Laplacian.laplacian u) x :=
    hΔcontD.continuousAt (hD.mem_nhds hx)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let c : ℝ := -(Laplacian.laplacian u x / 2)
    have hc : 0 < c := by dsimp [c]; linarith
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hΔcontAt c hc
    obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.1 hD x hx
    let r : ℝ := min (ε / 2) (δ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
    have hball : Metric.closedBall x r ⊆ D := by
      intro z hz
      apply hεball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      have hle : r ≤ ε / 2 := min_le_left _ _
      linarith
    have hΔle : ∀ z ∈ Metric.closedBall x r, Laplacian.laplacian u z ≤ -c := by
      intro z hz
      have hdist : dist z x < δ := by
        have hzle : dist z x ≤ r := Metric.mem_closedBall.1 hz
        have hrle : r ≤ δ / 2 := min_le_right _ _
        linarith
      have hd := hδball hdist
      rw [Real.dist_eq] at hd
      have hlt : Laplacian.laplacian u z - Laplacian.laplacian u x < c := (abs_lt.1 hd).2
      dsimp [c] at hlt ⊢
      linarith
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -Laplacian.laplacian u z
    have hfcont : ContinuousOn f D := hΔcontD.neg
    have hfge : ∀ z ∈ Metric.closedBall x r, c ≤ f z := by
      intro z hz
      have := hΔle z hz
      dsimp [f]
      linarith
    have hGzero := hasMeanValueProperty_exit_ball_laplacian_integral_eq_zero
      hQ hD hMVP x hr hball
    have hGint := integrable_setIntegral_laplacian_exit_ball hQ hD x hr hball hu2
    have hFeq : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        -∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
            Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal) =
        fun ω ↦ ∫ s in
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
            f (ω.1 s) ∂lebesgueNNReal := by
      funext ω
      dsimp [f]
      exact (integral_neg _).symm
    have hFint : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
          f (ω.1 s) ∂lebesgueNNReal) (Q x) := by
      have hneg : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          -∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
            Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal) (Q x) := by
        simpa [Pi.neg_def] using hGint.neg
      exact hneg.congr (Filter.EventuallyEq.of_eq hFeq)
    have hFzero : ∫ ω, ∫ s in
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime (Metric.ball x r) ω},
          f (ω.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
      rw [← hFeq, integral_neg, hGzero, neg_zero]
    exact exit_ball_setIntegral_pos_contradicts_zero hQ hD x hr hball hfcont hc hfge hFint hFzero
  · let c : ℝ := Laplacian.laplacian u x / 2
    have hc : 0 < c := by dsimp [c]; linarith
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hΔcontAt c hc
    obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.1 hD x hx
    let r : ℝ := min (ε / 2) (δ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
    have hball : Metric.closedBall x r ⊆ D := by
      intro z hz
      apply hεball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      have hle : r ≤ ε / 2 := min_le_left _ _
      linarith
    have hΔge : ∀ z ∈ Metric.closedBall x r, c ≤ Laplacian.laplacian u z := by
      intro z hz
      have hdist : dist z x < δ := by
        have hzle : dist z x ≤ r := Metric.mem_closedBall.1 hz
        have hrle : r ≤ δ / 2 := min_le_right _ _
        linarith
      have hd := hδball hdist
      rw [Real.dist_eq] at hd
      have hlt : -(Laplacian.laplacian u x / 2) <
          Laplacian.laplacian u z - Laplacian.laplacian u x := by
        simpa [c] using (abs_lt.1 hd).1
      have hcval : c = Laplacian.laplacian u x / 2 := rfl
      linarith
    have hGzero := hasMeanValueProperty_exit_ball_laplacian_integral_eq_zero
      hQ hD hMVP x hr hball
    have hGint := integrable_setIntegral_laplacian_exit_ball hQ hD x hr hball hu2
    exact exit_ball_setIntegral_pos_contradicts_zero hQ hD x hr hball hΔcontD hc hΔge
      hGint hGzero

/-- A local mean-value function is harmonic in the sense of `HarmonicOnNhd`. -/
private lemma hasMeanValueProperty_harmonicOnNhd {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hMVP : HasMeanValueProperty u D) :
    InnerProductSpace.HarmonicOnNhd u D := by
  classical
  have hInf := hasMeanValueProperty_contDiffOn hD hMVP
  have hle2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 le_top
  obtain ⟨Q, hQ⟩ := Kallenberg.Internal.LocalTime.exists_isBrownianFamily d
  have hΔzero : ∀ x ∈ D, Laplacian.laplacian u x = 0 := by
    intro x hx
    exact laplacian_eq_zero_of_hasMeanValueProperty_at hQ hD hMVP hx
  intro x hx
  refine ⟨?_, ?_⟩
  · have hInfAt : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u x :=
      (contDiffWithinAt_iff_contDiffAt (hD.mem_nhds hx)).1 (hInf x hx)
    exact hInfAt.of_le hle2
  · filter_upwards [hD.mem_nhds hx] with y hy
    exact hΔzero y hy

/-- [kallenberg2021], Lemma 34.3 (Gauss, Koebe): on an open set `D` of `ℝ^d`, `d ≥ 1`, a function
`u` is harmonic iff it has the mean-value property, and it is then infinitely differentiable on `D`.
-/
theorem harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [NeZero d] (hD : IsOpen D)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (InnerProductSpace.HarmonicOnNhd u D ↔ HasMeanValueProperty u D) ∧
      (InnerProductSpace.HarmonicOnNhd u D → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u D) := by
  refine ⟨?_, ?_⟩
  · exact ⟨fun hHarm ↦ harmonicOnNhd_hasMeanValueProperty hD hHarm,
      fun hMVP ↦ hasMeanValueProperty_harmonicOnNhd hD hMVP⟩
  · intro hHarm
    exact hasMeanValueProperty_contDiffOn hD (harmonicOnNhd_hasMeanValueProperty hD hHarm)

end Kallenberg.Internal.PotentialTheory
