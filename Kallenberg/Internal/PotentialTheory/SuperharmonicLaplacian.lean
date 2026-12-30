/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialBallMean
public import Kallenberg.Internal.PotentialTheory.ExcessiveLowerSemicontinuity

/-! # Auxiliary results: Smooth super-harmonic functions: sign of the Laplacian

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SuperharmonicFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty Convolution Manifold

namespace Kallenberg.Internal.PotentialTheory

/-- A smooth function on an open set has a global smooth extension near a closed ball in the set. -/
private lemma exists_contDiff_eqOn_nhds_closedBall {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hball : Metric.closedBall x r ⊆ D) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u ∧
      Set.EqOn u f (Metric.closedBall x r) ∧ ∀ᶠ y in 𝓝ˢ (Metric.closedBall x r), u y = f y := by
  let K := Metric.closedBall x r
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between (isCompact_closedBall x r) hD hball
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (n := (2 : ℕ∞)) (isCompact_closedBall x r).isClosed hKL
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  have hu : ContDiff ℝ 2 u := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ D
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hD.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hLU h)] with z hz
      exact mul_eq_zero_of_left (hχ0 z hz) _
  have hnear : ∀ y ∈ K, u =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y hy] with z hz
    exact (congrArg (· * f z) hz).trans (one_mul _)
  exact ⟨u, hu, fun y hy ↦ (hnear y hy).eq_of_nhds, eventually_nhdsSet_iff_forall.2 hnear⟩

/-- The uniform sphere measure is carried by its sphere. -/
private lemma ae_mem_sphere_sphereUniform {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : ∀ᵐ y ∂sphereUniform x r, y ∈ Metric.sphere x r := by
  have hmem : (Metric.sphere x r) ∈ ae (sphereUniform x r) := by
    simpa using (compl_mem_ae_iff (μ := sphereUniform x r)
      (s := (Metric.sphere x r)ᶜ)).2 (sphereUniform_apply_compl_sphere x hr)
  exact hmem

/-- A globally continuous function is integrable for the uniform measure on a sphere. -/
private lemma integrable_sphereUniform_of_continuous {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) : Integrable u (sphereUniform x r) := by
  have : IsProbabilityMeasure (sphereUniform x r) :=
    isProbabilityMeasure_sphereUniform x r
  have hae := ae_mem_sphere_sphereUniform x hr
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hu.continuousOn.integrableOn_compact (isCompact_sphere x r)

/-- Equality on a closed ball gives equality of integrals over every concentric smaller sphere. -/
private lemma integral_sphereUniform_congr_of_eqOn_closedBall {d : ℕ}
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (huf : Set.EqOn u f (Metric.closedBall x R)) :
    ∫ y, u y ∂sphereUniform x r = ∫ y, f y ∂sphereUniform x r := by
  apply integral_congr_ae
  filter_upwards [ae_mem_sphere_sphereUniform x hr] with y hy
  exact huf ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR)) hy)

/-- The `ENNReal` spherical mean inequality for a smooth nonnegative function on an open set is
its real spherical mean inequality. -/
private lemma lintegral_ofReal_sphereUniform_le_iff {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D) (hf0 : ∀ x ∈ D, 0 ≤ f x)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂sphereUniform x r ≤ ENNReal.ofReal (f x)) ↔
      (∫ y, f y ∂sphereUniform x r ≤ f x) := by
  obtain ⟨u, hu, huf, -⟩ := exists_contDiff_eqOn_nhds_closedBall hD hf hball
  have hae : ∀ᵐ y ∂sphereUniform x r, u y = f y := by
    filter_upwards [ae_mem_sphere_sphereUniform x hr] with y hy
    exact huf (Metric.sphere_subset_closedBall hy)
  have hint : Integrable u (sphereUniform x r) :=
    integrable_sphereUniform_of_continuous hu.continuous x hr
  have hnonneg' : 0 ≤ᵐ[sphereUniform x r] u := by
    filter_upwards [ae_mem_sphere_sphereUniform x hr] with y hy
    rw [huf (Metric.sphere_subset_closedBall hy)]
    exact hf0 y (hball (Metric.sphere_subset_closedBall hy))
  rw [← lintegral_congr_ae (hae.mono fun _ h ↦ congrArg ENNReal.ofReal h),
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg',
    integral_congr_ae hae, ENNReal.ofReal_le_ofReal_iff]
  exact hf0 x (hball (Metric.mem_closedBall_self hr.le))

private noncomputable def euclideanCompactExhaustion {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ} ∩ Metric.closedBall 0 (n : ℝ)

/-- The sets in the compact exhaustion of an open set are compact. -/
private lemma euclideanCompactExhaustion_compact {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    IsCompact (euclideanCompactExhaustion D n) := by
  rw [euclideanCompactExhaustion, Set.inter_comm]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).inter_right
    (IsClosed.preimage Metric.continuous_infEDist isClosed_Ici)

/-- The compact exhaustion of an open set is monotone in the index. -/
private lemma euclideanCompactExhaustion_mono {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    euclideanCompactExhaustion D n ⊆ euclideanCompactExhaustion D (n+1) := by
  intro x hx
  rcases hx with ⟨hdist, hball⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  constructor
  · refine le_trans ?_ hdist
    apply ENNReal.inv_le_inv.mpr
    norm_num
  · rw [Metric.mem_closedBall] at hball ⊢
    have hn : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact hball.trans hn

/-- Each set in the compact exhaustion of an open set is contained in that open set. -/
private lemma euclideanCompactExhaustion_subset {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (n : ℕ) :
    euclideanCompactExhaustion D n ⊆ D := by
  intro x hx
  rcases hx with ⟨hdist, -⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  have hpos : 0 < ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.inv_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by simp⟩
  have hnot : x ∉ Dᶜ := by
    intro hxD
    have hzero : Metric.infEDist x Dᶜ = 0 := Metric.infEDist_zero_of_mem hxD
    rw [hzero] at hdist
    exact not_lt_of_ge hdist hpos
  simpa using hnot

private lemma euclideanCompactExhaustion_subset_interior_succ {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    euclideanCompactExhaustion D n ⊆ interior (euclideanCompactExhaustion D (n+1)) := by
  intro x hx
  rw [mem_interior_iff_mem_nhds]
  rcases hx with ⟨hdist, hball⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  rw [Metric.mem_closedBall] at hball
  have hlt : (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x Dᶜ := by
    refine lt_of_lt_of_le ?_ hdist
    apply ENNReal.inv_lt_inv.mpr
    norm_num
    exact_mod_cast Nat.lt_succ_self n
  have hU : {y : EuclideanSpace ℝ (Fin d) | (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist y Dᶜ} ∈ 𝓝 x :=
    (isOpen_lt continuous_const Metric.continuous_infEDist).mem_nhds hlt
  let ε : ℝ := (n : ℝ) + 1 - dist x 0
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hV : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
  refine Filter.mem_of_superset (Filter.inter_mem hU hV) ?_
  intro y ⟨hyU, hyV⟩
  constructor
  · change (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist y Dᶜ at hyU
    exact le_of_lt hyU
  · rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyV
    have h1 : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
    have h2 : dist y x < ε := hyV
    have h3 : ((n+1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [h3]
    dsimp [ε] at h2
    linarith

private lemma euclideanCompactExhaustion_cover {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D) :
    ∀ x ∈ D, ∃ n, x ∈ euclideanCompactExhaustion D n := by
  intro x hx
  have hxnot : x ∉ Dᶜ := by simpa using hx
  have hpos : 0 < Metric.infEDist x Dᶜ := by
    rw [Metric.infEDist_pos_iff_notMem_closure, hD.isClosed_compl.closure_eq]
    exact hxnot
  have htend : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun m => ?_)
    congr 1
    push_cast
    rfl
  obtain ⟨m1, hm1⟩ := (htend.eventually (Iio_mem_nhds hpos)).exists
  obtain ⟨m2, hm2⟩ := exists_nat_ge (dist x 0)
  let m := max m1 m2
  refine ⟨m, ?_⟩
  rw [euclideanCompactExhaustion, Set.mem_inter_iff]
  constructor
  · change ((m : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ
    refine le_of_lt ?_
    refine lt_of_le_of_lt ?_ hm1
    apply ENNReal.inv_le_inv.mpr
    norm_num
    exact_mod_cast le_max_left m1 m2
  · rw [Metric.mem_closedBall]
    exact hm2.trans (by exact_mod_cast le_max_right m1 m2)

/-- The compact exhaustion of an open set is monotone along `≤` of the indices. -/
private lemma euclideanCompactExhaustion_mono_le {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {a b : ℕ} (hab : a ≤ b) :
    euclideanCompactExhaustion D a ⊆ euclideanCompactExhaustion D b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih => exact ih.trans (euclideanCompactExhaustion_mono D k)

/-- Dynkin's formula on a compact subset gives the killed-time spherical path estimate. -/
private lemma setLIntegral_ofReal_eval_le_of_laplacian_nonpos {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hf0 : ∀ x ∈ D, 0 ≤ f x) (hΔ : ∀ x ∈ D, Laplacian.laplacian f x ≤ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior K) (t : ℝ≥0) :
    ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime (interior K) ω},
      ENNReal.ofReal (f (ω.1 t)) ∂Q x ≤ ENNReal.ofReal (f x) := by
  let V := interior K
  let ζ := domainExitTime V
  let σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun ω ↦ min (ζ ω) t
  have hV : IsOpen V := isOpen_interior
  have hζstop : IsStoppingTime (Filtration.pathRightCont Continuous) ζ :=
    isStoppingTime_domainExitTime hV
  have hσstop : IsStoppingTime (Filtration.pathRightCont Continuous) σ := hζstop.min_const t
  have hσbdd : IsAEBoundedTime (Q x) σ := ⟨t, ae_of_all _ fun _ ↦ min_le_right _ _⟩
  have hσK : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → ω.1 s ∈ K := by
    filter_upwards [Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ |>.ae_eval_zero x]
      with ω hω0
    intro s hs
    have hsζ : (s : WithTop ℝ≥0) ≤ ζ ω := hs.trans (min_le_left _ _)
    by_cases hs0 : s = 0
    · subst s
      rw [hω0]
      exact interior_subset hx
    rcases eq_or_lt_of_le hsζ with heq | hlt
    · have hfin : ζ ω < ⊤ := by
        rw [← heq]
        exact WithTop.coe_lt_top s
      have hfront := domainExitTime_mem_frontier_of_mem hV (hω0 ▸ hx) hfin
      have hutop : (ζ ω).untopD 0 = s := WithTop.untopD_eq_iff.2 (Or.inl heq.symm)
      rw [← hutop]
      exact closure_minimal interior_subset hK.isClosed (frontier_subset_closure hfront)
    · exact interior_subset (domainExitTime_mem_of_lt ω (pos_iff_ne_zero.2 hs0) hlt)
  have hdyn := integral_eval_stoppingTime_eq_of_contDiffOn hQ x hσstop hσbdd
    hK hD hKD hf hσK
  have hA : ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω},
      Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hσK] with ω hω
    apply setIntegral_nonpos (Kallenberg.Internal.Feller.measurableSet_coe_lt (σ ω))
    intro s hs
    exact hΔ _ (hKD (hω s hs.le))
  have hreal : ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x ≤ f x := by
    rw [hdyn]
    have hmul : (1 / 2 : ℝ) * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω},
        Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) hA
    linarith
  let v := D.indicator f
  have hv : Measurable v := measurable_indicator_of_measurable_domRestrict hD.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).measurable
  have heval : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((σ ω).untopD 0)) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hσstop.measurable'.untopD 0)
  have : IsProbabilityMeasure (Q x) :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ |>.isMarkovKernel.isProbabilityMeasure x
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKD)
  have hvint : Integrable (fun ω ↦ v (ω.1 ((σ ω).untopD 0))) (Q x) := by
    refine Integrable.of_bound (hv.comp heval).aestronglyMeasurable C ?_
    filter_upwards [hσK] with ω hω
    have hmem : ω.1 ((σ ω).untopD (0 : ℝ≥0)) ∈ K :=
      hω _ (WithTop.coe_untopD_le _ _)
    change ‖D.indicator f (ω.1 ((σ ω).untopD 0))‖ ≤ C
    rw [Set.indicator_of_mem (hKD hmem) f]
    exact hC _ hmem
  have hveq : (fun ω ↦ v (ω.1 ((σ ω).untopD 0))) =ᵐ[Q x]
      (fun ω ↦ f (ω.1 ((σ ω).untopD 0))) := by
    filter_upwards [hσK] with ω hω
    change D.indicator f (ω.1 ((σ ω).untopD 0)) = f (ω.1 ((σ ω).untopD 0))
    exact Set.indicator_of_mem (hKD (hω ((σ ω).untopD (0 : ℝ≥0)) (WithTop.coe_untopD_le _ _))) f
  have hint : Integrable (fun ω ↦ f (ω.1 ((σ ω).untopD 0))) (Q x) := hvint.congr hveq
  have hnonneg : 0 ≤ᵐ[Q x] (fun ω ↦ f (ω.1 ((σ ω).untopD 0))) := by
    filter_upwards [hσK] with ω hω
    have hmem : ω.1 ((σ ω).untopD (0 : ℝ≥0)) ∈ K :=
      hω _ (WithTop.coe_untopD_le _ _)
    exact hf0 _ (hKD hmem)
  have hfull : ∫⁻ ω, ENNReal.ofReal (f (ω.1 ((σ ω).untopD 0))) ∂Q x ≤
      ENNReal.ofReal (f x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  have hAmeas : MeasurableSet {ω | (t : WithTop ℝ≥0) < ζ ω} :=
    measurableSet_lt measurable_const (measurable_domainExitTime hV)
  calc ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime (interior K) ω},
        ENNReal.ofReal (f (ω.1 t)) ∂Q x
      = ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < ζ ω},
          ENNReal.ofReal (f (ω.1 ((σ ω).untopD 0))) ∂Q x := by
        apply setLIntegral_congr_fun hAmeas
        intro ω hω
        simp only [σ]
        rw [min_eq_right hω.le, WithTop.untopD_coe]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f (ω.1 ((σ ω).untopD 0))) ∂Q x :=
        setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (f x) := hfull

/-- Smooth nonnegative functions are superharmonic exactly where their Laplacian is nonpositive. -/
private lemma isSuperharmonicOn_ofReal_iff_laplacian_nonpos {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hf0 : ∀ x ∈ D, 0 ≤ f x) :
    IsSuperharmonicOn (fun x ↦ ENNReal.ofReal (f x)) D ↔
      ∀ x ∈ D, Laplacian.laplacian f x ≤ 0 := by
  have hFcont : ContinuousOn (fun x ↦ ENNReal.ofReal (f x)) D :=
    ENNReal.continuous_ofReal.comp_continuousOn hf.continuousOn
  have hFmeas : Measurable (D.domRestrict fun x ↦ ENNReal.ofReal (f x)) :=
    (continuousOn_iff_continuous_domRestrict.mp hFcont).measurable
  by_cases hd : d = 0
  · subst d
    constructor
    · intro _ x _
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 0) ℝ)]
      simp
    · intro _
      refine ⟨hFmeas, ?_⟩
      intro x r _ _
      rw [sphereUniform_eq_zero_of_eq_zero rfl]
      simp
  · have : NeZero d := ⟨hd⟩
    constructor
    · intro hsuper x hx
      obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD x hx
      let R := ε / 2
      have hR : 0 < R := half_pos hε
      have hRε : R < ε := half_lt_self hε
      have hball : Metric.closedBall x R ⊆ D :=
        (Metric.closedBall_subset_ball hRε).trans hεD
      obtain ⟨u, hu, huf, hnear⟩ := exists_contDiff_eqOn_nhds_closedBall hD hf hball
      have hmean : ∀ r, 0 < r → r < R → ∫ y, u y ∂sphereUniform x r ≤ u x := by
        intro r hr hrR
        have hclosed : Metric.closedBall x r ⊆ D :=
          (Metric.closedBall_subset_closedBall hrR.le).trans hball
        calc ∫ y, u y ∂sphereUniform x r = ∫ y, f y ∂sphereUniform x r :=
              integral_sphereUniform_congr_of_eqOn_closedBall hr hrR.le huf
          _ ≤ f x := (lintegral_ofReal_sphereUniform_le_iff hD hf hf0 hr hclosed).1
              (hsuper.lintegral_le x r hr hclosed)
          _ = u x := (huf (Metric.mem_closedBall_self hR.le)).symm
      have hux := laplacian_nonpos_of_integral_sphereUniform_le hQ x hu hR hmean
      have heq := (InnerProductSpace.laplacian_congr_nhds
        (eventually_nhdsSet_iff_forall.1 hnear x (Metric.mem_closedBall_self hR.le))).eq_of_nhds
      rwa [heq] at hux
    · intro hΔ
      refine ⟨hFmeas, ?_⟩
      intro x r hr hball
      apply (lintegral_ofReal_sphereUniform_le_iff hD hf hf0 hr hball).2
      obtain ⟨u, hu, huf, hnear⟩ := exists_contDiff_eqOn_nhds_closedBall hD hf hball
      have hΔu : ∀ y ∈ Metric.closedBall x r, Laplacian.laplacian u y ≤ 0 := by
        intro y hy
        have heq := (InnerProductSpace.laplacian_congr_nhds
          (eventually_nhdsSet_iff_forall.1 hnear y hy)).eq_of_nhds
        rw [heq]
        exact hΔ y (hball hy)
      calc ∫ y, f y ∂sphereUniform x r = ∫ y, u y ∂sphereUniform x r :=
            (integral_sphereUniform_congr_of_eqOn_closedBall hr le_rfl huf).symm
        _ ≤ u x := integral_sphereUniform_le_of_laplacian_nonpos hQ x hr hu hΔu
        _ = f x := huf (Metric.mem_closedBall_self hr.le)

/-- Step for [kallenberg2021], Lemma 34.26: if `f ≥ 0` is of class `C²` on an open set `D`, with
`Δf ≤ 0` there, then `T_t f ≤ f` on `D` for every `t`, where `T_t` is the transition operator of
Brownian motion killed at the exit from `D`. -/
theorem killedTransitionENNReal_ofReal_le_of_laplacian_nonpos {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hf0 : ∀ x ∈ D, 0 ≤ f x) (hΔ : ∀ x ∈ D, Laplacian.laplacian f x ≤ 0) :
    ∀ t, ∀ x ∈ D,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun x ↦ ENNReal.ofReal (f x)) x ≤ ENNReal.ofReal (f x) := by
  intro t x hx
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := euclideanCompactExhaustion D
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ interior (K n)
  have hVopen : ∀ n, IsOpen (V n) := fun _ ↦ isOpen_interior
  have hVsub : ∀ {a b : ℕ}, a ≤ b → V a ⊆ V b := by
    intro a b hab
    exact interior_mono (euclideanCompactExhaustion_mono_le D hab)
  have hVmono : ∀ n, V n ⊆ V (n + 1) := fun n ↦ hVsub (Nat.le_succ n)
  have hVunion : (⋃ n, V n) = D := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n ↦ interior_subset.trans (euclideanCompactExhaustion_subset n)
    · intro y hy
      obtain ⟨n, hn⟩ := euclideanCompactExhaustion_cover D hD y hy
      exact Set.mem_iUnion.2 ⟨n + 1, euclideanCompactExhaustion_subset_interior_succ D n hn⟩
  have hxV : x ∈ ⋃ n, V n := by rw [hVunion]; exact hx
  obtain ⟨N, hxN⟩ := Set.mem_iUnion.1 hxV
  let L : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ K (N + n)
  let W : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ V (N + n)
  have hWopen : ∀ n, IsOpen (W n) := fun n ↦ hVopen (N + n)
  have hWsub : ∀ {a b : ℕ}, a ≤ b → W a ⊆ W b := by
    intro a b hab
    exact hVsub (Nat.add_le_add_left hab N)
  have hWmono : ∀ n, W n ⊆ W (n + 1) := fun n ↦ hWsub (Nat.le_succ n)
  have hWunion : (⋃ n, W n) = D := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n ↦ by
        rw [← hVunion]
        exact Set.subset_iUnion V (N + n)
    · intro y hy
      rw [← hVunion] at hy
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨m, hVsub (Nat.le_add_left m N) hm⟩
  have hxW : ∀ n, x ∈ W n := by
    intro n
    exact hVsub (Nat.le_add_right N n) hxN
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦
    {ω | (t : WithTop ℝ≥0) < domainExitTime (W n) ω}
  have hAm : Monotone A := by
    intro a b hab ω hω
    exact lt_of_lt_of_le hω (domainExitTime_le_of_subset (hWsub hab) ω)
  have hUnionAE : (⋃ n, A n) =ᵐ[Q x]
      {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    filter_upwards [Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ |>.ae_eval_zero x]
      with ω hω0
    apply propext
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact (lt_domainExitTime_iff_exists_of_increasing hD hWopen hWmono hWunion (hω0 ▸ hx) t).symm
  change (∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω},
    ENNReal.ofReal (f (ω.1 t)) ∂Q x) ≤ ENNReal.ofReal (f x)
  rw [← Measure.restrict_congr_set hUnionAE,
    setLIntegral_iUnion_of_directed _ hAm.directed_le]
  refine iSup_le fun n ↦ ?_
  exact setLIntegral_ofReal_eval_le_of_laplacian_nonpos hQ hD hf hf0 hΔ
    (euclideanCompactExhaustion_compact D (N + n)) (euclideanCompactExhaustion_subset (N + n))
    (hxW n) t

open scoped Laplacian in
/-- [kallenberg2021], Lemma 34.26: a nonnegative `C²` function on an open set is superharmonic
exactly when its Laplacian is nonpositive, and it is then excessive. -/
theorem isSuperharmonicOn_iff_laplacian_nonpos_and_isExcessiveOn {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hf0 : ∀ x ∈ D, 0 ≤ f x) :
    (IsSuperharmonicOn (fun x ↦ ENNReal.ofReal (f x)) D ↔ ∀ x ∈ D, (Δ f) x ≤ 0) ∧
      ((∀ x ∈ D, (Δ f) x ≤ 0) → IsExcessiveOn Q (fun x ↦ ENNReal.ofReal (f x)) D) := by
  refine ⟨isSuperharmonicOn_ofReal_iff_laplacian_nonpos hQ hD hf hf0, ?_⟩
  intro hΔ
  have hFcont : ContinuousOn (fun x ↦ ENNReal.ofReal (f x)) D :=
    ENNReal.continuous_ofReal.comp_continuousOn hf.continuousOn
  have hFmeas : Measurable (D.domRestrict fun x ↦ ENNReal.ofReal (f x)) :=
    (continuousOn_iff_continuous_domRestrict.mp hFcont).measurable
  exact (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hFmeas
    fun t _ ↦ killedTransitionENNReal_ofReal_le_of_laplacian_nonpos hQ hD hf hf0 hΔ t).2
      hFcont.lowerSemicontinuousOn

end Kallenberg.Internal.PotentialTheory
