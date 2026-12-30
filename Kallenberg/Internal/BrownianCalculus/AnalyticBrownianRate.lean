/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.AnalyticComposition
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.AnalyticRateStrictIncrease
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.RandomWalk.RecurrenceCriteria
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Compensator.PredictableTimes
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Kallenberg.Internal.BrownianCalculus.ComplexMartingales
public import Kallenberg.Internal.BrownianCalculus.PlanarCoordinates
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.MonotoneLimit

/-! # Auxiliary results

The rate of an analytic function along a planar Brownian motion tends to infinity.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Auxiliary facts about complex planar coordinates and Gaussians -/

/-- A nondegenerate real Gaussian measure gives positive mass to every nonempty open set. -/
private lemma gaussianReal_open_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < gaussianReal μ v s := by
  rw [gaussianReal_apply_eq_integral μ hv s]
  refine ENNReal.ofReal_pos.mpr ?_
  have hnonneg : 0 ≤ᵐ[volume.restrict s] gaussianPDFReal μ v :=
    ae_of_all _ fun x => gaussianPDFReal_nonneg μ v x
  have hint : IntegrableOn (gaussianPDFReal μ v) s volume :=
    (integrable_gaussianPDFReal μ v).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (gaussianPDFReal μ v) ∩ s = s := by
    ext x
    constructor
    · intro hx
      exact hx.2
    · intro hx
      exact ⟨(gaussianPDFReal_pos μ v x hv).ne', hx⟩
  rw [hsupp]
  exact hs.measure_pos volume hne

/-! ### Recurrence of planar Brownian motion -/

/-- The value at time `1` of a planar Brownian motion charges every nonempty ball. -/
private lemma brownian_eval_mem_ball_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    0 < P {ω | B 1 ω ∈ Metric.ball x r} := by
  let μ : Fin 2 → Measure ℝ := fun _ => gaussianReal 0 1
  have hpi : HasLaw (fun ω (i : Fin 2) => B 1 ω i) (Measure.pi μ) P := by
    refine iIndepFun.hasLaw_pi (fun i => (hB.isBrownianReal i).hasLaw_eval 1) ?_
    exact hB.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) => f 1) fun _ => measurable_pi_apply 1
  let xc : Fin 2 → ℝ := fun i => x i
  have hxpre : xc ∈ (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.ball x r := by
    have hx : WithLp.toLp 2 xc = x := by
      simp [xc]
    simp [hx, Metric.mem_ball_self hr]
  have hpreopen : IsOpen ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      Metric.ball x r) :=
    Metric.isOpen_ball.preimage (by fun_prop)
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.1 hpreopen xc hxpre
  have hpi_pos : 0 < Measure.pi μ (Set.univ.pi u) := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    refine ENNReal.mul_pos (ne_of_gt ?_) (ne_of_gt ?_)
    · exact gaussianReal_open_pos 0 (by norm_num) (hu 0).1 ⟨xc 0, (hu 0).2⟩
    · exact gaussianReal_open_pos 0 (by norm_num) (hu 1).1 ⟨xc 1, (hu 1).2⟩
  have hmeas_pi : MeasurableSet (Set.univ.pi u) :=
    MeasurableSet.univ_pi fun i => (hu i).1.measurableSet
  have hcoord_pos : 0 < P {ω | (fun i : Fin 2 => B 1 ω i) ∈ Set.univ.pi u} := by
    have hme := hpi.measure_eq (p := fun y : Fin 2 → ℝ => y ∈ Set.univ.pi u) hmeas_pi
    rw [hme]
    change 0 < Measure.pi μ (Set.univ.pi u)
    exact hpi_pos
  refine lt_of_lt_of_le hcoord_pos (measure_mono ?_)
  intro ω hω
  have hmem : WithLp.toLp 2 (fun i : Fin 2 => B 1 ω i) ∈ Metric.ball x r := hsub hω
  have heq : WithLp.toLp 2 (fun i : Fin 2 => B 1 ω i) = B 1 ω := by
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) (B 1 ω)
  simpa [heq] using hmem

/-- The intensity of the occupation measure of the natural-time planar Brownian motion has support
the whole plane. -/
private lemma support_occupationIntensity_brownianNat_eq_univ {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) :
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω => B (n : ℝ≥0) ω
    (occupationIntensity X P).support = Set.univ := by
  intro X
  apply Set.eq_univ_of_forall
  intro x
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hballsub⟩ := Metric.mem_nhds_iff.mp hU
  have hXmeas : ∀ n : ℕ, AEMeasurable (X n) P := by
    intro n
    have hm : ∀ i : Fin 2, AEMeasurable (fun ω => B (n : ℝ≥0) ω i) P :=
      fun i => (hB.isBrownianReal i).aemeasurable (n : ℝ≥0)
    have hpi : AEMeasurable (fun ω (i : Fin 2) => B (n : ℝ≥0) ω i) P :=
      aemeasurable_pi_iff.mpr hm
    have h := ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable).comp_aemeasurable hpi
    convert h using 1
    ext ω
    rfl
  have hsum := (Kallenberg.Internal.RandomWalk.lintegral_occupationIntensity (P := P) (X := X) hXmeas).2
  have hocc : 0 < occupationIntensity X P (Metric.ball x r) := by
    rw [hsum, Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (α := ℕ) (f := fun n =>
      Measure.map (X n) P (Metric.ball x r)) 1)
    rw [Measure.map_apply_of_aemeasurable (hXmeas 1) Metric.isOpen_ball.measurableSet]
    have hpos := brownian_eval_mem_ball_pos hB x hr
    simpa [X, Set.preimage] using hpos
  exact lt_of_lt_of_le hocc (measure_mono hballsub)

/-- The natural-time process of a planar Brownian motion is a random walk. -/
private lemma isRandomWalk_brownianNat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) :
    IsRandomWalk (fun n : ℕ => fun ω => B (n : ℝ≥0) ω) P := by
  classical
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω => B (n : ℝ≥0) ω
  have hzero : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin 2, B (0 : ℝ≥0) ω i = 0 :=
      ae_all_iff.2 fun i => (hB.isBrownianReal i).eval_zero_ae_eq_zero
    filter_upwards [hcoord] with ω hω
    have hfun : (fun i : Fin 2 => B 0 ω i) = fun _ => (0 : ℝ) := funext hω
    have hvec : WithLp.toLp 2 (fun i : Fin 2 => B 0 ω i) = (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [hfun]
      refine PiLp.ext fun i => ?_
      simp
    simpa [X] using hvec
  have hstep : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P := by
    have hinc := Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB
    have hnat := hinc.nat (t := fun n : ℕ => (n : ℝ≥0))
      (fun _ _ h => (Nat.cast_le (α := ℝ≥0)).2 h)
    simpa [X, Nat.cast_add, Nat.cast_one] using hnat
  have hlaw_sub : ∀ {s t : ℝ≥0}, s ≤ t →
      HasLaw (fun ω => B t ω - B s ω)
        (multivariateGaussian 0 ((((t - s : ℝ≥0) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) P := by
    intro s t hst
    have hcoord : HasLaw (fun ω (i : Fin 2) => B t ω i - B s ω i)
        (Measure.pi fun _ : Fin 2 => gaussianReal 0 (t - s)) P := by
      refine iIndepFun.hasLaw_pi (fun i => ?_)
        (hB.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) => f t - f s) fun _ => by fun_prop)
      have h1 := (hB.isBrownianReal i).hasLaw_sub t s
      have h2 : nndist t.1 s.1 = t - s := by
        ext
        rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
        exact abs_of_nonneg (sub_nonneg.2 hst)
      rwa [h2] at h1
    exact (Kallenberg.Internal.Brownian.hasLaw_toLp_pi_gaussianReal (t - s)).comp hcoord
  have hdist : ∀ n : ℕ, IdentDistrib (fun ω => X (n + 1) ω - X n ω)
      (fun ω => X 1 ω - X 0 ω) P P := by
    intro n
    have h1 := hlaw_sub (s := (n : ℝ≥0)) (t := ((n + 1 : ℕ) : ℝ≥0))
      ((Nat.cast_le (α := ℝ≥0)).2 (Nat.le_succ n))
    have h0 := hlaw_sub (s := (0 : ℝ≥0)) (t := (1 : ℝ≥0)) zero_le_one
    have h1' : HasLaw (fun ω => X (n + 1) ω - X n ω)
        (multivariateGaussian 0 (((((n + 1 : ℕ) : ℝ≥0) - (n : ℝ≥0) : ℝ≥0) : ℝ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
      simpa [X] using h1
    have h0' : HasLaw (fun ω => X 1 ω - X 0 ω)
        (multivariateGaussian 0 (((((1 : ℕ) : ℝ≥0) - (0 : ℝ≥0) : ℝ≥0) : ℝ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
      simpa [X] using h0
    have hsub : (((n + 1 : ℕ) : ℝ≥0) - (n : ℝ≥0)) = ((1 : ℕ) : ℝ≥0) - (0 : ℝ≥0) := by
      norm_num
    refine ⟨h1'.aemeasurable, h0'.aemeasurable, ?_⟩
    rw [h1'.map_eq, h0'.map_eq, hsub]
  exact ⟨hzero, hstep, hdist⟩

/-- The natural-time planar Brownian motion is a recurrent random walk. -/
private lemma isRecurrentWalk_brownianNat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) :
    IsRecurrentWalk (fun n : ℕ => fun ω => B (n : ℝ≥0) ω) P := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω => B (n : ℝ≥0) ω
  have hwalk : IsRandomWalk X P := isRandomWalk_brownianNat hB
  have hmean : ∫ ω, X 1 ω ∂P = 0 := by
    have hlaw := Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec (P := P) (B := B) hB 1
    have hXlaw : HasLaw (X 1) (multivariateGaussian 0 (((1 : ℝ≥0) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
      simpa [X] using hlaw
    rw [hXlaw.integral_eq, integral_id_multivariateGaussian]
  have hsq : Integrable (fun ω => ‖X 1 ω‖ ^ 2) P := by
    have hlaw := Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec (P := P) (B := B) hB 1
    have hXlaw : HasLaw (X 1) (multivariateGaussian 0 (((1 : ℝ≥0) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
      simpa [X] using hlaw
    have hmem : MemLp (X 1) 2 P :=
      hXlaw.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (((1 : ℝ≥0) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    exact hmem.integrable_norm_pow (by norm_num)
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_of_integral_eq_zero_of_integrable_sq hwalk hmean hsq

/-- Almost surely, for every complex centre and positive radius, the natural-time planar Brownian
motion is infinitely often in the corresponding complex ball. -/
private lemma ae_ball_infinite_complex_brownianNat {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ (a : ℂ) (r : ℝ), 0 < r →
      {n : ℕ | z + planeToComplex (B (n : ℝ≥0) ω) ∈ Metric.ball a r}.Infinite := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω => B (n : ℝ≥0) ω
  have hwalk : IsRandomWalk X P := isRandomWalk_brownianNat hB
  have hrec : IsRecurrentWalk X P := isRecurrentWalk_brownianNat hB
  have hsupport : (occupationIntensity X P).support = Set.univ :=
    support_occupationIntensity_brownianNat_eq_univ hB
  have hrecset : recurrenceSet X P = Set.univ := by
    rcases Kallenberg.Internal.RandomWalk.recurrence_dichotomy hwalk with hfirst | hsecond
    · rw [hfirst.1.2.1, hsupport]
    · have hnot := ((Kallenberg.Internal.RandomWalk.isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite
          hwalk).1).mp hsecond.1.1
      exact (hnot hrec).elim
  have hfixed : ∀ (a : ℂ) (r : ℝ), 0 < r →
      ∀ᵐ ω ∂P, {n : ℕ | z + planeToComplex (X n ω) ∈ Metric.ball a r}.Infinite := by
    intro a r hr
    let x0 : EuclideanSpace ℝ (Fin 2) := complexToPlane (a - z)
    have hx0 : z + planeToComplex x0 = a := by
      simp [x0, planeToComplex_complexToPlane]
    let V : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun x => z + planeToComplex x) ⁻¹' Metric.ball a r
    have hVopen : IsOpen V :=
      Metric.isOpen_ball.preimage (continuous_const.add continuous_planeToComplex)
    have hx0V : x0 ∈ V := by
      change z + planeToComplex x0 ∈ Metric.ball a r
      rw [hx0]
      exact Metric.mem_ball_self hr
    obtain ⟨δ, hδ, hballV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hx0V)
    have hocc := (show x0 ∈ recurrenceSet X P from by rw [hrecset]; trivial) δ hδ
    filter_upwards [hocc] with ω hω
    have hinfX : {n : ℕ | X n ω ∈ Metric.ball x0 δ}.Infinite := by
      rw [← Set.encard_eq_top_iff]
      have hmeas : MeasurableSet (Metric.ball x0 δ) := Metric.isOpen_ball.measurableSet
      have hoccapp := Kallenberg.Internal.RandomWalk.occupationMeasure_apply X ω hmeas
      have htop : (({n : ℕ | X n ω ∈ Metric.ball x0 δ}.encard : ℕ∞) : ℝ≥0∞) = ⊤ := by
        rw [← hoccapp]
        exact hω
      exact ENat.toENNReal_eq_top.mp htop
    refine hinfX.mono ?_
    intro n hn
    change z + planeToComplex (X n ω) ∈ Metric.ball a r
    exact hballV hn
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hpair : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂P,
      {n : ℕ | z + planeToComplex (X n ω) ∈ Metric.ball (u p.1) (1 / ((p.2 : ℝ) + 1))}.Infinite := by
    intro p
    have hr : 0 < 1 / ((p.2 : ℝ) + 1) := by positivity
    simpa using hfixed (u p.1) (1 / ((p.2 : ℝ) + 1)) hr
  have hall : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
      {n : ℕ | z + planeToComplex (X n ω) ∈ Metric.ball (u p.1) (1 / ((p.2 : ℝ) + 1))}.Infinite :=
    ae_all_iff.2 hpair
  filter_upwards [hall] with ω hω
  intro a ε hε
  obtain ⟨k, hk⟩ := hu.exists_dist_lt a (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (half_pos hε)
  refine (hω (k, n)).mono ?_
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm ⊢
  rw [Metric.mem_ball] at hm ⊢
  have hka : dist (u k) a < ε / 2 := by simpa [dist_comm] using hk
  calc
    dist (z + planeToComplex (B (m : ℝ≥0) ω)) a
        ≤ dist (z + planeToComplex (B (m : ℝ≥0) ω)) (u k) + dist (u k) a := dist_triangle _ _ _
    _ < 1 / ((n : ℝ) + 1) + ε / 2 := add_lt_add hm hka
    _ < ε := by linarith

/-- Almost surely, for every complex centre `a` and positive radius `ε`, the natural-time planar
Brownian motion started at `z` is infinitely often in the complex ball of centre `a` and radius
`ε`. -/
theorem ae_forall_ball_frequently_mem_planar {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ (a : ℂ) (ε : ℝ), 0 < ε →
      {n : ℕ | z + planeToComplex (B (n : ℝ≥0) ω) ∈ Metric.ball a ε}.Infinite :=
  ae_ball_infinite_complex_brownianNat hB z

/-! ### The clock `t ↦ t` and complex martingale components -/

/-! ### A nonconstant analytic function takes two distinct values -/

/-- If `f` is analytic on an open set `D`, and `deriv f w ≠ 0` at `w ∈ D`, then `f` takes two
distinct values at two points of `D`. -/
private lemma exists_two_values_of_deriv_ne_zero {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {w : ℂ} (hw : w ∈ D) (hderiv : deriv f w ≠ 0) :
    ∃ w₁ ∈ D, ∃ w₂ ∈ D, f w₁ ≠ f w₂ := by
  let g : ℂ → ℂ := fun z => f z - f w
  have hg : AnalyticAt ℂ g w := (hf w hw).sub analyticAt_const
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hdg : deriv g w = 0 := by
      have hconst : g =ᶠ[𝓝 w] fun _ : ℂ => (0 : ℂ) := hzero
      simpa using Filter.EventuallyEq.deriv_eq hconst
    have hderivg : deriv g w = deriv f w := by
      simp [g]
    exact hderiv (hderivg ▸ hdg)
  · have hne_nhds : ∀ᶠ z in 𝓝 w, z ≠ w → f z ≠ f w := by
      filter_upwards [eventually_nhdsWithin_iff.mp hne] with z hz hzw
      exact sub_ne_zero.mp (hz hzw)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hne_nhds.and (hD.mem_nhds hw))
    let z : ℂ := w + (ε / 2 : ℂ)
    have hzw : z ≠ w := by
      intro h
      have hre := congrArg Complex.re h
      simp [z] at hre
      linarith
    have hzball : z ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - w = (ε / 2 : ℂ) := by simp [z]
      rw [hsub]
      have hnorm : ‖(ε / 2 : ℂ)‖ = ε / 2 := by
        rw [show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [hnorm]
      linarith
    have hzD : z ∈ D := (hball hzball).2
    have hfne : f z ≠ f w := (hball hzball).1 hzw
    exact ⟨w, hw, z, hzD, hfne.symm⟩

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for a single-valued function: let `f` be
analytic on a connected open set `D` of `ℂ`, with `f' ≠ 0` at some point of `D`, and let `B` be a
complex Brownian motion started at `z`, which almost surely stays in `D`. Then almost surely
`[Re f (B)]_t = ∫_0^t |f' (B_s)|² ds` is finite, strictly increasing in `t`, and tends to infinity.
For a multivalued `f` it may be bounded. -/
theorem strictMono_and_tendsto_integral_sq_norm_deriv_brownian {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ)
    {D : Set ℂ} (hD : IsOpen D) (hconn : IsPreconnected D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hf' : ∃ w ∈ D, deriv f w ≠ 0)
    (hBD : ∀ᵐ ω ∂P, ∀ t, z + planeToComplex (B t ω) ∈ D) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) atTop atTop := by
  classical
  let Z : ℝ≥0 → Ω → ℂ := fun t ω => z + planeToComplex (B t ω)
  let K : ℝ≥0 → Ω → ℝ := fun t ω => ‖deriv f (Z t ω)‖ ^ 2
  let F : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in Set.Ioc 0 t, K s ω ∂lebesgueNNReal
  let N : ℝ≥0 → Ω → ℂ := fun t ω => f (Z t ω)
  let Q : ℝ≥0 → Ω → ℝ := finiteVariationIntegral K (fun t _ => (t : ℝ))
  have hstrict :
      ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal) ∧
        StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) :=
    ae_integrableOn_and_strictMono_integral_sq_norm_deriv_of_analyticOnNhd hB z hD hconn hf hf' hBD
  have hrec := ae_forall_ball_frequently_mem_planar hB z
  obtain ⟨𝓖, -, h𝓖complete, h𝓖rc, h𝓖Brownian⟩ :=
    exists_completeInduced_of_isBrownianVec (P := P) (B := B) hB
  let nodeCompletionProbabilityMeasure : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  let nodeRightContinuousGallery : 𝓖.IsRightContinuous := h𝓖rc
  have hZD : ∀ᵐ ω ∂P.completion, ∀ t, Z t ω ∈ D := hBD
  have hZiso : IsComplexIsotropicWithRate 𝓖 P.completion Z (fun t _ => (t : ℝ)) :=
    (isIsotropicWithRate_brownian (P := P.completion) (𝓕 := 𝓖) h𝓖complete).2 B h𝓖Brownian z
  have hN : IsComplexIsotropicWithRate 𝓖 P.completion N Q :=
    isComplexIsotropicWithRate_comp_of_analyticOnNhd (P := P.completion) (𝓕 := 𝓖) (Z := Z)
      h𝓖complete hZiso hD hf hZD
  have hN_re : IsContinuousLocalMartingale 𝓖 P.completion (fun t ω => (N t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hN.isContinuousLocalMartingale
  have hN_im : IsContinuousLocalMartingale 𝓖 P.completion (fun t ω => (N t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hN.isContinuousLocalMartingale
  have hconv_re := ae_tendsto_of_terminalValue_lt_top (P := P.completion) (𝓕 := 𝓖)
    h𝓖complete hN_re hN.isCovariation_re
  have hconv_im := ae_tendsto_of_terminalValue_lt_top (P := P.completion) (𝓕 := 𝓖)
    h𝓖complete hN_im hN.isCovariation_im
  have hconv_complex : ∀ᵐ ω ∂P.completion, terminalValue Q ω < ⊤ → ∃ L : ℂ,
      Tendsto (fun t : ℝ≥0 => N t ω) atTop (𝓝 L) := by
    filter_upwards [hconv_re, hconv_im] with ω hre him hfin
    obtain ⟨lr, hlr⟩ := hre hfin
    obtain ⟨li, hli⟩ := him hfin
    refine ⟨(lr : ℂ) + (li : ℂ) * Complex.I, ?_⟩
    have h1 : Tendsto (fun t : ℝ≥0 => ((N t ω).re : ℂ)) atTop (𝓝 (lr : ℂ)) :=
      (Complex.continuous_ofReal.tendsto lr).comp hlr
    have h2 : Tendsto (fun t : ℝ≥0 => ((N t ω).im : ℂ) * Complex.I) atTop
        (𝓝 ((li : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto li).comp hli).mul_const Complex.I
    have hsum := h1.add h2
    have hfun : (fun t : ℝ≥0 => ((N t ω).re : ℂ) + ((N t ω).im : ℂ) * Complex.I) =
        fun t : ℝ≥0 => N t ω := by
      funext t
      exact Complex.re_add_im (N t ω)
    rw [hfun] at hsum
    exact hsum
  obtain ⟨w₀, hw₀D, hw₀d⟩ := hf'
  obtain ⟨w₁, hw₁D, w₂, hw₂D, hfw₁₂⟩ :=
    exists_two_values_of_deriv_ne_zero hD hf hw₀D hw₀d
  have htop_ae : ∀ᵐ ω ∂P, terminalValue Q ω = ⊤ := by
    filter_upwards [hconv_complex, hrec] with ω hconvω hrecω
    by_contra hne
    have hfin : terminalValue Q ω < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨L, hL⟩ := hconvω hfin
    let gap : ℝ := ‖f w₁ - f w₂‖
    have hgap : 0 < gap := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr hfw₁₂
    have hη : 0 < gap / 4 := by positivity
    obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
      Metric.continuousAt_iff.mp (hf w₁ hw₁D).continuousAt (gap / 4) hη
    obtain ⟨δ₂, hδ₂, hclose₂⟩ :=
      Metric.continuousAt_iff.mp (hf w₂ hw₂D).continuousAt (gap / 4) hη
    have hLnat : Tendsto (fun n : ℕ => N (n : ℝ≥0) ω) atTop (𝓝 L) :=
      hL.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hLnat) (gap / 4) hη
    have hinf₁ : {n : ℕ | Z (n : ℝ≥0) ω ∈ Metric.ball w₁ δ₁}.Infinite := hrecω w₁ δ₁ hδ₁
    have hinf₂ : {n : ℕ | Z (n : ℝ≥0) ω ∈ Metric.ball w₂ δ₂}.Infinite := hrecω w₂ δ₂ hδ₂
    obtain ⟨n₁, hn₁mem, hn₁gt⟩ := hinf₁.exists_gt N₀
    obtain ⟨n₂, hn₂mem, hn₂gt⟩ := hinf₂.exists_gt N₀
    have hdist₁ : dist (Z (n₁ : ℝ≥0) ω) w₁ < δ₁ := by
      simpa [Metric.mem_ball] using hn₁mem
    have hdist₂ : dist (Z (n₂ : ℝ≥0) ω) w₂ < δ₂ := by
      simpa [Metric.mem_ball] using hn₂mem
    have hf₁ : dist (f (Z (n₁ : ℝ≥0) ω)) (f w₁) < gap / 4 := hclose₁ hdist₁
    have hf₂ : dist (f (Z (n₂ : ℝ≥0) ω)) (f w₂) < gap / 4 := hclose₂ hdist₂
    have hconv₁ : dist (N (n₁ : ℝ≥0) ω) L < gap / 4 := hN₀ n₁ hn₁gt.le
    have hconv₂ : dist (N (n₂ : ℝ≥0) ω) L < gap / 4 := hN₀ n₂ hn₂gt.le
    have h1L : dist (f w₁) L < gap / 2 := by
      calc
        dist (f w₁) L ≤ dist (f w₁) (N (n₁ : ℝ≥0) ω) + dist (N (n₁ : ℝ≥0) ω) L :=
          dist_triangle _ _ _
        _ < gap / 4 + gap / 4 := by
          refine add_lt_add ?_ hconv₁
          simpa [dist_comm, N] using hf₁
        _ = gap / 2 := by ring
    have h2L : dist L (f w₂) < gap / 2 := by
      calc
        dist L (f w₂) ≤ dist L (N (n₂ : ℝ≥0) ω) + dist (N (n₂ : ℝ≥0) ω) (f w₂) :=
          dist_triangle _ _ _
        _ < gap / 4 + gap / 4 := by
          refine add_lt_add ?_ ?_
          · simpa [dist_comm] using hconv₂
          · simpa [N] using hf₂
        _ = gap / 2 := by ring
    have hlt : gap < gap := by
      calc
        gap = dist (f w₁) (f w₂) := by simp [gap, dist_eq_norm]
        _ ≤ dist (f w₁) L + dist L (f w₂) := dist_triangle _ _ _
        _ < gap / 2 + gap / 2 := add_lt_add h1L h2L
        _ = gap := by ring
    exact (lt_irrefl gap hlt).elim
  have htop_ae_F : ∀ᵐ ω ∂P, (⨆ t : ℝ≥0, ENNReal.ofReal (F t ω)) = ⊤ := by
    filter_upwards [htop_ae] with ω hω
    have hfun : (fun t : ℝ≥0 => Q t ω) = fun t : ℝ≥0 => F t ω := by
      funext t
      exact finiteVariationIntegral_time_eq_integral t ω
    have htopQ : (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) = ⊤ := by
      simpa [terminalValue] using hω
    have hsup : (⨆ t : ℝ≥0, ENNReal.ofReal (F t ω)) =
        ⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω) := by
      refine iSup_congr fun t => ?_
      rw [show F t ω = Q t ω from (congrFun hfun t).symm]
    rw [hsup, htopQ]
  filter_upwards [hstrict, htop_ae_F] with ω hStrict htopω
  refine ⟨hStrict.1, hStrict.2, ?_⟩
  exact tendsto_atTop_of_iSup_ofReal_eq_top hStrict.2.monotone htopω

end Kallenberg.Internal.BrownianCalculus
