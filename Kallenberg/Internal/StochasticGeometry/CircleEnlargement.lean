/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.EndpointDrift
public import Kallenberg.Internal.StochasticGeometry.IncrementChecks
public import Kallenberg.Internal.StochasticGeometry.TraceTensor
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
import Kallenberg.StochasticGeometry.ManifoldFoundations
import Kallenberg.StochasticGeometry.InducedMetrics
import Kallenberg.StochasticGeometry.TangentProjections
import Kallenberg.StochasticGeometry.RiemannianConnections
import Kallenberg.StochasticGeometry.CharacteristicChecks
import Kallenberg.StochasticGeometry.ProcessChecks
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.Markov.Kernels
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Auxiliary results: Rates under initial enlargement

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace CircleEnlargement

/-! ### The round metric of the circle -/

/-- The embedding of the circle into the complex plane is a smooth embedding. -/
theorem circleEmbedding : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
  isManifold_circle.2.2.2.2

/-- The round metric of the circle, induced by the embedding of the circle into the complex plane.
-/
noncomputable def circleMetric : SmoothRiemannianMetric (𝓡 1) Circle :=
  (existsUnique_isInducedMetric circleEmbedding.isImmersion (euclideanMetric ℂ)).exists.choose

/-- The round metric is induced by the embedding of the circle into the complex plane. -/
theorem circleMetric_isInducedMetric :
    IsInducedMetric circleMetric (euclideanMetric ℂ) (fun z : Circle ↦ (z : ℂ)) :=
  (existsUnique_isInducedMetric circleEmbedding.isImmersion (euclideanMetric ℂ)).exists.choose_spec

/-- The value of the round metric on two tangent vectors of the circle. -/
theorem circleMetric_inner (x : Circle) (u v : TangentSpace (𝓡 1) x) :
    circleMetric.inner x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u)
      (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v) := by
  have h := circleMetric_isInducedMetric x
  rw [h]
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  rfl

/-- The inner product of two complex multiples is the squared modulus times the inner product. -/
private lemma inner_mul_mul (c a b : ℂ) :
    inner ℝ (c * a) (c * b) = Complex.normSq c * inner ℝ a b := by
  rw [Complex.inner, Complex.inner]
  rw [map_mul]
  have h : c * b * (starRingEnd ℂ c * starRingEnd ℂ a) = (Complex.normSq c : ℂ) * (b * starRingEnd ℂ a) := by
    rw [← Complex.mul_conj c]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The derivative of the inclusion of the circle in the complex plane, along a left translation of
the circle: it is multiplied by the translating element. -/
private theorem mvfderiv_coe_mul_left (g x : Circle) (u : TangentSpace (𝓡 1) x) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (g * x)
        (mfderiv (𝓡 1) (𝓡 1) (fun y : Circle ↦ g * y) x u)
      = (g : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (g * x) :=
    circleEmbedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmul : MDifferentiableAt (𝓡 1) (𝓡 1) (fun y : Circle ↦ g * y) x :=
    (contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hcoe' : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x :=
    circleEmbedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmul2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ (g : ℂ) * z) ((x : ℂ)) :=
    show MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑((ContinuousLinearMap.mul ℝ ℂ) (g : ℂ))) ((x : ℂ)) from
      (((ContinuousLinearMap.mul ℝ ℂ) (g : ℂ)).contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have key : (fun z : Circle ↦ (z : ℂ)) ∘ (fun y : Circle ↦ g * y)
      = (fun z : ℂ ↦ (g : ℂ) * z) ∘ (fun z : Circle ↦ (z : ℂ)) := by
    funext z; simp [Function.comp_apply, Circle.coe_mul]
  have step1 : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (g * x)
        (mfderiv (𝓡 1) (𝓡 1) (fun y : Circle ↦ g * y) x u)
      = mvfderiv (𝓡 1) ((fun z : Circle ↦ (z : ℂ)) ∘ (fun y : Circle ↦ g * y)) x u :=
    (mvfderiv_comp_apply (I := 𝓡 1) (I' := 𝓡 1) (F := ℂ) (f := fun y : Circle ↦ g * y)
      (g := fun z : Circle ↦ (z : ℂ)) x hcoe hmul u).symm
  rw [step1, key]
  rw [mvfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 1) (F := ℂ)
      (f := fun z : Circle ↦ (z : ℂ)) (g := fun z : ℂ ↦ (g : ℂ) * z) x hmul2 hcoe' u]
  rw [mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hfderiv : fderiv ℝ (fun z : ℂ => (g : ℂ) * z) ((x : ℂ)) =
      (ContinuousLinearMap.mul ℝ ℂ) (g : ℂ) := by
    rw [show (fun z : ℂ => (g : ℂ) * z) = ⇑((ContinuousLinearMap.mul ℝ ℂ) (g : ℂ)) from by
      funext z; rw [ContinuousLinearMap.mul_apply']]
    exact ((ContinuousLinearMap.mul ℝ ℂ) (g : ℂ)).hasFDerivAt.fderiv
  rw [hfderiv, ContinuousLinearMap.mul_apply']
  rfl

/-- The round metric of the circle is left-invariant. -/
theorem circleMetric_isLeftInvariantMetric : IsLeftInvariantMetric circleMetric := by
  intro g x u v
  rw [circleMetric_inner, circleMetric_inner, mvfderiv_coe_mul_left g x u, mvfderiv_coe_mul_left g x v,
    inner_mul_mul]
  have hg : Complex.normSq (g : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  rw [hg, one_mul]

/-! ### The Riemannian connection of the round metric -/

/-- The connection of the circle induced by the embedding into the complex plane. -/
noncomputable def circleConnection : HessianConnection (𝓡 1) Circle :=
  (existsUnique_isInducedBy circleEmbedding.isImmersion).exists.choose

/-- The induced connection is induced by the embedding of the circle into the complex plane. -/
theorem circleConnection_isInducedBy :
    circleConnection.IsInducedBy (fun z : Circle ↦ (z : ℂ)) :=
  (existsUnique_isInducedBy circleEmbedding.isImmersion).exists.choose_spec

/-- The induced connection is the Riemannian connection of the round metric. -/
theorem circleConnection_isRiemannianConnection :
    circleConnection.IsRiemannianConnection circleMetric := by
  have hiso : IsIsometricEmbedding circleMetric (euclideanMetric ℂ) (fun z : Circle ↦ (z : ℂ)) :=
    ⟨circleEmbedding, circleMetric_isInducedMetric⟩
  exact ((IsIsometricEmbedding.isRiemannianConnection_iff hiso circleConnection).1).2
    circleConnection_isInducedBy

/-! ### The local drift of `e^{iW}` -/

/-- The local drift of the circle-valued process `e^{iW}`, in terms of the local drift of the real
process `W`, for the bridge drift `β W`. -/
theorem isLocalDrift_circleExp_beta {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsLocalDrift (flatConnection ℝ) 𝓕 P W (BridgeRegression.β W)) :
    IsLocalDrift circleConnection 𝓕 P (fun t ω ↦ Circle.exp (W t ω))
      (fun t ω ↦ BridgeRegression.β W t ω • CircleVersions.velocity (W t ω)) := by
  refine Kallenberg.Internal.StochasticGeometry.isLocalDrift_circleExp h𝓕 circleConnection_isInducedBy hW ?_
  intro t ω
  rw [map_smul, CircleVersions.mvfderiv_coe_velocity]

/-! ### The local diffusion rate of `e^{iW}` -/

/-- The velocity of `s ↦ e^{is}` is a unit vector of the round metric. -/
theorem circleMetric_velocity (r : ℝ) :
    circleMetric.inner (Circle.exp r) (CircleVersions.velocity r) (CircleVersions.velocity r) = 1 := by
  rw [circleMetric_inner, CircleVersions.mvfderiv_coe_velocity, real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I,
    Circle.norm_coe]
  norm_num

/-- The velocity of `s ↦ e^{is}` does not vanish. -/
theorem velocity_ne_zero (r : ℝ) : CircleVersions.velocity r ≠ 0 := by
  intro h
  have h1 := circleMetric_velocity r
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The trace of a bilinear form for the round metric is its value on the unit velocity. -/
theorem tr_circleMetric (r : ℝ)
    (b : TangentSpace (𝓡 1) (Circle.exp r) →L[ℝ] TangentSpace (𝓡 1) (Circle.exp r) →L[ℝ] ℝ) :
    TraceTensor.tr circleMetric (Circle.exp r) b = b (CircleVersions.velocity r) (CircleVersions.velocity r) := by
  let e : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (Circle.exp r)) :=
    FiniteDimensional.basisSingleton (Fin 1) (by exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (CircleVersions.velocity r) (velocity_ne_zero r)
  have he : ∀ i, e i = CircleVersions.velocity r := fun i ↦
    FiniteDimensional.basisSingleton_apply (Fin 1) (by exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (CircleVersions.velocity r) (velocity_ne_zero r) i
  rw [TraceTensor.apply, metricTrace_eq_sum circleMetric (Circle.exp r) e (fun i j ↦ ?_) b]
  · rw [Fin.sum_univ_one, he]
  · rw [he, he, circleMetric_velocity, ite_eq_left (Subsingleton.elim i j)]

/-- On the circle every bilinear form is the multiple of the round metric by its trace. -/
theorem eq_tr_smul_circleMetric (x : Circle) (b : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ) :
    b = TraceTensor.tr circleMetric x b • circleMetric.inner x := by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective x
  ext u v
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (K := ℝ) (V := TangentSpace (𝓡 1) (Circle.exp r))
    (by exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (velocity_ne_zero r) u
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (K := ℝ) (V := TangentSpace (𝓡 1) (Circle.exp r))
    (by exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (velocity_ne_zero r) v
  rw [tr_circleMetric]
  simp only [map_smul, smul_apply, smul_eq_mul, circleMetric_velocity]
  ring

/-- If the real semimartingale `W` has the bracket `t`, then the local diffusion rate of `e^{iW}` is
the trace of the round metric, that is, the square of the unit velocity. -/
theorem isLocalDiffusionRate_circleExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hWa : Adapted 𝓕 W)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hW : IsSemimartingaleCovariation 𝓕 P W W fun t _ ↦ (t : ℝ)) :
    IsLocalDiffusionRate (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (W t ω)) fun t ω ↦ TraceTensor.tr circleMetric (Circle.exp (W t ω)) := by
  have hρ : IsManifoldCovariation (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (W t ω)) circleMetric.toSmoothBilinearForm fun t _ ↦ (t : ℝ) :=
    Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_circleExp h𝓕 hW fun x u v ↦ circleMetric_inner x u v
  have hc (b : SmoothBilinearForm (𝓡 1) Circle) : Continuous fun r : ℝ ↦ TraceTensor.tr circleMetric (Circle.exp r) (b (Circle.exp r)) :=
    (TraceTensor.smooth circleMetric b).continuous.comp Circle.exp.continuous
  have hprog (b : SmoothBilinearForm (𝓡 1) Circle) :
      IsStronglyProgressive 𝓕 fun t ω ↦ TraceTensor.tr circleMetric (Circle.exp (W t ω)) (b (Circle.exp (W t ω))) := by
    have hs : StronglyAdapted 𝓕 fun t ω ↦ TraceTensor.tr circleMetric (Circle.exp (W t ω)) (b (Circle.exp (W t ω))) :=
      fun t ↦ ((hc b).measurable.comp (hWa t)).stronglyMeasurable
    exact hs.isStronglyProgressive_of_continuous fun ω ↦ (hc b).comp (hWc ω)
  refine ⟨hρ.isManifoldSemimartingale, fun t ω b b' h ↦ ?_, hprog, fun b ↦ .of_forall fun ω t ↦ ?_, fun b ↦ ?_⟩
  · rw [tr_circleMetric, tr_circleMetric, h]
  · have := Kallenberg.Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal
    have hi : IntegrableOn (fun s ↦ TraceTensor.tr circleMetric (Circle.exp (W s ω)) (b (Circle.exp (W s ω)))) (Set.Ioc 0 t)
        lebesgueNNReal :=
      ((hc b).comp (hWc ω)).integrableOn_Ioc
    exact hi.hasFiniteIntegral
  · let g : C^∞⟮𝓡 1, Circle; ℝ⟯ := ⟨fun x ↦ TraceTensor.tr circleMetric x (b x), TraceTensor.smooth circleMetric b⟩
    have hb : (fun x ↦ b x) = fun x ↦ g x • circleMetric.toSmoothBilinearForm x :=
      funext fun x ↦ eq_tr_smul_circleMetric x (b x)
    rw [hb]
    refine (Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_smul_iff h𝓕 hρ g _).2 ⟨fun t ↦ ?_, .of_forall fun ω t ↦ ?_⟩
    · exact (Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (hprog b) t).measurable
    · exact (Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral
        (V := fun t ω ↦ g (Circle.exp (W t ω))) t ω).symm

/-! ### The drift of the enlarged filtration is not invariant -/

/-- A property that holds at almost every time holds at some time of every nonempty interval. -/
private lemma exists_mem_Ioc_of_ae {p : ℝ≥0 → Prop} (hp : ∀ᵐ t ∂lebesgueNNReal, p t) {a b : ℝ≥0} (hab : a < b) :
    ∃ t ∈ Set.Ioc a b, p t := by
  by_contra! h
  have h0 : lebesgueNNReal (Set.Ioc a b) = 0 := measure_mono_null (fun t ht ↦ h t ht) (ae_iff.1 hp)
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, tsub_eq_zero_iff_le] at h0
  exact absurd (ENNReal.coe_le_coe.1 h0) hab.not_ge

/-- A left-invariant vector field that vanishes at one point vanishes everywhere. -/
private lemma leftInvariant_eq_zero_of_apply {a : ∀ x : Circle, TangentSpace (𝓡 1) x} (ha : IsLeftInvariantVectorField (𝓡 1) a)
    {x : Circle} (hx : a x = 0) (y : Circle) : a y = 0 := by
  have h : a (y * x⁻¹ * x) = 0 := by
    rw [← ha (y * x⁻¹) x, hx, map_zero]
  rwa [inv_mul_cancel_right] at h

/-- If the bridge drift along `e^{iW}` is a left-invariant field at almost every time, then the path
`W` has the same values at the times `0` and `1`. -/
private lemma eq_start_at_one_of_drift_leftInvariant {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hWc : Continuous fun t ↦ W t ω)
    {a : ∀ x : Circle, TangentSpace (𝓡 1) x} (ha : IsLeftInvariantVectorField (𝓡 1) a)
    (h : ∀ᵐ t ∂lebesgueNNReal, BridgeRegression.β W t ω • CircleVersions.velocity (W t ω) = a (Circle.exp (W t ω))) :
    W 1 ω = W 0 ω := by
  obtain ⟨t, ht, hta⟩ := exists_mem_Ioc_of_ae h (one_lt_two : (1 : ℝ≥0) < 2)
  rw [BridgeRegression.β, ite_eq_right ht.1.not_gt, zero_smul] at hta
  have h0 := leftInvariant_eq_zero_of_apply ha hta.symm
  by_contra hne
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), W s ω ≠ W 1 ω ∧ s < 1 :=
    ((hWc.tendsto 0).eventually_ne (Ne.symm hne) |>.and (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h1
  obtain ⟨s, hs, hsa⟩ := exists_mem_Ioc_of_ae h hu
  obtain ⟨hs1, hs2⟩ := hus hs
  rw [h0, smul_eq_zero_iff_left (velocity_ne_zero _), BridgeRegression.β, ite_eq_left hs2] at hsa
  have hs3 : (s : ℝ) < 1 := by exact_mod_cast hs2
  rcases div_eq_zero_iff.1 hsa with h2 | h2
  · exact hs1 (sub_eq_zero.1 h2).symm
  · linarith

/-- The values of a Brownian motion at the times `0` and `1` are not almost surely equal. -/
private lemma not_ae_eq_start_at_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) : ¬ ∀ᵐ ω ∂P, W 1 ω = W 0 ω := by
  intro h
  have hl := hW.hasLaw_sub 1 0
  have h1 : ∀ᵐ x ∂gaussianReal 0 (nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1), x = 0 := by
    rw [← hl.map_eq, ae_map_iff hl.aemeasurable measurableSet_eq]
    filter_upwards [h] with ω hω
    exact sub_eq_zero.2 hω
  have hv : nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1 ≠ 0 := by simp
  have : NullSingletonClass (gaussianReal 0 (nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1)) := nullSingletonClass_gaussianReal hv
  have h2 : ∀ᵐ x ∂gaussianReal 0 (nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1), x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {0} by ext; simp]
    exact measure_singleton 0
  obtain ⟨x, hx, hx'⟩ := (h1.and h2).exists
  exact hx' hx

end CircleEnlargement

open CircleEnlargement in
/-- A counterexample for [kallenberg2021], Theorem 35.25, (i) ⇒ (ii), when independence is measured
in the filtration induced by the process and the local rates are measured in a larger filtration. On
the circle, let `X = e^{iW}` for a real Brownian motion `W`, and enlarge the filtration by `W_1` at
time `0`. Then `X` is a Lévy process for its induced filtration. Its local drift for `t < 1` in the
enlarged filtration is `(W_1 - W_t) / (1 - t)` times the unit vector field. No left-invariant vector
field evaluated at `X_t` agrees with this drift almost surely for almost every time. -/
theorem exists_isContinuousLeftLevyProcess_induced_and_not_isLeftInvariantVectorField :
    ∃ (ρ : SmoothRiemannianMetric (𝓡 1) Circle) (D : HessianConnection (𝓡 1) Circle) (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → Circle) (hX : ∀ t, Measurable (X t)) (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace (𝓡 1) (X t ω))
      (C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace (𝓡 1) (X t ω) →L[ℝ] TangentSpace (𝓡 1) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ),
      IsLeftInvariantMetric ρ ∧ D.IsRiemannianConnection ρ ∧ IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsLocalDrift D 𝓕 P X A ∧
        IsLocalDiffusionRate (𝓡 1) 𝓕 P X C ∧ IsContinuousLeftLevyProcess X (Filtration.induced X hX) P ∧
          ¬ ∃ a : ∀ x : Circle, TangentSpace (𝓡 1) x, IsLeftInvariantVectorField (𝓡 1) a ∧ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) := by
  obtain ⟨Ω, m, P, 𝓕, 𝓗, W, hP, h𝓗r, h𝓗, hW, hWc, -, -, hdrift, hcov⟩ := EndpointDrift.example_space
  have hWa : Adapted 𝓗 W := by
    obtain ⟨M, V, hMV⟩ := hdrift.isManifoldSemimartingale.isContinuousSemimartingale ⟨id, contMDiff_id⟩
    exact hMV.adapted
  have hX : ∀ t, Measurable fun ω ↦ Circle.exp (W t ω) := fun t ↦
    Circle.exp.continuous.measurable.comp ((hWa t).mono (𝓗.le t) le_rfl)
  have hL := Kallenberg.Internal.StochasticGeometry.isContinuousLeftLevyProcess_circleExp hW
  refine ⟨circleMetric, circleConnection, Ω, m, P, 𝓗, fun t ω ↦ Circle.exp (W t ω), hX,
    fun t ω ↦ BridgeRegression.β W t ω • CircleVersions.velocity (W t ω), fun t ω ↦ TraceTensor.tr circleMetric (Circle.exp (W t ω)),
    circleMetric_isLeftInvariantMetric, circleConnection_isRiemannianConnection, hP, h𝓗r, h𝓗, isLocalDrift_circleExp_beta h𝓗 hdrift,
    isLocalDiffusionRate_circleExp h𝓗 hWa hWc hcov, ?_, ?_⟩
  · exact IsContinuousLeftLevyProcess_mono hL
      ((Kallenberg.Internal.Markov.Filtration_induced_le_iff hX).2 hL.hasFilteredIndepIncrements.adapted)
      ((Kallenberg.Internal.Markov.Filtration_induced_le_iff hX).1 le_rfl)
  · rintro ⟨a, ha, h⟩
    refine not_ae_eq_start_at_one hW.isBrownianReal.toIsPreBrownianReal ?_
    filter_upwards [h] with ω hω
    exact eq_start_at_one_of_drift_leftInvariant (hWc ω) ha hω

end Kallenberg.Internal.StochasticGeometry
