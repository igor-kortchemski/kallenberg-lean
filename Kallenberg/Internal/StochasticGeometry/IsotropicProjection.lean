/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.CorrectedDrift
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.IsometricHessian
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
public import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.StochasticGeometry.ManifoldIntegrals
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Auxiliary results: Isotropic projections

Contractions in the ambient orthonormal basis give the formulas used in
`Kallenberg.StochasticGeometry.ProjectedCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Contractions in the ambient orthonormal basis -/

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

omit [BoundarylessManifold I S] in
/-- For an isometric immersion in `ℝ^n`, the squares of the numbers `df(Π e_i)` have the sum
`ρ(grad f, grad f)`. -/
theorem IsotropicProjection.sum_sq_mvfderiv [FiniteDimensional ℝ E] {ρ : SmoothRiemannianMetric I S}
    (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hρ : IsInducedMetric ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) (f : S → ℝ) (x : S) :
    ∑ i, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) *
      mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) = ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) := by
  rw [IsometricHessian.inner_eq hρ, ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, ← IsometricHessian.inner_gradient hφ hρ, real_inner_comm (EuclideanSpace.single i (1 : ℝ))]

omit [BoundarylessManifold I S] in
/-- For an isometric immersion in `ℝ^n`, the numbers `ρ(Π e_i, Π e_i)` have the sum `d`, the
dimension of the manifold: it is the trace of the projection onto the tangent space. -/
theorem IsotropicProjection.sum_inner_tangentialProjection [FiniteDimensional ℝ E] {ρ : SmoothRiemannianMetric I S}
    (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hρ : IsInducedMetric ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) (x : S) :
    ∑ i, ρ.inner x (tangentialProjection I φ x (EuclideanSpace.single i 1)) (tangentialProjection I φ x (EuclideanSpace.single i 1)) =
      Module.finrank ℝ E := by
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (mvfderiv I φ x).toLinearMap
  let Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E := (tangentialProjection I φ x).toLinearMap
  have hQL : Q ∘ₗ L = LinearMap.id := LinearMap.ext fun u ↦ (mvfderiv_tangentialProjection hφ x).2 u
  have h := LinearMap.trace_eq_sum_inner (L ∘ₗ Q) (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [LinearMap.trace_comp_comm', hQL, LinearMap.trace_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsometricHessian.inner_eq hρ, TangentLift.inner_mvfderiv_tangentialProjection hφ, EuclideanSpace.basisFun_apply]
  rfl

end Contraction

/-! ### Diagonal integrators -/

section Diagonal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}

/-- The matrix of processes with `C` on the diagonal and `0` elsewhere: the covariations of an
isotropic local martingale with rate process `C`. -/
noncomputable def IsotropicProjection.diagonal (n : ℕ) (C : ℝ≥0 → Ω → ℝ) (i j : Fin n) : ℝ≥0 → Ω → ℝ :=
  if i = j then C else fun _ _ ↦ 0

/-- Stopping the entries of a diagonal matrix of processes is stopping the diagonal. -/
theorem IsotropicProjection.stoppedProcess_diagonal (C : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (i j : Fin n) :
    stoppedProcess (IsotropicProjection.diagonal n C i j) σ = IsotropicProjection.diagonal n (stoppedProcess C σ) i j := by
  unfold IsotropicProjection.diagonal
  split_ifs <;> rfl

/-- A double sum of integrals for diagonal integrators is one integral of the diagonal sum of the
integrands. For `n = 0` nothing is asked of `C`. -/
theorem IsotropicProjection.sum_integral_diagonal {C : ℝ≥0 → Ω → ℝ}
    (hC : Nonempty (Fin n) → ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hCv : Nonempty (Fin n) → HasLocallyFiniteVariation P C) {v : Fin n → Fin n → ℝ≥0 → Ω → ℝ} (hv : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ v i i t ω) :
    Indistinguishable P (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral (v i j) (IsotropicProjection.diagonal n C i j) t ω)
      (finiteVariationIntegral (fun s ω ↦ ∑ i, v i i s ω) C) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · refine .of_forall fun ω t ↦ ?_
    simp [finiteVariationIntegral, pathIntegral]
  filter_upwards [hC ⟨i₀⟩, hCv ⟨i₀⟩, ae_all_iff.2 hv] with ω h1 h2 h3 t
  let _ := isLocallyFiniteMeasure_pathVariationMeasure fun t ↦ C t ω
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (pathIntegral_finset_sum Finset.univ h2 h1.isRightContinuous fun i _ ↦ (h3 i).integrableOn_Ioc).symm
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · simp only [IsotropicProjection.diagonal, ite_true]
    rfl
  · simp only [IsotropicProjection.diagonal, ite_eq_right hj.symm]
    exact Internal.Semimartingales.pathIntegral_const_integrator _ 0 t

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The covariations of the coordinates of an isotropic local martingale with rate process `C` are
the entries of the diagonal matrix. -/
theorem IsotropicProjection.isSemimartingaleCovariation_diagonal (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C) (i j : Fin n) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (IsotropicProjection.diagonal n C i j) := by
  have h := (Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hX.isContinuousLocalMartingale
  refine Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation (h i) (h j) ?_
  unfold IsotropicProjection.diagonal
  split_ifs with hij
  · subst hij
    exact hX.isCovariation_self i
  · exact hX.isCovariation_of_ne i j hij

end Diagonal

/-! ### The projection of an isotropic local martingale -/

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

/-- The covariations of a solution `Y` of the projection equation driven by an isotropic local
martingale with rate process `C`: at the times `σ` of one announcing sequence,
`b[Y^σ] = ∫ ∑ i, b(Π_Y e_i, Π_Y e_i) dC^σ` for every smooth bilinear form `b`. -/
theorem IsotropicProjection.bracket (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ (k : ℕ) (b : SmoothBilinearForm I S), ∃ V : ℝ≥0 → Ω → ℝ,
      IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) b V ∧ Indistinguishable P V (finiteVariationIntegral
        (fun s ω ↦ ∑ i, b (stoppedProcess Y (σ k) s ω) (tangentialProjection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1))
          (tangentialProjection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1))) (stoppedProcess C (σ k))) := by
  obtain ⟨h0, σ, hσ, h⟩ := hY
  refine ⟨σ, hσ, fun k b ↦ ?_⟩
  obtain ⟨J, hj, hr⟩ := h k
  have hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ stoppedProcess X (σ k) t ω i) (fun t ω ↦ stoppedProcess X (σ k) t ω j)
      (IsotropicProjection.diagonal n (stoppedProcess C (σ k)) i j) := fun i j ↦ by
    rw [← IsotropicProjection.stoppedProcess_diagonal]
    exact IsSemimartingaleCovariation.stoppedProcess h𝓕 (IsotropicProjection.isSemimartingaleCovariation_diagonal h𝓕 hX i j) (hσ.isStoppingTime k)
  have hV := ProjectedBracket.contract (X := stoppedProcess X (σ k)) (Y := stoppedProcess Y (σ k)) (J := J) h𝓕 hφ
    (by simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0) hj
    (by simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr) hK b
  refine ⟨_, hV, ?_⟩
  have hd : ∀ i : Fin n, IsotropicProjection.diagonal n (stoppedProcess C (σ k)) i i = stoppedProcess C (σ k) := fun i ↦ ite_eq_left rfl
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  obtain ⟨a, ha, -⟩ := SmoothProjection.expand hφ.isImmersion b
  refine IsotropicProjection.sum_integral_diagonal
    (v := fun i j s ω ↦ b (stoppedProcess Y (σ k) s ω) (tangentialProjection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1))
      (tangentialProjection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single j 1)))
    (fun h ↦ hd h.some ▸ StochasticEquations.IsSemimartingaleCovariation.continuous (hK h.some h.some))
    (fun h ↦ hd h.some ▸ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK h.some h.some)) fun i ↦ ?_
  simp only [← ha]
  exact FiniteBracket.continuous_comp hV.isManifoldSemimartingale (a i i)

/-- The projection of an isotropic local martingale onto a submanifold is a martingale for the
induced connection, up to its lifetime. -/
theorem IsotropicProjection.isConnectionMartingaleBefore (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C)
    (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) : IsConnectionMartingaleBefore D 𝓕 P ζ Y := by
  have hK := IsotropicProjection.isSemimartingaleCovariation_diagonal h𝓕 hX
  obtain ⟨σ, hσ, h⟩ := (IsStratonovichProjectionBefore_exists_covariation_of_isContinuousLocalMartingale h𝓕 hφ hD
    hX.isContinuousLocalMartingale hK hY).1
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  refine ⟨σ, hσ, fun k ↦ ⟨(h k 0).choose_spec.1.isManifoldSemimartingale, fun f ↦ ?_⟩⟩
  obtain ⟨V, hV, hM⟩ := h k f
  refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM ?_⟩
  have hd : ∀ i : Fin n, IsotropicProjection.diagonal n C i i = C := fun i ↦ ite_eq_left rfl
  have hC : Nonempty (Fin n) → ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess C (σ k) t ω := fun h ↦ by
    have := StochasticEquations.IsSemimartingaleCovariation.continuous (hK h.some h.some)
    rw [hd h.some] at this
    exact this.mono fun ω hω ↦ continuous_stoppedProcess hω _
  have hCv : Nonempty (Fin n) → HasLocallyFiniteVariation P (stoppedProcess C (σ k)) := fun h ↦ by
    have := StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK h.some h.some)
    rw [hd h.some] at this
    exact this.mono fun ω hω ↦ locallyBoundedVariationOn_stoppedProcess hω _
  filter_upwards [IsotropicProjection.sum_integral_diagonal hC hCv
    (v := fun i j s ω ↦ mvfderiv I f (stoppedProcess Y (σ k) s ω)
      (tangentialCorrection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
    fun i ↦ FiniteBracket.continuous_comp hV.isManifoldSemimartingale
      ⟨_, ProjectionTrace.smoothCorrection hφ.isImmersion (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) f⟩] with ω hω t
  simp only [IsotropicProjection.stoppedProcess_diagonal]
  rw [hω t]
  simp [finiteVariationIntegral, ← map_sum, (tangentialCorrection_eq_zero hφ.isImmersion _).2.2, pathIntegral]

/-- At the times of one announcing sequence, the projection of an isotropic local martingale with
rate process `C` onto an isometrically embedded manifold of dimension `d` is an isotropic
martingale, and its metric covariation is `d · C`, stopped at the same time. -/
theorem IsotropicProjection.sameStops [FiniteDimensional ℝ E] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    (hφ : IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ k, IsIsotropicMartingale ρ D 𝓕 P (stoppedProcess Y (σ k)) ∧
      IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) ρ.inner (stoppedProcess (fun t ω ↦ Module.finrank ℝ E * C t ω) (σ k)) := by
  have he := hφ.isSmoothEmbedding
  have hi := he.isImmersion
  have hρ := hφ.isInducedMetric
  obtain ⟨_, _⟩ := Kallenberg.t2Space_and_secondCountableTopology_of_isSmoothEmbedding I he
  obtain ⟨σ, hσ, hb⟩ := IsotropicProjection.bracket h𝓕 he hX hY
  have hM := (BeforeCriterion.changeStops h𝓕 hσ).1 (IsotropicProjection.isConnectionMartingaleBefore h𝓕 he
    ((IsIsometricEmbedding_isRiemannianConnection_iff hφ D).1.1 hD) hX hY)
  refine ⟨σ, hσ, fun k ↦ ⟨⟨hM k, fun f g hfg ↦ ?_⟩, ?_⟩⟩
  · -- the two brackets are the integral of the squared norm of the gradient
    have key : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ V, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (stoppedProcess Y (σ k) t ω))
        (fun t ω ↦ f (stoppedProcess Y (σ k) t ω)) V ∧ Indistinguishable P V (finiteVariationIntegral (fun s ω ↦
          ρ.inner (stoppedProcess Y (σ k) s ω) (metricGradient ρ f (stoppedProcess Y (σ k) s ω)) (metricGradient ρ f (stoppedProcess Y (σ k) s ω)))
            (stoppedProcess C (σ k))) := by
      intro f
      obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
      obtain ⟨b, hbα⟩ := exists_smoothBilinearForm_eq_tensorForm α α
      have hbf : ∀ (x : S) (u v : TangentSpace I x), b x u v = mvfderiv I f x u * mvfderiv I f x v := fun x u v ↦ by
        rw [(hbα x).2, hα]
      have hbt : (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
          tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I f x := by
        funext x
        ext u v
        exact hbf x u v
      obtain ⟨V, hV, hVe⟩ := hb k b
      refine ⟨V, (isManifoldCovariation_tensorForm_iff h𝓕 hV.isManifoldSemimartingale f f V).1 (hbt ▸ hV), ?_⟩
      simpa only [hbf, IsotropicProjection.sum_sq_mvfderiv hi hρ] using hVe
    obtain ⟨V, hV, hVe⟩ := key f
    obtain ⟨W, hW, hWe⟩ := key g
    refine ⟨V, hV, isSemimartingaleCovariation_congr h𝓕 hW (.refl P _) (.refl P _) (hWe.trans ?_)⟩
    simp only [← hfg]
    exact hVe.symm
  · -- the metric covariation is the integral of the trace of the projection
    obtain ⟨V, hV, hVe⟩ := hb k ρ.toSmoothBilinearForm
    have hsum : ∀ x : S, ∑ i, ρ.toSmoothBilinearForm x (tangentialProjection I φ x (EuclideanSpace.single i 1))
        (tangentialProjection I φ x (EuclideanSpace.single i 1)) = Module.finrank ℝ E := IsotropicProjection.sum_inner_tangentialProjection hi hρ
    simp only [hsum] at hVe
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · -- the manifold has dimension `0`
      have hE : (Module.finrank ℝ E : ℝ) = 0 := by
        rw [← hsum (Y 0 P.nonempty_of_neZero.some), Finset.univ_eq_empty, Finset.sum_empty]
      simp only [hE, zero_mul] at hVe ⊢
      refine FiniteBracket.congr hV (fun _ ↦ measurable_const) ?_
      filter_upwards [hVe] with ω hω t
      rw [hω t]
      simp [finiteVariationIntegral, pathIntegral, stoppedProcess]
    · have hC := IsSemimartingaleCovariation.stoppedProcess h𝓕 (IsotropicProjection.isSemimartingaleCovariation_diagonal h𝓕 hX i₀ i₀) (hσ.isStoppingTime k)
      rw [show IsotropicProjection.diagonal n C i₀ i₀ = C from ite_eq_left rfl] at hC
      refine FiniteBracket.congr hV (fun t ↦ (StochasticEquations.IsSemimartingaleCovariation.adapted hC t).const_mul _) ?_
      filter_upwards [hVe, StochasticEquations.IsSemimartingaleCovariation.continuous hC,
        StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC, StochasticEquations.IsSemimartingaleCovariation.zero_time hC]
        with ω h1 h2 h3 h4 t
      have h5 := pathIntegral_const_mul (Module.finrank ℝ E) (fun _ ↦ 1) (fun s ↦ stoppedProcess C (σ k) s ω) t
      rw [Internal.Semimartingales.pathIntegral_one h3 h2.isRightContinuous, h4, sub_zero] at h5
      simp only [mul_one] at h5
      exact ((h1 t).trans h5).symm

/-- [kallenberg2021], Lemma 35.3 (iii): the projection `Y` of an isotropic local martingale `X`,
with rate process `C`, is an isotropic martingale in `S` up to its lifetime, for the induced metric
and its Riemannian connection. It has the same rate: `ρ[Y] = d · C`, where `d` is the dimension of
`S`. -/
theorem IsStratonovichProjectionBefore_isIsotropicMartingaleBefore [FiniteDimensional ℝ E] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    (hφ : IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    IsIsotropicMartingaleBefore ρ D 𝓕 P ζ Y ∧ ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧
      ∀ k, IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) ρ.inner (stoppedProcess (fun t ω ↦ Module.finrank ℝ E * C t ω) (σ k)) := by
  obtain ⟨σ, hσ, h⟩ := IsotropicProjection.sameStops h𝓕 hφ hD hX hY
  exact ⟨⟨σ, hσ, fun k ↦ (h k).1⟩, σ, hσ, fun k ↦ (h k).2⟩

end Projection

end Kallenberg.Internal.StochasticGeometry
