/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticGeometry.AffineTests
public import Kallenberg.Internal.StochasticGeometry.AngularDrift
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
-- opened for the private lemma `inner_velocity`
import all Kallenberg.Internal.StochasticGeometry.CircleVersions
public import Kallenberg.Internal.StochasticGeometry.IsometricHessian
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Brownian rotation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- A continuous linear map between normed spaces is affine for the flat connections. -/
theorem CircleBrownian.isAffineMap_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) : IsAffineMap (flatConnection F) (flatConnection G) ⟨L, L.contDiff.contMDiff⟩ := by
  intro f x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : iteratedFDeriv ℝ 2 (f ∘ L) x = (iteratedFDeriv ℝ 2 f (L x)).compContinuousLinearMap fun _ ↦ L :=
    L.iteratedFDeriv_comp_right (f.contMDiff.contDiff (n := ∞)) x (by simp)
  have h2 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) L x : F →L[ℝ] G) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  refine (flatConnection_hessian_apply _ x u v).trans ?_
  change iteratedFDeriv ℝ 2 (f ∘ L) x ![u, v] = (flatConnection G).hessian f (L x) ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) L x : F →L[ℝ] G) u)
    ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) L x : F →L[ℝ] G) v)
  rw [h1, h2]
  refine Eq.trans ?_ (flatConnection_hessian_apply f (L x) (L u) (L v)).symm
  refine (ContinuousMultilinearMap.compContinuousLinearMap_apply _ _ _).trans
    (congrArg (iteratedFDeriv ℝ 2 f (L x)) (funext fun i ↦ ?_))
  fin_cases i <;> rfl

/-- For the metric induced by `ℂ`, the squared norm of the gradient of `f` at `e^{ir}` is the square
of the derivative of `s ↦ f(e^{is})` at `r`. -/
theorem CircleBrownian.inner_metricGradient_self {ρ : SmoothRiemannianMetric (𝓡 1) Circle}
    (hρ : ∀ x u v, ρ.inner x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v))
    (f : C^∞⟮𝓡 1, Circle; ℝ⟯) (r : ℝ) :
    ρ.inner (Circle.exp r) (metricGradient ρ f (Circle.exp r)) (metricGradient ρ f (Circle.exp r)) =
      deriv (fun s : ℝ ↦ f (Circle.exp s)) r * deriv (fun s : ℝ ↦ f (Circle.exp s)) r := by
  have h1 : ρ.inner (Circle.exp r) (CircleVersions.velocity r) (CircleVersions.velocity r) = 1 := by
    rw [hρ, CircleVersions.mvfderiv_coe_velocity, inner_velocity]
  have h0 : CircleVersions.velocity r ≠ 0 := fun h ↦ by
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) (Circle.exp r)) = 1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (CircleVersions.velocity r) h0).1 hdim (metricGradient ρ f (Circle.exp r))
  have h2 := (eq_metricGradient_iff ρ f (Circle.exp r) _).1 rfl (CircleVersions.velocity r)
  rw [CircleVersions.deriv_comp_exp, ← h2, ← hc]
  simp only [map_smul, smul_apply, h1, smul_eq_mul, mul_one]

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A real continuous local martingale is a martingale for the flat connection of the line. -/
theorem CircleBrownian.isConnectionMartingale_real [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) : IsConnectionMartingale (flatConnection ℝ) 𝓕 P M := by
  let J : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have h1 : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ J (M t ω) :=
    ⟨isLocalMartingale_comp_continuousLinearMap hM.toIsLocalMartingale J, hM.continuous.mono fun _ h ↦ J.continuous.comp h⟩
  exact AffineTests.isConnectionMartingale_comp
    (CircleBrownian.isAffineMap_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0))
    ((isConnectionMartingale_flatConnection_iff h𝓕).2 h1)

/-- For a real continuous local martingale `M`, the process `e^{iM}` is a martingale in the circle,
for the connection induced by `ℂ`. -/
theorem CircleBrownian.isConnectionMartingale_exp [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection (𝓡 1) Circle}
    (hD : D.IsInducedBy fun z : Circle ↦ (z : ℂ)) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsConnectionMartingale D 𝓕 P fun t ω ↦ Circle.exp (M t ω) :=
  AffineTests.isConnectionMartingale_comp (AngularDrift.isAffineMap_exp hD) (CircleBrownian.isConnectionMartingale_real h𝓕 hM)

/-- For a real continuous local martingale `M`, the process `e^{iM}` is an isotropic martingale in
the circle, with the metric induced by `ℂ`. -/
theorem CircleBrownian.isIsotropicMartingale_exp [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric (𝓡 1) Circle}
    (hρ : ∀ x u v, ρ.inner x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v))
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedBy fun z : Circle ↦ (z : ℂ)) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) : IsIsotropicMartingale ρ D 𝓕 P fun t ω ↦ Circle.exp (M t ω) := by
  have hX := CircleBrownian.isConnectionMartingale_exp h𝓕 hD hM
  refine ⟨hX, fun f g hfg ↦ ?_⟩
  have hY : IsContinuousSemimartingale 𝓕 P M := ⟨M, _, isContinuousSemimartingaleDecomposition_self hM⟩
  have hs := fun q : C^∞⟮𝓡 1, Circle; ℝ⟯ ↦ hX.isManifoldSemimartingale.isContinuousSemimartingale q
  obtain ⟨C, hC⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hY hY).1
  obtain ⟨Cf, hCf⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 (hs f) (hs f)).1
  obtain ⟨Cg, hCg⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 (hs g) (hs g)).1
  have hf := CircleVersions.covariation_comp_comp h𝓕 hC (CircleVersions.contDiff_comp_exp f) (CircleVersions.contDiff_comp_exp f) hCf
  have hg := CircleVersions.covariation_comp_comp h𝓕 hC (CircleVersions.contDiff_comp_exp g) (CircleVersions.contDiff_comp_exp g) hCg
  have he : ∀ r : ℝ, deriv (fun s : ℝ ↦ f (Circle.exp s)) r * deriv (fun s : ℝ ↦ f (Circle.exp s)) r =
      deriv (fun s : ℝ ↦ g (Circle.exp s)) r * deriv (fun s : ℝ ↦ g (Circle.exp s)) r := fun r ↦ by
    rw [← CircleBrownian.inner_metricGradient_self hρ f r, ← CircleBrownian.inner_metricGradient_self hρ g r]
    exact hfg (Circle.exp r)
  simp only [he] at hf
  exact ⟨Cf, hCf, isSemimartingaleCovariation_congr h𝓕 hCg (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (hg.trans hf.symm)⟩

/-- Check of `IsManifoldBrownianMotion` on the circle, with the metric induced by `ℂ`: if `B` is a
real Brownian motion, then `e^{iB}` is a Brownian motion in the circle. -/
theorem isManifoldBrownianMotion_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric (𝓡 1) Circle}
    (hρ : ∀ x u v, ρ.inner x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v))
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsRiemannianConnection ρ) {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    IsManifoldBrownianMotion ρ D 𝓕 P fun t ω ↦ Circle.exp (B t ω) := by
  have hP : IsProbabilityMeasure P := (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hM, hV⟩ := isCovariation_brownian hB.isBrownianReal hB.hasIndepFutureIncrements
  have hφ : IsIsometricEmbedding ρ (euclideanMetric ℂ) fun z : Circle ↦ (z : ℂ) :=
    ⟨isManifold_circle.2.2.2.2, fun x ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ hρ x u v⟩
  have hD' : D.IsInducedBy fun z : Circle ↦ (z : ℂ) := (IsIsometricEmbedding_isRiemannianConnection_iff hφ D).1.1 hD
  have hd := isContinuousSemimartingaleDecomposition_self hM
  refine ⟨CircleBrownian.isIsotropicMartingale_exp h𝓕 hρ hD' hM, ?_⟩
  have h := isManifoldCovariation_circleExp h𝓕 ((isSemimartingaleCovariation_iff h𝓕 hd hd _).2 hV) hρ
  simpa only [finrank_euclideanSpace_fin, Nat.cast_one, one_mul] using h

end Processes

end Kallenberg.Internal.StochasticGeometry
