/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CircleFrame
public import Kallenberg.Internal.StochasticGeometry.CircleGeodesic
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.StochasticGeometry.ManifoldIntegrals
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Drift under the circle exponential

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The map `s ↦ e^{is}` from the line to the circle, as a bundled smooth map. -/
noncomputable def AngularDrift.expMap : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓡 1, Circle⟯ := ⟨Circle.exp, contMDiff_circleExp⟩

/-- There is an orthogonal retraction of the punctured plane onto the unit circle. -/
theorem AngularDrift.exists_isOrthogonalRetractionOn :
    ∃ π : ℂ → Circle, IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) {0}ᶜ π := by
  have h : ∀ z : ℂ, ∃ c : Circle, z ≠ 0 → (c : ℂ) = (‖z‖⁻¹ : ℝ) • z := fun z ↦ by
    by_cases hz : z = 0
    · exact ⟨1, fun h ↦ absurd hz h⟩
    · refine ⟨⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.2 ?_⟩, fun _ ↦ rfl⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  choose π hπ using h
  exact ⟨π, isOrthogonalRetractionOn_circle hπ⟩

/-- A tangent vector of the circle at `e^{ir}` whose image in `ℂ` is `c i e^{ir}` is `c` times the
velocity of `s ↦ e^{is}` at `r`. -/
theorem AngularDrift.eq_smul_velocity {r c : ℝ} {u : TangentSpace (𝓡 1) (Circle.exp r)}
    (hu : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (Circle.exp r) u = c • (Complex.I * (Circle.exp r : ℂ))) :
    u = c • CircleVersions.velocity r := by
  refine TangentLift.mvfderiv_injective isManifold_circle.2.2.2.2.isImmersion (Circle.exp r) ?_
  rw [hu, map_smul, CircleVersions.mvfderiv_coe_velocity]

/-- For a tangent vector `u` of the circle at `e^{ir}` whose image in `ℂ` is `c i e^{ir}`, the
number `df(u)` is the differential of `s ↦ f(e^{is})` at `r`, evaluated on `c`. -/
theorem AngularDrift.mvfderiv_apply (f : C^∞⟮𝓡 1, Circle; ℝ⟯) {r c : ℝ} {u : TangentSpace (𝓡 1) (Circle.exp r)}
    (hu : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (Circle.exp r) u = c • (Complex.I * (Circle.exp r : ℂ))) :
    mvfderiv (𝓡 1) f (Circle.exp r) u = mvfderiv 𝓘(ℝ, ℝ) (f.comp AngularDrift.expMap) r c := by
  rw [AngularDrift.eq_smul_velocity hu, map_smul, ← CircleVersions.deriv_comp_exp, mvfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := fun s : ℝ ↦ f (Circle.exp s)) c).symm

/-- For the connection induced on the circle by `ℂ`, the map `s ↦ e^{is}` is affine from the line
with the flat connection: the Hessian of `s ↦ f(e^{is})` is the pull-back of the Hessian of `f`. -/
theorem AngularDrift.isAffineMap_exp {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedBy fun z : Circle ↦ (z : ℂ)) :
    IsAffineMap (flatConnection ℝ) D AngularDrift.expMap := by
  obtain ⟨π, hπ⟩ := AngularDrift.exists_isOrthogonalRetractionOn
  have hD' := (HessianConnection_isInducedBy_iff_isInducedByEmbedding isManifold_circle.2.2.2.2 hπ D).1 hD
  have h := isGeodesicOn_circle hπ hD' 1 0
  simp only [one_mul, add_zero] at h
  exact fun f x ↦ h.2.2.2 f (f.comp AngularDrift.expMap) x (Set.mem_univ x) (.of_forall fun _ ↦ rfl)

section Drift

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsLocalDrift` on the circle: if the real process `Y` has the drift rate `a`, then
`e^{iY}` has the local drift `a ∂_θ`, for the connection induced by `ℂ`. -/
theorem isLocalDrift_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedBy fun z : Circle ↦ (z : ℂ))
    {Y a : ℝ≥0 → Ω → ℝ} (hY : IsLocalDrift (flatConnection ℝ) 𝓕 P Y a) {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace (𝓡 1) (Circle.exp (Y t ω))}
    (hA : ∀ t ω, mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (Y t ω)) (A t ω) = a t ω • (Complex.I * (Circle.exp (Y t ω) : ℂ))) :
    IsLocalDrift D 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) A := by
  have hd : ∀ (f : C^∞⟮𝓡 1, Circle; ℝ⟯) t ω, mvfderiv (𝓡 1) f (Circle.exp (Y t ω)) (A t ω) =
      mvfderiv 𝓘(ℝ, ℝ) (f.comp AngularDrift.expMap) (Y t ω) (a t ω) := fun f t ω ↦ AngularDrift.mvfderiv_apply f (hA t ω)
  obtain ⟨hX, hV⟩ := Kallenberg.isManifoldCovariation_pullback_iff h𝓕 hY.isManifoldSemimartingale AngularDrift.expMap
  refine ⟨hX, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · simp only [hd]
    exact hY.isStronglyProgressive (f.comp AngularDrift.expMap)
  · simp only [hd]
    exact hY.lintegral_lt_top (f.comp AngularDrift.expMap)
  · obtain ⟨V, h1, h2⟩ := hY.exists_covariation (f.comp AngularDrift.expMap)
    refine ⟨V, (hV (D.hessian f) V).1 ?_, ?_⟩
    · rwa [funext (AngularDrift.isAffineMap_exp hD f)] at h1
    · simp only [hd]
      exact h2

end Drift

end Kallenberg.Internal.StochasticGeometry
