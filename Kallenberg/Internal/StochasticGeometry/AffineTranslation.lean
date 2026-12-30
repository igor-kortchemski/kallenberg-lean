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
public import Kallenberg.Internal.StochasticGeometry.InvariantFrame
import Kallenberg.Internal.StochasticGeometry.GradientField
import Kallenberg.Internal.StochasticGeometry.LieTensor
import Kallenberg.Internal.StochasticGeometry.MetricPairing
import Kallenberg.Internal.StochasticGeometry.PositiveMetric

/-! # Auxiliary results: Translation preserves the connection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The smooth map `x ↦ g * x`, as an element of `C^∞⟮I, G; I, G⟯`. -/
private abbrev leftMulMap [LieGroup I ∞ G] (g : G) : C^∞⟮I, G; I, G⟯ :=
  ⟨(g * ·), contMDiff_mul_left (I := I) (n := ∞) (a := g)⟩

/-- The derivative of left multiplication by `g` has a two-sided inverse: the derivative of left
multiplication by `g⁻¹` at `g * x`. -/
private lemma mfderiv_mul_left_comp_inv [LieGroup I ∞ G] (g x : G) :
    (mfderiv I I (fun y => g * y) x).comp (mfderiv I I (fun y => g⁻¹ * y) (g * x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (g * x)) := by
  have hfun : (fun y => g * y) ∘ (fun y => g⁻¹ * y) = id := by funext y; simp
  have hA : mfderiv I I ((fun y => g * y) ∘ (fun y => g⁻¹ * y)) (g * x) =
      ContinuousLinearMap.id ℝ (TangentSpace I (g * x)) := by
    rw [hfun, mfderiv_id]
  have hg : MDifferentiableAt I I (fun y => g * y) ((fun y => g⁻¹ * y) (g * x)) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I I (fun y => g⁻¹ * y) (g * x) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g⁻¹)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (g * x) (I := I) (I' := I) (I'' := I)
    (f := fun y => g⁻¹ * y) (g := fun y => g * y) hg hf
  have hpt : g⁻¹ * (g * x) = x := inv_mul_cancel_left g x
  rw [hpt] at hcomp
  exact hcomp.symm.trans hA

/-- The inverse composition: the derivative of left multiplication by `g⁻¹` at `g * x` composed
with the derivative of left multiplication by `g` at `x` is the identity. -/
private lemma mfderiv_inv_mul_left_comp [LieGroup I ∞ G] (g x : G) :
    (mfderiv I I (fun y => g⁻¹ * y) (g * x)).comp (mfderiv I I (fun y => g * y) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hfun : (fun y => g⁻¹ * y) ∘ (fun y => g * y) = id := by funext y; simp
  have hA : mfderiv I I ((fun y => g⁻¹ * y) ∘ (fun y => g * y)) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [hfun, mfderiv_id]
  have hg : MDifferentiableAt I I (fun y => g⁻¹ * y) ((fun y => g * y) x) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g⁻¹)).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I I (fun y => g * y) x :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x (I := I) (I' := I) (I'' := I)
    (f := fun y => g * y) (g := fun y => g⁻¹ * y) hg hf
  exact hcomp.symm.trans hA

/-- Left multiplication by `g` is a local diffeomorphism, so its derivative is invertible. -/
private lemma isInvertible_mfderiv_mul_left [LieGroup I ∞ G] (g x : G) :
    (mfderiv I I (fun y => g * y) x).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (mfderiv_mul_left_comp_inv g x) (mfderiv_inv_mul_left_comp g x)

/-- The inverse of the derivative of left multiplication by `g` at `x` is the derivative of left
multiplication by `g⁻¹` at `g * x`. -/
private lemma inverse_mfderiv_mul_left' [LieGroup I ∞ G] (g x : G) :
    (mfderiv I I (fun y => g * y) x).inverse = mfderiv I I (fun y => g⁻¹ * y) (g * x) :=
  ContinuousLinearMap.inverse_eq (mfderiv_mul_left_comp_inv g x) (mfderiv_inv_mul_left_comp g x)

/-- The pull-back of a bilinear form by a map applied to two tangent vectors. -/
private lemma pullbackBilinearForm_apply {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [TopologicalSpace S'] [ChartedSpace H S'] {I' : ModelWithCorners ℝ E H}
    (φ : S → S') (b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (x : S)
    (u v : TangentSpace I x) :
    pullbackBilinearForm I I' φ b x u v =
      b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v) := by
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]

/-- Left translations preserve the metric gradient: the derivative of left multiplication by `g`
sends `grad(f ∘ L_g)` at `x` to `grad f` at `g * x`. -/
private lemma metricGradient_comp_mul_left [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ) (g : G)
    (f : C^∞⟮I, G; ℝ⟯) (x : G) :
    mfderiv I I (fun y => g * y) x (metricGradient ρ (f.comp (leftMulMap g)) x) =
      metricGradient ρ f (g * x) := by
  let φ : C^∞⟮I, G; I, G⟯ := leftMulMap g
  let dL : TangentSpace I x →L[ℝ] TangentSpace I (g * x) := mfderiv I I (fun y => g * y) x
  let dL' : TangentSpace I (g * x) →L[ℝ] TangentSpace I x :=
    mfderiv I I (fun y => g⁻¹ * y) (g * x)
  have hInv : dL.IsInvertible := isInvertible_mfderiv_mul_left g x
  have hdL' : ∀ w, dL (dL' w) = w := by
    intro w
    have h := hInv.inverse_apply_eq (x := dL' w) (y := w)
    rw [show dL.inverse = dL' from inverse_mfderiv_mul_left' g x] at h
    exact (h.mp rfl).symm
  rw [eq_metricGradient_iff]
  intro w
  calc
    ρ.inner (g * x) (dL (metricGradient ρ (f.comp φ) x)) w
        = ρ.inner (g * x) (dL (metricGradient ρ (f.comp φ) x)) (dL (dL' w)) := by
          rw [hdL']
    _ = ρ.inner x (metricGradient ρ (f.comp φ) x) (dL' w) :=
          hρ g x (metricGradient ρ (f.comp φ) x) (dL' w)
    _ = mvfderiv I (f.comp φ) x (dL' w) :=
          MetricPairing.inner_metricGradient ρ (f.comp φ) x (dL' w)
    _ = mvfderiv I f (g * x) (dL (dL' w)) := by
          have hcomp := mvfderiv_comp_apply (I := I) (I' := I)
            (f := fun y => g * y) (g := (f : G → ℝ)) x
            ((f.contMDiff (g * x)).mdifferentiableAt (by simp))
            ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp))
            (dL' w)
          have hfun_comp : (⇑(f.comp φ) : G → ℝ) = (f : G → ℝ) ∘ (fun y => g * y) := rfl
          rw [hfun_comp]
          simpa [dL] using hcomp
    _ = mvfderiv I f (g * x) w := by rw [hdL']

/-- Every tangent vector at `x` is the gradient at `x` of the composite `f ∘ L_g` of a smooth
function with left multiplication by `g`. -/
private lemma exists_metricGradient_comp_mul_left [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    [BoundarylessManifold I G] [T2Space G]
    {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ) (g x : G)
    (u : TangentSpace I x) :
    ∃ f : C^∞⟮I, G; ℝ⟯, metricGradient ρ (f.comp (leftMulMap g)) x = u := by
  obtain ⟨f, hf⟩ := MetricPairing.exists_metricGradient_eq ρ (g * x)
    (mfderiv I I (fun y => g * y) x u)
  refine ⟨f, ?_⟩
  have hgrad := metricGradient_comp_mul_left hρ g f x
  have hInj : Function.Injective (mfderiv I I (fun y => g * y) x) := by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_mul_left (I := I) (g := g) (x := x)
    rw [← he]
    exact e.injective
  apply hInj
  rw [hgrad, hf]

/-- The defect of affineness of left translation: the difference between `∇(f ∘ L_g)` and the
pull-back of `∇f` by `L_g`. -/
private noncomputable def defect [LieGroup I ∞ G] (D : HessianConnection I G) (g : G)
    (f : C^∞⟮I, G; ℝ⟯) (x : G) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  D.hessian (f.comp (leftMulMap g)) x -
    pullbackBilinearForm I I (fun y => g * y) (fun y => D.hessian f y) x

/-- Evaluation of the defect on two tangent vectors. -/
private lemma defect_apply [LieGroup I ∞ G] (D : HessianConnection I G) (g : G)
    (f : C^∞⟮I, G; ℝ⟯) (x : G) (u v : TangentSpace I x) :
    defect D g f x u v =
      D.hessian (f.comp (leftMulMap g)) x u v -
        D.hessian f (g * x) (mfderiv I I (fun y => g * y) x u)
          (mfderiv I I (fun y => g * y) x v) := by
  simp only [defect, sub_apply, pullbackBilinearForm_apply]

/-- The defect is symmetric in its two tangent-vector arguments. -/
private lemma defect_symm [LieGroup I ∞ G] (D : HessianConnection I G) (g : G)
    (f : C^∞⟮I, G; ℝ⟯) (x : G) (u v : TangentSpace I x) :
    defect D g f x u v = defect D g f x v u := by
  rw [defect_apply, defect_apply, D.symm (f.comp (leftMulMap g)) x u v,
    D.symm f (g * x) (mfderiv I I (fun y => g * y) x u) (mfderiv I I (fun y => g * y) x v)]

/-- The metric pairing of two gradients is smooth. -/
private lemma contMDiffAt_inner_metricGradient [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (ρ : SmoothRiemannianMetric I G) (f f' : C^∞⟮I, G; ℝ⟯) (x : G) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => ρ.inner y (metricGradient ρ f y) (metricGradient ρ f' y)) x := by
  obtain ⟨F, hF⟩ := exists_smoothVectorField_eq_metricGradient ρ f
  obtain ⟨F', hF'⟩ := exists_smoothVectorField_eq_metricGradient ρ f'
  have h := LieTensor.contMDiffAt_apply (ρ.toSmoothBilinearForm) (F.contMDiff x) (F'.contMDiff x)
  convert h using 1
  funext y
  rw [← hF y, ← hF' y]
  rfl

/-- Left translations preserve the metric pairing of gradients. -/
private lemma inner_metricGradient_comp_mul_left [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ) (g : G)
    (f f' : C^∞⟮I, G; ℝ⟯) :
    (fun z => ρ.inner z (metricGradient ρ (f.comp (leftMulMap g)) z)
        (metricGradient ρ (f'.comp (leftMulMap g)) z)) =
      (fun y => ρ.inner y (metricGradient ρ f y) (metricGradient ρ f' y)) ∘
        (fun y => g * y) := by
  funext z
  simp only [Function.comp_apply]
  rw [← hρ g z (metricGradient ρ (f.comp (leftMulMap g)) z)
    (metricGradient ρ (f'.comp (leftMulMap g)) z)]
  rw [metricGradient_comp_mul_left hρ g f z, metricGradient_comp_mul_left hρ g f' z]

/-- The sum of the two defects of a pair of functions, evaluated at the gradient of the other
composite, vanishes. -/
private lemma defect_add_eq_zero [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    [BoundarylessManifold I G] [T2Space G]
    {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) (g : G)
    (f f' : C^∞⟮I, G; ℝ⟯) (x : G) (u : TangentSpace I x) :
    defect D g f x u (metricGradient ρ (f'.comp (leftMulMap g)) x) +
      defect D g f' x u (metricGradient ρ (f.comp (leftMulMap g)) x) = 0 := by
  let φ : C^∞⟮I, G; I, G⟯ := leftMulMap g
  let dL : TangentSpace I x →L[ℝ] TangentSpace I (g * x) := mfderiv I I (fun y => g * y) x
  have hR := (HessianConnection_isRiemannianConnection_iff D ρ).1 hD
  have h1 := hR f f' (g * x) (dL u)
  have h2 := hR (f.comp φ) (f'.comp φ) x u
  have hcomp := mvfderiv_comp_apply (I := I) (I' := I)
    (f := fun y => g * y)
    (g := fun y => ρ.inner y (metricGradient ρ f y) (metricGradient ρ f' y)) x
    ((contMDiffAt_inner_metricGradient ρ f f' (g * x)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp))
    u
  have hfun := inner_metricGradient_comp_mul_left hρ g f f'
  have hchain : mvfderiv I (fun z => ρ.inner z (metricGradient ρ (f.comp φ) z)
      (metricGradient ρ (f'.comp φ) z)) x u =
      mvfderiv I (fun y => ρ.inner y (metricGradient ρ f y) (metricGradient ρ f' y)) (g * x)
        (dL u) := by
    rw [hfun]
    simpa [dL] using hcomp
  have hEq : D.hessian f (g * x) (dL u) (metricGradient ρ f' (g * x)) +
      D.hessian f' (g * x) (dL u) (metricGradient ρ f (g * x)) =
      D.hessian (f.comp φ) x u (metricGradient ρ (f'.comp φ) x) +
      D.hessian (f'.comp φ) x u (metricGradient ρ (f.comp φ) x) := by
    linarith
  have hgf := metricGradient_comp_mul_left hρ g f x
  have hgf' := metricGradient_comp_mul_left hρ g f' x
  rw [← hgf, ← hgf'] at hEq
  rw [defect_apply, defect_apply]
  linarith

/-- Left translation by `g` is an affine map for the Riemannian connection of a left-invariant
Riemannian metric. -/
theorem AffineTranslation.affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) (g : G) :
    IsAffineMap D D ⟨(g * ·), contMDiff_mul_left⟩ := by
  change IsAffineMap D D (leftMulMap g)
  intro f x
  ext u v
  let φ : C^∞⟮I, G; I, G⟯ := leftMulMap g
  obtain ⟨k, hk⟩ := exists_metricGradient_comp_mul_left hρ g x u
  obtain ⟨f', hf'⟩ := exists_metricGradient_comp_mul_left hρ g x v
  let Vk : TangentSpace I x := metricGradient ρ (k.comp φ) x
  let Vf : TangentSpace I x := metricGradient ρ (f.comp φ) x
  let Vf' : TangentSpace I x := metricGradient ρ (f'.comp φ) x
  have hX : defect D g f x Vk Vf' = 0 := by
    have hA := defect_add_eq_zero hρ hD g f k x Vf'
    have hB := defect_add_eq_zero hρ hD g k f' x Vf
    have hC := defect_add_eq_zero hρ hD g f' f x Vk
    have sA := defect_symm D g f x Vf' Vk
    have sB := defect_symm D g k x Vf Vf'
    have sC := defect_symm D g f' x Vk Vf
    linarith
  have hk' : Vk = u := hk
  have hf'' : Vf' = v := hf'
  rw [hk', hf''] at hX
  rw [defect_apply] at hX
  rw [pullbackBilinearForm_apply]
  exact sub_eq_zero.1 hX

end Kallenberg.Internal.StochasticGeometry
