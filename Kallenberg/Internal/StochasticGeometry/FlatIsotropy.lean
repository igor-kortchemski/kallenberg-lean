/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `euclideanCoord`, `euclideanCoord_apply`, `fderiv_euclideanCoord`, `flatConnection_hessian_euclideanCoord`,
-- `isManifoldCovariation_indistinguishable_zero`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
import Kallenberg.Internal.StochasticGeometry.PositiveMetric
import Kallenberg.Internal.StochasticGeometry.SmoothProjection
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results: Isotropy by polarization

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Standard coordinates on `EuclideanSpace ℝ (Fin d)` -/

/-- The standard continuous linear equivalence between `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`.
-/
private noncomputable def eucEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

/-- The tangent vector at `x` corresponding to the `i`-th standard basis vector of `ℝ^d`. -/
private noncomputable def euclideanSingleTangent {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i (1 : ℝ))

private lemma euclideanSingleTangent_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    euclideanSingleTangent x i =
      (EuclideanSpace.single i (1 : ℝ) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) := by
  apply (NormedSpace.fromTangentSpace x).injective
  rw [euclideanSingleTangent, (NormedSpace.fromTangentSpace x).apply_symm_apply]
  rfl

private lemma fderiv_euclideanCoord_add {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i + y j) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) => y i + y j) = ⇑L := rfl
  rw [hfun]
  exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) L

private lemma fderiv_euclideanCoord_sub {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i - y j) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) -
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) -
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) => y i - y j) = ⇑L := rfl
  rw [hfun]
  exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) L

private lemma metricGradient_euclideanCoord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x =
      euclideanSingleTangent x i := by
  refine ((eq_metricGradient_iff (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x
    (euclideanSingleTangent x i)).2 ?_).symm
  intro u
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((NormedSpace.fromTangentSpace x) u) =
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanCoordinates.euclideanCoord d i : EuclideanSpace ℝ (Fin d) → ℝ) x u
  rw [EuclideanSpace.inner_single_left]
  simp
  change _ = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i) x
    ((NormedSpace.fromTangentSpace x) u)
  rw [EuclideanCoordinates.fderiv_euclideanCoord]
  rfl

private lemma metricGradient_euclideanCoord_add {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x =
      euclideanSingleTangent x i + euclideanSingleTangent x j := by
  refine ((eq_metricGradient_iff (euclideanMetric (EuclideanSpace ℝ (Fin d)))
    (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x
    (euclideanSingleTangent x i + euclideanSingleTangent x j)).2 ?_).symm
  intro u
  change inner ℝ (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
      ((NormedSpace.fromTangentSpace x) u) = _
  rw [inner_add_left]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [mvfderiv_eq_fderiv]
  change _ = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i + y j) x
    ((NormedSpace.fromTangentSpace x) u)
  rw [fderiv_euclideanCoord_add]
  rfl

private lemma metricGradient_euclideanCoord_sub {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x =
      euclideanSingleTangent x i - euclideanSingleTangent x j := by
  refine ((eq_metricGradient_iff (euclideanMetric (EuclideanSpace ℝ (Fin d)))
    (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x
    (euclideanSingleTangent x i - euclideanSingleTangent x j)).2 ?_).symm
  intro u
  change inner ℝ (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
      ((NormedSpace.fromTangentSpace x) u) = _
  rw [inner_sub_left]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [mvfderiv_eq_fderiv]
  change _ = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i - y j) x
    ((NormedSpace.fromTangentSpace x) u)
  rw [fderiv_euclideanCoord_sub]
  rfl

private lemma inner_metricGradient_euclideanCoord_self {d : ℕ} (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x)
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x) = 1 := by
  rw [metricGradient_euclideanCoord]
  change inner ℝ ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i))
    ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i)) = 1
  rw [euclideanSingleTangent, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_single_left]
  simp

private lemma inner_metricGradient_euclideanCoord_add_eq_sub {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x)
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x) =
    (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x)
      (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x) := by
  rw [metricGradient_euclideanCoord_add, metricGradient_euclideanCoord_sub]
  change inner ℝ ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i + euclideanSingleTangent x j))
      ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i + euclideanSingleTangent x j)) =
    inner ℝ ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i - euclideanSingleTangent x j))
      ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i - euclideanSingleTangent x j))
  simp only [map_add, map_sub, euclideanSingleTangent, ContinuousLinearEquiv.apply_symm_apply]
  rw [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, hij]

private lemma sum_sq_mvfderiv_eq_inner_metricGradient {d : ℕ}
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → ℝ) x (euclideanSingleTangent x i)) ^ 2 =
      (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
        (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) f x)
        (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) f x) := by
  rw [metricGradient_euclideanMetric f x]
  change ∑ i : Fin d, (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → ℝ) x (euclideanSingleTangent x i)) ^ 2 =
    inner ℝ (gradient f x) (gradient f x)
  have hterm : ∀ i : Fin d, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → ℝ) x (euclideanSingleTangent x i) = gradient f x i := by
    intro i
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x
      ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i)) = gradient f x i
    simp only [euclideanSingleTangent, ContinuousLinearEquiv.apply_symm_apply]
    rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d))]
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f x))
      (EuclideanSpace.single i (1 : ℝ)) = gradient f x i
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  simp_rw [hterm]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-! ### Manifold covariations from coordinate brackets -/

private lemma exists_smooth_coefficients_euclidean {d : ℕ}
    (b : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    ∃ a : Fin d → Fin d → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯,
      (∀ i j x, a i j x = b x (euclideanSingleTangent x i) (euclideanSingleTangent x j)) ∧
      ∀ x (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x),
        b x u v = ∑ i, ∑ j, a i j x *
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (fun y : EuclideanSpace ℝ (Fin d) => y i) x u *
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (fun y : EuclideanSpace ℝ (Fin d) => y j) x v) := by
  obtain ⟨a, ha, hexp⟩ := SmoothProjection.expand
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (S := EuclideanSpace ℝ (Fin d)) (n := d)
    (ψ := id) IsImmersion.id b
  refine ⟨a, fun i j x => ?_, hexp⟩
  have hV : ∀ i : Fin d,
      tangentialProjection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (id : EuclideanSpace ℝ (Fin d) → _) x
        (EuclideanSpace.single i (1 : ℝ)) =
        (EuclideanSpace.single i (1 : ℝ) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) := by
    intro i
    have h := (mvfderiv_tangentialProjection
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (S := EuclideanSpace ℝ (Fin d))
      (F := EuclideanSpace ℝ (Fin d)) (φ := id) IsImmersion.id x).2
      ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i (1 : ℝ)))
    have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (id : EuclideanSpace ℝ (Fin d) → _) x
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i (1 : ℝ))) =
        EuclideanSpace.single i (1 : ℝ) := by
      rw [mvfderiv_eq_fderiv]
      simp
    rw [h1] at h
    exact h.trans (euclideanSingleTangent_eq x i).symm
  rw [ha]
  rw [euclideanSingleTangent_eq x i, euclideanSingleTangent_eq x j]
  change b x
      (tangentialProjection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (id : EuclideanSpace ℝ (Fin d) → _) x
        (EuclideanSpace.single i (1 : ℝ)))
      (tangentialProjection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (id : EuclideanSpace ℝ (Fin d) → _) x
        (EuclideanSpace.single j (1 : ℝ))) =
    b x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [hV i, hV j]

/-- For a semimartingale `X` in `ℝ^d` and a smooth bilinear form `b`, if `Kᵢⱼ` are versions of the
coordinate covariations `[X^i, X^j]`, then `∑ᵢⱼ b(X)(eᵢ, eⱼ) · Kᵢⱼ` is a version of `b[X]`. -/
theorem FlatIsotropy.isManifoldCovariation_sum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsManifoldSemimartingale 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P X)
    (b : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    {K : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j)) :
    IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P X b
      fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (X s ω) (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
        (K i j) t ω := by
  obtain ⟨a, ha, hexp⟩ := exists_smooth_coefficients_euclidean b
  have hcoe : ∀ i j (x : EuclideanSpace ℝ (Fin d)),
      a i j x = b x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    intro i j x
    rw [ha i j x, euclideanSingleTangent_eq x i, euclideanSingleTangent_eq x j]
  have hb : ∀ (x : EuclideanSpace ℝ (Fin d))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x),
      b x u v = ∑ k : Fin d × Fin d, (a k.1 k.2) x *
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (EuclideanCoordinates.euclideanCoord d k.1 : EuclideanSpace ℝ (Fin d) → ℝ) x u *
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (EuclideanCoordinates.euclideanCoord d k.2 : EuclideanSpace ℝ (Fin d) → ℝ) x v) := by
    intro x u v
    rw [hexp x u v, Fintype.sum_prod_type]
    rfl
  have hC : ∀ k : Fin d × Fin d, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ EuclideanCoordinates.euclideanCoord d k.1 (X t ω))
      (fun t ω ↦ EuclideanCoordinates.euclideanCoord d k.2 (X t ω)) (K k.1 k.2) := by
    intro k
    simpa [EuclideanCoordinates.euclideanCoord_apply] using hK k.1 k.2
  have hsum := FiniteBracket.isManifoldCovariation_sum (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (S := EuclideanSpace ℝ (Fin d)) h𝓕 hX hb hC
  have h_eq : (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (X s ω) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))) (K i j) t ω) =
      (fun t ω ↦ ∑ k : Fin d × Fin d, finiteVariationIntegral
        (fun s ω ↦ a k.1 k.2 (X s ω)) (K k.1 k.2) t ω) := by
    funext t ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext s ω'
    exact (hcoe i j (X s ω')).symm
  rw [h_eq]
  exact hsum

/-! ### The flat connection martingale check -/

private lemma partialDeriv_partialDeriv_comp_eucEquivSymm {d : ℕ}
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    partialDeriv i (partialDeriv j
      ((f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (eucEquiv d).symm)) ((eucEquiv d) x) =
      (flatConnection (EuclideanSpace ℝ (Fin d))).hessian f x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have hf : ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin d) → ℝ) := f.contMDiff.contDiff
  have hf_diff : Differentiable ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) := hf.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsymm_comp : ∀ y : Fin d → ℝ,
      fderiv ℝ ((f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (eucEquiv d).symm) y =
        (fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) ((eucEquiv d).symm y)).comp
          ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    intro y
    have hL : DifferentiableAt ℝ ((eucEquiv d).symm : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) y :=
      ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).differentiableAt
    have h2 : fderiv ℝ (fun z : Fin d → ℝ => (eucEquiv d).symm z) y =
        ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := Fin d → ℝ) (F := EuclideanSpace ℝ (Fin d))
        ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    have hfun : ((f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (eucEquiv d).symm : (Fin d → ℝ) → ℝ) =
        (f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ fun z : Fin d → ℝ => (eucEquiv d).symm z := rfl
    rw [hfun, fderiv_comp y (hf_diff _) hL, h2]
  have hsymm_single : ∀ j : Fin d,
      (eucEquiv d).symm (Pi.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
    intro j
    apply (eucEquiv d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext k
    simp [eucEquiv, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, eq_comm]
  have hpd : partialDeriv j ((f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (eucEquiv d).symm) =
      fun y => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) ((eucEquiv d).symm y)
        (EuclideanSpace.single j (1 : ℝ)) := by
    funext y
    rw [partialDeriv, hsymm_comp y, ContinuousLinearMap.comp_apply]
    congr 1
  rw [partialDeriv, hpd]
  have hgd : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single j (1 : ℝ))) :=
    hfd_diff.clm_apply (differentiable_const _)
  have hcomp : ∀ y : Fin d → ℝ, ∀ v : Fin d → ℝ,
      fderiv ℝ (fun z => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) ((eucEquiv d).symm z)
        (EuclideanSpace.single j (1 : ℝ))) y v =
        fderiv ℝ (fun z => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) z
          (EuclideanSpace.single j (1 : ℝ))) ((eucEquiv d).symm y) ((eucEquiv d).symm v) := by
    intro y v
    have hL : DifferentiableAt ℝ ((eucEquiv d).symm : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) y :=
      ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).differentiableAt
    have h2 : fderiv ℝ (fun z : Fin d → ℝ => (eucEquiv d).symm z) y =
        ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := Fin d → ℝ) (F := EuclideanSpace ℝ (Fin d))
        ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    change fderiv ℝ ((fun z => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) z
        (EuclideanSpace.single j (1 : ℝ))) ∘ fun z : Fin d → ℝ => (eucEquiv d).symm z) y v = _
    rw [fderiv_comp (g := fun z => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) z
        (EuclideanSpace.single j (1 : ℝ))) (f := fun z : Fin d → ℝ => (eucEquiv d).symm z)
        y (hgd _) hL, h2]
    rfl
  have h1 := hcomp ((eucEquiv d) x) (Pi.single i (1 : ℝ))
  rw [h1]
  simp only [ContinuousLinearEquiv.symm_apply_apply, hsymm_single]
  rw [fderiv_clm_apply (hfd_diff x) (differentiableAt_const _)]
  simp
  have hH := Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_apply
    (F := EuclideanSpace ℝ (Fin d)) f x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [hH, iteratedFDeriv_two_apply]
  rfl

/-- Check of `IsConnectionMartingale` in the flat case on `EuclideanSpace ℝ (Fin d)`:
the connection martingales are the continuous local martingales. -/
theorem isConnectionMartingale_flatConnection_euclideanSpace_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsConnectionMartingale (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P M ↔
      IsContinuousLocalMartingale 𝓕 P M := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω i) := by
      intro i
      obtain ⟨V, hV, hVm⟩ := h.exists_covariation (EuclideanCoordinates.euclideanCoord d i)
      have hVzero : Indistinguishable P V (fun _ _ => (0 : ℝ)) :=
        EuclideanCoordinates.isManifoldCovariation_indistinguishable_zero h𝓕 hV (EuclideanCoordinates.flatConnection_hessian_euclideanCoord i)
      have hind : Indistinguishable P
          (fun t ω ↦ EuclideanCoordinates.euclideanCoord d i (M t ω) - V t ω / 2) (fun t ω ↦ M t ω i) := by
        filter_upwards [hVzero] with ω hω t
        rw [hω t]
        simp [EuclideanCoordinates.euclideanCoord_apply]
      exact IsContinuousLocalMartingale.congr h𝓕 hVm hind
    exact (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).2 hcoord
  · intro hM
    let X : ℝ≥0 → Ω → Fin d → ℝ := fun t ω ↦ (eucEquiv d) (M t ω)
    have hX : IsContinuousLocalMartingale 𝓕 P X :=
      Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_comp_continuousLinearMap hM
        ((eucEquiv d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))
    have hXcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ X t ω i) := by
      intro i
      have h := ((Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM) i
      simpa [X, eucEquiv] using h
    have hXvec : IsVectorContinuousSemimartingale 𝓕 P X := fun i =>
      ⟨fun t ω ↦ X t ω i, fun _ _ ↦ 0,
        Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXcoord i)⟩
    have hXm_pi : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X :=
      (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).2 hXvec
    let eSymmMap : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ;
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d)⟯ :=
      ⟨((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)),
        ContinuousLinearMap.contMDiff (n := ∞)
          ((eucEquiv d).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))⟩
    have hM_eq : M = fun t ω ↦ eSymmMap (X t ω) := by
      funext t ω
      change M t ω = (eucEquiv d).symm ((eucEquiv d) (M t ω))
      exact ((eucEquiv d).symm_apply_apply (M t ω)).symm
    have hXm : IsManifoldSemimartingale 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M := by
      rw [hM_eq]
      exact (Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_pullback_iff
        (I := 𝓘(ℝ, Fin d → ℝ)) (S := Fin d → ℝ)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (S' := EuclideanSpace ℝ (Fin d))
        h𝓕 hXm_pi eSymmMap).1
    refine ⟨hXm, fun f => ?_⟩
    have hCex : ∀ i j : Fin d, ∃ K : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P
        (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) K := fun i j =>
      (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕
        ⟨fun t ω ↦ X t ω i, fun _ _ ↦ 0,
          Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXcoord i)⟩
        ⟨fun t ω ↦ X t ω j, fun _ _ ↦ 0,
          Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXcoord j)⟩).1
    choose K hK using hCex
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ (flatConnection (EuclideanSpace ℝ (Fin d))).hessian f (M s ω)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (K i j) t ω
    have hK' : ∀ i j, IsSemimartingaleCovariation 𝓕 P
        (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (K i j) := by
      intro i j
      have hXi : (fun t ω ↦ X t ω i) = fun t ω ↦ M t ω i := by
        funext t ω
        simp [X, eucEquiv]
      have hXj : (fun t ω ↦ X t ω j) = fun t ω ↦ M t ω j := by
        funext t ω
        simp [X, eucEquiv]
      rw [← hXi, ← hXj]
      exact hK i j
    have hVcov : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M
        (fun x ↦ (flatConnection (EuclideanSpace ℝ (Fin d))).hessian f x) V :=
      FlatIsotropy.isManifoldCovariation_sum h𝓕 hXm
        ((flatConnection (EuclideanSpace ℝ (Fin d))).hessian f) hK'
    let g : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ := f.comp eSymmMap
    have hito := (Kallenberg.Internal.StochasticGeometry.IsContinuousLocalMartingale_isConnectionMartingale_flatConnection
      h𝓕 hX).2 K hK g
    refine ⟨V, hVcov, ?_⟩
    refine IsContinuousLocalMartingale.congr h𝓕 hito ?_
    refine .of_forall fun ω t => ?_
    have hgX : g (X t ω) = f (M t ω) := by
      change f ((eucEquiv d).symm ((eucEquiv d) (M t ω))) = f (M t ω)
      rw [(eucEquiv d).symm_apply_apply]
    have hsum : (∑ i, ∑ j, finiteVariationIntegral
          (fun s ω ↦ partialDeriv i (partialDeriv j
            ((g : (Fin d → ℝ) → ℝ))) (X s ω)) (K i j) t ω) =
        ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω ↦ (flatConnection (EuclideanSpace ℝ (Fin d))).hessian f (M s ω)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (K i j) t ω := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      funext s ω'
      have hg : (g : (Fin d → ℝ) → ℝ) =
          (f : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (eucEquiv d).symm := by
        funext z
        rfl
      rw [hg]
      exact partialDeriv_partialDeriv_comp_eucEquivSymm f (M s ω') i j
    change g (X t ω) - 1 / 2 * (∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ partialDeriv i (partialDeriv j ((g : (Fin d → ℝ) → ℝ))) (X s ω))
        (K i j) t ω) =
      f (M t ω) - (∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ (flatConnection (EuclideanSpace ℝ (Fin d))).hessian f (M s ω)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
        (K i j) t ω) / 2
    rw [hgX, hsum]
    ring

/-- For an isotropic continuous local martingale `M` in `ℝ^d` with rate `C`, the manifold
covariation process for the Euclidean metric is `d * C`. -/
theorem FlatIsotropy.isManifoldCovariation_euclideanMetric {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M
      (fun x => (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x)
      (fun t ω => (d : ℝ) * C t ω) := by
  have hcont : IsContinuousLocalMartingale 𝓕 P M := hM.isContinuousLocalMartingale
  have hcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω i) :=
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hcont
  have hXm : IsManifoldSemimartingale 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M :=
    ((isConnectionMartingale_flatConnection_euclideanSpace_iff h𝓕).2 hcont).isManifoldSemimartingale
  let bEuclid : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    (euclideanMetric (EuclideanSpace ℝ (Fin d))).toSmoothBilinearForm
  let K : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j ↦ if i = j then C else 0
  have hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (K i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [K] using
        Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation
          (hcoord i) (hcoord i) (hM.isCovariation_self i)
    · have hzero : K i j = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp [K, hij]
      rw [hzero]
      exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation
        (hcoord i) (hcoord j) (hM.isCovariation_of_ne i j hij)
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ bEuclid (M s ω) (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) (K i j) t ω
  have hVman : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M bEuclid V :=
    FlatIsotropy.isManifoldCovariation_sum h𝓕 hXm bEuclid hK
  have hEuclid_eval : ∀ (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      bEuclid x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := by
    intro x i j
    change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _
    rw [EuclideanSpace.inner_single_left]
    simp
  have hV_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, V t ω = (d : ℝ) * C t ω := by
    by_cases hd : d = 0
    · subst hd
      refine .of_forall fun ω t => ?_
      simp [V]
    · let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      filter_upwards [(hM.isCovariation_self i0).continuous,
        (hM.isCovariation_self i0).hasLocallyFiniteVariation,
        (hM.isCovariation_self i0).zero] with ω hCω hCvarω hC0ω t
      have hV_eval : V t ω = ∑ i : Fin d, finiteVariationIntegral
          (fun _ _ => (1 : ℝ)) C t ω := by
        simp only [V]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · have hKii : K i i = C := by simp [K]
          rw [hKii]
          congr 1
          funext s ω'
          rw [hEuclid_eval (M s ω') i i]
          simp
        · intro j _ hji
          have hij' : i ≠ j := Ne.symm hji
          have hKij : K i j = fun _ _ => (0 : ℝ) := by
            funext t ω
            simp [K, hij']
          rw [hKij]
          simp [finiteVariationIntegral_zero_right]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [hV_eval]
      have hterm : ∀ i : Fin d, finiteVariationIntegral (fun _ _ => (1 : ℝ)) C t ω = C t ω := by
        intro i
        simp only [finiteVariationIntegral]
        rw [(pathIntegral_spec hCvarω hCω.isRightContinuous).2.1 t, hC0ω, sub_zero]
      calc
        (∑ i : Fin d, finiteVariationIntegral (fun _ _ => (1 : ℝ)) C t ω)
            = ∑ i : Fin d, C t ω := Finset.sum_congr rfl fun i _ => hterm i
        _ = (d : ℝ) * C t ω := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  have hAdaptedW : Adapted 𝓕 (fun t ω => (d : ℝ) * C t ω) := by
    intro t
    by_cases hd : d = 0
    · subst hd
      simp
    · let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      have hCad : Adapted 𝓕 C :=
        (stronglyAdapted_of_isCovariation (hcoord i0).stronglyAdapted
          (hcoord i0).stronglyAdapted (hM.isCovariation_self i0)).adapted
      exact (hCad t).const_mul (d : ℝ)
  have hVW : Indistinguishable P (fun t ω => (d : ℝ) * C t ω) V := by
    filter_upwards [hV_eq] with ω hω t
    exact (hω t).symm
  have hWman : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M bEuclid
      (fun t ω => (d : ℝ) * C t ω) :=
    FiniteBracket.congr hVman hAdaptedW hVW
  change IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M
    (fun x => (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x)
    (fun t ω => (d : ℝ) * C t ω) at hWman
  exact hWman

/-! ### The Euclidean isotropy check -/

private lemma continuous_mvfderiv_euclideanSingleTangent {d : ℕ}
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯) (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) x
        (euclideanSingleTangent x i)) := by
  have hfv : (fun x : EuclideanSpace ℝ (Fin d) =>
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) x
        (euclideanSingleTangent x i)) =
      fun x => fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
    funext x
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) x
      ((NormedSpace.fromTangentSpace x) (euclideanSingleTangent x i)) = _
    simp [euclideanSingleTangent]
  rw [hfv]
  have hf : ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin d) → ℝ) := f.contMDiff.contDiff
  have hcont : Continuous (fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous
  exact hcont.clm_apply continuous_const

private lemma exists_semimartingaleCovariation_euclidean {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : IsManifoldSemimartingale 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M)
    {C : ℝ≥0 → Ω → ℝ}
    (hcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω i))
    (hself : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω i) C)
    (hne : ∀ i j, i ≠ j → IsCovariation 𝓕 P
      (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (fun _ _ ↦ (0 : ℝ)))
    (f0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f0 (M t ω)) (fun t ω ↦ f0 (M t ω)) V ∧
      ∀ t ω, V t ω = ∑ i : Fin d, finiteVariationIntegral
        (fun s ω ↦ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (f0 : EuclideanSpace ℝ (Fin d) → ℝ) (M s ω)
          (euclideanSingleTangent (M s ω) i)) ^ 2) C t ω := by
  let K : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j ↦ if i = j then C else 0
  have hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (K i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [K] using
        Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation
          (hcoord i) (hcoord i) (hself i)
    · have hzero : K i j = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp [K, hij]
      rw [hzero]
      exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation
        (hcoord i) (hcoord j) (hne i j hij)
  obtain ⟨α, hα⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothOneForm_eq_mvfderiv f0
  obtain ⟨b, hb⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm α α
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ b (M s ω) (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) (K i j) t ω
  have hVman : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M b V :=
    FlatIsotropy.isManifoldCovariation_sum h𝓕 hXm b hK
  have hbeq : (fun x => b x) = fun x => tensorForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f0 y)
      (fun y => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f0 y) x := by
    funext x
    rw [(hb x).1]
    simp only [tensorForm]
    rw [hα x]
  have hVtensor : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M
      (tensorForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun y => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f0 y)
        (fun y => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f0 y)) V := by
    change IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M
      (fun x => b x) V at hVman
    rw [hbeq] at hVman
    exact hVman
  refine ⟨V, (isManifoldCovariation_tensorForm_iff h𝓕 hXm f0 f0 V).1 hVtensor, ?_⟩
  have hb_eval : ∀ (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      b x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (f0 : EuclideanSpace ℝ (Fin d) → ℝ) x
          (euclideanSingleTangent x i) *
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (f0 : EuclideanSpace ℝ (Fin d) → ℝ) x
          (euclideanSingleTangent x j) := by
    intro x i j
    have h := (hb x).2 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [h, hα x]
    rw [euclideanSingleTangent_eq x i, euclideanSingleTangent_eq x j]
  intro t ω
  simp only [V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hKii : K i i = C := by simp [K]
    rw [hKii]
    congr 1
    funext s ω'
    rw [hb_eval (M s ω') i i]
    ring
  · intro j _ hji
    have hKij : K i j = fun _ _ => (0 : ℝ) := by
      have hij' : i ≠ j := Ne.symm hji
      funext t ω
      simp [K, hij']
    rw [hKij]
    simp [finiteVariationIntegral_zero_right]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsIsotropicMartingale` in the flat case: in `ℝ^d` these are the isotropic continuous
local martingales of Chapter 19. -/
theorem isIsotropicMartingale_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsIsotropicMartingale (euclideanMetric (EuclideanSpace ℝ (Fin d)))
        (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P M ↔
      ∃ C, IsIsotropicWithRate 𝓕 P M C := by
  constructor
  · intro h
    have hConn := h.isConnectionMartingale
    have hM : IsContinuousLocalMartingale 𝓕 P M :=
      (isConnectionMartingale_flatConnection_euclideanSpace_iff h𝓕).1 hConn
    have hcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω i) :=
      (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM
    have hsemi : ∀ i : Fin d, IsContinuousSemimartingale 𝓕 P (fun t ω ↦ M t ω i) := fun i =>
      ⟨fun t ω ↦ M t ω i, fun _ _ ↦ 0,
        Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hcoord i)⟩
    by_cases hd : d = 0
    · subst hd
      refine ⟨fun _ _ ↦ 0, hM, ?_, ?_⟩
      · intro i
        exact i.elim0
      · intro i
        exact i.elim0
    · let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      have hnorm0 : ∀ x : EuclideanSpace ℝ (Fin d),
          (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
            (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x)
            (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x) =
          (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
            (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x)
            (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x) :=
        fun _ => rfl
      obtain ⟨C, hC0, -⟩ := h.exists_covariation (EuclideanCoordinates.euclideanCoord d i0) (EuclideanCoordinates.euclideanCoord d i0) hnorm0
      refine ⟨C, hM, ?_, ?_⟩
      · intro i
        have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
            (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x)
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i) x) =
            (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x)
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d))) (EuclideanCoordinates.euclideanCoord d i0) x) := by
          intro x
          rw [inner_metricGradient_euclideanCoord_self i x,
            inner_metricGradient_euclideanCoord_self i0 x]
        obtain ⟨D, hDi, hD0⟩ :=
          h.exists_covariation (EuclideanCoordinates.euclideanCoord d i) (EuclideanCoordinates.euclideanCoord d i0) hnorm
        have hCD : Indistinguishable P D C :=
          (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕
            (hsemi i0) (hsemi i0)).2 D C hD0 hC0
        have hCi : IsSemimartingaleCovariation 𝓕 P
            (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω i) C :=
          Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓕 hDi
            (Indistinguishable.refl P _) (Indistinguishable.refl P _) hCD
        exact Kallenberg.Internal.BrownianCalculus.isCovariation_of_isSemimartingaleCovariation h𝓕
          (hcoord i) (hcoord i) hCi
      · intro i j hij
        have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
            (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
                (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x)
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
                (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j) x) =
            (euclideanMetric (EuclideanSpace ℝ (Fin d))).inner x
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
                (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x)
              (metricGradient (euclideanMetric (EuclideanSpace ℝ (Fin d)))
                (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) x) :=
          fun x => inner_metricGradient_euclideanCoord_add_eq_sub hij x
        obtain ⟨D, hDf, hDg⟩ := h.exists_covariation
          (EuclideanCoordinates.euclideanCoord d i + EuclideanCoordinates.euclideanCoord d j)
          (EuclideanCoordinates.euclideanCoord d i - EuclideanCoordinates.euclideanCoord d j) hnorm
        have hDf' : IsSemimartingaleCovariation 𝓕 P
            (fun t ω ↦ M t ω i + M t ω j) (fun t ω ↦ M t ω i + M t ω j) D := by
          convert hDf using 1 <;> (funext t ω; simp [EuclideanCoordinates.euclideanCoord_apply])
        have hDg' : IsSemimartingaleCovariation 𝓕 P
            (fun t ω ↦ M t ω i - M t ω j) (fun t ω ↦ M t ω i - M t ω j) D := by
          convert hDg using 1 <;> (funext t ω; simp [EuclideanCoordinates.euclideanCoord_apply])
        have hpol := Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_polarization
          h𝓕 hDf' hDg'
        have hpol0 : IsSemimartingaleCovariation 𝓕 P
            (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (fun _ _ ↦ (0 : ℝ)) := by
          convert hpol using 1
          funext t ω
          simp
        exact Kallenberg.Internal.BrownianCalculus.isCovariation_of_isSemimartingaleCovariation h𝓕
          (hcoord i) (hcoord j) hpol0
  · rintro ⟨C, hC⟩
    have hM : IsContinuousLocalMartingale 𝓕 P M := hC.isContinuousLocalMartingale
    have hcoord : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω i) :=
      (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM
    have hConn : IsConnectionMartingale (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P M :=
      (isConnectionMartingale_flatConnection_euclideanSpace_iff h𝓕).2 hM
    have hXm : IsManifoldSemimartingale 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M :=
      hConn.isManifoldSemimartingale
    refine ⟨hConn, ?_⟩
    intro f g hfg
    obtain ⟨Vf, hVf_semi, hVf_diag⟩ := exists_semimartingaleCovariation_euclidean
      (d := d) (M := M) h𝓕 hXm hcoord hC.isCovariation_self hC.isCovariation_of_ne f
    obtain ⟨Vg, hVg_semi, hVg_diag⟩ := exists_semimartingaleCovariation_euclidean
      (d := d) (M := M) h𝓕 hXm hcoord hC.isCovariation_self hC.isCovariation_of_ne g
    have hVfVg : Indistinguishable P Vf Vg := by
      by_cases hd : d = 0
      · subst hd
        refine .of_forall fun ω t => ?_
        rw [hVf_diag t ω, hVg_diag t ω]
        simp
      · let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        have hcontC : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω :=
          (hC.isCovariation_self i0).continuous
        have hvarC : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ :=
          (hC.isCovariation_self i0).hasLocallyFiniteVariation
        have hdiag_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
            (∑ i : Fin d, finiteVariationIntegral
              (fun s ω ↦ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
                (f : EuclideanSpace ℝ (Fin d) → ℝ) (M s ω)
                (euclideanSingleTangent (M s ω) i)) ^ 2) C t ω) =
            (∑ i : Fin d, finiteVariationIntegral
              (fun s ω ↦ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
                (g : EuclideanSpace ℝ (Fin d) → ℝ) (M s ω)
                (euclideanSingleTangent (M s ω) i)) ^ 2) C t ω) := by
          filter_upwards [hM.continuous, hcontC, hvarC] with ω hMω hCω hCvarω t
          let vf : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω' =>
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
              (f : EuclideanSpace ℝ (Fin d) → ℝ) (M s ω')
              (euclideanSingleTangent (M s ω') i)) ^ 2
          let vg : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω' =>
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
              (g : EuclideanSpace ℝ (Fin d) → ℝ) (M s ω')
              (euclideanSingleTangent (M s ω') i)) ^ 2
          have hcont_f : ∀ i : Fin d, Continuous (fun s => vf i s ω) := fun i =>
            ((continuous_mvfderiv_euclideanSingleTangent f i).comp hMω).pow 2
          have hcont_g : ∀ i : Fin d, Continuous (fun s => vg i s ω) := fun i =>
            ((continuous_mvfderiv_euclideanSingleTangent g i).comp hMω).pow 2
          have hint_f : ∀ i : Fin d,
              IntegrableOn (fun s => vf i s ω) (Set.Ioc 0 t)
                (pathVariationMeasure (fun s ↦ C s ω)) := by
            intro i
            let _ := Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathVariationMeasure
              (fun s ↦ C s ω)
            exact (hcont_f i).integrableOn_Ioc
          have hint_g : ∀ i : Fin d,
              IntegrableOn (fun s => vg i s ω) (Set.Ioc 0 t)
                (pathVariationMeasure (fun s ↦ C s ω)) := by
            intro i
            let _ := Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathVariationMeasure
              (fun s ↦ C s ω)
            exact (hcont_g i).integrableOn_Ioc
          have hsum_f : (∑ i : Fin d, finiteVariationIntegral (vf i) C t ω) =
              finiteVariationIntegral (fun s ω' => ∑ i : Fin d, vf i s ω') C t ω := by
            simp only [finiteVariationIntegral]
            exact (pathIntegral_finset_sum Finset.univ hCvarω hCω.isRightContinuous
              (fun i _ => hint_f i)).symm
          have hsum_g : (∑ i : Fin d, finiteVariationIntegral (vg i) C t ω) =
              finiteVariationIntegral (fun s ω' => ∑ i : Fin d, vg i s ω') C t ω := by
            simp only [finiteVariationIntegral]
            exact (pathIntegral_finset_sum Finset.univ hCvarω hCω.isRightContinuous
              (fun i _ => hint_g i)).symm
          have hsum_eq : (fun s ω' => ∑ i : Fin d, vf i s ω') =
              fun s ω' => ∑ i : Fin d, vg i s ω' := by
            funext s ω'
            simp only [vf, vg]
            rw [sum_sq_mvfderiv_eq_inner_metricGradient f (M s ω'),
              sum_sq_mvfderiv_eq_inner_metricGradient g (M s ω')]
            exact hfg (M s ω')
          have hint_eq : finiteVariationIntegral (fun s ω' => ∑ i : Fin d, vf i s ω') C t ω =
              finiteVariationIntegral (fun s ω' => ∑ i : Fin d, vg i s ω') C t ω := by
            rw [finiteVariationIntegral, finiteVariationIntegral]
            exact pathIntegral_congr (fun s => C s ω)
              (fun s _ _ => congrFun (congrFun hsum_eq s) ω)
          change (∑ i : Fin d, finiteVariationIntegral (vf i) C t ω) =
            (∑ i : Fin d, finiteVariationIntegral (vg i) C t ω)
          rw [hsum_f, hsum_g, hint_eq]
        filter_upwards [hdiag_eq] with ω hω t
        rw [hVf_diag t ω, hVg_diag t ω]
        exact hω t
    refine ⟨Vf, hVf_semi, ?_⟩
    exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓕 hVg_semi
      (Indistinguishable.refl P (fun t ω ↦ g (M t ω)))
      (Indistinguishable.refl P (fun t ω ↦ g (M t ω))) hVfVg.symm

end Target

end Kallenberg.Internal.StochasticGeometry
