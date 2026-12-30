/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Auxiliary results: Positive forms and duality

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section PositiveForms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A positive definite bilinear form on a finite-dimensional normed space dominates a positive
multiple of the square of the norm. -/
theorem PositiveMetric.exists_mul_sq_norm_le (b : V →L[ℝ] V →L[ℝ] ℝ) (hp : ∀ u : V, u ≠ 0 → 0 < b u u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : V, c * ‖u‖ ^ 2 ≤ b u u := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    have hu : u = 0 := by
      by_contra hu
      have h1 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
      rw [h] at h1
      exact h1
    simp [hu]
  · have hc : Continuous fun u : V ↦ b u u := b.continuous.clm_apply continuous_id
    obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn h hc.continuousOn
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    refine ⟨b v v, hp v (norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)), fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 : b v v ≤ b (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin h1
    have h3 : b (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = b u u / ‖u‖ ^ 2 := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [h3] at h2
    exact (le_div_iff₀ (by positivity)).1 h2

/-- The open unit ball of a positive definite bilinear form on a finite-dimensional normed space is
bounded. -/
theorem PositiveMetric.isVonNBounded_setOf_lt_one (b : V →L[ℝ] V →L[ℝ] ℝ) (hp : ∀ u : V, u ≠ 0 → 0 < b u u) :
    Bornology.IsVonNBounded ℝ {u : V | b u u < 1} := by
  obtain ⟨c, hc, h⟩ := PositiveMetric.exists_mul_sq_norm_le b hp
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  refine ⟨√(1 / c), fun u hu ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [le_div_iff₀ hc, mul_comm]
  exact (h u).trans (le_of_lt hu)

/-- A positive definite bilinear form on a finite-dimensional normed space, seen as a map to the
dual space, is invertible. -/
theorem PositiveMetric.isInvertible_of_pos (b : V →L[ℝ] V →L[ℝ] ℝ) (hp : ∀ u : V, u ≠ 0 → 0 < b u u) : b.IsInvertible := by
  have hinj : Function.Injective b.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra h
    have h1 : b u = 0 := hu
    have h2 := hp u h
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  exact ⟨(LinearEquiv.ofBijective b.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext; rfl⟩

end PositiveForms

section ChecksMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A Riemannian metric at a point, seen as a map from the tangent space to its dual space, is
invertible. -/
theorem PositiveMetric.invertible (ρ : SmoothRiemannianMetric I S) (x : S) : (ρ.inner x).IsInvertible :=
  PositiveMetric.isInvertible_of_pos (V := E) (ρ.inner x) (ρ.pos x)

/-- Check of `SmoothRiemannianMetric`: every smooth bilinear form that is symmetric and positive
definite, as in the book, is a Riemannian metric. The other condition of Mathlib is automatic in
finite dimension. -/
theorem exists_smoothRiemannianMetric_eq (b : SmoothBilinearForm I S) (hs : ∀ (x : S) (u v : TangentSpace I x), b x u v = b x v u)
    (hp : ∀ (x : S) (u : TangentSpace I x), u ≠ 0 → 0 < b x u u) : ∃ ρ : SmoothRiemannianMetric I S, ρ.toSmoothBilinearForm = b :=
  ⟨{ inner := fun x ↦ b x
     symm := hs
     pos := hp
     isVonNBounded := fun x ↦ PositiveMetric.isVonNBounded_setOf_lt_one (V := E) (b x) (hp x)
     contMDiff := b.contMDiff }, rfl⟩

/-- Check of `metricGradient`: `ρ(grad f, u) = df(u)`, and this determines the gradient. -/
theorem eq_metricGradient_iff (ρ : SmoothRiemannianMetric I S) (f : S → ℝ) (x : S) (w : TangentSpace I x) :
    w = metricGradient ρ f x ↔ ∀ u : TangentSpace I x, ρ.inner x w u = mvfderiv I f x u := by
  rw [eq_comm, metricGradient, (PositiveMetric.invertible ρ x).inverse_apply_eq, eq_comm]
  exact ContinuousLinearMap.ext_iff

/-- Check of `metricGradient`: for the Euclidean metric it is the gradient of Mathlib. -/
theorem metricGradient_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x : F) : metricGradient (euclideanMetric F) f x = gradient f x := by
  have h : ∀ u : F, inner ℝ (gradient f x) u = fderiv ℝ f x u := fun u ↦ InnerProductSpace.toDual_symm_apply
  refine ((eq_metricGradient_iff (euclideanMetric F) f x (gradient f x :)).2 fun u ↦ ?_).symm
  rw [mvfderiv_eq_fderiv]
  exact h u

end ChecksMetric

end Kallenberg.Internal.StochasticGeometry
