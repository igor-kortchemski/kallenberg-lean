/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Smooth inversion in tangent frames

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A linear form on a tangent space, read in the tangent frame at `x₀`. -/
private lemma oneForm_frame_apply (x₀ y : S) (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (a : TangentSpace I y →L[ℝ] ℝ) (w : E) :
    (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, a⟩).2 w =
      a ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial S ℝ) x₀ y x₀ y a w = _
  rw [ContinuousLinearMap.inCoordinates_eq hy (Set.mem_univ _)]
  simp

/-- A bilinear form on a tangent space, read in the tangent frame at `x₀`. -/
private lemma bilinearForm_frame_apply (x₀ y : S) (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (b : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, b⟩).2 v w =
      b ((trivializationAt E (TangentSpace I) x₀).symm y v) ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] Bundle.Trivial S ℝ x)
    x₀ y x₀ y b v w = _
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp

end Frames

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A Riemannian metric read in the tangent frame at `x₀` is invertible, as a map from the model
space to its dual space. -/
private lemma metric_frame_isInvertible (ρ : SmoothRiemannianMetric I S) (x₀ y : S)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContinuousLinearMap.IsInvertible (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, ρ.inner y⟩).2 := by
  refine PositiveMetric.isInvertible_of_pos _ fun u hu ↦ ?_
  rw [bilinearForm_frame_apply x₀ y hy]
  refine ρ.pos y _ fun h ↦ hu ?_
  have h1 := ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy).symm.map_eq_zero_iff (x := u)
  exact h1.1 h

/-- The vector field that a Riemannian metric associates with a smooth one-form is smooth. -/
theorem GradientField.raiseForm {ρ : SmoothRiemannianMetric I S} (α : SmoothOneForm I S) :
    ∃ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ x, V x = (ρ.inner x).inverse (α x) := by
  refine ⟨⟨fun x ↦ (ρ.inner x).inverse (α x), fun x₀ ↦ ?_⟩, fun _ ↦ rfl⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [Bundle.contMDiffAt_section]
  let G : S → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, ρ.inner y⟩).2
  let a : S → E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, α y⟩).2
  have hG : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀).1 (ρ.contMDiff x₀)
  have ha : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ a x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀).1 (α.contMDiff x₀)
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hinv : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞ (fun y ↦ (G y).inverse) x₀ :=
    (metric_frame_isInvertible ρ x₀ x₀ hx₀).contDiffAt_map_inverse.contMDiffAt.comp x₀ hG
  refine (hinv.clm_apply ha).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀] with y hy
  refine ((metric_frame_isInvertible ρ x₀ y hy).inverse_apply_eq.2 ?_).symm
  ext w
  have hc : (trivializationAt E (TangentSpace I) x₀).symm y
      (trivializationAt E (TangentSpace I) x₀ ⟨y, (ρ.inner y).inverse (α y)⟩).2 = (ρ.inner y).inverse (α y) :=
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy).symm_apply_apply _
  have hs : ρ.inner y ((ρ.inner y).inverse (α y)) = α y :=
    ((PositiveMetric.invertible ρ y).inverse_apply_eq.1 rfl).symm
  rw [oneForm_frame_apply x₀ y hy, bilinearForm_frame_apply x₀ y hy, hc, hs]

/-- Check of `metricGradient`: the gradient of a smooth function is a smooth vector field. So the
Lie derivative along it is meaningful. -/
theorem exists_smoothVectorField_eq_metricGradient (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) :
    ∃ u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ x, u x = metricGradient ρ f x := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  obtain ⟨V, hV⟩ := GradientField.raiseForm (ρ := ρ) α
  exact ⟨V, fun x ↦ by rw [hV, hα, metricGradient]⟩

end Gradient

end Kallenberg.Internal.StochasticGeometry
