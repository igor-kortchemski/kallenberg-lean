/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
public import Kallenberg.Internal.StochasticGeometry.GradientField
-- opened for the private lemmas `metric_frame_isInvertible` and `bilinearForm_frame_apply`
import all Kallenberg.Internal.StochasticGeometry.GradientField
import Kallenberg.Internal.StochasticGeometry.CovFromHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Auxiliary results: Smoothness from the Koszul identity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold Bundle

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

section Scalars

variable [Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : S ↦ TangentSpace I x)]

/-- The metric product of the Levi-Civita derivative of a smooth field along a smooth field with a
smooth field is smooth, by the Koszul formula. -/
private lemma contMDiffAt_inner_leviCivita {U V W : ∀ y : S, TangentSpace I y} {x : S}
    (hU : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, U y⟩ : TangentBundle I S)) z)
    (hV : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) z)
    (hW : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle I S)) z) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ inner ℝ (CovariantDerivative.leviCivitaConnection I S V y (U y)) (W y)) x := by
  have hin {X Y : ∀ y : S, TangentSpace I y} (hX : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I S)) x)
      (hY : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle I S)) x) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) x :=
    ContMDiffAt.inner_bundle (E := fun x : S ↦ TangentSpace I x) (b := fun y : S ↦ y) hX hY
  have hu := hU.self_of_nhds
  have hv := hV.self_of_nhds
  have hw := hW.self_of_nhds
  have hE : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) S := by simpa using ‹IsManifold I ∞ S›
  have hS₂ : IsManifold I (minSmoothness ℝ 2) S := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have h := ((((((CovFromHessian.contMDiffAt_apply (hin hv hw) hu).add (CovFromHessian.contMDiffAt_apply (hin hw hu) hv)).sub
    (CovFromHessian.contMDiffAt_apply (hin hu hv) hw)).sub (hin hv (ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hu hw (by simp)))).sub
    (hin hw (ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hv hu (by simp)))).add
    (hin hu (ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hw hv (by simp)))).mul
    (contMDiffAt_const (c := (2 : ℝ)⁻¹))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hU, hV, hW] with y hy₁ hy₂ hy₃
  exact (CovariantDerivative.leviCivitaConnection_apply_inner I (hy₁.mdifferentiableAt (by simp)) (hy₂.mdifferentiableAt (by simp))
    (hy₃.mdifferentiableAt (by simp))).trans (div_eq_mul_inv _ _)

end Scalars

/-- A family of endomorphisms of the tangent spaces is smooth if its composition with a Riemannian
metric is a smooth bilinear form. -/
private lemma contMDiff_of_metric_comp (ρ : SmoothRiemannianMetric I S) (b : SmoothBilinearForm I S)
    (A : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x) (h : ∀ (x : S) (u w : TangentSpace I x), b x u w = ρ.inner x (A x u) w) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (A x)) := by
  intro x₀
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [Bundle.contMDiffAt_section]
  let G : S → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, ρ.inner y⟩).2
  let B : S → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, b y⟩).2
  have hG : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀).1 (ρ.contMDiff x₀)
  have hB : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀).1 (b.contMDiff x₀)
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hinv : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞ (fun y ↦ (G y).inverse) x₀ :=
    (metric_frame_isInvertible ρ x₀ x₀ hx₀).contDiffAt_map_inverse.contMDiffAt.comp x₀ hG
  refine (hinv.clm_comp hB).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀] with y hy
  ext v
  refine ((metric_frame_isInvertible ρ x₀ y hy).inverse_apply_eq.2 ?_).symm
  ext w
  have hA : (trivializationAt (E →L[ℝ] E) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀ ⟨y, A y⟩).2 v =
      (trivializationAt E (TangentSpace I) x₀ ⟨y, A y ((trivializationAt E (TangentSpace I) x₀).symm y v)⟩).2 := by
    rw [hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ y x₀ y (A y) v = _
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    rfl
  have hc : (trivializationAt E (TangentSpace I) x₀).symm y
      (trivializationAt E (TangentSpace I) x₀ ⟨y, A y ((trivializationAt E (TangentSpace I) x₀).symm y v)⟩).2 =
        A y ((trivializationAt E (TangentSpace I) x₀).symm y v) :=
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy).symm_apply_apply _
  refine (bilinearForm_frame_apply x₀ y hy (b y) v w).trans ?_
  rw [hA, bilinearForm_frame_apply x₀ y hy, hc, h]

/-- The Levi-Civita connection of a smooth Riemannian metric is a smooth connection. The proof does
not use that the manifold has no boundary. -/
theorem KoszulSmooth.smooth (ρ : SmoothRiemannianMetric I S) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.leviCivitaConnection I S) ∞ := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {V} hV ↦ ?_⟩
  have hV' : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) := by
    rw [contMDiffOn_univ] at hV
    exact hV.of_le (by simp)
  obtain ⟨b, hb⟩ := FrameCalculus.exists_smoothBilinearForm_eq (I := I) (S := S)
    (fun x ↦ (ρ.inner x).comp (CovariantDerivative.leviCivitaConnection I S V x))
    fun x U W hU hW ↦ contMDiffAt_inner_leviCivita hU (Eventually.of_forall fun z ↦ hV' z) hW
  rw [contMDiffOn_univ]
  exact contMDiff_of_metric_comp ρ b _ fun x u w ↦ by rw [hb]; rfl

end Kallenberg.Internal.StochasticGeometry
