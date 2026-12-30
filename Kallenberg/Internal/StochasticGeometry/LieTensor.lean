/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
import Kallenberg.Internal.StochasticGeometry.CovFromHessian
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Auxiliary results: Smooth tensorial Lie derivative

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Tensoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The value of a smooth bilinear form on two vector fields that are differentiable at a point is
differentiable at this point. -/
theorem LieTensor.mdifferentiableAt_apply (b : SmoothBilinearForm I S) {v w : ∀ y : S, TangentSpace I y} {x : S}
    (hv : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x)
    (hw : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ b y (v y) (w y)) x := by
  have hb := (b.contMDiff x).mdifferentiableAt (by simp)
  have h := MDifferentiableAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := fun y : S ↦ TangentSpace I y)
    (E₂ := fun y : S ↦ TangentSpace I y) (E₃ := fun _ : S ↦ ℝ) (b := fun y : S ↦ y) hb hv hw
  exact ((mdifferentiableAt_totalSpace _ _).1 h).2

/-- The value of a smooth bilinear form on two vector fields that are smooth at a point is smooth at
this point. -/
theorem LieTensor.contMDiffAt_apply (b : SmoothBilinearForm I S) {v w : ∀ y : S, TangentSpace I y} {x : S}
    (hv : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x)
    (hw : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ b y (v y) (w y)) x := by
  have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := fun y : S ↦ TangentSpace I y)
    (E₂ := fun y : S ↦ TangentSpace I y) (E₃ := fun _ : S ↦ ℝ) (b := fun y : S ↦ y) (b.contMDiff x) hv hw
  exact (Bundle.contMDiffAt_totalSpace.1 h).2

variable [CompleteSpace E]

/-- The Lie derivative of a smooth bilinear form is tensorial in its first field. The field `u` is
arbitrary. -/
theorem LieTensor.tensorialAt_left (u : ∀ y : S, TangentSpace I y) (b : SmoothBilinearForm I S) {w : ∀ y : S, TangentSpace I y} {x : S}
    (hw : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x) :
    TensorialAt I E (fun v : ∀ y : S, TangentSpace I y ↦ lieDerivativeBilinearForm u (fun y ↦ b y) v w x) x where
  smul {f v} hf hv := by
    have h₁ : (fun y ↦ b y ((f • v) y) (w y)) = f * fun y ↦ b y (v y) (w y) := by
      funext y
      simp
    simp only [lieDerivativeBilinearForm]
    rw [h₁, mvfderiv_mul hf (mdifferentiableAt_apply b hv hw), VectorField.mlieBracket_smul_right hf hv]
    simp
    ring
  add {v v'} hv hv' := by
    have h₁ : (fun y ↦ b y ((v + v') y) (w y)) = (fun y ↦ b y (v y) (w y)) + fun y ↦ b y (v' y) (w y) := by
      funext y
      simp
    simp only [lieDerivativeBilinearForm]
    rw [h₁, mvfderiv_add (mdifferentiableAt_apply b hv hw) (mdifferentiableAt_apply b hv' hw),
      VectorField.mlieBracket_add_right hv hv']
    simp
    ring

/-- The Lie derivative of a smooth bilinear form is tensorial in its second field. The field `u` is
arbitrary. -/
theorem LieTensor.tensorialAt_right (u : ∀ y : S, TangentSpace I y) (b : SmoothBilinearForm I S) {v : ∀ y : S, TangentSpace I y} {x : S}
    (hv : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x) :
    TensorialAt I E (fun w : ∀ y : S, TangentSpace I y ↦ lieDerivativeBilinearForm u (fun y ↦ b y) v w x) x where
  smul {f w} hf hw := by
    have h₁ : (fun y ↦ b y (v y) ((f • w) y)) = f * fun y ↦ b y (v y) (w y) := by
      funext y
      simp
    simp only [lieDerivativeBilinearForm]
    rw [h₁, mvfderiv_mul hf (mdifferentiableAt_apply b hv hw), VectorField.mlieBracket_smul_right hf hw]
    simp
    ring
  add {w w'} hw hw' := by
    have h₁ : (fun y ↦ b y (v y) ((w + w') y)) = (fun y ↦ b y (v y) (w y)) + fun y ↦ b y (v y) (w' y) := by
      funext y
      simp
    simp only [lieDerivativeBilinearForm]
    rw [h₁, mvfderiv_add (mdifferentiableAt_apply b hv hw) (mdifferentiableAt_apply b hv hw'),
      VectorField.mlieBracket_add_right hw hw']
    simp
    ring

/-- The Lie derivative of a smooth bilinear form along a smooth field, at two fields smooth at a
point, is smooth at this point. -/
theorem LieTensor.contMDiffAt_lieDerivative (b : SmoothBilinearForm I S) {u v w : ∀ y : S, TangentSpace I y} {x : S}
    (hu : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, u y⟩ : TangentBundle I S)) x)
    (hv : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x)
    (hw : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ lieDerivativeBilinearForm u (fun z ↦ b z) v w y) x := by
  have hS : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) S := by simpa using ‹IsManifold I ∞ S›
  have hS₂ : IsManifold I (minSmoothness ℝ 2) S := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hbr {X : ∀ y : S, TangentSpace I y} (hX : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I S)) x) :
      ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, VectorField.mlieBracket I u X y⟩ : TangentBundle I S)) x :=
    ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hu hX (by simp)
  exact ((CovFromHessian.contMDiffAt_apply (contMDiffAt_apply b hv hw) hu).sub (contMDiffAt_apply b (hbr hv) hw)).sub
    (contMDiffAt_apply b hv (hbr hw))

omit [CompleteSpace E] in
/-- The Lie derivative of a smooth bilinear form along a smooth field is given by one smooth
bilinear form, at all points and all pairs of fields that are differentiable at the point. -/
theorem LieTensor.exists_form [FiniteDimensional ℝ E] (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) :
    ∃ β : SmoothBilinearForm I S, ∀ (v w : ∀ y : S, TangentSpace I y) (x : S),
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x →
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x →
      β x (v x) (w x) = lieDerivativeBilinearForm u (fun y ↦ b y) v w x := by
  have hE : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS : IsManifold I (1 + 1) S := IsManifold.of_le (n := ∞) (by simp [one_add_one_eq_two])
  have hT : ContMDiffVectorBundle 1 E (TangentSpace I : S → Type _) I := inferInstance
  let B (x : S) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    TensorialAt.mkHom₂ (I := I) (F := E) (F' := E) (fun v w ↦ lieDerivativeBilinearForm u (fun y ↦ b y) v w x) x
      (fun _ hw ↦ tensorialAt_left u b hw) (fun _ hv ↦ tensorialAt_right u b hv)
  have hB (v w : ∀ y : S, TangentSpace I y) (x : S)
      (hv : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x)
      (hw : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) x) :
      B x (v x) (w x) = lieDerivativeBilinearForm u (fun y ↦ b y) v w x :=
    TensorialAt.mkHom₂_apply (I := I) (F := E) (F' := E) (fun _ hw ↦ tensorialAt_left u b hw)
      (fun _ hv ↦ tensorialAt_right u b hv) hv hw
  obtain ⟨β, hβ⟩ := FrameCalculus.exists_smoothBilinearForm_eq (I := I) (S := S) B fun x v w hv hw ↦ by
    refine (contMDiffAt_lieDerivative b (u.contMDiff x) hv.self_of_nhds hw.self_of_nhds).congr_of_eventuallyEq ?_
    filter_upwards [hv, hw] with y hvy hwy
    exact hB v w y (hvy.mdifferentiableAt (by simp)) (hwy.mdifferentiableAt (by simp))
  exact ⟨β, fun v w x hv hw ↦ by rw [hβ]; exact hB v w x hv hw⟩

end Tensoriality

section Check

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Check of `lieDerivativeBilinearForm`: for smooth data it is a smooth bilinear form: at the point
`x` it depends on the fields `v` and `w` only through `v(x)` and `w(x)`. -/
theorem exists_smoothBilinearForm_eq_lieDerivative (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (b : SmoothBilinearForm I S) :
    ∃ β : SmoothBilinearForm I S, ∀ (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
      β x (v x) (w x) = lieDerivativeBilinearForm u (fun y ↦ b y) v w x := by
  obtain ⟨β, hβ⟩ := LieTensor.exists_form u b
  exact ⟨β, fun v w x ↦ hβ v w x ((v.contMDiff x).mdifferentiableAt (by simp)) ((w.contMDiff x).mdifferentiableAt (by simp))⟩

end Check

end Kallenberg.Internal.StochasticGeometry
