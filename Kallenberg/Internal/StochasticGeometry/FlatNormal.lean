/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales

/-! # Auxiliary results: Normal drift in full dimension

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The tangent space of a Euclidean space, embedded in itself by the identity, is the whole space.
-/
theorem EuclideanCoordinates.embeddedTangentSpace_id {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) :
    embeddedTangentSpace 𝓘(ℝ, F) (id : F → F) x = ⊤ := by
  unfold embeddedTangentSpace
  rw [mvfderiv_eq_fderiv, fderiv_id]
  exact LinearMap.range_id

/-- The integral of the process `0` is `0`, for every integrator, every time and every `ω`: no
regularity of the paths of the integrator is needed. -/
theorem EuclideanCoordinates.finiteVariationIntegral_zero_left {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun _ _ ↦ 0) C t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral]

namespace EuclideanCoordinates

/-- The coordinate `x ↦ x i` of `ℝ^d`, as a smooth function. -/
private def coord {d : ℕ} (i : Fin d) : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ :=
  ⟨fun y ↦ y i, (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contMDiff⟩

/-- The differential of the coordinate `x ↦ x i` is the projection. -/
private lemma mvfderiv_coord {d : ℕ} (i : Fin d) (x : Fin d → ℝ) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin d → ℝ) (coord i) x v = (show Fin d → ℝ from v) i := by
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x i))
    ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) (fun u : Fin d → ℝ ↦ u i) x) v) = _
  have h : (fun u : Fin d → ℝ ↦ u i) = (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The flat Hessian of a coordinate projection is zero, by constancy of the derivative. -/
private lemma flatConnection_hessian_coord {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    (flatConnection (Fin d → ℝ)).hessian (coord i) x = 0 := by
  ext u v
  change fderiv ℝ (fderiv ℝ fun y : Fin d → ℝ ↦ y i) x u v = 0
  have h1 : fderiv ℝ (fun y : Fin d → ℝ ↦ y i) =
      fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :
        (Fin d → ℝ) →L[ℝ] ℝ) := by
    funext y
    exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) i y).fderiv
  rw [h1, fderiv_fun_const]
  rfl

/-- The `i`-th coordinate projection of `EuclideanSpace ℝ (Fin d)`, as a smooth function. -/
private noncomputable def euclideanCoord (d : ℕ) (i : Fin d) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ :=
  ⟨(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
    ContinuousLinearMap.contMDiff (n := ∞) _⟩

/-- The `i`-th coordinate projection of `EuclideanSpace ℝ (Fin d)` evaluates to the `i`-th
coordinate. -/
private lemma euclideanCoord_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanCoord d i : EuclideanSpace ℝ (Fin d) → ℝ) x = x i := rfl

/-- The derivative of the `i`-th coordinate of `EuclideanSpace ℝ (Fin d)` is the `i`-th projection.
-/
private lemma fderiv_euclideanCoord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) => y i) =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) from rfl]
  exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

/-- The differential of the `i`-th coordinate of `EuclideanSpace ℝ (Fin d)` is the `i`-th
coordinate. -/
private lemma mvfderiv_euclideanCoord {d : ℕ} (i : Fin d) (x u : EuclideanSpace ℝ (Fin d)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanCoord d i : EuclideanSpace ℝ (Fin d) → ℝ) x u = u i := by
  rw [mvfderiv_eq_fderiv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L u) (fderiv_euclideanCoord i x)

/-- The flat Hessian of a coordinate of `EuclideanSpace ℝ (Fin d)` is zero. -/
private lemma flatConnection_hessian_euclideanCoord {d : ℕ} (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (flatConnection (EuclideanSpace ℝ (Fin d))).hessian (euclideanCoord d i) x = 0 := by
  ext u v
  let u' : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace x u
  let v' : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace x v
  change (flatConnection (EuclideanSpace ℝ (Fin d))).hessian (euclideanCoord d i) x u' v' = 0
  rw [Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_apply]
  rw [iteratedFDeriv_two_apply]
  have hfd : fderiv ℝ (euclideanCoord d i : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun _ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    funext y
    rw [show (euclideanCoord d i : EuclideanSpace ℝ (Fin d) → ℝ) =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) from rfl]
    exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  rw [hfd]
  simp

/-- The products of the coordinate differentials of `EuclideanSpace ℝ (Fin n)` are smooth forms with
constant coefficients. -/
private lemma exists_coordForm {n : ℕ} (i j : Fin n) :
    ∃ T : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      (∀ y, T y = tensorForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (euclideanCoord n i) x)
        (fun x ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (euclideanCoord n j) x) y) ∧
      ∀ (y u v : EuclideanSpace ℝ (Fin n)), T y u v = u i * v j := by
  obtain ⟨α, hα⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (euclideanCoord n i)
  obtain ⟨β, hβ⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (euclideanCoord n j)
  obtain ⟨T, hT⟩ := Kallenberg.exists_smoothBilinearForm_eq_tensorForm α β
  refine ⟨T, fun y ↦ ?_, fun y u v ↦ ?_⟩
  · rw [(hT y).1, tensorForm, tensorForm, hα, hβ]
  · refine ((hT y).2 u v).trans ?_
    rw [hα, hβ]
    exact congrArg₂ (· * ·) (mvfderiv_euclideanCoord i y u) (mvfderiv_euclideanCoord j y v)

end EuclideanCoordinates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

namespace EuclideanCoordinates

/-- A manifold covariation of the zero bilinear form vanishes indistinguishably. -/
private lemma isManifoldCovariation_indistinguishable_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X : ℝ≥0 → Ω → F}
    {b : SmoothBilinearForm 𝓘(ℝ, F) F}
    {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation 𝓘(ℝ, F) 𝓕 P X b V) (hb : ∀ x, b x = 0) :
    Indistinguishable P V (fun _ _ => (0 : ℝ)) := by
  have hiff := Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_iff_of_eq_sum
    (I := 𝓘(ℝ, F)) (S := F) h𝓕 hV.isManifoldSemimartingale (b := b) (N := 0)
    (a := fun i : Fin 0 => i.elim0) (f := fun i : Fin 0 => i.elim0)
    (g := fun i : Fin 0 => i.elim0) (by intro x u v; simp [hb])
  have h := (hiff.2 (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) V).1 hV
  simpa using h.2

end EuclideanCoordinates

/-- Check of `IsNormalDrift` in the flat case: for `S = ℝ^n` only the vector `0` is orthogonal to
`S`, and the processes with a normal drift are the continuous local martingales. -/
theorem exists_isNormalDrift_id_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    (∃ H C, IsNormalDrift 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id 𝓕 P X H C) ↔ IsContinuousLocalMartingale 𝓕 P X := by
  rw [Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕]
  constructor
  · rintro ⟨H, C, h⟩ i
    have hH : ∀ t ω, H t ω = 0 := fun t ω ↦ by
      have h1 := h.orthogonal t ω
      rwa [EuclideanCoordinates.embeddedTangentSpace_id, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h1
    have h2 := h.isContinuousLocalMartingale i
    simpa only [hH, PiLp.zero_apply, EuclideanCoordinates.finiteVariationIntegral_zero_left, sub_zero, id_eq] using h2
  · intro h
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_⟩
    exact
      { continuous := .of_forall fun _ ↦ continuous_const
        monotone := .of_forall fun _ ↦ monotone_const
        measurable_clock := fun _ ↦ measurable_const
        measurable := measurable_const
        bounded := ⟨0, fun _ _ ↦ by simp⟩
        orthogonal := fun _ _ ↦ Submodule.zero_mem _
        isContinuousLocalMartingale := fun i ↦ by
          simpa only [PiLp.zero_apply, EuclideanCoordinates.finiteVariationIntegral_zero_left, sub_zero, id_eq] using h i }

end Kallenberg.Internal.StochasticGeometry
