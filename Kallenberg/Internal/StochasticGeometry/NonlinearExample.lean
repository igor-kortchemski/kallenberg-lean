/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FormBundles

/-! # Auxiliary results: A homogeneous nonadditive assignment

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped NNReal Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Auxiliary constructions for the counterexample -/

/-- The constant semimartingale covariation of two constant continuous semimartingales is zero. -/
private lemma isSemimartingaleCovariation_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) (c d : ℝ) :
    IsSemimartingaleCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ c) (fun (_ : ℝ≥0) (_ : Ω) ↦ d) (fun _ _ ↦ 0) := by
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ _ ↦ 0) :=
    { adapted := adapted_const 𝓕 c
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ c) measurable_const).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := ae_of_all _ fun _ ↦ continuous_const
      zero_variation := ae_of_all _ fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := Filter.Eventually.of_forall fun _ _ ↦ by simp }
  have hYdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ _ ↦ d) (fun _ _ ↦ d) (fun _ _ ↦ 0) :=
    { adapted := adapted_const 𝓕 d
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ d) measurable_const).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := ae_of_all _ fun _ ↦ continuous_const
      zero_variation := ae_of_all _ fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := Filter.Eventually.of_forall fun _ _ ↦ by simp }
  exact isSemimartingaleCovariation_of_finiteVariation h𝓕 ⟨_, _, hXdec⟩ hYdec
    (Filter.Eventually.of_forall fun _ _ ↦ rfl)

/-- A constant real process is a continuous semimartingale. -/
private lemma isContinuousSemimartingale_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} (c : ℝ) :
    IsContinuousSemimartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ c) := by
  refine ⟨fun _ _ ↦ c, fun _ _ ↦ 0, ?_⟩
  refine ⟨adapted_const 𝓕 c, ?_, adapted_const 𝓕 (0 : ℝ), ae_of_all _ fun _ ↦ continuous_const,
    ae_of_all _ fun _ ↦ rfl, hasLocallyFiniteVariation_zero,
    Filter.Eventually.of_forall fun _ _ ↦ by simp⟩
  exact (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ c) measurable_const).1

/-- The zero process in `ℝ²` is a manifold semimartingale. -/
private lemma isManifoldSemimartingale_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) :
    IsManifoldSemimartingale 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : Fin 2 → ℝ)) := by
  rw [isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕]
  intro i
  simpa using isContinuousSemimartingale_const (Ω := Ω) (P := P) (𝓕 := 𝓕) (0 : ℝ)

/-- The standard coordinate projection as a smooth function on `ℝ²`. -/
private noncomputable def coordSmooth (i : Fin 2) : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯ :=
  ⟨ContinuousLinearMap.proj i, (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff⟩

/-- The `i`-th standard basis vector, as a tangent vector at `0` in `ℝ²`. -/
private def basisVec (i : Fin 2) : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (0 : Fin 2 → ℝ) :=
  Pi.single i (1 : ℝ)

/-- The differential of a coordinate projection on the `i`-th standard basis vector. -/
private lemma mvfderiv_coordSmooth_basisVec (i j : Fin 2) :
    mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth j) (0 : Fin 2 → ℝ) (basisVec i) = if i = j then 1 else 0 := by
  have h := (Kallenberg.mvfderiv_coordVector (LocalCoordinates.cartesian 2)
    (x := (0 : Fin 2 → ℝ)) (by simp) i).1 j
  rw [(Kallenberg.cartesian_coordVector_and_coordDeriv i (0 : Fin 2 → ℝ)).2.1] at h
  change mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun y : Fin 2 → ℝ ↦ y j) 0 (Pi.single i (1 : ℝ)) =
    if i = j then 1 else 0
  simpa [LocalCoordinates.cartesian] using h

/-- The matrix of a bilinear form at the origin in the standard basis of `ℝ²`. -/
private noncomputable def formMatrix (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))
    (i j : Fin 2) : ℝ :=
  b 0 (basisVec i) (basisVec j)

/-- The scalar coefficient used to define the nonadditive assignment. -/
private noncomputable def formCoeff (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)) : ℝ :=
  if formMatrix b 0 0 * formMatrix b 1 1 = formMatrix b 0 1 * formMatrix b 1 0 then 0 else formMatrix b 0 0

/-- The matrix of a scalar multiple of a bilinear form. -/
private lemma formMatrix_smul (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
    (b b' : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))
    (hb' : ∀ x, b' x = f x • b x) (i j : Fin 2) :
    formMatrix b' i j = f 0 * formMatrix b i j := by
  unfold formMatrix
  have h := hb' 0
  calc
    b' 0 (basisVec i) (basisVec j) = (f 0 • b 0) (basisVec i) (basisVec j) := by rw [h]
    _ = f 0 * (b 0 (basisVec i) (basisVec j)) := by simp [smul_eq_mul]

/-- The scalar coefficient is homogeneous in the expected sense. -/
private lemma formCoeff_smul (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
    (b b' : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))
    (hb' : ∀ x, b' x = f x • b x) :
    formCoeff b' = f 0 * formCoeff b := by
  by_cases h0 : f 0 = 0
  · have hA : ∀ i j, formMatrix b' i j = 0 := by
      intro i j
      rw [formMatrix_smul f b b' hb' i j, h0, zero_mul]
    have hdet' : formMatrix b' 0 0 * formMatrix b' 1 1 = formMatrix b' 0 1 * formMatrix b' 1 0 := by
      simp [hA]
    rw [formCoeff, ite_eq_left hdet', h0, zero_mul]
  · have hA : ∀ i j, formMatrix b' i j = f 0 * formMatrix b i j := formMatrix_smul f b b' hb'
    unfold formCoeff
    by_cases hdet : formMatrix b 0 0 * formMatrix b 1 1 = formMatrix b 0 1 * formMatrix b 1 0
    · have hdet' : formMatrix b' 0 0 * formMatrix b' 1 1 = formMatrix b' 0 1 * formMatrix b' 1 0 := by
        rw [hA 0 0, hA 1 1, hA 0 1, hA 1 0]
        calc
          f 0 * formMatrix b 0 0 * (f 0 * formMatrix b 1 1) =
              f 0 * f 0 * (formMatrix b 0 0 * formMatrix b 1 1) := by ring
          _ = f 0 * f 0 * (formMatrix b 0 1 * formMatrix b 1 0) := by rw [hdet]
          _ = f 0 * formMatrix b 0 1 * (f 0 * formMatrix b 1 0) := by ring
      rw [ite_eq_left hdet', ite_eq_left hdet, mul_zero]
    · have hdet' : formMatrix b' 0 0 * formMatrix b' 1 1 ≠ formMatrix b' 0 1 * formMatrix b' 1 0 := by
        intro h
        apply hdet
        rw [hA 0 0, hA 1 1, hA 0 1, hA 1 0] at h
        have hsq : f 0 * f 0 ≠ 0 := mul_ne_zero h0 h0
        have h' : f 0 * f 0 * (formMatrix b 0 0 * formMatrix b 1 1) =
            f 0 * f 0 * (formMatrix b 0 1 * formMatrix b 1 0) := by
          calc
            f 0 * f 0 * (formMatrix b 0 0 * formMatrix b 1 1) =
                (f 0 * formMatrix b 0 0) * (f 0 * formMatrix b 1 1) := by ring
            _ = (f 0 * formMatrix b 0 1) * (f 0 * formMatrix b 1 0) := h
            _ = f 0 * f 0 * (formMatrix b 0 1 * formMatrix b 1 0) := by ring
        exact mul_left_cancel₀ hsq h'
      rw [ite_eq_right hdet', ite_eq_right hdet, hA 0 0]

/-- The bilinear form on `ℝ²` determined by a tensor product has the given values on the standard
basis. -/
private lemma formMatrix_tensor (f g : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
    (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))
    (hb : ∀ x, b x = tensorForm 𝓘(ℝ, Fin 2 → ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f x)
      (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g x) x) (i j : Fin 2) :
    formMatrix b i j = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f 0 (basisVec i) *
      mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g 0 (basisVec j) := by
  unfold formMatrix
  rw [hb 0]
  simp [tensorForm, ContinuousLinearMap.smulRight_apply]

/-- A tensor product of differentials has zero coefficient, since its matrix has rank at most one.
-/
private lemma formCoeff_tensor (f g : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
    (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))
    (hb : ∀ x, b x = tensorForm 𝓘(ℝ, Fin 2 → ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f x)
      (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g x) x) :
    formCoeff b = 0 := by
  have hA : ∀ i j, formMatrix b i j = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f 0 (basisVec i) *
      mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g 0 (basisVec j) := formMatrix_tensor f g b hb
  have hdet : formMatrix b 0 0 * formMatrix b 1 1 = formMatrix b 0 1 * formMatrix b 1 0 := by
    rw [hA 0 0, hA 1 1, hA 0 1, hA 1 0]
    ring
  simp [formCoeff, hdet]

/-- The integral of a constant against `t ↦ c t`. -/
private lemma finiteVariationIntegral_const_mul_linear (f0 c : ℝ) (t : ℝ≥0) (ω : Unit) :
    finiteVariationIntegral (fun (_ : ℝ≥0) (_ : Unit) ↦ f0) (fun s _ ↦ c * (s : ℝ)) t ω =
      f0 * (c * (t : ℝ)) := by
  simp only [finiteVariationIntegral]
  have hmono : Monotone (fun t : ℝ≥0 ↦ (t : ℝ)) := fun _ _ h ↦ by exact_mod_cast h
  have hxvar : LocallyBoundedVariationOn (fun s : ℝ≥0 ↦ c * (s : ℝ)) Set.univ :=
    locallyBoundedVariationOn_const_mul (locallyBoundedVariationOn_of_monotone hmono) c
  have hxrc : IsRightContinuous (fun s : ℝ≥0 ↦ c * (s : ℝ)) :=
    (continuous_const.mul NNReal.continuous_coe).isRightContinuous
  calc
    pathIntegral (fun _ : ℝ≥0 ↦ f0) (fun s : ℝ≥0 ↦ c * (s : ℝ)) t
        = pathIntegral (fun s : ℝ≥0 ↦ f0 * (1 : ℝ)) (fun s : ℝ≥0 ↦ c * (s : ℝ)) t := by simp
    _ = f0 * pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) (fun s : ℝ≥0 ↦ c * (s : ℝ)) t :=
          pathIntegral_const_mul f0 (fun _ : ℝ≥0 ↦ (1 : ℝ)) (fun s : ℝ≥0 ↦ c * (s : ℝ)) t
    _ = f0 * (c * (t : ℝ)) := by
          rw [(pathIntegral_spec hxvar hxrc).2.1 t]
          simp

/-- [kallenberg2021], Theorem 35.1: linearity cannot be omitted in the assignment of covariations to
forms. -/
theorem exists_tensor_smul_not_isManifoldCovariation :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → Fin 2 → ℝ) (B : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) → ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsManifoldSemimartingale 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P X ∧
        (∀ b, Adapted 𝓕 (B b) ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ B b t ω) ∧
          (∀ᵐ ω ∂P, B b 0 ω = 0) ∧ HasLocallyFiniteVariation P (B b)) ∧
        (∀ (f g : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
          (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)),
          (∀ x, b x = tensorForm 𝓘(ℝ, Fin 2 → ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f x)
            (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g x) x) →
            IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) (B b)) ∧
        (∀ (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯)
          (b b' : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)), (∀ x, b' x = f x • b x) →
            Indistinguishable P (B b') (finiteVariationIntegral (fun t ω ↦ f (X t ω)) (B b))) ∧
        ∃ b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ),
          ¬ IsManifoldCovariation 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P X b (B b) := by
  classical
  let P : Measure Unit := Measure.dirac ()
  let 𝓕 : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit) := ⊤
  let X : ℝ≥0 → Unit → Fin 2 → ℝ := fun _ _ ↦ 0
  let B : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) → ℝ≥0 → Unit → ℝ :=
    fun b t _ ↦ formCoeff b * (t : ℝ)
  have hP : IsProbabilityMeasure P := inferInstance
  have hrc : 𝓕.IsRightContinuous := by
    constructor
    intro t s _
    trivial
  have hcomp : 𝓕.IsCompleteFor P := by
    refine ⟨?_, ?_⟩
    · constructor
      intro s _
      trivial
    · intro t s _
      trivial
  have hX : IsManifoldSemimartingale 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P X := by
    simpa [X] using isManifoldSemimartingale_zero (Ω := Unit) (P := P) (𝓕 := 𝓕) hcomp
  refine ⟨Unit, ⊤, P, 𝓕, X, B, hP, hrc, hcomp, hX, ?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      exact measurable_const
    · filter_upwards with ω
      simp only [B]
      exact continuous_const.mul NNReal.continuous_coe
    · filter_upwards with ω
      simp [B]
    · filter_upwards with ω
      have hmono : Monotone (fun t : ℝ≥0 ↦ (t : ℝ)) := fun _ _ h ↦ by exact_mod_cast h
      have h1 : LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (t : ℝ)) Set.univ :=
        locallyBoundedVariationOn_of_monotone hmono
      have h2 := locallyBoundedVariationOn_const_mul h1 (formCoeff b)
      simpa [B] using h2
  · intro f g b hb
    have hc : formCoeff b = 0 := formCoeff_tensor f g b hb
    have hBzero : B b = fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simp [B, hc]
    rw [hBzero]
    have hf : (fun t ω ↦ f (X t ω)) = fun _ _ ↦ f 0 := by
      funext t ω
      simp [X]
    have hg : (fun t ω ↦ g (X t ω)) = fun _ _ ↦ g 0 := by
      funext t ω
      simp [X]
    rw [hf, hg]
    exact isSemimartingaleCovariation_const (P := P) (𝓕 := 𝓕) hcomp (f 0) (g 0)
  · intro f b b' hb'
    have hc := formCoeff_smul f b b' hb'
    have hB : B b' = fun (t : ℝ≥0) (_ : Unit) ↦ f 0 * (formCoeff b * (t : ℝ)) := by
      funext t ω
      simp [B, hc]
      ring
    have hFV : ∀ t ω, finiteVariationIntegral (fun t ω ↦ f (X t ω)) (B b) t ω =
        f 0 * (formCoeff b * (t : ℝ)) := by
      intro t ω
      have hf : (fun t ω ↦ f (X t ω)) = fun _ _ ↦ f 0 := by
        funext t ω
        simp [X]
      rw [hf]
      have hBs : B b = fun (s : ℝ≥0) (_ : Unit) ↦ formCoeff b * (s : ℝ) := rfl
      rw [hBs]
      exact finiteVariationIntegral_const_mul_linear (f 0) (formCoeff b) t ω
    filter_upwards with ω t
    rw [hB, hFV t ω]
  · obtain ⟨α0, hα0⟩ := exists_smoothOneForm_eq_mvfderiv (coordSmooth 0)
    obtain ⟨α1, hα1⟩ := exists_smoothOneForm_eq_mvfderiv (coordSmooth 1)
    obtain ⟨b0, hb0⟩ := exists_smoothBilinearForm_eq_tensorForm α0 α0
    obtain ⟨b1, hb1⟩ := exists_smoothBilinearForm_eq_tensorForm α1 α1
    let b := b0 + b1
    have hb_apply : ∀ (x : Fin 2 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x), b x u v =
        mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x u *
          mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x v +
        mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x u *
          mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x v := by
      intro x u v
      have h0 : b0 x u v = α0 x u * α0 x v := (hb0 x).2 u v
      have h1 : b1 x u v = α1 x u * α1 x v := (hb1 x).2 u v
      have h0' : α0 x u = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x u :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x →L[ℝ] ℝ ↦ L u) (hα0 x)
      have h1' : α1 x u = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x u :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x →L[ℝ] ℝ ↦ L u) (hα1 x)
      have h0'' : α0 x v = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x v :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x →L[ℝ] ℝ ↦ L v) (hα0 x)
      have h1'' : α1 x v = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x v :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x →L[ℝ] ℝ ↦ L v) (hα1 x)
      change (b0 + b1) x u v = _
      calc
        (b0 + b1) x u v = b0 x u v + b1 x u v := rfl
        _ = α0 x u * α0 x v + α1 x u * α1 x v := by rw [h0, h1]
        _ = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x u *
              mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 0) x v +
            mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x u *
              mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth 1) x v := by
              rw [h0', h0'', h1', h1'']
    have hb_eq_sum : ∀ (x : Fin 2 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x), b x u v =
        ∑ i : Fin 2, (1 : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯) x *
          (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth i) x u *
            mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (coordSmooth i) x v) := by
      intro x u v
      rw [Fin.sum_univ_two]
      simpa using hb_apply x u v
    have hC : ∀ i : Fin 2, IsSemimartingaleCovariation 𝓕 P
        (fun t ω ↦ coordSmooth i (X t ω)) (fun t ω ↦ coordSmooth i (X t ω)) (fun _ _ ↦ 0) := by
      intro i
      simpa [X] using isSemimartingaleCovariation_const (Ω := Unit) (P := P) (𝓕 := 𝓕) hcomp
        (coordSmooth i 0) (coordSmooth i 0)
    have hdiff := (isManifoldCovariation_iff_of_eq_sum (I := 𝓘(ℝ, Fin 2 → ℝ)) (S := Fin 2 → ℝ)
      (P := P) (𝓕 := 𝓕) hcomp (X := X) hX (b := b) (N := 2)
      (a := fun _ ↦ (1 : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯))
      (f := fun i ↦ coordSmooth i) (g := fun i ↦ coordSmooth i) hb_eq_sum).2
      (fun _ _ _ ↦ (0 : ℝ)) hC
    have ha0 : formMatrix b 0 0 = 1 := by
      rw [formMatrix, hb_apply, mvfderiv_coordSmooth_basisVec 0 0, mvfderiv_coordSmooth_basisVec 0 1]
      simp
    have ha01 : formMatrix b 0 1 = 0 := by
      rw [formMatrix, hb_apply, mvfderiv_coordSmooth_basisVec 0 0, mvfderiv_coordSmooth_basisVec 1 0,
        mvfderiv_coordSmooth_basisVec 0 1, mvfderiv_coordSmooth_basisVec 1 1]
      simp
    have ha10 : formMatrix b 1 0 = 0 := by
      rw [formMatrix, hb_apply, mvfderiv_coordSmooth_basisVec 1 0, mvfderiv_coordSmooth_basisVec 0 0,
        mvfderiv_coordSmooth_basisVec 1 1, mvfderiv_coordSmooth_basisVec 0 1]
      simp
    have ha11 : formMatrix b 1 1 = 1 := by
      rw [formMatrix, hb_apply, mvfderiv_coordSmooth_basisVec 1 0, mvfderiv_coordSmooth_basisVec 1 1]
      simp
    have hc : formCoeff b = 1 := by
      simp [formCoeff, ha0, ha01, ha10, ha11]
    refine ⟨b, ?_⟩
    intro hV
    have hV_ind : Indistinguishable P (B b)
        (fun t ω ↦ ∑ i : Fin 2, finiteVariationIntegral
          (fun s ω ↦ (1 : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯) (X s ω))
          (fun _ _ ↦ (0 : ℝ)) t ω) :=
      (hdiff (B b)).mp hV |>.2
    have hV_ind0 : Indistinguishable P (B b) (fun _ _ ↦ (0 : ℝ)) := by
      filter_upwards [hV_ind] with ω hω t
      rw [hω t]
      simp [Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right]
    have hBzero : ∀ t : ℝ≥0, B b t () = 0 := by
      have h0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B b t ω = 0 := hV_ind0
      have h : ∀ᵐ ω ∂(Measure.dirac ()), ∀ t : ℝ≥0, B b t ω = 0 := by
        simpa [P] using h0
      rw [ae_dirac_eq] at h
      simpa using h
    have h1 : B b 1 () = 1 := by
      simp [B, hc]
    have h0 : B b 1 () = 0 := hBzero 1
    rw [h1] at h0
    exact one_ne_zero h0
