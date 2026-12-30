/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.MalliavinCalculus.IntegralGradients

import Kallenberg.Conditioning.ProjectiveLimits
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-! # Auxiliary results: Two-sided Gaussian extension

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Classical decidable equality on `ℝ × H`, used for finite sets of points. -/
local instance stationaryLiftDecidableEq : DecidableEq (ℝ × H) := Classical.decEq _

/-! ### Covariance and finite-dimensional laws on `ℝ × H` -/

/-- The stationary covariance of the Ornstein--Uhlenbeck field on `ℝ × H`. -/
private def stationaryCov (p q : ℝ × H) : ℝ :=
  Real.exp (-|q.1 - p.1|) * inner ℝ p.2 q.2

/-- The covariance matrix `stationaryCov` on a finite set is positive semidefinite, as a Hadamard
product of a Gram matrix in `H` and a Gram matrix of indicator functions in `L²(ℝ)`. -/
private lemma posSemidef_stationaryCov_matrix (I : Finset (ℝ × H)) :
    (Matrix.of (fun p q : I => stationaryCov p.1 q.1)).PosSemidef := by
  classical
  let v : I → H := fun p => Real.exp (-p.1.1) • p.1.2
  let S : I → Set ℝ := fun p => Set.Icc (0 : ℝ) (Real.exp (2 * p.1.1))
  have hS : ∀ p : I, MeasurableSet (S p) := fun _ => measurableSet_Icc
  have hSfin : ∀ p : I, (volume : Measure ℝ) (S p) ≠ ∞ := fun _ => isCompact_Icc.measure_ne_top
  have hH : (Matrix.of (fun p q : I => inner ℝ (v p) (v q))).PosSemidef := by
    simpa [Matrix.gram] using Matrix.posSemidef_gram ℝ v
  have hL : (Matrix.of (fun p q : I => (volume : Measure ℝ).real (S p ∩ S q))).PosSemidef := by
    simpa using MeasureTheory.posSemidef_matrix_measure_inter
      (μ := (volume : Measure ℝ)) (s := S) hS hSfin
  have hHad : (Matrix.hadamard (Matrix.of (fun p q : I => inner ℝ (v p) (v q)))
      (Matrix.of (fun p q : I => (volume : Measure ℝ).real (S p ∩ S q)))).PosSemidef :=
    hH.hadamard hL
  convert hHad using 1
  ext p q
  simp only [Matrix.hadamard_apply, Matrix.of_apply, v, stationaryCov]
  have hval : (volume : Measure ℝ).real (S p ∩ S q) =
      min (Real.exp (2 * p.1.1)) (Real.exp (2 * q.1.1)) := by
    simp [S, Set.Icc_inter_Icc]
    constructor <;> positivity
  have hscalar : Real.exp (-p.1.1) * Real.exp (-q.1.1) *
      min (Real.exp (2 * p.1.1)) (Real.exp (2 * q.1.1)) =
      Real.exp (-|q.1.1 - p.1.1|) := by
    rcases le_total p.1.1 q.1.1 with hpq | hqp
    · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith))]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith))]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [abs_of_nonpos (by linarith)]
      ring
  symm
  calc
    inner ℝ (Real.exp (-p.1.1) • p.1.2) (Real.exp (-q.1.1) • q.1.2) *
        (volume : Measure ℝ).real (S p ∩ S q) =
        (Real.exp (-p.1.1) * Real.exp (-q.1.1)) * inner ℝ p.1.2 q.1.2 *
          min (Real.exp (2 * p.1.1)) (Real.exp (2 * q.1.1)) := by
      rw [hval, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    _ = (Real.exp (-p.1.1) * Real.exp (-q.1.1) *
          min (Real.exp (2 * p.1.1)) (Real.exp (2 * q.1.1))) * inner ℝ p.1.2 q.1.2 := by
      ring
    _ = Real.exp (-|q.1.1 - p.1.1|) * inner ℝ p.1.2 q.1.2 := by
      rw [hscalar]

/-- The centered multivariate Gaussian measure on `EuclideanSpace ℝ I` with covariance matrix
`stationaryCov`. -/
private def stationaryGaussian (I : Finset (ℝ × H)) : Measure (EuclideanSpace ℝ I) :=
  multivariateGaussian 0 (Matrix.of (fun p q : I => stationaryCov p.1 q.1))

/-- The finite-dimensional law of the stationary Ornstein--Uhlenbeck field on a finite set
`I : Finset (ℝ × H)`. -/
private def stationaryFamily (I : Finset (ℝ × H)) : Measure (I → ℝ) :=
  (stationaryGaussian I).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

/-- Each `stationaryFamily I` is a probability measure. -/
private lemma isProbabilityMeasure_stationaryFamily (I : Finset (ℝ × H)) :
    IsProbabilityMeasure (stationaryFamily I) := by
  classical
  rw [stationaryFamily, stationaryGaussian]
  infer_instance

/-- Each `stationaryFamily I` is a Gaussian measure. -/
private lemma isGaussian_stationaryFamily (I : Finset (ℝ × H)) :
    IsGaussian (stationaryFamily I) := by
  classical
  rw [stationaryFamily, stationaryGaussian,
    show ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm = ⇑(EuclideanSpace.equiv I ℝ) from rfl]
  infer_instance

/-- Up to the measurable equivalence `WithLp.ofLp`, `stationaryFamily I` is the centered
multivariate Gaussian with covariance matrix `stationaryCov`. -/
private lemma measurePreserving_ofLp_stationaryFamily (I : Finset (ℝ × H)) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ)
      (stationaryGaussian I) (stationaryFamily I) where
  measurable := by fun_prop
  map_eq := by
    classical
    rfl

/-- The integral of the identity under `stationaryFamily I` is zero. -/
private lemma integral_id_stationaryFamily (I : Finset (ℝ × H)) :
    ∫ x, x ∂stationaryFamily I = 0 := by
  classical
  rw [stationaryFamily, integral_map_equiv]
  change ∫ x : EuclideanSpace ℝ I, WithLp.ofLp x ∂stationaryGaussian I = 0
  rw [stationaryGaussian, ← PiLp.coe_continuousLinearEquiv 2 ℝ,
    ContinuousLinearEquiv.integral_comp_id_comm, integral_id_multivariateGaussian, map_zero]

/-- The mean of each coordinate under `stationaryFamily I` is zero. -/
private lemma integral_eval_stationaryFamily (I : Finset (ℝ × H)) (i : I) :
    ∫ x, x i ∂stationaryFamily I = 0 := by
  classical
  have hGaussian := isGaussian_stationaryFamily I
  conv => enter [1, 2]; change fun x : I → ℝ => ContinuousLinearMap.proj (R := ℝ) i x
  rw [ContinuousLinearMap.integral_comp_id_comm, integral_id_stationaryFamily, map_zero]
  exact IsGaussian.integrable_id

/-- The covariance of two coordinates under `stationaryFamily I` is `stationaryCov`. -/
private lemma covariance_eval_stationaryFamily (I : Finset (ℝ × H)) (i j : I) :
    cov[fun x : I → ℝ => x i, fun x : I → ℝ => x j; stationaryFamily I] =
      stationaryCov i.1 j.1 := by
  classical
  rw [stationaryFamily, covariance_map_equiv]
  change cov[fun x : EuclideanSpace ℝ I => x i, fun x : EuclideanSpace ℝ I => x j;
      stationaryGaussian I] = stationaryCov i.1 j.1
  rw [stationaryGaussian]
  simpa using covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (S := Matrix.of (fun p q : I => stationaryCov p.1 q.1))
    (posSemidef_stationaryCov_matrix I) i j

/-- The family `stationaryFamily` is projective. -/
private lemma isProjectiveMeasureFamily_stationaryFamily :
    IsProjectiveMeasureFamily (α := fun _ : ℝ × H => ℝ) stationaryFamily := by
  classical
  intro I J hJI
  nth_rw 2 [stationaryFamily]
  rw [Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ : ℝ × H => ℝ) hJI ∘
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        WithLp.ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext x
      simp
    rw [hcomp, ((measurePreserving_ofLp_stationaryFamily J).comp
      (measurePreserving_restrict₂_multivariateGaussian
        (posSemidef_stationaryCov_matrix I) hJI)).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- Existence of the stationary Gaussian measure on `(ℝ × H) → ℝ` with covariance `stationaryCov`.
-/
private lemma exists_stationaryMeasure :
    ∃ ρ : Measure ((p : ℝ × H) → ℝ), IsProbabilityMeasure ρ ∧
      IsProjectiveLimit ρ stationaryFamily := by
  classical
  have hprob : ∀ I : Finset (ℝ × H), IsProbabilityMeasure (stationaryFamily I) :=
    isProbabilityMeasure_stationaryFamily (H := H)
  refine Kallenberg.exists_isProjectiveLimit (T := ℝ × H) (X := fun _ : ℝ × H => ℝ)
    (μ := stationaryFamily (H := H)) ?_
  exact isProjectiveMeasureFamily_stationaryFamily (H := H)

/-! ### The Gaussian evaluation process on `(ℝ × H) → ℝ` -/

/-- Evaluation of a path at a point of `ℝ × H`. -/
private def evalProcess (p : ℝ × H) (x : (ℝ × H) → ℝ) : ℝ := x p

/-- The evaluation process is Gaussian under a projective limit of `stationaryFamily`. -/
private lemma isGaussianProcess_evalProcess
    {ρ : Measure ((ℝ × H) → ℝ)} (hlim : IsProjectiveLimit ρ stationaryFamily) :
    IsGaussianProcess (evalProcess (H := H)) ρ := by
  classical
  refine ⟨fun I => ?_⟩
  have hfun : (fun x : (ℝ × H) → ℝ => I.restrict (evalProcess · x)) = I.restrict := rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (Finset.measurable_restrict (X := fun _ : ℝ × H => ℝ) I).aemeasurable
  · rw [hfun, hlim I]
    exact isGaussian_stationaryFamily I

/-- Each evaluation `x ↦ x p` has mean zero under a projective limit of `stationaryFamily`. -/
private lemma integral_evalProcess
    {ρ : Measure ((ℝ × H) → ℝ)} (hlim : IsProjectiveLimit ρ stationaryFamily) (p : ℝ × H) :
    ∫ x : (ℝ × H) → ℝ, evalProcess p x ∂ρ = 0 := by
  classical
  let I : Finset (ℝ × H) := {p}
  let i : I := ⟨p, by simp [I]⟩
  have hfun : (fun x : (ℝ × H) → ℝ => evalProcess p x) =
      (fun f : I → ℝ => f i) ∘ I.restrict := by
    ext x
    rfl
  have hmap := integral_map (μ := ρ) (φ := I.restrict) (f := fun f : I → ℝ => f i)
    (by exact (Finset.measurable_restrict (X := fun _ : ℝ × H => ℝ) I).aemeasurable)
    (by exact (measurable_pi_apply i).aestronglyMeasurable)
  rw [hfun]
  change ∫ x : (ℝ × H) → ℝ, (I.restrict x) i ∂ρ = 0
  rw [← hmap, hlim I]
  exact integral_eval_stationaryFamily I i

/-- The covariance of two evaluations under a projective limit of `stationaryFamily` is
`stationaryCov`. -/
private lemma covariance_evalProcess
    {ρ : Measure ((ℝ × H) → ℝ)} (hlim : IsProjectiveLimit ρ stationaryFamily) (p q : ℝ × H) :
    cov[evalProcess p, evalProcess q; ρ] = stationaryCov p q := by
  classical
  let I : Finset (ℝ × H) := {p, q}
  have hp : p ∈ I := by simp [I]
  have hq : q ∈ I := by simp [I]
  let ip : I := ⟨p, hp⟩
  let iq : I := ⟨q, hq⟩
  have hfun : evalProcess p = (fun f : I → ℝ => f ip) ∘ I.restrict := by
    ext x
    rfl
  have hfun' : evalProcess q = (fun f : I → ℝ => f iq) ∘ I.restrict := by
    ext x
    rfl
  have hmap := covariance_map (μ := ρ) (Z := I.restrict)
    (X := fun f : I → ℝ => f ip) (Y := fun f : I → ℝ => f iq)
    (by exact (measurable_pi_apply ip).aemeasurable.aestronglyMeasurable)
    (by exact (measurable_pi_apply iq).aemeasurable.aestronglyMeasurable)
    (by exact (Finset.measurable_restrict (X := fun _ : ℝ × H => ℝ) I).aemeasurable)
  rw [hfun, hfun']
  change cov[(fun f : I → ℝ => f ip) ∘ I.restrict,
    (fun f : I → ℝ => f iq) ∘ I.restrict; ρ] = stationaryCov p q
  rw [← hmap, hlim I]
  exact covariance_eval_stationaryFamily I ip iq

/-! ### Lifting Gaussian laws to a product -/

/-- A Gaussian random variable depending on the first factor of a product stays Gaussian. -/
private lemma hasGaussianLaw_comp_fst {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    [IsProbabilityMeasure ρ] {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {f : Ω → E} (hf : HasGaussianLaw f P) :
    HasGaussianLaw (fun z : Ω × Y => f z.1) (P.prod ρ) := by
  have hP : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hg : AEMeasurable f ((P.prod ρ).map Prod.fst) := by
    rw [measurePreserving_fst.map_eq]
    exact hf.aemeasurable
  refine ⟨hg.comp_aemeasurable' measurable_fst.aemeasurable, ?_⟩
  have hmap : (P.prod ρ).map (fun z : Ω × Y => f z.1) = P.map f := by
    calc
      (P.prod ρ).map (fun z : Ω × Y => f z.1) = (P.prod ρ).map (f ∘ Prod.fst) := rfl
      _ = ((P.prod ρ).map Prod.fst).map f :=
        (AEMeasurable.map_map_of_aemeasurable hg measurable_fst.aemeasurable).symm
      _ = P.map f := by rw [measurePreserving_fst.map_eq]
  rw [hmap]
  exact hf.isGaussian_map

/-- A Gaussian random variable depending on the second factor of a product stays Gaussian. -/
private lemma hasGaussianLaw_comp_snd {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    [IsProbabilityMeasure P] {g : Y → E} (hg : HasGaussianLaw g ρ) :
    HasGaussianLaw (fun z : Ω × Y => g z.2) (P.prod ρ) := by
  have hρ : IsProbabilityMeasure ρ := hg.isProbabilityMeasure
  have hg' : AEMeasurable g ((P.prod ρ).map Prod.snd) := by
    rw [measurePreserving_snd.map_eq]
    exact hg.aemeasurable
  refine ⟨hg'.comp_aemeasurable' measurable_snd.aemeasurable, ?_⟩
  have hmap : (P.prod ρ).map (fun z : Ω × Y => g z.2) = ρ.map g := by
    calc
      (P.prod ρ).map (fun z : Ω × Y => g z.2) = (P.prod ρ).map (g ∘ Prod.snd) := rfl
      _ = ((P.prod ρ).map Prod.snd).map g :=
        (AEMeasurable.map_map_of_aemeasurable hg' measurable_snd.aemeasurable).symm
      _ = ρ.map g := by rw [measurePreserving_snd.map_eq]
  rw [hmap]
  exact hg.isGaussian_map

/-! ### The lifted Ornstein--Uhlenbeck field on a product -/

/-- The stationary Ornstein--Uhlenbeck field built from the evaluation process and an isonormal
process. -/
private def liftedField (ζ : H → Ω → ℝ) (t : ℝ) (h : H)
    (z : Ω × ((ℝ × H) → ℝ)) : ℝ :=
  z.2 (t, h) + Real.exp (-|t|) * (ζ h z.1 - z.2 (0, h))

/-- The finite restrictions of `liftedField` are Gaussian on the product of `P` with a projective
limit of the stationary finite-dimensional laws. -/
private lemma hasGaussianLaw_liftedField_restrict
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ρ : Measure ((ℝ × H) → ℝ)} [IsProbabilityMeasure ρ]
    (hlim : IsProjectiveLimit ρ stationaryFamily) (I : Finset (ℝ × H)) :
    HasGaussianLaw (fun z : Ω × ((ℝ × H) → ℝ) =>
      I.restrict (fun p : ℝ × H => liftedField ζ p.1 p.2 z)) (P.prod ρ) := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let a : ℝ → ℝ := fun t => Real.exp (-|t|)
  let K : Finset H := I.image (fun p : ℝ × H => p.2)
  let kidx : I → K := fun p =>
    ⟨p.1.2, Finset.mem_image_of_mem (fun p : ℝ × H => p.2) p.2⟩
  let L₁ : (K → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun p : I =>
      (a p.1.1) • (ContinuousLinearMap.proj (R := ℝ) (kidx p))
  let F₁ : Ω → (I → ℝ) := fun ω p => a p.1.1 * ζ p.1.2 ω
  have hF₁ : Measurable F₁ := by
    rw [measurable_pi_iff]
    intro p
    exact measurable_const.mul (hζm p.1.2)
  have hζK : HasGaussianLaw (fun ω : Ω => K.restrict (ζ · ω)) P :=
    hζ.isGaussianProcess.hasGaussianLaw K
  have hζK_comp : HasGaussianLaw
      (fun z : Ω × ((ℝ × H) → ℝ) => (fun ω : Ω => K.restrict (ζ · ω)) z.1) (P.prod ρ) :=
    hasGaussianLaw_comp_fst (ρ := ρ) hζK
  have hZ₁_map : HasGaussianLaw
      (L₁ ∘ (fun z : Ω × ((ℝ × H) → ℝ) => (fun ω : Ω => K.restrict (ζ · ω)) z.1))
      (P.prod ρ) :=
    hζK_comp.map L₁
  have hZ₁_eq : (L₁ ∘ (fun z : Ω × ((ℝ × H) → ℝ) => (fun ω : Ω => K.restrict (ζ · ω)) z.1)) =
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => a p.1.1 * ζ p.1.2 z.1) := by
    funext z p
    simp [L₁, kidx, Function.comp_apply]
  let J : Finset (ℝ × H) := I ∪ I.image (fun p : ℝ × H => ((0 : ℝ), p.2))
  let j1 : I → J := fun p => ⟨p.1, Finset.mem_union_left _ p.2⟩
  let j0 : I → J := fun p =>
    ⟨(0, p.1.2), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)⟩
  let L₂ : (J → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun p : I =>
      (ContinuousLinearMap.proj (R := ℝ) (j1 p)) -
        (a p.1.1) • (ContinuousLinearMap.proj (R := ℝ) (j0 p))
  let F₂ : ((ℝ × H) → ℝ) → (I → ℝ) := fun y p => y p.1 - a p.1.1 * y (0, p.1.2)
  have hF₂ : Measurable F₂ := by
    rw [measurable_pi_iff]
    intro p
    exact (measurable_pi_apply p.1).sub (measurable_const.mul (measurable_pi_apply (0, p.1.2)))
  let YJ : ((ℝ × H) → ℝ) → (J → ℝ) := fun y => J.restrict (evalProcess · y)
  have hYJ : HasGaussianLaw YJ ρ :=
    (isGaussianProcess_evalProcess (H := H) hlim).hasGaussianLaw J
  have hYJ_comp : HasGaussianLaw
      (fun z : Ω × ((ℝ × H) → ℝ) => YJ z.2) (P.prod ρ) :=
    hasGaussianLaw_comp_snd (ρ := ρ) (P := P) hYJ
  have hZ₂_map : HasGaussianLaw
      (L₂ ∘ (fun z : Ω × ((ℝ × H) → ℝ) => YJ z.2)) (P.prod ρ) :=
    hYJ_comp.map L₂
  have hZ₂_eq : (L₂ ∘ (fun z : Ω × ((ℝ × H) → ℝ) => YJ z.2)) =
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => z.2 p.1 - a p.1.1 * z.2 (0, p.1.2)) := by
    funext z p
    simp [L₂, YJ, j1, j0, evalProcess, Function.comp_apply]
  have hIndep :
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => a p.1.1 * ζ p.1.2 z.1) ⟂ᵢ[P.prod ρ]
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => z.2 p.1 - a p.1.1 * z.2 (0, p.1.2)) := by
    have h := indepFun_prod (μ := P) (ν := ρ) hF₁ hF₂
    simpa [F₁, F₂] using h
  have hZ₁ : HasGaussianLaw
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => a p.1.1 * ζ p.1.2 z.1) (P.prod ρ) := by
    rw [← hZ₁_eq]
    exact hZ₁_map
  have hZ₂ : HasGaussianLaw
      (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => z.2 p.1 - a p.1.1 * z.2 (0, p.1.2)) (P.prod ρ) := by
    rw [← hZ₂_eq]
    exact hZ₂_map
  have hSum : HasGaussianLaw
      ((fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => a p.1.1 * ζ p.1.2 z.1) +
        (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => z.2 p.1 - a p.1.1 * z.2 (0, p.1.2)))
      (P.prod ρ) :=
    iIndepFun.hasGaussianLaw_add hZ₁ hZ₂ hIndep
  have hEq : (fun z : Ω × ((ℝ × H) → ℝ) =>
      I.restrict (fun p : ℝ × H => liftedField ζ p.1 p.2 z)) =
      ((fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => a p.1.1 * ζ p.1.2 z.1) +
        (fun z : Ω × ((ℝ × H) → ℝ) => fun p : I => z.2 p.1 - a p.1.1 * z.2 (0, p.1.2))) := by
    funext z p
    rcases p with ⟨⟨t, h⟩, hp⟩
    simp only [Finset.restrict_def, Pi.add_apply, liftedField, a]
    ring
  rw [hEq]
  exact hSum

/-- The process `p ↦ liftedField ζ p.1 p.2` is Gaussian on `P.prod ρ`. -/
private lemma isGaussianProcess_liftedField
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ρ : Measure ((ℝ × H) → ℝ)} [IsProbabilityMeasure ρ]
    (hlim : IsProjectiveLimit ρ stationaryFamily) :
    IsGaussianProcess (fun p : ℝ × H => liftedField ζ p.1 p.2) (P.prod ρ) :=
  ⟨hasGaussianLaw_liftedField_restrict hζ hζm hlim⟩

/-! ### Integrals and covariances on a product -/

/-- The covariance of two functions of the first factor of a product. -/
private lemma covariance_comp_fst_prod {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    cov[fun z : Ω × Y => f z.1, fun z : Ω × Y => g z.1; P.prod ν] = cov[f, g; P] := by
  rw [covariance_eq_sub (hf.comp_fst ν) (hg.comp_fst ν), covariance_eq_sub hf hg]
  simp only [Pi.mul_apply]
  rw [integral_fun_fst (f := fun ω => f ω * g ω), integral_fun_fst (f := f),
    integral_fun_fst (f := g)]
  simp only [probReal_univ, one_smul]

/-- The covariance of two functions of the second factor of a product. -/
private lemma covariance_comp_snd_prod {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {f g : Y → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    cov[fun z : Ω × Y => f z.2, fun z : Ω × Y => g z.2; P.prod ν] = cov[f, g; ν] := by
  rw [covariance_eq_sub (hf.comp_snd P) (hg.comp_snd P), covariance_eq_sub hf hg]
  simp only [Pi.mul_apply]
  rw [integral_fun_snd (f := fun y => f y * g y), integral_fun_snd (f := f),
    integral_fun_snd (f := g)]
  simp only [probReal_univ, one_smul]

/-- The lifted field has mean zero at every time and every vector. -/
private lemma integral_liftedField
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {ρ : Measure ((ℝ × H) → ℝ)} [IsProbabilityMeasure ρ]
    (hlim : IsProjectiveLimit ρ stationaryFamily) (t : ℝ) (h : H) :
    ∫ z : Ω × ((ℝ × H) → ℝ), liftedField ζ t h z ∂(P.prod ρ) = 0 := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hYg : IsGaussianProcess (evalProcess (H := H)) ρ := isGaussianProcess_evalProcess hlim
  let a : ℝ := Real.exp (-|t|)
  have hζ_int : Integrable (ζ h) P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).integrable
  have hYt_int : Integrable (evalProcess (t, h)) ρ :=
    (hYg.hasGaussianLaw_eval (t, h)).integrable
  have hY0_int : Integrable (evalProcess (0, h)) ρ :=
    (hYg.hasGaussianLaw_eval (0, h)).integrable
  have hU_int : Integrable (fun z : Ω × ((ℝ × H) → ℝ) => a * ζ h z.1) (P.prod ρ) :=
    (hζ_int.const_mul a).comp_fst ρ
  have hV_int : Integrable (fun z : Ω × ((ℝ × H) → ℝ) =>
      evalProcess (t, h) z.2 - a * evalProcess (0, h) z.2) (P.prod ρ) :=
    (hYt_int.sub (hY0_int.const_mul a)).comp_snd P
  have hsplit : liftedField ζ t h = fun z : Ω × ((ℝ × H) → ℝ) =>
      a * ζ h z.1 + (evalProcess (t, h) z.2 - a * evalProcess (0, h) z.2) := by
    funext z
    simp only [liftedField, evalProcess, a]
    ring
  rw [hsplit, integral_add hU_int hV_int]
  rw [integral_fun_fst (f := fun ω => a * ζ h ω),
    integral_fun_snd (f := fun y => evalProcess (t, h) y - a * evalProcess (0, h) y)]
  simp only [probReal_univ, one_smul]
  rw [integral_const_mul, hζ.integral_eval, mul_zero,
    integral_sub hYt_int (hY0_int.const_mul a), integral_const_mul,
    integral_evalProcess hlim (t, h), integral_evalProcess hlim (0, h)]
  simp

/-- The covariance of the lifted field at `(s, h)` and `(t, k)`. -/
private lemma covariance_liftedField
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {ρ : Measure ((ℝ × H) → ℝ)} [IsProbabilityMeasure ρ]
    (hlim : IsProjectiveLimit ρ stationaryFamily) (s t : ℝ) (h k : H) :
    cov[liftedField ζ s h, liftedField ζ t k; P.prod ρ] =
      Real.exp (-|t - s|) * inner ℝ h k := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hYg : IsGaussianProcess (evalProcess (H := H)) ρ := isGaussianProcess_evalProcess hlim
  let a : ℝ → ℝ := fun u => Real.exp (-|u|)
  let U_s : Ω × ((ℝ × H) → ℝ) → ℝ := fun z => a s * ζ h z.1
  let U_t : Ω × ((ℝ × H) → ℝ) → ℝ := fun z => a t * ζ k z.1
  let V_s : Ω × ((ℝ × H) → ℝ) → ℝ := fun z =>
    evalProcess (s, h) z.2 - a s * evalProcess (0, h) z.2
  let V_t : Ω × ((ℝ × H) → ℝ) → ℝ := fun z =>
    evalProcess (t, k) z.2 - a t * evalProcess (0, k) z.2
  have hsplit_s : liftedField ζ s h = U_s + V_s := by
    funext z
    simp only [liftedField, U_s, V_s, evalProcess, Pi.add_apply, a]
    ring
  have hsplit_t : liftedField ζ t k = U_t + V_t := by
    funext z
    simp only [liftedField, U_t, V_t, evalProcess, Pi.add_apply, a]
    ring
  have hζh_mem : MemLp (ζ h) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hζk_mem : MemLp (ζ k) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval k).memLp_two
  have hY_mem (p : ℝ × H) : MemLp (evalProcess p) 2 ρ :=
    (hYg.hasGaussianLaw_eval p).memLp_two
  have hU_s_mem : MemLp U_s 2 (P.prod ρ) :=
    ((hζh_mem.const_mul (a s)).comp_fst ρ)
  have hU_t_mem : MemLp U_t 2 (P.prod ρ) :=
    ((hζk_mem.const_mul (a t)).comp_fst ρ)
  have hV_s_mem : MemLp V_s 2 (P.prod ρ) :=
    (((hY_mem (s, h)).sub ((hY_mem (0, h)).const_mul (a s))).comp_snd P)
  have hV_t_mem : MemLp V_t 2 (P.prod ρ) :=
    (((hY_mem (t, k)).sub ((hY_mem (0, k)).const_mul (a t))).comp_snd P)
  have hU_comp : cov[U_s, U_t; P.prod ρ] =
      cov[fun ω : Ω => a s * ζ h ω, fun ω : Ω => a t * ζ k ω; P] := by
    simpa [U_s, U_t] using covariance_comp_fst_prod (P := P) (ν := ρ)
      (f := fun ω : Ω => a s * ζ h ω) (g := fun ω : Ω => a t * ζ k ω)
      (hζh_mem.const_mul (a s)) (hζk_mem.const_mul (a t))
  have hU_val : cov[U_s, U_t; P.prod ρ] = a s * a t * inner ℝ h k := by
    rw [hU_comp, covariance_const_mul_left (a s), covariance_const_mul_right (a t),
      hζ.covariance_eval h k]
    ring
  have hUV : cov[U_s, V_t; P.prod ρ] = 0 := by
    simpa [U_s, V_t] using covariance_fst_snd_prod (μ := P) (ν := ρ)
      (X := fun ω : Ω => a s * ζ h ω)
      (Y := fun y : (ℝ × H) → ℝ => evalProcess (t, k) y - a t * evalProcess (0, k) y)
      (hζh_mem.const_mul (a s))
      ((hY_mem (t, k)).sub ((hY_mem (0, k)).const_mul (a t)))
  have hVU : cov[V_s, U_t; P.prod ρ] = 0 := by
    rw [covariance_comm]
    simpa [U_t, V_s] using covariance_fst_snd_prod (μ := P) (ν := ρ)
      (X := fun ω : Ω => a t * ζ k ω)
      (Y := fun y : (ℝ × H) → ℝ => evalProcess (s, h) y - a s * evalProcess (0, h) y)
      (hζk_mem.const_mul (a t))
      ((hY_mem (s, h)).sub ((hY_mem (0, h)).const_mul (a s)))
  have hVV : cov[V_s, V_t; P.prod ρ] =
      cov[fun y : (ℝ × H) → ℝ => evalProcess (s, h) y - a s * evalProcess (0, h) y,
        fun y : (ℝ × H) → ℝ => evalProcess (t, k) y - a t * evalProcess (0, k) y; ρ] := by
    simpa [V_s, V_t] using covariance_comp_snd_prod (P := P) (ν := ρ)
      (f := fun y : (ℝ × H) → ℝ => evalProcess (s, h) y - a s * evalProcess (0, h) y)
      (g := fun y : (ℝ × H) → ℝ => evalProcess (t, k) y - a t * evalProcess (0, k) y)
      ((hY_mem (s, h)).sub ((hY_mem (0, h)).const_mul (a s)))
      ((hY_mem (t, k)).sub ((hY_mem (0, k)).const_mul (a t)))
  have hVV_val : cov[
      fun y : (ℝ × H) → ℝ => evalProcess (s, h) y - a s * evalProcess (0, h) y,
      fun y : (ℝ × H) → ℝ => evalProcess (t, k) y - a t * evalProcess (0, k) y; ρ] =
      (Real.exp (-|t - s|) - a s * a t) * inner ℝ h k := by
    change cov[evalProcess (s, h) - (fun y : (ℝ × H) → ℝ => a s * evalProcess (0, h) y),
      evalProcess (t, k) - (fun y : (ℝ × H) → ℝ => a t * evalProcess (0, k) y); ρ] = _
    rw [covariance_sub_left (hY_mem (s, h)) ((hY_mem (0, h)).const_mul (a s))
        ((hY_mem (t, k)).sub ((hY_mem (0, k)).const_mul (a t))),
      covariance_sub_right (hY_mem (s, h)) (hY_mem (t, k)) ((hY_mem (0, k)).const_mul (a t)),
      covariance_sub_right ((hY_mem (0, h)).const_mul (a s)) (hY_mem (t, k))
        ((hY_mem (0, k)).const_mul (a t))]
    rw [covariance_const_mul_right (a t), covariance_const_mul_left (a s),
      covariance_const_mul_left (a s), covariance_const_mul_right (a t)]
    rw [covariance_evalProcess hlim (s, h) (t, k),
      covariance_evalProcess hlim (s, h) (0, k),
      covariance_evalProcess hlim (0, h) (t, k),
      covariance_evalProcess hlim (0, h) (0, k)]
    simp [stationaryCov, a]
    ring
  rw [hsplit_s, hsplit_t]
  rw [covariance_add_left hU_s_mem hV_s_mem (hU_t_mem.add hV_t_mem)]
  rw [covariance_add_right hU_s_mem hU_t_mem hV_t_mem]
  rw [covariance_add_right hV_s_mem hU_t_mem hV_t_mem]
  rw [hU_val, hUV, hVU, hVV, hVV_val]
  ring

/-- [kallenberg2021], before Theorem 21.23, existence: every isonormal process `ζ` with measurable
coordinates is, on an extension `π : Ω' → Ω` of the probability space, the value at time `0` of an
Ornstein--Uhlenbeck field with the book's time set `ℝ`. Its restriction to `t ≥ 0` satisfies
`IsOrnsteinUhlenbeckField`. -/
theorem exists_ornsteinUhlenbeckField_extension {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (X : ℝ → H → Ω' → ℝ),
      Function.Surjective π ∧ MeasurePreserving π P' P ∧
      (∀ t h, Measurable (X t h)) ∧ (∀ h ω, X 0 h ω = ζ h (π ω)) ∧
      IsGaussianProcess (fun p : ℝ × H ↦ X p.1 p.2) P' ∧ (∀ t h, ∫ ω, X t h ω ∂P' = 0) ∧
      (∀ s t h k, cov[X s h, X t k; P'] = Real.exp (-|t - s|) * inner ℝ h k) ∧
      IsOrnsteinUhlenbeckField (fun t : ℝ≥0 ↦ X t) P' := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨ρ, hρprob, hlim⟩ := exists_stationaryMeasure (H := H)
  have hρ : IsProbabilityMeasure ρ := hρprob
  let Ω' := Ω × ((ℝ × H) → ℝ)
  let P' : Measure Ω' := P.prod ρ
  let π : Ω' → Ω := Prod.fst
  let X : ℝ → H → Ω' → ℝ := fun t h => liftedField ζ t h
  have hXg : IsGaussianProcess (fun p : ℝ × H => X p.1 p.2) P' := by
    simpa [X, P'] using isGaussianProcess_liftedField hζ hζm hlim
  refine ⟨Ω', inferInstance, P', π, X, ?_, ?_, ?_, ?_, hXg, ?_, ?_, ?_⟩
  · intro ω
    exact ⟨(ω, 0), rfl⟩
  · simpa [π, P'] using (measurePreserving_fst (μ := P) (ν := ρ))
  · intro t h
    have h1 : Measurable (fun z : Ω' => ζ h z.1) := (hζm h).comp measurable_fst
    have h2 : Measurable (fun z : Ω' => z.2 (t, h)) :=
      (measurable_pi_apply (t, h)).comp measurable_snd
    have h3 : Measurable (fun z : Ω' => z.2 (0, h)) :=
      (measurable_pi_apply (0, h)).comp measurable_snd
    change Measurable (fun z : Ω' =>
      z.2 (t, h) + Real.exp (-|t|) * (ζ h z.1 - z.2 (0, h)))
    exact h2.add (measurable_const.mul (h1.sub h3))
  · intro h z
    simp [X, liftedField, π]
  · intro t h
    simpa [X, P'] using integral_liftedField hζ hlim t h
  · intro s t h k
    simpa [X, P'] using covariance_liftedField hζ hlim s t h k
  · refine
      { isGaussianProcess := ?_
        integral_eval := ?_
        covariance_eval := ?_ }
    · exact hXg.comp_right (fun p : ℝ≥0 × H => ((p.1 : ℝ), p.2))
    · intro t h
      simpa [X, P'] using integral_liftedField hζ hlim (t : ℝ) h
    · intro s t h k
      simpa using covariance_liftedField hζ hlim (s : ℝ) (t : ℝ) h k

end

end Kallenberg.Internal.MalliavinCalculus
