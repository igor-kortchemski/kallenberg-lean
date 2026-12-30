/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.VariationIntegrands
public import Kallenberg.Internal.StochasticCalculus.ComplexCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalItoFormula
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Complex semimartingale calculus and analytic derivatives

The real-coordinate representation of `ℂ`, derivative formulas for analytic functions
composed with it, and basic conversions between real and complex continuous semimartingales.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus
section ComplexCoordinate

/-- The continuous real linear map `(Fin 2 → ℝ) → ℂ`, `y ↦ y 0 + y 1 * I`. -/
noncomputable def complexOfFin2ContinuousLinearMap : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
      map_add' := fun y z ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun r y ↦ by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.real_smul] }

/-- The continuous real linear map `(Fin 2 → ℝ) → ℂ` sends `y` to `y 0 + y 1 * I`. -/
lemma complexOfFin2ContinuousLinearMap_apply (y : Fin 2 → ℝ) :
    complexOfFin2ContinuousLinearMap y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := rfl

private lemma complexOfFin2ContinuousLinearMap_e0 :
    complexOfFin2ContinuousLinearMap (Pi.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  simp [complexOfFin2ContinuousLinearMap_apply]

private lemma complexOfFin2ContinuousLinearMap_e1 :
    complexOfFin2ContinuousLinearMap (Pi.single (1 : Fin 2) (1 : ℝ)) = Complex.I := by
  simp [complexOfFin2ContinuousLinearMap_apply]

end ComplexCoordinate

attribute [local simp] complexOfFin2ContinuousLinearMap_apply complexOfFin2ContinuousLinearMap_e0 complexOfFin2ContinuousLinearMap_e1

section AnalyticDerivatives

private lemma hasFDerivAt_comp_complexOfFin2 {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    HasFDerivAt (fun u : Fin 2 → ℝ => g (complexOfFin2ContinuousLinearMap u))
      (((deriv g (complexOfFin2ContinuousLinearMap y)) • (1 : ℂ →L[ℝ] ℂ)).comp complexOfFin2ContinuousLinearMap) y := by
  have h1 : HasFDerivAt g ((deriv g (complexOfFin2ContinuousLinearMap y)) • (1 : ℂ →L[ℝ] ℂ))
      (complexOfFin2ContinuousLinearMap y) :=
    hg.hasDerivAt.complexToReal_fderiv
  exact h1.comp y complexOfFin2ContinuousLinearMap.hasFDerivAt

private lemma hasFDerivAt_re_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    HasFDerivAt (fun u : Fin 2 → ℝ => (g (complexOfFin2ContinuousLinearMap u)).re)
      (Complex.reCLM.comp
        (((deriv g (complexOfFin2ContinuousLinearMap y)) • (1 : ℂ →L[ℝ] ℂ)).comp complexOfFin2ContinuousLinearMap)) y :=
  Complex.reCLM.hasFDerivAt.comp y (hasFDerivAt_comp_complexOfFin2 hg)

private lemma hasFDerivAt_im_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    HasFDerivAt (fun u : Fin 2 → ℝ => (g (complexOfFin2ContinuousLinearMap u)).im)
      (Complex.imCLM.comp
        (((deriv g (complexOfFin2ContinuousLinearMap y)) • (1 : ℂ →L[ℝ] ℂ)).comp complexOfFin2ContinuousLinearMap)) y :=
  Complex.imCLM.hasFDerivAt.comp y (hasFDerivAt_comp_complexOfFin2 hg)

/-- The partial derivative in the first coordinate of the real part of
`g ∘ complexOfFin2ContinuousLinearMap` is the real part of `g'`. -/
lemma partialDeriv_zero_re_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (0 : Fin 2) (fun u => (g (complexOfFin2ContinuousLinearMap u)).re) y =
      (deriv g (complexOfFin2ContinuousLinearMap y)).re := by
  rw [partialDeriv, (hasFDerivAt_re_comp hg).fderiv]
  simp

/-- The partial derivative in the second coordinate of the real part of
`g ∘ complexOfFin2ContinuousLinearMap` is minus the imaginary part of `g'`. -/
lemma partialDeriv_one_re_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (1 : Fin 2) (fun u => (g (complexOfFin2ContinuousLinearMap u)).re) y =
      -(deriv g (complexOfFin2ContinuousLinearMap y)).im := by
  rw [partialDeriv, (hasFDerivAt_re_comp hg).fderiv]
  simp

/-- The partial derivative in the first coordinate of the imaginary part of
`g ∘ complexOfFin2ContinuousLinearMap` is the imaginary part of `g'`. -/
lemma partialDeriv_zero_im_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (0 : Fin 2) (fun u => (g (complexOfFin2ContinuousLinearMap u)).im) y =
      (deriv g (complexOfFin2ContinuousLinearMap y)).im := by
  rw [partialDeriv, (hasFDerivAt_im_comp hg).fderiv]
  simp

/-- The partial derivative in the second coordinate of the imaginary part of
`g ∘ complexOfFin2ContinuousLinearMap` is the real part of `g'`. -/
lemma partialDeriv_one_im_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (1 : Fin 2) (fun u => (g (complexOfFin2ContinuousLinearMap u)).im) y =
      (deriv g (complexOfFin2ContinuousLinearMap y)).re := by
  rw [partialDeriv, (hasFDerivAt_im_comp hg).fderiv]
  simp

private lemma partialDeriv_zero_neg_im_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (0 : Fin 2) (fun u => -(g (complexOfFin2ContinuousLinearMap u)).im) y =
      -(deriv g (complexOfFin2ContinuousLinearMap y)).im := by
  rw [partialDeriv, fderiv_fun_neg, neg_apply, ← partialDeriv,
    partialDeriv_zero_im_comp hg]

private lemma partialDeriv_one_neg_im_comp {g : ℂ → ℂ} {y : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap y)) :
    partialDeriv (1 : Fin 2) (fun u => -(g (complexOfFin2ContinuousLinearMap u)).im) y =
      -(deriv g (complexOfFin2ContinuousLinearMap y)).re := by
  rw [partialDeriv, fderiv_fun_neg, neg_apply, ← partialDeriv,
    partialDeriv_one_im_comp hg]

/-- The real part of `f ∘ complexOfFin2ContinuousLinearMap` is `C²` on the preimage of an open set
where `f` is analytic. -/
lemma contDiffOn_two_re_comp {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) :
    ContDiffOn ℝ 2 (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) (complexOfFin2ContinuousLinearMap ⁻¹' D) := by
  have hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    hD.preimage complexOfFin2ContinuousLinearMap.continuous
  have hfR : AnalyticOnNhd ℝ f D := hf.restrictScalars
  have hcomp : AnalyticOnNhd ℝ (fun u => f (complexOfFin2ContinuousLinearMap u)) (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    hfR.compContinuousLinearMap
  have hre : AnalyticOnNhd ℝ (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    Complex.reCLM.comp_analyticOnNhd hcomp
  exact hre.contDiffOn hD'.uniqueDiffOn

/-- The imaginary part of `f ∘ complexOfFin2ContinuousLinearMap` is `C²` on the preimage of an open
set where `f` is analytic. -/
lemma contDiffOn_two_im_comp {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) :
    ContDiffOn ℝ 2 (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) (complexOfFin2ContinuousLinearMap ⁻¹' D) := by
  have hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    hD.preimage complexOfFin2ContinuousLinearMap.continuous
  have hfR : AnalyticOnNhd ℝ f D := hf.restrictScalars
  have hcomp : AnalyticOnNhd ℝ (fun u => f (complexOfFin2ContinuousLinearMap u)) (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    hfR.compContinuousLinearMap
  have him : AnalyticOnNhd ℝ (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) (complexOfFin2ContinuousLinearMap ⁻¹' D) :=
    Complex.imCLM.comp_analyticOnNhd hcomp
  exact him.contDiffOn hD'.uniqueDiffOn

/-- The `00` second partial derivative of `Re ∘ f ∘ complexOfFin2ContinuousLinearMap` equals the
real part of `f''`. -/
lemma partialDeriv_zero_partialDeriv_zero_re_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (0 : Fin 2)
        (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) y =
      (deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).re := by
  have heq : partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).re := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_zero_re_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_zero_re_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `10` second partial derivative of `Re ∘ f ∘ complexOfFin2ContinuousLinearMap` equals minus
the imaginary part of `f''`. -/
lemma partialDeriv_one_partialDeriv_zero_re_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (1 : Fin 2)
        (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) y =
      -(deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).im := by
  have heq : partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).re := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_zero_re_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_one_re_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `01` second partial derivative of `Re ∘ f ∘ complexOfFin2ContinuousLinearMap` equals minus
the imaginary part of `f''`. -/
lemma partialDeriv_zero_partialDeriv_one_re_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (0 : Fin 2)
        (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) y =
      -(deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).im := by
  have heq : partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) =ᶠ[𝓝 y]
      fun u => -(deriv f (complexOfFin2ContinuousLinearMap u)).im := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_one_re_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_zero_neg_im_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `11` second partial derivative of `Re ∘ f ∘ complexOfFin2ContinuousLinearMap` equals minus
the real part of `f''`. -/
lemma partialDeriv_one_partialDeriv_one_re_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (1 : Fin 2)
        (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) y =
      -(deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).re := by
  have heq : partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re) =ᶠ[𝓝 y]
      fun u => -(deriv f (complexOfFin2ContinuousLinearMap u)).im := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_one_re_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_one_neg_im_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `00` second partial derivative of `Im ∘ f ∘ complexOfFin2ContinuousLinearMap` equals the
imaginary part of `f''`. -/
lemma partialDeriv_zero_partialDeriv_zero_im_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (0 : Fin 2)
        (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) y =
      (deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).im := by
  have heq : partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).im := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_zero_im_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_zero_im_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `10` second partial derivative of `Im ∘ f ∘ complexOfFin2ContinuousLinearMap` equals the
real part of `f''`. -/
lemma partialDeriv_one_partialDeriv_zero_im_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (1 : Fin 2)
        (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) y =
      (deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).re := by
  have heq : partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).im := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_zero_im_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_one_im_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `01` second partial derivative of `Im ∘ f ∘ complexOfFin2ContinuousLinearMap` equals the
real part of `f''`. -/
lemma partialDeriv_zero_partialDeriv_one_im_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (0 : Fin 2)
        (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) y =
      (deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).re := by
  have heq : partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).re := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_one_im_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_zero_re_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

/-- The `11` second partial derivative of `Im ∘ f ∘ complexOfFin2ContinuousLinearMap` equals minus
the imaginary part of `f''`. -/
lemma partialDeriv_one_partialDeriv_one_im_comp {D : Set ℂ} (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {y : Fin 2 → ℝ} (hy : y ∈ complexOfFin2ContinuousLinearMap ⁻¹' D) :
    partialDeriv (1 : Fin 2)
        (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) y =
      -(deriv (deriv f) (complexOfFin2ContinuousLinearMap y)).im := by
  have heq : partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im) =ᶠ[𝓝 y]
      fun u => (deriv f (complexOfFin2ContinuousLinearMap u)).re := by
    filter_upwards [hD'.mem_nhds hy] with u hu
    exact partialDeriv_one_im_comp ((hf (complexOfFin2ContinuousLinearMap u) hu).differentiableAt)
  rw [partialDeriv, heq.fderiv_eq, ← partialDeriv]
  exact partialDeriv_one_re_comp ((hf.deriv (complexOfFin2ContinuousLinearMap y) hy).differentiableAt)

end AnalyticDerivatives

section SemimartingaleBasics

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous semi-martingale is adapted and has almost surely continuous paths. -/
private lemma IsContinuousSemimartingale.adapted_and_continuous {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    Adapted 𝓕 X ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨hdec.adapted, IsContinuousSemimartingaleDecomposition.continuous hdec⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous semi-martingale is adapted. -/
private lemma adapted_of_isContinuousSemimartingale {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) : Adapted 𝓕 X :=
  (IsContinuousSemimartingale.adapted_and_continuous hX).1

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous semi-martingale has almost surely continuous paths. -/
private lemma continuous_of_isContinuousSemimartingale {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
  (IsContinuousSemimartingale.adapted_and_continuous hX).2

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A complex continuous semi-martingale is adapted for the Borel σ-field of `ℂ`. -/
lemma adapted_of_isComplexContinuousSemimartingale {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsComplexContinuousSemimartingale 𝓕 P Z) : Adapted 𝓕 Z := by
  intro t
  have hre : Measurable[𝓕 t] (fun ω => (Z t ω).re) :=
    adapted_of_isContinuousSemimartingale hZ.1 t
  have him : Measurable[𝓕 t] (fun ω => (Z t ω).im) :=
    adapted_of_isContinuousSemimartingale hZ.2 t
  have hpair : Measurable[𝓕 t] (fun ω => ((Z t ω).re, (Z t ω).im)) := hre.prodMk him
  have hcont : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    fun_prop
  have hmeas : Measurable[𝓕 t] fun ω => (Z t ω).re + (Z t ω).im * Complex.I :=
    hcont.measurable.comp hpair
  simpa only [Complex.re_add_im] using hmeas

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A complex continuous semi-martingale has almost surely continuous paths. -/
lemma continuous_of_isComplexContinuousSemimartingale {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsComplexContinuousSemimartingale 𝓕 P Z) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω := by
  filter_upwards [continuous_of_isContinuousSemimartingale hZ.1,
    continuous_of_isContinuousSemimartingale hZ.2] with ω hre him
  have hpair : Continuous fun t => ((Z t ω).re, (Z t ω).im) := hre.prodMk him
  have hcont : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    fun_prop
  have hcomp : Continuous fun t => (Z t ω).re + (Z t ω).im * Complex.I :=
    hcont.comp hpair
  have hfun : (fun t => (Z t ω).re + (Z t ω).im * Complex.I) = fun t => Z t ω := by
    funext t
    exact Complex.re_add_im (Z t ω)
  rwa [hfun] at hcomp

end SemimartingaleBasics

section ProcessConversions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The constant sequence `n` announces `⊤`, hence also any random time that is almost surely `⊤`.
-/
lemma isAnnouncedBy_const_nat_of_ae_eq_top {ζ : Ω → WithTop ℝ≥0}
    (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) :
    IsAnnouncedBy 𝓕 P ζ (fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) where
  isStoppingTime n := isStoppingTime_const 𝓕 (n : ℝ≥0)
  mono := ae_of_all P fun ω m n hmn ↦ WithTop.coe_le_coe.mpr (by exact_mod_cast hmn)
  tendsto := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
      rw [WithTop.tendsto_nhds_top_iff]
      intro a
      obtain ⟨N, hN⟩ := exists_nat_ge a
      have hN' : a < ((N + 1 : ℕ) : ℝ≥0) :=
        lt_of_le_of_lt hN (by exact_mod_cast Nat.lt_succ_self N)
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      exact WithTop.coe_lt_coe.mpr (hN'.trans_le (by exact_mod_cast hn))
    filter_upwards [hζ] with ω hω
    rw [hω]
    exact h
  lt := by
    filter_upwards [hζ] with ω hω
    intro hpos n
    rw [hω]
    exact WithTop.coe_lt_top _

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If a process stays in a set at all times along a path, its first exit time is `⊤`. -/
lemma firstExitTime_eq_top_of_forall_mem {E : Type*} {X : ℝ≥0 → Ω → E} {D : Set E} {ω : Ω}
    (h : ∀ t, X t ω ∈ D) : firstExitTime X D ω = ⊤ := by
  classical
  have himg : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | X t ω ∉ D}) = ∅ := by
    rw [Set.image_eq_empty]
    ext t
    simp [h t]
  rw [firstExitTime, debut]
  change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | X t ω ∉ D}) = ⊤
  rw [himg]
  simp

/-- An integral on `[0, ⊤)` is an integral on `[0, ζ)` when `ζ = ⊤` almost surely. -/
lemma IsSemimartingaleIntegral.before_of_ae_eq_top (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} {ζ : Ω → WithTop ℝ≥0} (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsSemimartingaleIntegralBefore 𝓕 P ζ X V Y := by
  refine ⟨fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
    isAnnouncedBy_const_nat_of_ae_eq_top hζ, fun n => ?_⟩
  exact IsSemimartingaleIntegral.stoppedProcess h𝓕 h (isStoppingTime_const 𝓕 (n : ℝ≥0))

/-- A covariation on `[0, ⊤)` is a covariation on `[0, ζ)` when `ζ = ⊤` almost surely. -/
lemma IsSemimartingaleCovariation.before_of_ae_eq_top (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C : ℝ≥0 → Ω → ℝ} {ζ : Ω → WithTop ℝ≥0} (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (h : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C := by
  refine ⟨fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
    isAnnouncedBy_const_nat_of_ae_eq_top hζ, fun n => ?_⟩
  exact IsSemimartingaleCovariation.stoppedProcess h𝓕 h (isStoppingTime_const 𝓕 (n : ℝ≥0))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If two integrands agree almost surely at every time, replacing one by the other preserves the
integral. -/
lemma IsSemimartingaleIntegral.congr_integrand_ae_all
    {X V V' Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hVV' : ∀ᵐ ω ∂P, ∀ s, V s ω = V' s ω) :
    IsSemimartingaleIntegral 𝓕 P X V' Y := by
  obtain ⟨M, A, V₀, I, hXdec, hI, hAV₀, hV₀V, hY⟩ := h
  have hV₀V' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V' s ω = V₀ s ω := by
    filter_upwards [hV₀V, hVV'] with ω h1 h2
    filter_upwards [h1] with s hs
    exact (h2 s).symm.trans hs
  exact ⟨M, A, V₀, I, hXdec, hI, hAV₀, hV₀V', hY⟩

/-- Negating the integrand and the integral preserves the relation `Y = V · X`. -/
lemma IsSemimartingaleIntegral.neg (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsSemimartingaleIntegral 𝓕 P X (fun t ω => - V t ω) (fun t ω => - Y t ω) := by
  have hlin := IsSemimartingaleIntegral.linear_integrand h𝓕 h h (-1) 0
  have hV : ∀ᵐ ω ∂P, ∀ s, ((-1 : ℝ) * V s ω + 0 * V s ω) = - V s ω :=
    ae_of_all P fun ω s => by ring
  have hY' : Indistinguishable P (fun t ω => (-1 : ℝ) * Y t ω + 0 * Y t ω)
      (fun t ω => - Y t ω) := by
    filter_upwards with ω t
    ring
  exact IsSemimartingaleIntegral.congr h𝓕
    (IsSemimartingaleIntegral.congr_integrand_ae_all hlin hV)
    (Indistinguishable.refl P X) hY'

end ProcessConversions

section FiniteVariationCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For a process of locally finite variation with decomposition `0 + A`, an adapted integrand with
almost surely continuous paths has Stieltjes integral `V · A`. -/
private lemma isSemimartingaleIntegral_of_finiteVariation_of_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {A V : ℝ≥0 → Ω → ℝ}
    (hA : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V A) := by
  obtain ⟨V', hV'strong, hV'cont, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' :=
    hV'strong.isStronglyProgressive_of_continuous hV'cont
  have hV'bounded : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V' s ω| ≤ C :=
    .of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'cont ω) t
  have hAV' : IsVariationIntegrand 𝓕 P A V' :=
    isVariationIntegrand_of_bounded hA.continuous_variation hA.hasLocallyFiniteVariation
      hV'prog hV'bounded
  have hI' : IsSemimartingaleIntegral 𝓕 P A V' (finiteVariationIntegral V' A) :=
    ((isSemimartingaleIntegral_special_cases h𝓕 (V := V') (Y := finiteVariationIntegral V' A)).2
      A hA hAV').mpr (Indistinguishable.refl P _)
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) A ω, V' s ω = V s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  have hI : IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V' A) :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hA hI' hEq
  have hF : Indistinguishable P (finiteVariationIntegral V' A) (finiteVariationIntegral V A) := by
    filter_upwards [hVV'] with ω hω t
    simp only [finiteVariationIntegral]
    rw [show (fun s ↦ V' s ω) = fun s ↦ V s ω from funext fun s ↦ (hω s).symm]
  exact IsSemimartingaleIntegral.congr h𝓕 hI (Indistinguishable.refl P A) hF

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A covariation is continuous and has locally finite variation. -/
lemma continuous_and_hasLocallyFiniteVariation_of_isSemimartingaleCovariation
    {X Y C : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleCovariation 𝓕 P X Y C) :
    (∀ᵐ ω ∂P, Continuous fun t => C t ω) ∧ HasLocallyFiniteVariation P C := by
  obtain ⟨M, A, N, B, -, -, hCov⟩ := h
  exact ⟨hCov.continuous, hCov.hasLocallyFiniteVariation⟩

/-- The Stieltjes integral `V · C` is a semimartingale integral when `C` is a covariation and `V` is
adapted with almost surely continuous paths. -/
lemma isSemimartingaleIntegral_finiteVariation_of_covariation (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C V : ℝ≥0 → Ω → ℝ} (hCov : IsSemimartingaleCovariation 𝓕 P X Y C)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t => V t ω) :
    IsSemimartingaleIntegral 𝓕 P C V (finiteVariationIntegral V C) :=
  isSemimartingaleIntegral_of_finiteVariation_of_continuous h𝓕
    (isContinuousSemimartingaleDecomposition_of_covariation hCov) hVad hVc

end FiniteVariationCovariation

end Kallenberg.Internal.StochasticCalculus
