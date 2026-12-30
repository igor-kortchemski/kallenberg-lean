/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.ComplexCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalItoFormula
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Kallenberg.Internal.StochasticCalculus.ComplexSemimartingaleCalculus

/-! # Auxiliary results ([kallenberg2021], 18.20: Itô's formula for analytic functions)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] complexOfFin2ContinuousLinearMap_apply

section FiniteVariationStop

variable {Ω : Type*} {V C : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}

/-- Stopping the integrator path at `t` does not change its Stieltjes integral at time `t`. -/
private lemma finiteVariationIntegral_stop
    (hC : LocallyBoundedVariationOn (fun s => C s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C s ω) :
    finiteVariationIntegral V (fun s ω => C (min s t) ω) t ω = finiteVariationIntegral V C t ω := by
  simp only [finiteVariationIntegral]
  rw [pathIntegral_stop hC hCrc (fun s => V s ω) t t, min_self]

end FiniteVariationStop

section BeforeIntegrand

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If two integrands agree almost surely at every time, replacing one by the other preserves the
integral before a random time. -/
private lemma IsSemimartingaleIntegralBefore.congr_integrand_ae_all
    {ζ : Ω → WithTop ℝ≥0} {X V V' Y : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegralBefore 𝓕 P ζ X V Y)
    (hVV' : ∀ᵐ ω ∂P, ∀ s, V s ω = V' s ω) :
    IsSemimartingaleIntegralBefore 𝓕 P ζ X V' Y := by
  obtain ⟨σ, hσ, hσn⟩ := h
  refine ⟨σ, hσ, fun n => ?_⟩
  exact IsSemimartingaleIntegral.congr_integrand_ae_all (hσn n) hVV'

/-- If `J = V · C` and `K₁ = V · C₁`, `K₂ = V · C₂` with `C = C₁ - C₂`, then `J = K₁ - K₂`. -/
private lemma indistinguishable_integral_integrator_sub (h𝓕 : 𝓕.IsCompleteFor P)
    {C C₁ C₂ V J K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (hJ : IsSemimartingaleIntegral 𝓕 P C V J)
    (hK₁ : IsSemimartingaleIntegral 𝓕 P C₁ V K₁)
    (hK₂ : IsSemimartingaleIntegral 𝓕 P C₂ V K₂)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t => V t ω)
    (hC : Indistinguishable P C (fun t ω => C₁ t ω - C₂ t ω)) :
    Indistinguishable P J (fun t ω => K₁ t ω - K₂ t ω) := by
  have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hVad hVc hK₁ hK₂ 1 (-1)
  have hComb₁ : Indistinguishable P (fun t ω => 1 * C₁ t ω + (-1) * C₂ t ω)
      (fun t ω => C₁ t ω - C₂ t ω) := by
    filter_upwards with ω t
    ring
  have hComb₂ : Indistinguishable P (fun t ω => 1 * K₁ t ω + (-1) * K₂ t ω)
      (fun t ω => K₁ t ω - K₂ t ω) := by
    filter_upwards with ω t
    ring
  have hstep1 : IsSemimartingaleIntegral 𝓕 P (fun t ω => 1 * C₁ t ω + (-1) * C₂ t ω) V
      (fun t ω => K₁ t ω - K₂ t ω) :=
    IsSemimartingaleIntegral.congr h𝓕 hlin (Indistinguishable.refl P _) hComb₂
  have hstep2 : IsSemimartingaleIntegral 𝓕 P C V (fun t ω => K₁ t ω - K₂ t ω) :=
    IsSemimartingaleIntegral.congr h𝓕 hstep1 (hComb₁.trans hC.symm) (Indistinguishable.refl P _)
  exact isSemimartingaleIntegral_unique h𝓕 hJ hstep2

/-- If `J = V · C` and `K₁ = V · C₁`, `K₂ = V · C₂` with `C = C₁ + C₂`, then `J = K₁ + K₂`. -/
private lemma indistinguishable_integral_integrator_add (h𝓕 : 𝓕.IsCompleteFor P)
    {C C₁ C₂ V J K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (hJ : IsSemimartingaleIntegral 𝓕 P C V J)
    (hK₁ : IsSemimartingaleIntegral 𝓕 P C₁ V K₁)
    (hK₂ : IsSemimartingaleIntegral 𝓕 P C₂ V K₂)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t => V t ω)
    (hC : Indistinguishable P C (fun t ω => C₁ t ω + C₂ t ω)) :
    Indistinguishable P J (fun t ω => K₁ t ω + K₂ t ω) := by
  have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hVad hVc hK₁ hK₂ 1 1
  have hComb₁ : Indistinguishable P (fun t ω => 1 * C₁ t ω + 1 * C₂ t ω)
      (fun t ω => C₁ t ω + C₂ t ω) := by
    filter_upwards with ω t
    ring
  have hComb₂ : Indistinguishable P (fun t ω => 1 * K₁ t ω + 1 * K₂ t ω)
      (fun t ω => K₁ t ω + K₂ t ω) := by
    filter_upwards with ω t
    ring
  have hstep1 : IsSemimartingaleIntegral 𝓕 P (fun t ω => 1 * C₁ t ω + 1 * C₂ t ω) V
      (fun t ω => K₁ t ω + K₂ t ω) :=
    IsSemimartingaleIntegral.congr h𝓕 hlin (Indistinguishable.refl P _) hComb₂
  have hstep2 : IsSemimartingaleIntegral 𝓕 P C V (fun t ω => K₁ t ω + K₂ t ω) :=
    IsSemimartingaleIntegral.congr h𝓕 hstep1 (hComb₁.trans hC.symm) (Indistinguishable.refl P _)
  exact isSemimartingaleIntegral_unique h𝓕 hJ hstep2

end BeforeIntegrand

section FiniteVariationIntegrand

variable {Ω : Type*} {V W C : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}

/-- The Stieltjes integral depends only on the values of the integrand on `(0, t]`. -/
private lemma finiteVariationIntegral_congr_pointwise
    (hVW : ∀ s, 0 < s → s ≤ t → V s ω = W s ω) :
    finiteVariationIntegral V C t ω = finiteVariationIntegral W C t ω :=
  pathIntegral_congr (fun s => C s ω) hVW

/-- The Stieltjes integral is odd in the integrand. -/
private lemma finiteVariationIntegral_neg_integrand (V C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun t ω => - V t ω) C t ω = - finiteVariationIntegral V C t ω := by
  simp only [finiteVariationIntegral]
  exact pathIntegral_neg (fun s => V s ω) (fun s => C s ω) t

end FiniteVariationIntegrand

section AnalyticProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The derivative of any function composed with an adapted complex process is adapted. -/
private lemma adapted_deriv_comp {Z : ℝ≥0 → Ω → ℂ} (hZad : Adapted 𝓕 Z) (g : ℂ → ℂ) :
    Adapted 𝓕 fun t ω => deriv g (Z t ω) := by
  intro t
  exact (measurable_deriv g).comp (hZad t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For an analytic function `g` on `D`, `g (Z)` has almost surely continuous paths if `Z` does and
stays in `D`. -/
private lemma continuous_comp_of_analyticOnNhd {D : Set ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g D)
    {Z : ℝ≥0 → Ω → ℂ} (hZc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∀ᵐ ω ∂P, Continuous fun t => g (Z t ω) := by
  filter_upwards [hZc, hZD] with ω hZcω hZDω
  exact continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun s : ℝ≥0 => Z s ω) (x := t)
      (hg (Z t ω) (hZDω t)).continuousAt hZcω.continuousAt

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For an analytic function `g` on `D`, `deriv g (Z)` has almost surely continuous paths if `Z`
does and stays in `D`. -/
private lemma continuous_deriv_comp_of_analyticOnNhd {D : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g D)
    {Z : ℝ≥0 → Ω → ℂ} (hZc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∀ᵐ ω ∂P, Continuous fun t => deriv g (Z t ω) := by
  filter_upwards [hZc, hZD] with ω hZcω hZDω
  exact continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun s : ℝ≥0 => Z s ω) (x := t)
      (hg.deriv (Z t ω) (hZDω t)).continuousAt hZcω.continuousAt

end AnalyticProcesses

section SecondDerivativeIntegrals

variable {Ω : Type*} {X Z : ℝ≥0 → Ω → ℂ} {D : Set ℂ}
  {f : ℂ → ℂ} {ω : Ω} {t : ℝ≥0}

private lemma fv_F00 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₁₁ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₁₁ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₁₁ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (0 : Fin 2)
          (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
        (fun s ω => C₁₁ (min s t) ω) t ω =
      finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).re) C₁₁ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  refine finiteVariationIntegral_congr_pointwise ?_
  intro s _ _
  have h := partialDeriv_zero_partialDeriv_zero_re_comp hD' hf (hXmem s)
  simpa [hψX s] using h

private lemma fv_F01 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₁₂ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₁₂ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₁₂ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (0 : Fin 2)
          (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
        (fun s ω => C₁₂ (min s t) ω) t ω =
      - finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).im) C₁₂ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  rw [finiteVariationIntegral_congr_pointwise
    (V := fun s ω => partialDeriv (0 : Fin 2)
      (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
    (W := fun s ω => -(deriv (deriv f) (Z s ω)).im) (C := C₁₂) (t := t) (ω := ω)]
  · exact finiteVariationIntegral_neg_integrand (fun s ω => (deriv (deriv f) (Z s ω)).im) C₁₂ t ω
  · intro s _ _
    have h := partialDeriv_zero_partialDeriv_one_re_comp hD' hf (hXmem s)
    simpa [hψX s] using h

private lemma fv_F10 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₂₁ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₂₁ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₂₁ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (1 : Fin 2)
          (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
        (fun s ω => C₂₁ (min s t) ω) t ω =
      - finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).im) C₂₁ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  rw [finiteVariationIntegral_congr_pointwise
    (V := fun s ω => partialDeriv (1 : Fin 2)
      (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
    (W := fun s ω => -(deriv (deriv f) (Z s ω)).im) (C := C₂₁) (t := t) (ω := ω)]
  · exact finiteVariationIntegral_neg_integrand (fun s ω => (deriv (deriv f) (Z s ω)).im) C₂₁ t ω
  · intro s _ _
    have h := partialDeriv_one_partialDeriv_zero_re_comp hD' hf (hXmem s)
    simpa [hψX s] using h

private lemma fv_F11 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₂₂ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₂₂ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₂₂ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (1 : Fin 2)
          (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
        (fun s ω => C₂₂ (min s t) ω) t ω =
      - finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).re) C₂₂ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  rw [finiteVariationIntegral_congr_pointwise
    (V := fun s ω => partialDeriv (1 : Fin 2)
      (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).re)) (X s ω))
    (W := fun s ω => -(deriv (deriv f) (Z s ω)).re) (C := C₂₂) (t := t) (ω := ω)]
  · exact finiteVariationIntegral_neg_integrand (fun s ω => (deriv (deriv f) (Z s ω)).re) C₂₂ t ω
  · intro s _ _
    have h := partialDeriv_one_partialDeriv_one_re_comp hD' hf (hXmem s)
    simpa [hψX s] using h

private lemma fv_G00 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₁₁ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₁₁ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₁₁ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (0 : Fin 2)
          (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) (X s ω))
        (fun s ω => C₁₁ (min s t) ω) t ω =
      finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).im) C₁₁ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  refine finiteVariationIntegral_congr_pointwise ?_
  intro s _ _
  have h := partialDeriv_zero_partialDeriv_zero_im_comp hD' hf (hXmem s)
  simpa [hψX s] using h

private lemma fv_G01 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₁₂ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₁₂ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₁₂ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (0 : Fin 2)
          (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) (X s ω))
        (fun s ω => C₁₂ (min s t) ω) t ω =
      finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).re) C₁₂ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  refine finiteVariationIntegral_congr_pointwise ?_
  intro s _ _
  have h := partialDeriv_zero_partialDeriv_one_im_comp hD' hf (hXmem s)
  simpa [hψX s] using h

private lemma fv_G10 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₂₁ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₂₁ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₂₁ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (1 : Fin 2)
          (partialDeriv (0 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) (X s ω))
        (fun s ω => C₂₁ (min s t) ω) t ω =
      finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).re) C₂₁ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  refine finiteVariationIntegral_congr_pointwise ?_
  intro s _ _
  have h := partialDeriv_one_partialDeriv_zero_im_comp hD' hf (hXmem s)
  simpa [hψX s] using h

private lemma fv_G11 (hD' : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' D)) (hf : AnalyticOnNhd ℂ f D)
    {X : ℝ≥0 → Ω → Fin 2 → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hψX : ∀ s, complexOfFin2ContinuousLinearMap (X s ω) = Z s ω) (hXmem : ∀ s, X s ω ∈ complexOfFin2ContinuousLinearMap ⁻¹' D)
    {C₂₂ : ℝ≥0 → Ω → ℝ}
    (hCvar : LocallyBoundedVariationOn (fun s => C₂₂ s ω) Set.univ)
    (hCrc : IsRightContinuous fun s => C₂₂ s ω) :
    finiteVariationIntegral
        (fun s ω => partialDeriv (1 : Fin 2)
          (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) (X s ω))
        (fun s ω => C₂₂ (min s t) ω) t ω =
      - finiteVariationIntegral (fun s ω => (deriv (deriv f) (Z s ω)).im) C₂₂ t ω := by
  rw [finiteVariationIntegral_stop hCvar hCrc]
  rw [finiteVariationIntegral_congr_pointwise
    (V := fun s ω => partialDeriv (1 : Fin 2)
      (partialDeriv (1 : Fin 2) (fun u => (f (complexOfFin2ContinuousLinearMap u)).im)) (X s ω))
    (W := fun s ω => -(deriv (deriv f) (Z s ω)).im) (C := C₂₂) (t := t) (ω := ω)]
  · exact finiteVariationIntegral_neg_integrand (fun s ω => (deriv (deriv f) (Z s ω)).im) C₂₂ t ω
  · intro s _ _
    have h := partialDeriv_one_partialDeriv_one_im_comp hD' hf (hXmem s)
    simpa [hψX s] using h

end SecondDerivativeIntegrals

section ComplexIto

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

set_option maxHeartbeats 400000 in
-- The proof expands the two-dimensional local Itô formula and compares the resulting Stieltjes integrals.
/-- [kallenberg2021], Corollary 18.20: let `f` be analytic on an open set `D` of `ℂ`, and `Z` a
complex continuous semi-martingale which almost surely stays in `D`. Then
`f (Z) = f (Z_0) + f' (Z) · Z + (1/2) f'' (Z) · [Z]`, with the complex derivatives of `f` and the
bilinear `[Z]`. Here `I = f' (Z) · Z`, `C = [Z]` and `J = f'' (Z) · [Z]`; these processes exist. The
set `D` need not be connected. -/
theorem complex_ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {Z : ℝ≥0 → Ω → ℂ} (hZ : IsComplexContinuousSemimartingale 𝓕 P Z)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    (∃ I C J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z (fun t ω ↦ deriv f (Z t ω)) I ∧ IsComplexCovariation 𝓕 P Z Z C ∧
      IsComplexIntegral 𝓕 P C (fun t ω ↦ deriv (deriv f) (Z t ω)) J) ∧
      ∀ I C J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z (fun t ω ↦ deriv f (Z t ω)) I → IsComplexCovariation 𝓕 P Z Z C →
        IsComplexIntegral 𝓕 P C (fun t ω ↦ deriv (deriv f) (Z t ω)) J →
          Indistinguishable P (fun t ω ↦ f (Z t ω)) fun t ω ↦ f (Z 0 ω) + I t ω + 1 / 2 * J t ω := by
  classical
  let D' : Set (Fin 2 → ℝ) := complexOfFin2ContinuousLinearMap ⁻¹' D
  let X : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω => ![(Z t ω).re, (Z t ω).im]
  let F : (Fin 2 → ℝ) → ℝ := fun y => (f (complexOfFin2ContinuousLinearMap y)).re
  let G : (Fin 2 → ℝ) → ℝ := fun y => (f (complexOfFin2ContinuousLinearMap y)).im
  let V₁r : ℝ≥0 → Ω → ℝ := fun t ω => (deriv f (Z t ω)).re
  let V₁i : ℝ≥0 → Ω → ℝ := fun t ω => (deriv f (Z t ω)).im
  let V₂r : ℝ≥0 → Ω → ℝ := fun t ω => (deriv (deriv f) (Z t ω)).re
  let V₂i : ℝ≥0 → Ω → ℝ := fun t ω => (deriv (deriv f) (Z t ω)).im
  have hψX : ∀ t ω, complexOfFin2ContinuousLinearMap (X t ω) = Z t ω := by
    intro t ω
    simp [X, complexOfFin2ContinuousLinearMap_apply, Complex.re_add_im]
  have hXsm : IsVectorContinuousSemimartingale 𝓕 P X := by
    intro i
    fin_cases i
    · simpa [X] using hZ.1
    · simpa [X] using hZ.2
  have hD' : IsOpen D' := hD.preimage complexOfFin2ContinuousLinearMap.continuous
  have hF_cd : ContDiffOn ℝ 2 F D' := by
    simpa [F, D'] using contDiffOn_two_re_comp hD hf
  have hG_cd : ContDiffOn ℝ 2 G D' := by
    simpa [G, D'] using contDiffOn_two_im_comp hD hf
  have hX_mem_D' : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D' := by
    filter_upwards [hZD] with ω hω t
    show complexOfFin2ContinuousLinearMap (X t ω) ∈ D
    rw [hψX t ω]
    exact hω t
  let ζ : Ω → WithTop ℝ≥0 := firstExitTime X D'
  have hζ_top : ∀ᵐ ω ∂P, ζ ω = ⊤ := by
    filter_upwards [hX_mem_D'] with ω hω
    exact firstExitTime_eq_top_of_forall_mem hω
  have hBefore : ∀ i, IsContinuousSemimartingaleBefore 𝓕 P ζ (fun t ω => X t ω i) := by
    intro i
    refine ⟨fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
      isAnnouncedBy_const_nat_of_ae_eq_top hζ_top, fun n => ?_⟩
    obtain ⟨M, A, hdec⟩ := hXsm i
    exact ⟨stoppedProcess M _, stoppedProcess A _,
      IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec
        (isStoppingTime_const 𝓕 ((n : ℝ≥0)))⟩
  have hZc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω :=
    continuous_of_isComplexContinuousSemimartingale hZ
  have hZad : Adapted 𝓕 Z := adapted_of_isComplexContinuousSemimartingale hZ
  have hV₁r_ad : Adapted 𝓕 V₁r := by
    intro t
    exact Complex.measurable_re.comp (adapted_deriv_comp hZad f t)
  have hV₁i_ad : Adapted 𝓕 V₁i := by
    intro t
    exact Complex.measurable_im.comp (adapted_deriv_comp hZad f t)
  have hV₂r_ad : Adapted 𝓕 V₂r := by
    intro t
    exact Complex.measurable_re.comp (adapted_deriv_comp hZad (deriv f) t)
  have hV₂i_ad : Adapted 𝓕 V₂i := by
    intro t
    exact Complex.measurable_im.comp (adapted_deriv_comp hZad (deriv f) t)
  have hV₁c : ∀ᵐ ω ∂P, Continuous fun t => deriv f (Z t ω) :=
    continuous_deriv_comp_of_analyticOnNhd hf hZc hZD
  have hV₂c : ∀ᵐ ω ∂P, Continuous fun t => deriv (deriv f) (Z t ω) :=
    continuous_deriv_comp_of_analyticOnNhd hf.deriv hZc hZD
  have hV₁r_c : ∀ᵐ ω ∂P, Continuous fun t => V₁r t ω :=
    hV₁c.mono fun ω hω => Complex.continuous_re.comp hω
  have hV₁i_c : ∀ᵐ ω ∂P, Continuous fun t => V₁i t ω :=
    hV₁c.mono fun ω hω => Complex.continuous_im.comp hω
  have hV₂r_c : ∀ᵐ ω ∂P, Continuous fun t => V₂r t ω :=
    hV₂c.mono fun ω hω => Complex.continuous_re.comp hω
  have hV₂i_c : ∀ᵐ ω ∂P, Continuous fun t => V₂i t ω :=
    hV₂c.mono fun ω hω => Complex.continuous_im.comp hω
  constructor
  · obtain ⟨I0, hI0⟩ := isComplexIntegral_of_continuous h𝓕 hZ hV₁r_ad hV₁i_ad hV₁c
    obtain ⟨Q, hQ⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.1 hZ.1).1
    obtain ⟨R, hR⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.2 hZ.2).1
    obtain ⟨K, hK⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.1 hZ.2).1
    let C0 : ℝ≥0 → Ω → ℂ := fun t ω => (Q t ω : ℂ) + 2 * Complex.I * K t ω - R t ω
    have hZ_eq : Z = fun t ω => ((Z t ω).re : ℂ) + (Z t ω).im * Complex.I := by
      funext t ω
      exact (Complex.re_add_im (Z t ω)).symm
    have hself := isComplexCovariation_self_iff h𝓕 hQ hR hK C0
    have hC0_sm : IsComplexContinuousSemimartingale 𝓕 P C0 := hself.2
    have hC0 : IsComplexCovariation 𝓕 P Z Z C0 := by
      rw [hZ_eq]
      exact hself.1.mpr (Indistinguishable.refl P C0)
    obtain ⟨J0, hJ0⟩ := isComplexIntegral_of_continuous h𝓕 hC0_sm hV₂r_ad hV₂i_ad hV₂c
    exact ⟨I0, C0, J0, hI0, hC0, hJ0⟩
  · intro I C J hI hC hJ
    obtain ⟨I₁, I₂, I₃, I₄, hI₁, hI₂, hI₃, hI₄, hIind⟩ := hI
    obtain ⟨C₁₁, C₂₂, C₁₂, C₂₁, hC₁₁, hC₂₂, hC₁₂, hC₂₁, hCind⟩ := hC
    obtain ⟨J₁, J₂, J₃, J₄, hJ₁, hJ₂, hJ₃, hJ₄, hJind⟩ := hJ
    have hCre : Indistinguishable P (fun t ω => (C t ω).re) (fun t ω => C₁₁ t ω - C₂₂ t ω) := by
      filter_upwards [hCind] with ω hω t
      rw [hω t]
      simp
    have hCim : Indistinguishable P (fun t ω => (C t ω).im) (fun t ω => C₁₂ t ω + C₂₁ t ω) := by
      filter_upwards [hCind] with ω hω t
      rw [hω t]
      simp
    let K₁₁r : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂r C₁₁
    let K₂₂r : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂r C₂₂
    let K₁₂r : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂r C₁₂
    let K₂₁r : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂r C₂₁
    let K₁₁i : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂i C₁₁
    let K₂₂i : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂i C₂₂
    let K₁₂i : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂i C₁₂
    let K₂₁i : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V₂i C₂₁
    have hC₁₁cv := continuous_and_hasLocallyFiniteVariation_of_isSemimartingaleCovariation hC₁₁
    have hC₂₂cv := continuous_and_hasLocallyFiniteVariation_of_isSemimartingaleCovariation hC₂₂
    have hC₁₂cv := continuous_and_hasLocallyFiniteVariation_of_isSemimartingaleCovariation hC₁₂
    have hC₂₁cv := continuous_and_hasLocallyFiniteVariation_of_isSemimartingaleCovariation hC₂₁
    have hK₁₁r : IsSemimartingaleIntegral 𝓕 P C₁₁ V₂r K₁₁r :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₁₁ hV₂r_ad hV₂r_c
    have hK₂₂r : IsSemimartingaleIntegral 𝓕 P C₂₂ V₂r K₂₂r :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₂₂ hV₂r_ad hV₂r_c
    have hK₁₂r : IsSemimartingaleIntegral 𝓕 P C₁₂ V₂r K₁₂r :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₁₂ hV₂r_ad hV₂r_c
    have hK₂₁r : IsSemimartingaleIntegral 𝓕 P C₂₁ V₂r K₂₁r :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₂₁ hV₂r_ad hV₂r_c
    have hK₁₁i : IsSemimartingaleIntegral 𝓕 P C₁₁ V₂i K₁₁i :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₁₁ hV₂i_ad hV₂i_c
    have hK₂₂i : IsSemimartingaleIntegral 𝓕 P C₂₂ V₂i K₂₂i :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₂₂ hV₂i_ad hV₂i_c
    have hK₁₂i : IsSemimartingaleIntegral 𝓕 P C₁₂ V₂i K₁₂i :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₁₂ hV₂i_ad hV₂i_c
    have hK₂₁i : IsSemimartingaleIntegral 𝓕 P C₂₁ V₂i K₂₁i :=
      isSemimartingaleIntegral_finiteVariation_of_covariation h𝓕 hC₂₁ hV₂i_ad hV₂i_c
    have hJ₁_eq : Indistinguishable P J₁ (fun t ω => K₁₁r t ω - K₂₂r t ω) :=
      indistinguishable_integral_integrator_sub h𝓕 hJ₁ hK₁₁r hK₂₂r hV₂r_ad hV₂r_c hCre
    have hJ₂_eq : Indistinguishable P J₂ (fun t ω => K₁₂i t ω + K₂₁i t ω) :=
      indistinguishable_integral_integrator_add h𝓕 hJ₂ hK₁₂i hK₂₁i hV₂i_ad hV₂i_c hCim
    have hJ₃_eq : Indistinguishable P J₃ (fun t ω => K₁₂r t ω + K₂₁r t ω) :=
      indistinguishable_integral_integrator_add h𝓕 hJ₃ hK₁₂r hK₂₁r hV₂r_ad hV₂r_c hCim
    have hJ₄_eq : Indistinguishable P J₄ (fun t ω => K₁₁i t ω - K₂₂i t ω) :=
      indistinguishable_integral_integrator_sub h𝓕 hJ₄ hK₁₁i hK₂₂i hV₂i_ad hV₂i_c hCre
    let Cmat : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := ![![C₁₁, C₁₂], ![C₂₁, C₂₂]]
    let IF : Fin 2 → ℝ≥0 → Ω → ℝ := ![I₁, fun t ω => - I₂ t ω]
    let IG : Fin 2 → ℝ≥0 → Ω → ℝ := ![I₄, I₃]
    have hCmat : ∀ i j, IsSemimartingaleCovariationBefore 𝓕 P ζ
        (fun t ω => X t ω i) (fun t ω => X t ω j) (Cmat i j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [Cmat, X] using IsSemimartingaleCovariation.before_of_ae_eq_top h𝓕 hζ_top hC₁₁
      · simpa [Cmat, X] using IsSemimartingaleCovariation.before_of_ae_eq_top h𝓕 hζ_top hC₁₂
      · simpa [Cmat, X] using IsSemimartingaleCovariation.before_of_ae_eq_top h𝓕 hζ_top hC₂₁
      · simpa [Cmat, X] using IsSemimartingaleCovariation.before_of_ae_eq_top h𝓕 hζ_top hC₂₂
    have hIF : ∀ i, IsSemimartingaleIntegralBefore 𝓕 P ζ (fun t ω => X t ω i)
        (fun t ω => partialDeriv i F (X t ω)) (IF i) := by
      intro i
      fin_cases i
      · have hI₁X : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 0) V₁r I₁ := by
          simpa [X] using hI₁
        have hb := IsSemimartingaleIntegral.before_of_ae_eq_top h𝓕 hζ_top hI₁X
        have hEq : ∀ᵐ ω ∂P, ∀ s, V₁r s ω =
            partialDeriv (0 : Fin 2) F (X s ω) := by
          filter_upwards [hX_mem_D'] with ω hω s
          have hs := partialDeriv_zero_re_comp
            ((hf (complexOfFin2ContinuousLinearMap (X s ω)) (hω s)).differentiableAt)
          rw [hψX s ω] at hs
          simpa [F] using hs.symm
        simpa [IF] using IsSemimartingaleIntegralBefore.congr_integrand_ae_all hb hEq
      · have hI₂X : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 1) V₁i I₂ := by
          simpa [X] using hI₂
        have hI₂Xn := IsSemimartingaleIntegral.neg h𝓕 hI₂X
        have hb := IsSemimartingaleIntegral.before_of_ae_eq_top h𝓕 hζ_top hI₂Xn
        have hEq : ∀ᵐ ω ∂P, ∀ s, (fun t ω => - V₁i t ω) s ω =
            partialDeriv (1 : Fin 2) F (X s ω) := by
          filter_upwards [hX_mem_D'] with ω hω s
          have hs := partialDeriv_one_re_comp
            ((hf (complexOfFin2ContinuousLinearMap (X s ω)) (hω s)).differentiableAt)
          rw [hψX s ω] at hs
          simpa [F] using hs.symm
        simpa [IF] using IsSemimartingaleIntegralBefore.congr_integrand_ae_all hb hEq
    have hIG : ∀ i, IsSemimartingaleIntegralBefore 𝓕 P ζ (fun t ω => X t ω i)
        (fun t ω => partialDeriv i G (X t ω)) (IG i) := by
      intro i
      fin_cases i
      · have hI₄X : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 0) V₁i I₄ := by
          simpa [X] using hI₄
        have hb := IsSemimartingaleIntegral.before_of_ae_eq_top h𝓕 hζ_top hI₄X
        have hEq : ∀ᵐ ω ∂P, ∀ s, V₁i s ω =
            partialDeriv (0 : Fin 2) G (X s ω) := by
          filter_upwards [hX_mem_D'] with ω hω s
          have hs := partialDeriv_zero_im_comp
            ((hf (complexOfFin2ContinuousLinearMap (X s ω)) (hω s)).differentiableAt)
          rw [hψX s ω] at hs
          simpa [G] using hs.symm
        simpa [IG] using IsSemimartingaleIntegralBefore.congr_integrand_ae_all hb hEq
      · have hI₃X : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 1) V₁r I₃ := by
          simpa [X] using hI₃
        have hb := IsSemimartingaleIntegral.before_of_ae_eq_top h𝓕 hζ_top hI₃X
        have hEq : ∀ᵐ ω ∂P, ∀ s, V₁r s ω =
            partialDeriv (1 : Fin 2) G (X s ω) := by
          filter_upwards [hX_mem_D'] with ω hω s
          have hs := partialDeriv_one_im_comp
            ((hf (complexOfFin2ContinuousLinearMap (X s ω)) (hω s)).differentiableAt)
          rw [hψX s ω] at hs
          simpa [G] using hs.symm
        simpa [IG] using IsSemimartingaleIntegralBefore.congr_integrand_ae_all hb hEq
    have hFform := (local_ito_formula h𝓕 hD' hBefore hF_cd).2.2 IF Cmat hIF hCmat
    have hGform := (local_ito_formula h𝓕 hD' hBefore hG_cd).2.2 IG Cmat hIG hCmat
    filter_upwards [hFform, hGform, hIind, hJind, hJ₁_eq, hJ₂_eq, hJ₃_eq, hJ₄_eq,
      hX_mem_D', hζ_top, hC₁₁cv.1, hC₁₁cv.2, hC₂₂cv.1, hC₂₂cv.2,
      hC₁₂cv.1, hC₁₂cv.2, hC₂₁cv.1, hC₂₁cv.2]
      with ω hFω hGω hIω hJω hJ₁ω hJ₂ω hJ₃ω hJ₄ω hXmemω hζω
        hC₁₁c hC₁₁v hC₂₂c hC₂₂v hC₁₂c hC₁₂v hC₂₁c hC₂₁v
    intro t
    have htζ : (t : WithTop ℝ≥0) < ζ ω := by
      rw [hζω]
      exact WithTop.coe_lt_top t
    have hsumF_first : (∑ i : Fin 2, IF i t ω) = I₁ t ω - I₂ t ω := by
      simp [IF, Fin.sum_univ_two]
      ring
    have hsumG_first : (∑ i : Fin 2, IG i t ω) = I₃ t ω + I₄ t ω := by
      simp [IG, Fin.sum_univ_two]
      ring
    have hsumF_second :
        (∑ i : Fin 2, ∑ j : Fin 2,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j F) (X s ω))
            (fun s ω => Cmat i j (min s t) ω) t ω) =
          K₁₁r t ω - K₂₂r t ω - K₁₂i t ω - K₂₁i t ω := by
      simp only [Fin.sum_univ_two, Cmat, F, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [fv_F00 hD' hf (fun s => hψX s ω) hXmemω hC₁₁v hC₁₁c.isRightContinuous,
        fv_F01 hD' hf (fun s => hψX s ω) hXmemω hC₁₂v hC₁₂c.isRightContinuous,
        fv_F10 hD' hf (fun s => hψX s ω) hXmemω hC₂₁v hC₂₁c.isRightContinuous,
        fv_F11 hD' hf (fun s => hψX s ω) hXmemω hC₂₂v hC₂₂c.isRightContinuous]
      simp only [K₁₁r, K₂₂r, K₁₂i, K₂₁i]
      ring
    have hsumG_second :
        (∑ i : Fin 2, ∑ j : Fin 2,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j G) (X s ω))
            (fun s ω => Cmat i j (min s t) ω) t ω) =
          K₁₁i t ω - K₂₂i t ω + K₁₂r t ω + K₂₁r t ω := by
      simp only [Fin.sum_univ_two, Cmat, G, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [fv_G00 hD' hf (fun s => hψX s ω) hXmemω hC₁₁v hC₁₁c.isRightContinuous,
        fv_G01 hD' hf (fun s => hψX s ω) hXmemω hC₁₂v hC₁₂c.isRightContinuous,
        fv_G10 hD' hf (fun s => hψX s ω) hXmemω hC₂₁v hC₂₁c.isRightContinuous,
        fv_G11 hD' hf (fun s => hψX s ω) hXmemω hC₂₂v hC₂₂c.isRightContinuous]
      simp only [K₁₁i, K₂₂i, K₁₂r, K₂₁r]
      ring
    have hK1 : K₁₁r t ω - K₂₂r t ω = J₁ t ω := (hJ₁ω t).symm
    have hK2 : K₁₂i t ω + K₂₁i t ω = J₂ t ω := (hJ₂ω t).symm
    have hK3 : K₁₂r t ω + K₂₁r t ω = J₃ t ω := (hJ₃ω t).symm
    have hK4 : K₁₁i t ω - K₂₂i t ω = J₄ t ω := (hJ₄ω t).symm
    have hsumF_second' :
        (∑ i : Fin 2, ∑ j : Fin 2,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j F) (X s ω))
            (fun s ω => Cmat i j (min s t) ω) t ω) =
          J₁ t ω - J₂ t ω := by
      rw [hsumF_second]
      have h12 : K₁₁r t ω - K₂₂r t ω - K₁₂i t ω - K₂₁i t ω =
          (K₁₁r t ω - K₂₂r t ω) - (K₁₂i t ω + K₂₁i t ω) := by ring
      rw [h12, hK1, hK2]
    have hsumG_second' :
        (∑ i : Fin 2, ∑ j : Fin 2,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j G) (X s ω))
            (fun s ω => Cmat i j (min s t) ω) t ω) =
          J₃ t ω + J₄ t ω := by
      rw [hsumG_second]
      have h34 : K₁₁i t ω - K₂₂i t ω + K₁₂r t ω + K₂₁r t ω =
          (K₁₁i t ω - K₂₂i t ω) + (K₁₂r t ω + K₂₁r t ω) := by ring
      rw [h34, hK4, hK3]
      ring
    have hF_re : F (X t ω) = F (X 0 ω) + (I₁ t ω - I₂ t ω) +
        1 / 2 * (J₁ t ω - J₂ t ω) := by
      have h := hFω t htζ
      rw [hsumF_first, hsumF_second'] at h
      exact h
    have hG_re : G (X t ω) = G (X 0 ω) + (I₃ t ω + I₄ t ω) +
        1 / 2 * (J₃ t ω + J₄ t ω) := by
      have h := hGω t htζ
      rw [hsumG_first, hsumG_second'] at h
      exact h
    have hfZt : f (Z t ω) = (F (X t ω) : ℂ) + (G (X t ω) : ℂ) * Complex.I := by
      rw [← hψX t ω]
      simp [F, G]
    have hfZ0 : f (Z 0 ω) = (F (X 0 ω) : ℂ) + (G (X 0 ω) : ℂ) * Complex.I := by
      rw [← hψX 0 ω]
      simp [F, G]
    rw [hfZt, hfZ0, hIω t, hJω t, hF_re, hG_re]
    push_cast
    ring

end ComplexIto

end Kallenberg.Internal.StochasticCalculus
