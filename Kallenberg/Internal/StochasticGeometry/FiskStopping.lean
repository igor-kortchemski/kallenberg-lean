/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation

/-! # Auxiliary results: Stopping and plateau multipliers

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations

namespace Kallenberg.Internal.StochasticGeometry.FiskStopping

private lemma partialDeriv_mul_left (x : Fin 2 → ℝ) :
    partialDeriv 0 (fun y : Fin 2 → ℝ ↦ y 0 * y 1) x = x 1 := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := by fun_prop
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := by fun_prop
  rw [partialDeriv, fderiv_fun_mul h0 h1, fderiv_apply differentiableAt_id, fderiv_apply differentiableAt_id]
  simp

private lemma partialDeriv_mul_right (x : Fin 2 → ℝ) :
    partialDeriv 1 (fun y : Fin 2 → ℝ ↦ y 0 * y 1) x = x 0 := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := by fun_prop
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := by fun_prop
  rw [partialDeriv, fderiv_fun_mul h0 h1, fderiv_apply differentiableAt_id, fderiv_apply differentiableAt_id]
  simp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable (h𝓕 : 𝓕.IsCompleteFor P) {Y V Z : ℝ≥0 → Ω → ℝ}
include h𝓕

/-- Helper used for [kallenberg2021], Theorem 35.2: stopping a Stratonovich integral stops its
integrator, integrand, and value. -/
theorem stop {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime 𝓕 τ)
    (h : IsStratonovichIntegral 𝓕 P Y V Z) :
    IsStratonovichIntegral 𝓕 P (stoppedProcess Y τ) (stoppedProcess V τ)
      (stoppedProcess Z τ) := by
  obtain ⟨I, C, hI, hC, hZ⟩ := h
  obtain ⟨M, A, hY⟩ := (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  have hYτ : IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess Y τ)
      (stoppedProcess M τ) (stoppedProcess A τ) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hY ht
  have hIτ : IsSemimartingaleIntegral 𝓕 P (stoppedProcess Y τ) (stoppedProcess V τ)
      (stoppedProcess I τ) := by
    apply IsSemimartingaleIntegral.congr_ae h𝓕 hYτ (IsSemimartingaleIntegral.stoppedProcess h𝓕 hI ht)
    filter_upwards [ae_mem_Ioc_of_integratorMeasure_stoppedProcess h𝓕
      hY.isContinuousLocalMartingale hY.continuous_variation hY.hasLocallyFiniteVariation ht]
      with ω hω
    filter_upwards [hω] with s hs
    change V s ω = V (min (s : WithTop ℝ≥0) (τ ω)).untopA ω
    rw [min_eq_left hs.2]
    rfl
  refine ⟨stoppedProcess I τ, stoppedProcess C τ, hIτ, IsSemimartingaleCovariation.stoppedProcess h𝓕 hC ht, ?_⟩
  filter_upwards [indistinguishable_stoppedProcess hZ τ] with ω hω t
  exact hω t

/-- Helper used for [kallenberg2021], Theorem 35.2: the two reverse Stratonovich integrals add to
the increment of the product. -/
theorem product {W : ℝ≥0 → Ω → ℝ} (h : IsStratonovichIntegral 𝓕 P Y V Z)
    (h' : IsStratonovichIntegral 𝓕 P V Y W) :
    Indistinguishable P (fun t ω ↦ Z t ω + W t ω)
      (fun t ω ↦ V t ω * Y t ω - V 0 ω * Y 0 ω) := by
  obtain ⟨I, C, hI, -⟩ := id h
  obtain ⟨J, D, hJ, -⟩ := id h'
  have hY : IsContinuousSemimartingale 𝓕 P Y :=
    (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  have hV : IsContinuousSemimartingale 𝓕 P V :=
    (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ).1
  let X : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω ↦ ![Y t ω, V t ω]
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  have hX : IsVectorContinuousSemimartingale 𝓕 P X := by
    intro i
    fin_cases i
    · simpa [X] using hY
    · simpa [X] using hV
  have hf : ContDiff ℝ 3 f := by
    fun_prop
  have hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (X t ω)) (![Z, W] i) := by
    intro i
    fin_cases i
    · simpa [X, f, partialDeriv_mul_left] using h
    · simpa [X, f, partialDeriv_mul_right] using h'
  have hmain := (Kallenberg.stratonovich_formula h𝓕 hX hf).2 ![Z, W] hJ
  filter_upwards [hmain] with ω hω t
  have ht := hω t
  simp [X, f, Fin.sum_univ_two] at ht
  linear_combination -ht

/-- Helper used for [kallenberg2021], Theorem 35.2: on a plateau of the integrand, a stopped
Stratonovich integral is the increment of the integrator. -/
theorem plateau {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime 𝓕 τ)
    (h : IsStratonovichIntegral 𝓕 P Y V Z)
    (hp : ∀ᵐ ω ∂P, τ ω ≠ 0 → ∀ t, stoppedProcess V τ t ω = 1) :
    Indistinguishable P (stoppedProcess Z τ) (fun t ω ↦ stoppedProcess Y τ t ω - Y 0 ω) := by
  obtain ⟨I, C, hI, hC, hZ⟩ := id h
  obtain ⟨M, A, N, B, hVdec, hYdec, hMN⟩ := id hC
  have hV0 : Measurable[𝓕 0] (V 0) := hVdec.adapted 0
  let U : ℝ≥0 → Ω → ℝ := fun _ ω ↦ V 0 ω
  have hVinit : Indistinguishable P (stoppedProcess V τ) U := by
    filter_upwards [hp] with ω hω t
    by_cases hτ : τ ω = 0
    · simp only [stoppedProcess, hτ, U]
      change V (min (t : WithTop ℝ≥0) (0 : WithTop ℝ≥0)).untopA ω = V 0 ω
      rw [min_eq_right (by exact zero_le)]
      rfl
    · rw [hω hτ t]
      have h0 := hω hτ 0
      rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time] at h0
      exact h0.symm
  have hforward : IsStratonovichIntegral 𝓕 P (stoppedProcess Y τ) U (stoppedProcess Z τ) :=
    Kallenberg.Internal.StochasticGeometry.FiskAlgebra.congr h𝓕 (stop h𝓕 ht h)
      (Indistinguishable.refl P (stoppedProcess Y τ)) hVinit
      (Indistinguishable.refl P (stoppedProcess Z τ))
  obtain ⟨Iτ, Cτ, hIτ, -⟩ := id hforward
  have hYτ : IsContinuousSemimartingale 𝓕 P (stoppedProcess Y τ) :=
    (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hIτ).1
  have hUdec : IsContinuousSemimartingaleDecomposition 𝓕 P U U (fun _ _ ↦ 0) :=
    { adapted := by
        intro t
        exact hV0.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
      isContinuousLocalMartingale := (isCovariation_const hV0).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hUsm : IsContinuousSemimartingale 𝓕 P U := ⟨U, fun _ _ ↦ 0, hUdec⟩
  have hzero : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) (stoppedProcess Y τ)
      (fun _ _ ↦ 0) := by
    have hsum := isSemimartingaleIntegral_finset_sum_integrator (ι := Fin 0) h𝓕 Finset.univ
      (X := fun _ ↦ fun _ _ ↦ (0 : ℝ)) (J := fun _ ↦ fun _ _ ↦ (0 : ℝ))
      (Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.adapted hYτ)
      (Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.continuous hYτ) (fun i _ ↦ Fin.elim0 i)
    simpa using hsum
  have hsub : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - U 0 ω)
      (stoppedProcess Y τ) (fun _ _ ↦ 0) := by
    simpa [U] using hzero
  have hreverse : IsStratonovichIntegral 𝓕 P U (stoppedProcess Y τ) (fun _ _ ↦ 0) := by
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0,
      (isSemimartingaleIntegral_sub_initial_iff h𝓕 hUsm).mp hsub,
      isSemimartingaleCovariation_of_finiteVariation h𝓕 hYτ hUdec
        (.of_forall fun _ _ ↦ rfl), .of_forall fun _ _ ↦ by simp⟩
  have hprod := product h𝓕 hforward hreverse
  filter_upwards [hprod, hp] with ω hω hplateau t
  have ht := hω t
  by_cases hτ : τ ω = 0
  · have hZ0 : stoppedProcess Z τ t ω = Z 0 ω := by
      simp only [stoppedProcess, hτ]
      change Z (min (t : WithTop ℝ≥0) (0 : WithTop ℝ≥0)).untopA ω = Z 0 ω
      rw [min_eq_right (by exact zero_le)]
      rfl
    have hY0 : stoppedProcess Y τ t ω = Y 0 ω := by
      simp only [stoppedProcess, hτ]
      change Y (min (t : WithTop ℝ≥0) (0 : WithTop ℝ≥0)).untopA ω = Y 0 ω
      rw [min_eq_right (by exact zero_le)]
      rfl
    rw [hZ0, hY0]
    simp [U, hZ0, hY0, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time] at ht
    linarith
  · have hV0one : V 0 ω = 1 := by
      calc
        V 0 ω = stoppedProcess V τ 0 ω :=
          (Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time V τ ω).symm
        _ = 1 := hplateau hτ 0
    simp [U, hV0one, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time] at ht
    exact ht

end Kallenberg.Internal.StochasticGeometry.FiskStopping

