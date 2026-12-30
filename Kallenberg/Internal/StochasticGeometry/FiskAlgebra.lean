/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
-- opened for the private lemma `isSemimartingaleCovariation_finset_sum_right`
import all Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.ComplexSemimartingaleCalculus
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.StochasticCalculus.CovariationChecks

/-! # Auxiliary results: Finite Stratonovich calculus

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations

namespace Kallenberg.Internal.StochasticGeometry.FiskAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable (h𝓕 : 𝓕.IsCompleteFor P)
include h𝓕

/-- The Stratonovich integral of the constant integrand `1` is the increment of the integrator. -/
theorem one {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y) :
    IsStratonovichIntegral 𝓕 P Y (fun _ _ ↦ 1) (fun t ω ↦ Y t ω - Y 0 ω) := by
  have hconst : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 0) :=
    { adapted := adapted_const 𝓕 (1 : ℝ)
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (1 : ℝ)) measurable_const).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hC : IsSemimartingaleCovariation 𝓕 P (fun _ _ ↦ (1 : ℝ)) Y (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_of_finiteVariation h𝓕 hY hconst (.of_forall fun _ _ ↦ rfl))
  exact ⟨fun t ω ↦ Y t ω - Y 0 ω, fun _ _ ↦ 0,
    Kallenberg.Internal.StochasticEquations.isSemimartingaleIntegral_one h𝓕 hY, hC,
    .of_forall fun _ _ ↦ by simp⟩

/-- Stratonovich integration is additive in the integrator over every finite family. -/
theorem sumLeft {ι : Type*} [Fintype ι] {Y Z : ι → ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hv : IsContinuousSemimartingale 𝓕 P V)
    (hz : ∀ i, IsStratonovichIntegral 𝓕 P (Y i) V (Z i)) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ ∑ i, Y i t ω) V (fun t ω ↦ ∑ i, Z i t ω) := by
  classical
  choose I C hI hC hZ using hz
  have hVad : Adapted 𝓕 V := by
    obtain ⟨M, A, hV⟩ := hv
    exact hV.adapted
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := by
    obtain ⟨M, A, hV⟩ := hv
    exact Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.continuous hV
  have hIsum : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ ∑ i, Y i t ω) V
      (fun t ω ↦ ∑ i, I i t ω) := by
    simpa only [Finset.mem_univ, forall_const] using
      isSemimartingaleIntegral_finset_sum_integrator h𝓕 Finset.univ hVad hVc
        (fun i _ ↦ hI i)
  have hCsum : IsSemimartingaleCovariation 𝓕 P V (fun t ω ↦ ∑ i, Y i t ω)
      (fun t ω ↦ ∑ i, C i t ω) := by
    simpa only [Finset.mem_univ, forall_const] using
      isSemimartingaleCovariation_finset_sum_right h𝓕 Finset.univ hv (fun i _ ↦ hC i)
  refine ⟨fun t ω ↦ ∑ i, I i t ω, fun t ω ↦ ∑ i, C i t ω, hIsum, hCsum, ?_⟩
  filter_upwards [(eventually_all_finset Finset.univ).2 (fun i _ ↦ hZ i)] with ω hω t
  calc
    (∑ i, Z i t ω) = ∑ i, (I i t ω + C i t ω / 2) :=
      Finset.sum_congr rfl fun i hi ↦ hω i hi t
    _ = (∑ i, I i t ω) + (∑ i, C i t ω) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_div]

/-- Stratonovich integration is additive in the integrand over every finite family. -/
theorem sumRight {ι : Type*} [Fintype ι] {V Z : ι → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hy : IsContinuousSemimartingale 𝓕 P Y)
    (hz : ∀ i, IsStratonovichIntegral 𝓕 P Y (V i) (Z i)) :
    IsStratonovichIntegral 𝓕 P Y (fun t ω ↦ ∑ i, V i t ω) (fun t ω ↦ ∑ i, Z i t ω) := by
  classical
  choose I C hI hC hZ using hz
  have hIsum : IsSemimartingaleIntegral 𝓕 P Y (fun t ω ↦ ∑ i, V i t ω)
      (fun t ω ↦ ∑ i, I i t ω) := by
    simpa only [Finset.mem_univ, forall_const] using
      IsSemimartingaleIntegral.finset_sum h𝓕 Finset.univ hy (fun i _ ↦ hI i)
  have hCsum : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ∑ i, V i t ω) Y
      (fun t ω ↦ ∑ i, C i t ω) := by
    apply isSemimartingaleCovariation_comm.mp
    have h := isSemimartingaleCovariation_finset_sum_right h𝓕 Finset.univ hy
      (fun i _ ↦ isSemimartingaleCovariation_comm.mp (hC i))
    simpa only [Finset.mem_univ, forall_const] using h
  refine ⟨fun t ω ↦ ∑ i, I i t ω, fun t ω ↦ ∑ i, C i t ω, hIsum, hCsum, ?_⟩
  filter_upwards [(eventually_all_finset Finset.univ).2 (fun i _ ↦ hZ i)] with ω hω t
  calc
    (∑ i, Z i t ω) = ∑ i, (I i t ω + C i t ω / 2) :=
      Finset.sum_congr rfl fun i hi ↦ hω i hi t
    _ = (∑ i, I i t ω) + (∑ i, C i t ω) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_div]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Stratonovich integral relation is invariant under indistinguishable changes of all its
processes. -/
theorem congr {Y Y' V V' Z Z' : ℝ≥0 → Ω → ℝ}
    (h : IsStratonovichIntegral 𝓕 P Y V Z) (a : Indistinguishable P Y Y')
    (b : Indistinguishable P V V') (c : Indistinguishable P Z Z') :
    IsStratonovichIntegral 𝓕 P Y' V' Z' := by
  obtain ⟨I, C, hI, hC, hZ⟩ := h
  refine ⟨I, C, ?_, ?_, c.symm.trans hZ⟩
  · exact IsSemimartingaleIntegral.congr_integrand_ae_all
      (IsSemimartingaleIntegral.congr h𝓕 hI a (Indistinguishable.refl P I)) b
  · exact isSemimartingaleCovariation_congr h𝓕 hC b a (Indistinguishable.refl P C)

end Kallenberg.Internal.StochasticGeometry.FiskAlgebra
