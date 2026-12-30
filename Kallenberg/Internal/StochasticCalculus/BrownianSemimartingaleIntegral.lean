/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions

/-! # Auxiliary results: the integral of Brownian motion against itself

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section SemimartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.16 and Corollary 18.13: for an `𝓕`-Brownian motion `B`, the
integral `B · B` exists and `∫_0^t B dB = (B_t² - t) / 2`. -/
theorem isSemimartingaleIntegral_brownian (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsSemimartingaleIntegral 𝓕 P B B fun t ω ↦ (B t ω ^ 2 - t) / 2 := by
  have hCovB := isCovariation_brownian hB hB𝓕
  have hzeroVar : HasLocallyFiniteVariation P (fun _ _ ↦ (0 : ℝ)) := by
    filter_upwards with ω
    exact MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
      ((monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ)).monotoneOn Set.univ)
  have hBdec : IsContinuousSemimartingaleDecomposition 𝓕 P B B (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hB𝓕.adapted
      isContinuousLocalMartingale := hCovB.1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hzeroVar
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hBsm : IsContinuousSemimartingale 𝓕 P B :=
    isContinuousSemimartingale_examples.1 B hCovB.1
  obtain ⟨I, hI⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hBsm hB𝓕.adapted).2 hCovB.1.continuous
  have hCovSM : IsSemimartingaleCovariation 𝓕 P B B fun t _ ↦ (t : ℝ) :=
    ⟨B, fun _ _ ↦ (0 : ℝ), B, fun _ _ ↦ (0 : ℝ), hBdec, hBdec, hCovB.2⟩
  have hparts := (integration_by_parts h𝓕 hI hI hCovSM).1
  have hInd : Indistinguishable P I fun t ω ↦ (B t ω ^ 2 - t) / 2 := by
    filter_upwards [hparts, hB.eval_zero_ae_eq_zero] with ω hω h0 t
    have h := hω t
    rw [h0, zero_mul, zero_add] at h
    rw [sq]
    linarith
  exact IsSemimartingaleIntegral.congr h𝓕 hI (Indistinguishable.refl P B) hInd

/-- [kallenberg2021], Theorem 18.11 and Corollary 18.13: for an `𝓕`-Brownian motion `B` with
continuous paths, `(B_t² - t) / 2` is a version of the stochastic integral `B · B`. -/
theorem isStochasticIntegral_brownian (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    IsStochasticIntegral 𝓕 P B B fun t ω ↦ (B t ω ^ 2 - t) / 2 := by
  have hCovB := isCovariation_brownian hB hB𝓕
  have hprog : IsStronglyProgressive 𝓕 B :=
    hB𝓕.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hBc
  have hb : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |B s ω| ≤ C :=
    .of_forall fun ω t ↦ exists_abs_le_of_continuous (hBc ω) t
  have hMV : IsMartingaleIntegrand 𝓕 P B B :=
    isMartingaleIntegrand_of_bounded h𝓕 hCovB.1 hprog hb
  have hSM : IsSemimartingaleIntegral 𝓕 P B B fun t ω ↦ (B t ω ^ 2 - t) / 2 :=
    isSemimartingaleIntegral_brownian h𝓕 hB hB𝓕
  exact ((isSemimartingaleIntegral_special_cases h𝓕).1 B hCovB.1 hMV).mp hSM

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Corollary 18.13: an `𝓕`-Brownian motion is a continuous semi-martingale. -/
theorem isContinuousSemimartingale_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsContinuousSemimartingale 𝓕 P B :=
  isContinuousSemimartingale_examples.1 B (isCovariation_brownian hB hB𝓕).1

end SemimartingaleIntegral

end Kallenberg.Internal.StochasticCalculus
