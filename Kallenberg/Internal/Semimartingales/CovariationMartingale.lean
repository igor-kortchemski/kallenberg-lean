/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.LocalMartingales

/-! # The process `M N - [M, N]`

The product of two local martingales minus their covariation is a local martingale. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A predictable integral has almost surely right-continuous paths. -/
theorem ae_isRightContinuous_of_isPredictableIntegral [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableIntegral 𝓕 P X V Y) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω := by
  obtain ⟨hV, M, A, I, hdec, hI, hYeq⟩ := hY
  have hIcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale
      hI.isLocalL2Martingale).1.2.1
  have hFVrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ finiteVariationIntegral V A t ω :=
    (finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕 hdec.adapted_variation
      hdec.isCadlag_variation hdec.hasLocallyFiniteVariation hV).2.1.mono
      fun ω h => h.isRightContinuous
  filter_upwards [hIcad, hFVrc, hYeq] with ω h1 h2 h3
  rw [show (fun t ↦ Y t ω) = fun t ↦ I t ω + finiteVariationIntegral V A t ω from funext h3]
  exact h1.isRightContinuous.add h2

/-- Step for [kallenberg2021], Theorem 20.6 (vii): the difference between `M N` and `[M, N]` is a
local martingale, for two local martingales `M` and `N`. -/
theorem isLocalMartingale_mul_sub_optionalCovariation [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hN : IsLocalMartingale 𝓕 P N)
    (hC : IsOptionalCovariation 𝓕 P M N C) :
    IsLocalMartingale 𝓕 P fun t ω ↦ M t ω * N t ω - C t ω := by
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hIlm : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hN hI
  have hJlm : IsLocalMartingale 𝓕 P J := isLocalMartingale_predictableIntegral h𝓕 hM hJ
  have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω :=
    ae_isRightContinuous_of_isPredictableIntegral h𝓕 hI
  have hJrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ J t ω :=
    ae_isRightContinuous_of_isPredictableIntegral h𝓕 hJ
  have hconst : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * N 0 ω :=
    isLocalMartingale_const_of_stronglyMeasurable
      ((hM.stronglyAdapted 0).mul (hN.stronglyAdapted 0))
  have hconst_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * N 0 ω :=
    ae_of_all P fun ω ↦
      (IsRightContinuous.const : IsRightContinuous fun _ : ℝ≥0 ↦ M 0 ω * N 0 ω)
  have hsum1 : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * N 0 ω + I t ω :=
    IsLocalMartingale.add h𝓕 hconst hIlm hconst_rc hIrc
  have hsum1_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * N 0 ω + I t ω := by
    filter_upwards [hconst_rc, hIrc] with ω hc hi
    exact hc.add hi
  have hsum : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * N 0 ω + I t ω + J t ω :=
    IsLocalMartingale.add h𝓕 hsum1 hJlm hsum1_rc hJrc
  have hind : Indistinguishable P (fun t ω ↦ M t ω * N t ω - C t ω)
      (fun t ω ↦ M 0 ω * N 0 ω + I t ω + J t ω) := by
    filter_upwards [hCIJ] with ω hω t
    rw [hω t]
    ring
  exact IsLocalMartingale.congr_indistinguishable h𝓕 hsum hind.symm

end Kallenberg.Internal.Semimartingales
