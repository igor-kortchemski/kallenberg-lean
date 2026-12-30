/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.StochasticCalculus.QuadraticVariation

/-! # Canonical covariation of continuous local martingales -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus
open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous local martingale is a continuous semimartingale with zero finite-variation part. -/
theorem isContinuousSemimartingaleDecomposition_self {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ 0) := by
  refine
    { adapted := hM.stronglyAdapted.adapted
      isContinuousLocalMartingale := hM
      adapted_variation := fun _ ↦ measurable_const
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }

/-- A covariation of continuous local martingales is a semi-martingale covariation. -/
theorem isSemimartingaleCovariation_of_isCovariation {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) :
    IsSemimartingaleCovariation 𝓕 P M N C :=
  ⟨M, fun _ _ ↦ (0 : ℝ), N, fun _ _ ↦ (0 : ℝ),
    isContinuousSemimartingaleDecomposition_self hM,
    isContinuousSemimartingaleDecomposition_self hN, hC⟩

/-- The semimartingale covariation of continuous local martingales is their covariation, conversely.
-/
theorem isCovariation_of_isSemimartingaleCovariation [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsSemimartingaleCovariation 𝓕 P M N V) :
    IsCovariation 𝓕 P M N V :=
  (isSemimartingaleCovariation_iff h𝓕 (isContinuousSemimartingaleDecomposition_self hM)
    (isContinuousSemimartingaleDecomposition_self hN) V).mp hV

/-- A continuous local martingale with zero initial value and zero self-covariation vanishes. -/
theorem indistinguishable_zero_of_isCovariation_zero [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {D : ℝ≥0 → Ω → ℝ} (hD : IsContinuousLocalMartingale 𝓕 P D)
    (hD0 : ∀ᵐ ω ∂P, D 0 ω = 0)
    (hzero : IsCovariation 𝓕 P D D (fun _ _ ↦ 0)) :
    Indistinguishable P D (fun _ _ ↦ 0) := by
  have hsq := (Kallenberg.Internal.StochasticCalculus.lintegral_sq_le_of_covariation h𝓕 hD hD0 hzero).2
  have htermin : ∫⁻ ω, terminalValue (fun _ _ ↦ (0 : ℝ)) ω ∂P = 0 := by
    simp [terminalValue]
  have hzero_lintegral : ∫⁻ ω, (totalSup D ω) ^ 2 ∂P = 0 := by
    refine le_antisymm ?_ (by simp)
    rw [htermin, mul_zero] at hsq
    exact hsq
  have hmeas : AEMeasurable (fun ω ↦ (totalSup D ω) ^ 2) P :=
    (Kallenberg.Internal.StochasticCalculus.aemeasurable_totalSup D
      (fun t ↦ ((hD.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hD.continuous.mono fun ω h ↦ h.isRightContinuous)).pow_const 2
  have htot : ∀ᵐ ω ∂P, totalSup D ω = 0 := by
    have h := (lintegral_eq_zero_iff' hmeas).1 hzero_lintegral
    filter_upwards [h] with ω hω
    simpa [pow_two, mul_eq_zero] using hω
  filter_upwards [htot] with ω hω t
  have hle : ‖D t ω‖ₑ ≤ totalSup D ω := le_iSup (fun s ↦ ‖D s ω‖ₑ) t
  rw [hω] at hle
  have hzero_enorm : ‖D t ω‖ₑ = 0 := le_antisymm hle (by simp)
  by_contra hne
  have hpos : 0 < ‖D t ω‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_pos.2 (abs_pos.2 hne)
  exact hpos.ne' hzero_enorm

/-- Adding a variable of `𝓕 0` to the first process does not change the covariation with a second
process. -/
theorem isCovariation_add_initial_left [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsCovariation 𝓕 P M N V) {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) N V := by
  obtain ⟨h1, -, h2⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
    (P := P) (𝓕 := 𝓕) (ξ := ξ) hξ
  have h := Kallenberg.Internal.StochasticCalculus.isCovariation_linear h𝓕 hM h1 hN hV (h2 N hN) 1 1
  have hfun : (fun t ω ↦ 1 * M t ω + 1 * ξ ω) = fun t ω ↦ M t ω + ξ ω := by
    funext t ω
    ring
  have hVfun : (fun t ω ↦ 1 * V t ω + 1 * (fun _ _ ↦ (0 : ℝ)) t ω) = V := by
    funext t ω
    ring
  rwa [hfun, hVfun] at h

/-- Adding variables measurable at time `0` to both arguments preserves covariation. -/
theorem isCovariation_add_initial [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsCovariation 𝓕 P M N V) {ξ η : Ω → ℝ}
    (hξ : Measurable[𝓕 0] ξ) (hη : Measurable[𝓕 0] η) :
    IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun t ω ↦ N t ω + η ω) V := by
  have hξlc : IsContinuousLocalMartingale 𝓕 P (fun _ ↦ ξ) := (isCovariation_const (P := P) (𝓕 := 𝓕) hξ).1
  have hηlc : IsContinuousLocalMartingale 𝓕 P (fun _ ↦ η) := (isCovariation_const (P := P) (𝓕 := 𝓕) hη).1
  have hξN : IsCovariation 𝓕 P (fun _ ↦ ξ) N fun _ _ ↦ 0 :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) hξ).2.2 N hN
  have h1 := isCovariation_linear h𝓕 hM hξlc hN hV hξN 1 1
  have h1' : IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) N V :=
    IsCovariation.congr h𝓕 h1 (.of_forall fun ω t ↦ by ring) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun ω t ↦ by ring)
  have hMadd : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω + ξ ω) :=
    IsContinuousLocalMartingale.add h𝓕 hM hξlc
  have hMη : IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun _ ↦ η) fun _ _ ↦ 0 :=
    isCovariation_comm.mp ((isCovariation_const (P := P) (𝓕 := 𝓕) hη).2.2
      (fun t ω ↦ M t ω + ξ ω) hMadd)
  have h2 := isCovariation_linear_right h𝓕 hMadd hN hηlc h1' hMη 1 1
  exact IsCovariation.congr h𝓕 h2 (.of_forall fun _ _ ↦ rfl) (.of_forall fun ω t ↦ by ring)
    (.of_forall fun ω t ↦ by ring)

end Kallenberg.Internal.BrownianCalculus
