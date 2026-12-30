/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
public import Kallenberg.Internal.Semimartingales.PureJumpBrackets
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Characterizations of the purely discontinuous and continuous parts

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. A
semi-martingale `X` is purely discontinuous iff `[X^c] = 0`, and this is read on the continuous part
of `[X]`, or on the covariations `[N, X]` with the continuous local martingales `N`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Characterizations of the purely discontinuous semi-martingales -/

/-- If the continuous martingale part `Y` of `X` has bracket `0`, then `X` is purely discontinuous.
-/
private lemma isPurelyDiscontinuousSemimartingale_of_continuousMartingalePart_bracket_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousMartingalePart 𝓕 P X Y) (h0 : IsOptionalCovariation 𝓕 P Y Y fun _ _ ↦ 0) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P X := by
  have hconst := ae_eq_initial_of_isOptionalCovariation_self_zero h𝓕 hY.isContinuousLocalMartingale.toIsLocalMartingale
    (hY.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isCadlag) h0
  obtain ⟨M, A, hdec⟩ := hY.isSemimartingale
  refine IsPurelyDiscontinuousSemimartingale.congr h𝓕
    (isPurelyDiscontinuousSemimartingale_add_initial h𝓕 hY.isPurelyDiscontinuous (hdec.adapted 0)) ?_
  filter_upwards [hconst, hY.zero] with ω h1 h2 t
  rw [h1 t, h2]
  ring

/-- Characterizations that follow from [kallenberg2021], Theorem 20.14: a semi-martingale `X` is
purely discontinuous iff `[X]` is the sum of its jumps, `[X] = [X]^d`, and iff `[N, X] = 0` for
every continuous local martingale `N`. -/
theorem isPurelyDiscontinuousSemimartingale_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    (IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔ Indistinguishable P Q (finiteVariationJumpPart Q)) ∧
      (IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔
        ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsOptionalCovariation 𝓕 P N X fun _ _ ↦ 0) := by
  have hX : IsSemimartingale 𝓕 P X := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨Y, hY⟩ := (exists_isContinuousMartingalePart_and_unique h𝓕 hX).1
  refine ⟨⟨fun h ↦ indistinguishable_finiteVariationJumpPart_of_isPurelyDiscontinuousSemimartingale h𝓕 h hQ, fun h ↦ ?_⟩,
    ⟨fun h N hN ↦ isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hN h, fun h ↦ ?_⟩⟩
  · refine isPurelyDiscontinuousSemimartingale_of_continuousMartingalePart_bracket_zero h𝓕 hY (IsOptionalCovariation.congr h𝓕
      (isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart h𝓕 hY hQ).1 (.refl P Y) (.refl P Y) ?_)
    filter_upwards [h] with ω hω t
    exact sub_eq_zero.2 (hω t)
  · refine isPurelyDiscontinuousSemimartingale_of_continuousMartingalePart_bracket_zero h𝓕 hY ?_
    have h1 : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω) Y fun _ _ ↦ 0 :=
      (isOptionalCovariation_sub_initial_iff h𝓕 hX (isSemimartingale_of_isOptionalCovariation (h Y hY.isContinuousLocalMartingale)).1 _).1
        (isOptionalCovariation_comm.1 (h Y hY.isContinuousLocalMartingale))
    have h2 : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω - Y t ω) Y fun _ _ ↦ 0 := isOptionalCovariation_comm.1
      (isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hY.isContinuousLocalMartingale hY.isPurelyDiscontinuous)
    exact IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_linear h𝓕 h1 h2 1 (-1)) (.of_forall fun ω t ↦ by ring) (.refl P Y)
      (.of_forall fun ω t ↦ by ring)

/-- A semi-martingale `X`, for instance a regular local martingale, is purely discontinuous iff
almost surely `[X]_t = ∑_{s ≤ t} (ΔX_s)²` for all `t`. -/
theorem isPurelyDiscontinuousSemimartingale_iff_indistinguishable_tsum_sq_pathJump (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔
      Indistinguishable P Q fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2 := by
  have h1 : Indistinguishable P (finiteVariationJumpPart Q) fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQ] with ω h t
    exact tsum_congr fun s ↦ by rw [h (s : ℝ≥0), sq]
  exact (isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ).1.trans ⟨fun h ↦ h.trans h1, fun h ↦ h.trans h1.symm⟩

/-- Step for [kallenberg2021], Corollary 20.15, last sentence, purely discontinuous case: if `X` is
a purely discontinuous semi-martingale, for instance a purely discontinuous regular local
martingale, and `V` is locally bounded and predictable, then `V · X` is purely discontinuous. -/
theorem isPurelyDiscontinuousSemimartingale_of_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) (hY : IsPredictableIntegral 𝓕 P X V Y) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P Y := by
  have key {N : ℝ≥0 → Ω → ℝ} (hN : IsContinuousLocalMartingale 𝓕 P N) : IsOptionalCovariation 𝓕 P N Y fun _ _ ↦ 0 :=
    isOptionalCovariation_comm.1 (IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_predictableIntegral h𝓕 hY
      (isOptionalCovariation_comm.1 (isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hN hX)))
      (.refl P Y) (.refl P N) (.of_forall fun ω t ↦ finiteVariationIntegral_zero_right V t ω))
  have hXs := IsPurelyDiscontinuousSemimartingale.isSemimartingale hX
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hXs hXs).1
  have hYs : IsSemimartingale 𝓕 P Y := (isSemimartingale_of_isOptionalCovariation (isOptionalCovariation_predictableIntegral h𝓕 hY hC)).1
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hYs hYs).1
  exact (isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ).2.2 fun N hN ↦ key hN

/-! ### Characterization of the continuous martingale part -/

/-- For a semi-martingale `X`, a continuous local martingale `Y`, `0` at time `0`, is the continuous
martingale part of `X` iff `X - Y` is purely discontinuous. -/
theorem isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hY : IsContinuousLocalMartingale 𝓕 P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) :
    IsContinuousMartingalePart 𝓕 P X Y ↔ IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ X t ω - Y t ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hX, hY, hY0, ?_⟩⟩
  · obtain ⟨M, A, hdec⟩ := hX
    exact IsPurelyDiscontinuousSemimartingale.congr h𝓕
      (isPurelyDiscontinuousSemimartingale_add_initial h𝓕 h.isPurelyDiscontinuous (hdec.adapted 0)) (.of_forall fun ω t ↦ by ring)
  · refine IsPurelyDiscontinuousSemimartingale.congr h𝓕 (isPurelyDiscontinuousSemimartingale_sub_initial h𝓕 h) ?_
    filter_upwards [hY0] with ω h0 t
    rw [h0]
    ring

/-- [kallenberg2021], Corollary 20.15 (i): for a semi-martingale `X`, `X^c` is the almost surely
unique continuous local martingale `Y`, `0` at time `0`, such that `[X - Y]` is almost surely purely
discontinuous, that is, equal to the sum of its jumps. -/
theorem isContinuousMartingalePart_iff_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    (∀ Y : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y ↔ IsContinuousLocalMartingale 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
      ∃ Q : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) Q ∧
        Indistinguishable P Q (finiteVariationJumpPart Q)) ∧
      ∀ Y Y' Q Q' : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Y → (∀ᵐ ω ∂P, Y 0 ω = 0) →
        IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) Q →
          Indistinguishable P Q (finiteVariationJumpPart Q) → IsContinuousLocalMartingale 𝓕 P Y' → (∀ᵐ ω ∂P, Y' 0 ω = 0) →
            IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y' t ω) (fun t ω ↦ X t ω - Y' t ω) Q' →
              Indistinguishable P Q' (finiteVariationJumpPart Q') → Indistinguishable P Y Y' := by
  have key {Y Q : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
      (hQ : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) Q)
      (hQd : Indistinguishable P Q (finiteVariationJumpPart Q)) : IsContinuousMartingalePart 𝓕 P X Y :=
    (isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub h𝓕 hX hY hY0).2
      ((isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ).1.2 hQd)
  refine ⟨fun Y ↦ ⟨fun h ↦ ⟨h.isContinuousLocalMartingale, h.zero, ?_⟩, fun ⟨hY, hY0, Q, hQ, hQd⟩ ↦ key hY hY0 hQ hQd⟩,
    fun Y Y' Q Q' hY hY0 hQ hQd hY' hY0' hQ' hQd' ↦
      (exists_isContinuousMartingalePart_and_unique h𝓕 hX).2.1 Y Y' (key hY hY0 hQ hQd) (key hY' hY0' hQ' hQd')⟩
  have hD := (isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub h𝓕 hX h.isContinuousLocalMartingale h.zero).1 h
  have hDs := IsPurelyDiscontinuousSemimartingale.isSemimartingale hD
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hDs hDs).1
  exact ⟨Q, hQ, (isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ).1.1 hD⟩

end Kallenberg.Internal.Semimartingales
