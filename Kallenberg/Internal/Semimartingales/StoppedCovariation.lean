/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations

/-! # The covariation of stopped semimartingales

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
definition of the covariation is checked for `X^τ` and `Y`: on `(0, ∞)` the left limits of `X^τ` are
`X_- 1_{[0, τ]} + X_τ 1_{(τ, ∞)}`, so `(X^τ)_- · Y` is `(X_- · Y)^τ + X_τ (Y - Y^τ)`. The case of
`X^τ` and `Y^τ` follows by symmetry. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section LeftLimits

variable {Ω : Type*}

/-- The left limits of a stopped process at times `t > 0`, for a path with left limits: they are
those of `X` for `t ≤ τ`, and the value `X_τ` for `t > τ`. -/
theorem leftLimProcess_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : IsCadlag fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    leftLimProcess (stoppedProcess X τ) t ω =
      {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (leftLimProcess X t) ω + {ω | τ ω < t}.indicator (stoppedValue X τ) ω := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rcases le_or_gt (t : WithTop ℝ≥0) (τ ω) with h | h
  · have h1 : ω ∈ {ω | (t : WithTop ℝ≥0) ≤ τ ω} := h
    have h2 : ω ∉ {ω | τ ω < t} := not_lt.2 h
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    refine leftLim_eq_of_tendsto (h := hne) ((hX.tendsto_nhdsLT_leftLim t).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (le_of_lt hs)
    exact (stoppedProcess_eq_of_le (hst.trans h)).symm
  · have h1 : ω ∉ {ω | (t : WithTop ℝ≥0) ≤ τ ω} := not_le.2 h
    have h2 : ω ∈ {ω | τ ω < t} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    refine leftLim_eq_of_tendsto (h := hne) (tendsto_const_nhds.congr' ?_)
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [← hc] at h
    filter_upwards [Ioo_mem_nhdsLT (WithTop.coe_lt_coe.1 h)] with s hs
    exact (stoppedProcess_eq_of_ge (hc.symm.le.trans (WithTop.coe_le_coe.2 hs.1.le))).symm

/-- Pointwise, `X^τ Y = (X Y)^τ + X_τ (Y - Y^τ)`. -/
private lemma stoppedProcess_mul_eq (X Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X τ t ω * Y t ω =
      stoppedProcess X τ t ω * stoppedProcess Y τ t ω + stoppedValue X τ ω * (Y t ω - stoppedProcess Y τ t ω) := by
  rcases le_total (t : WithTop ℝ≥0) (τ ω) with h | h
  · rw [stoppedProcess_eq_of_le h, stoppedProcess_eq_of_le h]
    ring
  · rw [show stoppedProcess X τ t ω = stoppedValue X τ ω from stoppedProcess_eq_of_ge h]
    ring

end LeftLimits

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.6 (vi), first half: `[X^τ, Y] = [X, Y]^τ`. -/
private lemma isOptionalCovariation_stoppedProcess_left (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsOptionalCovariation 𝓕 P (stoppedProcess X τ) Y (stoppedProcess C τ) := by
  obtain ⟨⟨M, A, hdec⟩, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [hdec.isCadlag_martingale, hdec.isCadlag_variation, hdec.indistinguishable] with ω h1 h2 h3
    rw [show (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω from funext h3]
    exact h1.fun_add h2
  -- a version of `X` with regular paths everywhere
  obtain ⟨X', hX'a, hX'c, hXX'⟩ := exists_adapted_isCadlag_indistinguishable h𝓕 hdec.adapted hcad
  refine IsOptionalCovariation.congr h𝓕 ?_ (indistinguishable_stoppedProcess hXX'.symm τ) (.refl P Y) (.refl P _)
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := IsOptionalCovariation.congr h𝓕 hC hXX' (.refl P Y) (.refl P C)
  have hJτ := (isPredictableIntegral_stoppedProcess h𝓕 hJ hτ).1
  have hIτ := (isPredictableIntegral_stoppedProcess h𝓕 hI hτ).2
  have hξ : Measurable[hτ.ambientSpace] (stoppedValue X' τ) :=
    measurable_stoppedValue_ambientSpace_of_isRightContinuous (fun t ↦ (hX'a t).stronglyMeasurable)
      (fun ω ↦ (hX'c ω).isRightContinuous) hτ
  have hK := isPredictableIntegral_indicator_Ioi h𝓕 hY hτ hξ
  have hpred : IsPredictableProcess 𝓕 P (leftLimProcess (stoppedProcess X' τ)) := by
    obtain ⟨-, N, B, -, hdec', -⟩ := hJτ
    refine (isLocallyBoundedPredictable_leftLimProcess h𝓕 hdec'.adapted ?_).isPredictableProcess
    filter_upwards [hdec'.isCadlag_martingale, hdec'.isCadlag_variation, hdec'.indistinguishable] with ω h1 h2 h3
    rw [show (fun t ↦ stoppedProcess X' τ t ω) = fun t ↦ N t ω + B t ω from funext h3]
    exact h1.fun_add h2
  refine ⟨_, _, IsPredictableIntegral.congr h𝓕 (isPredictableIntegral_linear h𝓕 hIτ hK hK 1 1).1 (.refl P Y) hpred
    (.of_forall fun ω t ht ↦ ?_) (.refl P _), hJτ, ?_⟩
  · rw [leftLimProcess_stoppedProcess (hX'c ω) τ ht, one_mul, one_mul]
  · filter_upwards [indistinguishable_stoppedProcess hCIJ τ] with ω h1 t
    have h2 : stoppedProcess X' τ 0 ω = X' 0 ω := stoppedProcess_eq_of_le (by exact bot_le)
    have h3 : stoppedProcess C τ t ω =
        stoppedProcess X' τ t ω * stoppedProcess Y τ t ω - X' 0 ω * Y 0 ω - stoppedProcess I τ t ω - stoppedProcess J τ t ω := h1 t
    rw [h3, stoppedProcess_mul_eq X' Y τ t ω, h2]
    ring

/-- [kallenberg2021], Theorem 20.6 (vi): `[X^τ, Y] = [X^τ, Y^τ] = [X, Y]^τ` for every optional time
`τ`. -/
theorem isOptionalCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsOptionalCovariation 𝓕 P (stoppedProcess X τ) Y (stoppedProcess C τ) ∧
      IsOptionalCovariation 𝓕 P (stoppedProcess X τ) (stoppedProcess Y τ) (stoppedProcess C τ) := by
  have h1 := isOptionalCovariation_stoppedProcess_left h𝓕 hC hτ
  have h2 := isOptionalCovariation_stoppedProcess_left h𝓕 (isOptionalCovariation_comm.1 h1) hτ
  rw [stoppedProcess_stoppedProcess_of_le_right le_rfl] at h2
  exact ⟨h1, isOptionalCovariation_comm.1 h2⟩

end Stopping

end Kallenberg.Internal.Semimartingales
