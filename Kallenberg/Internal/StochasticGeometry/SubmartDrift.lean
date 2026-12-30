/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.Semimartingales.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.DoobMeyer
public import Kallenberg.Internal.Semimartingales.ContinuousSemimartingaleParts
-- opened for the private lemma `hasLocallyIntegrableVariation_of_continuous_sum`
import all Kallenberg.Internal.Semimartingales.ContinuousSemimartingaleParts

/-! # Auxiliary results: Local submartingales and drift

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.SubmartDrift

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For a continuous semimartingale decomposition `Y = M + A`, the process `Y` is a local
sub-martingale iff the finite-variation part `A` is almost surely nondecreasing. -/
theorem iff_mono (h𝓕 : 𝓕.IsCompleteFor P) {Y M A : ℝ≥0 → Ω → ℝ}
    (hd : IsContinuousSemimartingaleDecomposition 𝓕 P Y M A) :
    IsLocalSubmartingale 𝓕 P Y ↔ ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω := by
  have hMcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := hd.isContinuousLocalMartingale.continuous
  have hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := hd.continuous_variation
  have hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := by
    filter_upwards [hMcont, hAcont, hd.indistinguishable] with ω hMω hAω hYMA
    have heq : (fun t ↦ Y t ω) = fun t ↦ M t ω + A t ω := funext hYMA
    rw [heq]
    exact hMω.add hAω
  have hM_lm : IsLocalMartingale 𝓕 P M := hd.isContinuousLocalMartingale.toIsLocalMartingale
  have hM_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    hMcont.mono fun _ hω ↦ hω.isCadlag
  have hA_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω :=
    hAcont.mono fun _ hω ↦ hω.isCadlag
  constructor
  · intro hY
    have hYrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω :=
      hYcont.mono fun _ hω ↦ hω.isRightContinuous
    obtain ⟨M', A', hspec', hmono'⟩ :=
      Kallenberg.isSpecialSemimartingale_of_isLocalSubmartingale h𝓕 hY hYrc
    have hA_liv : HasLocallyIntegrableVariation 𝓕 P A :=
      Kallenberg.Internal.Semimartingales.hasLocallyIntegrableVariation_of_continuous_sum h𝓕
        hM_lm hM_cad hd.adapted_variation hA_cad hd.hasLocallyFiniteVariation hYcont hd.indistinguishable
    obtain ⟨A₀, hA₀strong, hA₀cont, hAA₀⟩ :=
      Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
        hd.adapted_variation.stronglyAdapted hAcont
    have hA₀pred : IsStronglyPredictable 𝓕 A₀ :=
      Kallenberg.isStronglyPredictable_of_isLeftContinuous hA₀strong
        fun ω ↦ (hA₀cont ω).isLeftContinuous
    have hA_pred : IsPredictableProcess 𝓕 P A := ⟨A₀, hA₀pred, hAA₀⟩
    have hspecA : IsSpecialSemimartingaleDecomposition 𝓕 P Y M A :=
      { adapted := hd.adapted
        isLocalMartingale := hM_lm
        isCadlag_martingale := hM_cad
        adapted_variation := hd.adapted_variation
        isCadlag_variation := hA_cad
        zero_variation := hd.zero_variation
        hasLocallyFiniteVariation := hd.hasLocallyFiniteVariation
        indistinguishable := hd.indistinguishable
        isPredictableProcess := hA_pred
        hasLocallyIntegrableVariation := hA_liv }
    have hind : Indistinguishable P A A' :=
      ((Kallenberg.isSpecialSemimartingale_iff_and_unique h𝓕 (X := Y)).2 M A M' A' hspecA hspec').2
    filter_upwards [hmono', hind] with ω hω hEq
    intro a b hab
    change A a ω ≤ A b ω
    rw [hEq a, hEq b]
    exact hω hab
  · intro hmono
    have hA_strong : StronglyAdapted 𝓕 A := hd.adapted_variation.stronglyAdapted
    have hp_ae : ∀ᵐ ω ∂P, (Monotone fun t ↦ A t ω) ∧ (fun t ↦ A t ω) 0 = 0 := by
      filter_upwards [hmono, hd.zero_variation] with ω hω h0
      exact ⟨hω, h0⟩
    obtain ⟨A', hA'strong, hA'props, hAA'⟩ :=
      Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable_of_ae h𝓕 hA_strong hAcont
        (p := fun x : ℝ≥0 → ℝ ↦ Monotone x ∧ x 0 = 0) ⟨monotone_const, rfl⟩ hp_ae
    have hA'inc : IsIncreasingProcess 𝓕 A' :=
      { adapted := fun t ↦ (hA'strong t).measurable
        zero := fun ω ↦ (hA'props ω).2.2
        mono := fun ω ↦ (hA'props ω).2.1
        isRightContinuous := fun ω ↦ (hA'props ω).1.isRightContinuous }
    have hA'pred : IsStronglyPredictable 𝓕 A' :=
      Kallenberg.isStronglyPredictable_of_isLeftContinuous hA'strong
        fun ω ↦ (hA'props ω).1.isLeftContinuous
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ A' p.1 p.2}
    have hτ : IsLocalizingSequence 𝓕 τ P :=
      Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_firstLevel h𝓕 hA'strong
        fun ω ↦ (hA'props ω).1
    have hA'locint : HasLocallyIntegrableLimit 𝓕 P A' := by
      refine ⟨τ, hτ, fun n ↦ ?_⟩
      unfold HasIntegrableLimit
      have hbound : ∀ ω, terminalValue (stoppedProcess A' (τ n)) ω ≤ ENNReal.ofReal (n : ℝ) := by
        intro ω
        refine iSup_le fun t ↦ ?_
        have h0 : A' 0 ω ≤ (n : ℝ) := by
          have hzero : A' 0 ω = 0 := (hA'props ω).2.2
          rw [hzero]
          exact Nat.cast_nonneg n
        exact ENNReal.ofReal_le_ofReal
          (Kallenberg.Internal.StochasticCalculus.stoppedProcess_firstLevel_le (Y := A')
            (c := (n : ℝ)) (hA'props ω).1 h0 t)
      calc
        ∫⁻ ω, terminalValue (stoppedProcess A' (τ n)) ω ∂P
            ≤ ∫⁻ _, ENNReal.ofReal (n : ℝ) ∂P := lintegral_mono hbound
        _ = ENNReal.ofReal (n : ℝ) := by simp [lintegral_const]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hDM : IsDoobMeyerDecomposition 𝓕 P Y M A' :=
      { isLocalMartingale := hM_lm
        isRightContinuous := hMcont.mono fun _ hω ↦ hω.isRightContinuous
        isIncreasingProcess := hA'inc
        hasLocallyIntegrableLimit := hA'locint
        isPredictable := hA'pred
        indistinguishable := by
          filter_upwards [hd.indistinguishable, hAA'] with ω hY hAAω
          intro t
          rw [hY t, hAAω t] }
    exact ((Kallenberg.isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition h𝓕 hd.adapted).2
      ⟨M, A', hDM⟩).1

end Kallenberg.Internal.StochasticGeometry.SubmartDrift
