/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties
-- `import all` for the private `measurable_predictable_comap_map`
import all Kallenberg.Internal.LevyProcesses.RandomizedClockExtension
import Kallenberg.Internal.Compensator.Doleans
import Kallenberg.Internal.LevyProcesses.SigmaFields
import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
import Kallenberg.Internal.StochasticCalculus.RunningSupremum

/-! # Auxiliary results: Transport under standard extensions

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales.Pullback

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {𝓖 : Filtration ℝ≥0 m'}
variable {π : Ω' → Ω}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Strong predictability is preserved by pull-back along a standard extension. -/
private lemma isStronglyPredictable_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsStronglyPredictable 𝓕 A) :
    IsStronglyPredictable 𝓖 (fun t ω' ↦ A t (π ω')) := by
  have hπmeas := e.measurePreserving.measurable
  have hmap : Measurable[𝓖.predictable, 𝓕.predictable]
      (fun p : ℝ≥0 × Ω' ↦ (p.1, π p.2)) :=
    (Kallenberg.Internal.LevyProcesses.measurable_predictable_comap_map (𝓕 := 𝓕) (π := π) hπmeas).mono
      (Kallenberg.Internal.LevyProcesses.predictable_mono_of_le (fun t ↦ e.isStandardExtension.le t)) le_rfl
  have hAm : Measurable[𝓕.predictable] (Function.uncurry A) := hA.measurable
  have hcomp : Measurable[𝓖.predictable]
      (fun p : ℝ≥0 × Ω' ↦ Function.uncurry A (p.1, π p.2)) := hAm.comp hmap
  exact hcomp.stronglyMeasurable

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Adaptedness is preserved by pull-back along a standard extension. -/
private lemma adapted_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) :
    Adapted 𝓖 (fun t ω' ↦ A t (π ω')) := by
  intro t
  exact (hA t).comp (Measurable.of_comap_le (e.isStandardExtension.le t))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- An increasing process pulls back along a standard extension as an increasing process. -/
private lemma isIncreasingProcess_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    IsIncreasingProcess 𝓖 (fun t ω' ↦ A t (π ω')) where
  adapted := adapted_comp e hA.adapted
  zero := fun ω' ↦ hA.zero (π ω')
  mono := fun ω' ↦ hA.mono (π ω')
  isRightContinuous := fun ω' ↦ hA.isRightContinuous (π ω')

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Local integrability of the limit is preserved by pull-back along a standard extension. -/
private lemma hasLocallyIntegrableLimit_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {B : ℝ≥0 → Ω → ℝ} (hBpred : IsStronglyPredictable 𝓕 B)
    (hBmono : ∀ ω, Monotone fun t ↦ B t ω)
    (hint : HasLocallyIntegrableLimit 𝓕 P B) :
    HasLocallyIntegrableLimit 𝓖 P' (fun t ω' ↦ B t (π ω')) := by
  obtain ⟨τ, hτ, hint⟩ := hint
  let σ : ℕ → Ω' → WithTop ℝ≥0 := fun n ω' ↦ τ n (π ω')
  have hσ : IsLocalizingSequence 𝓖 σ P' :=
    { isStoppingTime := fun n ↦
        Kallenberg.Internal.BrownianCalculus.isStoppingTime_comp_of_isStandardExtensionBy e (hτ.isStoppingTime n)
      tendsto_top := e.measurePreserving.quasiMeasurePreserving.ae hτ.tendsto_top
      mono := e.measurePreserving.quasiMeasurePreserving.ae hτ.mono }
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  have hBσ : StronglyAdapted 𝓕 (stoppedProcess B (τ n)) :=
    hBpred.isStronglyProgressive.stronglyAdapted_stoppedProcess (hτ.isStoppingTime n)
  have hterm_meas : Measurable (terminalValue (stoppedProcess B (τ n))) := by
    have hEq : terminalValue (stoppedProcess B (τ n)) =
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (stoppedProcess B (τ n) (k : ℝ≥0) ω) := by
      funext ω
      exact Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast
        (fun ω ↦ Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (hBmono ω)) ω
    rw [hEq]
    exact Measurable.iSup fun k ↦
      (((hBσ (k : ℝ≥0)).mono (𝓕.le (k : ℝ≥0))).measurable).ennreal_ofReal
  have hlin : ∫⁻ ω', terminalValue
        (stoppedProcess (fun t ω' ↦ B t (π ω')) (fun ω' ↦ τ n (π ω'))) ω' ∂P'
      = ∫⁻ ω, terminalValue (stoppedProcess B (τ n)) ω ∂P := by
    change ∫⁻ ω', (terminalValue (stoppedProcess B (τ n)) ∘ π) ω' ∂P' = _
    calc
      ∫⁻ ω', (terminalValue (stoppedProcess B (τ n)) ∘ π) ω' ∂P'
          = ∫⁻ ω, terminalValue (stoppedProcess B (τ n)) ω ∂P'.map π :=
            lintegral_comp hterm_meas e.measurePreserving.measurable
      _ = ∫⁻ ω, terminalValue (stoppedProcess B (τ n)) ω ∂P := by
            rw [e.measurePreserving.map_eq]
  change ∫⁻ ω', terminalValue
      (stoppedProcess (fun t ω' ↦ B t (π ω')) (fun ω' ↦ τ n (π ω'))) ω' ∂P' < ∞
  rw [hlin]
  exact hint n

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A compensator process pulls back along a standard extension. -/
private lemma isCompensator_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X A : ℝ≥0 → Ω → ℝ} (h : IsCompensator 𝓕 P X A) :
    IsCompensator 𝓖 P' (fun t ω' ↦ X t (π ω')) (fun t ω' ↦ A t (π ω')) :=
  { isIncreasingProcess := isIncreasingProcess_comp e h.isIncreasingProcess
    hasLocallyIntegrableLimit := hasLocallyIntegrableLimit_comp e h.isPredictable
      h.isIncreasingProcess.mono h.hasLocallyIntegrableLimit
    isPredictable := isStronglyPredictable_comp e h.isPredictable
    isLocalMartingale :=
      Kallenberg.Internal.BrownianCalculus.isLocalMartingale_comp_of_isStandardExtensionBy e h.isLocalMartingale
    isRightContinuous := e.measurePreserving.quasiMeasurePreserving.ae h.isRightContinuous }

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A semimartingale decomposition pulls back along a standard extension. -/
private lemma isSemimartingaleDecomposition_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X M A : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleDecomposition 𝓕 P X M A) :
    IsSemimartingaleDecomposition 𝓖 P' (fun t ω' ↦ X t (π ω')) (fun t ω' ↦ M t (π ω'))
      (fun t ω' ↦ A t (π ω')) := by
  have hqp := e.measurePreserving.quasiMeasurePreserving
  refine
    { adapted := adapted_comp e h.adapted
      isLocalMartingale :=
        Kallenberg.Internal.BrownianCalculus.isLocalMartingale_comp_of_isStandardExtensionBy e h.isLocalMartingale
      isCadlag_martingale := hqp.ae h.isCadlag_martingale
      adapted_variation := adapted_comp e h.adapted_variation
      isCadlag_variation := hqp.ae h.isCadlag_variation
      zero_variation := hqp.ae h.zero_variation
      hasLocallyFiniteVariation := hqp.ae h.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards [hqp.ae h.indistinguishable] with ω' hω' t
        exact hω' t }

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A semimartingale pulls back along a standard extension. -/
private lemma isSemimartingale_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    IsSemimartingale 𝓖 P' (fun t ω' ↦ X t (π ω')) := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨fun t ω' ↦ M t (π ω'), fun t ω' ↦ A t (π ω'),
    isSemimartingaleDecomposition_comp e hdec⟩

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A purely discontinuous semimartingale pulls back along a standard extension. -/
private lemma isPurelyDiscontinuousSemimartingale_comp (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsPurelyDiscontinuousSemimartingale 𝓖 P' (fun t ω' ↦ X t (π ω')) := by
  obtain ⟨M, A, hdec, N, hN, hlim⟩ := hX
  have hqp := e.measurePreserving.quasiMeasurePreserving
  refine ⟨fun t ω' ↦ M t (π ω'), fun t ω' ↦ A t (π ω'),
    isSemimartingaleDecomposition_comp e hdec, fun n t ω' ↦ N n t (π ω'), ?_, ?_⟩
  · intro n
    refine ⟨Kallenberg.Internal.BrownianCalculus.isLocalMartingale_comp_of_isStandardExtensionBy e (hN n).1,
      hqp.ae (hN n).2.1, hqp.ae (hN n).2.2⟩
  · intro t ht
    have hmeas (n : ℕ) : AEMeasurable
        (fun ω ↦ runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2) P := by
      have hrun : AEMeasurable (fun ω ↦ runningSup (fun s ω ↦ M s ω - N n s ω) t ω) P := by
        refine Kallenberg.Internal.StochasticCalculus.aemeasurable_runningSup _ (fun s ↦ ?_) ?_ t
        · exact (((hdec.isLocalMartingale.stronglyAdapted s).sub
              ((hN n).1.stronglyAdapted s)).mono (𝓕.le s)).measurable.aemeasurable
        · filter_upwards [hdec.isCadlag_martingale, (hN n).2.1] with ω h1 h2
          exact (h1.fun_sub h2).isRightContinuous
      exact hrun.pow_const 2
    have hlin (n : ℕ) : ∫⁻ ω',
        runningSup (fun s ω' ↦ (fun t ω' ↦ M t (π ω')) s ω' -
          (fun t ω' ↦ N n t (π ω')) s ω') t ω' ^ 2 ∂P'
        = ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P := by
      have hcomp : (fun ω' ↦ runningSup (fun s ω' ↦ (fun t ω' ↦ M t (π ω')) s ω' -
          (fun t ω' ↦ N n t (π ω')) s ω') t ω' ^ 2)
          = (fun ω ↦ runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2) ∘ π := rfl
      rw [hcomp]
      calc
        ∫⁻ ω', ((fun ω ↦ runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2) ∘ π) ω' ∂P'
            = ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P'.map π :=
              lintegral_comp' (by rw [e.measurePreserving.map_eq]; exact hmeas n)
                e.measurePreserving.measurable.aemeasurable
        _ = ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P := by
              rw [e.measurePreserving.map_eq]
    simpa only [hlin] using hlim t ht

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Local integrable variation is preserved by pull-back along a standard extension. -/
private lemma hasLocallyIntegrableVariation_comp (hf : 𝓕.IsCompleteFor P)
    (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {A : ℝ≥0 → Ω → ℝ} (hAad : Adapted 𝓕 A)
    (hAcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hA : HasLocallyIntegrableVariation 𝓕 P A) :
    HasLocallyIntegrableVariation 𝓖 P' (fun t ω' ↦ A t (π ω')) := by
  have hqp := e.measurePreserving.quasiMeasurePreserving
  refine ⟨hqp.ae hA.hasLocallyFiniteVariation, ?_⟩
  obtain ⟨τ, hτ, hint⟩ := hA.exists_localizing
  let σ : ℕ → Ω' → WithTop ℝ≥0 := fun n ω' ↦ τ n (π ω')
  have hσ : IsLocalizingSequence 𝓖 σ P' :=
    { isStoppingTime := fun n ↦
        Kallenberg.Internal.BrownianCalculus.isStoppingTime_comp_of_isStandardExtensionBy e (hτ.isStoppingTime n)
      tendsto_top := hqp.ae hτ.tendsto_top
      mono := hqp.ae hτ.mono }
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  have hmeas := aemeasurable_eVariationOn_stoppedProcess_of_adapted hf hAad hAcad
    (hτ.isStoppingTime n)
  have heq : (fun ω' ↦ eVariationOn
        (fun t ↦ stoppedProcess (fun t ω' ↦ A t (π ω')) (σ n) t ω') Set.univ)
      = (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ) ∘ π := rfl
  rw [heq]
  calc
    ∫⁻ ω', ((fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ) ∘ π) ω' ∂P'
        = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P'.map π :=
          lintegral_comp' (by rw [e.measurePreserving.map_eq]; exact hmeas)
            e.measurePreserving.measurable.aemeasurable
    _ = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P := by
          rw [e.measurePreserving.map_eq]
    _ < ∞ := hint n

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A special semimartingale decomposition pulls back along a standard extension. -/
private lemma isSpecialSemimartingaleDecomposition_comp (hf : 𝓕.IsCompleteFor P)
    (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X M A : ℝ≥0 → Ω → ℝ} (h : IsSpecialSemimartingaleDecomposition 𝓕 P X M A) :
    IsSpecialSemimartingaleDecomposition 𝓖 P' (fun t ω' ↦ X t (π ω'))
      (fun t ω' ↦ M t (π ω')) (fun t ω' ↦ A t (π ω')) := by
  have hbase := isSemimartingaleDecomposition_comp e h.toIsSemimartingaleDecomposition
  have hpred : IsPredictableProcess 𝓖 P' (fun t ω' ↦ A t (π ω')) := by
    obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
    exact ⟨fun t ω' ↦ V t (π ω'), isStronglyPredictable_comp e hV,
      e.measurePreserving.quasiMeasurePreserving.ae hAV⟩
  have hvar : HasLocallyIntegrableVariation 𝓖 P' (fun t ω' ↦ A t (π ω')) :=
    hasLocallyIntegrableVariation_comp hf e h.adapted_variation
      (h.isCadlag_variation.mono fun _ hω ↦ hω.isRightContinuous)
      h.hasLocallyIntegrableVariation
  exact
    { adapted := hbase.adapted
      isLocalMartingale := hbase.isLocalMartingale
      isCadlag_martingale := hbase.isCadlag_martingale
      adapted_variation := hbase.adapted_variation
      isCadlag_variation := hbase.isCadlag_variation
      zero_variation := hbase.zero_variation
      hasLocallyFiniteVariation := hbase.hasLocallyFiniteVariation
      indistinguishable := hbase.indistinguishable
      isPredictableProcess := hpred
      hasLocallyIntegrableVariation := hvar }

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- A continuous martingale part stays a continuous martingale part after pull-back along a standard
extension. -/
private lemma isContinuousMartingalePart_comp
    (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    {X Y : ℝ≥0 → Ω → ℝ} (h : IsContinuousMartingalePart 𝓕 P X Y) :
    IsContinuousMartingalePart 𝓖 P' (fun t ω' ↦ X t (π ω')) (fun t ω' ↦ Y t (π ω')) := by
  refine
    { isSemimartingale := isSemimartingale_comp e h.isSemimartingale
      isContinuousLocalMartingale := ?_
      zero := e.measurePreserving.quasiMeasurePreserving.ae h.zero
      isPurelyDiscontinuous := ?_ }
  · exact
      { toIsLocalMartingale :=
          Kallenberg.Internal.BrownianCalculus.isLocalMartingale_comp_of_isStandardExtensionBy e
            h.isContinuousLocalMartingale.toIsLocalMartingale
        continuous := e.measurePreserving.quasiMeasurePreserving.ae h.isContinuousLocalMartingale.continuous }
  · exact isPurelyDiscontinuousSemimartingale_comp e h.isPurelyDiscontinuous

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Pulling back a measure along a standard extension preserves the compensator-measure relation. -/
theorem marks {S : Type*} [MeasurableSpace S] [Bornology S]
    {ξ η : Ω → Measure (ℝ≥0 × S)}
    (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π) (hc : IsCompensatorMeasure 𝓕 P ξ η) :
    IsCompensatorMeasure 𝓖 P' (ξ ∘ π) (η ∘ π) := by
  have hπ := e.measurePreserving.measurable
  refine
    { source := ?_
      isMarkedRandomMeasure := ?_
      isCompensator := ?_ }
  · exact
      { measurable := hc.source.measurable.comp hπ
        measure_zero := fun ω' ↦ hc.source.measure_zero (π ω')
        isBoundedlyFinite := fun ω' ↦ hc.source.isBoundedlyFinite (π ω') }
  · exact
      { measurable := hc.isMarkedRandomMeasure.measurable.comp hπ
        measure_zero := fun ω' ↦ hc.isMarkedRandomMeasure.measure_zero (π ω')
        isBoundedlyFinite := fun ω' ↦ hc.isMarkedRandomMeasure.isBoundedlyFinite (π ω') }
  · intro B hB hBdd
    exact isCompensator_comp e (hc.isCompensator B hB hBdd)

section Characteristics

variable {d : ℕ}
variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
variable {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
variable {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
variable {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P'] in
/-- Pulling back local characteristics along a standard extension gives the local characteristics of
the pulled-back process. -/
theorem triple (hf : 𝓕.IsCompleteFor P) (e : IsStandardExtensionBy 𝓕 P 𝓖 P' π)
    (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    IsLocalCharacteristics 𝓖 P' (fun t ↦ X t ∘ π) (ν ∘ π) (fun t ↦ C t ∘ π) (fun t ↦ A t ∘ π) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ξ, hξjump, hξcomp⟩ := hx.exists_isCompensatorMeasure
    refine ⟨fun ω' ↦ ξ (π ω'), ?_, ?_⟩
    · filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae hξjump] with ω' hω'
      rw [hω']
      rfl
    · exact marks e hξcomp
  · obtain ⟨M, hM, hCov⟩ := hx.exists_isContinuousMartingalePart
    refine ⟨fun t ω' ↦ M t (π ω'), ?_, ?_⟩
    · intro i
      exact isContinuousMartingalePart_comp e (hM i)
    · intro i j
      exact Kallenberg.Internal.BrownianCalculus.isCovariation_comp_of_isStandardExtensionBy e (hCov i j)
  · intro i
    obtain ⟨N, hdec⟩ := hx.exists_isSpecialSemimartingaleDecomposition i
    exact ⟨fun t ω' ↦ N t (π ω'), isSpecialSemimartingaleDecomposition_comp hf e hdec⟩

end Characteristics

end Kallenberg.Internal.Semimartingales.Pullback
