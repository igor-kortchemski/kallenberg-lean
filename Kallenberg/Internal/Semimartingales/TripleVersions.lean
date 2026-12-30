/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.CanonicalTriple
import Kallenberg.LevyProcesses.DefinitionChecks
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Compensator.PredictableCriteria
import Kallenberg.Internal.Discounted.PointCompensator
import Kallenberg.Semimartingales.MartingaleParts
import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.StochasticCalculus.CovariationChecks
-- `import all` for the private `isLocalMartingale_zero`
import all Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator

/-! # Auxiliary results: Unit step and invariance under changes of version

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.LevyProcesses

namespace TripleVersions

private lemma isIncreasingProcess_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} :
    IsIncreasingProcess 𝓕 (fun _ _ ↦ (0 : ℝ)) where
  adapted := fun _ ↦ measurable_const
  zero := fun _ ↦ rfl
  mono := fun _ _ _ _ ↦ le_rfl
  isRightContinuous := fun _ _ ↦ continuousWithinAt_const

private lemma isStronglyPredictable_timeProcess_one {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) :
    IsStronglyPredictable 𝓕 (timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0))) := by
  have hτ : IsStoppingTime 𝓕 (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 (1 : ℝ≥0)
  have hpred : IsPredictableTime 𝓕 P (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) :=
    Kallenberg.isPredictableTime_const 𝓕 P (1 : WithTop ℝ≥0)
  exact ((Kallenberg.isPredictableTime_tfae h𝓕 hτ).out 1 2).mp hpred

private lemma isIncreasingProcess_timeProcess_one {Ω : Type u} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} :
    IsIncreasingProcess 𝓕 (timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0))) := by
  have h := (Kallenberg.isIncreasingProcess_indicator (𝓕 := 𝓕)
    (τ := fun _ : Ω ↦ (1 : WithTop ℝ≥0)) (isStoppingTime_const 𝓕 (1 : ℝ≥0))
    (fun _ ↦ one_pos)).1
  exact h

private lemma timeProcess_one_apply {Ω : Type u} (t : ℝ≥0) (ω : Ω) :
    timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) t ω =
      if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0 := by
  have hcond : ((1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) ↔ (1 : ℝ≥0) ≤ t := WithTop.coe_le_coe
  simp only [timeProcess, Set.indicator, Set.mem_ofPred_eq, hcond]

private def unitStepVector : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]

private lemma unitStepVector_ne_zero : unitStepVector ≠ 0 := by
  intro h
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
  simp [unitStepVector] at h0

private def unitJumpVector : JumpVector (EuclideanSpace ℝ (Fin 1)) :=
  ⟨unitStepVector, unitStepVector_ne_zero⟩

private def unitJump : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) :=
  ((1 : ℝ≥0), unitJumpVector)

private lemma norm_unitStepVector : ‖unitStepVector‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [unitStepVector]

private lemma monotone_scalarUnitStep :
    Monotone (fun t : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t) := by
  intro s t hst
  by_cases hs : (1 : ℝ≥0) ≤ s
  · have ht : (1 : ℝ≥0) ≤ t := hs.trans hst
    simp [Set.indicator, hs, ht]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [Set.indicator, hs, ht]

private lemma isCadlag_scalarUnitStep :
    IsCadlag (fun t : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t) := by
  constructor
  · intro t
    by_cases h : (1 : ℝ≥0) ≤ t
    · have heq : (fun s : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) s) =ᶠ[𝓝[>] t]
          (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [Set.indicator, h.trans hs.le]
      unfold ContinuousWithinAt
      simpa [Set.indicator, h] using tendsto_const_nhds.congr' heq.symm
    · have hlt : t < 1 := lt_of_not_ge h
      have heq : (fun s : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) s) =ᶠ[𝓝[>] t]
          (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        simp [Set.indicator, not_le.mpr hs.2]
      unfold ContinuousWithinAt
      simpa [Set.indicator, h] using tendsto_const_nhds.congr' heq.symm
  · intro t
    by_cases h : t ≤ 1
    · have heq : (fun s : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) s) =ᶠ[𝓝[<] t]
          (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs1 : ¬ (1 : ℝ≥0) ≤ s := not_le.mpr (lt_of_lt_of_le hs h)
        simp [Set.indicator, hs1]
      exact ⟨0, tendsto_const_nhds.congr' heq.symm⟩
    · have hlt : 1 < t := lt_of_not_ge h
      have heq : (fun s : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) s) =ᶠ[𝓝[<] t]
          (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        simp [Set.indicator, hs.1.le]
      exact ⟨1, tendsto_const_nhds.congr' heq.symm⟩

private lemma hasLocallyFiniteVariation_of_eq_indicator {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {A : ℝ≥0 → Ω → ℝ}
    (h : ∀ t ω, A t ω = (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t) :
    HasLocallyFiniteVariation P A := by
  filter_upwards with ω
  have hmono : Monotone (fun t ↦ A t ω) := by
    intro s t hst
    change A s ω ≤ A t ω
    rw [h s ω, h t ω]
    exact monotone_scalarUnitStep hst
  exact (hmono.monotoneOn Set.univ).locallyBoundedVariationOn

private lemma isCadlag_of_eq_indicator {Ω : Type u} {A : ℝ≥0 → Ω → ℝ}
    (h : ∀ t ω, A t ω = (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t) (ω : Ω) :
    IsCadlag (fun t ↦ A t ω) := by
  have hfun : (fun t ↦ A t ω) =
      fun t : ℝ≥0 ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t :=
    funext fun t ↦ h t ω
  rw [hfun]
  exact isCadlag_scalarUnitStep

private lemma monotone_of_eq_indicator {Ω : Type u} {A : ℝ≥0 → Ω → ℝ}
    (h : ∀ t ω, A t ω = (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t) (ω : Ω) :
    Monotone (fun t ↦ A t ω) := by
  intro s t hst
  change A s ω ≤ A t ω
  rw [h s ω, h t ω]
  exact monotone_scalarUnitStep hst

private lemma coordinate_scalarUnitStep {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) (t : ℝ≥0) (ω : Ω) :
    X t ω i = (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [hX]
  fin_cases i
  simp

private lemma x_eq_unitStepPath {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) :
    X = fun t _ ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ unitStepVector) t := by
  rw [hX]
  funext t ω
  by_cases h : (1 : ℝ≥0) ≤ t
  · simp [unitStepVector, Set.indicator, h]
  · simp [Set.indicator, h]

private lemma jumpMeasure_unitStep {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) (ω : Ω) :
    jumpMeasure X ω = Measure.dirac unitJump := by
  rw [x_eq_unitStepPath hX]
  exact Kallenberg.jumpPointMeasure_indicator (s := (1 : ℝ≥0)) one_pos unitStepVector_ne_zero

private lemma largeJumpSum_unitStep {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (t : ℝ≥0) (ω : Ω) :
    largeJumpSum X t ω = 0 := by
  unfold largeJumpSum
  rw [jumpMeasure_unitStep hX ω]
  classical
  rw [setIntegral_dirac]
  have hnorm : ‖unitJumpVector.val‖ = 1 := by
    simpa [unitJumpVector, JumpVector.val] using norm_unitStepVector
  have hnot : unitJump ∉ largeJumps (EuclideanSpace ℝ (Fin 1)) t := by
    simp [largeJumps, unitJump, hnorm]
  simp [hnot]

private lemma markProcess_unitStep {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (B : Set (JumpVector (EuclideanSpace ℝ (Fin 1)))) (hB : MeasurableSet B)
    (t : ℝ≥0) (ω : Ω) :
    markProcess (jumpMeasure X) B t ω =
      if unitJumpVector ∈ B then
        timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) t ω
      else 0 := by
  unfold markProcess
  rw [jumpMeasure_unitStep hX ω]
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ≥0) t ×ˢ B) := measurableSet_Ioc.prod hB
  rw [Measure.dirac_apply' _ hmeas]
  by_cases hmem : unitJump ∈ Set.Ioc 0 t ×ˢ B
  · rw [Set.indicator_of_mem hmem]
    simp only [Set.mem_prod, Set.mem_Ioc] at hmem
    have hle : (1 : ℝ≥0) ≤ t := hmem.1.2
    have hBmem : unitJumpVector ∈ B := hmem.2
    rw [timeProcess_one_apply, ite_eq_left hBmem, ite_eq_left hle]
    norm_num
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_prod, Set.mem_Ioc] at hmem
    by_cases hBmem : unitJumpVector ∈ B
    · have hnotle : ¬ (1 : ℝ≥0) ≤ t := by
        intro hle
        exact hmem ⟨⟨zero_lt_one, hle⟩, hBmem⟩
      rw [timeProcess_one_apply, ite_eq_left hBmem, ite_eq_right hnotle]
      norm_num
    · simp [hBmem]

private lemma isMarkedRandomMeasure_jumpMeasure_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) :
    IsMarkedRandomMeasure (jumpMeasure X) where
  measurable := by
    rw [show jumpMeasure X = fun _ ↦ Measure.dirac unitJump from funext (jumpMeasure_unitStep hX)]
    exact measurable_const
  measure_zero := by
    intro ω
    rw [jumpMeasure_unitStep hX ω]
    have hmeas : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin 1))))) :=
      (measurableSet_singleton 0).prod MeasurableSet.univ
    rw [Measure.dirac_apply' _ hmeas]
    simp [unitJump, unitJumpVector]
  isBoundedlyFinite := by
    intro ω
    rw [jumpMeasure_unitStep hX ω]
    infer_instance

private lemma isCompensator_markProcess_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (B : Set (JumpVector (EuclideanSpace ℝ (Fin 1)))) (hB : MeasurableSet B) :
    IsCompensator 𝓕 P (markProcess (jumpMeasure X) B) (markProcess (jumpMeasure X) B) := by
  have hbound : ∀ t ω, markProcess (jumpMeasure X) B t ω ≤ 1 := by
    intro t ω
    rw [markProcess_unitStep hX B hB t ω]
    by_cases hBv : unitJumpVector ∈ B
    · rw [ite_eq_left hBv, timeProcess_one_apply]
      split_ifs <;> norm_num
    · simp [hBv]
  have hInt : HasIntegrableLimit P (markProcess (jumpMeasure X) B) :=
    Kallenberg.Internal.Discounted.hasIntegrableLimit_of_le_one hbound
  have hLocInt : HasLocallyIntegrableLimit 𝓕 P (markProcess (jumpMeasure X) B) := by
    refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    rwa [stoppedProcess_const_top]
  by_cases hBv : unitJumpVector ∈ B
  · have hEq : markProcess (jumpMeasure X) B =
        timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) := by
      funext t ω
      rw [markProcess_unitStep hX B hB t ω]
      simp [hBv]
    have hInc : IsIncreasingProcess 𝓕 (markProcess (jumpMeasure X) B) := by
      rw [hEq]
      exact isIncreasingProcess_timeProcess_one
    have hPred : IsStronglyPredictable 𝓕 (markProcess (jumpMeasure X) B) := by
      rw [hEq]
      exact isStronglyPredictable_timeProcess_one h𝓕
    refine ⟨hInc, hLocInt, hPred, ?_, Eventually.of_forall hInc.isRightContinuous⟩
    have hDiff : (fun t ω ↦ markProcess (jumpMeasure X) B t ω - markProcess (jumpMeasure X) B t ω) =
        fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simp
    rw [hDiff]
    exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_zero
  · have hEq : markProcess (jumpMeasure X) B = fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      rw [markProcess_unitStep hX B hB t ω]
      simp [hBv]
    have hInc : IsIncreasingProcess 𝓕 (markProcess (jumpMeasure X) B) := by
      rw [hEq]
      exact isIncreasingProcess_zero
    have hPred : IsStronglyPredictable 𝓕 (markProcess (jumpMeasure X) B) := by
      rw [hEq]
      change StronglyMeasurable[𝓕.predictable] (fun _ : ℝ≥0 × Ω ↦ (0 : ℝ))
      exact stronglyMeasurable_const
    refine ⟨hInc, hLocInt, hPred, ?_, Eventually.of_forall hInc.isRightContinuous⟩
    have hDiff : (fun t ω ↦ markProcess (jumpMeasure X) B t ω - markProcess (jumpMeasure X) B t ω) =
        fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simp
    rw [hDiff]
    exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_zero

private lemma isCompensatorMeasure_jumpMeasure_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) :
    IsCompensatorMeasure 𝓕 P (jumpMeasure X) (jumpMeasure X) where
  source := isMarkedRandomMeasure_jumpMeasure_unitStep hX
  isMarkedRandomMeasure := isMarkedRandomMeasure_jumpMeasure_unitStep hX
  isCompensator := fun B hB _ ↦ isCompensator_markProcess_unitStep h𝓕 hX B hB

private lemma adapted_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    Adapted 𝓕 (fun t ω ↦ X t ω i) := fun t ↦ by
  have hcoord := coordinate_scalarUnitStep hX i
  have hfun : (fun ω ↦ X t ω i) = fun _ : Ω ↦ (Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t :=
    funext fun ω ↦ hcoord t ω
  change Measurable[𝓕 t] (fun ω ↦ X t ω i)
  rw [hfun]
  exact measurable_const

private lemma isPurelyDiscontinuous_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω i) := by
  have hcoord := coordinate_scalarUnitStep hX i
  exact isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation
    (adapted_coordinate_unitStep hX i)
    (Eventually.of_forall fun ω ↦ isCadlag_of_eq_indicator hcoord ω)
    (hasLocallyFiniteVariation_of_eq_indicator hcoord)

private lemma hasLocallyIntegrableVariation_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    HasLocallyIntegrableVariation 𝓕 P (fun t ω ↦ X t ω i) := by
  have hcoord := coordinate_scalarUnitStep hX i
  have hvar_le : ∀ ω, eVariationOn (fun t ↦ X t ω i) Set.univ ≤ ENNReal.ofReal 2 := by
    intro ω
    have hmono : MonotoneOn (fun t ↦ X t ω i) Set.univ :=
      (monotone_of_eq_indicator hcoord ω).monotoneOn Set.univ
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup_le fun p => ?_
    refine iSup_le fun hp => ?_
    rcases p with ⟨a, b⟩
    have ha : 0 ≤ X a ω i := by
      rw [hcoord a ω, Set.indicator]
      split_ifs <;> norm_num
    have hb : X b ω i ≤ 1 := by
      rw [hcoord b ω, Set.indicator]
      split_ifs <;> norm_num
    calc eVariationOn (fun t ↦ X t ω i) (Set.univ ∩ Set.Icc a b)
        = ENNReal.ofReal (X b ω i - X a ω i) :=
          hmono.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ∫⁻ ω, eVariationOn (fun t ↦ X t ω i) Set.univ ∂P < ∞ := by
    calc ∫⁻ ω, eVariationOn (fun t ↦ X t ω i) Set.univ ∂P
        ≤ ∫⁻ _, (ENNReal.ofReal 2 : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ hvar_le ω
      _ = ENNReal.ofReal 2 := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hasLocallyFiniteVariation_of_eq_indicator hcoord, ?_⟩
  refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  rwa [stoppedProcess_const_top]

private lemma isPredictableProcess_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    IsPredictableProcess 𝓕 P (fun t ω ↦ X t ω i) := by
  have hcoord := coordinate_scalarUnitStep hX i
  have hEq : (fun t ω ↦ X t ω i) = timeProcess (fun _ : Ω ↦ (1 : WithTop ℝ≥0)) := by
    funext t ω
    rw [hcoord t ω, timeProcess_one_apply, Set.indicator]
    by_cases h : (1 : ℝ≥0) ≤ t <;> simp [h]
  refine ⟨fun t ω ↦ X t ω i, ?_, Indistinguishable.refl P _⟩
  rw [hEq]
  exact isStronglyPredictable_timeProcess_one h𝓕

private lemma isSemimartingaleDecomposition_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (fun _ _ ↦ (0 : ℝ))
      (fun t ω ↦ X t ω i) := by
  have hcoord := coordinate_scalarUnitStep hX i
  exact
    { adapted := adapted_coordinate_unitStep hX i
      isLocalMartingale := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_zero
      isCadlag_martingale := Eventually.of_forall fun _ ↦ IsCadlag.const
      adapted_variation := adapted_coordinate_unitStep hX i
      isCadlag_variation := Eventually.of_forall fun ω ↦ isCadlag_of_eq_indicator hcoord ω
      zero_variation := Eventually.of_forall fun ω ↦ by
        simp [hcoord 0 ω, Set.indicator]
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_of_eq_indicator hcoord
      indistinguishable := Eventually.of_forall fun ω t ↦ by simp }

private lemma isSemimartingale_coordinate_unitStep {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t])
    (i : Fin 1) :
    IsSemimartingale 𝓕 P (fun t ω ↦ X t ω i) :=
  ⟨fun _ _ ↦ (0 : ℝ), fun t ω ↦ X t ω i,
    isSemimartingaleDecomposition_coordinate_unitStep hX i⟩

private lemma isLocalCharacteristics_unitStep {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) :
    IsLocalCharacteristics 𝓕 P X (jumpMeasure X) (fun _ _ _ _ ↦ 0) X := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨jumpMeasure X, Eventually.of_forall fun _ ↦ rfl, ?_⟩
    exact isCompensatorMeasure_jumpMeasure_unitStep h𝓕 hX
  · refine ⟨fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)), ?_, ?_⟩
    · intro i
      have hcoord := coordinate_scalarUnitStep hX i
      have h0 : ∀ ω, X 0 ω i = 0 := by
        intro ω
        rw [hcoord 0 ω]
        simp [Set.indicator]
      refine
        { isSemimartingale := isSemimartingale_coordinate_unitStep hX i
          isContinuousLocalMartingale := Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_zero
          zero := Eventually.of_forall fun _ ↦ rfl
          isPurelyDiscontinuous := ?_ }
      simpa [h0] using isPurelyDiscontinuous_coordinate_unitStep hX i
    · intro i j
      simpa using (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.1
  · intro i
    have hDec0 : IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (fun _ _ ↦ (0 : ℝ))
        (fun t ω ↦ X t ω i) :=
      isSemimartingaleDecomposition_coordinate_unitStep (P := P) (𝓕 := 𝓕) hX i
    have hcoord := coordinate_scalarUnitStep hX i
    have h0 : ∀ ω, X 0 ω i = 0 := by
      intro ω
      rw [hcoord 0 ω]
      simp [Set.indicator]
    have hlarge : ∀ t ω, largeJumpSum X t ω i = 0 := by
      intro t ω
      have hL := largeJumpSum_unitStep hX t ω
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w i) hL
    have hind : Indistinguishable P (fun t ω ↦ X t ω i)
        (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) := by
      filter_upwards with ω t
      simp [h0 ω, hlarge t ω]
    have hDec := IsSemimartingaleDecomposition.congr h𝓕 hDec0 hind
    refine ⟨fun _ _ ↦ (0 : ℝ), { hDec with
      isPredictableProcess := isPredictableProcess_coordinate_unitStep h𝓕 hX i
      hasLocallyIntegrableVariation := hasLocallyIntegrableVariation_coordinate_unitStep hX i }⟩

private lemma canonical_ae_eq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P)
    {ν ν' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C C' : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A A' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hX' : IsLocalCharacteristics 𝓕 P X ν' C' A') :
    ∀ᵐ ω ∂P, ν ω = ν' ω ∧ ∀ t, C t ω = C' t ω ∧ A t ω = A' t ω := by
  have hVec : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := by
    intro i
    obtain ⟨M, hM, -⟩ := hX.exists_isContinuousMartingalePart
    exact (hM i).isSemimartingale
  obtain ⟨ν0, C0, A0, -, hUniq⟩ := CanonicalTriple.canonical h𝓕 hVec
  have h1 := hUniq ν C A hX
  have h2 := hUniq ν' C' A' hX'
  filter_upwards [h1, h2] with ω hω1 hω2
  refine ⟨?_, fun t => ⟨?_, ?_⟩⟩
  · exact hω1.1.trans hω2.1.symm
  · exact (hω1.2 t).1.trans (hω2.2 t).1.symm
  · exact (hω1.2 t).2.trans (hω2.2 t).2.symm

private lemma characteristicTriple_ae_eq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ}
    {ν ν' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C C' : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A A' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : ∀ᵐ ω ∂P, ν ω = ν' ω ∧ ∀ t, C t ω = C' t ω ∧ A t ω = A' t ω) :
    characteristicTriple ν C A =ᵐ[P] characteristicTriple ν' C' A' := by
  filter_upwards [h] with ω hω
  exact Prod.ext hω.1 (Prod.ext (funext fun t => (hω.2 t).1) (funext fun t => (hω.2 t).2))

private lemma not_continuous_unitStep {Ω : Type u} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) (ω : Ω) :
    ¬ Continuous fun t ↦ X t ω := by
  intro hcont
  have hx1 : X 1 ω = unitStepVector := by
    rw [x_eq_unitStepPath hX]
    simp [Set.indicator]
  have hleft : Tendsto (fun t : ℝ≥0 ↦ X t ω) (𝓝[<] (1 : ℝ≥0))
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    have heq : (fun t : ℝ≥0 ↦ X t ω) =ᶠ[𝓝[<] (1 : ℝ≥0)]
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [x_eq_unitStepPath hX]
      have hlt : ¬ (1 : ℝ≥0) ≤ t := not_le.mpr ht
      simp [Set.indicator, hlt]
    exact tendsto_const_nhds.congr' heq.symm
  have hright : Tendsto (fun t : ℝ≥0 ↦ X t ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (X 1 ω)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hzero : (0 : EuclideanSpace ℝ (Fin 1)) = X 1 ω := tendsto_nhds_unique hleft hright
  rw [hx1] at hzero
  exact unitStepVector_ne_zero hzero.symm

/-- The characteristic triple of local characteristics is measurable. -/
theorem measurable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    Measurable (characteristicTriple ν C A) := by
  have hν : Measurable ν := by
    obtain ⟨ξ, -, hComp⟩ := hX.exists_isCompensatorMeasure
    exact hComp.isMarkedRandomMeasure.measurable
  obtain ⟨M, hMpart, hMcov⟩ := hX.exists_isContinuousMartingalePart
  have hC : ∀ t i j, Measurable fun ω ↦ C t ω i j := by
    intro t i j
    have hMi : Measurable fun ω ↦ M t ω i :=
      ((hMpart i).isContinuousLocalMartingale.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
    have hMj : Measurable fun ω ↦ M t ω j :=
      ((hMpart j).isContinuousLocalMartingale.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
    have hLM : Measurable fun ω ↦ M t ω i * M t ω j - C t ω i j :=
      ((hMcov i j).isLocalMartingale.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
    have hEq : (fun ω ↦ C t ω i j) =
        fun ω ↦ M t ω i * M t ω j - (M t ω i * M t ω j - C t ω i j) := by
      funext ω
      ring
    rw [hEq]
    exact (hMi.mul hMj).sub hLM
  have hA : ∀ t, Measurable fun ω ↦ A t ω := by
    intro t
    have hcoord : ∀ i, Measurable fun ω ↦ A t ω i := by
      intro i
      obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
      exact (hN.adapted_variation t).mono (𝓕.le t) le_rfl
    have hEq : (fun ω ↦ A t ω) =
        fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ A t ω i) := by
      funext ω
      simp
    rw [hEq]
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)
  have hCpath : Measurable fun ω ↦ (fun t : ℝ≥0 ↦ C t ω) := by
    apply measurable_pi_iff.mpr
    intro t
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact hC t i j
  have hApath : Measurable fun ω ↦ (fun t : ℝ≥0 ↦ A t ω) :=
    measurable_pi_iff.mpr hA
  have htriple : Measurable fun ω ↦
      (ν ω, (fun t : ℝ≥0 ↦ C t ω, fun t : ℝ≥0 ↦ A t ω)) :=
    hν.prodMk (hCpath.prodMk hApath)
  exact htriple

end TripleVersions

/-- A counterexample for the reading of the definition before Theorem 16.20 of [kallenberg2021] in
which the drift must be continuous. The deterministic step process `X_t = 1 {t ≥ 1}` has local
characteristics given by its jump measure, zero continuous covariance, and drift `X` itself. It has
no version of its local characteristics with an almost surely continuous drift. -/
theorem isLocalCharacteristics_unitStep_and_not_exists_continuous {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : X = fun t _ ↦ !₂[(Set.Ici (1 : ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) t]) :
    IsLocalCharacteristics 𝓕 P X (jumpMeasure X) (fun _ _ _ _ ↦ 0) X ∧
      ¬ ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))))
        (C : ℝ≥0 → Ω → Fin 1 → Fin 1 → ℝ) (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
        IsLocalCharacteristics 𝓕 P X ν C A ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
  have hPos := TripleVersions.isLocalCharacteristics_unitStep h𝓕 hX
  refine ⟨hPos, ?_⟩
  rintro ⟨ν, C, A, hLC, hcont⟩
  have hVec : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := fun i =>
    TripleVersions.isSemimartingale_coordinate_unitStep hX i
  obtain ⟨ν0, C0, A0, -, hUniq⟩ := CanonicalTriple.canonical h𝓕 hVec
  have h1 := hUniq (jumpMeasure X) (fun _ _ _ _ ↦ 0) X hPos
  have h2 := hUniq ν C A hLC
  have hAeq : ∀ᵐ ω ∂P, ∀ t, A t ω = X t ω := by
    filter_upwards [h1, h2] with ω hω1 hω2 t
    exact (hω2.2 t).2.trans (hω1.2 t).2.symm
  have hcontX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [hcont, hAeq] with ω hc heq
    have hfun : (fun t ↦ X t ω) = fun t ↦ A t ω := funext fun t => (heq t).symm
    rw [hfun]
    exact hc
  have hnot : ∀ᵐ ω ∂P, ¬ Continuous fun t ↦ X t ω :=
    Eventually.of_forall fun ω => TripleVersions.not_continuous_unitStep hX ω
  have hbad : ∀ᵐ ω ∂P, False := by
    filter_upwards [hcontX, hnot] with ω hc hn
    exact hn hc
  have h1 : (1 : ℝ≥0∞) = 0 := by
    simpa using (ae_iff.mp hbad)
  exact one_ne_zero h1

/-- Check of `IsTangential`: it does not depend on the version of the local characteristics. -/
theorem IsLocalCharacteristics_isTangential_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsTangential 𝓕 P X Y ↔ IsLocalCharacteristics 𝓕 P Y ν C A := by
  constructor
  · rintro ⟨ν1, C1, A1, hX1, hY1⟩
    have hEq := TripleVersions.canonical_ae_eq h𝓕 hX hX1
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨ξY, hξYeq, hCompY1⟩ := hY1.exists_isCompensatorMeasure
      obtain ⟨_, _, hCompX⟩ := hX.exists_isCompensatorMeasure
      refine ⟨ξY, hξYeq, ?_⟩
      refine ⟨hCompY1.source, hCompX.isMarkedRandomMeasure, fun B hB hBfin => ?_⟩
      have hCompY1B := hCompY1.isCompensator B hB hBfin
      have hCompXB := hCompX.isCompensator B hB hBfin
      have hνind : Indistinguishable P (markProcess ν1 B) (markProcess ν B) := by
        filter_upwards [hEq] with ω hω t
        have hνω : ν1 ω = ν ω := hω.1.symm
        simp [markProcess, hνω]
      have hdiff : Indistinguishable P
          (fun t ω ↦ markProcess ξY B t ω - markProcess ν1 B t ω)
          (fun t ω ↦ markProcess ξY B t ω - markProcess ν B t ω) := by
        filter_upwards [hνind] with ω hω t
        rw [hω t]
      have hLM : IsLocalMartingale 𝓕 P
          (fun t ω ↦ markProcess ξY B t ω - markProcess ν B t ω) :=
        StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕
          hCompY1B.isLocalMartingale hdiff
      exact ⟨hCompXB.isIncreasingProcess, hCompXB.hasLocallyIntegrableLimit,
        hCompXB.isPredictable, hLM, hCompY1B.isRightContinuous⟩
    · obtain ⟨M, hMpart, hMcov⟩ := hY1.exists_isContinuousMartingalePart
      refine ⟨M, hMpart, fun i j => ?_⟩
      have hCind : Indistinguishable P (fun t ω ↦ C1 t ω i j) (fun t ω ↦ C t ω i j) := by
        filter_upwards [hEq] with ω hω t
        have hCij : C t ω i j = C1 t ω i j := by
          simpa using congrArg (fun f : Fin d → Fin d → ℝ => f i j) (hω.2 t).1
        exact hCij.symm
      exact StochasticCalculus.IsCovariation.congr h𝓕 (hMcov i j)
        (Indistinguishable.refl P _) (Indistinguishable.refl P _) hCind
    · intro i
      obtain ⟨N, hN⟩ := hY1.exists_isSpecialSemimartingaleDecomposition i
      obtain ⟨NC, hNC⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
      refine ⟨N, ?_⟩
      have hAind : ∀ᵐ ω ∂P, ∀ t, A t ω i = A1 t ω i := by
        filter_upwards [hEq] with ω hω t
        exact congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i) (hω.2 t).2
      have hdec : IsSemimartingaleDecomposition 𝓕 P
          (fun t ω ↦ Y t ω i - Y 0 ω i - largeJumpSum Y t ω i) N (fun t ω ↦ A t ω i) :=
        { adapted := hN.adapted
          isLocalMartingale := hN.isLocalMartingale
          isCadlag_martingale := hN.isCadlag_martingale
          adapted_variation := hNC.adapted_variation
          isCadlag_variation := hNC.isCadlag_variation
          zero_variation := hNC.zero_variation
          hasLocallyFiniteVariation := hNC.hasLocallyFiniteVariation
          indistinguishable := by
            filter_upwards [hN.indistinguishable, hAind] with ω hω hA t
            rw [hω t, ← hA t] }
      exact { hdec with
        isPredictableProcess := hNC.isPredictableProcess
        hasLocallyIntegrableVariation := hNC.hasLocallyIntegrableVariation }
  · intro hY
    exact ⟨ν, C, A, hX, hY⟩

/-- Check of `IsWeaklyTangential`: it does not depend on the versions of the local characteristics.
In particular, tangential semi-martingales are weakly tangential. -/
theorem IsLocalCharacteristics_isWeaklyTangential_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A) {Ω' : Type v}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous] (h𝓖 : 𝓖.IsCompleteFor P')
    {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    {ν' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C' : ℝ≥0 → Ω' → Fin d → Fin d → ℝ} {A' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsLocalCharacteristics 𝓖 P' Y ν' C' A') :
    IsWeaklyTangential 𝓕 P X 𝓖 P' Y ↔
      IdentDistrib (characteristicTriple ν C A) (characteristicTriple ν' C' A') P P' := by
  constructor
  · rintro ⟨ν1, C1, A1, ν2, C2, A2, hX1, hY2, hId⟩
    have hEqX := TripleVersions.canonical_ae_eq h𝓕 hX hX1
    have hEqY := TripleVersions.canonical_ae_eq h𝓖 hY hY2
    have hTripX := TripleVersions.characteristicTriple_ae_eq hEqX
    have hTripY := TripleVersions.characteristicTriple_ae_eq hEqY
    exact ((IdentDistrib.of_ae_eq hId.aemeasurable_fst hTripX.symm).symm.trans hId).trans
      (IdentDistrib.of_ae_eq hId.aemeasurable_snd hTripY.symm)
  · intro hId
    exact ⟨ν, C, A, ν', C', A', hX, hY, hId⟩

end Kallenberg.Internal.Semimartingales
