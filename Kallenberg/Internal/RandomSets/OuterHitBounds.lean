/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
public import Kallenberg.VagueConvergence.Definitions

import Kallenberg.Internal.RandomSets.HitSubbasis
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Order.BooleanAlgebra.Set

/-! # Auxiliary results: Bounds for outer hitting and avoidance probabilities

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.ConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets.OuterHitBounds

variable {Ω S : Type*} {m : MeasurableSpace Ω} [TopologicalSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → FellCloseds S}

/-- The event that `φ` misses a set `A` is the complement of the preimage of `FellCloseds.hit A`. -/
private lemma miss_eq_compl (A : Set S) :
    {ω | (φ ω : Set S) ∩ A = ∅} = (φ ⁻¹' FellCloseds.hit A)ᶜ := by
  ext ω
  change (φ ω : Set S) ∩ A = ∅ ↔ ¬ ((φ ω : Set S) ∩ A).Nonempty
  exact Set.not_nonempty_iff_eq_empty.symm

/-- For a measurable hitting event, the probability that a random closed set misses `A` is one
minus the hitting mass of `A`, and the hitting function is the real value of that mass. -/
theorem endpoint (hφ : AEMeasurable φ P) {A : Set S}
    (hA : MeasurableSet (FellCloseds.hit A)) :
    P {ω | (φ ω : Set S) ∩ A = ∅} = 1 - (P.map φ) (FellCloseds.hit A) ∧
    hittingFunction φ P A = ((P.map φ) (FellCloseds.hit A)).toReal := by
  have hmap : (P.map φ) (FellCloseds.hit A) = P (φ ⁻¹' FellCloseds.hit A) :=
    Measure.map_apply_of_aemeasurable hφ hA
  constructor
  · rw [miss_eq_compl, prob_compl_eq_one_sub₀ (hφ.nullMeasurableSet_preimage hA), ← hmap]
  · rw [hittingFunction, hmap]
    rfl

/-- For a set `U` with compact closure, the hitting mass of `U` and one minus the avoidance mass
of `U` lie between the hitting masses of `interior U` and `closure U`, and the two outer masses
coincide when the hitting functions on `interior U` and `closure U` agree. -/
theorem bounds (hφ : AEMeasurable φ P) {U : Set S} (hc : IsCompact (closure U)) :
    let a := (P.map φ) (FellCloseds.hit (interior U))
    let b := (P.map φ) (FellCloseds.hit (closure U))
    P (φ ⁻¹' FellCloseds.hit U) ∈ Set.Icc a b ∧
    (1 - P {ω | (φ ω : Set S) ∩ U = ∅}) ∈ Set.Icc a b ∧
    (hittingFunction φ P (interior U) = hittingFunction φ P (closure U) → a = b) := by
  let a := (P.map φ) (FellCloseds.hit (interior U))
  let b := (P.map φ) (FellCloseds.hit (closure U))
  change P (φ ⁻¹' FellCloseds.hit U) ∈ Set.Icc a b ∧
    (1 - P {ω | (φ ω : Set S) ∩ U = ∅}) ∈ Set.Icc a b ∧
    (hittingFunction φ P (interior U) = hittingFunction φ P (closure U) → a = b)
  have hImeas : MeasurableSet (FellCloseds.hit (interior U)) :=
    (HitSubbasis.open_hit isOpen_interior).measurableSet
  have hCmeas : MeasurableSet (FellCloseds.hit (closure U)) :=
    (HitSubbasis.closed_hit hc).measurableSet
  have hI : P (φ ⁻¹' FellCloseds.hit (interior U)) = a :=
    (Measure.map_apply_of_aemeasurable hφ hImeas).symm
  have hC : P (φ ⁻¹' FellCloseds.hit (closure U)) = b :=
    (Measure.map_apply_of_aemeasurable hφ hCmeas).symm
  have hIU : φ ⁻¹' FellCloseds.hit (interior U) ⊆ φ ⁻¹' FellCloseds.hit U :=
    Set.preimage_mono (HitSubbasis.mono interior_subset)
  have hUC : φ ⁻¹' FellCloseds.hit U ⊆ φ ⁻¹' FellCloseds.hit (closure U) :=
    Set.preimage_mono (HitSubbasis.mono subset_closure)
  have hmidI : a ≤ P (φ ⁻¹' FellCloseds.hit U) := by
    rw [← hI]
    exact measure_mono hIU
  have hmidC : P (φ ⁻¹' FellCloseds.hit U) ≤ b := by
    rw [← hC]
    exact measure_mono hUC
  have hcompI : (φ ⁻¹' FellCloseds.hit U)ᶜ ⊆ (φ ⁻¹' FellCloseds.hit (interior U))ᶜ :=
    Set.compl_subset_compl_of_subset hIU
  have hcompC : (φ ⁻¹' FellCloseds.hit (closure U))ᶜ ⊆ (φ ⁻¹' FellCloseds.hit U)ᶜ :=
    Set.compl_subset_compl_of_subset hUC
  have hmissI : {ω | (φ ω : Set S) ∩ (interior U) = ∅} =
      (φ ⁻¹' FellCloseds.hit (interior U))ᶜ := miss_eq_compl (interior U)
  have hmissU : {ω | (φ ω : Set S) ∩ U = ∅} = (φ ⁻¹' FellCloseds.hit U)ᶜ :=
    miss_eq_compl U
  have hmissC : {ω | (φ ω : Set S) ∩ (closure U) = ∅} =
      (φ ⁻¹' FellCloseds.hit (closure U))ᶜ := miss_eq_compl (closure U)
  have hleI : P {ω | (φ ω : Set S) ∩ U = ∅} ≤
      P {ω | (φ ω : Set S) ∩ (interior U) = ∅} := by
    rw [hmissU, hmissI]
    exact measure_mono hcompI
  have hleC : P {ω | (φ ω : Set S) ∩ (closure U) = ∅} ≤
      P {ω | (φ ω : Set S) ∩ U = ∅} := by
    rw [hmissC, hmissU]
    exact measure_mono hcompC
  have hendI : P {ω | (φ ω : Set S) ∩ (interior U) = ∅} =
      1 - (P.map φ) (FellCloseds.hit (interior U)) :=
    (endpoint hφ hImeas).1
  have hendC : P {ω | (φ ω : Set S) ∩ (closure U) = ∅} =
      1 - (P.map φ) (FellCloseds.hit (closure U)) :=
    (endpoint hφ hCmeas).1
  have hcancelI : 1 - P {ω | (φ ω : Set S) ∩ (interior U) = ∅} = a := by
    rw [hendI]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  have hcancelC : 1 - P {ω | (φ ω : Set S) ∩ (closure U) = ∅} = b := by
    rw [hendC]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  have hmiss_bounds : a ≤ 1 - P {ω | (φ ω : Set S) ∩ U = ∅} ∧
      1 - P {ω | (φ ω : Set S) ∩ U = ∅} ≤ b := by
    refine ⟨?_, ?_⟩
    · rw [← hcancelI]
      exact tsub_le_tsub_left hleI 1
    · rw [← hcancelC]
      exact tsub_le_tsub_left hleC 1
  refine ⟨Set.mem_Icc.mpr ⟨hmidI, hmidC⟩, Set.mem_Icc.mpr hmiss_bounds, ?_⟩
  intro heq
  have hIeq : hittingFunction φ P (interior U) =
      ((P.map φ) (FellCloseds.hit (interior U))).toReal :=
    (endpoint hφ hImeas).2
  have hCeq : hittingFunction φ P (closure U) =
      ((P.map φ) (FellCloseds.hit (closure U))).toReal :=
    (endpoint hφ hCmeas).2
  rw [hIeq, hCeq] at heq
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (P.map φ) (FellCloseds.hit (interior U)))
    (measure_ne_top (P.map φ) (FellCloseds.hit (closure U)))).mp heq

end Kallenberg.Internal.RandomSets.OuterHitBounds
