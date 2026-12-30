/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
public import Kallenberg.Internal.RandomSets.OuterHitBounds
public import Kallenberg.VagueConvergence.Definitions

import Kallenberg.Internal.RandomSets.HitSubbasis
import Kallenberg.Internal.RandomSets.LevelSeparation
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Closure

/-! # Auxiliary results: Avoidance characterization and separation

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.ConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [TopologicalSpace S] [MeasurableSpace S] {φ : Ω → FellCloseds S}

/-- For an almost everywhere measurable random closed set `φ` under a probability measure `P`, a set
`B` belongs to `hittingContinuitySets φ P` exactly when it is Borel, its closure is compact, and `φ`
misses its interior and its closure with the same probability. The classes of closed sets missing
the interior and missing the compact closure are Borel for the Fell topology on any space `S`. Their
inverse images under `φ` are measurable for the completion of `P`. -/
theorem mem_hittingContinuitySets_iff [IsProbabilityMeasure P] (hφ : AEMeasurable φ P) {B : Set S} :
    B ∈ hittingContinuitySets φ P ↔ MeasurableSet B ∧ IsCompact (closure B) ∧
      P {ω | (φ ω : Set S) ∩ interior B = ∅} = P {ω | (φ ω : Set S) ∩ closure B = ∅} := by
  unfold hittingContinuitySets
  constructor
  · rintro ⟨hBmeas, hBc, hhit⟩
    have hImeas : MeasurableSet (FellCloseds.hit (interior B)) :=
      (HitSubbasis.open_hit isOpen_interior).measurableSet
    have hCmeas : MeasurableSet (FellCloseds.hit (closure B)) :=
      (HitSubbasis.closed_hit hBc).measurableSet
    have hab : (P.map φ) (FellCloseds.hit (interior B)) =
        (P.map φ) (FellCloseds.hit (closure B)) :=
      (OuterHitBounds.bounds hφ hBc).2.2 hhit
    refine ⟨hBmeas, hBc, ?_⟩
    rw [(OuterHitBounds.endpoint hφ hImeas).1,
      (OuterHitBounds.endpoint hφ hCmeas).1, hab]
  · rintro ⟨hBmeas, hBc, hmiss⟩
    have hImeas : MeasurableSet (FellCloseds.hit (interior B)) :=
      (HitSubbasis.open_hit isOpen_interior).measurableSet
    have hCmeas : MeasurableSet (FellCloseds.hit (closure B)) :=
      (HitSubbasis.closed_hit hBc).measurableSet
    have hsub : (1 : ℝ≥0∞) - (P.map φ) (FellCloseds.hit (interior B)) =
        (1 : ℝ≥0∞) - (P.map φ) (FellCloseds.hit (closure B)) := by
      rw [← (OuterHitBounds.endpoint hφ hImeas).1,
        ← (OuterHitBounds.endpoint hφ hCmeas).1]
      exact hmiss
    have hcancelI :
        (1 : ℝ≥0∞) - (1 - (P.map φ) (FellCloseds.hit (interior B))) =
          (P.map φ) (FellCloseds.hit (interior B)) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    have hcancelC :
        (1 : ℝ≥0∞) - (1 - (P.map φ) (FellCloseds.hit (closure B))) =
          (P.map φ) (FellCloseds.hit (closure B)) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    have hab : (P.map φ) (FellCloseds.hit (interior B)) =
        (P.map φ) (FellCloseds.hit (closure B)) := by
      calc
        (P.map φ) (FellCloseds.hit (interior B)) =
            (1 : ℝ≥0∞) - (1 - (P.map φ) (FellCloseds.hit (interior B))) := hcancelI.symm
        _ = (1 : ℝ≥0∞) - (1 - (P.map φ) (FellCloseds.hit (closure B))) := by rw [hsub]
        _ = (P.map φ) (FellCloseds.hit (closure B)) := hcancelC
    refine ⟨hBmeas, hBc, ?_⟩
    rw [(OuterHitBounds.endpoint hφ hImeas).2,
      (OuterHitBounds.endpoint hφ hCmeas).2, hab]

/-- [kallenberg2021], before Theorem 23.24: the class `Ŝ_φ` is separating. The measurability of `φ`
is not used: the function `B ↦ P {φ ∩ B ≠ ∅}`, read with the outer measure, is non-decreasing for
every map `φ`. -/
theorem isSeparatingClass_hittingContinuitySets [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] [IsFiniteMeasure P] :
    IsSeparatingClass (hittingContinuitySets φ P) := by
  have hmono : MonotoneOn (hittingFunction φ P) {B | MeasurableSet B ∧ IsCompact (closure B)} := by
    intro A _ B _ hAB
    change P.real {ω | φ ω ∈ FellCloseds.hit A} ≤
      P.real {ω | φ ω ∈ FellCloseds.hit B}
    exact measureReal_mono (Set.preimage_mono (f := φ) (HitSubbasis.mono hAB))
      (measure_ne_top P _)
  have hsep := isSeparatingClass_setOf_interior_eq_closure
    (h := hittingFunction φ P) hmono
  refine ⟨?_, ?_⟩
  · intro B hB
    rcases hB with ⟨hBmeas, hBc, hhit⟩
    exact hsep.isCompact_closure B ⟨⟨hBmeas, hBc⟩, hhit⟩
  · intro K G hK hG hKG
    obtain ⟨U, hU, hKU, hUG⟩ := hsep.exists_between K G hK hG hKG
    rcases hU with ⟨⟨hUmeas, hUc⟩, hUh⟩
    exact ⟨U, ⟨hUmeas, hUc, hUh⟩, hKU, hUG⟩

end Kallenberg.Internal.RandomSets
