/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.FellTopology
public import Kallenberg.RandomSets.SeparatingClasses
public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UnionDifferences
-- `import all` for the private `missingAndHittingEvent`
import all Kallenberg.Internal.PotentialTheory.UnionDifferences

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Auxiliary results: Measurability tests, completed hits and alternation

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

section Hitting

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S] {φ : Ω → FellCloseds S}

/-- A consequence of [kallenberg2021], Theorem A6.1 (ii)–(iii): a map `φ` into `FellCloseds S` is
measurable iff its hitting events are measurable for every open set, and iff its hitting events are
measurable for every compact set. -/
theorem measurable_fellCloseds_iff [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] :
    (Measurable φ ↔ ∀ G, IsOpen G → MeasurableSet {ω | ((φ ω : Set S) ∩ G).Nonempty}) ∧
      (Measurable φ ↔ ∀ K, IsCompact K → MeasurableSet {ω | ((φ ω : Set S) ∩ K).Nonempty}) := by
  have hborel := borel_fellCloseds_eq_generateFrom_hit (S := S)
  constructor
  · constructor
    · intro hφ G hG
      change MeasurableSet (φ ⁻¹' FellCloseds.hit G)
      exact hφ (HitSubbasis.open_hit hG).measurableSet
    · intro hG
      have hmeas : @Measurable Ω (FellCloseds S) m (MeasurableSpace.generateFrom
          {A | ∃ G : Set S, IsOpen G ∧ A = FellCloseds.hit G}) φ := by
        refine measurable_generateFrom ?_
        rintro t ⟨G, hGopen, rfl⟩
        exact hG G hGopen
      exact hmeas.mono le_rfl (le_of_eq hborel.1)
  · constructor
    · intro hφ K hK
      change MeasurableSet (φ ⁻¹' FellCloseds.hit K)
      exact hφ (HitSubbasis.closed_hit hK).measurableSet
    · intro hK
      have hmeas : @Measurable Ω (FellCloseds S) m (MeasurableSpace.generateFrom
          {A | ∃ K : Set S, IsCompact K ∧ A = FellCloseds.hit K}) φ := by
        refine measurable_generateFrom ?_
        rintro t ⟨K, hKcompact, rfl⟩
        exact hK K hKcompact
      exact hmeas.mono le_rfl (le_of_eq hborel.2)

/-- Check of `hittingFunction`: for a Borel set `B`, the event `{φ ∩ B ≠ ∅}` is measurable for the
completion of `P`, and `h(B)` is the mass, as a real number, that the law of `φ` gives to the closed
sets that hit `B`. For an infinite mass both sides are `0`. -/
theorem nullMeasurableSet_hit_and_hittingFunction_eq [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] [SFinite P] (hφ : AEMeasurable φ P) {B : Set S} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | φ ω ∈ FellCloseds.hit B} P ∧ hittingFunction φ P B = (P.map φ).real (FellCloseds.hit B) := by
  have hhit : NullMeasurableSet (FellCloseds.hit B) (P.map φ) :=
    nullMeasurableSet_fellCloseds_hit hB (P.map φ)
  have hpre_eq : φ ⁻¹' toMeasurable (P.map φ) (FellCloseds.hit B) =ᵐ[P] φ ⁻¹' FellCloseds.hit B :=
    Measure.tendsto_ae_map hφ hhit.toMeasurable_ae_eq
  have hpre_meas : NullMeasurableSet (φ ⁻¹' toMeasurable (P.map φ) (FellCloseds.hit B)) P :=
    hφ.nullMeasurableSet_preimage (measurableSet_toMeasurable _ _)
  have hpre_null : NullMeasurableSet (φ ⁻¹' FellCloseds.hit B) P :=
    NullMeasurableSet.congr hpre_meas hpre_eq
  refine ⟨hpre_null, ?_⟩
  rw [hittingFunction, measureReal_def, measureReal_def, Measure.map_apply₀ hφ hhit]
  rfl

end Hitting

section Choquet

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- For the first part of [kallenberg2021], Theorem 34.22 (i), the hitting function of an almost
everywhere measurable random closed set under a finite measure is alternating on all Borel sets. -/
theorem isAlternatingOn_hittingFunction [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {φ : Ω → FellCloseds S} (hφ : AEMeasurable φ P) : IsAlternatingOn (hittingFunction φ P) {B | MeasurableSet B} := by
  let H : Set S → Set Ω := fun U => {ω | φ ω ∈ FellCloseds.hit U}
  let m : Set S → ℝ := fun U => P.real (H U)ᶜ
  let E : List (Set S) → Set S → Set Ω := fun l U =>
    Kallenberg.Internal.PotentialTheory.missingAndHittingEvent (fun ω ↦ (φ ω : Set S)) l U
  have hH_null : ∀ {U : Set S}, MeasurableSet U → NullMeasurableSet (H U) P := by
    intro U hU
    exact (nullMeasurableSet_hit_and_hittingFunction_eq (P := P) hφ hU).1
  have hmain : ∀ (l : List (Set S)) (U : Set S), MeasurableSet U →
      (∀ V ∈ l, MeasurableSet V) →
      (-1) ^ l.length * unionDifference m l U = P.real (E l U) := by
    intro l
    induction l with
    | nil =>
        intro U _ _
        simp only [List.length_nil, pow_zero, one_mul]
        change P.real (H U)ᶜ = P.real (E [] U)
        congr 1
        ext ω
        simp only [H, Set.mem_compl_iff, Set.mem_ofPred_eq, FellCloseds.hit, E,
          Kallenberg.Internal.PotentialTheory.missingAndHittingEvent, List.not_mem_nil, false_implies,
          forall_const, and_true]
        exact Set.not_nonempty_iff_eq_empty
    | cons V l ih =>
        intro U hU hl
        have hV : MeasurableSet V := hl V (by simp)
        have hl' : ∀ W ∈ l, MeasurableSet W := fun W hW => hl W (by simp [hW])
        have h1 := ih (U ∪ V) (hU.union hV) hl'
        have h2 := ih U hU hl'
        have hE1 : E l (U ∪ V) = E l U \ H V := by
          ext ω
          simp only [E, H, Kallenberg.Internal.PotentialTheory.missingAndHittingEvent, Set.mem_ofPred_eq,
            Set.mem_sdiff, FellCloseds.hit]
          constructor
          · rintro ⟨hmiss, hhit⟩
            rw [← Set.not_nonempty_iff_eq_empty, Set.inter_union_distrib_left,
              Set.union_nonempty, not_or] at hmiss
            exact ⟨⟨Set.not_nonempty_iff_eq_empty.mp hmiss.1, hhit⟩, hmiss.2⟩
          · rintro ⟨⟨hmissU, hhit⟩, hmissV⟩
            refine ⟨?_, hhit⟩
            rw [← Set.not_nonempty_iff_eq_empty, Set.inter_union_distrib_left,
              Set.union_nonempty, not_or]
            exact ⟨Set.not_nonempty_iff_eq_empty.mpr hmissU, hmissV⟩
        have hE2 : E (V :: l) U = E l U ∩ H V := by
          ext ω
          simp only [E, H, Kallenberg.Internal.PotentialTheory.missingAndHittingEvent, Set.mem_ofPred_eq,
            Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp, FellCloseds.hit]
          tauto
        have hnullV : NullMeasurableSet (H V) P := hH_null hV
        have hsplit := measureReal_inter_add_sdiff₀ (μ := P) (s := E l U) (t := H V) hnullV
          (measure_ne_top P _)
        have hE1' : P.real (E l (U ∪ V)) = P.real (E l U \ H V) := by rw [hE1]
        have hE2' : P.real (E (V :: l) U) = P.real (E l U ∩ H V) := by rw [hE2]
        calc
          (-1 : ℝ) ^ (V :: l).length * unionDifference m (V :: l) U
              = (-1 : ℝ) ^ (l.length + 1) *
                  (unionDifference m l (U ∪ V) - unionDifference m l U) := by
                    simp only [List.length_cons, unionDifference]
          _ = (-1 : ℝ) ^ l.length * (-1) *
                  (unionDifference m l (U ∪ V) - unionDifference m l U) := by
                    rw [pow_succ]
          _ = -((-1 : ℝ) ^ l.length * unionDifference m l (U ∪ V)) +
                  (-1 : ℝ) ^ l.length * unionDifference m l U := by ring
          _ = -P.real (E l (U ∪ V)) + P.real (E l U) := by rw [h1, h2]
          _ = P.real (E l U) - P.real (E l U \ H V) := by
                rw [hE1']
                ring
          _ = P.real (E l U ∩ H V) := by linarith
          _ = P.real (E (V :: l) U) := by rw [hE2']
  have hcomp : ∀ U : Set S, MeasurableSet U →
      m U = P.real Set.univ - hittingFunction φ P U := by
    intro U hU
    have hsum := measureReal_add_measureReal_compl₀ (μ := P) (hH_null hU)
    have hhit : hittingFunction φ P U = P.real (H U) := rfl
    rw [hhit]
    linarith
  intro l hl hmem U hU
  let c : ℝ := P.real Set.univ
  let g : Set S → ℝ := fun W => c + (-1) * hittingFunction φ P W
  have hcongr : unionDifference m l U = unionDifference g l U :=
    Kallenberg.Internal.PotentialTheory.unionDifference_congr_of_eq_on_unionClosed
      (𝒰 := {B : Set S | MeasurableSet B})
      (fun _ hV _ hW => hV.union hW)
      (fun W hW => by
        change m W = c + (-1) * hittingFunction φ P W
        rw [hcomp W hW]
        dsimp [c]
        ring)
      l hmem U hU
  have hsplit : unionDifference g l U =
      unionDifference (fun _ : Set S => c) l U +
        unionDifference (fun W => (-1) * hittingFunction φ P W) l U :=
    Kallenberg.Internal.PotentialTheory.unionDifference_add (fun _ : Set S => c) (fun W => (-1) * hittingFunction φ P W) l U
  have hc0 : unionDifference (fun _ : Set S => c) l U = 0 :=
    Kallenberg.Internal.PotentialTheory.unionDifference_const_of_ne_nil c l hl U
  have hmul : unionDifference (fun W => (-1) * hittingFunction φ P W) l U =
      (-1) * unionDifference (hittingFunction φ P) l U :=
    Kallenberg.Internal.PotentialTheory.unionDifference_const_mul (-1) (hittingFunction φ P) l U
  have hdelta : unionDifference m l U = (-1) * unionDifference (hittingFunction φ P) l U := by
    rw [hcongr, hsplit, hc0, hmul]
    ring
  have hmain' := hmain l U hU hmem
  rw [hdelta] at hmain'
  have hEq : (-1 : ℝ) ^ (l.length + 1) * unionDifference (hittingFunction φ P) l U =
      P.real (E l U) := by
    rw [pow_succ]
    calc
      ((-1 : ℝ) ^ l.length * (-1)) * unionDifference (hittingFunction φ P) l U
          = (-1 : ℝ) ^ l.length * ((-1) * unionDifference (hittingFunction φ P) l U) := by ring
      _ = P.real (E l U) := hmain'
  rw [hEq]
  exact measureReal_nonneg

end Choquet

end Kallenberg.Internal.RandomSets
