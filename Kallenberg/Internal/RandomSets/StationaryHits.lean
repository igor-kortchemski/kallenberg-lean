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
public import Kallenberg.Internal.RandomSets.HitMeasurability
public import Kallenberg.Internal.RandomSets.LawDetermination
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-! # Auxiliary results: Left translations and joint open hits

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

/-- The closed carrier obtained by precomposition with the left translation by `r`. -/
private def preimageClosed {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
    (r : E) (F : FellCloseds E) : FellCloseds E :=
  ⟨(Homeomorph.addLeft r) ⁻¹' (F : Set E),
    (show IsClosed (F : Set E) from TopologicalSpace.Closeds.isClosed F).preimage (Homeomorph.addLeft r).continuous⟩

/-- A set meets the preimage under left translation by `r` if and only if its image meets
the translated set. -/
private theorem nonempty_inter_preimage_addLeft_iff {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] (r : E) (F B : Set E) :
    ((Homeomorph.addLeft r) ⁻¹' F ∩ B).Nonempty ↔ (F ∩ (r + ·) '' B).Nonempty := by
  constructor
  · rintro ⟨x, hxF, hxB⟩
    exact ⟨r + x, hxF, x, hxB, rfl⟩
  · rintro ⟨y, hyF, x, hxB, hxy⟩
    refine ⟨x, ?_, hxB⟩
    simp only [Set.mem_preimage, Homeomorph.coe_addLeft]
    have hxy' : r + x = y := hxy
    rw [hxy']
    exact hyF

/-- The hitting function of the closed preimage under left translation is the hitting function
of the translated set. -/
private theorem hittingFunction_preimageClosed {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (r : E) (φ : Ω → FellCloseds E) (B : Set E) :
    hittingFunction (fun ω ↦ preimageClosed r (φ ω)) P B =
      hittingFunction φ P ((r + ·) '' B) := by
  unfold hittingFunction
  congr 1
  ext ω
  simp only [FellCloseds.hit, Set.mem_ofPred_eq]
  exact nonempty_inter_preimage_addLeft_iff r (φ ω : Set E) B

/-- Precomposition of a measurable map into the space of closed sets by a left translation is
measurable. -/
private theorem measurable_preimageClosed {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    {Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → FellCloseds E} (hφ : Measurable φ) (r : E) :
    Measurable (fun ω ↦ preimageClosed r (φ ω)) := by
  refine (measurable_fellCloseds_iff
    (S := E) (φ := fun ω ↦ preimageClosed r (φ ω))).1.mpr ?_
  intro G hG
  have hGopen : IsOpen ((Homeomorph.addLeft r) '' G) :=
    (Homeomorph.addLeft r).isOpenMap G hG
  have hset : {ω | ((preimageClosed r (φ ω) : Set E) ∩ G).Nonempty} =
      {ω | ((φ ω : Set E) ∩ (Homeomorph.addLeft r) '' G).Nonempty} := by
    ext ω
    exact nonempty_inter_preimage_addLeft_iff r (φ ω : Set E) G
  rw [hset]
  exact ((measurable_fellCloseds_iff (S := E) (φ := φ)).1.mp hφ) _ hGopen

/-- Open sets with compact closure form a separating class. -/
private theorem isSeparatingClass_isOpen_isCompact_closure {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [T2Space E] :
    IsSeparatingClass {U : Set E | IsOpen U ∧ IsCompact (closure U)} := by
  constructor
  · intro U hU
    exact hU.2
  · intro K G hK hG hKG
    obtain ⟨L, hLc, hKint, hLG⟩ := exists_compact_between hK hG hKG
    refine ⟨interior L, ⟨isOpen_interior, ?_⟩, hKint, interior_subset.trans hLG⟩
    exact hLc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hLc.isClosed)

/-- The compact sets form a separating class. -/
private theorem isSeparatingClass_isCompact {E : Type*} [TopologicalSpace E] [T2Space E] :
    IsSeparatingClass {K : Set E | IsCompact K} := by
  constructor
  · intro K hK
    rw [hK.isClosed.closure_eq]
    exact hK
  · intro K G hK _ hKG
    exact ⟨K, hK, subset_rfl, hKG⟩

section Hitting

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S] {φ : Ω → FellCloseds S}

/-- Check of `hittingFunction`, and comparison with `IsStationaryRandomClosedSet`: a random closed
set in a group is stationary iff its hitting function on the compact sets is invariant under the
translations. -/
theorem isStationaryRandomClosedSet_iff_hittingFunction_image_add_eq {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] [IsProbabilityMeasure P] {φ : Ω → FellCloseds E} (hφ : Measurable φ) :
    IsStationaryRandomClosedSet (fun ω ↦ (φ ω : Set E)) P ↔
      ∀ (r : E) (K : Set E), IsCompact K → hittingFunction φ P ((r + ·) '' K) = hittingFunction φ P K := by
  constructor
  · intro h r K hK
    let ψ : Ω → FellCloseds E := fun ω ↦ preimageClosed r (φ ω)
    have hψ_meas : Measurable ψ := measurable_preimageClosed hφ r
    have hψ_hit : ∀ U : Set E, IsOpen U → hittingFunction ψ P U = hittingFunction φ P U := by
      intro U hU
      have htrans := h.measure_hit_translate r {U} (fun V hV => by
        rw [Finset.mem_singleton] at hV
        rw [hV]
        exact hU)
      simp only [Finset.mem_singleton, forall_eq] at htrans
      have hset : {ω | ((ψ ω : Set E) ∩ U).Nonempty} =
          {ω | ((φ ω : Set E) ∩ (r + ·) '' U).Nonempty} := by
        ext ω
        exact nonempty_inter_preimage_addLeft_iff r (φ ω : Set E) U
      have htrans_real :
          P.real {ω | ((φ ω : Set E) ∩ (r + ·) '' U).Nonempty} =
            P.real {ω | ((φ ω : Set E) ∩ U).Nonempty} :=
        congrArg ENNReal.toReal htrans
      unfold hittingFunction
      change P.real {ω | ((ψ ω : Set E) ∩ U).Nonempty} =
        P.real {ω | ((φ ω : Set E) ∩ U).Nonempty}
      rw [hset, htrans_real]
    have hmap : P.map ψ = P.map φ := by
      refine map_eq_of_hittingFunction_eq
        (𝒰 := {U : Set E | IsOpen U ∧ IsCompact (closure U)})
        isSeparatingClass_isOpen_isCompact_closure hψ_meas.aemeasurable hφ.aemeasurable ?_
      intro U hU
      exact hψ_hit U hU.1
    have hcompact : ∀ K : Set E, IsCompact K → hittingFunction ψ P K = hittingFunction φ P K := by
      intro K hK'
      have hmeasK : MeasurableSet (FellCloseds.hit K) := (HitSubbasis.closed_hit hK').measurableSet
      have hψK : hittingFunction ψ P K = (P.map ψ).real (FellCloseds.hit K) := by
        unfold hittingFunction
        exact (map_measureReal_apply hψ_meas hmeasK).symm
      have hφK : hittingFunction φ P K = (P.map φ).real (FellCloseds.hit K) := by
        unfold hittingFunction
        exact (map_measureReal_apply hφ hmeasK).symm
      rw [hψK, hφK, hmap]
    rw [← hittingFunction_preimageClosed r φ K]
    exact hcompact K hK
  · intro hH
    refine ⟨Filter.Eventually.of_forall (fun ω ↦ (show IsClosed ((φ ω : FellCloseds E) : Set E) from TopologicalSpace.Closeds.isClosed (φ ω))), ?_, ?_⟩
    · intro U hU
      exact ((measurable_fellCloseds_iff (S := E) (φ := φ)).1.mp hφ) U hU
    · intro r F hF
      let ψ : Ω → FellCloseds E := fun ω ↦ preimageClosed r (φ ω)
      have hψ_meas : Measurable ψ := measurable_preimageClosed hφ r
      have hmap : P.map ψ = P.map φ := by
        refine map_eq_of_hittingFunction_eq
          (𝒰 := {K : Set E | IsCompact K})
          isSeparatingClass_isCompact hψ_meas.aemeasurable hφ.aemeasurable ?_
        intro K hK
        rw [hittingFunction_preimageClosed r φ K, hH r K hK]
      let A : Set (FellCloseds E) := ⋂ U ∈ F, FellCloseds.hit U
      have hA : MeasurableSet A :=
        Finset.measurableSet_biInter F (fun U hU => (HitSubbasis.open_hit (hF U hU)).measurableSet)
      have hpre : P (ψ ⁻¹' A) = P (φ ⁻¹' A) := by
        rw [← Measure.map_apply hψ_meas hA, ← Measure.map_apply hφ hA, hmap]
      have hsetψ : ψ ⁻¹' A = {ω | ∀ U ∈ F, ((φ ω : Set E) ∩ (r + ·) '' U).Nonempty} := by
        ext ω
        change ψ ω ∈ (⋂ U ∈ F, FellCloseds.hit U) ↔
          ∀ U ∈ F, ((φ ω : Set E) ∩ (r + ·) '' U).Nonempty
        simp only [Set.mem_iInter, FellCloseds.hit, Set.mem_ofPred_eq]
        constructor
        · intro h U hU
          exact (nonempty_inter_preimage_addLeft_iff r (φ ω : Set E) U).mp (h U hU)
        · intro h U hU
          exact (nonempty_inter_preimage_addLeft_iff r (φ ω : Set E) U).mpr (h U hU)
      have hsetφ : φ ⁻¹' A = {ω | ∀ U ∈ F, ((φ ω : Set E) ∩ U).Nonempty} := by
        ext ω
        change φ ω ∈ (⋂ U ∈ F, FellCloseds.hit U) ↔
          ∀ U ∈ F, ((φ ω : Set E) ∩ U).Nonempty
        simp only [Set.mem_iInter, FellCloseds.hit, Set.mem_ofPred_eq]
      rw [← hsetψ, ← hsetφ]
      exact hpre

end Hitting

end Kallenberg.Internal.RandomSets
