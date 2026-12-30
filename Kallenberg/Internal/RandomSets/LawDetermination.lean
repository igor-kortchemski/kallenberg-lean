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
public import Kallenberg.Internal.RandomSets.HitGenerators
public import Kallenberg.Internal.RandomSets.HitSandwich

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Compactness.Compact

/-! # Auxiliary results: Finite measures determined by their hits and mass

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

namespace LawDetermination

private theorem outerCapacity_image_eq {S : Type*} [TopologicalSpace S] {𝒰 : Set (Set S)}
    {f g : Set S → ℝ} (h : ∀ U ∈ 𝒰, f U = g U) (K : Set S) :
    f '' {U ∈ 𝒰 | K ⊆ interior U} = g '' {U ∈ 𝒰 | K ⊆ interior U} := by
  ext x
  constructor
  · rintro ⟨U, ⟨hU, hKU⟩, rfl⟩
    exact ⟨U, ⟨hU, hKU⟩, (h U hU).symm⟩
  · rintro ⟨U, ⟨hU, hKU⟩, rfl⟩
    exact ⟨U, ⟨hU, hKU⟩, h U hU⟩

private theorem ext_of_compact_hits {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {μ ν : Measure (FellCloseds S)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : μ.real Set.univ = ν.real Set.univ)
    (hh : ∀ K : Set S, IsCompact K → μ.real (FellCloseds.hit K) = ν.real (FellCloseds.hit K)) :
    μ = ν := by
  let 𝒦 : Set (Set (FellCloseds S)) :=
    {A | ∃ K : Set S, IsCompact K ∧ A = FellCloseds.hit K}
  let ℳ : Set (Set (FellCloseds S)) :=
    {A | ∃ K : Set S, IsCompact K ∧ A = (FellCloseds.hit K)ᶜ}
  have hgenK : (inferInstance : MeasurableSpace (FellCloseds S)) = MeasurableSpace.generateFrom 𝒦 :=
    (borel_fellCloseds_eq_generateFrom_hit (S := S)).2
  have hgenM : (inferInstance : MeasurableSpace (FellCloseds S)) =
      MeasurableSpace.generateFrom ℳ := by
    rw [hgenK]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨K, hK, rfl⟩
      exact (MeasurableSpace.measurableSet_generateFrom
        (show (FellCloseds.hit K)ᶜ ∈ ℳ from ⟨K, hK, rfl⟩)).of_compl
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨K, hK, rfl⟩
      exact (MeasurableSpace.measurableSet_generateFrom
        (show FellCloseds.hit K ∈ 𝒦 from ⟨K, hK, rfl⟩)).compl
  have hPi : IsPiSystem ℳ := by
    intro s hs t ht _
    rcases hs with ⟨K, hK, rfl⟩
    rcases ht with ⟨L, hL, rfl⟩
    refine ⟨K ∪ L, hK.union hL, ?_⟩
    rw [← Set.compl_union, ← HitSubbasis.hit_union]
  have h_univ : μ Set.univ = ν Set.univ :=
    (measureReal_eq_measureReal_iff (μ := μ) (ν := ν) (s := Set.univ) (t := Set.univ)
      (measure_ne_top μ _) (measure_ne_top ν _)).mp ht
  have hmuν : ∀ s ∈ ℳ, μ s = ν s := by
    rintro A ⟨K, hK, rfl⟩
    have hhitK : μ (FellCloseds.hit K) = ν (FellCloseds.hit K) :=
      (measureReal_eq_measureReal_iff (μ := μ) (ν := ν) (s := FellCloseds.hit K)
        (t := FellCloseds.hit K) (measure_ne_top μ _) (measure_ne_top ν _)).mp (hh K hK)
    have hmeas : MeasurableSet (FellCloseds.hit K) := (HitSubbasis.closed_hit hK).measurableSet
    rw [measure_compl (μ := μ) hmeas (measure_ne_top μ _),
      measure_compl (μ := ν) hmeas (measure_ne_top ν _), h_univ, hhitK]
  exact MeasureTheory.ext_of_generate_finite ℳ hgenM hPi hmuν h_univ

private theorem map_eq_of_hittingFunction_eq_finite {S : Type*} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure P'] {φ : Ω → FellCloseds S} {ψ : Ω' → FellCloseds S}
    (hφ : AEMeasurable φ P) (hψ : AEMeasurable ψ P')
    (h : ∀ U ∈ 𝒰, hittingFunction φ P U = hittingFunction ψ P' U)
    (hP : P Set.univ = P' Set.univ) : P.map φ = P'.map ψ := by
  have hcompact : ∀ K : Set S, IsCompact K →
      (P.map φ).real (FellCloseds.hit K) = (P'.map ψ).real (FellCloseds.hit K) := by
    intro K hK
    have hmeasK : MeasurableSet (FellCloseds.hit K) := (HitSubbasis.closed_hit hK).measurableSet
    have hφK : hittingFunction φ P K = (P.map φ).real (FellCloseds.hit K) := by
      rw [hittingFunction, map_measureReal_apply_of_aemeasurable hφ hmeasK]
      rfl
    have hψK : hittingFunction ψ P' K = (P'.map ψ).real (FellCloseds.hit K) := by
      rw [hittingFunction, map_measureReal_apply_of_aemeasurable hψ hmeasK]
      rfl
    have hcapφ := (hittingFunction_eq_outerCapacity_and_eq_innerCapacity (𝒰 := 𝒰) h𝒰 hφ).1 K hK
    have hcapψ := (hittingFunction_eq_outerCapacity_and_eq_innerCapacity (𝒰 := 𝒰) h𝒰 hψ).1 K hK
    rw [← hφK, ← hψK, hcapφ, hcapψ]
    unfold outerCapacity
    rw [outerCapacity_image_eq (fun U hU => h U hU) K]
  have htot : (P.map φ).real Set.univ = (P'.map ψ).real Set.univ := by
    have hφuniv : (P.map φ).real Set.univ = P.real Set.univ := by
      rw [map_measureReal_apply_of_aemeasurable hφ MeasurableSet.univ]
      rfl
    have hψuniv : (P'.map ψ).real Set.univ = P'.real Set.univ := by
      rw [map_measureReal_apply_of_aemeasurable hψ MeasurableSet.univ]
      rfl
    rw [hφuniv, hψuniv]
    simp [Measure.real, hP]
  exact ext_of_compact_hits htot hcompact

/-- Two finite measures on the space of closed sets are equal if they have the same total mass and
the same real mass on the hitting events of every set in a separating class. -/
theorem finite_ext {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)} (hs : IsSeparatingClass 𝒰)
    {μ ν : Measure (FellCloseds S)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : μ.real Set.univ = ν.real Set.univ)
    (hh : ∀ U ∈ 𝒰, μ.real (FellCloseds.hit U) = ν.real (FellCloseds.hit U)) : μ = ν := by
  have hfunμ : hittingFunction id μ = fun U => μ.real (FellCloseds.hit U) := by
    funext U; simp [hittingFunction]
  have hfunν : hittingFunction id ν = fun U => ν.real (FellCloseds.hit U) := by
    funext U; simp [hittingFunction]
  have hhit : ∀ U ∈ 𝒰, hittingFunction id μ U = hittingFunction id ν U := by
    intro U hU
    rw [hfunμ, hfunν]
    exact hh U hU
  have hP : μ Set.univ = ν Set.univ :=
    (measureReal_eq_measureReal_iff (μ := μ) (ν := ν) (s := Set.univ) (t := Set.univ)
      (measure_ne_top μ _) (measure_ne_top ν _)).mp ht
  have hmap := map_eq_of_hittingFunction_eq_finite hs aemeasurable_id aemeasurable_id hhit hP
  simpa using hmap

end LawDetermination

/-- Complement to [kallenberg2021], Theorem 34.22: the law of a random closed set is determined by
its hitting function on a separating class, for instance on the compact sets. So the law in part
(ii) is unique. -/
theorem map_eq_of_hittingFunction_eq {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {φ : Ω → FellCloseds S} {ψ : Ω' → FellCloseds S}
    (hφ : AEMeasurable φ P) (hψ : AEMeasurable ψ P')
    (h : ∀ U ∈ 𝒰, hittingFunction φ P U = hittingFunction ψ P' U) :
    P.map φ = P'.map ψ := by
  exact LawDetermination.map_eq_of_hittingFunction_eq_finite h𝒰 hφ hψ h (by
    rw [measure_univ, measure_univ])

end Kallenberg.Internal.RandomSets
