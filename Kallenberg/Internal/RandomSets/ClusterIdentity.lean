/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
import Kallenberg.Internal.RandomSets.HitSandwich
import Kallenberg.Internal.RandomSets.LawDetermination
public import Kallenberg.VagueConvergence.Definitions

/-! # Auxiliary results: Identification by compact hitting probabilities

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.ConvergenceInLaw`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

namespace ClusterIdentity

private lemma hittingFunction_id_eq_real {S : Type*} [TopologicalSpace S]
    (μ : Measure (FellCloseds S)) (A : Set S) :
    hittingFunction id μ A = μ.real (FellCloseds.hit A) := rfl

private lemma compact_hit_eq_outerCapacity {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)} (hs : IsSeparatingClass 𝒰)
    {p : Set S → ℝ≥0∞} (ρ : ProbabilityMeasure (FellCloseds S))
    (hρ : ∀ U ∈ 𝒰, p U ∈ Set.Icc ((ρ : Measure _) (FellCloseds.hit (interior U)))
      ((ρ : Measure _) (FellCloseds.hit (closure U)))) :
    ∀ K, IsCompact K → (ρ : Measure _).real (FellCloseds.hit K) =
      outerCapacity 𝒰 (fun U ↦ (p U).toReal) K := by
  have hb : ∀ U ∈ 𝒰, hittingFunction id (ρ : Measure _) (interior U) ≤ (p U).toReal ∧
      (p U).toReal ≤ hittingFunction id (ρ : Measure _) (closure U) := by
    intro U hU
    obtain ⟨hl, hu⟩ := hρ U hU
    have ht : (ρ : Measure _) (FellCloseds.hit (closure U)) ≠ ⊤ := measure_ne_top _ _
    refine ⟨?_, ?_⟩
    · rw [hittingFunction_id_eq_real, Measure.real_def]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ht hu) hl
    · rw [hittingFunction_id_eq_real, Measure.real_def]
      exact ENNReal.toReal_mono ht hu
  have hrec := (HitSandwich.recover (P := (ρ : Measure _)) (φ := id)
    aemeasurable_id hs (p := fun U ↦ (p U).toReal) hb).1
  intro K hK
  rw [← hittingFunction_id_eq_real]
  exact hrec K hK

/-- Two probability laws on the Fell space of closed sets are equal when their hitting
probabilities are sandwiched between the same bounds on a separating class. -/
theorem eq_of_bounds {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)}
    (hs : IsSeparatingClass 𝒰) {p : Set S → ℝ≥0∞}
    {ν μ : ProbabilityMeasure (FellCloseds S)}
    (hν : ∀ U ∈ 𝒰, p U ∈ Set.Icc ((ν : Measure _) (FellCloseds.hit (interior U)))
      ((ν : Measure _) (FellCloseds.hit (closure U))))
    (hμ : ∀ U ∈ 𝒰, p U ∈ Set.Icc ((μ : Measure _) (FellCloseds.hit (interior U)))
      ((μ : Measure _) (FellCloseds.hit (closure U)))) :
    ν = μ := by
  have hsep : IsSeparatingClass {K : Set S | IsCompact K} :=
    ⟨fun K hK ↦ hK.closure, fun K G hK _ hKG ↦ ⟨K, hK, subset_rfl, hKG⟩⟩
  have hν' := compact_hit_eq_outerCapacity hs ν hν
  have hμ' := compact_hit_eq_outerCapacity hs μ hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply LawDetermination.finite_ext hsep
  · simp
  · intro K hK
    rw [hν' K hK, hμ' K hK]

end ClusterIdentity

end Kallenberg.Internal.RandomSets
