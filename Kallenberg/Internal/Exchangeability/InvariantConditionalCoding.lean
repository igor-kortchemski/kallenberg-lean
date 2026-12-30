/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.EquivariantRandomization

/-! # Auxiliary results ([kallenberg2021], 28.8, 28.9 and the extension by a uniform family)

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ConditionalCoding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

section Extension

variable {Ω : Type u} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 8.17: every probability space has an extension carrying a
uniform family on an arbitrary index set, independent of the projection to the original space. -/
theorem exists_extension_isUniformFamily_indepFun (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ϑ : ι → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily ϑ P' ∧
        IndepFun (fun ω j ↦ ϑ j ω) π P' := by
  let R : Measure (ι → I) := Measure.infinitePi fun _ : ι ↦ (volume : Measure I)
  let P' : Measure (Ω × (ι → I)) := P.prod R
  let π : Ω × (ι → I) → Ω := Prod.fst
  let ϑ : ι → Ω × (ι → I) → I := fun j ω ↦ ω.2 j
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P := measurePreserving_fst
  have hsurj : Function.Surjective π := Prod.fst_surjective
  have hϑ : IsUniformFamily ϑ P' := by
    have hm (j : ι) : Measurable (ϑ j) := (measurable_pi_apply j).comp measurable_snd
    exact (isUniformFamily_iff_hasLaw_infinitePi hm).2 (measurePreserving_snd (μ := P) (ν := R)).hasLaw
  have hind : IndepFun (fun ω j ↦ ϑ j ω) π P' := by
    simpa [ϑ, π, P'] using
      (indepFun_prod (μ := P) (ν := R) (X := id) (Y := id) measurable_id measurable_id).symm
  exact ⟨Ω × (ι → I), inferInstance, P', π, ϑ, hP', hπ, hsurj, hϑ, hind⟩

end Extension

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T]

/-- [kallenberg2021], Lemma 28.8: simultaneous coding of a family of conditionally independent
pairs, with the general index set and measurable coding functions. -/
theorem exists_measurable_coding_of_condIndepField {ι : Type*} [Nonempty ι] [StandardBorelSpace S] {ξ : ι → Ω → S} {η : ι → Ω → T}
    (hξ : ∀ j, Measurable (ξ j)) (hη : ∀ j, Measurable (η j))
    (hid : ∀ i j, IdentDistrib (fun ω ↦ (ξ i ω, η i ω)) (fun ω ↦ (ξ j ω, η j ω)) P P)
    (hci : ∀ j, CondIndepField (MeasurableSpace.comap (η j) inferInstance) (MeasurableSpace.comap (ξ j) inferInstance)
      ((⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ξ i) inferInstance) ⊔ ⨆ i : ι, MeasurableSpace.comap (η i) inferInstance) P) :
    ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : ι → Ω' → S} {η' : ι → Ω' → T}
        {ϑ : ι → Ω' → I}, (∀ j, Measurable (ξ' j)) → (∀ j, Measurable (η' j)) →
        IdentDistrib (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) (fun ω ↦ (fun j ↦ ξ j ω, fun j ↦ η j ω)) P' P →
        IsUniformFamily ϑ P' → IndepFun (fun ω j ↦ ϑ j ω) (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) P' →
          IsUniformFamily (fun j ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) P' ∧
            IndepFun (fun ω j ↦ g (ξ' j ω, η' j ω, ϑ j ω)) (fun ω j ↦ η' j ω) P' ∧
            ∀ j, ∀ᵐ ω ∂P', ξ' j ω = f (η' j ω, g (ξ' j ω, η' j ω, ϑ j ω)) := by
  exact exists_measurable_isUniformFamily_of_condIndepField hξ hη hid hci

variable {G : Type*} [Group G]

/-- [kallenberg2021], Proposition 28.9 (i) and (ii): coding of a jointly invariant pair that
commutes with a finite group action, with the noise invariant under the joint action. -/
theorem exists_invariant_coding [Finite G] [MulAction G S] [MulAction G T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    [StandardBorelSpace S] [StandardBorelSpace T] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hinv : ∀ r : G, IdentDistrib (fun ω ↦ (r • ξ ω, r • η ω)) (fun ω ↦ (ξ ω, η ω)) P P)
    (hfree : ∀ r : G, r ≠ 1 → ∀ᵐ ω ∂P, r • η ω ≠ η ω) :
    ∃ (f : T × I → S) (b : S × T × I → I), Measurable f ∧ Measurable b ∧
      (∀ (r : G) (x : S) (y : T) (t : I), b (r • x, r • y, t) = b (x, y, t)) ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → S} {η' : Ω' → T} {ϑ : Ω' → I},
        Measurable ξ' → Measurable η' → IdentDistrib (fun ω ↦ (ξ' ω, η' ω)) (fun ω ↦ (ξ ω, η ω)) P' P →
        Measurable ϑ → HasLaw ϑ volume P' → IndepFun ϑ (fun ω ↦ (ξ' ω, η' ω)) P' →
          HasLaw (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) volume P' ∧ IndepFun (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) η' P' ∧
            ∀ r : G, ∀ᵐ ω ∂P', r • ξ' ω = f (r • η' ω, b (ξ' ω, η' ω, ϑ ω)) := by
  exact exists_measurable_smul_eq_of_identDistrib hξ hη hinv hfree

end Coding

end Kallenberg.Internal.Exchangeability
