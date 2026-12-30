/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ContractableSetRepresentation
public import Kallenberg.Internal.Exchangeability.SeparateCodingExtension

/-! # Auxiliary results: Contractable arrays on finite sets: the three equivalent properties

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ContractableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- Contractability of an array on finite sets is preserved and reflected by composition with a
measure-preserving map. -/
theorem isContractableOnSets_comp_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {T : Type*} [Preorder T] {d : ℕ∞} {S : Type*} [MeasurableSpace S]
    {X : SetIndex T d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    IsContractableOnSets X P ↔ IsContractableOnSets (fun J ω ↦ X J (π ω)) P' := by
  have hmap (n : ℕ) (p : Fin n ↪o T) :
      P.map (fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) ω) =
        P'.map (fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) (π ω)) := by
    calc
      P.map (fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) ω) =
          (P'.map π).map (fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) ω) := by
            rw [hπ.map_eq]
      _ = P'.map ((fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) ω) ∘ π) :=
        Measure.map_map (measurable_pi_iff.mpr fun J ↦ hX _) hπ.measurable
      _ = P'.map (fun ω (J : SetIndex (Fin n) d) ↦ X (J.map p.toEmbedding) (π ω)) := rfl
  constructor
  · intro h n f hf g hg
    rcases hf with ⟨p, rfl⟩
    rcases hg with ⟨q, rfl⟩
    refine ⟨(measurable_pi_iff.mpr fun J ↦ (hX _).comp hπ.measurable).aemeasurable,
      (measurable_pi_iff.mpr fun J ↦ (hX _).comp hπ.measurable).aemeasurable, ?_⟩
    rw [← hmap n p, ← hmap n q]
    exact (h n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩).map_eq
  · intro h n f hf g hg
    rcases hf with ⟨p, rfl⟩
    rcases hg with ⟨q, rfl⟩
    refine ⟨(measurable_pi_iff.mpr fun J ↦ hX _).aemeasurable,
      (measurable_pi_iff.mpr fun J ↦ hX _).aemeasurable, ?_⟩
    rw [hmap n p, hmap n q]
    exact (h n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩).map_eq

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ}

/-- [kallenberg2021], Theorem 28.1 (ii): for an array on finite subsets of `ℕ`, contractability,
extension to a jointly exchangeable array on tuples, and representation by a uniform coding on an
extension are equivalent. -/
theorem isContractableOnSets_exists_isJointlyExchangeable_exists_coding_tfae
    {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    [IsContractableOnSets X P,
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (Z : TupleIndex ℕ d → Ω' → S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          (∀ k, Measurable (Z k)) ∧ IsJointlyExchangeable Z P' ∧
          ∀ J ω, Z J.toTupleIndex ω = X J (π ω),
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          (∀ n, Measurable (f n)) ∧ IsUniformFamily ξ P' ∧
          ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ ξ K ω) J].TFAE := by
  tfae_have 1 → 3 := by
    intro hcon
    exact (hasUniformCodingOnSets_iff_exists_extension hX).mp
      (hasUniformCodingOnSets_of_isContractableOnSets hX hcon)
  tfae_have 3 → 2 := by
    rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hrep⟩
    classical
    let contractableTFAEProbabilityMeasure : IsProbabilityMeasure P' := hP'
    let contractableTFAECountableTupleIndex : Countable (TupleIndex ℕ d) :=
      instCountableTupleIndex
    let Z₀ : TupleIndex ℕ d → Ω' → S :=
      fun k ω ↦ f k.length (arrayHat (fun J ↦ ξ J ω) k)
    have hZ₀_meas : ∀ k, Measurable (Z₀ k) := by
      intro k
      exact (hf k.length).comp
        ((measurable_arrayHat k).comp (measurable_pi_iff.mpr hξ.measurable))
    have hZ₀_joint : IsJointlyExchangeable Z₀ P' :=
      isJointlyExchangeable_of_hasUniformCoding
        ((hasUniformCoding_iff_exists_extension hZ₀_meas).2
          ⟨Ω', mΩ', P', id, f, ξ, hP', MeasurePreserving.id P', Function.surjective_id,
            hf, hξ, fun _ ↦ .of_forall fun _ ↦ rfl⟩)
    let Z : TupleIndex ℕ d → Ω' → S := fun k ω ↦
      if hk : k.toSetIndex.toTupleIndex = k then X k.toSetIndex (π ω) else Z₀ k ω
    have hZ_meas : ∀ k, Measurable (Z k) := by
      intro k
      by_cases hk : k.toSetIndex.toTupleIndex = k
      · have hZk : Z k = fun ω ↦ X k.toSetIndex (π ω) := by
          funext ω
          simp [Z, hk]
        rw [hZk]
        exact (hX _).comp hπ.measurable
      · have hZk : Z k = Z₀ k := by
          funext ω
          simp [Z, hk]
        rw [hZk]
        exact hZ₀_meas k
    have hZ_ae : ∀ k, Z k =ᵐ[P'] Z₀ k := by
      intro k
      by_cases hk : k.toSetIndex.toTupleIndex = k
      · have hZk : Z k = fun ω ↦ X k.toSetIndex (π ω) := by
          funext ω
          simp [Z, hk]
        rw [hZk]
        filter_upwards [hrep k.toSetIndex] with ω hω
        calc
          X k.toSetIndex (π ω) = f.codedArray (fun K ↦ ξ K ω) k.toSetIndex := hω
          _ = Z₀ k ω := by
            unfold CodingFamily.codedArray Z₀
            rw [hk]
      · have hZk : Z k = Z₀ k := by
          funext ω
          simp [Z, hk]
        exact .of_eq hZk
    have hZ_joint : IsJointlyExchangeable Z P' :=
      isInvariantInLaw_of_ae_eq_entries (X := Z) (Y := Z₀) hZ_meas hZ_ae hZ₀_joint
    refine ⟨Ω', mΩ', P', π, Z, hP', hπ, hsurj, hZ_meas, hZ_joint, ?_⟩
    intro J ω
    simp only [Z, dite_eq_left, toSetIndex_toTupleIndex]
  tfae_have 2 → 1 := by
    rintro ⟨Ω', mΩ', P', π, Z, hP', hπ, hsurj, hZ_meas, hZ_joint, hZX⟩
    have hcon : IsContractableOnSets (fun J ω ↦ Z J.toTupleIndex ω) P' :=
      isContractableOnSets_of_isJointlyExchangeable hZ_joint
    have heq : (fun J ω ↦ Z J.toTupleIndex ω) = (fun J ω ↦ X J (π ω)) := by
      funext J ω
      exact hZX J ω
    rw [heq] at hcon
    exact (isContractableOnSets_comp_iff hπ hX).2 hcon
  tfae_finish

end Representation

end Kallenberg.Internal.Exchangeability
