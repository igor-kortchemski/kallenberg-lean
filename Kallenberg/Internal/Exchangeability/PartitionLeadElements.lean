/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.MarkedPartitionChecks
public import Kallenberg.Exchangeability.DefinitionsRotatable

/-! # Auxiliary results: Lead elements of a partition composed with an injective map

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RandomPartitions`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Exchangeability

private lemma measurable_eval_at {α : Type*} [MeasurableSpace α]
    {f : α → ℕ → ℕ} (hf : Measurable f) {g : α → ℕ} (hg : Measurable g) :
    Measurable (fun x ↦ f x (g x)) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hset : {x | f x (g x) = n} = ⋃ k, {x | g x = k} ∩ {x | f x k = n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨g x, rfl, h⟩
    · rintro ⟨k, rfl, h⟩
      exact h
  change MeasurableSet {x | f x (g x) = n}
  rw [hset]
  exact MeasurableSet.iUnion fun k ↦ (hg (measurableSet_singleton k)).inter
    ((Measurable.eval hf (a := k)) (measurableSet_singleton n))

private lemma measurable_composedRelation_apply (i j : ℕ) :
    Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦ rp.1 (rp.2 i) (rp.2 j)) := by
  rw [← measurableSet_setOfPred]
  have hset : {rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) | rp.1 (rp.2 i) (rp.2 j)} =
      ⋃ (a : ℕ) (b : ℕ), ({rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) | rp.2 i = a} ∩
        {rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) | rp.2 j = b} ∩
        {rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) | rp.1 a b}) := by
    ext rp
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨rp.2 i, rp.2 j, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩
      exact h
  rw [hset]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
  have hpi : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦ rp.2 i) :=
    Measurable.eval measurable_snd
  have hpj : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦ rp.2 j) :=
    Measurable.eval measurable_snd
  have hr : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦ rp.1 a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
  exact ((hpi (measurableSet_singleton a)).inter (hpj (measurableSet_singleton b))).inter
    (measurableSet_setOfPred.mpr hr)

private lemma measurable_composedRelation :
    Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦
      fun i j ↦ rp.1 (rp.2 i) (rp.2 j)) := by
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_composedRelation_apply i j

/-- The lead element of a fixed index depends measurably on a binary relation on `ℕ`. -/
theorem measurable_leadElement (j : ℕ) :
    Measurable (fun r : ℕ → ℕ → Prop ↦ leadElement r j) := by
  apply measurable_sInf_setOf
  intro i
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

private noncomputable def leadElementCompMap
    (rp : (ℕ → ℕ → Prop) × (ℕ → ℕ)) (j : ℕ) : ℕ :=
  Equiv.swap (rp.2 (leadElement (fun i k ↦ rp.1 (rp.2 i) (rp.2 k)) j))
    (leadElement rp.1 (rp.2 j)) (rp.2 j)

private lemma measurable_leadElementCompMap : Measurable leadElementCompMap := by
  rw [measurable_pi_iff]
  intro j
  have hb : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦
      leadElement (fun i k ↦ rp.1 (rp.2 i) (rp.2 k)) j) :=
    (measurable_leadElement j).comp measurable_composedRelation
  have hpb : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦
      rp.2 (leadElement (fun i k ↦ rp.1 (rp.2 i) (rp.2 k)) j)) :=
    measurable_eval_at measurable_snd hb
  have hpj : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦ rp.2 j) :=
    Measurable.eval measurable_snd
  have hlead : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦
      fun k ↦ leadElement rp.1 k) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_leadElement k).comp measurable_fst
  have ha : Measurable (fun rp : (ℕ → ℕ → Prop) × (ℕ → ℕ) ↦
      leadElement rp.1 (rp.2 j)) := measurable_eval_at hlead hpj
  unfold leadElementCompMap
  simp_rw [Equiv.swap_apply_def]
  exact Measurable.ite (measurableSet_eq_fun hpj hpb) ha
    (Measurable.ite (measurableSet_eq_fun hpj ha) hpb hpj)

private lemma equivalence_composedRelation {r : ℕ → ℕ → Prop} {p : ℕ → ℕ}
    (hr : Equivalence r) : Equivalence (fun i j ↦ r (p i) (p j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hr.refl (p i)
  · intro i j hij
    exact hr.symm hij
  · intro i j k hij hjk
    exact hr.trans hij hjk

private lemma rel_leadElementCompMap {r : ℕ → ℕ → Prop} {p : ℕ → ℕ}
    (hr : Equivalence r) (j : ℕ) : r (leadElementCompMap (r, p) j) (p j) := by
  have hb : r (p (leadElement (fun i k ↦ r (p i) (p k)) j)) (p j) :=
    rel_leadElement (equivalence_composedRelation hr) j
  have ha : r (leadElement r (p j)) (p j) := rel_leadElement hr (p j)
  unfold leadElementCompMap
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact ha
  · exact hb
  · exact hr.refl (p j)

private lemma injective_leadElementCompMap {r : ℕ → ℕ → Prop} {p : ℕ → ℕ}
    (hr : Equivalence r) (hp : Function.Injective p) :
    Function.Injective (leadElementCompMap (r, p)) := by
  intro j k hjk
  have hrjk : r (p j) (p k) := by
    refine hr.trans (hr.symm (rel_leadElementCompMap hr j)) ?_
    rw [hjk]
    exact rel_leadElementCompMap hr k
  have hb : leadElement (fun i l ↦ r (p i) (p l)) j =
      leadElement (fun i l ↦ r (p i) (p l)) k :=
    ((isLeast_leadElement_and_rel_iff_leadElement_eq
      (equivalence_composedRelation hr)).2 j k).mp hrjk
  have ha : leadElement r (p j) = leadElement r (p k) :=
    ((isLeast_leadElement_and_rel_iff_leadElement_eq hr).2 (p j) (p k)).mp hrjk
  apply hp
  apply (Equiv.swap (p (leadElement (fun i l ↦ r (p i) (p l)) j))
    (leadElement r (p j))).injective
  calc
    _ = leadElementCompMap (r, p) j := rfl
    _ = leadElementCompMap (r, p) k := hjk
    _ = _ := by
      rw [hb, ha]
      rfl

private lemma leadElementCompMap_leadElement {r : ℕ → ℕ → Prop} {p : ℕ → ℕ}
    (hr : Equivalence r) (j : ℕ) :
    leadElementCompMap (r, p) (leadElement (fun i k ↦ r (p i) (p k)) j) =
      leadElement r (p j) := by
  have hr' : Equivalence (fun i k ↦ r (p i) (p k)) := equivalence_composedRelation hr
  have hb : leadElement (fun i k ↦ r (p i) (p k))
      (leadElement (fun i k ↦ r (p i) (p k)) j) =
      leadElement (fun i k ↦ r (p i) (p k)) j :=
    ((isLeast_leadElement_and_rel_iff_leadElement_eq hr').2 _ _).mp
      (rel_leadElement hr' j)
  have ha : leadElement r (p (leadElement (fun i k ↦ r (p i) (p k)) j)) =
      leadElement r (p j) :=
    ((isLeast_leadElement_and_rel_iff_leadElement_eq hr).2 _ _).mp
      (rel_leadElement hr' j)
  unfold leadElementCompMap
  rw [hb, Equiv.swap_apply_left, ha]

/-- [kallenberg2021], Lemma 28.25: there is a measurable choice of injective maps intertwining the
lead elements of a partition and of its composition with an injective map. -/
theorem exists_measurable_injective_leadElement_comp :
    ∃ q : (ℕ → ℕ → Prop) × (ℕ → ℕ) → ℕ → ℕ, Measurable q ∧
      ∀ (r : ℕ → ℕ → Prop) (p : ℕ → ℕ), Equivalence r → Function.Injective p →
        Function.Injective (q (r, p)) ∧
          ∀ j, q (r, p) (leadElement (fun i j ↦ r (p i) (p j)) j) = leadElement r (p j) := by
  refine ⟨leadElementCompMap, measurable_leadElementCompMap, ?_⟩
  intro r p hr hp
  exact ⟨injective_leadElementCompMap hr hp, leadElementCompMap_leadElement hr⟩

end Kallenberg.Internal.Exchangeability
