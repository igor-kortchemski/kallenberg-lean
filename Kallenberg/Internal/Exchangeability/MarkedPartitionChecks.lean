/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Exchangeability.DefinitionsRotatable

/-! # Auxiliary results: Checks of the marked partitions and of the lead element

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotationSymmetries`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v w

namespace Kallenberg.Internal.Exchangeability

section ChecksPartitions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} {S : Type v} [MeasurableSpace S]

/-- Check of `IsMarkedPartition`: the array `κ_i 1{i ∼ j}` of the book does not determine the
partition: if all the marks are `0`, two different partitions have the same array. -/
theorem exists_ne_and_mul_indicator_eq :
    ∃ (r r' : Setoid ℕ) (κ : ℕ → ℝ), r ≠ r' ∧ (∀ i j, r.r i j → κ i = κ j) ∧ (∀ i j, r'.r i j → κ i = κ j) ∧
      ∀ i j, κ i * {t : ℕ × ℕ | r.r t.1 t.2}.indicator 1 (i, j) = κ i * {t : ℕ × ℕ | r'.r t.1 t.2}.indicator 1 (i, j) := by
  refine ⟨⊥, ⊤, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 : (⊥ : Setoid ℕ).r 0 1 := h.symm ▸ (trivial : (⊤ : Setoid ℕ).r 0 1)
    exact Nat.zero_ne_one h01
  · intro i j _
    rfl
  · intro i j _
    rfl
  · intro i j
    simp

private lemma measurable_markedPartitionArray {r : Ω → Setoid ι} {κ : ι → Ω → S}
    (hr : IsMarkedPartition r κ) :
    Measurable (fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ t ω) := by
  rw [measurable_pi_iff]
  intro t
  exact (measurableSet_setOfPred.mp (hr.measurableSet_rel t.1 t.2)).prodMk (hr.measurable_mark t.1)

private lemma measurable_markedPartitionToPair :
    Measurable (fun x : ι × ι → Prop × S ↦
      ((fun t : ι × ι ↦ (x t).1), (fun i ↦ (x (i, i)).2))) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]
    intro t
    exact measurable_fst.comp (measurable_pi_apply t)
  · rw [measurable_pi_iff]
    intro i
    exact measurable_snd.comp (measurable_pi_apply (i, i))

private lemma measurable_markedPartitionOfPair :
    Measurable (fun ab : (ι × ι → Prop) × (ι → S) ↦
      fun t : ι × ι ↦ (ab.1 t, ab.2 t.1)) := by
  rw [measurable_pi_iff]
  intro t
  exact ((measurable_pi_apply t).comp measurable_fst).prodMk
    ((measurable_pi_apply t.1).comp measurable_snd)

private lemma identDistrib_markedPartitionArray_iff {r : Ω → Setoid ι} {κ : ι → Ω → S} {p : ι → ι} :
    IdentDistrib (fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) ω)
      (fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ t ω) P P ↔
      IdentDistrib (fun (ω : Ω) ↦ (fun t : ι × ι ↦ (r ω).r (p t.1) (p t.2), fun i ↦ κ (p i) ω))
        (fun (ω : Ω) ↦ (fun t : ι × ι ↦ (r ω).r t.1 t.2, fun i ↦ κ i ω)) P P := by
  constructor
  · intro h
    have hcomp := h.comp (measurable_markedPartitionToPair (ι := ι) (S := S))
    simpa [Function.comp_def, markedPartitionArray] using hcomp
  · intro h
    have hcomp := h.comp (measurable_markedPartitionOfPair (ι := ι) (S := S))
    simpa [Function.comp_def, markedPartitionArray] using hcomp

/-- Check of `IsSymmetricMarkedPartition`: the partition and the marks, taken together, have the
same law after every map `p` of the class. -/
theorem isSymmetricMarkedPartition_iff_forall_identDistrib {F : Set (ι → ι)} {r : Ω → Setoid ι} {κ : ι → Ω → S}
    (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition F r κ P ↔ ∀ p ∈ F,
      IdentDistrib (fun ω ↦ (fun t : ι × ι ↦ (r ω).r (p t.1) (p t.2), fun i ↦ κ (p i) ω))
        (fun ω ↦ (fun t : ι × ι ↦ (r ω).r t.1 t.2, fun i ↦ κ i ω)) P P := by
  have hmeas : Measurable (fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ t ω) :=
    measurable_markedPartitionArray hr
  have hid : id ∈ (fun (p : ι → ι) (t : ι × ι) ↦ (p t.1, p t.2)) '' insert id F := by
    refine ⟨id, Or.inl rfl, ?_⟩
    funext t
    cases t with
    | mk a b => rfl
  unfold IsSymmetricMarkedPartition
  rw [isInvariantInLaw_iff_of_id_mem hid]
  constructor
  · intro h p hp
    have hf : (fun t : ι × ι ↦ (p t.1, p t.2)) ∈
        (fun (p : ι → ι) (t : ι × ι) ↦ (p t.1, p t.2)) '' insert id F :=
      ⟨p, Or.inr hp, rfl⟩
    exact (identDistrib_markedPartitionArray_iff (r := r) (κ := κ) (p := p) (P := P)).mp (h _ hf)
  · intro h f hf
    obtain ⟨p, hp, rfl⟩ := hf
    rcases hp with rfl | hpF
    · simpa using IdentDistrib.refl hmeas.aemeasurable
    · exact (identDistrib_markedPartitionArray_iff (r := r) (κ := κ) (p := p) (P := P)).mpr (h p hpF)

/-- Check of `leadElement`: for an equivalence relation, the lead element of the class of `j` is
related to `j`. -/
theorem rel_leadElement {r : ℕ → ℕ → Prop} (hr : Equivalence r) (j : ℕ) :
    r (leadElement r j) j := by
  have hmem : leadElement r j ∈ {i | r i j} := Nat.sInf_mem (s := {i | r i j}) ⟨j, hr.refl j⟩
  exact hmem

/-- Check of `leadElement`: the lead element of the class of `j` is at most every element related to
`j`. -/
theorem leadElement_le {r : ℕ → ℕ → Prop} {i j : ℕ} (h : r i j) :
    leadElement r j ≤ i :=
  Nat.sInf_le (s := {i | r i j}) h

/-- Check of `leadElement`: for an equivalence relation, `m_j(r)` is the least element of the class
of `j`, and two elements are in the same class iff they have the same lead element. -/
theorem isLeast_leadElement_and_rel_iff_leadElement_eq {r : ℕ → ℕ → Prop} (hr : Equivalence r) :
    (∀ j, IsLeast {i | r i j} (leadElement r j)) ∧ ∀ i j, r i j ↔ leadElement r i = leadElement r j := by
  constructor
  · intro j
    exact ⟨rel_leadElement hr j, fun i hi ↦ leadElement_le hi⟩
  · intro i j
    constructor
    · intro hij
      apply le_antisymm
      · exact leadElement_le (hr.trans (rel_leadElement hr j) (hr.symm hij))
      · exact leadElement_le (hr.trans (rel_leadElement hr i) hij)
    · intro heq
      have h1 : r (leadElement r i) i := rel_leadElement hr i
      have h2 : r (leadElement r i) j := by
        rw [heq]
        exact rel_leadElement hr j
      exact hr.trans (hr.symm h1) h2

end ChecksPartitions

/-- The least integer that satisfies a measurable condition depends measurably on the parameter; it
is `0` when there is none. -/
lemma measurable_sInf_setOf {α : Type*} [MeasurableSpace α] {f : ℕ → α → Prop} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x ↦ sInf {n | f n x}) := by
  refine measurable_to_countable' fun n ↦ ?_
  change MeasurableSet {x | sInf {n | f n x} = n}
  cases n with
  | zero =>
      have hset : {x | sInf {n | f n x} = 0} = {x | f 0 x} ∪ (⋂ n, {x | f n x}ᶜ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Nat.sInf_eq_zero, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff,
          Set.eq_empty_iff_forall_notMem]
      rw [hset]
      exact (measurableSet_setOfPred.mpr (hf 0)).union (MeasurableSet.iInter fun n ↦ (measurableSet_setOfPred.mpr (hf n)).compl)
  | succ m =>
      have hset : {x | sInf {n | f n x} = m + 1} = {x | f (m + 1) x} ∩ ⋂ n ∈ Finset.range (m + 1), {x | f n x}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
        constructor
        · intro h
          have hne : {n | f n x}.Nonempty := Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, fun n hn hmem ↦ ?_⟩
          · have hmem := Nat.sInf_mem hne
            rwa [h] at hmem
          · have hnlt : n < sInf {k | f k x} := by omega
            exact Nat.notMem_of_lt_sInf hnlt hmem
        · rintro ⟨hmem, hnone⟩
          have hne : {n | f n x}.Nonempty := ⟨m + 1, hmem⟩
          have hle : sInf {n | f n x} ≤ m + 1 := Nat.sInf_le hmem
          by_contra hlt
          exact hnone _ (by omega) (Nat.sInf_mem hne)
      rw [hset]
      exact (measurableSet_setOfPred.mpr (hf (m + 1))).inter
        (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_setOfPred.mpr (hf n)).compl)

end Kallenberg.Internal.Exchangeability
