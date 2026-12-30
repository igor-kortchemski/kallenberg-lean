/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation
public import Kallenberg.Internal.Exchangeability.MarkedPartitionChecks
public import Kallenberg.Internal.Exchangeability.SymmetricMarkedPartitions
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.MinMax

/-! # Auxiliary results: Exchangeable and contractable partitions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RandomPartitions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

section StandardBorel

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S]

/-- The measurable family of a marked partition is measurable as a map to the product of the
relation and the marks. -/
private lemma measurable_partition_pair {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S} (hr : IsMarkedPartition r κ) :
    Measurable fun ω : Ω ↦
      ((fun t : ℕ × ℕ ↦ (r ω).r t.1 t.2), fun i ↦ κ i ω) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]
    intro t
    exact measurableSet_setOfPred.mp (hr.measurableSet_rel t.1 t.2)
  · rw [measurable_pi_iff]
    intro i
    exact hr.measurable_mark i

/-- Composing the pair (relation, marks) with a map of indices gives a measurable map. -/
private lemma measurable_partition_pair_comp {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S} (hr : IsMarkedPartition r κ)
    (p : ℕ → ℕ) :
    Measurable fun ω : Ω ↦
      ((fun t : ℕ × ℕ ↦ (r ω).r (p t.1) (p t.2)), fun i ↦ κ (p i) ω) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]
    intro t
    exact measurableSet_setOfPred.mp (hr.measurableSet_rel (p t.1) (p t.2))
  · rw [measurable_pi_iff]
    intro i
    exact hr.measurable_mark (p i)

/-- Exchangeability from invariance under all bijections of `ℕ`. -/
private lemma isExchangeable_of_invariant_bijective {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ξ : ℕ → Ω' → ℝ} (hinv : IsInvariantInLaw ξ (insert id {p : ℕ → ℕ | Function.Bijective p}) P') :
    IsExchangeable ξ P' := by
  unfold IsExchangeable
  intro f hf g hg
  obtain ⟨π, rfl⟩ := hf
  obtain ⟨σ, rfl⟩ := hg
  have h1 := (isInvariantInLaw_iff_of_id_mem (Or.inl rfl)).1 hinv (fun i ↦ π i) (Or.inr π.bijective)
  have h2 := (isInvariantInLaw_iff_of_id_mem (Or.inl rfl)).1 hinv (fun i ↦ σ i) (Or.inr σ.bijective)
  exact h1.trans h2.symm

/-- Invariance under all bijections of `ℕ` from exchangeability. -/
private lemma isInvariant_bijective_of_isExchangeable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ξ : ℕ → Ω' → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hex : IsExchangeable ξ P') :
    IsInvariantInLaw ξ (insert id {p : ℕ → ℕ | Function.Bijective p}) P' := by
  have hmeas : AEMeasurable (fun (ω : Ω') (i : ℕ) ↦ ξ i ω) P' :=
    (measurable_pi_iff.2 hξ).aemeasurable
  rw [isInvariantInLaw_iff_of_id_mem (Or.inl rfl)]
  intro p hp
  rcases hp with rfl | hpB
  · exact IdentDistrib.refl (f := fun (ω : Ω') (i : ℕ) ↦ ξ i ω) hmeas
  · exact (isExchangeable_iff_forall_perm.mp hex) (Equiv.ofBijective p hpB)

/-- For a marked partition on a nonempty standard Borel space of marks, bijective and increasing
symmetry coincide. -/
private theorem isSymmetricMarkedPartition_bijective_iff_strictMono_of_standardBorel
    [StandardBorelSpace S] [Nonempty S] {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S} (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition {p : ℕ → ℕ | Function.Bijective p} r κ P ↔
      IsSymmetricMarkedPartition {p : ℕ → ℕ | StrictMono p} r κ P := by
  constructor
  · intro hbij
    obtain ⟨Ω', m', P', π, b, ξ, hP', hπ, hsurj, hb, hξmeas, hinv, hae⟩ :=
      (isSymmetricMarkedPartition_iff_exists_extension hr).1 hbij
    have hex : IsExchangeable ξ P' := isExchangeable_of_invariant_bijective hinv
    have hcon : IsContractable ξ P' := isContractable_of_isExchangeable hex
    have hmono := (isContractable_iff_forall_strictMono).1 hcon
    have hmeasξ : AEMeasurable (fun (ω : Ω') (i : ℕ) ↦ ξ i ω) P' :=
      (measurable_pi_iff.2 hξmeas).aemeasurable
    have hinv' : IsInvariantInLaw ξ (insert id {p : ℕ → ℕ | StrictMono p}) P' := by
      rw [isInvariantInLaw_iff_of_id_mem (Or.inl rfl)]
      intro p hp
      rcases hp with rfl | hpM
      · exact IdentDistrib.refl (f := fun (ω : Ω') (i : ℕ) ↦ ξ i ω) hmeasξ
      · exact hmono p hpM
    exact (isSymmetricMarkedPartition_iff_exists_extension hr).2
      ⟨Ω', m', P', π, b, ξ, hP', hπ, hsurj, hb, hξmeas, hinv', hae⟩
  · intro hmon
    obtain ⟨Ω', m', P', π, b, ξ, hP', hπ, hsurj, hb, hξmeas, hinv, hae⟩ :=
      (isSymmetricMarkedPartition_iff_exists_extension hr).1 hmon
    have hmono := (isInvariantInLaw_iff_of_id_mem (Or.inl rfl)).1 hinv
    have hmono' : ∀ k : ℕ → ℕ, StrictMono k → IdentDistrib (fun (ω : Ω') i ↦ ξ (k i) ω) (fun (ω : Ω') i ↦ ξ i ω) P' P' := by
      intro k hk
      exact hmono k (Or.inr hk)
    have hcon : IsContractable ξ P' := (isContractable_iff_forall_strictMono).2 hmono'
    have hex : IsExchangeable ξ P' :=
      ((isExchangeable_isContractable_isMixedIID_exists_isIIDDirectedBy_tfae (P := P') hξmeas).out 2 1).mp hcon
    have hinv' : IsInvariantInLaw ξ (insert id {p : ℕ → ℕ | Function.Bijective p}) P' :=
      isInvariant_bijective_of_isExchangeable hξmeas hex
    exact (isSymmetricMarkedPartition_iff_exists_extension hr).2
      ⟨Ω', m', P', π, b, ξ, hP', hπ, hsurj, hb, hξmeas, hinv', hae⟩

end StandardBorel

namespace CylinderReduction

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S]

/-- The coded marks of a partition by finitely many measurable sets of the mark space. -/
private noncomputable def codedMarks (κ : ℕ → Ω → S) (s : Finset ℕ) (B : ℕ → Set S) :
    ℕ → Ω → (s → Bool) :=
  fun i ω j ↦ @decide (κ i ω ∈ B j.1) (Classical.propDecidable _)

omit [MeasurableSpace S] in
/-- Evaluation of the coded marks at an index and a point. -/
private lemma codedMarks_apply (κ : ℕ → Ω → S) (s : Finset ℕ) (B : ℕ → Set S) (i : ℕ) (ω : Ω) :
    codedMarks κ s B i ω = fun j : s ↦ @decide (κ i ω ∈ B j.1) (Classical.propDecidable _) := rfl

/-- A marked partition coded by finitely many measurable sets of its mark space is a marked
partition. -/
private lemma isMarkedPartition_coded {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S} (hr : IsMarkedPartition r κ)
    (s : Finset ℕ) (B : ℕ → Set S) (hB : ∀ i, MeasurableSet (B i)) :
    IsMarkedPartition r (codedMarks κ s B) := by
  refine ⟨hr.measurableSet_rel, fun i ↦ ?_, fun ω i k hik ↦ ?_⟩
  · rw [measurable_pi_iff]
    intro j
    refine measurable_to_bool ?_
    have h : (fun ω : Ω ↦ @decide (κ i ω ∈ B j.1) (Classical.propDecidable _)) ⁻¹' {true} =
        (κ i) ⁻¹' B j.1 := by
      ext ω
      simp
    show MeasurableSet ((fun ω : Ω ↦ @decide (κ i ω ∈ B j.1) (Classical.propDecidable _)) ⁻¹' {true})
    rw [h]
    exact hr.measurable_mark i (hB j.1)
  · funext j
    simp [codedMarks, hr.mark_eq ω i k hik]

/-- The measurable map coding the marks of a partition and a family of marks. -/
private noncomputable def encodeMarks (s : Finset ℕ) (B : ℕ → Set S)
    (z : (ℕ × ℕ → Prop) × (ℕ → S)) : (ℕ × ℕ → Prop) × (ℕ → s → Bool) :=
  (z.1, fun i j ↦ @decide (z.2 i ∈ B j.1) (Classical.propDecidable _))

/-- The coding map of the marks is measurable. -/
private lemma measurable_encodeMarks (s : Finset ℕ) (B : ℕ → Set S) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (encodeMarks s B) := by
  refine Measurable.prodMk measurable_fst ?_
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  refine measurable_to_bool ?_
  have h : (fun z : (ℕ × ℕ → Prop) × (ℕ → S) ↦
      @decide (z.2 i ∈ B j.1) (Classical.propDecidable _)) ⁻¹' {true} =
      (fun z : (ℕ × ℕ → Prop) × (ℕ → S) ↦ z.2 i) ⁻¹' B j.1 := by
    ext z
    simp
  show MeasurableSet ((fun z : (ℕ × ℕ → Prop) × (ℕ → S) ↦
    @decide (z.2 i ∈ B j.1) (Classical.propDecidable _)) ⁻¹' {true})
  rw [h]
  exact ((measurable_pi_apply i).comp measurable_snd) (hB j.1)

omit [IsProbabilityMeasure P] in
/-- Symmetry of a marked partition implies symmetry of its coded marks. -/
private lemma isSymmetricMarkedPartition_coded {F : Set (ℕ → ℕ)} {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S}
    (hr : IsMarkedPartition r κ) (s : Finset ℕ) (B : ℕ → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hsym : IsSymmetricMarkedPartition F r κ P) :
    IsSymmetricMarkedPartition F r (codedMarks κ s B) P := by
  have hκ : IsMarkedPartition r (codedMarks κ s B) := isMarkedPartition_coded hr s B hB
  rw [isSymmetricMarkedPartition_iff_forall_identDistrib hκ]
  intro p hp
  have hX := (isSymmetricMarkedPartition_iff_forall_identDistrib hr).1 hsym p hp
  have hcomp := hX.comp (measurable_encodeMarks s B hB)
  simpa [Function.comp_def, encodeMarks, codedMarks_apply] using hcomp

/-- The π-system of products of square cylinders in the relation and in the marks. -/
private def prodCylinders : Set (Set ((ℕ × ℕ → Prop) × (ℕ → S))) :=
  {C | ∃ A ∈ squareCylinders (fun _ : ℕ × ℕ ↦ {s : Set Prop | MeasurableSet s}),
    ∃ B ∈ squareCylinders (fun _ : ℕ ↦ {s : Set S | MeasurableSet s}), C = A ×ˢ B}

/-- Products of square cylinders form a π-system. -/
private lemma isPiSystem_prodCylinders : IsPiSystem (prodCylinders (S := S)) := by
  rintro C₁ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ C₂ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hne
  have hAint : A₁ ∩ A₂ ∈ squareCylinders (fun _ : ℕ × ℕ ↦ {s : Set Prop | MeasurableSet s}) := by
    have hpi : IsPiSystem (squareCylinders (fun _ : ℕ × ℕ ↦ {s : Set Prop | MeasurableSet s})) :=
      isPiSystem_squareCylinders (C := fun _ : ℕ × ℕ ↦ {s : Set Prop | MeasurableSet s})
        (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (fun _ ↦ by rw [Set.mem_ofPred_eq]; exact MeasurableSet.univ)
    obtain ⟨z, hz₁, hz₂⟩ := hne
    exact hpi A₁ hA₁ A₂ hA₂ ⟨z.1, hz₁.1, hz₂.1⟩
  have hBint : B₁ ∩ B₂ ∈ squareCylinders (fun _ : ℕ ↦ {s : Set S | MeasurableSet s}) := by
    have hpi : IsPiSystem (squareCylinders (fun _ : ℕ ↦ {s : Set S | MeasurableSet s})) :=
      isPiSystem_squareCylinders (C := fun _ : ℕ ↦ {s : Set S | MeasurableSet s})
        (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (fun _ ↦ by rw [Set.mem_ofPred_eq]; exact MeasurableSet.univ)
    obtain ⟨z, hz₁, hz₂⟩ := hne
    exact hpi B₁ hB₁ B₂ hB₂ ⟨z.2, hz₁.2, hz₂.2⟩
  refine ⟨A₁ ∩ A₂, hAint, B₁ ∩ B₂, hBint, ?_⟩
  exact Set.prod_inter_prod

/-- The product of the two product σ-fields is generated by products of square cylinders. -/
private lemma generateFrom_prodCylinders :
    MeasurableSpace.generateFrom (prodCylinders (S := S)) =
      (inferInstance : MeasurableSpace ((ℕ × ℕ → Prop) × (ℕ → S))) := by
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro C ⟨A, hA, B, hB, rfl⟩
    have hAmeas : MeasurableSet A := by
      rw [← generateFrom_squareCylinders]
      exact MeasurableSpace.measurableSet_generateFrom hA
    have hBmeas : MeasurableSet B := by
      rw [← generateFrom_squareCylinders]
      exact MeasurableSpace.measurableSet_generateFrom hB
    exact hAmeas.prod hBmeas
  · have hU : (Set.univ : Set (ℕ → S)) ∈
        squareCylinders (fun _ : ℕ ↦ {s : Set S | MeasurableSet s}) := by
      refine ⟨∅, fun _ ↦ Set.univ, ?_, ?_⟩
      · rw [Set.mem_univ_pi]; intro; rw [Set.mem_ofPred_eq]; exact MeasurableSet.univ
      · ext x; simp
    have hU' : (Set.univ : Set (ℕ × ℕ → Prop)) ∈
        squareCylinders (fun _ : ℕ × ℕ ↦ {s : Set Prop | MeasurableSet s}) := by
      refine ⟨∅, fun _ ↦ Set.univ, ?_, ?_⟩
      · rw [Set.mem_univ_pi]; intro; rw [Set.mem_ofPred_eq]; exact MeasurableSet.univ
      · ext x; simp
    have hfst : MeasurableSpace.comap Prod.fst
        (inferInstance : MeasurableSpace (ℕ × ℕ → Prop)) ≤
        MeasurableSpace.generateFrom (prodCylinders (S := S)) := by
      rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro C ⟨A, hA, rfl⟩
      have hmem : Prod.fst ⁻¹' A ∈ prodCylinders (S := S) :=
        ⟨A, hA, Set.univ, hU, by ext z; simp⟩
      exact hmem
    have hsnd : MeasurableSpace.comap Prod.snd
        (inferInstance : MeasurableSpace (ℕ → S)) ≤
        MeasurableSpace.generateFrom (prodCylinders (S := S)) := by
      rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro C ⟨B, hB, rfl⟩
      have hmem : Prod.snd ⁻¹' B ∈ prodCylinders (S := S) :=
        ⟨Set.univ, hU', B, hB, by ext z; simp⟩
      exact hmem
    exact sup_le hfst hsnd

/-- Equality on products of square cylinders gives symmetry of the original marked partition. -/
private lemma isSymmetricMarkedPartition_of_coded {F : Set (ℕ → ℕ)} {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S}
    (hr : IsMarkedPartition r κ)
    (hcoded : ∀ (s : Finset ℕ) (B : ℕ → Set S), (∀ i, MeasurableSet (B i)) →
      IsSymmetricMarkedPartition F r (codedMarks κ s B) P) :
    IsSymmetricMarkedPartition F r κ P := by
  rw [isSymmetricMarkedPartition_iff_forall_identDistrib hr]
  intro p hp
  let Xp : Ω → (ℕ × ℕ → Prop) × (ℕ → S) :=
    fun ω ↦ ((fun t : ℕ × ℕ ↦ (r ω).r (p t.1) (p t.2)), fun i ↦ κ (p i) ω)
  let X : Ω → (ℕ × ℕ → Prop) × (ℕ → S) :=
    fun ω ↦ ((fun t : ℕ × ℕ ↦ (r ω).r t.1 t.2), fun i ↦ κ i ω)
  have hXp : Measurable Xp := measurable_partition_pair_comp hr p
  have hX : Measurable X := measurable_partition_pair hr
  refine ⟨hXp.aemeasurable, hX.aemeasurable, ?_⟩
  have hprobXp : IsProbabilityMeasure (P.map Xp) :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).2 inferInstance
  have hprobX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine ext_of_generate_finite (prodCylinders (S := S)) generateFrom_prodCylinders.symm
    isPiSystem_prodCylinders ?_ ?_
  · rintro C ⟨A, hA, B, hB, rfl⟩
    obtain ⟨s₁, a, ha, rfl⟩ := hA
    obtain ⟨s₂, b, hb, rfl⟩ := hB
    have ha' : ∀ q : ℕ × ℕ, MeasurableSet (a q) := fun q ↦ Set.mem_univ_pi.mp ha q
    have hb' : ∀ i : ℕ, MeasurableSet (b i) := fun i ↦ Set.mem_univ_pi.mp hb i
    have hAmeas : MeasurableSet ((s₁ : Set (ℕ × ℕ)).pi a) := by
      rw [← generateFrom_squareCylinders]
      exact MeasurableSpace.measurableSet_generateFrom ⟨s₁, a, ha, rfl⟩
    have hBmeas : MeasurableSet ((s₂ : Set ℕ).pi b) := by
      rw [← generateFrom_squareCylinders]
      exact MeasurableSpace.measurableSet_generateFrom ⟨s₂, b, hb, rfl⟩
    let g := encodeMarks s₂ b
    have hg : Measurable g := measurable_encodeMarks s₂ b hb'
    let D : Set ((ℕ × ℕ → Prop) × (ℕ → s₂ → Bool)) :=
      {z | z.1 ∈ (s₁ : Set (ℕ × ℕ)).pi a ∧ ∀ j : s₂, z.2 j.1 j = true}
    have hDmeas : MeasurableSet D := by
      have h1 : MeasurableSet {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) |
          z.1 ∈ (s₁ : Set (ℕ × ℕ)).pi a} :=
        MeasurableSet.preimage hAmeas measurable_fst
      have h2 : MeasurableSet {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) |
          ∀ j : s₂, z.2 j.1 j = true} := by
        have hset : {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) | ∀ j : s₂, z.2 j.1 j = true} =
            ⋂ j : s₂, {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) | z.2 j.1 j = true} := by
          ext z
          simp
        rw [hset]
        exact MeasurableSet.iInter fun j ↦ MeasurableSet.preimage (measurableSet_singleton true)
          ((measurable_pi_apply j).comp ((measurable_pi_apply j.1).comp measurable_snd))
      have hD : D = {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) | z.1 ∈ (s₁ : Set (ℕ × ℕ)).pi a} ∩
          {z : (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) | ∀ j : s₂, z.2 j.1 j = true} := by
        ext z
        simp [D]
      rw [hD]
      exact h1.inter h2
    have hpre : g ⁻¹' D = (s₁ : Set (ℕ × ℕ)).pi a ×ˢ (s₂ : Set ℕ).pi b := by
      ext z
      constructor
      · intro hz
        refine ⟨hz.1, ?_⟩
        rw [Set.mem_pi]
        intro i hi
        have h := hz.2 ⟨i, hi⟩
        simpa [g, encodeMarks] using h
      · intro hz
        refine ⟨hz.1, fun j ↦ ?_⟩
        have hjb : z.2 j.1 ∈ b j.1 := by
          have h := hz.2
          rw [Set.mem_pi] at h
          exact h j.1 j.2
        simp [g, encodeMarks, hjb]
    let Yp : Ω → (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) :=
      fun ω ↦ ((fun t : ℕ × ℕ ↦ (r ω).r (p t.1) (p t.2)),
        fun i ↦ codedMarks κ s₂ b (p i) ω)
    let Y : Ω → (ℕ × ℕ → Prop) × (ℕ → s₂ → Bool) :=
      fun ω ↦ ((fun t : ℕ × ℕ ↦ (r ω).r t.1 t.2), fun i ↦ codedMarks κ s₂ b i ω)
    have hY : IdentDistrib Yp Y P P := by
      have hκ := isMarkedPartition_coded hr s₂ b hb'
      exact (isSymmetricMarkedPartition_iff_forall_identDistrib hκ).1 (hcoded s₂ b hb') p hp
    have hXpY : Xp ⁻¹' (g ⁻¹' D) = Yp ⁻¹' D := by
      rw [← Set.preimage_comp]
      rfl
    have hXY : X ⁻¹' (g ⁻¹' D) = Y ⁻¹' D := by
      rw [← Set.preimage_comp]
      rfl
    calc
      (P.map Xp) ((s₁ : Set (ℕ × ℕ)).pi a ×ˢ (s₂ : Set ℕ).pi b)
          = P (Xp ⁻¹' (g ⁻¹' D)) := by rw [← hpre, Measure.map_apply hXp (hg hDmeas)]
      _ = P (Yp ⁻¹' D) := by rw [hXpY]
      _ = P (Y ⁻¹' D) := hY.measure_mem_eq hDmeas
      _ = P (X ⁻¹' (g ⁻¹' D)) := by rw [hXY]
      _ = (P.map X) ((s₁ : Set (ℕ × ℕ)).pi a ×ˢ (s₂ : Set ℕ).pi b) := by
        rw [← hpre, Measure.map_apply hX (hg hDmeas)]
  · have h1 : (P.map Xp) Set.univ = 1 := measure_univ
    have h2 : (P.map X) Set.univ = 1 := measure_univ
    rw [h1, h2]

end CylinderReduction

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], Corollary 28.24: a random partition of `ℕ` with marks is exchangeable iff it
is contractable: its law is invariant under the permutations of `ℕ` iff it is invariant under the
increasing maps `ℕ → ℕ`. The space of the marks is any measurable space. -/
theorem isSymmetricMarkedPartition_bijective_iff_strictMono {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S}
    (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition {p : ℕ → ℕ | Function.Bijective p} r κ P ↔
      IsSymmetricMarkedPartition {p : ℕ → ℕ | StrictMono p} r κ P := by
  constructor
  · intro hbij
    refine CylinderReduction.isSymmetricMarkedPartition_of_coded hr ?_
    intro s B hB
    have hcoded := CylinderReduction.isSymmetricMarkedPartition_coded hr s B hB hbij
    exact (isSymmetricMarkedPartition_bijective_iff_strictMono_of_standardBorel
      (CylinderReduction.isMarkedPartition_coded hr s B hB)).1 hcoded
  · intro hmon
    refine CylinderReduction.isSymmetricMarkedPartition_of_coded hr ?_
    intro s B hB
    have hcoded := CylinderReduction.isSymmetricMarkedPartition_coded hr s B hB hmon
    exact (isSymmetricMarkedPartition_bijective_iff_strictMono_of_standardBorel
      (CylinderReduction.isMarkedPartition_coded hr s B hB)).2 hcoded

end Main

section MaxPartition

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], before Corollary 28.24: the equivalence fails for the partitions of `ℕ²`. The
non-random partition of `ℕ²` by the value of `max i j` is invariant when an increasing map is
applied to both coordinates, and not when a permutation is. All the marks are equal. -/
theorem isSymmetricMarkedPartition_ker_max_strictMono_and_not_bijective :
    let r : Ω → Setoid (ℕ × ℕ) := fun _ ↦ Setoid.ker fun t : ℕ × ℕ ↦ max t.1 t.2
    let κ : ℕ × ℕ → Ω → Unit := fun _ _ ↦ ()
    IsMarkedPartition r κ ∧ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | StrictMono p}) r κ P ∧
      ¬ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | Function.Bijective p}) r κ P := by
  let r : Ω → Setoid (ℕ × ℕ) := fun _ ↦ Setoid.ker fun t : ℕ × ℕ ↦ max t.1 t.2
  let κ : ℕ × ℕ → Ω → Unit := fun _ _ ↦ ()
  change IsMarkedPartition r κ ∧ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | StrictMono p}) r κ P ∧
      ¬ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | Function.Bijective p}) r κ P
  have hmark : IsMarkedPartition r κ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change MeasurableSet {ω : Ω | max i.1 i.2 = max j.1 j.2}
      by_cases h : max i.1 i.2 = max j.1 j.2
      · have hset : {ω : Ω | max i.1 i.2 = max j.1 j.2} = Set.univ := by
          ext ω
          simp [h]
        rw [hset]
        exact MeasurableSet.univ
      · have hset : {ω : Ω | max i.1 i.2 = max j.1 j.2} = ∅ := by
          ext ω
          simp [h]
        rw [hset]
        exact MeasurableSet.empty
    · intro i
      exact measurable_const
    · intro ω i j hij
      rfl
  have hconst : (fun ω : Ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) => (r ω).r t.1 t.2),
      fun i => κ i ω)) =
      fun _ : Ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        (Setoid.ker fun u : ℕ × ℕ => max u.1 u.2).r t.1 t.2), fun _ => ()) := by
    funext ω
    rfl
  have hFmeas : Measurable (fun ω : Ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) => (r ω).r t.1 t.2),
      fun i => κ i ω)) := by
    rw [hconst]
    exact measurable_const
  have hmono : IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | StrictMono p}) r κ P := by
    rw [isSymmetricMarkedPartition_iff_forall_identDistrib hmark]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hfun : (fun ω : Ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        (r ω).r ((Prod.map p p) t.1) ((Prod.map p p) t.2)),
        fun i => κ (Prod.map p p i) ω)) =
        (fun ω : Ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) => (r ω).r t.1 t.2),
        fun i => κ i ω)) := by
      funext ω
      refine Prod.ext ?_ ?_
      · funext t
        apply propext
        rcases t with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
        change max (p a₁) (p a₂) = max (p b₁) (p b₂) ↔ max a₁ a₂ = max b₁ b₂
        have hp' : StrictMono p := hp
        rw [← hp'.monotone.map_max, ← hp'.monotone.map_max]
        exact hp'.injective.eq_iff
      · funext i
        rfl
    rw [hfun]
    exact IdentDistrib.refl hFmeas.aemeasurable
  have hnot : ¬ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | Function.Bijective p}) r κ P := by
    intro hsym
    rw [isSymmetricMarkedPartition_iff_forall_identDistrib hmark] at hsym
    let τ : ℕ → ℕ := fun n => Equiv.swap (0 : ℕ) (1 : ℕ) n
    have hτ : Function.Bijective τ := (Equiv.swap (0 : ℕ) (1 : ℕ)).bijective
    let q : (ℕ × ℕ) → (ℕ × ℕ) := Prod.map τ τ
    have hq : q ∈ ((fun p : ℕ → ℕ => Prod.map p p) '' {p | Function.Bijective p}) :=
      ⟨τ, hτ, rfl⟩
    let t₀ : (ℕ × ℕ) × (ℕ × ℕ) := (((0 : ℕ), (1 : ℕ)), ((1 : ℕ), (1 : ℕ)))
    let Xq : Ω → ((ℕ × ℕ) × (ℕ × ℕ) → Prop) × ((ℕ × ℕ) → Unit) :=
      fun ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) => (r ω).r (q t.1) (q t.2)), fun i => κ (q i) ω)
    let X : Ω → ((ℕ × ℕ) × (ℕ × ℕ) → Prop) × ((ℕ × ℕ) → Unit) :=
      fun ω => ((fun t : (ℕ × ℕ) × (ℕ × ℕ) => (r ω).r t.1 t.2), fun i => κ i ω)
    have hdist : IdentDistrib Xq X P P := hsym q hq
    let u : (((ℕ × ℕ) × (ℕ × ℕ) → Prop) × ((ℕ × ℕ) → Unit)) → Prop := fun z => z.1 t₀
    have hu : Measurable u := (measurable_pi_apply t₀).comp measurable_fst
    have hdistu : IdentDistrib (u ∘ Xq) (u ∘ X) P P := hdist.comp hu
    have hmem := hdistu.measure_mem_eq (s := {True}) (measurableSet_singleton True)
    have hleft : (u ∘ Xq) ⁻¹' {True} = ∅ := by
      ext ω
      simp [u, Xq, t₀, q, τ, r, Prod.map]
    have hright : (u ∘ X) ⁻¹' {True} = Set.univ := by
      ext ω
      simp [u, X, t₀, r]
    rw [hleft, hright, measure_empty, measure_univ] at hmem
    exact zero_ne_one hmem
  exact ⟨hmark, hmono, hnot⟩

end MaxPartition

end Kallenberg.Internal.Exchangeability
