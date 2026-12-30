/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: checks of joint and separate exchangeability; invariance under injections

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArraySymmetry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

section PermutationChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {T : Type*} {S : Type*}
  [MeasurableSpace S] {d : ℕ∞}

/-- Check of `IsJointlyExchangeable`: the array has the same law after every permutation of `T`. -/
theorem isJointlyExchangeable_iff_forall_perm {X : TupleIndex T d → Ω → S} :
    IsJointlyExchangeable X P ↔
      ∀ p : Equiv.Perm T,
        IdentDistrib (fun ω k ↦ X (k.map p.toEmbedding) ω) (fun ω k ↦ X k ω) P P := by
  have hid : id ∈ Set.range (fun (p : Equiv.Perm T) (k : TupleIndex T d) ↦ k.map p.toEmbedding) := by
    refine ⟨Equiv.refl T, ?_⟩
    funext k
    cases k with
    | mk _ _ _ => rfl
  unfold IsJointlyExchangeable
  rw [isInvariantInLaw_iff_of_id_mem hid, Set.forall_mem_range]

/-- Comparison of `IsJointlyExchangeable` with `IsExchangeable`, for the sequences of one index: if
`X` is jointly exchangeable, the family `(X_{(t)})_t` is exchangeable. -/
theorem isExchangeable_of_isJointlyExchangeable
    {X : TupleIndex T (1 : ℕ) → Ω → S} (hX : IsJointlyExchangeable X P) :
    IsExchangeable (fun t : T ↦ X ⟨1, le_rfl, ⟨fun _ ↦ t, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩) P := by
  let single : T → TupleIndex T (1 : ℕ) := fun t ↦
    ⟨1, le_rfl, ⟨fun _ ↦ t, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hsingle : ∀ (π : Equiv.Perm T) (t : T),
      (single t).map π.toEmbedding = single (π t) := by
    intro π t
    rfl
  unfold IsExchangeable
  intro f hf g hg
  rcases hf with ⟨π, rfl⟩
  rcases hg with ⟨τ, rfl⟩
  have hπ : IdentDistrib (fun ω (k : TupleIndex T (1 : ℕ)) ↦ X (k.map π.toEmbedding) ω)
      (fun ω (k : TupleIndex T (1 : ℕ)) ↦ X k ω) P P :=
    (isJointlyExchangeable_iff_forall_perm (X := X) (P := P) (d := (1 : ℕ))).mp hX π
  have hτ : IdentDistrib (fun ω (k : TupleIndex T (1 : ℕ)) ↦ X (k.map τ.toEmbedding) ω)
      (fun ω (k : TupleIndex T (1 : ℕ)) ↦ X k ω) P P :=
    (isJointlyExchangeable_iff_forall_perm (X := X) (P := P) (d := (1 : ℕ))).mp hX τ
  have hπτ := hπ.trans hτ.symm
  let proj : (TupleIndex T (1 : ℕ) → S) → (T → S) := fun x t ↦ x (single t)
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_pi_apply (single t)
  have hcomp := hπτ.comp hproj
  simpa [Function.comp_def, proj, hsingle] using hcomp

/-- Comparison of `IsSeparatelyExchangeable`, for two coordinates, with the invariance of an array
on `T × T` under pairs of permutations. -/
theorem isSeparatelyExchangeable_fin_two_iff_isInvariantInLaw {X : T × T → Ω → S} :
    IsSeparatelyExchangeable (fun k : Fin 2 → T ↦ X (k 0, k 1)) P ↔
      IsInvariantInLaw X
        (Set.range fun (p : Equiv.Perm T × Equiv.Perm T) (t : T × T) ↦ (p.1 t.1, p.2 t.2)) P := by
  let Y : (Fin 2 → T) → Ω → S := fun k ω ↦ X (k 0, k 1) ω
  let toPair : (Fin 2 → T) → T × T := fun k ↦ (k 0, k 1)
  let toVec : T × T → (Fin 2 → T) := fun t i ↦ if i = 0 then t.1 else t.2
  let Phi : ((T × T) → S) → ((Fin 2 → T) → S) := fun y k ↦ y (toPair k)
  let Psi : ((Fin 2 → T) → S) → ((T × T) → S) := fun x t ↦ x (toVec t)
  have hPhi : Measurable Phi := by
    rw [measurable_pi_iff]
    intro k
    exact measurable_pi_apply (toPair k)
  have hPsi : Measurable Psi := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_pi_apply (toVec t)
  have hidY : id ∈ Set.range
      (fun (p : Fin 2 → Equiv.Perm T) (k : Fin 2 → T) (i : Fin 2) ↦ p i (k i)) := by
    refine ⟨fun _ ↦ Equiv.refl T, ?_⟩
    funext k i
    rfl
  have hidX : id ∈ Set.range
      (fun (p : Equiv.Perm T × Equiv.Perm T) (t : T × T) ↦ (p.1 t.1, p.2 t.2)) := by
    refine ⟨(Equiv.refl T, Equiv.refl T), ?_⟩
    funext t
    rfl
  unfold IsSeparatelyExchangeable
  rw [isInvariantInLaw_iff_of_id_mem hidY, isInvariantInLaw_iff_of_id_mem hidX]
  constructor
  · intro hL q hq
    rcases hq with ⟨p, rfl⟩
    let fam : Fin 2 → Equiv.Perm T := fun i ↦ if i = 0 then p.1 else p.2
    have hfam : (fun (k : Fin 2 → T) (i : Fin 2) ↦ fam i (k i)) ∈ Set.range
        (fun (p : Fin 2 → Equiv.Perm T) (k : Fin 2 → T) (i : Fin 2) ↦ p i (k i)) :=
      ⟨fam, rfl⟩
    have h := (hL (fun k i ↦ fam i (k i)) hfam).comp hPsi
    simpa [Function.comp_def, Psi, toVec, Y, fam] using h
  · intro hR f hf
    rcases hf with ⟨p, rfl⟩
    let q : Equiv.Perm T × Equiv.Perm T := (p 0, p 1)
    have hq : (fun (t : T × T) ↦ (q.1 t.1, q.2 t.2)) ∈ Set.range
        (fun (p : Equiv.Perm T × Equiv.Perm T) (t : T × T) ↦ (p.1 t.1, p.2 t.2)) :=
      ⟨q, rfl⟩
    have h := (hR (fun t : T × T ↦ (q.1 t.1, q.2 t.2)) hq).comp hPhi
    simpa [Function.comp_def, Phi, toPair, Y, q] using h

/-- [kallenberg2021], before Theorem 28.1: a separately exchangeable array is jointly exchangeable.
Here the array is restricted to the sequences of `n` distinct indices, for `ι = Fin n`. -/
theorem isInvariantInLaw_embedding_of_isSeparatelyExchangeable {n : ℕ}
    {X : (Fin n → T) → Ω → S} (hX : IsSeparatelyExchangeable X P) :
    IsInvariantInLaw (fun k : Fin n ↪ T ↦ X k)
      (Set.range fun (p : Equiv.Perm T) (k : Fin n ↪ T) ↦ k.trans p.toEmbedding) P := by
  unfold IsSeparatelyExchangeable at hX
  unfold IsInvariantInLaw
  intro f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  have hp : (fun (k : Fin n → T) (i : Fin n) ↦ p (k i)) ∈ Set.range
      (fun (p : Fin n → Equiv.Perm T) (k : Fin n → T) (i : Fin n) ↦ p i (k i)) :=
    ⟨fun _ ↦ p, rfl⟩
  have hq : (fun (k : Fin n → T) (i : Fin n) ↦ q (k i)) ∈ Set.range
      (fun (p : Fin n → Equiv.Perm T) (k : Fin n → T) (i : Fin n) ↦ p i (k i)) :=
    ⟨fun _ ↦ q, rfl⟩
  let proj : ((Fin n → T) → S) → ((Fin n ↪ T) → S) := fun x k ↦ x k
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro k
    exact measurable_pi_apply (k : Fin n → T)
  have hdist := (hX (fun k i ↦ p (k i)) hp (fun k i ↦ q (k i)) hq).comp hproj
  simpa [Function.comp_def, proj] using hdist

/-- A jointly exchangeable array has the same law when its tuple indices are mapped by any two
injections. -/
theorem identDistrib_map_of_isJointlyExchangeable [IsProbabilityMeasure P] {T' : Type*}
    {X : TupleIndex T d → Ω → S} (hXm : ∀ k, Measurable (X k))
    (hX : IsJointlyExchangeable X P) (p q : T' ↪ T) :
    IdentDistrib (fun ω (k : TupleIndex T' d) ↦ X (k.map p) ω)
      (fun ω (k : TupleIndex T' d) ↦ X (k.map q) ω) P P := by
  classical
  have hFp : AEMeasurable (fun ω (k : TupleIndex T' d) ↦ X (k.map p) ω) P :=
    (measurable_pi_iff.mpr (fun (k : TupleIndex T' d) ↦ hXm (k.map p))).aemeasurable
  have hFq : AEMeasurable (fun ω (k : TupleIndex T' d) ↦ X (k.map q) ω) P :=
    (measurable_pi_iff.mpr (fun (k : TupleIndex T' d) ↦ hXm (k.map q))).aemeasurable
  rw [identDistrib_iff_forall_finset_identDistrib hFp hFq]
  intro K
  let F : Finset T' := K.biUnion fun k : TupleIndex T' d ↦
    (Finset.univ : Finset (Fin k.length)).map k.toEmbedding
  have h_exists : ∃ π : Equiv.Perm T, ∀ t : F, π (p (t : T')) = q (t : T') := by
    refine Equiv.Perm.exists_extending_pair
      (fun t : F ↦ p (t : T')) (fun t : F ↦ q (t : T')) ?_ ?_
    · exact p.injective.comp Subtype.val_injective
    · exact q.injective.comp Subtype.val_injective
  obtain ⟨π, hπ⟩ := h_exists
  have hmemF : ∀ (k : TupleIndex T' d), k ∈ K → ∀ i : Fin k.length, k.toEmbedding i ∈ F := by
    intro k hk i
    simp only [F, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨k, hk, i, rfl⟩
  have hmap : ∀ k : TupleIndex T' d, k ∈ K →
      (k.map p).map π.toEmbedding = k.map q := by
    intro k hk
    cases k with
    | mk n hn e =>
      have hm : ∀ i : Fin n, e i ∈ F := fun i ↦ hmemF ⟨n, hn, e⟩ hk i
      simp only [TupleIndex.map]
      congr 1
      apply Function.Embedding.ext
      intro i
      exact hπ ⟨e i, hm i⟩
  have hπdist := (isJointlyExchangeable_iff_forall_perm (X := X) (P := P) (d := d)).mp hX π
  let proj : (TupleIndex T d → S) → (K → S) := fun x k ↦ x ((k : TupleIndex T' d).map p)
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro k
    exact measurable_pi_apply ((k : TupleIndex T' d).map p)
  have hcomp := hπdist.comp hproj
  have hfun1 : (proj ∘ (fun ω (k : TupleIndex T d) ↦ X (k.map π.toEmbedding) ω)) =
      (fun ω (k : K) ↦ X (k.1.map q) ω) := by
    funext ω k
    simp [proj, hmap k.1 k.2]
  have hfun2 : (proj ∘ (fun ω (k : TupleIndex T d) ↦ X k ω)) =
      (fun ω (k : K) ↦ X (k.1.map p) ω) := by
    funext ω k
    rfl
  rw [hfun1, hfun2] at hcomp
  exact hcomp.symm

/-- A separately exchangeable array has the same law when each coordinate is mapped by one of two
families of injections. -/
theorem identDistrib_map_of_isSeparatelyExchangeable [IsProbabilityMeasure P] {ι T' : Type*}
    {X : (ι → T) → Ω → S} (hXm : ∀ k, Measurable (X k))
    (hX : IsSeparatelyExchangeable X P) (p q : ι → (T' ↪ T)) :
    IdentDistrib (fun ω (k : ι → T') ↦ X (fun i ↦ p i (k i)) ω)
      (fun ω (k : ι → T') ↦ X (fun i ↦ q i (k i)) ω) P P := by
  classical
  have hFp : AEMeasurable (fun ω (k : ι → T') ↦ X (fun i ↦ p i (k i)) ω) P :=
    (measurable_pi_iff.mpr (fun (k : ι → T') ↦ hXm (fun i ↦ p i (k i)))).aemeasurable
  have hFq : AEMeasurable (fun ω (k : ι → T') ↦ X (fun i ↦ q i (k i)) ω) P :=
    (measurable_pi_iff.mpr (fun (k : ι → T') ↦ hXm (fun i ↦ q i (k i)))).aemeasurable
  rw [identDistrib_iff_forall_finset_identDistrib hFp hFq]
  intro K
  let comps : ι → Finset T' := fun i ↦ K.image fun k : ι → T' ↦ k i
  have h_exists : ∀ i : ι, ∃ τ : Equiv.Perm T, ∀ t : comps i, τ (p i (t : T')) = q i (t : T') := by
    intro i
    refine Equiv.Perm.exists_extending_pair
      (fun t : comps i ↦ p i (t : T')) (fun t : comps i ↦ q i (t : T')) ?_ ?_
    · exact (p i).injective.comp Subtype.val_injective
    · exact (q i).injective.comp Subtype.val_injective
  choose τ hτ using h_exists
  have hmap : ∀ k : ι → T', k ∈ K →
      (fun i ↦ τ i (p i (k i))) = (fun i ↦ q i (k i)) := by
    intro k hk
    funext i
    exact hτ i ⟨k i, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
  unfold IsSeparatelyExchangeable at hX
  have hid : id ∈ Set.range
      (fun (p : ι → Equiv.Perm T) (k : ι → T) (i : ι) ↦ p i (k i)) := by
    refine ⟨fun _ ↦ Equiv.refl T, ?_⟩
    funext k i
    rfl
  have hτmem : (fun (k : ι → T) (i : ι) ↦ τ i (k i)) ∈ Set.range
      (fun (p : ι → Equiv.Perm T) (k : ι → T) (i : ι) ↦ p i (k i)) :=
    ⟨τ, rfl⟩
  have hτdist : IdentDistrib (fun ω (k : ι → T) ↦ X (fun i ↦ τ i (k i)) ω)
      (fun ω (k : ι → T) ↦ X k ω) P P :=
    (isInvariantInLaw_iff_of_id_mem hid).mp hX (fun k i ↦ τ i (k i)) hτmem
  let proj : ((ι → T) → S) → (K → S) := fun x k ↦ x (fun i ↦ p i (k.1 i))
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro k
    exact measurable_pi_apply (fun i ↦ p i (k.1 i))
  have hcomp := hτdist.comp hproj
  have hfun1 : (proj ∘ (fun ω (k : ι → T) ↦ X (fun i ↦ τ i (k i)) ω)) =
      (fun ω (k : K) ↦ X (fun i ↦ q i (k.1 i)) ω) := by
    funext ω k
    simp [proj, hmap k.1 k.2]
  have hfun2 : (proj ∘ (fun ω (k : ι → T) ↦ X k ω)) =
      (fun ω (k : K) ↦ X (fun i ↦ p i (k.1 i)) ω) := by
    funext ω k
    rfl
  rw [hfun1, hfun2] at hcomp
  exact hcomp.symm

end PermutationChecks

end Kallenberg.Internal.Exchangeability
