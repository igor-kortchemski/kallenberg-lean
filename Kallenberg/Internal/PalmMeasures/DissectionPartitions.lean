/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Data.Nat.Pairing

/-! # Auxiliary results: Dissection systems

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.CampbellMeasures`. -/

@[expose] public section

open Set Function MeasureTheory

namespace Kallenberg.Internal.PalmMeasures

/-! ### The cell that contains a point -/

section Cells

variable {S : Type*} [MeasurableSpace S] [Bornology S] {I : ℕ → ℕ → Set S}

/-- Two cells of the same level with a common point have the same index. -/
theorem dissectionSystem_index_unique (hI : IsDissectionSystem I) {n i j : ℕ} {s : S} (hi : s ∈ I n i) (hj : s ∈ I n j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.1 (hI.pairwise_disjoint n hne) hi hj

/-- Every point is in a cell of each level. -/
theorem exists_mem_dissectionSystem (hI : IsDissectionSystem I) (n : ℕ) (s : S) : ∃ j, s ∈ I n j :=
  Set.mem_iUnion.1 (hI.iUnion_eq_univ n ▸ Set.mem_univ s)

/-- A cell that meets a cell of a coarser level is contained in it. -/
theorem dissectionSystem_subset_of_le (hI : IsDissectionSystem I) {m n : ℕ} (hmn : m ≤ n) {i j : ℕ} {s : S} (hj : s ∈ I n j)
    (hi : s ∈ I m i) : I n j ⊆ I m i := by
  induction n, hmn using Nat.le_induction generalizing j with
  | base => rw [dissectionSystem_index_unique hI hj hi]
  | succ n _ ih =>
    obtain ⟨l, hl⟩ := hI.nested n j
    exact hl.trans (ih (hl hj))

/-- The index of the cell of level `n` that contains `s`. -/
noncomputable def dissectionCellIndex (hI : IsDissectionSystem I) (n : ℕ) (s : S) : ℕ := (exists_mem_dissectionSystem hI n s).choose

/-- The cell of index `dissectionCellIndex hI n s` contains `s`. -/
theorem mem_dissectionCellIndex (hI : IsDissectionSystem I) (n : ℕ) (s : S) : s ∈ I n (dissectionCellIndex hI n s) :=
  (exists_mem_dissectionSystem hI n s).choose_spec

/-- If `s` is in the cell `I n j`, then `j` is the index of the cell of level `n` that contains `s`.
-/
theorem dissectionCellIndex_eq_of_mem (hI : IsDissectionSystem I) {n j : ℕ} {s : S} (h : s ∈ I n j) : dissectionCellIndex hI n s = j :=
  dissectionSystem_index_unique hI (mem_dissectionCellIndex hI n s) h

end Cells

/-! ### Existence of a dissection system and separation of points -/

/-- A finite type structure on the finite partition at level `n`. -/
@[instance_reducible]
private noncomputable def partitionFintype (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (n : ℕ) : Fintype {A : Set S // A ∈ MeasurableSpace.countablePartition S n} :=
  (MeasurableSpace.finite_countablePartition S n).fintype

/-- The cardinality of the partition at level `n`. -/
private noncomputable def partitionCard (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (n : ℕ) : ℕ :=
  @Fintype.card _ (partitionFintype S n)

/-- A bijection between the partition at level `n` and `Fin (partitionCard S n)`. -/
private noncomputable def partitionEquiv (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (n : ℕ) :
    {A : Set S // A ∈ MeasurableSpace.countablePartition S n} ≃ Fin (partitionCard S n) :=
  @Fintype.equivFin _ (partitionFintype S n)

/-- An injective enumeration of the finite partition at level `n`, followed by empty sets. -/
private noncomputable def partitionEnum (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (n : ℕ) : ℕ → Set S :=
  fun i => if h : i < partitionCard S n then
    ((partitionEquiv S n).symm ⟨i, h⟩).1 else ∅

/-- The enumeration stays in the partition at level `n`. -/
private lemma partitionEnum_mem {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n i : ℕ} (hi : i < partitionCard S n) :
    partitionEnum S n i ∈ MeasurableSpace.countablePartition S n := by
  rw [partitionEnum]
  simp only [hi, ↓reduceDIte]
  exact ((partitionEquiv S n).symm ⟨i, hi⟩).2

/-- The enumeration is injective on the nonempty part of its range. -/
private lemma partitionEnum_eq_of_lt {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n i j : ℕ} (hi : i < partitionCard S n) (hj : j < partitionCard S n)
    (h : partitionEnum S n i = partitionEnum S n j) : i = j := by
  have hsub : (partitionEquiv S n).symm ⟨i, hi⟩ = (partitionEquiv S n).symm ⟨j, hj⟩ := by
    apply Subtype.ext
    rw [partitionEnum, partitionEnum] at h
    simpa only [hi, hj, ↓reduceDIte] using h
  have hfin : (⟨i, hi⟩ : Fin (partitionCard S n)) = ⟨j, hj⟩ :=
    (partitionEquiv S n).symm.injective hsub
  exact congrArg Fin.val hfin

/-- Every set of the partition at level `n` occurs in the enumeration. -/
private lemma exists_partitionEnum_eq {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n : ℕ} {A : Set S} (hA : A ∈ MeasurableSpace.countablePartition S n) :
    ∃ i, i < partitionCard S n ∧ partitionEnum S n i = A := by
  let x : {A : Set S // A ∈ MeasurableSpace.countablePartition S n} := ⟨A, hA⟩
  let i : ℕ := (partitionEquiv S n x).val
  have hi : i < partitionCard S n := (partitionEquiv S n x).isLt
  refine ⟨i, hi, ?_⟩
  have hfin : (⟨i, hi⟩ : Fin (partitionCard S n)) = partitionEquiv S n x := by
    ext
    rfl
  have hsub : (partitionEquiv S n).symm ⟨i, hi⟩ = x := by
    rw [hfin, Equiv.symm_apply_apply]
  rw [partitionEnum]
  simp only [hi, ↓reduceDIte]
  exact congrArg Subtype.val hsub

/-- The enumerated sets are measurable. -/
private lemma measurableSet_partitionEnum (S : Type*) [MeasurableSpace S] [StandardBorelSpace S]
    (n i : ℕ) : MeasurableSet (partitionEnum S n i) := by
  by_cases hi : i < partitionCard S n
  · exact MeasurableSpace.measurableSet_countablePartition n (partitionEnum_mem hi)
  · rw [partitionEnum]
    simp only [hi, ↓reduceDIte]
    exact MeasurableSet.empty

/-- If a shell has a larger index than a chosen exhaustion set, it is disjoint from it. -/
private lemma disjointed_seq_disjoint_seq_of_lt {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {m k : ℕ} (hmk : m < k) :
    Disjoint (LocalizedSpace.seq S m) (disjointed (LocalizedSpace.seq S) k) := by
  rw [Set.disjoint_left]
  intro x hxm hxk
  rw [disjointed_eq_inter_compl] at hxk
  have hxk' : x ∈ ⋂ j < k, (LocalizedSpace.seq S j)ᶜ := hxk.2
  simp only [Set.mem_iInter, Set.mem_compl_iff] at hxk'
  exact (hxk' m hmk) hxm

/-- A space with a dissection system is localized: the finite unions of the cells of level `0` give
the localizing sequence. -/
theorem localizedSpace_of_isDissectionSystem {S : Type*} [MeasurableSpace S] [Bornology S]
    {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I) : LocalizedSpace S := by
  classical
  refine ⟨fun m => ⋃ j ∈ Finset.range (m + 1), I 0 j, ?_, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨j, hj, hxj⟩ := hx
    have hlt : j < m + 1 := Finset.mem_range.mp hj
    exact ⟨j, Finset.mem_range.mpr (by omega), hxj⟩
  · intro m
    exact MeasurableSet.biUnion (Finset.countable_toSet _)
      (fun j _ => hI.measurableSet 0 j)
  · intro m
    exact (Bornology.isBounded_biUnion_finset (Finset.range (m + 1))).mpr
      (fun j _ => hI.isBounded 0 j)
  · intro B hB
    obtain ⟨J, hJ⟩ := hI.exists_finset_cover 0 B hB
    refine ⟨J.sup id, ?_⟩
    intro x hx
    have hx' := hJ hx
    simp only [Set.mem_iUnion] at hx' ⊢
    obtain ⟨j, hj, hxj⟩ := hx'
    have hle : j ≤ J.sup id := Finset.le_sup (f := id) hj
    exact ⟨j, Finset.mem_range.mpr (by omega), hxj⟩

/-- On a standard Borel space, the cells of a dissection system separate the points: two points
that are in the same cell at every level are equal. -/
theorem eq_of_mem_same_dissectionSystem_cell {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I)
    {s t : S} (h : ∀ n, ∃ j, s ∈ I n j ∧ t ∈ I n j) : s = t := by
  classical
  let gen : Set (Set S) := {A | ∃ n j, A = I n j}
  have hsep : MeasurableSpace.SeparatesPoints S := inferInstance
  have hsep_gen : @MeasurableSpace.SeparatesPoints S (MeasurableSpace.generateFrom gen) := by
    rw [hI.generateFrom_eq]
    exact hsep
  refine MeasurableSpace.separating_of_generateFrom gen s t ?_
  rintro A ⟨n, j, rfl⟩
  obtain ⟨k, hsk, htk⟩ := h n
  constructor
  · intro hsj
    rwa [dissectionSystem_index_unique hI hsj hsk]
  · intro htj
    rwa [dissectionSystem_index_unique hI htj htk]

/-- For a locally finite set of points and a finite subset, one
level isolates every point of the finite subset in its cell. The finite union of these cells
meets the set exactly in the finite subset. -/
theorem exists_dissectionSystem_finset_cells_inter_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I)
    {F : Set S} (hF : ∀ ⦃B : Set S⦄, Bornology.IsBounded B → (F ∩ B).Finite)
    (J : Finset S) (hJ : ↑J ⊆ F) :
    ∃ (n : ℕ) (K : Finset ℕ),
      (∀ x ∈ J, ∃ i ∈ K, x ∈ I n i ∧ F ∩ I n i = {x}) ∧
        (⋃ i ∈ K, I n i) ∩ F = (J : Set S) := by
  classical
  have hsep : ∀ x y : S, x ≠ y → ∃ n, ¬ ∃ j, x ∈ I n j ∧ y ∈ I n j := by
    intro x y hxy
    by_contra h
    have hsame : ∀ n, ∃ j, x ∈ I n j ∧ y ∈ I n j := by
      intro n
      by_contra hn
      exact h ⟨n, hn⟩
    exact hxy (eq_of_mem_same_dissectionSystem_cell hI hsame)
  let sepLevel : S → S → ℕ := fun x y =>
    if hxy : x = y then 0 else Classical.choose (hsep x y hxy)
  have hsepLevel : ∀ {x y : S}, x ≠ y →
      ¬ ∃ j, x ∈ I (sepLevel x y) j ∧ y ∈ I (sepLevel x y) j := by
    intro x y hxy
    have h' : sepLevel x y = Classical.choose (hsep x y hxy) := by
      simp [sepLevel, hxy]
    rw [h']
    exact Classical.choose_spec (hsep x y hxy)
  let B0 : Set S := ⋃ x ∈ J, I 0 (dissectionCellIndex hI 0 x)
  have hB0 : Bornology.IsBounded B0 :=
    (Bornology.isBounded_biUnion_finset J).mpr (fun x _ => hI.isBounded 0 _)
  have hF0 : (F ∩ B0).Finite := hF hB0
  let pairs : Finset (S × S) :=
    (J.product hF0.toFinset).filter (fun p => p.1 ≠ p.2)
  let N : ℕ := pairs.sup (fun p => sepLevel p.1 p.2)
  let K : Finset ℕ := J.image (fun x => dissectionCellIndex hI N x)
  have hisolate : ∀ x ∈ J, F ∩ I N (dissectionCellIndex hI N x) = {x} := by
    intro x hxJ
    have hxN : x ∈ I N (dissectionCellIndex hI N x) := mem_dissectionCellIndex hI N x
    ext y
    constructor
    · rintro ⟨hyF, hyN⟩
      have hy0 : y ∈ B0 := by
        have hsub := dissectionSystem_subset_of_le hI (Nat.zero_le N) hxN (mem_dissectionCellIndex hI _ x)
        exact Set.mem_iUnion₂.mpr ⟨x, hxJ, hsub hyN⟩
      have hyF0 : y ∈ hF0.toFinset := hF0.mem_toFinset.mpr ⟨hyF, hy0⟩
      by_contra hyx
      have hyx' : y ≠ x := by simpa using hyx
      have hpair : (x, y) ∈ pairs := by
        refine Finset.mem_filter.mpr ⟨?_, Ne.symm hyx'⟩
        exact Finset.mem_product.mpr ⟨hxJ, hyF0⟩
      have hle : sepLevel x y ≤ N := Finset.le_sup (f := fun p : S × S => sepLevel p.1 p.2) hpair
      have hsub := dissectionSystem_subset_of_le hI hle hxN (mem_dissectionCellIndex hI _ x)
      have hysep : y ∈ I (sepLevel x y) (dissectionCellIndex hI (sepLevel x y) x) := hsub hyN
      have hxsep : x ∈ I (sepLevel x y) (dissectionCellIndex hI (sepLevel x y) x) :=
        mem_dissectionCellIndex hI (sepLevel x y) x
      exact hsepLevel (Ne.symm hyx') ⟨dissectionCellIndex hI (sepLevel x y) x, hxsep, hysep⟩
    · rintro rfl
      exact ⟨hJ hxJ, hxN⟩
  refine ⟨N, K, ?_, ?_⟩
  · intro x hxJ
    refine ⟨dissectionCellIndex hI N x, Finset.mem_image.mpr ⟨x, hxJ, rfl⟩, ?_, hisolate x hxJ⟩
    exact mem_dissectionCellIndex hI N x
  · ext y
    constructor
    · rintro ⟨hyU, hyF⟩
      simp only [Set.mem_iUnion] at hyU
      obtain ⟨i, hiK, hycell⟩ := hyU
      obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp hiK
      have hyEq : y ∈ F ∩ I N (dissectionCellIndex hI N x) := ⟨hyF, hycell⟩
      rw [hisolate x hxJ] at hyEq
      have hyx : y = x := by simpa using hyEq
      simpa [hyx] using hxJ
    · intro hyJ
      have hyJ' : y ∈ J := hyJ
      have hyF : y ∈ F := hJ hyJ'
      have hycell : y ∈ I N (dissectionCellIndex hI N y) := mem_dissectionCellIndex hI N y
      have hyU : y ∈ ⋃ i ∈ K, I N i :=
        Set.mem_iUnion₂.mpr ⟨dissectionCellIndex hI N y,
          Finset.mem_image.mpr ⟨y, hyJ', rfl⟩, hycell⟩
      exact ⟨hyU, hyF⟩

/-- Check of `IsDissectionSystem`, [kallenberg2021], Chapter 1: a localized Borel space has a
dissection system. -/
theorem exists_isDissectionSystem {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] :
    ∃ I : ℕ → ℕ → Set S, IsDissectionSystem I := by
  classical
  let D : ℕ → Set S := disjointed (LocalizedSpace.seq S)
  let I : ℕ → ℕ → Set S := fun n j =>
    D (Nat.unpair j).1 ∩ partitionEnum S n (Nat.unpair j).2
  have hD_measurable : ∀ k : ℕ, MeasurableSet (D k) :=
    fun k => MeasurableSet.disjointed LocalizedSpace.measurableSet_seq k
  have hD_bounded : ∀ k : ℕ, Bornology.IsBounded (D k) :=
    fun k => (LocalizedSpace.isBounded_seq k).subset (disjointed_subset _ k)
  have hD_iUnion : ⋃ k, D k = Set.univ := by
    change ⋃ k, disjointed (LocalizedSpace.seq S) k = Set.univ
    rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
  have hmeas : ∀ n j, MeasurableSet (I n j) := by
    intro n j
    exact (hD_measurable (Nat.unpair j).1).inter
      (measurableSet_partitionEnum S n (Nat.unpair j).2)
  have hbound : ∀ n j, Bornology.IsBounded (I n j) := by
    intro n j
    exact (hD_bounded (Nat.unpair j).1).subset Set.inter_subset_left
  have hdisj : ∀ n, Pairwise (Function.onFun Disjoint (I n)) := by
    intro n j j' hjj'
    change Disjoint (I n j) (I n j')
    let k := (Nat.unpair j).1
    let i := (Nat.unpair j).2
    let k' := (Nat.unpair j').1
    let i' := (Nat.unpair j').2
    by_cases hkk' : k = k'
    · have hii' : i ≠ i' := by
        intro hii
        apply hjj'
        have hj : j = Nat.pair k i := (Nat.pair_unpair j).symm
        have hj' : j' = Nat.pair k' i' := (Nat.pair_unpair j').symm
        rw [hj, hj', hkk', hii]
      by_cases hi : i < partitionCard S n
      · by_cases hi' : i' < partitionCard S n
        · have hmem : partitionEnum S n i ∈ MeasurableSpace.countablePartition S n :=
            partitionEnum_mem hi
          have hmem' : partitionEnum S n i' ∈ MeasurableSpace.countablePartition S n :=
            partitionEnum_mem hi'
          have hneq : partitionEnum S n i ≠ partitionEnum S n i' := by
            intro heq
            exact hii' (partitionEnum_eq_of_lt hi hi' heq)
          exact (MeasurableSpace.disjoint_countablePartition hmem hmem' hneq).mono
            Set.inter_subset_right Set.inter_subset_right
        · have hempty : partitionEnum S n i' = ∅ := by
            rw [partitionEnum]
            simp only [hi', ↓reduceDIte]
          have hcell : I n j' = ∅ := by
            simp only [I, D, i', hempty, Set.inter_empty]
          rw [hcell]
          simp
      · have hempty : partitionEnum S n i = ∅ := by
          rw [partitionEnum]
          simp only [hi, ↓reduceDIte]
        have hcell : I n j = ∅ := by
          simp only [I, D, i, hempty, Set.inter_empty]
        rw [hcell]
        simp
    · have hkk'_ne : k ≠ k' := hkk'
      have hshell : Disjoint (D k) (D k') :=
        (disjoint_disjointed (LocalizedSpace.seq S)) hkk'_ne
      exact hshell.mono Set.inter_subset_left Set.inter_subset_left
  have hcover : ∀ n, ⋃ j, I n j = Set.univ := by
    intro n
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hxK : x ∈ ⋃ k, D k := by
      rw [hD_iUnion]
      exact Set.mem_univ x
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxK
    have hxP : x ∈ ⋃₀ MeasurableSpace.countablePartition S n := by
      rw [MeasurableSpace.sUnion_countablePartition]
      exact Set.mem_univ x
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hxP
    obtain ⟨i, -, hAi⟩ := exists_partitionEnum_eq hA
    refine ⟨Nat.pair k i, ?_⟩
    simp only [I, D]
    rw [Nat.unpair_pair]
    exact ⟨hxk, by simpa only [hAi] using hxA⟩
  have hnested : ∀ n j, ∃ i, I (n + 1) j ⊆ I n i := by
    intro n j
    let k := (Nat.unpair j).1
    let a := (Nat.unpair j).2
    by_cases ha : a < partitionCard S (n + 1)
    · have hA : partitionEnum S (n + 1) a ∈ MeasurableSpace.countablePartition S (n + 1) :=
        partitionEnum_mem ha
      rw [MeasurableSpace.countablePartition, memPartition_succ] at hA
      obtain ⟨u, hu, hAu⟩ := hA
      have hAu' : partitionEnum S (n + 1) a ⊆ u := by
        rcases hAu with hEq | hEq
        · rw [hEq]
          exact Set.inter_subset_left
        · rw [hEq]
          exact Set.sdiff_subset
      have hup : u ∈ MeasurableSpace.countablePartition S n := by
        simpa only [MeasurableSpace.countablePartition] using hu
      obtain ⟨i, -, hui⟩ := exists_partitionEnum_eq hup
      refine ⟨Nat.pair k i, ?_⟩
      intro x hx
      simp only [I, D] at hx ⊢
      have hpair : Nat.pair k a = j := Nat.pair_unpair j
      rw [← hpair, Nat.unpair_pair] at hx
      rw [Nat.unpair_pair]
      refine ⟨hx.1, ?_⟩
      rw [hui]
      exact hAu' hx.2
    · have hempty : partitionEnum S (n + 1) a = ∅ := by
        rw [partitionEnum]
        simp only [ha, ↓reduceDIte]
      refine ⟨0, ?_⟩
      intro x hx
      simp only [I, D] at hx
      have hx2 : x ∈ partitionEnum S (n + 1) a := hx.2
      rw [hempty] at hx2
      cases hx2
  have hgen : MeasurableSpace.generateFrom {A : Set S | ∃ n j, A = I n j} =
      ‹MeasurableSpace S› := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨n, j, rfl⟩
      exact hmeas n j
    · rw [← MeasurableSpace.generateFrom_iUnion_countablePartition S]
      refine MeasurableSpace.generateFrom_le ?_
      intro A hA
      simp only [Set.mem_iUnion] at hA
      obtain ⟨n, hA⟩ := hA
      obtain ⟨i, -, hAi⟩ := exists_partitionEnum_eq hA
      have hAeq : A = ⋃ k, I n (Nat.pair k i) := by
        ext x
        constructor
        · intro hxA
          have hxK : x ∈ ⋃ k, D k := by
            rw [hD_iUnion]
            exact Set.mem_univ x
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxK
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          simp only [I, D]
          rw [Nat.unpair_pair]
          exact ⟨hxk, by simpa only [hAi] using hxA⟩
        · intro hxU
          rw [Set.mem_iUnion] at hxU
          obtain ⟨k, hk⟩ := hxU
          have hk' : x ∈ D k ∩ partitionEnum S n i := by simpa only [I, Nat.unpair_pair] using hk
          simpa only [hAi] using hk'.2
      rw [hAeq]
      exact MeasurableSet.iUnion fun k =>
        MeasurableSpace.measurableSet_generateFrom ⟨n, Nat.pair k i, rfl⟩
  have hfincover : ∀ n B, Bornology.IsBounded B → ∃ J : Finset ℕ, B ⊆ ⋃ j ∈ J, I n j := by
    intro n B hB
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hB
    let J : Finset ℕ := (Finset.range (m + 1)).biUnion fun k =>
      (Finset.range (partitionCard S n)).image fun i => Nat.pair k i
    refine ⟨J, ?_⟩
    intro x hxB
    have hxK : x ∈ LocalizedSpace.seq S m := hm hxB
    have hxU : x ∈ ⋃ k, D k := by
      rw [hD_iUnion]
      exact Set.mem_univ x
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    have hkm : k ≤ m := by
      by_contra hnot
      have hmk : m < k := by omega
      have hdisj : Disjoint (LocalizedSpace.seq S m) (disjointed (LocalizedSpace.seq S) k) :=
        disjointed_seq_disjoint_seq_of_lt (S := S) hmk
      exact Set.disjoint_left.mp hdisj hxK hxk
    have hxP : x ∈ ⋃₀ MeasurableSpace.countablePartition S n := by
      rw [MeasurableSpace.sUnion_countablePartition]
      exact Set.mem_univ x
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hxP
    obtain ⟨i, hi, hAi⟩ := exists_partitionEnum_eq hA
    have hjJ : Nat.pair k i ∈ J := by
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨Nat.pair k i, hjJ, ?_⟩
    simp only [I, D]
    rw [Nat.unpair_pair]
    exact ⟨hxk, by simpa only [hAi] using hxA⟩
  refine ⟨I, ?_⟩
  exact {
    measurableSet := hmeas
    isBounded := hbound
    pairwise_disjoint := hdisj
    iUnion_eq_univ := hcover
    nested := hnested
    generateFrom_eq := hgen
    exists_finset_cover := hfincover }

end Kallenberg.Internal.PalmMeasures
