/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions

/-! # Auxiliary results: Projective limits of compact sets (A6.4)

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

section ProjectiveLimits

variable {S : ℕ → Type*} [∀ n, TopologicalSpace (S n)] [∀ n, T2Space (S n)]

omit [∀ n, TopologicalSpace (S n)] [∀ n, T2Space (S n)] in
/-- If a sequence lies in the projective limit of sets `K n`, then each coordinate `i` lies in the
image of `K i` under evaluation at the last index `i`. -/
theorem iInter_preimage_frestrictLe_subset_pi {K : ∀ n, Set (∀ i : Finset.Iic n, S i)} :
    (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) ⊆
      Set.pi Set.univ (fun i ↦
        (fun z : (∀ j : Finset.Iic i, S j) ↦ z ⟨i, Finset.mem_Iic.2 le_rfl⟩) '' K i) := by
  intro x hx i _
  rw [Set.mem_iInter] at hx
  exact ⟨Preorder.frestrictLe (π := S) i x, hx i, rfl⟩

omit [∀ n, T2Space (S n)] in
/-- Every point of an open set `G` in the product has a basic open neighbourhood of the form
`π_n ⁻¹' V ⊆ G`, depending on the first `n + 1` coordinates. -/
theorem exists_isOpen_frestrictLe_preimage_subset {G : Set (∀ n, S n)} (hG : IsOpen G) {x : ∀ n, S n}
    (hx : x ∈ G) :
    ∃ (n : ℕ) (V : Set (∀ i : Finset.Iic n, S i)), IsOpen V ∧
      Preorder.frestrictLe (π := S) n x ∈ V ∧ Preorder.frestrictLe (π := S) n ⁻¹' V ⊆ G := by
  classical
  obtain ⟨I, u, hIu, hIuG⟩ := (isOpen_pi_iff.mp hG) x hx
  let n : ℕ := I.sup id
  let v : (i : Finset.Iic n) → Set (S i) := fun i => if (i : ℕ) ∈ I then u i else Set.univ
  refine ⟨n, Set.pi Set.univ v, ?_, ?_, ?_⟩
  · exact isOpen_set_pi Set.finite_univ (fun i _ => by
      by_cases hi : (i : ℕ) ∈ I
      · simpa [v, hi] using (hIu (i : ℕ) hi).1
      · simp [v, hi])
  · intro i _
    by_cases hi : (i : ℕ) ∈ I
    · simpa [v, hi, Preorder.frestrictLe_apply] using (hIu (i : ℕ) hi).2
    · simp [v, hi]
  · intro y hy
    apply hIuG
    intro i hi
    have hiI : i ∈ I := Finset.mem_coe.mp hi
    have hin : i ≤ n := Finset.le_sup (f := id) hiI
    let j : Finset.Iic n := ⟨i, Finset.mem_Iic.2 hin⟩
    have hyj : (Preorder.frestrictLe (π := S) n y) j ∈ v j := hy j (Set.mem_univ j)
    simpa [v, j, hiI, Preorder.frestrictLe_apply] using hyj

/-- [kallenberg2021], Lemma A6.4: let `K n` be nonempty compact subsets of `S 0 × ⋯ × S n` such that
the projection of `K n` on the first `m + 1` coordinates is contained in `K m`, for `m ≤ n`. Then
the set of the sequences whose first `n + 1` coordinates are in `K n`, for every `n`, is nonempty
and compact. The spaces are Hausdorff, for instance metric; the space `S n` is `S_{n+1}` in the
book. -/
theorem nonempty_and_isCompact_iInter_preimage_frestrictLe {K : ∀ n, Set (∀ i : Finset.Iic n, S i)}
    (hK : ∀ n, IsCompact (K n)) (hK' : ∀ n, (K n).Nonempty)
    (hKproj : ∀ (m n : ℕ) (hmn : m ≤ n), Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn) (K n) (K m)) :
    (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n).Nonempty ∧
      IsCompact (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) := by
  classical
  let C : ∀ n, Set (S n) := fun n =>
    (fun z : (∀ i : Finset.Iic n, S i) ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩) '' K n
  have hCcompact : ∀ n, IsCompact (C n) := fun n =>
    (hK n).image (continuous_apply _)
  have hCne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨z, hz⟩ := hK' n
    exact ⟨z ⟨n, Finset.mem_Iic.2 le_rfl⟩, z, hz, rfl⟩
  have hcont : ∀ n, Continuous (Preorder.frestrictLe (π := S) n) := by
    intro n
    exact continuous_pi (fun i : Finset.Iic n => continuous_apply (i : ℕ))
  have hLclosed : IsClosed (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) :=
    isClosed_iInter fun n => (hK n).isClosed.preimage (hcont n)
  have hLsub : (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) ⊆ Set.pi Set.univ C :=
    iInter_preimage_frestrictLe_subset_pi
  have hpiCompact : IsCompact (Set.pi Set.univ C) := isCompact_univ_pi hCcompact
  have hcompact : IsCompact (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) :=
    hpiCompact.of_isClosed_subset hLclosed hLsub
  let D : ℕ → Set (∀ n, S n) := fun n =>
    Set.pi Set.univ C ∩ Preorder.frestrictLe (π := S) n ⁻¹' K n
  have hDclosed : ∀ n, IsClosed (D n) := fun n =>
    (isClosed_set_pi (fun i _ => (hCcompact i).isClosed)).inter
      ((hK n).isClosed.preimage (hcont n))
  have hDanti : ∀ n, D (n + 1) ⊆ D n := by
    intro n x hx
    refine ⟨hx.1, ?_⟩
    have hxK : Preorder.frestrictLe (π := S) (n + 1) x ∈ K (n + 1) := hx.2
    have hproj : Preorder.frestrictLe₂ (π := S) (Nat.le_succ n)
        (Preorder.frestrictLe (π := S) (n + 1) x) ∈ K n :=
      hKproj n (n + 1) (Nat.le_succ n) hxK
    exact hproj
  have hDne : ∀ n, (D n).Nonempty := by
    intro n
    obtain ⟨z, hz⟩ := hK' n
    let x : ∀ i, S i := fun i =>
      if h : i ≤ n then z ⟨i, Finset.mem_Iic.2 h⟩ else (hCne i).some
    have hxK : Preorder.frestrictLe (π := S) n x ∈ K n := by
      have hx_eq : Preorder.frestrictLe (π := S) n x = z := by
        funext i
        change (if h : (i : ℕ) ≤ n then z ⟨i, Finset.mem_Iic.2 h⟩ else (hCne i).some) = z i
        rw [dite_eq_left (Finset.mem_Iic.mp i.2)]
      rwa [hx_eq]
    have hxC : x ∈ Set.pi Set.univ C := by
      intro i _
      by_cases h : i ≤ n
      · have hx_eq : x i = z ⟨i, Finset.mem_Iic.2 h⟩ := by simp [x, h]
        rw [hx_eq]
        refine ⟨Preorder.frestrictLe₂ (π := S) h z, hKproj i n h hz, ?_⟩
        rfl
      · have hx_eq : x i = (hCne i).some := by simp [x, h]
        rw [hx_eq]
        exact (hCne i).some_mem
    exact ⟨x, hxC, hxK⟩
  have hD0compact : IsCompact (D 0) :=
    hpiCompact.of_isClosed_subset (hDclosed 0) Set.inter_subset_left
  have hDinter : (⋂ n, D n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hDanti hDne hD0compact hDclosed
  have hne : (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n).Nonempty := by
    obtain ⟨x, hx⟩ := hDinter
    rw [Set.mem_iInter] at hx
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter]
    intro n
    exact (hx n).2
  exact ⟨hne, hcompact⟩

omit [∀ n, T2Space (S n)] in
/-- If `x` lies in the projective limit of sets `K n`, each contained in the closure of the
projection of `A`, then `x` lies in the closure of `A`. -/
theorem mem_closure_of_mem_iInter_preimage_frestrictLe {A : Set (∀ n, S n)}
    {K : ∀ n, Set (∀ i : Finset.Iic n, S i)}
    (hKA : ∀ n, K n ⊆ closure (Preorder.frestrictLe (π := S) n '' A))
    {x : ∀ n, S n} (hx : x ∈ ⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) :
    x ∈ closure A := by
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨n, V, hVopen, hxV, hVO⟩ := exists_isOpen_frestrictLe_preimage_subset hO hxO
  rw [Set.mem_iInter] at hx
  have hxKn : Preorder.frestrictLe (π := S) n x ∈ K n := hx n
  have hcl : Preorder.frestrictLe (π := S) n x ∈ closure (Preorder.frestrictLe (π := S) n '' A) :=
    hKA n hxKn
  obtain ⟨y, hyV, ⟨a, haA, hpa⟩⟩ := (mem_closure_iff.mp hcl) V hVopen hxV
  refine ⟨a, hVO ?_, haA⟩
  rw [Set.mem_preimage, hpa]
  exact hyV

/-- Under the hypotheses of [kallenberg2021], Lemma A6.4, if each `K n` is contained in the closure
of the projection of `A`, then the projective limit meets `closure A`. -/
theorem nonempty_iInter_preimage_frestrictLe_inter_closure {A : Set (∀ n, S n)}
    {K : ∀ n, Set (∀ i : Finset.Iic n, S i)} (hK : ∀ n, IsCompact (K n))
    (hK' : ∀ n, (K n).Nonempty)
    (hKproj : ∀ (m n : ℕ) (hmn : m ≤ n), Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn) (K n) (K m))
    (hKA : ∀ n, K n ⊆ closure (Preorder.frestrictLe (π := S) n '' A)) :
    ((⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) ∩ closure A).Nonempty := by
  obtain ⟨x, hx⟩ := (nonempty_and_isCompact_iInter_preimage_frestrictLe hK hK' hKproj).1
  exact ⟨x, hx, mem_closure_of_mem_iInter_preimage_frestrictLe hKA hx⟩

/-- Closed-set form of `nonempty_iInter_preimage_frestrictLe_inter_closure`: if `A` is closed and
each `K n` is contained in the closure of the projection of `A`, then the projective limit meets
`A`. -/
theorem nonempty_iInter_preimage_frestrictLe_inter_of_isClosed {A : Set (∀ n, S n)} (hA : IsClosed A)
    {K : ∀ n, Set (∀ i : Finset.Iic n, S i)} (hK : ∀ n, IsCompact (K n))
    (hK' : ∀ n, (K n).Nonempty)
    (hKproj : ∀ (m n : ℕ) (hmn : m ≤ n), Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn) (K n) (K m))
    (hKA : ∀ n, K n ⊆ closure (Preorder.frestrictLe (π := S) n '' A)) :
    ((⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) ∩ A).Nonempty := by
  have h := nonempty_iInter_preimage_frestrictLe_inter_closure hK hK' hKproj hKA
  rwa [hA.closure_eq] at h

end ProjectiveLimits

end Kallenberg.Internal.LargeDeviations
