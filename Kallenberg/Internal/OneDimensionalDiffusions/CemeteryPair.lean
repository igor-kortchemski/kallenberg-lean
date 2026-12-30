/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions

/-! # Auxiliary results: Collapse of a boundary pair

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Products`. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- Check of `OnePoint.prodMk`: the pair is `∞` iff one of the two states is. -/
theorem prodMk_onePoint_eq {S S' : Type*} :
    (∀ (a : S) (b : S'), OnePoint.prodMk (a : OnePoint S) (b : OnePoint S') = ((a, b) : S × S')) ∧
      ∀ (x : OnePoint S) (y : OnePoint S'), x.prodMk y = OnePoint.infty ↔ x = OnePoint.infty ∨ y = OnePoint.infty := by
  constructor
  · intro a b
    rfl
  · intro x y
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp [OnePoint.prodMk]

namespace CemeteryPair

/-- The map `(x, y) ↦ x.prodMk y` is continuous at a pair of finite points. -/
private lemma continuousAt_prodMk_coe {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (a : S) (b : S') :
    ContinuousAt (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
      ((a : OnePoint S), (b : OnePoint S')) := by
  rw [ContinuousAt]
  change Tendsto (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
    (𝓝 ((a : OnePoint S), (b : OnePoint S')))
    (𝓝 (((a, b) : S × S') : OnePoint (S × S')))
  have hMnhds : 𝓝 ((a : OnePoint S), (b : OnePoint S')) =
      Filter.map (fun p : S × S' ↦ ((p.1 : OnePoint S), (p.2 : OnePoint S'))) (𝓝 (a, b)) := by
    rw [nhds_prod_eq, nhds_prod_eq, OnePoint.nhds_coe_eq, OnePoint.nhds_coe_eq]
    exact Filter.prod_map_map_eq' (OnePoint.some : S → OnePoint S) (OnePoint.some : S' → OnePoint S')
      (𝓝 a) (𝓝 b)
  rw [hMnhds, Filter.tendsto_map'_iff]
  simpa [Function.comp_def, OnePoint.prodMk] using
    (OnePoint.continuous_coe (X := S × S')).tendsto (a, b)

/-- The map `(x, y) ↦ x.prodMk y` is continuous at `(a, ∞)`. -/
private lemma continuousAt_prodMk_coe_infty {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [T2Space S] [TopologicalSpace S'] [T2Space S'] (a : S) :
    ContinuousAt (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
      ((a : OnePoint S), OnePoint.infty) := by
  rw [ContinuousAt]
  change Tendsto (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
    (𝓝 ((a : OnePoint S), OnePoint.infty)) (𝓝 (OnePoint.infty : OnePoint (S × S')))
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  intro K hK
  obtain ⟨hKclosed, hKcompact⟩ := hK
  obtain ⟨W, hWcompact, hWa⟩ := exists_compact_mem_nhds a
  have hWclosed : IsClosed W := hWcompact.isClosed
  have hKInterCompact : IsCompact (K ∩ (W ×ˢ (univ : Set S'))) :=
    hKcompact.inter_right (hWclosed.prod isClosed_univ)
  let L : Set S' := Prod.snd '' (K ∩ (W ×ˢ (univ : Set S')))
  have hLcompact : IsCompact L := hKInterCompact.image continuous_snd
  have hLclosed : IsClosed L := hLcompact.isClosed
  have hLnhds : (((↑) : S' → OnePoint S') '' Lᶜ ∪ ({OnePoint.infty} : Set (OnePoint S'))) ∈
      𝓝 (OnePoint.infty : OnePoint S') :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hLclosed, hLcompact⟩
  have hWnhds : (((↑) : S → OnePoint S) '' W) ∈ 𝓝 (a : OnePoint S) := by
    rw [OnePoint.nhds_coe_eq, mem_map, preimage_image_eq W OnePoint.coe_injective]
    exact hWa
  have hV : ((((↑) : S → OnePoint S) '' W) ×ˢ
      (((↑) : S' → OnePoint S') '' Lᶜ ∪ ({OnePoint.infty} : Set (OnePoint S')))) ∈
      𝓝 ((a : OnePoint S), OnePoint.infty) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hWnhds hLnhds
  refine Filter.mem_of_superset hV ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Set.mem_ofPred_eq]
  rcases hx with ⟨xs, hxsW, rfl⟩
  rcases hy with ⟨ys, hysL, rfl⟩ | hyinf
  · have hmem : (xs, ys) ∉ K := by
      intro hmemK
      exact hysL ⟨(xs, ys), ⟨hmemK, Set.mk_mem_prod hxsW (Set.mem_univ ys)⟩, rfl⟩
    exact Or.inl ⟨(xs, ys), hmem, rfl⟩
  · have hyeq : y = OnePoint.infty := by simpa using hyinf
    rw [hyeq]
    simp [OnePoint.prodMk]

/-- The map `(x, y) ↦ x.prodMk y` is continuous at `(∞, b)`. -/
private lemma continuousAt_prodMk_infty_coe {S S' : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace S'] [LocallyCompactSpace S'] [T2Space S'] (b : S') :
    ContinuousAt (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
      (OnePoint.infty, (b : OnePoint S')) := by
  rw [ContinuousAt]
  change Tendsto (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
    (𝓝 (OnePoint.infty, (b : OnePoint S'))) (𝓝 (OnePoint.infty : OnePoint (S × S')))
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  intro K hK
  obtain ⟨hKclosed, hKcompact⟩ := hK
  obtain ⟨W, hWcompact, hWb⟩ := exists_compact_mem_nhds b
  have hWclosed : IsClosed W := hWcompact.isClosed
  have hKInterCompact : IsCompact (((univ : Set S) ×ˢ W) ∩ K) :=
    hKcompact.inter_left (isClosed_univ.prod hWclosed)
  let L : Set S := Prod.fst '' (((univ : Set S) ×ˢ W) ∩ K)
  have hLcompact : IsCompact L := hKInterCompact.image continuous_fst
  have hLclosed : IsClosed L := hLcompact.isClosed
  have hLnhds : (((↑) : S → OnePoint S) '' Lᶜ ∪ ({OnePoint.infty} : Set (OnePoint S))) ∈
      𝓝 (OnePoint.infty : OnePoint S) :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hLclosed, hLcompact⟩
  have hWnhds : (((↑) : S' → OnePoint S') '' W) ∈ 𝓝 (b : OnePoint S') := by
    rw [OnePoint.nhds_coe_eq, mem_map, preimage_image_eq W OnePoint.coe_injective]
    exact hWb
  have hV : ((((↑) : S → OnePoint S) '' Lᶜ ∪ ({OnePoint.infty} : Set (OnePoint S))) ×ˢ
      (((↑) : S' → OnePoint S') '' W)) ∈
      𝓝 (OnePoint.infty, (b : OnePoint S')) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hLnhds hWnhds
  refine Filter.mem_of_superset hV ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Set.mem_ofPred_eq]
  rcases hy with ⟨ys, hysW, rfl⟩
  rcases hx with ⟨xs, hxsL, rfl⟩ | hxinf
  · have hmem : (xs, ys) ∉ K := by
      intro hmemK
      exact hxsL ⟨(xs, ys), ⟨Set.mk_mem_prod (Set.mem_univ xs) hysW, hmemK⟩, rfl⟩
    exact Or.inl ⟨(xs, ys), hmem, rfl⟩
  · have hxeq : x = OnePoint.infty := by simpa using hxinf
    rw [hxeq]
    simp [OnePoint.prodMk]

/-- The map `(x, y) ↦ x.prodMk y` is continuous at `(∞, ∞)`. -/
private lemma continuousAt_prodMk_infty_infty {S S' : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace S'] [T2Space S'] :
    ContinuousAt (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
      (OnePoint.infty, OnePoint.infty) := by
  rw [ContinuousAt]
  change Tendsto (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2)
    (𝓝 (OnePoint.infty, OnePoint.infty)) (𝓝 (OnePoint.infty : OnePoint (S × S')))
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  intro K hK
  obtain ⟨hKclosed, hKcompact⟩ := hK
  let A : Set S := Prod.fst '' K
  let B : Set S' := Prod.snd '' K
  have hAcompact : IsCompact A := hKcompact.image continuous_fst
  have hBcompact : IsCompact B := hKcompact.image continuous_snd
  have hAclosed : IsClosed A := hAcompact.isClosed
  have hBclosed : IsClosed B := hBcompact.isClosed
  have hAnhds : (((↑) : S → OnePoint S) '' Aᶜ ∪ ({OnePoint.infty} : Set (OnePoint S))) ∈
      𝓝 (OnePoint.infty : OnePoint S) :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hAclosed, hAcompact⟩
  have hBnhds : (((↑) : S' → OnePoint S') '' Bᶜ ∪ ({OnePoint.infty} : Set (OnePoint S'))) ∈
      𝓝 (OnePoint.infty : OnePoint S') :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hBclosed, hBcompact⟩
  have hV : ((((↑) : S → OnePoint S) '' Aᶜ ∪ ({OnePoint.infty} : Set (OnePoint S))) ×ˢ
      (((↑) : S' → OnePoint S') '' Bᶜ ∪ ({OnePoint.infty} : Set (OnePoint S')))) ∈
      𝓝 (OnePoint.infty, OnePoint.infty) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hAnhds hBnhds
  refine Filter.mem_of_superset hV ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Set.mem_ofPred_eq]
  rcases hx with ⟨xs, hxsA, rfl⟩ | hxinf
  · rcases hy with ⟨ys, hysB, rfl⟩ | hyinf
    · have hmem : (xs, ys) ∉ K := fun hmemK => hxsA ⟨(xs, ys), hmemK, rfl⟩
      exact Or.inl ⟨(xs, ys), hmem, rfl⟩
    · have hyeq : y = OnePoint.infty := by simpa using hyinf
      rw [hyeq]
      simp [OnePoint.prodMk]
  · have hxeq : x = OnePoint.infty := by simpa using hxinf
    rw [hxeq]
    simp [OnePoint.prodMk]

/-- The map `(x, y) ↦ x.prodMk y` from the product of the one-point compactifications to the
one-point compactification of the product is continuous. -/
theorem continuousPair {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S]
    [TopologicalSpace S'] [LocallyCompactSpace S'] [T2Space S'] :
    Continuous (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  cases x using OnePoint.rec with
  | infty =>
    cases y using OnePoint.rec with
    | infty => exact continuousAt_prodMk_infty_infty
    | coe b => exact continuousAt_prodMk_infty_coe b
  | coe a =>
    cases y using OnePoint.rec with
    | infty => exact continuousAt_prodMk_coe_infty a
    | coe b => exact continuousAt_prodMk_coe a b

end CemeteryPair

end Kallenberg.Internal.OneDimensionalDiffusions
