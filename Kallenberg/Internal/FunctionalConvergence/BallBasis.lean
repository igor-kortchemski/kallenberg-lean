/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod

/-! # Auxiliary results: Diagonal tubes and composition

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter
open scoped Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Neighbourhoods of the diagonal along a càdlàg path -/

/-- Near a point of the diagonal, a neighbourhood of this point contains a uniform tube. -/
private theorem exists_entourage_of_mem_nhds {E : Type*} [UniformSpace E] {V : Set (E × E)} {c : E} (hV : V ∈ 𝓝 (c, c)) :
    ∃ N ∈ 𝓝 c, ∃ W ∈ 𝓤 E, ∀ a ∈ N, ∀ z, (z, a) ∈ W → (z, a) ∈ V := by
  rw [nhds_prod_eq] at hV
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hV
  obtain ⟨N, hN, W, hW, h⟩ := exists_mem_nhds_ball_subset_of_mem_nhds hA
  exact ⟨N ∩ B, inter_mem hN hB, Prod.swap ⁻¹' W, symm_le_uniformity hW, fun a ha z hz ↦ hAB ⟨h a ha.1 hz, ha.2⟩⟩

/-- Tube lemma: along a càdlàg path `x` on a compact set `K`, every neighbourhood `V` of the
diagonal contains a uniform tube, that is, some entourage `W` satisfies
`(z, x t) ∈ W → (z, x t) ∈ V` for all `t ∈ K` and all `z`. The time set is any linearly ordered
topological space. -/
theorem BallBasis.exists_entourage_tube {T E : Type*} [TopologicalSpace T] [LinearOrder T] [UniformSpace E] {x : T → E} (hx : IsCadlag x)
    {K : Set T} (hK : IsCompact K) {V : Set (E × E)} (hV : V ∈ 𝓝ˢ (Set.diagonal E)) :
    ∃ W ∈ 𝓤 E, ∀ t ∈ K, ∀ z, (z, x t) ∈ W → (z, x t) ∈ V := by
  have hV' (c : E) : V ∈ 𝓝 (c, c) := mem_nhdsSet_iff_forall.1 hV (c, c) rfl
  refine hK.induction_on (p := fun K ↦ ∃ W ∈ 𝓤 E, ∀ t ∈ K, ∀ z, (z, x t) ∈ W → (z, x t) ∈ V) ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, univ_mem, by simp⟩
  · rintro s t hst ⟨W, hW, h⟩
    exact ⟨W, hW, fun r hr ↦ h r (hst hr)⟩
  · rintro s t ⟨W, hW, h⟩ ⟨W', hW', h'⟩
    exact ⟨W ∩ W', inter_mem hW hW', fun r hr z hz ↦ hr.elim (h r · z hz.1) (h' r · z hz.2)⟩
  · intro s _
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT s
    obtain ⟨N, hN, W, hW, h⟩ := exists_entourage_of_mem_nhds (hV' (x s))
    obtain ⟨N', hN', W', hW', h'⟩ := exists_entourage_of_mem_nhds (hV' l)
    have hr := eventually_nhdsWithin_iff.1 ((hx.isRightContinuous s).tendsto.eventually hN)
    have hl' := eventually_nhdsWithin_iff.1 (hl.eventually hN')
    refine ⟨{t | (t ∈ Set.Ioi s → x t ∈ N) ∧ (t ∈ Set.Iio s → x t ∈ N')}, mem_nhdsWithin_of_mem_nhds (hr.and hl'),
      W ∩ W', inter_mem hW hW', fun t ht z hz ↦ ?_⟩
    rcases lt_trichotomy t s with hts | rfl | hts
    · exact h' _ (ht.2 hts) z hz.2
    · exact h _ (mem_of_mem_nhds hN) z hz.1
    · exact h _ (ht.1 hts) z hz.1

/-! ### Balls of the Skorohod topology -/

section Balls

variable {T E : Type*}

/-- The sets `x.skorohodBall K U V` decrease in `K` and increase in `U` and `V`. -/
theorem BallBasis.skorohodBall_mono [TopologicalSpace T] [Preorder T] [TopologicalSpace E] (x : CadlagMap T E) {K K' : Set T}
    {U U' : Set (T × T)} {V V' : Set (E × E)} (hK : K' ⊆ K) (hU : U ⊆ U') (hV : V ⊆ V') :
    x.skorohodBall K U V ⊆ x.skorohodBall K' U' V' :=
  fun _ ⟨φ, hφ⟩ ↦ ⟨φ, fun t ht ↦ ⟨hU (hφ t (hK ht)).1, hV (hφ t (hK ht)).2⟩⟩

/-- A path belongs to the sets `x.skorohodBall K U V` around it, if `U` and `V` contain the
diagonals. -/
theorem BallBasis.mem_skorohodBall_self [TopologicalSpace T] [Preorder T] [TopologicalSpace E] (x : CadlagMap T E) (K : Set T)
    {U : Set (T × T)} {V : Set (E × E)} (hU : ∀ t, (t, t) ∈ U) (hV : ∀ a, (a, a) ∈ V) : x ∈ x.skorohodBall K U V :=
  ⟨OrderIso.refl T, fun t _ ↦ ⟨hU t, hV (x t)⟩⟩

/-- Composition of time changes: if `y` is in the ball around `x` by the time change `φ`, then the
ball around `y` on the image `φ '' K` is contained in a ball around `x` on `K`, for the composed
relations. -/
theorem BallBasis.skorohodBall_image_subset [TopologicalSpace T] [Preorder T] [TopologicalSpace E] {x y : CadlagMap T E} {K : Set T}
    {U U' U'' : Set (T × T)} {V V' V'' : Set (E × E)} {φ : T ≃o T} (hφ : ∀ t ∈ K, (φ t, t) ∈ U ∧ (y (φ t), x t) ∈ V)
    (hU : ∀ a b c, (a, b) ∈ U' → (b, c) ∈ U → (a, c) ∈ U'') (hV : ∀ a b c, (a, b) ∈ V' → (b, c) ∈ V → (a, c) ∈ V'') :
    y.skorohodBall (φ '' K) U' V' ⊆ x.skorohodBall K U'' V'' := by
  rintro z ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, fun t ht ↦ ?_⟩
  have h := hψ (φ t) (Set.mem_image_of_mem φ ht)
  exact ⟨hU _ _ _ h.1 (hφ t ht).1, hV _ _ _ h.2 (hφ t ht).2⟩

variable [UniformSpace T] [LinearOrder T] [OrderTopology T] [UniformSpace E]

/-- For `K` compact and for entourages `U`, `V`, the set `x.skorohodBall K U V` is a neighbourhood
of `x` for the Skorohod topology. -/
theorem BallBasis.skorohodBall_mem_nhds (x : CadlagMap T E) {K : Set T} (hK : IsCompact K) {U : Set (T × T)} (hU : U ∈ 𝓤 T)
    {V : Set (E × E)} (hV : V ∈ 𝓤 E) : x.skorohodBall K U V ∈ 𝓝 x := by
  refine mem_nhds_iff.2 ⟨{y | ∃ K' : Set T, IsCompact K' ∧ ∃ U' ∈ 𝓤 T, ∃ V' ∈ 𝓤 E, y.skorohodBall K' U' V' ⊆ x.skorohodBall K U V},
    ?_, ?_, ⟨K, hK, U, hU, V, hV, subset_rfl⟩⟩
  · rintro y ⟨K', -, U', hU', V', hV', h⟩
    exact h (BallBasis.mem_skorohodBall_self y K' (fun _ ↦ refl_mem_uniformity hU') fun _ ↦ refl_mem_uniformity hV')
  · rintro y ⟨K', hK', U', hU', V', hV', h⟩
    obtain ⟨U₁, hU₁, hU₁'⟩ := comp_mem_uniformity_sets hU'
    obtain ⟨V₁, hV₁, hV₁'⟩ := comp_mem_uniformity_sets hV'
    refine ⟨K', hK', U₁, nhdsSet_diagonal_le_uniformity hU₁, V₁, nhdsSet_diagonal_le_uniformity hV₁, ?_⟩
    rintro z ⟨φ, hφ⟩
    exact ⟨φ '' K', hK'.image φ.continuous, U₁, hU₁, V₁, hV₁, (BallBasis.skorohodBall_image_subset hφ
      (fun a b c hab hbc ↦ hU₁' ⟨b, hab, hbc⟩) fun a b c hab hbc ↦ hV₁' ⟨b, hab, hbc⟩).trans h⟩

omit [OrderTopology T] in
/-- Every neighbourhood of `x` for the Skorohod topology contains a set `x.skorohodBall K U V`, with
`K` compact and with entourages `U`, `V`. -/
theorem BallBasis.exists_skorohodBall_subset {x : CadlagMap T E} {G : Set (CadlagMap T E)} (hG : G ∈ 𝓝 x) :
    ∃ K : Set T, IsCompact K ∧ ∃ U ∈ 𝓤 T, ∃ V ∈ 𝓤 E, x.skorohodBall K U V ⊆ G := by
  obtain ⟨O, hOG, hO, hxO⟩ := mem_nhds_iff.1 hG
  obtain ⟨K, hK, U, hU, V, hV, h⟩ := hO x hxO
  obtain ⟨U', hU', hUU'⟩ := BallBasis.exists_entourage_tube (x := id) continuous_id.isCadlag hK hU
  obtain ⟨V', hV', hVV'⟩ := BallBasis.exists_entourage_tube x.isCadlag hK hV
  refine ⟨K, hK, U', hU', V', hV', ?_⟩
  rintro y ⟨φ, hφ⟩
  exact hOG (h ⟨φ, fun t ht ↦ ⟨hUU' t ht _ (hφ t ht).1, hVV' t ht _ (hφ t ht).2⟩⟩)

/-- [kallenberg2021], Lemma A5.3: for every uniform structure on `E`, the basic neighbourhoods of a
path `x` for the Skorohod topology are the sets of the paths `y` such that, for some increasing
bijection `φ`, `φ t` is uniformly close to `t` and `y (φ t)` uniformly close to `x t`, for `t` in a
compact set. So the topology that a metric of `E` defines in this way depends only on the topology
of `E`. The time set is any ordered space with the order topology, such as `ℝ≥0` or `[0, 1]`; it
need not be locally compact. -/
theorem hasBasis_nhds_cadlagMap (x : CadlagMap T E) :
    (𝓝 x).HasBasis (fun p : Set T × Set (T × T) × Set (E × E) ↦ IsCompact p.1 ∧ p.2.1 ∈ 𝓤 T ∧ p.2.2 ∈ 𝓤 E)
      fun p ↦ x.skorohodBall p.1 p.2.1 p.2.2 := by
  refine ⟨fun G ↦ ⟨fun hG ↦ ?_, ?_⟩⟩
  · obtain ⟨K, hK, U, hU, V, hV, h⟩ := BallBasis.exists_skorohodBall_subset hG
    exact ⟨(K, U, V), ⟨hK, hU, hV⟩, h⟩
  · rintro ⟨⟨K, U, V⟩, ⟨hK, hU, hV⟩, h⟩
    exact mem_of_superset (BallBasis.skorohodBall_mem_nhds x hK hU hV) h

end Balls

/-! ### Comparison with the locally uniform topology -/

/-- [kallenberg2021], after formula (2) of Appendix 5: locally uniform convergence implies Skorohod
convergence, that is, the locally uniform topology is finer than the Skorohod topology. -/
theorem locallyUniformTopology_le_skorohodTopology {T E : Type*} [TopologicalSpace T] [LinearOrder T] [UniformSpace E] :
    CadlagMap.locallyUniformTopology T E ≤ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap T E)) := by
  intro G hG
  refine (@isOpen_iff_mem_nhds _ (CadlagMap.locallyUniformTopology T E) G).2 fun x hx ↦ ?_
  obtain ⟨K, hK, U, hU, V, hV, h⟩ := hG x hx
  obtain ⟨W, hW, hWV⟩ := BallBasis.exists_entourage_tube x.isCadlag hK hV
  rw [CadlagMap.locallyUniformTopology, nhds_induced]
  refine mem_comap.2 ⟨_, UniformOnFun.gen_mem_nhds E {K : Set T | IsCompact K} _ hK (symm_le_uniformity hW), fun y hy ↦ h ?_⟩
  exact ⟨OrderIso.refl T, fun t ht ↦ ⟨mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hU (t, t) rfl), hWV t ht _ (hy t ht)⟩⟩

end Kallenberg.Internal.FunctionalConvergence
