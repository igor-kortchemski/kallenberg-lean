/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.BallBasis

/-! # Auxiliary results: A single clock along any filter

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter
open scoped Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

section Clock

variable {T E : Type*} [UniformSpace T] [LinearOrder T] [OrderTopology T] [UniformSpace E]

/-- If a path `w` belongs to all the sets `y.skorohodBall K U V`, with `K` compact and with
entourages `U`, `V`, then `w t` and `y t` are close for every entourage, at every time `t`. The time
change may depend on `K`, `U`, `V`. Only sets `K` with one or two points are used. -/
theorem ClockChoice.mem_entourage_of_forall_mem_skorohodBall {w y : CadlagMap T E}
    (h : ∀ K : Set T, IsCompact K → ∀ U ∈ 𝓤 T, ∀ V ∈ 𝓤 E, w ∈ y.skorohodBall K U V) (t : T) {V : Set (E × E)} (hV : V ∈ 𝓤 E) :
    (w t, y t) ∈ V := by
  rcases eq_or_neBot (𝓝[>] t) with hbot | hbot
  · -- `t` is a maximum or has an immediate successor: some time change of the family fixes `t`
    suffices ∃ φ : T ≃o T, φ t = t ∧ (w (φ t), y t) ∈ V by
      obtain ⟨φ, hφ, hw⟩ := this
      rwa [hφ] at hw
    rcases nhdsGT_eq_bot_iff.1 hbot with ht | ⟨b, hb⟩
    · obtain ⟨φ, hφ⟩ := h {t} isCompact_singleton Set.univ univ_mem V hV
      exact ⟨φ, le_antisymm (ht _) (φ.symm_apply_le.1 (ht _)), (hφ t rfl).2⟩
    · have hU₁ := mem_nhds_uniformity_iff_left.1 (Iio_mem_nhds hb.lt)
      have hU₂ := mem_nhds_uniformity_iff_left.1 (Ioi_mem_nhds hb.lt)
      obtain ⟨φ, hφ⟩ := h {t, b} (Set.toFinite _).isCompact _ (inter_mem hU₁ hU₂) V hV
      have h₁ : φ t < b := (hφ t (by simp)).1.1 rfl
      have h₂ : t < φ b := (hφ b (by simp)).1.2 rfl
      have hcov : φ t ⋖ φ b := (apply_covBy_apply_iff φ).2 hb
      exact ⟨φ, le_antisymm (hb.le_of_lt h₁) (not_lt.1 fun hlt ↦ hcov.2 hlt h₂), (hφ t (by simp)).2⟩
  · -- `t` is a limit from the right: compare at a time `s > t` close to `t`
    obtain ⟨W, hW, hsymm, hWV⟩ := comp_comp_symm_mem_uniformity_sets hV
    have hw : ∀ᶠ r in 𝓝[>] t, (w t, w r) ∈ W := (w.isCadlag.isRightContinuous t).tendsto.eventually (mem_nhds_left _ hW)
    have hy : ∀ᶠ r in 𝓝[>] t, (y r, y t) ∈ W := (y.isCadlag.isRightContinuous t).tendsto.eventually (mem_nhds_right _ hW)
    obtain ⟨s, ⟨hs, hys⟩, hst⟩ := (((eventually_eventually_nhdsWithin.2 hw).and hy).and self_mem_nhdsWithin).exists
    rw [IsOpen.nhdsWithin_eq isOpen_Ioi hst] at hs
    obtain ⟨φ, hφ⟩ := h {s} isCompact_singleton _ (mem_nhds_uniformity_iff_left.1 hs) W hW
    exact hWV ⟨y s, ⟨w (φ s), (hφ s rfl).1 rfl, (hφ s rfl).2⟩, hys⟩

/-- For [kallenberg2021], Lemma A5.3 (i) and formula (2) of Appendix 5, `x_i → y` in the Skorohod
topology if and only if there are increasing bijections `φ_i` of the time set such that `φ_i → id`
and `x_i ∘ φ_i → y`, both locally uniformly. The convergence can be along any filter, including the
filter of tails of a net. The time set `T` is locally compact and σ-compact, and the uniformities of
`T` and `E` are countably generated. The time set can be `ℝ≥0`, as in the book, or `[0, 1]`, and `E`
can be a metric space. -/
theorem tendsto_cadlagMap_iff_exists_orderIso [LocallyCompactSpace T] [SigmaCompactSpace T] [(𝓤 T).IsCountablyGenerated]
    [(𝓤 E).IsCountablyGenerated] {ι : Type*} {l : Filter ι} {x : ι → CadlagMap T E} {y : CadlagMap T E} :
    Tendsto x l (𝓝 y) ↔ ∃ φ : ι → T ≃o T, TendstoLocallyUniformly (fun i t ↦ φ i t) id l ∧
      TendstoLocallyUniformly (fun i t ↦ x i (φ i t)) y l := by
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  constructor
  · intro hx
    let C := CompactExhaustion.choice T
    obtain ⟨A, hA⟩ := (𝓤 T).exists_antitone_basis
    obtain ⟨B, hB⟩ := (𝓤 E).exists_antitone_basis
    have hanti {m n : ℕ} (hmn : m ≤ n) : y.skorohodBall (C n) (A n) (B n) ⊆ y.skorohodBall (C m) (A m) (B m) :=
      BallBasis.skorohodBall_mono y (C.subset hmn) (hA.antitone hmn) (hB.antitone hmn)
    -- the levels are cofinal
    have hcof {K : Set T} (hK : IsCompact K) {U : Set (T × T)} (hU : U ∈ 𝓤 T) {V : Set (E × E)} (hV : V ∈ 𝓤 E) :
        ∃ n, K ⊆ C n ∧ A n ⊆ U ∧ B n ⊆ V := by
      obtain ⟨n₁, h₁⟩ := C.exists_superset_of_isCompact hK
      obtain ⟨n₂, h₂⟩ := hA.mem_iff.1 hU
      obtain ⟨n₃, h₃⟩ := hB.mem_iff.1 hV
      exact ⟨max n₁ (max n₂ n₃), h₁.trans (C.subset (by simp)), (hA.antitone (by simp)).trans h₂,
        (hB.antitone (by simp)).trans h₃⟩
    -- one time change serves all the levels at which `w` is in the ball
    have hone (w : CadlagMap T E) : ∃ φ : T ≃o T, ∀ n, w ∈ y.skorohodBall (C n) (A n) (B n) →
        ∀ t ∈ C n, (φ t, t) ∈ A n ∧ (w (φ t), y t) ∈ B n := by
      classical
      by_cases hall : ∀ n, w ∈ y.skorohodBall (C n) (A n) (B n)
      · refine ⟨OrderIso.refl T, fun n _ t _ ↦ ⟨refl_mem_uniformity (hA.mem n),
          ClockChoice.mem_entourage_of_forall_mem_skorohodBall (fun K hK U hU V hV ↦ ?_) t (hB.mem n)⟩⟩
        obtain ⟨m, h₁, h₂, h₃⟩ := hcof hK hU hV
        exact BallBasis.skorohodBall_mono y h₁ h₂ h₃ (hall m)
      · have hex := not_forall.1 hall
        have hlt {n : ℕ} (hn : w ∈ y.skorohodBall (C n) (A n) (B n)) : n < Nat.find hex :=
          not_le.1 fun hle ↦ Nat.find_spec hex (hanti hle hn)
        rcases hN : Nat.find hex with _ | m
        · exact ⟨OrderIso.refl T, fun n hn ↦ absurd (hlt hn) (by omega)⟩
        · obtain ⟨φ, hφ⟩ := not_not.1 (Nat.find_min hex (m := m) (by omega))
          refine ⟨φ, fun n hn t ht ↦ ?_⟩
          have hnm : n ≤ m := by have := hlt hn; omega
          have := hφ t (C.subset hnm ht)
          exact ⟨hA.antitone hnm this.1, hB.antitone hnm this.2⟩
    choose φ hφ using fun i ↦ hone (x i)
    have hev {K : Set T} (hK : IsCompact K) {U : Set (T × T)} (hU : U ∈ 𝓤 T) {V : Set (E × E)} (hV : V ∈ 𝓤 E) :
        ∀ᶠ i in l, ∀ t ∈ K, (t, φ i t) ∈ U ∧ (y t, x i (φ i t)) ∈ V := by
      obtain ⟨n, h₁, h₂, h₃⟩ := hcof hK (symm_le_uniformity hU) (symm_le_uniformity hV)
      filter_upwards [hx (BallBasis.skorohodBall_mem_nhds y (C.isCompact n) (hA.mem n) (hB.mem n))] with i hi t ht
      have := hφ i n hi t (h₁ ht)
      exact ⟨h₂ this.1, h₃ this.2⟩
    exact ⟨φ, fun K hK U hU ↦ (hev hK hU univ_mem).mono fun i hi t ht ↦ (hi t ht).1,
      fun K hK V hV ↦ (hev hK univ_mem hV).mono fun i hi t ht ↦ (hi t ht).2⟩
  · rintro ⟨φ, hφ, hx⟩ G hG
    obtain ⟨K, hK, U, hU, V, hV, h⟩ := BallBasis.exists_skorohodBall_subset hG
    rw [mem_map]
    filter_upwards [hφ K hK _ (symm_le_uniformity hU), hx K hK _ (symm_le_uniformity hV)] with i h₁ h₂
    exact h ⟨φ i, fun t ht ↦ ⟨h₁ t ht, h₂ t ht⟩⟩

end Clock

/-- The space of càdlàg paths with values in a separated uniform space is separated for the Skorohod
topology: two paths with the same neighbourhoods are equal. -/
theorem t0Space_cadlagMap {T E : Type*} [UniformSpace T] [LinearOrder T] [OrderTopology T] [UniformSpace E]
    [T0Space E] : T0Space (CadlagMap T E) := by
  refine (t0Space_iff_inseparable _).2 fun w y hwy ↦ CadlagMap.ext fun t ↦ Inseparable.eq (inseparable_iff_ker_uniformity.2 ?_)
  refine Filter.mem_ker.2 fun V hV ↦ ClockChoice.mem_entourage_of_forall_mem_skorohodBall (fun K hK U hU V hV ↦ ?_) t hV
  exact mem_of_mem_nhds (hwy.nhds_eq ▸ BallBasis.skorohodBall_mem_nhds y hK hU hV)

end Kallenberg.Internal.FunctionalConvergence
