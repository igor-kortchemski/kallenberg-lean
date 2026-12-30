/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Appendix.DefinitionsReflexive
public import Kallenberg.Conditioning.Definitions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Auxiliary results: Unitary operators and commuting projections

Lemmas for the proofs of the statements of `Kallenberg.Appendix.HilbertOperators`. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

universe u

namespace Kallenberg.Internal.Analysis

/-! ### Lemma A4.4: unitary operators -/

/-- For [kallenberg2021], Lemma A4.4, let `U` be a bounded linear operator on a real or complex
Hilbert space `H`. The following conditions are equivalent. * The first two conditions correspond to
(i). The operator `U` belongs to Mathlib's group of unitary elements. Equivalently,
`U U* = U* U = I`. * The third condition corresponds to (ii). The operator `U` is a surjective
isometry. For a counterexample without surjectivity, see
`Kallenberg.not_unitaryIffIsometryWithoutSurjectivity`. * The last three conditions correspond to
(iii). For every ONB `(b_i)`, the family `(U b_i)` is an ONB with the same index type. For every ONB
`(b_i)`, the set of vectors `U b_i` is the set of vectors of an ONB. For some ONB `(b_i)`, the
family `(U b_i)` is an ONB with the same index type. For an example where the images only belong to
an ONB, see `Kallenberg.not_unitaryIffMapsHilbertBasisIntoHilbertBasis`. The index types are in the
universe of `H`, as in `Kallenberg.separableSpace_hilbert_tfae`. -/
theorem unitary_tfae {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (U : H →L[𝕜] H) :
    List.TFAE [
      U ∈ unitary (H →L[𝕜] H),
      U ∘L ContinuousLinearMap.adjoint U = .id 𝕜 H ∧
        ContinuousLinearMap.adjoint U ∘L U = .id 𝕜 H,
      Isometry U ∧ Function.Surjective U,
      ∀ (ι : Type u) (b : HilbertBasis ι 𝕜 H), ∃ c : HilbertBasis ι 𝕜 H, ⇑c = U ∘ b,
      ∀ (ι : Type u) (b : HilbertBasis ι 𝕜 H),
        ∃ (κ : Type u) (c : HilbertBasis κ 𝕜 H), range c = range (U ∘ b),
      ∃ (ι : Type u) (b c : HilbertBasis ι 𝕜 H), ⇑c = U ∘ b] := by
  classical
  obtain ⟨w₀, b₀, _hb₀⟩ := exists_hilbertBasis 𝕜 H
  tfae_have 1 → 2 := fun h ↦ ⟨(Unitary.mem_iff.1 h).2, (Unitary.mem_iff.1 h).1⟩
  tfae_have 2 → 3 := by
    rintro ⟨h1, h2⟩
    exact ⟨U.isometry_iff_adjoint_comp_self.2 h2, fun y ↦
      ⟨ContinuousLinearMap.adjoint U y, DFunLike.congr_fun h1 y⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨h1, h2⟩
    have h3 := U.isometry_iff_adjoint_comp_self.1 h1
    refine Unitary.mem_iff.2 ⟨h3, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := h2 y
    exact congrArg U (DFunLike.congr_fun h3 x)
  tfae_have 3 → 4 := by
    rintro ⟨h1, h2⟩ ι b
    let e : H ≃ₗᵢ[𝕜] H := LinearIsometryEquiv.ofSurjective
      ⟨U.toLinearMap, (AddMonoidHomClass.isometry_iff_norm U).1 h1⟩ h2
    refine ⟨HilbertBasis.ofRepr (e.symm.trans b.repr), funext fun i ↦ ?_⟩
    rw [← HilbertBasis.repr_symm_single]
    change e (b.repr.symm (lp.single 2 i 1)) = U (b i)
    rw [HilbertBasis.repr_symm_single]
    rfl
  tfae_have 4 → 5 := by
    intro h ι b
    obtain ⟨c, hc⟩ := h ι b
    exact ⟨ι, c, by rw [hc]⟩
  tfae_have 4 → 6 := by
    intro h
    obtain ⟨c, hc⟩ := h w₀ b₀
    exact ⟨w₀, b₀, c, hc⟩
  tfae_have 6 → 3 := by
    rintro ⟨ι, b, c, hc⟩
    let e : H ≃ₗᵢ[𝕜] H := b.repr.trans c.repr.symm
    have he : (e : H →L[𝕜] H) = U := by
      refine ContinuousLinearMap.ext_on (s := range b) ?_ ?_
      · exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
      · rintro _ ⟨i, rfl⟩
        change c.repr.symm (b.repr (b i)) = U (b i)
        rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single, hc]
        rfl
    rw [← he]
    exact ⟨e.isometry, e.surjective⟩
  tfae_have 5 → 3 := by
    intro h
    have hiso : Isometry U := by
      refine (AddMonoidHomClass.isometry_iff_norm U).2 fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      let y : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hy : ‖y‖ = 1 := by simp [y, norm_smul, hxn]
      have hon : Orthonormal 𝕜 ((↑) : ({y} : Set H) → H) :=
        orthonormal_subsingleton_iff.2 fun i ↦ by
          rw [mem_singleton_iff.1 i.2, hy]
      obtain ⟨w, b, hw, hb⟩ := hon.exists_hilbertBasis_extension
      obtain ⟨κ, c, hc⟩ := h w b
      have hmem : U y ∈ range c := by
        rw [hc]
        exact ⟨⟨y, hw rfl⟩, by simp [hb]⟩
      obtain ⟨k, hk⟩ := hmem
      have h1 : ‖U y‖ = 1 := hk ▸ c.orthonormal.1 k
      have h2 : ‖U y‖ = ‖x‖⁻¹ * ‖U x‖ := by simp [y, norm_smul]
      rw [h2] at h1
      field_simp at h1
      exact h1
    refine ⟨hiso, ?_⟩
    obtain ⟨κ, c, hc⟩ := h w₀ b₀
    have hcl : IsClosed (LinearMap.range U.toLinearMap : Set H) :=
      hiso.isClosedEmbedding.isClosed_range
    have hle : Submodule.span 𝕜 (range c) ≤ LinearMap.range U.toLinearMap := by
      rw [Submodule.span_le, hc]
      rintro _ ⟨i, rfl⟩
      exact ⟨b₀ i, rfl⟩
    have htop := Submodule.topologicalClosure_minimal _ hle hcl
    rw [c.dense_span] at htop
    exact fun y ↦ htop (Submodule.mem_top : y ∈ ⊤)
  tfae_finish

/-! ### Lemma A4.5: orthogonal decomposition -/

section Decomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (M : ClosedSubmodule 𝕜 H)

/-- For [kallenberg2021], Lemma A4.5 (i), let `M` be a closed subspace of the Hilbert space `H`.
Every `x` has a unique decomposition `x = y + z` with `y ∈ M` and `z ∈ M^⊥`. These conditions hold
exactly when `y = π_M x` and `z = π_{M^⊥} x`, with the orthogonal projections given by Mathlib's
`starProjection`. -/
theorem existsUnique_add_mem_orthogonal_and_iff_eq_starProjection (x : H) :
    (∃! p : H × H, p.1 ∈ M ∧ p.2 ∈ M.toSubmoduleᗮ ∧ x = p.1 + p.2) ∧
      ∀ y z : H, (y ∈ M ∧ z ∈ M.toSubmoduleᗮ ∧ x = y + z) ↔
        y = M.toSubmodule.starProjection x ∧ z = M.toSubmoduleᗮ.starProjection x := by
  have hsum : M.toSubmodule.starProjection x + M.toSubmoduleᗮ.starProjection x = x :=
    M.toSubmodule.starProjection_add_starProjection_orthogonal x
  have key : ∀ y z : H, (y ∈ M ∧ z ∈ M.toSubmoduleᗮ ∧ x = y + z) ↔
      y = M.toSubmodule.starProjection x ∧ z = M.toSubmoduleᗮ.starProjection x := by
    refine fun y z ↦ ⟨fun ⟨hy, hz, hx⟩ ↦ ?_, ?_⟩
    · have h1 : M.toSubmodule.starProjection x = y :=
        Submodule.eq_starProjection_of_mem_orthogonal' hy hz hx
      refine ⟨h1.symm, ?_⟩
      rw [h1] at hsum
      exact add_left_cancel (hx.symm.trans hsum.symm)
    · rintro ⟨rfl, rfl⟩
      exact ⟨M.toSubmodule.starProjection_apply_mem x,
        M.toSubmoduleᗮ.starProjection_apply_mem x, hsum.symm⟩
  exact ⟨⟨(_, _), (key _ _).2 ⟨rfl, rfl⟩, fun p hp ↦
    Prod.ext ((key _ _).1 hp).1 ((key _ _).1 hp).2⟩, key⟩

/-- [kallenberg2021], Lemma A4.5 (ii). The element `y = π_M x` of the decomposition is the unique
element of `M` that minimizes the distance to `x`. -/
theorem existsUnique_norm_sub_le_and_iff_eq_starProjection (x : H) :
    (∃! y : H, y ∈ M ∧ ∀ w ∈ M, ‖x - y‖ ≤ ‖x - w‖) ∧
      ∀ y : H, (y ∈ M ∧ ∀ w ∈ M, ‖x - y‖ ≤ ‖x - w‖) ↔
        y = M.toSubmodule.starProjection x := by
  have hmem := M.toSubmodule.starProjection_apply_mem x
  have hpyth : ∀ w ∈ M, ‖x - w‖ * ‖x - w‖ =
      ‖x - M.toSubmodule.starProjection x‖ * ‖x - M.toSubmodule.starProjection x‖ +
        ‖M.toSubmodule.starProjection x - w‖ * ‖M.toSubmodule.starProjection x - w‖ := by
    intro w hw
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
      (x - M.toSubmodule.starProjection x) (M.toSubmodule.starProjection x - w)
      (M.toSubmodule.starProjection_inner_eq_zero x _ (M.toSubmodule.sub_mem hmem hw))
    rwa [sub_add_sub_cancel] at h
  have key : ∀ y : H, (y ∈ M ∧ ∀ w ∈ M, ‖x - y‖ ≤ ‖x - w‖) ↔
      y = M.toSubmodule.starProjection x := by
    refine fun y ↦ ⟨fun ⟨hy, hmin⟩ ↦ ?_, ?_⟩
    · have h1 := hpyth y hy
      have h2 := hmin _ hmem
      have h3 : ‖M.toSubmodule.starProjection x - y‖ = 0 := by
        nlinarith [norm_nonneg (x - y), norm_nonneg (M.toSubmodule.starProjection x - y),
          norm_nonneg (x - M.toSubmodule.starProjection x)]
      exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm
    · rintro rfl
      refine ⟨hmem, fun w hw ↦ ?_⟩
      have h1 := hpyth w hw
      nlinarith [norm_nonneg (x - w), norm_nonneg (M.toSubmodule.starProjection x - w),
        norm_nonneg (x - M.toSubmodule.starProjection x)]
  exact ⟨⟨_, (key _).2 rfl, fun y hy ↦ (key y).1 hy⟩, key⟩

/-- [kallenberg2021], Lemma A4.5 (iii). The projection `π_M` is a bounded linear operator on `H`,
by its type, with norm at most `1`, and `π_M + π_{M^⊥} = I`. -/
theorem norm_starProjection_le_one_and_add_orthogonal_eq_id :
    ‖M.toSubmodule.starProjection‖ ≤ 1 ∧
      M.toSubmodule.starProjection + M.toSubmoduleᗮ.starProjection = .id 𝕜 H :=
  ⟨M.toSubmodule.starProjection_norm_le,
    M.toSubmodule.id_eq_sum_starProjection_self_orthogonalComplement.symm⟩

end Decomposition

/-! ### Lemma A4.8: commuting projections -/

section Commutativity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (M N : ClosedSubmodule ℝ H)

/-- [kallenberg2021], Lemma A4.8. For closed subspaces `M` and `N` of a real Hilbert space, the
following conditions are equivalent.
* First condition, (i): `M` and `N` are conditionally orthogonal given `M ∩ N`, that is, the
  projections of `M` and `N` on `(M ∩ N)^⊥` are orthogonal.
* Second condition, (ii): `π_M π_N = π_N π_M`.
* Last two conditions, (iii): `π_M π_N = π_R` for some closed subspace `R`; the same for
  `R = M ∩ N`. -/
theorem condOrthogonal_inf_tfae_starProjection_comp :
    List.TFAE [
      (M ⊓ N).toSubmodule.CondOrthogonal M.toSubmodule N.toSubmodule,
      M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
        N.toSubmodule.starProjection ∘L M.toSubmodule.starProjection,
      ∃ R : ClosedSubmodule ℝ H, M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
        R.toSubmodule.starProjection,
      M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
        (M ⊓ N).toSubmodule.starProjection] := by
  have hM := M.toSubmodule.inner_starProjection_left_eq_right
  have hN := N.toSubmodule.inner_starProjection_left_eq_right
  have hR := (M ⊓ N).toSubmodule.inner_starProjection_left_eq_right
  have hRM : ∀ x, (M ⊓ N).toSubmodule.starProjection x ∈ M.toSubmodule := fun x ↦
    ((M ⊓ N).toSubmodule.starProjection_apply_mem x).1
  have hRN : ∀ x, (M ⊓ N).toSubmodule.starProjection x ∈ N.toSubmodule := fun x ↦
    ((M ⊓ N).toSubmodule.starProjection_apply_mem x).2
  have horth : ∀ f h : H,
      ⟪(M ⊓ N).toSubmoduleᗮ.starProjection f, (M ⊓ N).toSubmoduleᗮ.starProjection h⟫_ℝ =
      ⟪f, h⟫_ℝ - ⟪f, (M ⊓ N).toSubmodule.starProjection h⟫_ℝ := by
    intro f h
    rw [(M ⊓ N).toSubmoduleᗮ.inner_starProjection_left_eq_right,
      ((M ⊓ N).toSubmoduleᗮ.starProjection_eq_self_iff).2
        ((M ⊓ N).toSubmoduleᗮ.starProjection_apply_mem h),
      Submodule.starProjection_orthogonal_val, inner_sub_right]
  tfae_have 1 → 4 := by
    intro h
    ext x
    refine ext_inner_right ℝ fun y ↦ ?_
    have h1 := h _ (M.toSubmodule.starProjection_apply_mem y)
      _ (N.toSubmodule.starProjection_apply_mem x)
    rw [horth, sub_eq_zero] at h1
    rw [ContinuousLinearMap.comp_apply, hM, real_inner_comm, h1, hM,
      M.toSubmodule.starProjection_eq_self_iff.2 (hRM _), ← hR, ← hN,
      N.toSubmodule.starProjection_eq_self_iff.2 (hRN _), hR, real_inner_comm]
  tfae_have 4 → 1 := by
    intro h f hf g hg
    rw [horth, sub_eq_zero, ← h, ContinuousLinearMap.comp_apply, ← hM,
      M.toSubmodule.starProjection_eq_self_iff.2 hf,
      N.toSubmodule.starProjection_eq_self_iff.2 hg]
  tfae_have 4 → 3 := fun h ↦ ⟨M ⊓ N, h⟩
  tfae_have 3 → 2 := by
    rintro ⟨R, h⟩
    have h' : ∀ x, M.toSubmodule.starProjection (N.toSubmodule.starProjection x) =
        R.toSubmodule.starProjection x := fun x ↦ DFunLike.congr_fun h x
    ext x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h', hN, hM, h',
      R.toSubmodule.inner_starProjection_left_eq_right]
  tfae_have 2 → 4 := by
    intro h
    ext x
    have h' : M.toSubmodule.starProjection (N.toSubmodule.starProjection x) =
        N.toSubmodule.starProjection (M.toSubmodule.starProjection x) :=
      DFunLike.congr_fun h x
    refine ((M ⊓ N).toSubmodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_).symm
    · exact ⟨M.toSubmodule.starProjection_apply_mem _, by
        change M.toSubmodule.starProjection (N.toSubmodule.starProjection x) ∈ N.toSubmodule
        rw [h']
        exact N.toSubmodule.starProjection_apply_mem _⟩
    · rw [ContinuousLinearMap.comp_apply, inner_sub_left, hM,
        M.toSubmodule.starProjection_eq_self_iff.2 hw.1, hN,
        N.toSubmodule.starProjection_eq_self_iff.2 hw.2, sub_self]
  tfae_finish

/-- [kallenberg2021], Lemma A4.8, last sentence: if `π_M π_N = π_R` for a closed subspace `R`, then
`R = M ∩ N`. -/
theorem eq_inf_of_starProjection_comp_eq_starProjection (R : ClosedSubmodule ℝ H)
    (h : M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
      R.toSubmodule.starProjection) : R = M ⊓ N := by
  have h0 : (∃ R : ClosedSubmodule ℝ H, M.toSubmodule.starProjection ∘L
      N.toSubmodule.starProjection = R.toSubmodule.starProjection) ↔
      M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
        (M ⊓ N).toSubmodule.starProjection :=
    (condOrthogonal_inf_tfae_starProjection_comp M N).out 3 4
  have h1 := h0.1 ⟨R, h⟩
  refine ClosedSubmodule.toSubmodule_injective ?_
  rw [← R.toSubmodule.range_starProjection,
    ← (M ⊓ N).toSubmodule.range_starProjection, ← h, h1]

end Commutativity

end Kallenberg.Internal.Analysis
