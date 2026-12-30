/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering

/-! # Auxiliary results: Normal equations in the plane

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open AffineSubspace Submodule

namespace Kallenberg.Internal.ParticleSystems

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma mem_mk'_orthogonal_span_singleton_iff {p n y : E₂} :
    y ∈ AffineSubspace.mk' p (ℝ ∙ n)ᗮ ↔ inner ℝ n y = inner ℝ n p := by
  rw [AffineSubspace.mem_mk', mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
    inner_sub_right, sub_eq_zero]

/-- The `1`-flats of the plane are the lines `{y | ⟨n, y⟩ = c}`, for the unit vectors `n` and the
real numbers `c`. -/
theorem exists_flat_one_eq_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    (∃ a : Flat (EuclideanSpace ℝ (Fin 2)) 1, (a.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) = L) ↔
      ∃ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 ∧ L = {y | inner ℝ n y = c} := by
  have : Fact (Module.finrank ℝ E₂ = 1 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  constructor
  · rintro ⟨a, hL⟩
    let s : AffineSubspace ℝ E₂ := a.toAffineSubspace
    have hV : Module.finrank ℝ s.direction = 1 := a.2.2
    have hVorth : Module.finrank ℝ s.directionᗮ = 1 :=
      Submodule.finrank_add_finrank_orthogonal' (K := s.direction) (n := 1)
        (by rw [hV, finrank_euclideanSpace_fin])
    have hne : s.directionᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hVorth
      exact Nat.zero_ne_one hVorth
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let n : E₂ := (‖v‖⁻¹ : ℝ) • v
    have hnnorm : ‖n‖ = 1 := norm_smul_inv_norm hvne
    have hnmem : n ∈ s.directionᗮ := s.directionᗮ.smul_mem (‖v‖⁻¹) hvmem
    have hnne : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hnnorm]
      norm_num
    have hle : s.direction ≤ (ℝ ∙ n)ᗮ := by
      intro x hx
      rw [mem_orthogonal_singleton_iff_inner_right]
      exact (s.direction.mem_orthogonal' n).1 hnmem x hx
    have horth_fin : Module.finrank ℝ (ℝ ∙ n)ᗮ = 1 :=
      Submodule.finrank_orthogonal_span_singleton (n := 1) hnne
    have hVeq : s.direction = (ℝ ∙ n)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hV, horth_fin])
    obtain ⟨p, hp⟩ := a.2.1
    have hp' : p ∈ s := hp
    have hs : AffineSubspace.mk' p s.direction = s := AffineSubspace.mk'_eq hp'
    refine ⟨n, inner ℝ n p, hnnorm, ?_⟩
    have hL' : (s : Set E₂) = L := hL
    rw [← hL']
    ext y
    change y ∈ s ↔ inner ℝ n y = inner ℝ n p
    rw [← hs, hVeq]
    exact mem_mk'_orthogonal_span_singleton_iff
  · rintro ⟨n, c, hnorm, hL⟩
    let p : E₂ := c • n
    have hnne : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]
      norm_num
    have hVfin : Module.finrank ℝ (ℝ ∙ n)ᗮ = 1 :=
      Submodule.finrank_orthogonal_span_singleton (n := 1) hnne
    refine ⟨⟨AffineSubspace.mk' p (ℝ ∙ n)ᗮ, AffineSubspace.mk'_nonempty p (ℝ ∙ n)ᗮ, ?_⟩, ?_⟩
    · rwa [AffineSubspace.direction_mk']
    · have hinner : inner ℝ n p = c := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
        norm_num
      have hset : ((AffineSubspace.mk' p (ℝ ∙ n)ᗮ : AffineSubspace ℝ E₂) : Set E₂) =
          {y | inner ℝ n y = c} := by
        ext y
        change y ∈ AffineSubspace.mk' p (ℝ ∙ n)ᗮ ↔ inner ℝ n y = c
        rw [mem_mk'_orthogonal_span_singleton_iff, hinner]
      exact hset.trans hL.symm

end Kallenberg.Internal.ParticleSystems
