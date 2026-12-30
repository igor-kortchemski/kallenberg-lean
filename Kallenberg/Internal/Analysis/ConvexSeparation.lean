/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Auxiliary results: Supporting and separating hyperplanes

Lemmas for the proofs of the statements of `Kallenberg.Appendix.ConvexSeparation`. -/

@[expose] public section

open Set
open scoped Pointwise

namespace Kallenberg.Internal.Analysis

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M N : Set E}

/-- A convex set lies in a closed half-space whose boundary contains a given point outside its
interior. -/
private theorem exists_forall_le_of_notMem_interior [Nontrivial E] (hM : Convex ℝ M) {x : E}
    (hx : x ∉ interior M) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ M, f y ≤ f x := by
  by_cases hint : (interior M).Nonempty
  · exact geometric_hahn_banach_of_nonempty_interior_point hM hx hint
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  rcases M.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point (E := E) hv
    exact ⟨f, fun h ↦ by simp [h] at hf, by simp⟩
  have hspan : affineSpan ℝ M ≠ ⊤ := fun h ↦ hint (hM.interior_nonempty_iff_affineSpan_eq_top.2 h)
  have hdir : (affineSpan ℝ M).direction < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h ↦ hspan ?_
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨m, subset_affineSpan ℝ M hm⟩).1 h
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
  have hconst : ∀ y ∈ M, g y = g m := by
    intro y hy
    have : y -ᵥ m ∈ (affineSpan ℝ M).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ M hy) (subset_affineSpan ℝ M hm)
    have h := hg this
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h
    exact h
  have hg0' : LinearMap.toContinuousLinearMap g ≠ 0 := by simpa using hg0
  rcases le_total (g m) (g x) with h | h
  · exact ⟨LinearMap.toContinuousLinearMap g, hg0', fun y hy ↦ by simpa [hconst y hy] using h⟩
  · exact ⟨-LinearMap.toContinuousLinearMap g, neg_ne_zero.2 hg0', fun y hy ↦ by simpa [hconst y hy] using h⟩

omit [FiniteDimensional ℝ E] in
/-- A nonzero linear functional is unbounded above. -/
private theorem not_forall_le {f : StrongDual ℝ E} (hf : f ≠ 0) (a : ℝ) : ¬ ∀ x, f x ≤ a := by
  intro h
  obtain ⟨x, hx⟩ := LinearMap.surjective (f := f.toLinearMap)
    (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) (a + 1)
  rw [ContinuousLinearMap.coe_coe] at hx
  linarith [h x]

/-- [kallenberg2021], Corollary A3.2 (i). Through every boundary point `x` of a convex set `M` there
is a hyperplane that supports `M`, namely `{y | f y = f x}`. The set `M` need not be closed, `x`
need not belong to `M`, and the interior of `M` may be empty. -/
theorem exists_supporting_hyperplane_of_mem_frontier (hM : Convex ℝ M) {x : E} (hx : x ∈ frontier M) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ M, f y ≤ f x := by
  rcases subsingleton_or_nontrivial E with h | h
  · simp at hx
  · exact exists_forall_le_of_notMem_interior hM hx.2

/-- [kallenberg2021], Corollary A3.2 (ii), for nonempty sets. Two disjoint nonempty convex sets are
separated by a hyperplane. They need be neither open nor closed, and their distance may be `0`. The
dimension is automatically positive. -/
theorem exists_separating_hyperplane (hM : Convex ℝ M) (hN : Convex ℝ N) (hMN : Disjoint M N) (hM0 : M.Nonempty) (hN0 : N.Nonempty) :
    ∃ (f : StrongDual ℝ E) (a : ℝ), f ≠ 0 ∧ (∀ x ∈ M, f x ≤ a) ∧ ∀ y ∈ N, a ≤ f y := by
  obtain ⟨m, hm⟩ := hM0
  obtain ⟨n, hn⟩ := hN0
  have : Nontrivial E := ⟨m, n, fun h ↦ Set.disjoint_left.1 hMN hm (h ▸ hn)⟩
  have h0 : (0 : E) ∉ interior (M - N) := fun h ↦ hMN.zero_notMem_sub_set (interior_subset h)
  obtain ⟨f, hf0, hf⟩ := exists_forall_le_of_notMem_interior (hM.sub hN) h0
  have hle : ∀ x ∈ M, ∀ y ∈ N, f x ≤ f y := fun x hx y hy ↦ by
    simpa using hf (x - y) (Set.sub_mem_sub hx hy)
  exact ⟨f, sSup (f '' M), hf0, fun x hx ↦ le_csSup ⟨f n, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz n hn⟩ ⟨x, hx, rfl⟩,
    fun y hy ↦ csSup_le ⟨f m, m, hm, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hle z hz y hy)⟩

/-- For [kallenberg2021], Corollary A3.2 (ii), two disjoint convex sets in `E` can be weakly
separated by a hyperplane if and only if `E` has positive dimension and neither set is the whole
space. For the pair `∅` and `E`, see `Kallenberg.not_convexSeparationWithoutNonempty`. In dimension
`0` there is no hyperplane. -/
theorem exists_separating_hyperplane_iff (hM : Convex ℝ M) (hN : Convex ℝ N) (hMN : Disjoint M N) :
    (∃ (f : StrongDual ℝ E) (a : ℝ), f ≠ 0 ∧ (∀ x ∈ M, f x ≤ a) ∧ ∀ y ∈ N, a ≤ f y) ↔ Nontrivial E ∧ M ≠ Set.univ ∧ N ≠ Set.univ := by
  constructor
  · rintro ⟨f, a, hf, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hf
      exact ⟨x, 0, fun h ↦ hx (by simp [h])⟩
    · rintro rfl
      exact not_forall_le hf a fun x ↦ h1 x trivial
    · rintro rfl
      refine not_forall_le (neg_ne_zero.2 hf) (-a) fun x ↦ ?_
      simpa using h2 x trivial
  · rintro ⟨hE, hM1, hN1⟩
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hM1
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hN1
    rcases M.eq_empty_or_nonempty with rfl | hM0
    · obtain ⟨f, hf, h⟩ := exists_forall_le_of_notMem_interior hN fun h ↦ hy (interior_subset h)
      exact ⟨-f, -f y, neg_ne_zero.2 hf, by simp, fun z hz ↦ by simpa using h z hz⟩
    rcases N.eq_empty_or_nonempty with rfl | hN0
    · obtain ⟨f, hf, h⟩ := exists_forall_le_of_notMem_interior hM fun h ↦ hx (interior_subset h)
      exact ⟨f, f x, hf, h, by simp⟩
    exact exists_separating_hyperplane hM hN hMN hM0 hN0

end Convex

end Kallenberg.Internal.Analysis
