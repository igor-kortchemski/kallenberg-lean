/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Analysis.ConvexSeparation
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Supporting and separating hyperplanes of convex sets

[kallenberg2021], A3.2. -/

@[expose] public section

namespace Kallenberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M N : Set E}

/-- [kallenberg2021], Corollary A3.2 (i). Through every boundary point `x` of a convex set `M` there
is a hyperplane that supports `M`, namely `{y | f y = f x}`. The set `M` need not be closed, `x`
need not belong to `M`, and the interior of `M` may be empty. -/
theorem exists_supporting_hyperplane_of_mem_frontier (hM : Convex ℝ M) {x : E} (hx : x ∈ frontier M) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ M, f y ≤ f x := by
  exact Kallenberg.Internal.Analysis.exists_supporting_hyperplane_of_mem_frontier hM hx

/-- For [kallenberg2021], Corollary A3.2 (ii), two disjoint convex sets in `E` can be weakly
separated by a hyperplane if and only if `E` has positive dimension and neither set is the whole
space. For the pair `∅` and `E`, see `Kallenberg.not_convexSeparationWithoutNonempty`. In dimension
`0` there is no hyperplane. -/
theorem exists_separating_hyperplane_iff (hM : Convex ℝ M) (hN : Convex ℝ N) (hMN : Disjoint M N) :
    (∃ (f : StrongDual ℝ E) (a : ℝ), f ≠ 0 ∧ (∀ x ∈ M, f x ≤ a) ∧ ∀ y ∈ N, a ≤ f y) ↔ Nontrivial E ∧ M ≠ Set.univ ∧ N ≠ Set.univ := by
  exact Kallenberg.Internal.Analysis.exists_separating_hyperplane_iff hM hN hMN

/-- [kallenberg2021], Corollary A3.2 (ii), for nonempty sets. Two disjoint nonempty convex sets are
separated by a hyperplane. They need be neither open nor closed, and their distance may be `0`. The
dimension is automatically positive. -/
theorem exists_separating_hyperplane (hM : Convex ℝ M) (hN : Convex ℝ N) (hMN : Disjoint M N) (hM0 : M.Nonempty) (hN0 : N.Nonempty) :
    ∃ (f : StrongDual ℝ E) (a : ℝ), f ≠ 0 ∧ (∀ x ∈ M, f x ≤ a) ∧ ∀ y ∈ N, a ≤ f y := by
  exact Kallenberg.Internal.Analysis.exists_separating_hyperplane hM hN hMN hM0 hN0

end Kallenberg
