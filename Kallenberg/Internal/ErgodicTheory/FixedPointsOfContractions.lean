/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # Auxiliary results ([kallenberg2021], 25.17: the fixed space of a set of contractions)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SeveralTransformations`. -/

@[expose] public section

open scoped InnerProductSpace

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Lemma 25.17: for a set `𝓣` of contractions of a Hilbert space `H`, every
vector orthogonal to the space of the common fixed points of the maps in `𝓣` is in the closed linear
span of the vectors `x - T x`, for `x` in `H` and `T` in `𝓣`. -/
theorem orthogonal_iInf_eqLocus_le_topologicalClosure_span {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {𝓣 : Set (H →L[𝕜] H)} (h𝓣 : ∀ T ∈ 𝓣, ‖T‖ ≤ 1) :
    (⨅ T ∈ 𝓣, T.eqLocus (1 : H →L[𝕜] H))ᗮ ≤ (Submodule.span 𝕜 {y | ∃ x, ∃ T ∈ 𝓣, y = x - T x}).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine Submodule.orthogonal_le ?_
  intro z hz
  rw [Submodule.mem_iInf]
  intro T
  rw [Submodule.mem_iInf]
  intro hT
  change T z = z
  let R : Submodule 𝕜 H := Submodule.span 𝕜 {y | ∃ x, ∃ T ∈ 𝓣, y = x - T x}
  have hmem : z - T z ∈ R := Submodule.subset_span ⟨z, T, hT, rfl⟩
  have hzero : inner 𝕜 (z - T z) z = 0 := Submodule.inner_right_of_mem_orthogonal hmem hz
  have hinner : inner 𝕜 (T z) z = inner 𝕜 z z := by
    rw [inner_sub_left] at hzero
    exact (sub_eq_zero.mp hzero).symm
  refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) ?_ ?_
  · calc
      ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ ≤ 1 * ‖z‖ := by gcongr; exact h𝓣 T hT
      _ = ‖z‖ := one_mul _
  · rw [hinner, inner_self_eq_norm_sq]

end Kallenberg.Internal.ErgodicTheory
