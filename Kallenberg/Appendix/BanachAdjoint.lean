/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! # The adjoint of a bounded operator between normed spaces

[kallenberg2021], A4.2 and A4.3.

The adjoint of `A : X → Y` maps a bounded linear form `f` on `Y` to `f ∘ A`. Mathlib's
`ContinuousLinearMap.adjoint` is another notion, the adjoint on Hilbert spaces, seen as an operator
`Y → X`. -/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 X Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The composition with `A`, as an operator on bounded linear forms, has the norm of `A`. -/
theorem norm_flip_compL (A : X →L[𝕜] Y) : ‖(compL 𝕜 X Y 𝕜).flip A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg A) fun f ↦ ?_
    simpa [mul_comm] using opNorm_comp_le f A
  · refine opNorm_le_bound A (norm_nonneg ((compL 𝕜 X Y 𝕜).flip A)) fun x ↦ ?_
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (A x)
    have h1 : ‖A x‖ = ‖((compL 𝕜 X Y 𝕜).flip A g) x‖ := by simp [hgx]
    rw [h1]
    refine (le_opNorm _ x).trans ?_
    gcongr
    exact (le_opNorm _ g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)

/-- [kallenberg2021], Lemma A4.2: for normed spaces `X` and `Y`, the map `A ↦ A*` is a linear
isometry from the bounded operators `X → Y` to the bounded operators between the duals of `Y` and
`X`. Here `A* f = f ∘ A`, see `dualAdjoint_apply_apply`. No space is assumed complete. -/
noncomputable def dualAdjoint : (X →L[𝕜] Y) →ₗᵢ[𝕜] (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) where
  toLinearMap := (compL 𝕜 X Y 𝕜).flip.toLinearMap
  norm_map' := norm_flip_compL

/-- [kallenberg2021], before Lemma A4.2: the definition of the adjoint, `(A* f)(x) = f (A x)`. -/
@[simp]
theorem dualAdjoint_apply_apply (A : X →L[𝕜] Y) (f : StrongDual 𝕜 Y) (x : X) : dualAdjoint A f x = f (A x) := rfl

/-- The adjoint of `A` is the composition with `A`. -/
theorem dualAdjoint_apply (A : X →L[𝕜] Y) (f : StrongDual 𝕜 Y) : dualAdjoint A f = f.comp A := rfl

/-- [kallenberg2021], before Lemma A4.2: `(B A)* = A* B*`. -/
theorem dualAdjoint_comp (B : Y →L[𝕜] Z) (A : X →L[𝕜] Y) :
    dualAdjoint (B.comp A) = (dualAdjoint A).comp (dualAdjoint B) := rfl

/-- [kallenberg2021], before Lemma A4.2: `I* = I`. -/
theorem dualAdjoint_id : dualAdjoint (.id 𝕜 X) = .id 𝕜 (StrongDual 𝕜 X) := rfl

/-- If `B` is a two-sided inverse of `A*`, then `‖x‖ ≤ ‖B‖ ‖A x‖`. -/
theorem norm_le_of_dualAdjoint_comp_eq_id {A : X →L[𝕜] Y} {B : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y}
    (hB : (dualAdjoint A).comp B = .id 𝕜 _) (x : X) : ‖x‖ ≤ ‖B‖ * ‖A x‖ := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  have h : B g (A x) = g x := congr($hB g x)
  calc ‖x‖ = ‖B g (A x)‖ := by rw [h, hgx]; simp
    _ ≤ ‖B g‖ * ‖A x‖ := (B g).le_opNorm _
    _ ≤ ‖B‖ * ‖A x‖ := by
        gcongr
        exact (B.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)

/-- [kallenberg2021], Theorem A4.3: for a Banach space `X` and a normed space `Y`, an operator
`A : X → Y` has a bounded inverse iff its adjoint has one. The space `Y` is not assumed complete. -/
theorem exists_inverse_iff_exists_inverse_dualAdjoint [CompleteSpace X] (A : X →L[𝕜] Y) :
    (∃ C : Y →L[𝕜] X, C.comp A = .id 𝕜 X ∧ A.comp C = .id 𝕜 Y) ↔
      ∃ B : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y,
        B.comp (dualAdjoint A) = .id 𝕜 _ ∧ (dualAdjoint A).comp B = .id 𝕜 _ := by
  constructor
  · rintro ⟨C, h1, h2⟩
    exact ⟨dualAdjoint C, by rw [← dualAdjoint_comp, h2, dualAdjoint_id], by rw [← dualAdjoint_comp, h1, dualAdjoint_id]⟩
  rintro ⟨B, h1, h2⟩
  have hb := norm_le_of_dualAdjoint_comp_eq_id h2
  have hanti : AntilipschitzWith ‖B‖₊ A := A.antilipschitz_of_bound hb
  have hcl : IsClosed (Set.range A) := hanti.isClosed_range A.uniformContinuous
  have hsurj : Function.Surjective A := by
    intro y
    by_contra hy
    let p : Submodule 𝕜 Y := LinearMap.range A.toLinearMap
    have : IsClosed (p : Set Y) := hcl
    have hy0 : p.mkQL y ≠ 0 := fun h ↦ hy ((Submodule.Quotient.mk_eq_zero p).1 h)
    obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (p.mkQL y) (norm_ne_zero_iff.2 hy0)
    let f : StrongDual 𝕜 Y := g.comp p.mkQL
    have hf0 : f y ≠ 0 := by
      change g (p.mkQL y) ≠ 0
      rw [hg]
      simpa using hy0
    refine hf0 ?_
    have h0 : dualAdjoint A f = 0 := by
      ext x
      have hx : p.mkQL (A x) = 0 := (Submodule.Quotient.mk_eq_zero p).2 ⟨x, rfl⟩
      change g (p.mkQL (A x)) = 0
      rw [hx, map_zero]
    have h3 : B (dualAdjoint A f) = f := congr($h1 f)
    rw [← h3, h0]
    simp
  let e : X ≃ₗ[𝕜] Y := LinearEquiv.ofBijective A.toLinearMap ⟨hanti.injective, hsurj⟩
  have he : ∀ x, e x = A x := fun _ ↦ rfl
  refine ⟨e.symm.toLinearMap.mkContinuous ‖B‖ fun y ↦ ?_, ?_, ?_⟩
  · simpa [← he] using hb (e.symm y)
  · ext x
    exact e.symm_apply_apply x
  · ext y
    exact e.apply_symm_apply y

/-- [kallenberg2021], Theorem A4.3, last sentence: `(A*)⁻¹ = (A⁻¹)*`. The inverse of `A*` is the
adjoint of the inverse of `A`. It is enough that `B` is a left inverse of `A*`, and completeness is
not needed. -/
theorem inverse_dualAdjoint_eq {A : X →L[𝕜] Y} {C : Y →L[𝕜] X} (hAC : C.comp A = .id 𝕜 X)
    {B : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y} (hB : B.comp (dualAdjoint A) = .id 𝕜 _) : B = dualAdjoint C := by
  have h : (dualAdjoint A).comp (dualAdjoint C) = .id 𝕜 _ := by rw [← dualAdjoint_comp, hAC, dualAdjoint_id]
  calc B = B.comp ((dualAdjoint A).comp (dualAdjoint C)) := by rw [h]; rfl
    _ = (B.comp (dualAdjoint A)).comp (dualAdjoint C) := rfl
    _ = dualAdjoint C := by rw [hB]; rfl

end ContinuousLinearMap
