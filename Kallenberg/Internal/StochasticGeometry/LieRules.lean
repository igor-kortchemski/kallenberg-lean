/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Lie derivative identities

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The Leibniz rule for the bracket in its first argument, for smooth data:
`[f u, v] = f [u, v] - (v f) u`. -/
theorem LieRules.mlieBracket_smul_left (f : C^∞⟮I, S; ℝ⟯) (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (v : ∀ x : S, TangentSpace I x) (x : S) :
    VectorField.mlieBracket I (fun y ↦ f y • u y) v x = f x • VectorField.mlieBracket I u v x - (mvfderiv I f x (v x) : ℝ) • u x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 2 S := IsManifold.of_le (n := ∞) (by simp)
  have h := VectorField.mlieBracket_smul_left (I := I) (V := fun y ↦ u y) (W := v) (f.contMDiff.mdifferentiable (by simp) x)
    (u.contMDiff.mdifferentiable (by simp) x)
  refine h.trans ?_
  rw [neg_smul, neg_add_eq_sub]

/-- [kallenberg2021], Corollary A7.5, a check of `lieDerivativeBilinearForm`:
`𝓛_{f u} b = f 𝓛_u b + df ⊗ b(u, ·) + b(·, u) ⊗ df`. -/
theorem lieDerivativeBilinearForm_smul (f : C^∞⟮I, S; ℝ⟯) (u v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (b : SmoothBilinearForm I S) (x : S) :
    lieDerivativeBilinearForm (fun y ↦ f y • u y) (fun y ↦ b y) v w x =
      f x * lieDerivativeBilinearForm u (fun y ↦ b y) v w x + mvfderiv I f x (v x) * b x (u x) (w x) + b x (v x) (u x) * mvfderiv I f x (w x) := by
  simp only [lieDerivativeBilinearForm, LieRules.mlieBracket_smul_left, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul]
  ring

end Scaling

section Euclidean

/-- Check of `lieDerivativeBilinearForm`: for the Euclidean metric,
`(𝓛_u ρ)(v, w) = ⟨u'(v), w⟩ + ⟨v, u'(w)⟩`. -/
theorem lieDerivativeBilinearForm_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v w : F → F} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : F) :
    lieDerivativeBilinearForm (I := 𝓘(ℝ, F)) u (euclideanMetric F).inner v w x = inner ℝ (fderiv ℝ u x (v x)) (w x) + inner ℝ (v x) (fderiv ℝ u x (w x)) := by
  have hb : ∀ a : F → F, VectorField.mlieBracket 𝓘(ℝ, F) u a x = fderiv ℝ a x (u x) - fderiv ℝ u x (a x) := fun a ↦
    (congrFun (VectorField.mlieBracketWithin_univ (I := 𝓘(ℝ, F)) (V := u) (W := a)) x).symm.trans
      ((congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (V := u) (W := a) (s := Set.univ)) x).trans
        (congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (V := u) (W := a)) x))
  have hd : mvfderiv 𝓘(ℝ, F) (fun y ↦ (inner ℝ (v y) (w y) : ℝ)) x (u x) =
      inner ℝ (v x) (fderiv ℝ w x (u x)) + inner ℝ (fderiv ℝ v x (u x)) (w x) := by
    rw [mvfderiv_eq_fderiv]
    exact fderiv_inner_apply ℝ (hv.differentiable (by simp) x) (hw.differentiable (by simp) x) (u x)
  have hl : lieDerivativeBilinearForm (I := 𝓘(ℝ, F)) u (euclideanMetric F).inner v w x =
      mvfderiv 𝓘(ℝ, F) (fun y ↦ (inner ℝ (v y) (w y) : ℝ)) x (u x) -
        inner ℝ (fderiv ℝ v x (u x) - fderiv ℝ u x (v x)) (w x) - inner ℝ (v x) (fderiv ℝ w x (u x) - fderiv ℝ u x (w x)) := by
    rw [← hb v, ← hb w]
    rfl
  rw [hl, hd, inner_sub_left, inner_sub_right]
  ring

end Euclidean

end Kallenberg.Internal.StochasticGeometry
