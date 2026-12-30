/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.Internal.StochasticGeometry.AffineScalars
public import Kallenberg.Internal.StochasticGeometry.HessianChain
public import Kallenberg.Internal.StochasticGeometry.FlatConvexity

/-! # Auxiliary results: Affine and convex compositions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], Lemma 35.12 (i): a smooth function `f` on `S` is affine iff `f` and `-f` are
convex. -/
theorem isAffineMap_real_iff_isConvex_and_isConvex_neg (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    IsAffineMap D (flatConnection ℝ) f ↔ D.IsConvex f ∧ D.IsConvex (-f) := by
  rw [isAffineMap_real_iff]
  constructor
  · intro h
    constructor
    · intro x u
      rw [h x]
      rfl
    · intro x u
      have hneg : D.hessian (-f) x u u = -D.hessian f x u u := by
        rw [map_neg]
        rfl
      rw [hneg, h x]
      simp
  · rintro ⟨hf, hneg⟩ x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hdiag : ∀ w : TangentSpace I x, D.hessian f x w w = 0 := by
      intro w
      have h1 : 0 ≤ D.hessian f x w w := hf x w
      have h2 : 0 ≤ D.hessian (-f) x w w := hneg x w
      have hnegval : D.hessian (-f) x w w = -D.hessian f x w w := by
        rw [map_neg]
        rfl
      rw [hnegval] at h2
      linarith
    have hsum := hdiag (u + v)
    have hexpand : D.hessian f x (u + v) (u + v) =
        D.hessian f x u u + D.hessian f x u v + D.hessian f x v u + D.hessian f x v v := by
      simp only [map_add, add_apply]
      ring
    rw [hexpand, hdiag u, hdiag v] at hsum
    have hsum' : D.hessian f x u v + D.hessian f x v u = 0 := by
      simpa using hsum
    have hsym := D.symm f x u v
    rw [hsym] at hsum'
    change D.hessian f x u v = 0
    rw [hsym]
    linarith

/-- [kallenberg2021], Lemma 35.12 (ii): if `φ : S → S'` is affine and `f` is convex on `S'`, then
`f ∘ φ` is convex on `S`. -/
theorem HessianConnection_IsConvex_comp_isAffineMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {D : HessianConnection I S}
    {D' : HessianConnection I' S'} {f : C^∞⟮I', S'; ℝ⟯} (hf : D'.IsConvex f) {φ : C^∞⟮I, S; I', S'⟯} (hφ : IsAffineMap D D' φ) :
    D.IsConvex (f.comp φ) := by
  intro x u
  rw [hφ f x]
  simpa [pullbackBilinearForm] using hf (φ x) (mfderiv I I' φ x u)

/-- [kallenberg2021], Lemma 35.12 (iii): if `f` is convex on `S` and `h` is a smooth function on
`ℝ`, convex and nondecreasing, then `h ∘ f` is convex on `S`. Here `h` is smooth, so that `h ∘ f` is
smooth and its convexity is defined. -/
theorem HessianConnection_IsConvex_comp_of_convexOn_of_monotone {D : HessianConnection I S} {f : C^∞⟮I, S; ℝ⟯} (hf : D.IsConvex f) {h : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯}
    (hh : ConvexOn ℝ Set.univ h) (hmono : Monotone h) : D.IsConvex (h.comp f) := by
  intro x u
  rw [HessianChain.hessian_comp_deriv D h f x u u]
  have hderiv_nonneg : 0 ≤ deriv h (f x) := hmono.deriv_nonneg
  have hsecond_nonneg : 0 ≤ deriv (deriv h) (f x) := by
    have hcont : ContDiffOn ℝ ∞ h Set.univ := h.contMDiff.contDiff.contDiffOn
    exact (FlatConvexity.convexOn_iff_deriv2_nonneg isOpen_univ convex_univ hcont).mp hh (f x) (Set.mem_univ _)
  have hsquare : 0 ≤ mvfderiv I f x u * mvfderiv I f x u := mul_self_nonneg _
  exact add_nonneg (mul_nonneg hderiv_nonneg (hf x u)) (mul_nonneg hsecond_nonneg hsquare)

end Kallenberg.Internal.StochasticGeometry
