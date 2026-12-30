/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FlatSymbols
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
-- opened for the private lemma `coordDeriv_coordDeriv`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm

/-! # Auxiliary results: Characterizing connections by symbols

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section LocalSquare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private lemma partialDeriv_mul_self {n : ℕ}
    (g : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) (x : Fin n → ℝ) (k : Fin n) :
    partialDeriv k (g * g) x = 2 * g x * partialDeriv k g x := by
  have hg : DifferentiableAt ℝ (g : (Fin n → ℝ) → ℝ) x :=
    g.contMDiff.contDiff.differentiable (by simp) x
  simp only [partialDeriv]
  rw [show (⇑g * ⇑g : (Fin n → ℝ) → ℝ) = fun y ↦ g y * g y from rfl,
    fderiv_fun_mul hg hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma second_partialDeriv_mul_self {n : ℕ}
    (g : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) (x : Fin n → ℝ) (i j : Fin n) :
    partialDeriv i (partialDeriv j (g * g)) x =
      2 * g x * partialDeriv i (partialDeriv j g) x +
        2 * (partialDeriv i g x * partialDeriv j g x) := by
  have h := (flatConnection (Fin n → ℝ)).hessian_mul_self g x
    (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ)
  rw [FlatSymbols.hessian_single, FlatSymbols.hessian_single] at h
  have hderiv (k : Fin n) :
      mvfderiv 𝓘(ℝ, Fin n → ℝ) g x (Pi.single k (1 : ℝ) : Fin n → ℝ) =
        partialDeriv k g x := by
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [hderiv, hderiv] at h
  exact h

private lemma apply_coordVector_mul_self {n : ℕ} {z : LocalCoordinates I S n}
    {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ)
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (i j : Fin n) :
    D (f * f) x (z.coordVector i x) (z.coordVector j x) =
      2 * f x * D f x (z.coordVector i x) (z.coordVector j x) +
        2 * (z.coordDeriv i f x * z.coordDeriv j f x) := by
  let e := z.toOpenPartialHomeomorph
  let F : (Fin n → ℝ) → ℝ := fun y ↦ f (e.symm y)
  have hF : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ F e.target :=
    f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ)
    e.open_target hF (e.map_source hx)
  have hg' : (g : (Fin n → ℝ) → ℝ) =ᶠ[𝓝 (e x)] F := hg
  have hgg : (⇑(g * g) : (Fin n → ℝ) → ℝ) =ᶠ[𝓝 (e x)]
      (fun y ↦ (f * f) (e.symm y)) := by
    filter_upwards [hg'] with y hy
    change g y * g y = f (e.symm y) * f (e.symm y)
    rw [hy]
  have hvalue : g (z x) = f x := by
    rw [hg'.eq_of_nhds]
    dsimp only [F]
    rw [e.left_inv hx]
  have hfirst (k : Fin n) : z.coordDeriv k f x = partialDeriv k g (z x) := by
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq k hg'.symm
  have hfirst_mul (k : Fin n) : z.coordDeriv k (f * f) x = partialDeriv k (g * g) (z x) := by
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq k hgg.symm
  have hsecond : z.coordDeriv i (z.coordDeriv j f) x =
      partialDeriv i (partialDeriv j g) (z x) := by
    rw [coordDeriv_coordDeriv z hx f i j]
    have h : F =ᶠ[𝓝ˢ ({e x} : Set (Fin n → ℝ))] g := by
      rw [nhdsSet_singleton]
      exact hg'.symm
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv_eq_of_eventuallyEq i j h
      (Set.mem_singleton (e x))
  have hsecond_mul : z.coordDeriv i (z.coordDeriv j (f * f)) x =
      partialDeriv i (partialDeriv j (g * g)) (z x) := by
    rw [coordDeriv_coordDeriv z hx (f * f) i j]
    have h : (fun y ↦ (f * f) (e.symm y)) =ᶠ[𝓝ˢ ({e x} : Set (Fin n → ℝ))] (g * g) := by
      rw [nhdsSet_singleton]
      exact hgg.symm
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv_eq_of_eventuallyEq i j h
      (Set.mem_singleton (e x))
  have hf' := hΓ.apply_coordVector f x hx i j
  have hff' := hΓ.apply_coordVector (f * f) x hx i j
  change D (f * f) x (z.coordVector i x) (z.coordVector j x) =
    z.coordDeriv i (z.coordDeriv j (⇑f * ⇑f)) x -
      ∑ k, Γ k i j x * z.coordDeriv k (⇑f * ⇑f) x at hff'
  rw [hsecond] at hf'
  simp_rw [hfirst] at hf'
  rw [hsecond_mul, second_partialDeriv_mul_self, hvalue] at hff'
  simp_rw [hfirst_mul, partialDeriv_mul_self, hvalue] at hff'
  rw [hff', hf', hfirst i, hfirst j]
  simp only [mul_sub, Finset.mul_sum]
  ring_nf

private lemma mul_self_of_isChristoffelSymbol {n : ℕ} {z : LocalCoordinates I S n}
    {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ)
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (u v : TangentSpace I x) :
    D (f * f) x u v = 2 * f x * D f x u v +
      2 * (mvfderiv I f x u * mvfderiv I f x v) := by
  have hfmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) x :=
    f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hderiv (w : TangentSpace I x) : mvfderiv I f x w =
      ∑ k, z.coordDeriv k f x * mvfderiv I (fun y ↦ z y k) x w := by
    conv_lhs => rw [CoordinateFrame.expand z hx w]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, (mvfderiv_coordVector z hx k).2 f hfmd]
    simp only [smul_eq_mul]
    ring_nf
  rw [eq_sum_apply_coordVector z hx (D (f * f) x) u v,
    eq_sum_apply_coordVector z hx (D f x) u v, hderiv u, hderiv v]
  rw [Fintype.sum_mul_sum]
  simp_rw [apply_coordVector_mul_self hΓ f hx]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end LocalSquare

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- [kallenberg2021], Theorem 35.6: the square law for a linear symmetric Hessian operator is
equivalent to the existence of Christoffel symbols in every chart, and to their existence in some
chart near every point. -/
theorem hessian_mul_self_tfae_isChristoffelSymbol [BoundarylessManifold I S]
    (D : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] SmoothBilinearForm I S)
    (hD : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x), D f x u v = D f x v u) :
    List.TFAE [
      ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x),
        D (f * f) x u v = 2 * f x * D f x u v + 2 * (mvfderiv I f x u * mvfderiv I f x v),
      ∀ (n : ℕ) (z : LocalCoordinates I S n), ∃ Γ, z.IsChristoffelSymbol D Γ,
      ∀ x : S, ∃ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source ∧ ∃ Γ, z.IsChristoffelSymbol D Γ] := by
  tfae_have 1 → 2 := by
    intro h n z
    let C : HessianConnection I S := ⟨D, hD, h⟩
    exact HessianConnection_exists_isChristoffelSymbol C z
  tfae_have 2 → 3 := by
    intro h x
    obtain ⟨z, hz⟩ := (exists_localCoordinates_mem_source (I := I) x).1
    exact ⟨Module.finrank ℝ E, z, hz, h _ z⟩
  tfae_have 3 → 1 := by
    intro h f x u v
    obtain ⟨n, z, hx, Γ, hΓ⟩ := h x
    exact mul_self_of_isChristoffelSymbol hΓ f hx u v
  tfae_finish

end DifferentialOperators

end Kallenberg.Internal.StochasticGeometry
