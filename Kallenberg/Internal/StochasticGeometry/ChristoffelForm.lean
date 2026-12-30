/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.HessianChain
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
-- opened for the private lemma `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian

/-! # Auxiliary results: Coordinate form of a connection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

private lemma coordDeriv_eventuallyEq {n : ℕ} (z : LocalCoordinates I S n) {x : S}
    (hx : x ∈ z.source) {f g : S → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    z.coordDeriv i f =ᶠ[𝓝 x] z.coordDeriv i g := by
  let e := z.toOpenPartialHomeomorph
  filter_upwards [h.eventuallyEq_nhds, e.open_source.mem_nhds hx] with y hy hys
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    have h1 := (e.continuousOn_symm.continuousAt
      (e.open_target.mem_nhds (e.map_source hys))).tendsto
    rwa [e.left_inv hys] at h1
  exact Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i (ht.eventually hy)

private lemma coordDeriv_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S}
    (hx : x ∈ z.source) (f : S → ℝ) (i j : Fin n) :
    z.coordDeriv i (z.coordDeriv j f) x =
      partialDeriv i (partialDeriv j fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) (z x) := by
  let e := z.toOpenPartialHomeomorph
  refine Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
  simp only [LocalCoordinates.coordDeriv]
  rw [e.right_inv hu]

variable [IsManifold I ∞ S]

/-- The Hessian formula in local coordinates also applies to a scalar function represented near
the point by a global smooth function. -/
theorem ChristoffelForm.hessian_apply_coordVector_of_eventuallyEq
    {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ)
    (g : C^∞⟮I, S; ℝ⟯) {f : S → ℝ} {x : S} (hx : x ∈ z.source)
    (h : g =ᶠ[𝓝 x] f) (i j : Fin n) :
    D g x (z.coordVector i x) (z.coordVector j x) =
      z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x := by
  have h1 : ∀ k, z.coordDeriv k g =ᶠ[𝓝 x] z.coordDeriv k f :=
    fun k ↦ coordDeriv_eventuallyEq z hx h k
  rw [hΓ.apply_coordVector g x hx i j,
    (coordDeriv_eventuallyEq z hx (h1 j) i).self_of_nhds]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [(h1 k).self_of_nhds])

end Germs

section LocalHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

private lemma contMDiffOn_neg_isHessianOn {n : ℕ} (D : HessianConnection I S)
    (z : LocalCoordinates I S n) {h : S → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h z.source)
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : D.IsHessianOn h z.source b) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ -b x (z.coordVector i x) (z.coordVector j x)) z.source := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I z.toOpenPartialHomeomorph.open_source hh hx
  have hg' : g =ᶠ[𝓝 x] h := hg
  have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ -D.hessian g y (z.coordVector i y) (z.coordVector j y)) x :=
    ((FrameComponents.two_component z (D.hessian g) i j).contMDiffAt
      (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).neg
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hg'.eventuallyEq_nhds, z.toOpenPartialHomeomorph.open_source.mem_nhds hx] with y hy hys
  rw [hb g y hys hy]

end LocalHessian

section Construction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma contMDiffOn_coord {n : ℕ} (z : LocalCoordinates I S n) (k : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y k) z.source := by
  have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ ↦ v k) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contMDiff
  exact hproj.comp_contMDiffOn z.contMDiffOn

private lemma sum_delta {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    (∑ l, ∑ m, A l m * ((if i = l then 1 else 0) * (if j = m then 1 else 0))) = A i j := by
  classical
  simp

private lemma hessian_apply_coordVector_of_isHessianOn_coord
    (D : HessianConnection I S) {n : ℕ} (z : LocalCoordinates I S n)
    (b : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hb : ∀ k, D.IsHessianOn (fun y ↦ z y k) z.source (b k))
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (i j : Fin n) :
    D.hessian f x (z.coordVector i x) (z.coordVector j x) =
      z.coordDeriv i (z.coordDeriv j f) x -
        ∑ k, (-b k x (z.coordVector i x) (z.coordVector j x)) * z.coordDeriv k f x := by
  classical
  let e := z.toOpenPartialHomeomorph
  have hrep : ∀ k, ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = z y k := by
    intro k
    exact exists_contMDiffMap_eventuallyEq I e.open_source (contMDiffOn_coord z k) hx
  let g : Fin n → C^∞⟮I, S; ℝ⟯ := fun k ↦ Classical.choose (hrep k)
  have hg (k : Fin n) : g k =ᶠ[𝓝 x] (fun y ↦ z y k) := Classical.choose_spec (hrep k)
  let F : (Fin n → ℝ) → ℝ := fun u ↦ f (e.symm u)
  have hF : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ F e.target :=
    f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm
  obtain ⟨φ, hφgerm'⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ)
    e.open_target hF (e.map_source hx)
  have hφdiff : ContDiff ℝ ∞ (φ : (Fin n → ℝ) → ℝ) := φ.contMDiff.contDiff
  have hφgerm : (φ : (Fin n → ℝ) → ℝ) =ᶠ[𝓝 (e x)] F := hφgerm'
  have hga : (fun k ↦ g k x) = e x := by
    funext k
    exact (hg k).self_of_nhds
  have hfirstDeriv (k : Fin n) :
      partialDeriv k (φ : (Fin n → ℝ) → ℝ) (fun l ↦ g l x) = z.coordDeriv k f x := by
    rw [hga]
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq k hφgerm
  have hsecondDeriv :
      partialDeriv i (partialDeriv j (φ : (Fin n → ℝ) → ℝ)) (fun l ↦ g l x) =
        z.coordDeriv i (z.coordDeriv j f) x := by
    rw [hga, coordDeriv_coordDeriv z hx f i j]
    have hφset : (φ : (Fin n → ℝ) → ℝ) =ᶠ[𝓝ˢ ({e x} : Set (Fin n → ℝ))] F := by
      rw [nhdsSet_singleton]
      exact hφgerm
    exact Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv_eq_of_eventuallyEq
      i j hφset (Set.mem_singleton (e x))
  have hderiv (k l : Fin n) :
      mvfderiv I (g k : S → ℝ) x (z.coordVector l x) = if l = k then 1 else 0 := by
    have hmv := mvfderiv_congr_of_eventuallyEq (I := I) (hg k)
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (z.coordVector l x)) hmv
    exact happ.trans ((mvfderiv_coordVector z hx l).1 k)
  have hD (k : Fin n) :
      D.hessian (g k) x (z.coordVector i x) (z.coordVector j x) =
        b k x (z.coordVector i x) (z.coordVector j x) :=
    congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
      L (z.coordVector i x) (z.coordVector j x)) (hb k (g k) x hx (hg k)).symm
  have hz : Tendsto e (𝓝 x) (𝓝 (e x)) :=
    (z.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).continuousAt.tendsto
  have hφz : ∀ᶠ y in 𝓝 x, φ (e y) = f y := by
    filter_upwards [hz.eventually hφgerm, e.open_source.mem_nhds hx] with y hy hys
    change φ (e y) = f (e.symm (e y)) at hy
    rwa [e.left_inv hys] at hy
  have hgall : ∀ᶠ y in 𝓝 x, ∀ k, g k y = e y k := eventually_all.mpr hg
  have hcompgerm : f =ᶠ[𝓝 x] smoothComp (φ : (Fin n → ℝ) → ℝ) hφdiff g := by
    filter_upwards [hφz, hgall] with y hy hgy
    change f y = φ (fun k ↦ g k y)
    have hvec : (fun k ↦ g k y) = e y := funext hgy
    rw [hvec]
    exact hy.symm
  have hsum2 :
      (∑ l, ∑ m, partialDeriv l (partialDeriv m (φ : (Fin n → ℝ) → ℝ)) (fun q ↦ g q x) *
        (mvfderiv I (g l : S → ℝ) x (z.coordVector i x) *
          mvfderiv I (g m : S → ℝ) x (z.coordVector j x))) =
        z.coordDeriv i (z.coordDeriv j f) x := by
    simp_rw [hderiv]
    rw [sum_delta]
    exact hsecondDeriv
  have hsum1 :
      (∑ k, partialDeriv k (φ : (Fin n → ℝ) → ℝ) (fun l ↦ g l x) *
        D.hessian (g k) x (z.coordVector i x) (z.coordVector j x)) =
        -∑ k, (-b k x (z.coordVector i x) (z.coordVector j x)) * z.coordDeriv k f x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hfirstDeriv k, hD k]
    ring
  rw [HessianConnection_hessian_congr D hcompgerm,
    HessianConnection_hessian_smoothComp D hφdiff g x]
  rw [hsum2, hsum1]
  ring

/-- [kallenberg2021], Theorem 35.6, (i) ⇒ (ii), for a connection as in `HessianConnection`: it has
Christoffel symbols in all local coordinates. -/
theorem HessianConnection_exists_isChristoffelSymbol (D : HessianConnection I S)
    {n : ℕ} (z : LocalCoordinates I S n) : ∃ Γ, z.IsChristoffelSymbol D.hessian Γ := by
  classical
  have hex : ∀ k : Fin n, ∃ b, D.IsHessianOn (fun y ↦ z y k) z.source b := by
    intro k
    exact (HessianConnection_exists_isHessianOn D z.toOpenPartialHomeomorph.open_source
      (contMDiffOn_coord z k)).1
  let b : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun k ↦ Classical.choose (hex k)
  have hb (k : Fin n) : D.IsHessianOn (fun y ↦ z y k) z.source (b k) :=
    Classical.choose_spec (hex k)
  let Γ : Fin n → Fin n → Fin n → S → ℝ :=
    fun k i j x ↦ -b k x (z.coordVector i x) (z.coordVector j x)
  refine ⟨Γ, { contMDiffOn := ?_, symm := ?_, apply_coordVector := ?_ }⟩
  · intro k i j
    exact contMDiffOn_neg_isHessianOn D z (contMDiffOn_coord z k) (hb k) i j
  · intro k i j x hx
    obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I z.toOpenPartialHomeomorph.open_source
      (contMDiffOn_coord z k) hx
    change -b k x (z.coordVector i x) (z.coordVector j x) =
      -b k x (z.coordVector j x) (z.coordVector i x)
    rw [hb k g x hx hg, D.symm g x]
  · intro f x hx i j
    exact hessian_apply_coordVector_of_isHessianOn_coord D z b hb f hx i j

end Construction

end Kallenberg.Internal.StochasticGeometry
