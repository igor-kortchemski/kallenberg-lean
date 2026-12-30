/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldFoundations

/-! # Auxiliary results: Coordinates and their inverse frame

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A function smooth on an open set is differentiable at every point of the set. -/
private lemma mdifferentiableAt_of_contMDiffOn {M : Type*} [TopologicalSpace M] {H' : Type*}
    [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' M] {f : S → M} {s : Set S}
    (hf : ContMDiffOn I I' ((⊤ : ℕ∞) : WithTop ℕ∞) f s)
    (hs : IsOpen s) {x : S} (hx : x ∈ s) : MDifferentiableAt I I' f x :=
  (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (by simp)

/-- For a function with values in a normed space, `mvfderiv` agrees with `mfderiv` into the standard
model. -/
private lemma mvfderiv_eq_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : S → F) (x : S) :
    mvfderiv I g x = mfderiv I 𝓘(ℝ, F) g x := by
  ext v
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)) ((mfderiv I 𝓘(ℝ, F) g x) v) =
    ((mfderiv I 𝓘(ℝ, F) g x) v)
  rfl

/-- A map from a space to itself that eventually equals the identity has identity derivative. -/
private lemma mvfderiv_eventuallyEq_id_self {f : S → S} {x : S} (hf : f =ᶠ[𝓝 x] id) :
    mfderiv I I f x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [hf.mfderiv_eq, mfderiv_id]
  ext v
  change (tangentSpaceCast I (id x) (f x)) ((ContinuousLinearMap.id ℝ (TangentSpace I x)) v) = v
  rfl

/-- A map from a normed space to itself that eventually equals the identity has identity derivative.
-/
private lemma mvfderiv_eventuallyEq_id_model {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → F} {y : F} (hf : f =ᶠ[𝓝 y] id) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y = ContinuousLinearMap.id ℝ F := by
  rw [hf.mfderiv_eq, mfderiv_id]
  ext v
  change (tangentSpaceCast 𝓘(ℝ, F) (id y) (f y)) ((ContinuousLinearMap.id ℝ F) v) = v
  rfl

/-- On the source of local coordinates, the derivative of the coordinates and that of the inverse
are mutual inverses. -/
private lemma mvfderiv_comp_inverse_eq {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) :
    (mvfderiv I z x ∘SL mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z x) =
        ContinuousLinearMap.id ℝ (Fin n → ℝ)) ∧
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z x) ∘SL mvfderiv I z x =
        ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
  let e := z.toOpenPartialHomeomorph
  have he : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) e x :=
    mdifferentiableAt_of_contMDiffOn z.contMDiffOn e.open_source hx
  have hse : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) :=
    mdifferentiableAt_of_contMDiffOn z.contMDiffOn_symm e.open_target (e.map_source hx)
  have hev_left : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hev_right : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    exact e.right_inv hy
  have hleft : mfderiv I I (e.symm ∘ e) x =
      mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) ∘SL mfderiv I 𝓘(ℝ, Fin n → ℝ) e x :=
    mfderiv_comp_of_eq (f := e) (g := e.symm) hse he rfl
  have he' : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) e (e.symm (e x)) := by
    simpa only [e.left_inv hx] using he
  have hright : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (e ∘ e.symm) (e x) =
      mfderiv I 𝓘(ℝ, Fin n → ℝ) e (e.symm (e x)) ∘SL
        mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) :=
    mfderiv_comp_of_eq (f := e.symm) (g := e) he' hse rfl
  have hcomp_left : mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) ∘SL mfderiv I 𝓘(ℝ, Fin n → ℝ) e x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [← hleft]
    exact mvfderiv_eventuallyEq_id_self hev_left
  have hcomp_right : mfderiv I 𝓘(ℝ, Fin n → ℝ) e (e.symm (e x)) ∘SL
      mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [← hright]
    exact mvfderiv_eventuallyEq_id_model hev_right
  have hpt : mfderiv I 𝓘(ℝ, Fin n → ℝ) e (e.symm (e x)) = mfderiv I 𝓘(ℝ, Fin n → ℝ) e x :=
    mfderiv_congr_point (f := e) (e.left_inv hx)
  have hcomp_right' : mfderiv I 𝓘(ℝ, Fin n → ℝ) e x ∘SL
      mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [← hpt]
    exact hcomp_right
  have hcomp_right'' : mvfderiv I z x ∘SL
      mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [mvfderiv_eq_mfderiv]
    exact hcomp_right'
  exact ⟨hcomp_right'', hcomp_left⟩

/-- The derivative of local coordinates on their source is invertible. -/
theorem CoordinateFrame.mvfderiv_isInvertible {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) :
    (mvfderiv I z x).IsInvertible := by
  obtain ⟨h1, h2⟩ := mvfderiv_comp_inverse_eq z hx
  exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

/-- The inverse of the derivative of local coordinates on their source is the derivative of their
inverse. -/
theorem CoordinateFrame.mvfderiv_inverse_eq {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) :
    (mvfderiv I z x).inverse = mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z x) := by
  obtain ⟨h1, h2⟩ := mvfderiv_comp_inverse_eq z hx
  exact ContinuousLinearMap.inverse_eq h1 h2

/-- The derivative of a coordinate projection on `ℝ^n` is the coordinate projection. -/
private lemma mvfderiv_coord_proj {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun u : Fin n → ℝ ↦ u i) y = ContinuousLinearMap.proj i := by
  ext v
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (y i))
    ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (fun u : Fin n → ℝ ↦ u i) y) v) = v i
  have h : (fun u : Fin n → ℝ ↦ u i) = (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The coordinates of `mvfderiv I z x u` are the derivatives of the coordinate functions. -/
private lemma mvfderiv_coord_apply {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (i : Fin n) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ z y i) x u = (mvfderiv I z x u) i := by
  let e := z.toOpenPartialHomeomorph
  have he : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) e x :=
    mdifferentiableAt_of_contMDiffOn z.contMDiffOn e.open_source hx
  let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hproj : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (fun v : Fin n → ℝ ↦ v i) (e x) := by
    change MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) proj (e x)
    exact proj.mdifferentiableAt
  have hcomp := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I)
    (f := e) (g := fun v : Fin n → ℝ ↦ v i) x hproj he u
  rw [mvfderiv_coord_proj] at hcomp
  rw [← mvfderiv_eq_mfderiv (I := I) (g := e) x] at hcomp
  change mvfderiv I (fun y ↦ z y i) x u = (mvfderiv I z x u) i
  exact hcomp

/-- The derivative of local coordinates sends `∂_i` to the `i`-th standard unit vector. -/
private lemma mvfderiv_coordVector_apply {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (i : Fin n) :
    mvfderiv I z x (z.coordVector i x) = Pi.single i (1 : ℝ) := by
  have h1 := (mvfderiv_comp_inverse_eq z hx).1
  have hcoord : z.coordVector i x =
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z x)) (Pi.single i (1 : ℝ)) := by
    simp only [LocalCoordinates.coordVector]
    rw [CoordinateFrame.mvfderiv_inverse_eq z hx]
    rfl
  rw [hcoord]
  have h := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (Pi.single i (1 : ℝ))) h1
  change (mvfderiv I z x) ((mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm
    (z x)) (Pi.single i (1 : ℝ))) = Pi.single i (1 : ℝ) at h
  exact h

/-- Expansion of a tangent vector in the coordinate frame: `u = ∑ i, dx^i(u) ∂_i`. -/
theorem CoordinateFrame.expand {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (u : TangentSpace I x) :
    u = ∑ i, mvfderiv I (fun y ↦ z y i) x u • z.coordVector i x := by
  let e := z.toOpenPartialHomeomorph
  let g := mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x)
  let w := mvfderiv I z x u
  let w' : TangentSpace 𝓘(ℝ, Fin n → ℝ) (e x) := w
  let frame : Fin n → TangentSpace 𝓘(ℝ, Fin n → ℝ) (e x) :=
    fun i => (Pi.single i (1 : ℝ) : Fin n → ℝ)
  let s : Fin n → TangentSpace 𝓘(ℝ, Fin n → ℝ) (e x) := fun i => w i • frame i
  have hw : w' = ∑ i, s i := by
    change w = ∑ i, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ)
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hinv : g w' = u := by
    have h1 := (mvfderiv_comp_inverse_eq z hx).2
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L u) h1
    change (mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x)) (mvfderiv I z x u) = u at h
    change g w' = u
    exact h
  have hstep : g (∑ i, s i) = ∑ i, w i • g (frame i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [s]
    rw [map_smul]
  have hframe (i : Fin n) : g (frame i) = z.coordVector i x := by
    dsimp only [g, frame]
    simp only [LocalCoordinates.coordVector]
    rw [CoordinateFrame.mvfderiv_inverse_eq z hx]
    rfl
  have hfinal (i : Fin n) : w i • g (frame i) =
      mvfderiv I (fun y ↦ z y i) x u • z.coordVector i x := by
    have hwi : w i = mvfderiv I (fun y ↦ z y i) x u := by
      dsimp only [w]
      exact (mvfderiv_coord_apply z hx i u).symm
    rw [hwi, hframe i]
    rfl
  conv_lhs => rw [← hinv]
  rw [hw]
  rw [hstep]
  exact Finset.sum_congr rfl (fun i _ => hfinal i)

/-- Check of `LocalCoordinates.coordVector` and `LocalCoordinates.coordDeriv`: `dx^k(∂_i)` is `1` if
`i = k` and `0` otherwise, and `∂_i f = df(∂_i)` for a function `f` that is differentiable at `x`.
-/
theorem mvfderiv_coordVector {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (i : Fin n) :
    (∀ k, mvfderiv I (fun y ↦ z y k) x (z.coordVector i x) = if i = k then 1 else 0) ∧
      ∀ f : S → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f x → mvfderiv I f x (z.coordVector i x) = z.coordDeriv i f x := by
  let e := z.toOpenPartialHomeomorph
  have he : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) e x :=
    mdifferentiableAt_of_contMDiffOn z.contMDiffOn e.open_source hx
  have hse : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I e.symm (e x) :=
    mdifferentiableAt_of_contMDiffOn z.contMDiffOn_symm e.open_target (e.map_source hx)
  have hcoord : z.coordVector i x =
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e x)) (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    simp only [LocalCoordinates.coordVector]
    rw [CoordinateFrame.mvfderiv_inverse_eq z hx]
    rfl
  constructor
  · intro k
    rw [mvfderiv_coord_apply z hx k (z.coordVector i x)]
    rw [mvfderiv_coordVector_apply z hx i]
    simp [Pi.single_apply, eq_comm]
  · intro f hf
    have hfy : MDifferentiableAt I 𝓘(ℝ, ℝ) f (e.symm (e x)) := by
      simpa only [e.left_inv hx] using hf
    have hcomp := mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, Fin n → ℝ))
      (f := e.symm) (g := f) (e x) hfy hse (Pi.single i (1 : ℝ) : Fin n → ℝ)
    have hcomp' : mvfderiv 𝓘(ℝ, Fin n → ℝ) (f ∘ e.symm) (e x) (Pi.single i (1 : ℝ) : Fin n → ℝ) =
        mvfderiv I f x (z.coordVector i x) := by
      rw [hcoord]
      rw [e.left_inv hx] at hcomp
      exact hcomp
    rw [← hcomp']
    change mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y ↦ f (e.symm y)) (e x) (Pi.single i (1 : ℝ) : Fin n → ℝ) =
      partialDeriv i (fun y ↦ f (e.symm y)) (e x)
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (fun y ↦ f (e.symm y)) (e x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)) (Pi.single i 1)) = _
    have hfrom : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)) (Pi.single i (1 : ℝ) : Fin n → ℝ) =
        (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      change (tangentSpaceCastModel (𝓘(ℝ, Fin n → ℝ)) (e x)) (Pi.single i (1 : ℝ)) =
        (Pi.single i (1 : ℝ) : Fin n → ℝ)
      rfl
    rw [hfrom]
    rfl

/-- Check of `LocalCoordinates.coordVector`: a bilinear form is `∑_{i,j} b_{ij} dx^i ⊗ dx^j`, with
`b_{ij} = b(∂_i, ∂_j)`. -/
theorem eq_sum_apply_coordVector {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (u v : TangentSpace I x) :
    b u v = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) *
      (mvfderiv I (fun y ↦ z y i) x u * mvfderiv I (fun y ↦ z y j) x v) := by
  let α : Fin n → ℝ := fun i => mvfderiv I (fun y ↦ z y i) x u
  let β : Fin n → ℝ := fun j => mvfderiv I (fun y ↦ z y j) x v
  have hu : u = ∑ i, α i • z.coordVector i x := CoordinateFrame.expand z hx u
  have hv : v = ∑ j, β j • z.coordVector j x := CoordinateFrame.expand z hx v
  have hb1 : b (∑ i, α i • z.coordVector i x) = ∑ i, α i • b (z.coordVector i x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul]
  have hb2 (i : Fin n) : b (z.coordVector i x) (∑ j, β j • z.coordVector j x) =
      ∑ j, β j * b (z.coordVector i x) (z.coordVector j x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, smul_eq_mul]
  have hs1 : (∑ i, α i • b (z.coordVector i x)) (∑ j, β j • z.coordVector j x) =
      ∑ i, α i * (b (z.coordVector i x) (∑ j, β j • z.coordVector j x)) := by
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_apply, smul_eq_mul]
  calc
    b u v = b (∑ i, α i • z.coordVector i x) (∑ j, β j • z.coordVector j x) := by rw [hu, hv]
    _ = (∑ i, α i • b (z.coordVector i x)) (∑ j, β j • z.coordVector j x) := by rw [hb1]
    _ = ∑ i, α i * (b (z.coordVector i x) (∑ j, β j • z.coordVector j x)) := hs1
    _ = ∑ i, α i * (∑ j, β j * b (z.coordVector i x) (z.coordVector j x)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hb2 i]
    _ = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) * (α i * β j) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
    _ = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) *
          (mvfderiv I (fun y ↦ z y i) x u * mvfderiv I (fun y ↦ z y j) x v) := by
        rfl

/-- Check of the Cartesian coordinates: `∂_i` is the unit vector `i`, and `∂_i f` is the partial
derivative of the library. -/
theorem cartesian_coordVector_and_coordDeriv {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (LocalCoordinates.cartesian n).source = Set.univ ∧
      (LocalCoordinates.cartesian n).coordVector i x = (Pi.single i (1 : ℝ) : Fin n → ℝ) ∧
      ∀ f : (Fin n → ℝ) → ℝ, (LocalCoordinates.cartesian n).coordDeriv i f x = partialDeriv i f x := by
  have hsource : (LocalCoordinates.cartesian n).source = Set.univ := rfl
  have hcoord : (LocalCoordinates.cartesian n).coordVector i x =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    simp only [LocalCoordinates.coordVector]
    rw [CoordinateFrame.mvfderiv_inverse_eq (LocalCoordinates.cartesian n) (x := x)
      (by simp [LocalCoordinates.cartesian, LocalCoordinates.source])]
    have hsymm : ⇑(LocalCoordinates.cartesian n).toOpenPartialHomeomorph.symm = fun y => y := rfl
    have hx0 : (LocalCoordinates.cartesian n) x = x := rfl
    rw [hsymm, hx0]
    change (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) id x) (Pi.single i (1 : ℝ) : Fin n → ℝ) =
      (Pi.single i (1 : ℝ) : Fin n → ℝ)
    rw [mfderiv_id]
    rfl
  refine ⟨hsource, hcoord, ?_⟩
  intro f
  rfl

end Kallenberg.Internal.StochasticGeometry
