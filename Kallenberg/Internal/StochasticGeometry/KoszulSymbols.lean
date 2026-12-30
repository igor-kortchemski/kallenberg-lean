/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GermHessian
-- opened for the private lemma `frame_contMDiffAt`
import all Kallenberg.Internal.StochasticGeometry.FrameComponents
-- opened for the private lemma `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Auxiliary results: Metric symbols in arbitrary charts

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section Coordinates

variable {n : ℕ}

/-- The partial derivative in local coordinates of a function that is smooth on their domain is
smooth there. -/
private lemma contMDiffOn_coordDeriv (z : LocalCoordinates I S n) (i : Fin n) {f : S → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f z.source) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (z.coordDeriv i f) z.source := by
  let e := z.toOpenPartialHomeomorph
  have hF : ContDiffOn ℝ ∞ (fun y ↦ f (e.symm y)) e.target :=
    (hf.comp z.contMDiffOn_symm fun y hy ↦ e.map_target hy).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ fun y ↦ f (e.symm y)) e.target :=
    hF.fderiv_of_isOpen e.open_target (by simp)
  have hp : ContDiffOn ℝ ∞ (partialDeriv i fun y ↦ f (e.symm y)) e.target :=
    hd.clm_apply contDiffOn_const
  exact hp.contMDiffOn.comp z.contMDiffOn fun y hy ↦ e.map_source hy

variable [IsManifold I ∞ S]

/-- The coordinate vector fields commute. -/
private lemma mlieBracket_coordVector [CompleteSpace E] (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (i j : Fin n) : VectorField.mlieBracket I (z.coordVector i) (z.coordVector j) x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  let V : Fin n → ∀ y : Fin n → ℝ, TangentSpace 𝓘(ℝ, Fin n → ℝ) y := fun i _ ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hV : ∀ i y, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent
      (fun y ↦ (Bundle.TotalSpace.mk' (Fin n → ℝ) y (V i y) : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) y := fun i y ↦
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hz : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ z x :=
    z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)
  have h := VectorField.mpullback_mlieBracket (hV i (z x)) (hV j (z x)) hz (by simp)
  have h0 : VectorField.mlieBracket 𝓘(ℝ, Fin n → ℝ) (V i) (V j) (z x) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    simp [V, VectorField.lieBracketWithin]
    rfl
  rw [VectorField.mpullback_apply, h0, map_zero] at h
  exact h.symm

end Coordinates

section Metric

variable [IsManifold I ∞ S] {n : ℕ}

/-- The entries of the matrix of a metric are smooth on the domain of the coordinates. -/
private lemma contMDiffOn_metricMatrix (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ z.metricMatrix ρ x i j) z.source :=
  FrameComponents.two_component z ρ.toSmoothBilinearForm i j

/-- The matrix of a Riemannian metric in local coordinates is invertible on their domain. -/
theorem KoszulSymbols.unit (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n)
    {x : S} (hx : x ∈ z.source) : IsUnit (z.metricMatrix ρ x).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (z.metricMatrix ρ x).mulVecLin).2 fun u hu ↦ ?_
  let v : TangentSpace I x := ∑ i, u i • z.coordVector i x
  have hv : ∀ i, ρ.inner x (z.coordVector i x) v = 0 := fun i ↦ by
    have h : (z.metricMatrix ρ x).mulVec u i = 0 := congrFun hu i
    rw [← h]
    simp only [v, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvv : ρ.inner x v v = 0 := by
    rw [ρ.symm]
    conv_lhs => rw [show ρ.inner x v v = ρ.inner x v (∑ i, u i • z.coordVector i x) from rfl]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, ρ.symm, hv i, smul_zero]
  have hv0 : v = 0 := by
    by_contra hne
    exact (ρ.pos x v hne).ne' hvv
  funext k
  have h := congrArg (mvfderiv I (fun y ↦ z y k) x) hv0
  simp only [v, map_sum, map_smul, map_zero, smul_eq_mul] at h
  simpa [(mvfderiv_coordVector z hx _).1 k] using h

/-- The functions `metricChristoffel` with the upper index lowered:
`2 ∑_k ρ_{lk} Γ^k_{ij} = ∂_i ρ_{lj} + ∂_j ρ_{il} - ∂_l ρ_{ij}`. -/
theorem KoszulSymbols.lower (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n)
    {x : S} (hx : x ∈ z.source) (l i j : Fin n) :
    2 * ∑ k, z.metricMatrix ρ x l k * z.metricChristoffel ρ k i j x =
      z.coordDeriv i (fun y ↦ z.metricMatrix ρ y l j) x +
      z.coordDeriv j (fun y ↦ z.metricMatrix ρ y i l) x -
      z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) x := by
  let G := z.metricMatrix ρ x
  let c : Fin n → ℝ := fun l ↦ z.coordDeriv i (fun y ↦ z.metricMatrix ρ y l j) x +
    z.coordDeriv j (fun y ↦ z.metricMatrix ρ y i l) x - z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) x
  have hG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (KoszulSymbols.unit ρ z hx)
  have h1 : (fun k ↦ z.metricChristoffel ρ k i j x) = (1 / 2 : ℝ) • G⁻¹.mulVec c := rfl
  have h2 : ∑ k, z.metricMatrix ρ x l k * z.metricChristoffel ρ k i j x =
      G.mulVec (fun k ↦ z.metricChristoffel ρ k i j x) l := rfl
  rw [h2, h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  change 2 * (1 / 2 * c l) = c l
  ring

omit [IsManifold I ∞ S] in
/-- The determinant of a matrix with smooth entries is smooth. -/
private lemma contMDiffOn_det {A : S → Matrix (Fin n) (Fin n) ℝ} {U : Set S}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ A x i j) U) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A x).det) U := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ ↦ contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ ↦ hA _ _)

omit [IsManifold I ∞ S] in
/-- The entries of the inverse of an invertible matrix with smooth entries are smooth. -/
private lemma contMDiffOn_inv {A : S → Matrix (Fin n) (Fin n) ℝ} {U : Set S}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ A x i j) U) (hU : ∀ x ∈ U, IsUnit (A x).det) (k l : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A x)⁻¹ k l) U := by
  have hadj : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A x).adjugate k l) U := by
    simp only [Matrix.adjugate_apply]
    refine contMDiffOn_det fun i j ↦ ?_
    by_cases h : i = l
    · subst h
      simpa using contMDiffOn_const
    · simpa [Matrix.updateRow_ne h] using hA i j
  have hdet : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ((A x).det)⁻¹) U := fun x hx ↦
    ((contDiffAt_inv ℝ (hU x hx).ne_zero).contMDiffAt).comp_contMDiffWithinAt x (contMDiffOn_det hA x hx)
  refine (hdet.mul hadj).congr fun x _ ↦ ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The functions `metricChristoffel` are smooth on the domain of the coordinates. No separation of
the manifold is needed. -/
theorem KoszulSymbols.smooth (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) :
    ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (z.metricChristoffel ρ k i j) z.source := by
  intro k i j
  have hG := contMDiffOn_metricMatrix ρ z
  exact contMDiffOn_const.mul (contMDiffOn_finsetSum fun l _ ↦
    (contMDiffOn_inv hG (fun x hx ↦ KoszulSymbols.unit ρ z hx) k l).mul
      (((contMDiffOn_coordDeriv z i (hG l j)).add (contMDiffOn_coordDeriv z j (hG i l))).sub
        (contMDiffOn_coordDeriv z l (hG i j))))

end Metric

section Symbols

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {n : ℕ}

/-- A coordinate vector field agrees near a point of the domain of the coordinates with a smooth
vector field. -/
private lemma exists_section_eq_coordVector [T2Space S] (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (j : Fin n) : ∃ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ᶠ y in 𝓝 x, V y = z.coordVector j y := by
  have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  obtain ⟨q, -, hq, -, hq1⟩ := SmoothCutoff.cutoff I isCompact_singleton ho (Set.singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hq1
  refine ⟨⟨fun y ↦ q y • z.coordVector j y, ?_⟩, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport q.contMDiff.contMDiffOn ho hq
      fun y hy ↦ (frame_contMDiffAt z hy j).contMDiffWithinAt
  · filter_upwards [hq1] with y hy
    change q y • z.coordVector j y = _
    rw [hy, one_smul]

/-- For the Levi-Civita connection the components of `D_{∂_i} V`, where `V = ∂_j` near `x`, satisfy
the formula of Koszul. -/
private lemma two_mul_inner_leviCivita (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) {x : S}
    (hx : x ∈ z.source) (l i j : Fin n) {V : ∀ y : S, TangentSpace I y} (hV : ∀ᶠ y in 𝓝 x, V y = z.coordVector j y) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    2 * ρ.inner x (CovariantDerivative.leviCivitaConnection I S V x (z.coordVector i x)) (z.coordVector l x) =
      z.coordDeriv i (fun y ↦ z.metricMatrix ρ y l j) x + z.coordDeriv j (fun y ↦ z.metricMatrix ρ y i l) x -
        z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) x := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  have hd : ∀ i, MDifferentiableAt I I.tangent
      (fun y ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) y (z.coordVector i y)) x := fun i ↦
    (frame_contMDiffAt z hx i).mdifferentiableAt (by simp)
  have hdV : MDifferentiableAt I I.tangent (fun y ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) y (V y)) x :=
    (hd j).congr_of_eventuallyEq (hV.mono fun y hy ↦ by simp only [hy])
  have hb1 := mlieBracket_coordVector z hx i l
  have hb2 : VectorField.mlieBracket I V (z.coordVector i) x = 0 :=
    (EventuallyEq.mlieBracket_vectorField_eq hV (EventuallyEq.refl _ (z.coordVector i))).trans
      (mlieBracket_coordVector z hx j i)
  have hb3 : VectorField.mlieBracket I (z.coordVector l) V x = 0 :=
    (EventuallyEq.mlieBracket_vectorField_eq (EventuallyEq.refl _ (z.coordVector l)) hV).trans
      (mlieBracket_coordVector z hx l j)
  have h : ρ.inner x (CovariantDerivative.leviCivitaConnection I S V x (z.coordVector i x)) (z.coordVector l x) =
      (mvfderiv I (fun y ↦ ρ.inner y (V y) (z.coordVector l y)) x (z.coordVector i x) +
        mvfderiv I (fun y ↦ ρ.inner y (z.coordVector l y) (z.coordVector i y)) x (V x) -
        mvfderiv I (fun y ↦ ρ.inner y (z.coordVector i y) (V y)) x (z.coordVector l x) -
        ρ.inner x (V x) (VectorField.mlieBracket I (z.coordVector i) (z.coordVector l) x) -
        ρ.inner x (z.coordVector l x) (VectorField.mlieBracket I V (z.coordVector i) x) +
        ρ.inner x (z.coordVector i x) (VectorField.mlieBracket I (z.coordVector l) V x)) / 2 :=
    CovariantDerivative.leviCivitaConnection_apply_inner I (hd i) hdV (hd l)
  have hG : ∀ a b c, mvfderiv I (fun y ↦ z.metricMatrix ρ y a b) x (z.coordVector c x) =
      z.coordDeriv c (fun y ↦ z.metricMatrix ρ y a b) x := fun a b c ↦
    (mvfderiv_coordVector z hx c).2 _ (((contMDiffOn_metricMatrix ρ z a b).contMDiffAt
      (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have e1 : (fun y ↦ ρ.inner y (V y) (z.coordVector l y)) =ᶠ[𝓝 x] fun y ↦ z.metricMatrix ρ y l j :=
    hV.mono fun y hy ↦ by
      simp only [hy]
      exact ρ.symm y _ _
  have e2 : (fun y ↦ ρ.inner y (z.coordVector l y) (z.coordVector i y)) = fun y ↦ z.metricMatrix ρ y i l :=
    funext fun y ↦ ρ.symm y _ _
  have e3 : (fun y ↦ ρ.inner y (z.coordVector i y) (V y)) =ᶠ[𝓝 x] fun y ↦ z.metricMatrix ρ y i j :=
    hV.mono fun y hy ↦ by
      simp only [hy]
      rfl
  have d1 : mvfderiv I (fun y ↦ ρ.inner y (V y) (z.coordVector l y)) x (z.coordVector i x) =
      z.coordDeriv i (fun y ↦ z.metricMatrix ρ y l j) x := by
    rw [← hG]
    exact DFunLike.congr_fun (mvfderiv_congr_of_eventuallyEq e1) _
  have d2 : mvfderiv I (fun y ↦ ρ.inner y (z.coordVector l y) (z.coordVector i y)) x (V x) =
      z.coordDeriv j (fun y ↦ z.metricMatrix ρ y i l) x := by
    rw [← hG, e2, hV.self_of_nhds]
  have d3 : mvfderiv I (fun y ↦ ρ.inner y (z.coordVector i y) (V y)) x (z.coordVector l x) =
      z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) x := by
    rw [← hG]
    exact DFunLike.congr_fun (mvfderiv_congr_of_eventuallyEq e3) _
  rw [h, hb1, hb2, hb3, d1, d2, d3]
  simp only [map_zero]
  ring

/-- On the domain of the coordinates, the Christoffel symbols of the Riemannian connection of `ρ`
are the functions `metricChristoffel`. -/
private lemma eq_metricChristoffel [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    (hD : D.IsRiemannianConnection ρ) {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hΓ : z.IsChristoffelSymbol D.hessian Γ) {x : S} (hx : x ∈ z.source) (k i j : Fin n) :
    Γ k i j x = z.metricChristoffel ρ k i j x := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  obtain ⟨V, hV⟩ := exists_section_eq_coordVector z hx j
  let w : TangentSpace I x := CovariantDerivative.leviCivitaConnection I S V x (z.coordVector i x)
  have hw : ∀ k, mvfderiv I (fun y ↦ z y k) x w = Γ k i j x := fun k ↦ by
    obtain ⟨⟨g, hg⟩, hk⟩ := LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ hx k
    have h1 : D.hessian g x (z.coordVector i x) (V x) =
        mvfderiv I (fun y ↦ mvfderiv I g y (V y)) x (z.coordVector i x) - mvfderiv I g x w :=
      hD g V x (z.coordVector i x)
    have h2 : (fun y ↦ mvfderiv I g y (V y)) =ᶠ[𝓝 x] fun _ ↦ if j = k then (1 : ℝ) else 0 := by
      filter_upwards [hV, hg.eventually_nhds, z.toOpenPartialHomeomorph.open_source.mem_nhds hx] with y h3 h4 h5
      rw [h3, ← (mvfderiv_coordVector z h5 j).1 k]
      exact DFunLike.congr_fun (mvfderiv_congr_of_eventuallyEq h4) _
    have h3 : mvfderiv I (fun y ↦ mvfderiv I g y (V y)) x (z.coordVector i x) = 0 := by
      rw [mvfderiv_congr_of_eventuallyEq h2]
      simp [mvfderiv_const]
    rw [hk g hg i j, ← hV.self_of_nhds, h1, h3, zero_sub, neg_neg]
    exact (DFunLike.congr_fun (mvfderiv_congr_of_eventuallyEq hg) _).symm
  let G := z.metricMatrix ρ x
  have h1 : ∀ l, G.mulVec (fun k ↦ Γ k i j x) l = G.mulVec (fun k ↦ z.metricChristoffel ρ k i j x) l := fun l ↦ by
    have h2 := two_mul_inner_leviCivita ρ z hx l i j hV
    rw [← KoszulSymbols.lower ρ z hx l i j] at h2
    have h3 : ρ.inner x w (z.coordVector l x) = G.mulVec (fun k ↦ Γ k i j x) l := by
      rw [ρ.symm, CoordinateFrame.expand z hx w, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, hw k, smul_eq_mul, mul_comm]
        rfl
    exact h3.symm.trans (mul_left_cancel₀ two_ne_zero h2)
  have hinj : Function.Injective G.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (KoszulSymbols.unit ρ z hx))
  exact congrFun (hinj (funext h1)) k

/-- The Riemannian connection of `ρ` has the Christoffel symbols `metricChristoffel` in all local
coordinates. The number of coordinates is arbitrary, and the domain may be empty. -/
theorem KoszulSymbols.symbols [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    (hD : D.IsRiemannianConnection ρ) (z : LocalCoordinates I S n) :
    z.IsChristoffelSymbol D.hessian (z.metricChristoffel ρ) := by
  obtain ⟨Γ, hΓ⟩ := Kallenberg.HessianConnection.exists_isChristoffelSymbol D z
  have h := fun {x : S} (hx : x ∈ z.source) (k i j : Fin n) ↦ eq_metricChristoffel hD hΓ hx k i j
  refine ⟨KoszulSymbols.smooth ρ z, fun k i j x hx ↦ ?_, fun f x hx i j ↦ ?_⟩
  · rw [← h hx, ← h hx, hΓ.symm k i j x hx]
  · rw [hΓ.apply_coordVector f x hx i j]
    simp only [h hx]

end Symbols

end Kallenberg.Internal.StochasticGeometry
