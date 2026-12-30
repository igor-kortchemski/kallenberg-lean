/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FirstVariation
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
public import Kallenberg.Internal.StochasticGeometry.RadialCoordinates
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Auxiliary results: Normal coordinates without separation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`: normal
coordinates of a metric around a point. They are the radial coordinates of the equation of
geodesics, followed by a linear map that makes the matrix of the metric at the point the identity.
The manifold need not be separated. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### Change of coordinates -/

/-- Local coordinates followed by a diffeomorphism `f` between open sets of `ℝ^n` are local
coordinates. The new domain is the part of the old one that is mapped to the domain of `f`. -/
theorem NormalChart.exists_comp (z : LocalCoordinates I S n) (f : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (hf : ContDiffOn ℝ ∞ f f.source) (hf' : ContDiffOn ℝ ∞ f.symm f.target) :
    ∃ z' : LocalCoordinates I S n, z'.source = z.source ∩ z ⁻¹' f.source ∧ ∀ y, z' y = f (z y) := by
  let e := z.toOpenPartialHomeomorph
  refine ⟨⟨e.trans f, ?_, ?_⟩, e.trans_source f, fun y ↦ rfl⟩
  · refine hf.contMDiffOn.comp (z.contMDiffOn.mono fun y hy ↦ ?_) fun y hy ↦ ?_
    · exact ((e.trans_source f).subset hy).1
    · exact ((e.trans_source f).subset hy).2
  · refine z.contMDiffOn_symm.comp (hf'.contMDiffOn.mono fun y hy ↦ ?_) fun y hy ↦ ?_
    · exact ((e.trans_target f).subset hy).1
    · exact ((e.trans_target f).subset hy).2

/-- The derivative of a function of the coordinates. -/
private lemma mvfderiv_comp_coord (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {g : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g φ (z x)) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (z y)) x u = φ (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) := by
  have hz : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) z x :=
    (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  refine (mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I) (f := z) (g := g) x hg.differentiableAt.mdifferentiableAt hz u).trans ?_
  rw [mvfderiv_eq_fderiv, hg.fderiv]
  rfl

/-- If the derivative at `z x` of the change of coordinates has the matrix `B`, the differentials of
the coordinates at `x` are transformed by `B`. -/
private lemma mvfderiv_change (z z' : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {f : (Fin n → ℝ) → Fin n → ℝ}
    (hz' : ∀ y, z' y = f (z y)) {B : Matrix (Fin n) (Fin n) ℝ} {L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hL : ∀ v, L v = B.mulVec v)
    (hf : HasFDerivAt f L (z x)) (k : Fin n) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ z' y k) x u = ∑ j, B k j * mvfderiv I (fun y ↦ z y j) x u := by
  have h1 : (fun y ↦ z' y k) = fun y ↦ (fun v ↦ f v k) (z y) := funext fun y ↦ congrFun (hz' y) k
  have h2 := mvfderiv_comp_coord z hx (hasFDerivAt_pi'.1 hf k) u
  have h3 : ∀ j, mvfderiv I (fun y ↦ z y j) x u = (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u : Fin n → ℝ) j := fun j ↦
    mvfderiv_comp_coord z hx (hasFDerivAt_apply (𝕜 := ℝ) j (z x)) u
  rw [h1]
  refine h2.trans ?_
  simp only [h3]
  exact congrFun (hL _) k

/-! ### The matrix of the metric at one point -/

section Metric

variable [IsManifold I ∞ S]

/-- The matrix of a metric at a point of the domain of the coordinates is a product `Bᵀ B` with `B`
invertible. -/
private lemma exists_factor (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B.det ∧ z.metricMatrix ρ x = B.transpose * B := by
  open scoped MatrixOrder in
  have hpos : (z.metricMatrix ρ x).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
    · ext i j
      exact ρ.symm x _ _
    · let v : TangentSpace I x := ∑ i, u i • z.coordVector i x
      have hv : star u ⬝ᵥ (z.metricMatrix ρ x).mulVec u = ρ.inner x v v := by
        have h1 : ∀ w : TangentSpace I x, ρ.inner x w v = ∑ j, u j * ρ.inner x w (z.coordVector j x) := fun w ↦ by
          simp only [v, map_sum, map_smul, smul_eq_mul]
        have h2 : ρ.inner x v v = ∑ i, u i * ρ.inner x (z.coordVector i x) v := by
          rw [h1 v]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [ρ.symm]
        rw [h2]
        simp only [h1, dotProduct, Matrix.mulVec, star_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
      rw [hv]
      by_cases h0 : v = 0
      · rw [h0, map_zero]
      · exact (ρ.pos x v h0).le
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.nonneg
  have hB' : z.metricMatrix ρ x = B.transpose * B := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨B, ?_, hB'⟩
  have h := KoszulSymbols.unit ρ z hx
  rw [hB', Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- If the differentials of the coordinates `z'` are those of `z` transformed by `B`, and the matrix
of the metric in `z` is `Bᵀ B`, then its matrix in `z'` is the identity. -/
private lemma metricMatrix_eq_one (ρ : SmoothRiemannianMetric I S) (z z' : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (hx' : x ∈ z'.source)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : z.metricMatrix ρ x = B.transpose * B)
    (hd : ∀ k (u : TangentSpace I x), mvfderiv I (fun y ↦ z' y k) x u = ∑ j, B k j * mvfderiv I (fun y ↦ z y j) x u) :
    z'.metricMatrix ρ x = 1 := by
  have h1 : ∀ u v : TangentSpace I x, ρ.inner x u v = ∑ k, mvfderiv I (fun y ↦ z' y k) x u * mvfderiv I (fun y ↦ z' y k) x v := fun u v ↦ by
    rw [eq_sum_apply_coordVector z hx (ρ.inner x) u v]
    have h2 : ∀ i j, ρ.inner x (z.coordVector i x) (z.coordVector j x) = ∑ k, B k i * B k j := fun i j ↦
      (congrFun (congrFun hB i) j).trans (Matrix.mul_apply ..)
    simp only [h2, hd, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  ext i j
  refine (h1 _ _).trans ?_
  simp only [(mvfderiv_coordVector z' hx' _).1]
  simp [Matrix.one_apply]

/-! ### Geodesics of the metric in coordinates -/

/-- At the times when a geodesic of the metric is in the domain of the coordinates `z`, the pair of
its coordinates and of their derivatives solves the equation of geodesics with the coefficients
`metricChristoffel`. -/
theorem NormalChart.hasDerivAt_phase (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) {γ : ℝ → S} {J : Set ℝ}
    (hγ : IsMetricGeodesicOn ρ γ J) {t : ℝ} (ht : t ∈ J) (hx : γ t ∈ z.source) :
    HasDerivAt (fun s ↦ (z (γ s), fun k ↦ deriv (fun r ↦ z (γ r) k) s))
      (GeodesicFlow.field z (z.metricChristoffel ρ) (z (γ t), fun k ↦ deriv (fun r ↦ z (γ r) k) t)) t := by
  have hm := FirstVariation.motion_of_isMetricGeodesicOn ρ hγ ht z hx
  have hq : ContDiffAt ℝ ∞ (fun r ↦ z (γ r)) t :=
    (ContMDiffAt.comp t (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx))
      (hγ.2.2.1.contMDiffAt (hγ.1.mem_nhds ht))).contDiffAt
  have hq' : ∀ k, ContDiffAt ℝ ∞ (fun r ↦ z (γ r) k) t := fun k ↦ contDiffAt_pi.1 hq k
  have h1 : HasDerivAt (fun s ↦ z (γ s)) (fun k ↦ deriv (fun r ↦ z (γ r) k) t) t :=
    hasDerivAt_pi.2 fun k ↦ ((hq' k).differentiableAt (by simp)).hasDerivAt
  refine h1.prodMk (hasDerivAt_pi.2 fun k ↦ ?_)
  have h2 : ContDiffAt ℝ ∞ (deriv fun r ↦ z (γ r) k) t := ((hq' k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h3 := (h2.differentiableAt (by simp)).hasDerivAt
  rw [hm k] at h3
  have h4 : z.toOpenPartialHomeomorph.symm (z (γ t)) = γ t := z.toOpenPartialHomeomorph.left_inv hx
  simpa only [h4] using h3

end Metric

/-! ### Normal coordinates -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- Check of `LocalCoordinates.IsNormalAt`: there are normal coordinates of the metric around every
point. So condition (i) of [kallenberg2021], Theorem 35.21, is never true for lack of such
coordinates. -/
theorem exists_isNormalAt (ρ : SmoothRiemannianMetric I S) (x : S) : ∃ z : LocalCoordinates I S (Module.finrank ℝ E), z.IsNormalAt ρ x := by
  obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨e, hxe, he0, he', he, hes, hrad⟩ := RadialCoordinates.exists_radialChart z hx (KoszulSymbols.smooth ρ z)
  obtain ⟨B, hBu, hB⟩ := exists_factor ρ z hx
  let L : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (B.toLinearEquiv' (B.invertibleOfIsUnitDet hBu)).toContinuousLinearEquiv
  have hL : ∀ v, L v = B.mulVec v := fun v ↦ rfl
  let f := e.transHomeomorph L.toHomeomorph
  have hf : ContDiffOn ℝ ∞ f f.source := L.contDiff.comp_contDiffOn he
  have hf' : ContDiffOn ℝ ∞ f.symm f.target := hes.comp L.symm.contDiff.contDiffOn fun y hy ↦ hy
  obtain ⟨z', hsrc, hz'⟩ := NormalChart.exists_comp z f hf hf'
  have hx' : x ∈ z'.source := by
    rw [hsrc]
    exact ⟨hx, hxe⟩
  have hfd : HasFDerivAt f (L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] _) (z x) := L.hasFDerivAt.comp (z x) he'
  refine ⟨z', hx', metricMatrix_eq_one ρ z z' hx hx' hB (mvfderiv_change z z' hx hz' (L := L) hL hfd), ?_⟩
  intro γ J t₀ hγ ht₀ hγ0 hmaps
  have hmaps' : ∀ t ∈ J, γ t ∈ z.source ∧ z (γ t) ∈ e.source := fun t ht ↦ by
    have h := hmaps ht
    rw [hsrc] at h
    exact h
  have h1 := hrad J t₀ (fun s ↦ (z (γ s), fun k ↦ deriv (fun r ↦ z (γ r) k) s)) hγ.1 hγ.2.1 ht₀ (congrArg z hγ0)
    fun t ht ↦ ⟨(hmaps' t ht).2, NormalChart.hasDerivAt_phase ρ z hγ ht (hmaps' t ht).1⟩
  refine ⟨L fun k ↦ deriv (fun r ↦ z (γ r) k) t₀, fun t ht ↦ ?_⟩
  have h2 : z' (γ t) = L (e (z (γ t))) := hz' _
  have h3 : z' x = L (e (z x)) := hz' _
  rw [h2, h3, he0, map_zero, zero_add, ← map_smul]
  exact congrArg L (h1 t ht)

end Kallenberg.Internal.StochasticGeometry
