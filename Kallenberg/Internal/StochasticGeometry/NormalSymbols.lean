/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! # Auxiliary results: Polarization in straightening coordinates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Straight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- A geodesic on an open interval is a geodesic on every open subinterval. -/
private lemma isGeodesicOn_mono {D : HessianConnection I S} {γ : ℝ → S} {J K : Set ℝ} (hγ : IsGeodesicOn D γ J)
    (hK : IsOpen K) (hK' : K.OrdConnected) (hKJ : K ⊆ J) : IsGeodesicOn D γ K :=
  ⟨hK, hK', hγ.2.2.1.mono hKJ, fun f g t ht hg ↦ hγ.2.2.2 f g t (hKJ ht) hg⟩

/-- A symmetric bilinear form that vanishes on the diagonal is zero. -/
private lemma apply_eq_zero_of_diagonal {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ u v, b u v = b v u) (h0 : ∀ u, b u u = 0) (u v : V) : b u v = 0 := by
  have hB : b.toBilinForm.IsSymm := ⟨fun x y ↦ hs x y⟩
  have hpol := hB.polarization u v
  simp only [ContinuousLinearMap.toBilinForm_apply] at hpol
  rw [hpol, h0 (u + v), h0 u, h0 v]
  simp

variable [BoundarylessManifold I S] {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}

/-- If all geodesics through the point `x` are straight lines in the local coordinates `z`, as long
as they stay in the domain of `z`, then the Christoffel symbols in these coordinates vanish at `x`.
No metric is involved. -/
theorem NormalSymbols.vanish [T2Space S] (D : HessianConnection I S) {x : S} (hx : x ∈ z.source)
    (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    (hstraight : ∀ (γ : ℝ → S) (J : Set ℝ) (t₀ : ℝ), IsGeodesicOn D γ J →
      t₀ ∈ J → γ t₀ = x → Set.MapsTo γ J z.source →
      ∃ c : Fin n → ℝ, ∀ t ∈ J, z (γ t) = z x + (t - t₀) • c) :
    ∀ k i j, Γ k i j x = 0 := by
  intro k i j
  obtain ⟨⟨g, hg⟩, hneg⟩ := LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ hx k
  rw [hneg g hg i j, neg_eq_zero]
  refine apply_eq_zero_of_diagonal (V := TangentSpace I x) (D.hessian g x) (D.symm g x) (fun u ↦ ?_) _ _
  obtain ⟨ε, hε, γ, hγ, hγ0, -, -, -, h2⟩ := GeodesicFlow.exists_velocity D x u
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hcont : Tendsto γ (𝓝 0) (𝓝 x) := by
    have h := (hγ.2.2.1.contMDiffAt (isOpen_Ioo.mem_nhds h0)).continuousAt.tendsto
    rwa [hγ0] at h
  -- a smaller interval on which the geodesic stays in the chart
  obtain ⟨η, hη, hηz⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (z.toOpenPartialHomeomorph.open_source.mem_nhds hx))
  have hδ : 0 < min ε η := lt_min hε hη
  have h0' : (0 : ℝ) ∈ Set.Ioo (-min ε η) (min ε η) := ⟨by linarith, hδ⟩
  have hsub : Set.Ioo (-min ε η) (min ε η) ⊆ Set.Ioo (-ε) ε :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hmaps : Set.MapsTo γ (Set.Ioo (-min ε η) (min ε η)) z.source := fun t ht ↦ by
    refine hηz ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε η], ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨c, hc⟩ := hstraight γ _ 0 (isGeodesicOn_mono hγ isOpen_Ioo Set.ordConnected_Ioo hsub) h0' hγ0 hmaps
  -- the coordinate `k` is affine along the geodesic near time `0`
  have hline : (fun s ↦ g (γ s)) =ᶠ[𝓝 0] fun s ↦ z x k + s * c k := by
    filter_upwards [hcont.eventually hg, isOpen_Ioo.mem_nhds h0'] with s hs hsJ
    rw [hs, hc s hsJ, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hderiv : deriv (fun s : ℝ ↦ z x k + s * c k) = fun _ ↦ c k := by
    funext s
    simp
  rw [← h2 g, hline.deriv.deriv_eq, hderiv, deriv_const]

end Straight

end Kallenberg.Internal.StochasticGeometry
