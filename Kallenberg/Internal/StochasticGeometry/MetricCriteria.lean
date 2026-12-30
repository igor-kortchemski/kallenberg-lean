/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.EnergyEquation
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
public import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.MetricPairing
public import Kallenberg.Internal.StochasticGeometry.NormalChart
public import Kallenberg.Internal.StochasticGeometry.NormalSymbols

/-! # Auxiliary results: Equivalent metric criteria

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`:
the equivalent descriptions of the Riemannian connection of a metric. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- Two connections with the same Christoffel symbols at one point `x`, in some local coordinates
around `x`, have the same forms `∇f` at `x`. The symbols may differ at the other points. -/
theorem MetricCriteria.hessian_eq_of_symbols {D D' : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ Γ' : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) (hΓ' : z.IsChristoffelSymbol D'.hessian Γ')
    {x : S} (hx : x ∈ z.source) (h : ∀ k i j, Γ k i j x = Γ' k i j x) (f : C^∞⟮I, S; ℝ⟯) : D.hessian f x = D'.hessian f x := by
  ext u v
  rw [eq_sum_apply_coordVector z hx (D.hessian f x) u v, eq_sum_apply_coordVector z hx (D'.hessian f x) u v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hΓ.apply_coordVector f x hx i j, hΓ'.apply_coordVector f x hx i j]
  simp only [h]

omit [FiniteDimensional ℝ E] in
/-- Two connections are equal if around every point `x` there are local coordinates in which their
Christoffel symbols agree at `x`. The number of coordinates, the coordinates and the symbols may
depend on `x`. -/
theorem MetricCriteria.eq_of_symbols {D D' : HessianConnection I S}
    (h : ∀ x : S, ∃ (n : ℕ) (z : LocalCoordinates I S n) (Γ Γ' : Fin n → Fin n → Fin n → S → ℝ), x ∈ z.source ∧
      z.IsChristoffelSymbol D.hessian Γ ∧ z.IsChristoffelSymbol D'.hessian Γ' ∧ ∀ k i j, Γ k i j x = Γ' k i j x) : D = D' := by
  apply HessianConnection.ext
  ext1 f
  ext1 x
  obtain ⟨n, z, Γ, Γ', hx, hΓ, hΓ', he⟩ := h x
  exact MetricCriteria.hessian_eq_of_symbols hΓ hΓ' hx he f

/-- For the Riemannian connection of `ρ`, the form `∇f` is half the Lie derivative of `ρ` along the
gradient of `f`. -/
theorem MetricCriteria.hessian_eq_lieDerivative {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    (f : C^∞⟮I, S; ℝ⟯) (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    D.hessian f x (v x) (w x) = 1 / 2 * lieDerivativeBilinearForm (metricGradient ρ f) ρ.inner v w x := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I S
  obtain ⟨G, hG⟩ := exists_smoothVectorField_eq_metricGradient ρ f
  have hG' : metricGradient ρ f = G := funext fun y ↦ (hG y).symm
  -- the brackets with the gradient, by the vanishing of the torsion
  have hb : ∀ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
      VectorField.mlieBracket I G V x = cov V x (G x) - cov G x (V x) := fun V ↦
    (cov.torsion_eq_zero_iff.1 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
      ((G.contMDiff x).mdifferentiableAt (by simp)) ((V.contMDiff x).mdifferentiableAt (by simp))).symm
  have h1 : mvfderiv I (fun y ↦ ρ.inner y (v y) (w y)) x (G x) = ρ.inner x (cov v x (G x)) (w x) + ρ.inner x (v x) (cov w x (G x)) :=
    MetricPairing.mvfderiv_inner ρ v w x (G x)
  have h2 : D.hessian f x (v x) (w x) = ρ.inner x (cov G x (v x)) (w x) := by
    have h := MetricPairing.hessian_eq_inner_cov hD f w x (v x)
    rwa [show (fun y ↦ metricGradient ρ f y) = G from hG'] at h
  have h3 : D.hessian f x (v x) (w x) = ρ.inner x (v x) (cov G x (w x)) := by
    have h := MetricPairing.hessian_eq_inner_cov hD f v x (w x)
    rw [show (fun y ↦ metricGradient ρ f y) = G from hG'] at h
    rw [D.symm, h, ρ.symm]
  have h4 : ρ.inner x (cov v x (G x) - cov G x (v x)) (w x) = ρ.inner x (cov v x (G x)) (w x) - ρ.inner x (cov G x (v x)) (w x) := by
    rw [map_sub, sub_apply]
  have h5 : ρ.inner x (v x) (cov w x (G x) - cov G x (w x)) = ρ.inner x (v x) (cov w x (G x)) - ρ.inner x (v x) (cov G x (w x)) :=
    map_sub _ _ _
  rw [hG', lieDerivativeBilinearForm, hb v, hb w, h1, h4, h5]
  linarith

/-- The Christoffel symbols of the Riemannian connection of `ρ` vanish at the center of normal
coordinates of `ρ`. -/
theorem MetricCriteria.symbols_eq_zero [BoundarylessManifold I S] [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    (hD : D.IsRiemannianConnection ρ) {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ} {x : S}
    (hz : z.IsNormalAt ρ x) (hΓ : z.IsChristoffelSymbol D.hessian Γ) : ∀ k i j, Γ k i j x = 0 :=
  NormalSymbols.vanish D hz.mem_source hΓ fun γ J t₀ hγ ↦ hz.eq_add_smul γ J t₀ ((isMetricGeodesicOn_iff_isGeodesicOn hD γ J).2 hγ)

variable [BoundarylessManifold I S]

/-- [kallenberg2021], Theorem 35.21 (i)–(iii): the following are equivalent, for a connection `D` on
a Riemannian manifold:
* `D` is the Riemannian connection, defined by the Levi-Civita connection of Mathlib;
* (i) in all normal coordinates around any point `x`, the Christoffel symbols are `0` at `x`;
* (i) around any point `x` there are normal coordinates in which they are `0` at `x`;
* (ii) `∇f = ½ 𝓛_{grad f} ρ`;
* (iii) in all local coordinates, the Christoffel symbols are
  `½ ρ^{kl} (∂_i ρ_{lj} + ∂_j ρ_{il} - ∂_l ρ_{ij})`;
* (iii) around any point there are local coordinates in which they are. The normal coordinates are
  those of the metric, see `LocalCoordinates.IsNormalAt`. -/
theorem isRiemannianConnection_tfae [T2Space S] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) :
    List.TFAE [D.IsRiemannianConnection ρ,
      ∀ (x : S) (z : LocalCoordinates I S (Module.finrank ℝ E)) (Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → S → ℝ),
        z.IsNormalAt ρ x → z.IsChristoffelSymbol D.hessian Γ → ∀ k i j, Γ k i j x = 0,
      ∀ x : S, ∃ (z : LocalCoordinates I S (Module.finrank ℝ E))
        (Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → S → ℝ),
          z.IsNormalAt ρ x ∧ z.IsChristoffelSymbol D.hessian Γ ∧ ∀ k i j, Γ k i j x = 0,
      ∀ (f : C^∞⟮I, S; ℝ⟯) (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
        D.hessian f x (v x) (w x) = 1 / 2 * lieDerivativeBilinearForm (metricGradient ρ f) ρ.inner v w x,
      ∀ (n : ℕ) (z : LocalCoordinates I S n), z.IsChristoffelSymbol D.hessian (z.metricChristoffel ρ),
      ∀ x : S, ∃ z : LocalCoordinates I S (Module.finrank ℝ E), x ∈ z.source ∧ z.IsChristoffelSymbol D.hessian (z.metricChristoffel ρ)] := by
  obtain ⟨D₀, hD₀, -⟩ := existsUnique_isRiemannianConnection ρ
  tfae_have 1 → 2 := fun hD x z Γ hz hΓ ↦ MetricCriteria.symbols_eq_zero hD hz hΓ
  tfae_have 2 → 3 := fun h x ↦ by
    obtain ⟨z, hz⟩ := exists_isNormalAt ρ x
    obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
    exact ⟨z, Γ, hz, hΓ, h x z Γ hz hΓ⟩
  tfae_have 3 → 1 := fun h ↦ by
    have he : D = D₀ := MetricCriteria.eq_of_symbols fun x ↦ by
      obtain ⟨z, Γ, hz, hΓ, h0⟩ := h x
      obtain ⟨Γ₀, hΓ₀⟩ := HessianConnection_exists_isChristoffelSymbol D₀ z
      exact ⟨_, z, Γ, Γ₀, hz.mem_source, hΓ, hΓ₀, fun k i j ↦
        (h0 k i j).trans (MetricCriteria.symbols_eq_zero hD₀ hz hΓ₀ k i j).symm⟩
    rwa [he]
  tfae_have 1 → 4 := fun hD f v w x ↦ MetricCriteria.hessian_eq_lieDerivative hD f v w x
  tfae_have 4 → 1 := fun h ↦ by
    have he : D = D₀ := by
      apply HessianConnection.ext
      ext1 f
      ext1 x
      ext u u'
      obtain ⟨v, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x u
      obtain ⟨w, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x u'
      exact (h f v w x).trans (MetricCriteria.hessian_eq_lieDerivative hD₀ f v w x).symm
    rwa [he]
  tfae_have 1 → 5 := fun hD n z ↦ KoszulSymbols.symbols hD z
  tfae_have 5 → 6 := fun h x ↦ by
    obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
    exact ⟨z, hx, h _ z⟩
  tfae_have 6 → 1 := fun h ↦ by
    have he : D = D₀ := MetricCriteria.eq_of_symbols fun x ↦ by
      obtain ⟨z, hx, hz⟩ := h x
      exact ⟨_, z, _, _, hx, hz, KoszulSymbols.symbols hD₀ z, fun _ _ _ ↦ rfl⟩
    rwa [he]
  tfae_finish

end Kallenberg.Internal.StochasticGeometry
