/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FirstVariation
public import Kallenberg.Internal.StochasticGeometry.GeodesicEquations
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols

/-! # Auxiliary results: Stationarity and the geodesic equation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`: the
geodesics of a metric are those of its Riemannian connection. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- On an open set the second derivative within the set is the ordinary second derivative. -/
private lemma derivWithin_derivWithin_of_isOpen {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (u : ℝ → ℝ) :
    derivWithin (derivWithin u J) J t = deriv (deriv u) t := by
  rw [derivWithin_congr (fun s hs ↦ derivWithin_of_isOpen hJ hs) (derivWithin_of_isOpen hJ ht), derivWithin_of_isOpen hJ ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- If a smooth curve on an open interval satisfies, at one time, the equations of motion of the
metric `ρ` in some local coordinates around its position, then `(f ∘ γ)'' = ∇f(γ̇, γ̇)` at this time
for every smooth function `f`, where `∇` is the Riemannian connection of `ρ`. -/
theorem EnergyEquation.scalar_of_motion [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    {γ : ℝ → S} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) {n : ℕ} (z : LocalCoordinates I S n)
    {t : ℝ} (ht : t ∈ J) (hx : γ t ∈ z.source) (hm : FirstVariation.IsMotionAt z ρ γ t) (f : C^∞⟮I, S; ℝ⟯) :
    deriv (deriv fun s ↦ f (γ s)) t = D.hessian f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  have h := GeodesicEquations.scalar_of_chart D hJ' hγ z (KoszulSymbols.symbols hD z) ht hx (fun k ↦ by
    simp only [derivWithin_derivWithin_of_isOpen hJ ht, derivWithin_of_isOpen hJ ht]
    exact hm k) f
  rwa [derivWithin_derivWithin_of_isOpen hJ ht, GeodesicFlow.curveVelocityWithin_eq hJ ht] at h

/-- A geodesic of the Riemannian connection of `ρ` satisfies the equations of motion of `ρ` in all
local coordinates, at the times when it is in their domain. -/
theorem EnergyEquation.motion_of_isGeodesicOn [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    (hD : D.IsRiemannianConnection ρ) {γ : ℝ → S} {J : Set ℝ} (hγ : IsGeodesicOn D γ J) {n : ℕ} (z : LocalCoordinates I S n)
    {t : ℝ} (ht : t ∈ J) (hx : γ t ∈ z.source) : FirstVariation.IsMotionAt z ρ γ t := by
  have hJ : IsOpen J := hγ.1
  have hJ' : J.OrdConnected := hγ.2.1
  obtain ⟨hc, he⟩ := (GeodesicFlow.openAffine D hJ hJ').1 hγ
  intro k
  have h := GeodesicEquations.chart_of_scalar D hJ' hc (fun s hs f ↦ by
    rw [derivWithin_derivWithin_of_isOpen hJ hs, GeodesicFlow.curveVelocityWithin_eq hJ hs]
    exact he s hs f) z (KoszulSymbols.symbols hD z) ht hx k
  simpa only [derivWithin_derivWithin_of_isOpen hJ ht, derivWithin_of_isOpen hJ ht] using h

/-- The geodesics of the metric `ρ`, which are the critical points of the energy, are the geodesics
of the Riemannian connection of `ρ`. -/
theorem isMetricGeodesicOn_iff_isGeodesicOn [BoundarylessManifold I S] [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    (hD : D.IsRiemannianConnection ρ) (γ : ℝ → S) (J : Set ℝ) : IsMetricGeodesicOn ρ γ J ↔ IsGeodesicOn D γ J := by
  constructor
  · intro h
    have hJ : IsOpen J := h.1
    have hJ' : J.OrdConnected := h.2.1
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := h.2.2.1
    refine (GeodesicFlow.openAffine D hJ hJ').2 ⟨hc, fun t ht f ↦ ?_⟩
    obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) (γ t)).1
    exact EnergyEquation.scalar_of_motion hD hJ hJ' hc z ht hx ((FirstVariation.criterion ρ hJ hJ' hc).1 h t ht _ z hx) f
  · intro h
    exact (FirstVariation.criterion ρ h.1 h.2.1 h.2.2.1).2 fun t ht n z hx ↦ EnergyEquation.motion_of_isGeodesicOn hD h z ht hx

end Kallenberg.Internal.StochasticGeometry
