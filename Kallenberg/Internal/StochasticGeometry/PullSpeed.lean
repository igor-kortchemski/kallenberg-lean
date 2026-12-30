/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.GeodesicEquations
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
-- opened for the private lemma `curveVelocityWithin_of_subsingleton`
import all Kallenberg.Internal.StochasticGeometry.GeodesicEquations

/-! # Auxiliary results: Intrinsic and ambient speeds

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InducedMetrics`.

The velocity of the image of a curve by a map is the image of its velocity by the derivative of the
map, on an interval of any kind. So a curve has the same speed for a metric and for the metric that
it induces, and then the same length and the same energy. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] {φ : S' → S}

/-- The velocity of the curve `φ ∘ γ` on an interval of any kind is the image of the velocity of `γ`
by the derivative of `φ`. If the interval is a single point, both velocities are zero. -/
theorem PullSpeed.curveVelocityWithin_comp {γ : ℝ → S'} {J : Set ℝ} (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J)
    (hφ : MDifferentiableAt I' I φ (γ t)) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I' γ J t) :
    curveVelocityWithin I (fun s ↦ φ (γ s)) J t = mfderiv I' I φ (γ t) (curveVelocityWithin I' γ J t) := by
  rcases J.subsingleton_or_nontrivial with hs | hn
  · rw [curveVelocityWithin_of_subsingleton hs ht, curveVelocityWithin_of_subsingleton hs ht, map_zero]
  · have h := mfderiv_comp_mfderivWithin t hφ hγ ((IntervalChecks.uniqueDiffOn hJ hn).uniqueMDiffOn t ht)
    exact DFunLike.congr_fun h (1 : ℝ)

variable [IsManifold I ∞ S] [IsManifold I' ∞ S']

/-- A curve that is differentiable at a time of an interval has there the same speed for a metric
and for the induced metric. -/
theorem PullSpeed.curveSpeed_eq {ρ' : SmoothRiemannianMetric I' S'} {ρ : SmoothRiemannianMetric I S} (hρ : IsInducedMetric ρ' ρ φ) {γ : ℝ → S'} {J : Set ℝ}
    (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) (hφ : MDifferentiableAt I' I φ (γ t)) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I' γ J t) :
    curveSpeed ρ' γ J t = curveSpeed ρ (fun s ↦ φ (γ s)) J t := by
  rw [curveSpeed, curveSpeed, PullSpeed.curveVelocityWithin_comp hJ ht hφ hγ, hρ (γ t)]
  rfl

/-- [kallenberg2021], Lemma 35.20 (ii): a curve in `S'`, on an interval of any kind, has the same
speed at every time, the same length and the same energy for the metric `ρ` of `S` and for the
induced metric. It is enough that the curve be differentiable. The length and the energy can be
infinite. -/
theorem IsInducedMetric_curveSpeed_eq_and_curveLength_eq_and_curveEnergy_eq (hφ : ContMDiff I' I ∞ φ) {ρ' : SmoothRiemannianMetric I' S'}
    {ρ : SmoothRiemannianMetric I S} (hρ : IsInducedMetric ρ' ρ φ) {γ : ℝ → S'} {J : Set ℝ} (hJ : J.OrdConnected) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I' γ J) :
    (∀ t ∈ J, curveSpeed ρ' γ J t = curveSpeed ρ (fun s ↦ φ (γ s)) J t) ∧ curveLength ρ' γ J = curveLength ρ (fun s ↦ φ (γ s)) J ∧
      curveEnergy ρ' γ J = curveEnergy ρ (fun s ↦ φ (γ s)) J := by
  have h : ∀ t ∈ J, curveSpeed ρ' γ J t = curveSpeed ρ (fun s ↦ φ (γ s)) J t := fun t ht ↦
    PullSpeed.curveSpeed_eq hρ hJ ht (hφ.mdifferentiable (by simp) (γ t)) (hγ t ht)
  refine ⟨h, setLIntegral_congr_fun hJ.measurableSet fun t ht ↦ ?_, setLIntegral_congr_fun hJ.measurableSet fun t ht ↦ ?_⟩
  · exact congrArg ENNReal.ofReal (h t ht)
  · exact congrArg (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2 / 2)) (h t ht)

end Kallenberg.Internal.StochasticGeometry
