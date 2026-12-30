/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.PullMetric
public import Kallenberg.Internal.StochasticGeometry.PullSpeed
import Kallenberg.Internal.StochasticGeometry.CircleEmbedding
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Length of a rotation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The derivative of `s ↦ e^{ics}` in `ℂ`. -/
private lemma hasDerivAt_circleExp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Circle.exp (c * s) : ℂ))
      (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ((c * s : ℝ) : ℂ)) (c : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.ofReal_comp
  have hmul : HasDerivAt (fun s : ℝ ↦ ((c * s : ℝ) : ℂ) * Complex.I) ((c : ℂ) * Complex.I) t :=
    hlin.mul_const Complex.I
  have h := hmul.cexp
  simpa only [Circle.coe_exp] using h

/-- The norm of the derivative of `s ↦ e^{ics}` is `|c|`. -/
private lemma norm_circleExp_mul_deriv (c t : ℝ) :
    ‖Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)‖ = |c| := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- The speed in `ℂ` of the rotation `s ↦ e^{ics}` is `|c|` at every interior point of the interval.
-/
private lemma curveSpeed_circleExp_euclidean {a b c t : ℝ} (ht : t ∈ Set.Ioo a b) :
    curveSpeed (euclideanMetric ℂ) (fun s : ℝ ↦ (Circle.exp (c * s) : ℂ)) (Set.Icc a b) t = |c| := by
  have hd := hasDerivAt_circleExp_mul (c := c) (t := t)
  have hv : curveVelocityWithin 𝓘(ℝ, ℂ) (fun s : ℝ ↦ (Circle.exp (c * s) : ℂ)) (Set.Icc a b) t =
      Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) := by
    rw [curveVelocityWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), mfderiv_eq_fderiv]
    exact hd.deriv
  have hinner : (euclideanMetric ℂ).inner (Circle.exp (c * t) : ℂ)
      (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I))
      (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)) =
      inner ℝ (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I))
        (Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)) := rfl
  rw [curveSpeed, hv, hinner, ← norm_eq_sqrt_real_inner, norm_circleExp_mul_deriv]

/-- The length in `ℂ` of the rotation `s ↦ e^{ics}` on `[a, b]` is `|c| (b - a)`. -/
private lemma curveLength_circleExp_euclidean (a b c : ℝ) :
    curveLength (euclideanMetric ℂ) (fun t : ℝ ↦ (Circle.exp (c * t) : ℂ)) (Set.Icc a b) =
      ENNReal.ofReal (|c| * (b - a)) := by
  rw [curveLength, ← restrict_Ioo_eq_restrict_Icc,
    setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal |c|) measurableSet_Ioo fun t ht ↦ by
      rw [curveSpeed_circleExp_euclidean ht],
    setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Check of `IsIsometricEmbedding` and `curveLength` on the circle, with the metric induced by `ℂ`:
such a metric exists, and the rotation `e^{ict}` has the length `|c| (b - a)` on `[a, b]`. -/
theorem curveLength_circle :
    (∃ ρ : SmoothRiemannianMetric (𝓡 1) Circle, IsIsometricEmbedding ρ (euclideanMetric ℂ) fun z : Circle ↦ (z : ℂ)) ∧
      ∀ ρ : SmoothRiemannianMetric (𝓡 1) Circle, IsIsometricEmbedding ρ (euclideanMetric ℂ) (fun z : Circle ↦ (z : ℂ)) →
        ∀ a b c : ℝ, curveLength ρ (fun t ↦ Circle.exp (c * t)) (Set.Icc a b) = ENNReal.ofReal (|c| * (b - a)) := by
  obtain ⟨-, -, -, -, hEmb⟩ := isManifold_circle
  have hCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := hEmb.contMDiff
  constructor
  · obtain ⟨ρ, hρ, -⟩ := existsUnique_isInducedMetric hEmb.isImmersion (euclideanMetric ℂ)
    exact ⟨ρ, hEmb, hρ⟩
  · intro ρ hρ a b c
    have hrot : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ ↦ Circle.exp (c * t)) :=
      (contMDiff_circleExp (m := ∞)).comp (contMDiff_const.mul contMDiff_id)
    have hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ ↦ Circle.exp (c * t)) (Set.Icc a b) :=
      fun _ _ => hrot.mdifferentiableWithinAt (by simp)
    have hlen := (IsInducedMetric_curveSpeed_eq_and_curveLength_eq_and_curveEnergy_eq hCoe
      hρ.isInducedMetric Set.ordConnected_Icc hγ).2.1
    rw [hlen]
    exact curveLength_circleExp_euclidean a b c

end Kallenberg.Internal.StochasticGeometry
