/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
-- opened for the private lemma `isAnnouncedBy_top_const_nat`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
public import Kallenberg.Internal.StochasticGeometry.AngleEquation
public import Kallenberg.Internal.StochasticGeometry.CircleBend
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskStopping
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Rank one driver and circle projection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.

For a real Brownian motion `W`, the process `e^{iθ(W)}`, where `θ` is the function
`AngleEquation.angle`, is the projection onto the unit circle of the process `(W, 0)` of the plane,
and its lifetime is infinite. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.CircleSolution

/-- The coordinate `i` in the plane of the point `e^{iθ(r)}` of the circle: `cos θ(r)` or
`sin θ(r)`. -/
private noncomputable def coord (i : Fin 2) (r : ℝ) : ℝ :=
  (!₂[Real.cos (AngleEquation.angle r), Real.sin (AngleEquation.angle r)] : EuclideanSpace ℝ (Fin 2)) i

/-- The coordinates in the plane of the point `e^{iθ(r)}` of the circle. -/
private lemma coord_eq (i : Fin 2) (r : ℝ) :
    ![(Circle.exp (AngleEquation.angle r) : ℂ).re, (Circle.exp (AngleEquation.angle r) : ℂ).im] i = coord i r := by
  simp only [coord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The two coordinates are smooth functions of `r`. -/
private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (coord i) := by
  fin_cases i
  · exact AngleEquation.smooth.cos
  · exact AngleEquation.smooth.sin

/-- The derivatives of the two coordinates are the entries of the first column of the projection
matrix. -/
private lemma matrix_eq_deriv (i : Fin 2) (r : ℝ) :
    tangentProjectionMatrix (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) (Circle.exp (AngleEquation.angle r)) i 0 =
      deriv (coord i) r := by
  have h : HasDerivAt AngleEquation.angle (-Real.sin (AngleEquation.angle r)) r := by
    rw [← AngleEquation.slope]
    exact (AngleEquation.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [CircleBend.matrix]
  fin_cases i
  · have h1 : HasDerivAt (coord 0) _ r := h.cos
    simp [h1.deriv, Complex.exp_ofReal_mul_I_im]
  · have h1 : HasDerivAt (coord 1) _ r := h.sin
    simp [h1.deriv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The entries of the projection matrix are smooth functions of `r`. -/
private lemma contDiff_matrix (i j : Fin 2) : ContDiff ℝ ∞ fun r : ℝ ↦
    tangentProjectionMatrix (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) (Circle.exp (AngleEquation.angle r)) i j := by
  have h : ∀ k : Fin 2, ContDiff ℝ ∞ fun r : ℝ ↦
      (!₂[-(Circle.exp (AngleEquation.angle r) : ℂ).im, (Circle.exp (AngleEquation.angle r) : ℂ).re] : EuclideanSpace ℝ (Fin 2)) k := by
    intro k
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fin_cases k
    · exact AngleEquation.smooth.sin.neg
    · exact AngleEquation.smooth.cos
  simp only [CircleBend.matrix]
  exact (h i).mul (h j)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The integrals of the projection equation for the process `(W, 0)` before stopping: the first
column gives the increments of the coordinates, the second one gives `0`. -/
private lemma column (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsContinuousSemimartingale 𝓕 P W) (i : Fin 2) : ∀ j : Fin 2,
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) j)
      (fun t ω ↦ tangentProjectionMatrix (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) (Circle.exp (AngleEquation.angle (W t ω))) i j)
      (fun t ω ↦ if j = 0 then coord i (W t ω) - coord i (W 0 ω) else 0) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · -- the chain rule for the coordinate `i`
    simpa only [matrix_eq_deriv, ite_true, Matrix.cons_val_zero] using AngleEquation.chain h𝓕 hW (contDiff_coord i)
  · -- the driver is `0`
    simpa using FiniteFisk.zero_integrator h𝓕 (CircleVersions.semimartingale_comp h𝓕 hW (contDiff_matrix i 1))

/-- For a real Brownian motion `W`, the process `e^{iθ(W)}` is the projection of the process
`(W, 0)` of the plane onto the unit circle, with infinite lifetime. Here `θ` is the solution
`AngleEquation.angle` of `θ' = -sin θ` with `θ 0 = π / 4`. -/
theorem project (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) :
    IsMaximalProjection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) 𝓕 P (fun _ ↦ ⊤) (fun t ω ↦ !₂[W t ω, 0])
      (fun t ω ↦ Circle.exp (AngleEquation.angle (W t ω))) := by
  have hs : IsContinuousSemimartingale 𝓕 P W := Kallenberg.isContinuousSemimartingale_examples.1 W
    (Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements).1
  have hW0 : Measurable[𝓕 0] (W 0) := StochasticCalculus.IsContinuousSemimartingale.adapted hs 0
  refine ⟨⟨?_, _, Internal.StochasticCalculus.isAnnouncedBy_top_const_nat, fun k ↦ ?_⟩, .of_forall fun _ ↦ WithTop.coe_lt_top 0,
    .of_forall fun _ h ↦ (h rfl).elim⟩
  · -- the initial value is a continuous function of `W 0`
    have h1 : Continuous fun r : ℝ ↦
        (!₂[(Circle.exp (AngleEquation.angle r) : ℂ).re, (Circle.exp (AngleEquation.angle r) : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
      have h2 : Continuous fun r : ℝ ↦ (Circle.exp (AngleEquation.angle r) : ℂ) :=
        continuous_subtype_val.comp (Circle.exp.continuous.comp AngleEquation.smooth.continuous)
      fun_prop
    exact h1.measurable.comp hW0
  · have hσ : IsStoppingTime 𝓕 fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 (k : ℝ≥0)
    refine ⟨fun i j ↦ stoppedProcess (fun t ω ↦ if j = 0 then coord i (W t ω) - coord i (W 0 ω) else 0) fun _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0),
      fun i j ↦ FiskStopping.stop h𝓕 hσ (column h𝓕 hs i j), fun i ↦ .of_forall fun ω t ↦ ?_⟩
    simp only [Fin.sum_univ_two, stoppedProcess, coord_eq, ite_true, one_ne_zero, ite_false]
    ring

end Kallenberg.Internal.StochasticGeometry.CircleSolution
