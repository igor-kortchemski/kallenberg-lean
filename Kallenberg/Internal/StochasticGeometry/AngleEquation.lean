/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Auxiliary results: Explicit solution of the Lipschitz angle equation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.

The function `angle` solves `θ' = -sin θ` with `θ 0 = π / 4`. By the chain rule of the
Fisk–Stratonovich integral, `θ (W)` then solves `dθ = -sin θ ∘ dW` for every real Brownian motion
`W`, on the space where `W` is defined. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.AngleEquation

/-! ### The deterministic equation -/

/-- The solution of `θ' = -sin θ` on the line with `θ 0 = π / 4`, namely
`θ r = 2 arctan (tan (π / 8) e^{-r})`. -/
noncomputable def angle (r : ℝ) : ℝ := 2 * Real.arctan (Real.tan (Real.pi / 8) * Real.exp (-r))

/-- The function `angle` starts at `π / 4`. -/
theorem initial : angle 0 = Real.pi / 4 := by
  have hpi := Real.pi_pos
  rw [angle, neg_zero, Real.exp_zero, mul_one, Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- The function `angle` is smooth. -/
theorem smooth : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (contDiff_const.mul contDiff_neg.exp).arctan

/-- The function `angle` solves `θ' = -sin θ`. -/
theorem slope (r : ℝ) : deriv angle r = -Real.sin (angle r) := by
  have h1 : HasDerivAt angle _ r :=
    (((hasDerivAt_neg r).exp.const_mul (Real.tan (Real.pi / 8))).arctan).const_mul 2
  rw [h1.deriv, angle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  set u := Real.tan (Real.pi / 8) * Real.exp (-r) with hu
  have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have h3 : 2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2)) = 2 * u / (1 + u ^ 2) := by
    rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt h2.le]
    ring
  rw [h3, hu]
  ring

/-! ### The stochastic equation -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The Fisk–Stratonovich chain rule in one variable, for the increment:
`∫ ψ'(W) ∘ dW = ψ(W) - ψ(W_0)` for a real continuous semimartingale `W` and a smooth function `ψ`.
-/
theorem chain (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsContinuousSemimartingale 𝓕 P W) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    IsStratonovichIntegral 𝓕 P W (fun s ω ↦ deriv ψ (W s ω)) (fun t ω ↦ ψ (W t ω) - ψ (W 0 ω)) := by
  have h1 := FiskAlgebra.one h𝓕 (CircleVersions.semimartingale_comp h𝓕 hW hψ)
  obtain ⟨G, hG⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕
    (CircleVersions.semimartingale_comp h𝓕 hW (contDiff_infty_iff_deriv.1 hψ).2) hW).1
  have h2 := CircleVersions.stratonovich_comp h𝓕 hW (FiniteFisk.semimartingales h𝓕 h1).2.1 hψ (G := G) (by simpa only [one_mul] using hG)
  exact FiskAlgebra.congr h𝓕 hG (Indistinguishable.refl P _) (Indistinguishable.refl P _) (FiniteFisk.unique h𝓕 h2 h1)

/-- For a real Brownian motion `W`, the process `angle (W)` solves the equation `dθ = -sin θ ∘ dW`,
on the space where `W` is defined. -/
theorem solution (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) :
    IsStratonovichIntegral 𝓕 P W (fun s ω ↦ -Real.sin (angle (W s ω))) (fun t ω ↦ angle (W t ω) - angle (W 0 ω)) := by
  have h1 : IsContinuousSemimartingale 𝓕 P W := Kallenberg.isContinuousSemimartingale_examples.1 W
    (Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements).1
  simpa only [slope] using chain h𝓕 h1 smooth

end Kallenberg.Internal.StochasticGeometry.AngleEquation
