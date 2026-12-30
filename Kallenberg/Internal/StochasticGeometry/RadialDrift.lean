/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.ChartDrift
import Kallenberg.Internal.StochasticGeometry.CircleFrame
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
-- opened for the private lemmas `partialDeriv_one` and `contDiff_one`
import all Kallenberg.Internal.StochasticGeometry.CircleVersions
-- opened for the private lemma `finiteVariationIntegral_const_mul_integrand`
import all Kallenberg.Internal.StochasticGeometry.BracketAlgebra
import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results: Itô drift of rotations

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

local instance radialDriftFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- The first partial derivative of `y ↦ cos (y 0)` on `ℝ^1`. -/
private lemma radialDrift_partialDeriv0_cos (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.cos (z 0)) y = -Real.sin (y 0) := by
  rw [partialDeriv_one Real.contDiff_cos y, Real.deriv_cos]

/-- The second partial derivative of `y ↦ cos (y 0)` on `ℝ^1` is minus the function. -/
private lemma radialDrift_partialDeriv0_cos_second (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.cos (z 0))) y
      = -Real.cos (y 0) := by
  have h1 : partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.cos (z 0)) =
      fun z : Fin 1 → ℝ ↦ -Real.sin (z 0) := funext radialDrift_partialDeriv0_cos
  rw [h1, partialDeriv_one (Real.contDiff_sin.neg) y]
  change deriv (- Real.sin) (y 0) = - Real.cos (y 0)
  rw [deriv.neg, Real.deriv_sin]

/-- The first partial derivative of `y ↦ sin (y 0)` on `ℝ^1`. -/
private lemma radialDrift_partialDeriv0_sin (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.sin (z 0)) y = Real.cos (y 0) := by
  rw [partialDeriv_one Real.contDiff_sin y]
  simp [Real.deriv_sin]

/-- The second partial derivative of `y ↦ sin (y 0)` on `ℝ^1` is minus the function. -/
private lemma radialDrift_partialDeriv0_sin_second (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.sin (z 0))) y
      = -Real.sin (y 0) := by
  have h1 : partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ Real.sin (z 0)) =
      fun z : Fin 1 → ℝ ↦ Real.cos (z 0) := funext radialDrift_partialDeriv0_sin
  rw [h1, partialDeriv_one Real.contDiff_cos y, Real.deriv_cos]

/-- The local Itô decomposition in one dimension for a continuous local martingale: the process
`g (Y) - ½ (∂₀² g (Y) · C)` is a continuous local martingale. -/
private lemma radialDrift_clm_chart_one
    (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y)
    (hC : IsSemimartingaleCovariation 𝓕 P Y Y C)
    {g : (Fin 1 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      g (fun _ : Fin 1 ↦ Y t ω) -
        1 / 2 * finiteVariationIntegral
          (fun s ω ↦ partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) g)
            (fun _ : Fin 1 ↦ Y s ω)) C t ω := by
  let Y1 : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ ↦ Y t ω
  let M1 : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ ↦ Y
  let A1 : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ ↦ fun _ _ ↦ 0
  let C1 : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ ↦ C
  have hd : ∀ i : Fin 1, IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ Y1 t ω i) (M1 i) (A1 i) := by
    intro i
    fin_cases i
    simpa [Y1, M1, A1] using
      Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hY
  have hcv : ∀ i j : Fin 1, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ Y1 t ω i) (fun t ω ↦ Y1 t ω j) (C1 i j) := by
    intro i j
    fin_cases i
    fin_cases j
    simpa [Y1, C1] using hC
  obtain ⟨L, hL⟩ := ChartDrift.drift h𝓕 (d := 1) (Y := Y1) (M := M1) (A := A1) (C := C1)
    hd hcv (U := Set.univ) isOpen_univ (ae_of_all P fun ω t ↦ Set.mem_univ (Y1 t ω)) hg.contDiffOn
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕
    hL.isContinuousLocalMartingale ?_
  filter_upwards [hL.indistinguishable] with ω hω t
  have hsum : (∑ i : Fin 1, finiteVariationIntegral
        (fun s ω ↦ partialDeriv i g (Y1 s ω)) (A1 i) t ω) +
      1 / 2 * ∑ i : Fin 1, ∑ j : Fin 1,
        finiteVariationIntegral
          (fun s ω ↦ partialDeriv i (partialDeriv j g) (Y1 s ω)) (C1 i j) t ω
      = 1 / 2 * finiteVariationIntegral
        (fun s ω ↦ partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) g)
          (fun _ : Fin 1 ↦ Y s ω)) C t ω := by
    simp only [Fin.sum_univ_one, A1, C1, Y1]
    rw [finiteVariationIntegral_zero_right]
    simp
  simp only [Y1] at hω
  rw [hω t, hsum]
  ring

/-- If `Y` is a continuous local martingale with quadratic variation `C`, then
`cos(Y_t) + ½ ∫_0^t cos(Y_s) dC_s` is a continuous local martingale. -/
private lemma radialDrift_clm_cos
    (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y)
    (hC : IsSemimartingaleCovariation 𝓕 P Y Y C) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ Real.cos (Y t ω) -
      finiteVariationIntegral (fun s ω ↦ (-(1 / 2) : ℝ) * Real.cos (Y s ω)) C t ω := by
  have h := radialDrift_clm_chart_one h𝓕 hY hC
    (g := fun y : Fin 1 → ℝ ↦ Real.cos (y 0)) (contDiff_one Real.contDiff_cos)
  have hg : partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ Real.cos (y 0))) =
      fun y : Fin 1 → ℝ ↦ -Real.cos (y 0) := funext radialDrift_partialDeriv0_cos_second
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h ?_
  have hI : ∀ (t : ℝ≥0) (ω : Ω),
      finiteVariationIntegral (fun s ω ↦ (-(1 / 2) : ℝ) * Real.cos (Y s ω)) C t ω =
        (1 / 2 : ℝ) * finiteVariationIntegral (fun s ω ↦ -Real.cos (Y s ω)) C t ω := by
    intro t ω
    have h1 := congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand (V := C)
      (v := fun s ω ↦ Real.cos (Y s ω)) (-(1 / 2) : ℝ)) t) ω
    have h2 : finiteVariationIntegral (fun s ω ↦ -Real.cos (Y s ω)) C t ω =
        (-1 : ℝ) * finiteVariationIntegral (fun s ω ↦ Real.cos (Y s ω)) C t ω := by
      have hfun : (fun s ω ↦ -Real.cos (Y s ω)) = fun s ω ↦ (-1 : ℝ) * Real.cos (Y s ω) := by
        funext s ω
        ring
      rw [hfun]
      exact congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand (V := C)
        (v := fun s ω ↦ Real.cos (Y s ω)) (-1 : ℝ)) t) ω
    rw [h1, h2]
    ring
  filter_upwards with ω t
  simp only [hg]
  rw [hI t ω]

/-- If `Y` is a continuous local martingale with quadratic variation `C`, then
`sin(Y_t) + ½ ∫_0^t sin(Y_s) dC_s` is a continuous local martingale. -/
private lemma radialDrift_clm_sin
    (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y)
    (hC : IsSemimartingaleCovariation 𝓕 P Y Y C) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ Real.sin (Y t ω) -
      finiteVariationIntegral (fun s ω ↦ (-(1 / 2) : ℝ) * Real.sin (Y s ω)) C t ω := by
  have h := radialDrift_clm_chart_one h𝓕 hY hC
    (g := fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) (contDiff_one Real.contDiff_sin)
  have hg : partialDeriv (0 : Fin 1) (partialDeriv (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ Real.sin (y 0))) =
      fun y : Fin 1 → ℝ ↦ -Real.sin (y 0) := funext radialDrift_partialDeriv0_sin_second
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h ?_
  have hI : ∀ (t : ℝ≥0) (ω : Ω),
      finiteVariationIntegral (fun s ω ↦ (-(1 / 2) : ℝ) * Real.sin (Y s ω)) C t ω =
        (1 / 2 : ℝ) * finiteVariationIntegral (fun s ω ↦ -Real.sin (Y s ω)) C t ω := by
    intro t ω
    have h1 := congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand (V := C)
      (v := fun s ω ↦ Real.sin (Y s ω)) (-(1 / 2) : ℝ)) t) ω
    have h2 : finiteVariationIntegral (fun s ω ↦ -Real.sin (Y s ω)) C t ω =
        (-1 : ℝ) * finiteVariationIntegral (fun s ω ↦ Real.sin (Y s ω)) C t ω := by
      have hfun : (fun s ω ↦ -Real.sin (Y s ω)) = fun s ω ↦ (-1 : ℝ) * Real.sin (Y s ω) := by
        funext s ω
        ring
      rw [hfun]
      exact congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand (V := C)
        (v := fun s ω ↦ Real.sin (Y s ω)) (-1 : ℝ)) t) ω
    rw [h1, h2]
    ring
  filter_upwards with ω t
  simp only [hg]
  rw [hI t ω]

/-- The plane vector `(cos r, sin r)` has norm one. -/
private lemma radialDrift_norm_plane_cos_sin (r : ℝ) :
    ‖!₂[Real.cos r, Real.sin r]‖ = 1 := by
  have h := LinearIsometryEquiv.norm_map CircleFrame.planeIsometry (Circle.exp r : ℂ)
  rw [CircleFrame.planeIsometry_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.norm_exp_ofReal_mul_I] at h
  exact h

/-- The image of a point of the circle by the plane isometry is orthogonal to the tangent space
of the plane embedding. -/
private lemma radialDrift_plane_orthogonal (x : Circle) :
    CircleFrame.planeIsometry (x : ℂ) ∈
      (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [embeddedTangentSpace, LinearMap.mem_range] at hw
  obtain ⟨u, rfl⟩ := hw
  change inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x u)
    (CircleFrame.planeIsometry (x : ℂ)) = 0
  rw [CircleFrame.planeEmbedding_velocity x u]
  have hv : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u ∈ (ℝ ∙ (x : ℂ))ᗮ := by
    have hrange : embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x = (ℝ ∙ (x : ℂ))ᗮ := by
      have hfun : (fun z : Circle ↦ (z : ℂ)) = Subtype.val := rfl
      rw [embeddedTangentSpace, hfun]
      exact range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
    rw [← hrange]
    exact LinearMap.mem_range_self _ _
  have hv0 : inner ℝ (x : ℂ) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) = 0 :=
    hv (x : ℂ) (Submodule.mem_span_singleton_self _)
  rw [LinearIsometryEquiv.inner_map_map]
  exact inner_eq_zero_symm.mpr hv0

/-- Check of `IsNormalDrift` on the circle: for a continuous local martingale `Y`, the process
`e^{iY}` has the normal drift `-½ e^{iY} · [Y]`. -/
theorem isNormalDrift_circleExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) (hC : IsSemimartingaleCovariation 𝓕 P Y Y C) :
    IsNormalDrift (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω))
      (fun t ω ↦ (-(1 / 2) : ℝ) • !₂[Real.cos (Y t ω), Real.sin (Y t ω)]) C := by
  have hdec_self : IsContinuousSemimartingaleDecomposition 𝓕 P Y Y (fun _ _ ↦ 0) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hY
  have hcov : IsCovariation 𝓕 P Y Y C :=
    (Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_iff h𝓕 hdec_self hdec_self C).mp hC
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_self_monotone h𝓕 hY).1 C hcov
  let H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ (-(1 / 2) : ℝ) • !₂[Real.cos (Y t ω), Real.sin (Y t ω)]
  have hYprog : IsStronglyProgressive 𝓕 Y :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous hY.stronglyAdapted
      (fun ω ↦ (hc ω).isRightContinuous)
  have hYmeas : Measurable (Function.uncurry Y) :=
    ProbabilityTheory.IsStronglyProgressive.measurable_uncurry hYprog
  have hψ : Continuous fun r : ℝ ↦ (-(1 / 2) : ℝ) • !₂[Real.cos r, Real.sin r] := by
    fun_prop
  have hHmeas : Measurable (Function.uncurry H) := by
    have hcomp : Function.uncurry H =
        (fun r : ℝ ↦ (-(1 / 2) : ℝ) • !₂[Real.cos r, Real.sin r]) ∘ Function.uncurry Y := by
      funext p
      rfl
    rw [hcomp]
    exact hψ.measurable.comp hYmeas
  have hbound : ∃ K : ℝ, ∀ t ω, ‖H t ω‖ ≤ K := by
    refine ⟨1 / 2, fun t ω ↦ ?_⟩
    simp only [H, norm_smul, Real.norm_eq_abs, abs_neg, abs_one_div, abs_two]
    rw [radialDrift_norm_plane_cos_sin]
    norm_num
  have horth : ∀ t ω, H t ω ∈
      (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im])
        ((fun t ω ↦ Circle.exp (Y t ω)) t ω))ᗮ := by
    intro t ω
    have hbase := radialDrift_plane_orthogonal (Circle.exp (Y t ω))
    have hEq : H t ω = (-(1 / 2) : ℝ) • CircleFrame.planeIsometry (Circle.exp (Y t ω) : ℂ) := by
      rw [CircleFrame.planeIsometry_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    rw [hEq]
    exact Submodule.smul_mem _ _ hbase
  have hclm : ∀ i : Fin 2, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) (Circle.exp (Y t ω)) i -
        finiteVariationIntegral (fun s ω ↦ H s ω i) C t ω := by
    intro i
    fin_cases i
    · have h := radialDrift_clm_cos h𝓕 hY hC
      refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h ?_
      filter_upwards with ω t
      simp [H]
    · have h := radialDrift_clm_sin h𝓕 hY hC
      refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h ?_
      filter_upwards with ω t
      simp [H]
  refine ⟨Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.continuous hC,
    hmono, fun t ↦ (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.adapted hC).measurable (i := t),
    hHmeas, hbound, horth, hclm⟩

end Kallenberg.Internal.StochasticGeometry
