/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.StochasticEquations.MartingaleProblems
import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity

/-! # Auxiliary results: Scalar bracket to weak law

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

attribute [local instance] Kallenberg.Internal.StochasticEquations.pseudoMetrizableSpace_matrix
  Kallenberg.Internal.StochasticEquations.secondCountableTopology_matrix

namespace Kallenberg.Internal.OneDimensionalDiffusions.ScalarBracket

variable {σ : ℝ → ℝ}

/-- The scalar diffusion coefficient, read as a function of the state `Fin 1 → ℝ`, is measurable. -/
private lemma measurable_scalarDiffusion (hs : Measurable σ) :
    Measurable fun x : Fin 1 → ℝ =>
      Matrix.of (m := Fin 1) (n := Fin 1) (α := ℝ) fun _ _ => σ (x 0) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact hs.comp (continuous_apply 0).measurable

/-- The squared scalar diffusion coefficient, read as a function of the state `Fin 1 → ℝ`, is
measurable. -/
private lemma measurable_scalarDiffusion_sq (hs : Measurable σ) :
    Measurable fun x : Fin 1 → ℝ =>
      Matrix.of (m := Fin 1) (n := Fin 1) (α := ℝ) fun _ _ => σ (x 0) ^ 2 := by
  rw [Matrix.measurable_iff]
  intro i j
  have h2 : Measurable fun y : ℝ => σ y ^ 2 := hs.pow_const 2
  exact h2.comp (continuous_apply 0).measurable

/-- The scalar diffusion coefficient is a progressive functional. -/
private lemma isProgressiveFunctional_scalarDiffusion (hs : Measurable σ) :
    IsProgressiveFunctional (scalarDiffusion σ) :=
  Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_stateFunctional
    (g := fun x : Fin 1 → ℝ => Matrix.of (m := Fin 1) (n := Fin 1) (α := ℝ) fun _ _ => σ (x 0))
    (measurable_scalarDiffusion hs).stronglyMeasurable

/-- The zero scalar drift is a progressive functional. -/
private lemma isProgressiveFunctional_scalarDrift_zero :
    IsProgressiveFunctional (scalarDrift fun _ ↦ (0 : ℝ)) :=
  Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_stateFunctional
    (g := fun _ : Fin 1 → ℝ => fun _ : Fin 1 => (0 : ℝ)) stronglyMeasurable_const

/-- The product of the scalar diffusion coefficient with its transpose is a progressive
functional. -/
private lemma isProgressiveFunctional_scalarDiffusion_mul_transpose (hs : Measurable σ) :
    IsProgressiveFunctional (fun t x => scalarDiffusion σ t x * (scalarDiffusion σ t x).transpose) := by
  have hEq : (fun t x => scalarDiffusion σ t x * (scalarDiffusion σ t x).transpose) =
      ContinuousMap.stateFunctional
        (fun x : Fin 1 → ℝ => Matrix.of (m := Fin 1) (n := Fin 1) (α := ℝ) fun _ _ => σ (x 0) ^ 2) := by
    funext t x
    ext i j
    fin_cases i
    fin_cases j
    simp [scalarDiffusion, ContinuousMap.stateFunctional, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two]
  rw [hEq]
  exact Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_stateFunctional
    (measurable_scalarDiffusion_sq hs).stronglyMeasurable

/-- The coefficient clock of the scalar covariance matrix and zero drift is the integral of the
squared coefficient. -/
private lemma coefficientClock_scalar_eq (t : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) :
    Kallenberg.Internal.StochasticEquations.coefficientClock
      (fun t x => scalarDiffusion σ t x * (scalarDiffusion σ t x).transpose)
      (scalarDrift fun _ ↦ 0) t x =
    ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
  rw [Kallenberg.Internal.StochasticEquations.coefficientClock]
  refine lintegral_congr fun s => ?_
  simp [scalarDiffusion, scalarDrift, ContinuousMap.stateFunctional, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

/-- The law of a continuous process `X` whose local martingale part is a continuous local
martingale with bracket `∫ σ(X)^2 ds` is a weak solution law of the scalar equation
`dX = σ(X) dB`. -/
theorem weak {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] (hc : F.IsCompleteFor μ) (hs : Measurable σ)
    {X : Ω → C(ℝ≥0, Fin 1 → ℝ)} (ha : Adapted F (fun t w ↦ X w t))
    (hf : ∀ᵐ w ∂μ, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖σ (X w s 0)‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hm : IsContinuousLocalMartingale F μ (fun t w ↦ X w t 0 - X w 0 0))
    (hq : IsCovariation F μ (fun t w ↦ X w t 0 - X w 0 0) (fun t w ↦ X w t 0 - X w 0 0)
      (fun t w ↦ ∫ s in Set.Ioc 0 t, σ (X w s 0) ^ 2 ∂lebesgueNNReal)) :
    IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) (μ.map X) := by
  let a : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t x => scalarDiffusion σ t x * (scalarDiffusion σ t x).transpose
  let b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ := scalarDrift fun _ ↦ 0
  have hσ_prog : IsProgressiveFunctional (scalarDiffusion σ) :=
    isProgressiveFunctional_scalarDiffusion hs
  have hb_prog : IsProgressiveFunctional b := isProgressiveFunctional_scalarDrift_zero
  have ha_prog : IsProgressiveFunctional a := isProgressiveFunctional_scalarDiffusion_mul_transpose hs
  have hfin : ∀ᵐ w ∂μ, ∀ t : ℝ≥0,
      Kallenberg.Internal.StochasticEquations.coefficientClock a b t (X w) < ∞ := by
    filter_upwards [hf] with w hw t
    rw [show Kallenberg.Internal.StochasticEquations.coefficientClock a b t (X w) = _ by
      exact coefficientClock_scalar_eq t (X w)]
    exact hw t
  have hM : ∀ i : Fin 1, IsContinuousLocalMartingale F μ
      (fun t w => Kallenberg.Internal.StochasticEquations.coordinateMartingale b i t (X w)) := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [b, Kallenberg.Internal.StochasticEquations.coordinateMartingale, scalarDrift,
      ContinuousMap.stateFunctional] using hm
  have hC : ∀ i j : Fin 1, IsCovariation F μ
      (fun t w => Kallenberg.Internal.StochasticEquations.coordinateMartingale b i t (X w))
      (fun t w => Kallenberg.Internal.StochasticEquations.coordinateMartingale b j t (X w))
      (fun t w => ∫ s in Set.Ioc 0 t, (a s (X w) i j + a s (X w) j i) / 2 ∂lebesgueNNReal) := by
    intro i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi
    subst hj
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hc hq ?_ ?_ ?_
    · refine .of_forall fun w t => ?_
      simp [b, Kallenberg.Internal.StochasticEquations.coordinateMartingale, scalarDrift,
        ContinuousMap.stateFunctional]
    · refine .of_forall fun w t => ?_
      simp [b, Kallenberg.Internal.StochasticEquations.coordinateMartingale, scalarDrift,
        ContinuousMap.stateFunctional]
    · refine .of_forall fun w t => ?_
      refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
      dsimp only [a]
      simp [scalarDiffusion, ContinuousMap.stateFunctional, Matrix.mul_apply, Matrix.transpose_apply,
        pow_two]
  have hsol : IsLocalMartingaleProblemSolution a b F μ X :=
    ⟨ha_prog, hb_prog, ha, by simpa only [Kallenberg.Internal.StochasticEquations.coefficientClock] using hfin,
      fun f hf_mem =>
        (Kallenberg.Internal.StochasticEquations.isContinuousLocalMartingale_martingaleProblemProcess
          hc ha_prog hb_prog ha hfin hM hC
          (Kallenberg.Internal.StochasticEquations.contDiff_two_of_mem_smoothCompactSupport hf_mem)).toIsLocalMartingale⟩
  have hQ : IsLocalMartingaleProblemLaw a b (μ.map X) :=
    Kallenberg.Internal.StochasticEquations.isLocalMartingaleProblemLaw_map hsol
  exact (Kallenberg.Internal.StochasticEquations.isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw
    hσ_prog hb_prog (μ.map X)).2 hQ

end Kallenberg.Internal.OneDimensionalDiffusions.ScalarBracket
