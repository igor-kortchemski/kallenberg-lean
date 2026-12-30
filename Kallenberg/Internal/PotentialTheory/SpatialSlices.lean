/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.ContinuousOn
import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: Spatial Itô formula at a fixed PDE time

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`. -/

@[expose] public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory.SpatialSlices

open Kallenberg.Internal.StochasticEquations

/-- Spatial Itô formula at a fixed PDE time: if `X` solves the equation `(σ, b)` and `u` solves
the Cauchy problem `∂_t u = A u` on `[0, ε] × ℝ^d` for the operator `A` of `(σ σᵀ, b)`, then,
on `[0, ε]`, the spatial derivatives `V z = A (u z)` exist, are jointly continuous in `(z, x)`,
and `u z (X_ω t) - u z (X_ω 0) - ∫_0^t V z (X_ω s) ds` is a continuous local martingale. -/
theorem slices {d r : ℕ} {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (hX : IsSDESolution (stateFunctional σ) (stateFunctional b) 𝓕 P B X)
    {ε : ℝ} (hε : 0 < ε) {f : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu : IsCauchySolutionOn (fun g x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) g x)
      0 f u (Set.Icc 0 ε)) :
    ∃ V : ℝ → (Fin d → ℝ) → ℝ,
      ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ) ∧
      (∀ z ∈ Set.Icc 0 ε, ∀ y, HasDerivWithinAt (fun w ↦ u w y) (V z y) (Set.Icc 0 ε) z) ∧
      ∀ z ∈ Set.Icc 0 ε, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦
        u z (X ω t) - u z (X ω 0) - ∫ v in (0 : ℝ)..(t : ℝ), V z (X ω v.toNNReal)) := by
  let V : ℝ → (Fin d → ℝ) → ℝ :=
    fun z x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) (u z) x
  have hder : ∀ z ∈ Set.Icc 0 ε, ∀ y, HasDerivWithinAt (fun w ↦ u w y) (V z y) (Set.Icc 0 ε) z := by
    intro z hz y
    simpa only [V, Pi.zero_apply, zero_mul, sub_zero] using hu.hasDerivWithinAt z hz y
  have hv : ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ) := by
    have hEq : Set.EqOn (Function.uncurry V)
        (fun p : ℝ × (Fin d → ℝ) ↦ derivWithin (fun w ↦ u w p.2) (Set.Icc 0 ε) p.1)
        (Set.Icc 0 ε ×ˢ Set.univ) := by
      intro p hp
      exact ((hder p.1 hp.1 p.2).derivWithin ((uniqueDiffOn_Icc hε) p.1 hp.1)).symm
    exact hu.contDiffOneTwoOn.continuousOn_derivWithin.congr hEq
  refine ⟨V, hv, hder, ?_⟩
  intro z hz
  let : 𝓕.IsRightContinuous := hX.isRightContinuous
  have hS : IsLocalMartingaleProblemSolution
      (fun t x ↦ stateFunctional σ t x * (stateFunctional σ t x).transpose)
      (stateFunctional b) 𝓕 P X :=
    isLocalMartingaleProblemSolution_of_isSDESolution
      hX.isSDEImageBefore.isProgressiveFunctional_sigma
      hX.isSDEImageBefore.isProgressiveFunctional_b hX
  have hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      coefficientClock (fun t x ↦ stateFunctional σ t x * (stateFunctional σ t x).transpose)
        (stateFunctional b) t (X ω) < ∞ := by
    simpa only [coefficientClock] using hS.lintegral_lt_top
  have hMC := isCovariation_of_forall_cutoffFamily (P := P) (X := X)
    hX.isCompleteFor hS.isProgressiveFunctional_a hS.isProgressiveFunctional_b
    hS.adapted hfin
    (fun f hf ↦ hS.isLocalMartingale f (cutoffFamily_subset_smoothCompactSupport d hf))
  obtain ⟨hM, hC⟩ := hMC
  have hML := isContinuousLocalMartingale_martingaleProblemProcess (P := P) (X := X)
    hX.isCompleteFor hS.isProgressiveFunctional_a hS.isProgressiveFunctional_b
    hS.adapted hfin hM hC (hu.contDiffOneTwoOn.contDiff z hz)
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr hX.isCompleteFor hML ?_
  refine .of_forall fun ω t ↦ ?_
  unfold martingaleProblemProcess ContinuousMap.stateFunctional
  change u z (X ω t) - u z (X ω 0) - ∫ s in Set.Ioc 0 t, V z (X ω s) ∂lebesgueNNReal =
    u z (X ω t) - u z (X ω 0) - ∫ v in (0 : ℝ)..(t : ℝ), V z (X ω v.toNNReal)
  rw [Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal]

end Kallenberg.Internal.PotentialTheory.SpatialSlices
