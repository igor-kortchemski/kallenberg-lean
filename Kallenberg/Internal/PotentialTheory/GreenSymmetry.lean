/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Symmetry and zero extension

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- The Green function vanishes if either point is outside `D`. -/
theorem GreenSymmetry.greenFunction_eq_zero_of_notMem {d : ℕ}
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d))
    (h : x ∉ D ∨ y ∉ D) : greenFunction Q D x y = 0 := by
  unfold greenFunction
  calc
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal
        = ∫⁻ t : ℝ≥0, 0 ∂lebesgueNNReal := by
          refine lintegral_congr fun t => ?_
          rcases h with hx | hy
          · rw [killedDensity_of_notMem_left hx, ENNReal.ofReal_zero]
          · rw [killedDensity_of_notMem_right x hy, ENNReal.ofReal_zero]
    _ = 0 := lintegral_zero

/-- [kallenberg2021], Theorem 34.8 (i): the Green function of an open set `D` is symmetric. -/
theorem greenFunction_comm {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (x y : EuclideanSpace ℝ (Fin d)) :
    greenFunction Q D x y = greenFunction Q D y x := by
  unfold greenFunction
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ t ∂lebesgueNNReal, t ≠ 0 := by
    rw [ae_iff]
    have hset : {t : ℝ≥0 | ¬ t ≠ 0} = {0} := by ext t; simp
    rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0]
  filter_upwards [hae] with t ht
  rw [(killedDensity_comm_and_continuousOn hQ hD (pos_iff_ne_zero.mpr ht)).1 x y]

end Kallenberg.Internal.PotentialTheory
