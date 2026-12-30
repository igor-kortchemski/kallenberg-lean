/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks

/-! # Second-order operators with matrix coefficients

Partial derivatives of functions of class `C²` on `ℝ^d`, and the operator
`½ ∑ A_ij ∂²_ij + ∑ β_i ∂_i`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

variable {d : ℕ}

/-- A continuous function with compact support is bounded, for the norm with values in `[0, ∞]`. -/
theorem exists_enorm_le {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) : ∃ K : ℝ≥0, ∀ x, ‖g x‖ₑ ≤ K := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  refine ⟨C.toNNReal, fun x ↦ ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x)

/-- The partial derivatives of a function of class `C²` are of class `C¹`. -/
theorem contDiff_partialDeriv_one {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) : ContDiff ℝ 1 (partialDeriv i f) :=
  Kallenberg.Internal.StochasticCalculus.contDiff_partialDeriv i hf (by norm_num)

/-- The second partial derivatives of a function of class `C²` are continuous. -/
theorem continuous_partialDeriv_two {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    Continuous (partialDeriv i (partialDeriv j f)) :=
  Kallenberg.Internal.StochasticCalculus.continuous_partialDeriv i (contDiff_partialDeriv_one hf j)

/-- A second partial derivative is the corresponding value of the second Fréchet derivative. -/
theorem partialDeriv_partialDeriv_eq_iteratedFDeriv {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f y) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) y = iteratedFDeriv ℝ 2 f y ![Pi.single i 1, Pi.single j 1] := by
  rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv i j
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)), iteratedFDeriv_two_apply]
  rfl

/-- The number `½ ∑ A_ij ∂²_ij f(x) + ∑ β_i ∂_i f(x)` depends only on `f` near `x`. -/
theorem secondOrderOperator_congr {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] g) (A : Matrix (Fin d) (Fin d) ℝ)
    (β : Fin d → ℝ) : secondOrderOperator A β f x = secondOrderOperator A β g x := by
  have h1 (i : Fin d) : partialDeriv i f x = partialDeriv i g x :=
    Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i h
  have h2 (i j : Fin d) : partialDeriv i (partialDeriv j f) x = partialDeriv i (partialDeriv j g) x := by
    refine Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i ?_
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp [partialDeriv, hy]
  simp only [secondOrderOperator, h1, h2]

/-- For `f` of class `C²`, the number `½ ∑ A_ij ∂²_ij f(x) + ∑ β_i ∂_i f(x)` is a continuous
function of `(A, β, x)`. -/
theorem continuous_secondOrderOperator {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ secondOrderOperator p.1 p.2.1 f p.2.2 := by
  unfold secondOrderOperator
  have hx : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ p.2.2 := continuous_snd.comp continuous_snd
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)).add
    (continuous_finsetSum _ fun i _ ↦ ?_)
  · exact (continuous_fst.matrix_elem i j).mul ((continuous_partialDeriv_two hf i j).comp hx)
  · exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul ((contDiff_partialDeriv_one hf i).continuous.comp hx)

end Kallenberg.Internal.StochasticEquations
