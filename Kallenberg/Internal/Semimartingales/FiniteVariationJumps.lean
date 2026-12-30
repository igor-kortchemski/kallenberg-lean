/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # Jumps of paths of locally finite variation

Consequences of the summability of the jumps of a path of locally finite variation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If a function vanishes outside a countable set of times and is integrable for the variation of a
right-continuous path of locally bounded variation, then its Stieltjes integral is the sum over the
jumps of the path. -/
theorem pathIntegral_eq_tsum_of_countable_support {a v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure a))
    (hS : Set.Countable {s : ℝ≥0 | v s ≠ 0}) :
    pathIntegral v a t = ∑' s : Set.Iic t, v (s : ℝ≥0) * pathJump a (s : ℝ≥0) := by
  let A : ℝ≥0 → Unit → ℝ := fun s _ ↦ a s
  have hA : LocallyBoundedVariationOn (fun s ↦ A s ()) Set.univ := ha
  have hrcA : IsRightContinuous (fun s ↦ A s ()) := harc
  have hall := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
    (A := A) (ω := ()) hA hrcA
  have hcont_y : Continuous fun s ↦ finiteVariationContinuousPart A s () := hall.2.1
  have hvar_y : LocallyBoundedVariationOn (fun s ↦ finiteVariationContinuousPart A s ()) Set.univ :=
    hall.2.2.2.1
  have hzero : pathIntegral v (fun s ↦ finiteVariationContinuousPart A s ()) t = 0 :=
    pathIntegral_eq_zero_of_countable_support hvar_y hcont_y hS
  have hmain := hall.2.2.2.2 v t hv
  rw [hzero, zero_add] at hmain
  exact hmain

/-- The continuous finite-variation part of a nondecreasing right-continuous path is nondecreasing.
-/
theorem monotone_finiteVariationContinuousPart {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : Monotone fun t ↦ A t ω) (hrc : IsRightContinuous fun t ↦ A t ω) :
    Monotone fun t ↦ finiteVariationContinuousPart A t ω := by
  intro s t hst
  have hsumAbs : Summable fun r : Set.Iic t ↦ |pathJump (fun u ↦ A u ω) (r : ℝ≥0)| :=
    summable_abs_pathJump (locallyBoundedVariationOn_of_monotone hA) hrc t
  have hsum : Summable fun r : Set.Iic t ↦ pathJump (fun u ↦ A u ω) (r : ℝ≥0) := by
    have hn : Summable fun r : Set.Iic t ↦ ‖pathJump (fun u ↦ A u ω) (r : ℝ≥0)‖ := by
      simpa only [Real.norm_eq_abs] using hsumAbs
    exact hn.of_norm
  have hdiff := tsum_Iic_sub_Iic (f := fun r : ℝ≥0 ↦ pathJump (fun u ↦ A u ω) r) hst hsum
  have hsumle : (∑' r : Set.Ioc s t, pathJump (fun u ↦ A u ω) (r : ℝ≥0)) ≤ A t ω - A s ω := by
    refine Real.tsum_le_of_sum_le (fun r ↦ sub_nonneg.2 (hA.leftLim_le le_rfl)) fun F ↦ ?_
    exact sum_pathJump_Ioc_le_of_monotone hA hrc hst F
  simp only [finiteVariationContinuousPart]
  linarith

/-- For a càdlàg path of locally bounded variation, the square-jump sums are finite at every time.
-/
theorem ae_tsum_sq_pathJump_lt_top {Y : ℝ≥0 → Ω → ℝ}
    (hYlbv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ Y t ω) Set.univ)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ Y r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
  filter_upwards [hYlbv, hYcad] with ω hlbv hcad t
  have hsumm_abs := summable_abs_pathJump hlbv hcad.isRightContinuous t
  have hsumm_sq := summable_sq_of_summable_abs hsumm_abs
  have hof : ENNReal.ofReal (∑' s : Set.Iic t, (pathJump (fun r ↦ Y r ω) (s : ℝ≥0)) ^ 2) =
      ∑' s : Set.Iic t, ‖pathJump (fun r ↦ Y r ω) (s : ℝ≥0)‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s => sq_nonneg _) hsumm_sq]
    refine tsum_congr fun s => ?_
    rw [enorm_sq_eq_ofReal_sq]
  rw [← hof]
  exact ENNReal.ofReal_lt_top

end Kallenberg.Internal.Semimartingales
