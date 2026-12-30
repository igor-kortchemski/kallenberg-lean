/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.Exhaustion
public import Kallenberg.Internal.MalliavinCalculus.NullLevels

/-! # Auxiliary results: Inner regularity of the localized law

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.LocalDensities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- [kallenberg2021], Theorem 21.32: a random variable with a local `L¹` Malliavin derivative that
is nonzero almost surely has a law absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_of_hasLocalMalliavinDerivative
    {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξm : Measurable ξ)
    (hξ : HasLocalMalliavinDerivative ζ P ξ U) (hU : ∀ᵐ ω ∂P, U ω ≠ 0) :
    P.map ξ ≪ volume := by
  have hcompact : ∀ K : Set ℝ, IsCompact K → volume K = 0 → P.map ξ K = 0 := by
    intro K hK hvol
    have hzero : ∀ᵐ ω ∂P, ξ ω ∈ K → U ω = 0 :=
      Exhaustion.transfer hξ (fun x u ↦ x ∈ K → u = 0)
        (fun _ _ hderiv ↦ NullLevels.compact hζ hζm hderiv hK hvol)
    rw [Measure.map_apply hξm hK.isClosed.measurableSet, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hzero, hU] with ω hω hUω
    intro hmem
    exact hUω (hω hmem)
  intro A hA
  let B := toMeasurable volume A
  have hBmeas : MeasurableSet B := measurableSet_toMeasurable volume A
  have hBvol : volume B = 0 := by simp [B, hA]
  have hBmap : P.map ξ B = 0 := by
    apply le_antisymm ?_ (zero_le)
    rw [hBmeas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    refine iSup_le fun K ↦ iSup_le fun hKB ↦ iSup_le fun hK ↦ ?_
    exact (hcompact K hK (measure_mono_null hKB hBvol)).le
  exact measure_mono_null (subset_toMeasurable volume A) hBmap

end

end Kallenberg.Internal.MalliavinCalculus
