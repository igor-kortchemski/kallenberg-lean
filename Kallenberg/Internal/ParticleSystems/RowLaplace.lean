/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results: Products and exponents for independent sums

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`.

The Laplace functional of a countable sum of independent random measures is the product of the
Laplace functionals of the terms (`RowLaplace.product`). It is at most `e^{-s}`, where `s` is the
sum of the expectations of `1 - e^{-X_j f}` (`RowLaplace.bound`). For a null array, the Laplace
functionals of the row sums at `f` converge to `e^{-a}` if and only if these sums `s_n` converge to
`a`, for `a ∈ [0, ∞]` (`RowLaplace.criterion`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.RowLaplace

open Kallenberg.Internal.PointProcesses Kallenberg.Internal.VagueConvergence

/-- The expectation of `e^{-Y}` belongs to `[0, 1]`. -/
private lemma integral_expNeg_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ≥0∞) : ∫ ω, ENNReal.expNeg (Y ω) ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω ↦ expNeg_nonneg _, ?_⟩
  have h := integral_mono_of_nonneg (μ := P) (.of_forall fun ω ↦ expNeg_nonneg (Y ω)) (integrable_const (1 : ℝ))
    (.of_forall fun ω ↦ expNeg_le_one (Y ω))
  simpa using h

section Product

variable {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Countable J] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : J → Ω → Measure S} (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {f : S → ℝ≥0∞} (hf : Measurable f)

include hm hi hf

/-- The Laplace functional of a countable sum of independent random measures is the product of the
Laplace functionals of the terms. -/
theorem product :
    (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ X j ω)) ∂P) =
      ∏' j, ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X j ω) ∂P := by
  have hF : Measurable fun μ : Measure S ↦ ∫⁻ s, f s ∂μ := Measure.measurable_lintegral hf
  have hg : Measurable fun μ : Measure S ↦ ENNReal.expNeg (∫⁻ s, f s ∂μ) := measurable_expNeg.comp hF
  have hG : Measurable fun x : J → Measure S ↦ ∏' j, ENNReal.expNeg (∫⁻ s, f s ∂x j) := by
    simp_rw [← expNeg_tsum_eq_tprod]
    exact measurable_expNeg.comp (Measurable.tsum fun j ↦ hF.comp (measurable_pi_apply j))
  simp_rw [lintegral_sum_measure, expNeg_tsum_eq_tprod]
  have h1 := integral_map (μ := P) (measurable_pi_iff.2 hm).aemeasurable hG.aestronglyMeasurable
  rw [← h1, hi.map_fun_eq_infinitePi_map hm, integral_tprod_infinitePi (fun j ↦ P.map (X j)) (fun _ ↦ hg)
    (fun _ _ ↦ expNeg_nonneg _) fun _ _ ↦ expNeg_le_one _]
  exact tprod_congr fun j ↦ integral_map (hm j).aemeasurable hg.aestronglyMeasurable

/-- The Laplace functional of a countable sum of independent random measures `X_j` is at most
`e^{-s}`, where `s` is the sum of the expectations of `1 - e^{-X_j f}`. The sum `s` can be infinite.
-/
theorem bound :
    (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ X j ω)) ∂P) ≤
      ENNReal.expNeg (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X j ω) ∂P) := by
  have hL (j : J) := negLog_expNeg_and_expNeg_negLog.2 _
    (integral_expNeg_mem_Icc (P := P) fun ω ↦ ∫⁻ s, f s ∂X j ω)
  rw [product hm hi hf, ← tprod_congr hL, ← expNeg_tsum_eq_tprod]
  refine expNeg_anti (ENNReal.tsum_le_tsum fun j ↦ ?_)
  have hY : Measurable fun ω ↦ ∫⁻ s, f s ∂X j ω := (Measure.measurable_lintegral hf).comp (hm j)
  rw [lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral hY]
  refine le_trans (le_of_eq ?_) (oneSubExpNeg_le_self _)
  rw [oneSubExpNeg_eq_ofReal, hL j]

end Product

/-- For a null array of random measures and a measurable function `f` with values in `[0, 1]` and
bounded support, the Laplace functionals of the row sums at `f` converge to `e^{-a}` if and only if
the sums over the rows of the expectations of `1 - e^{-X_{nj} f}` converge to `a`. The value `a = ∞`
is allowed. -/
theorem criterion {S Ω : Type*} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → Measure S}
    (hn : IsNullRandomMeasureArray X P) {f : S → ℝ≥0} (hm : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) (h1 : ∀ s, f s ≤ 1) (a : ℝ≥0∞) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ X n j ω)) ∂P) atTop (𝓝 (ENNReal.expNeg a)) ↔
      Tendsto (fun n ↦ ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X n j ω) ∂P) atTop (𝓝 a) := by
  have hX (n : ℕ) (j : ι n) : Measurable (X n j) := (hn.isRandomMeasure n j).measurable
  have hB : MeasurableSet (Function.support f) := measurableSet_support hm
  let c (n : ℕ) (j : ι n) : ℝ≥0 := (1 - ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X n j ω) ∂P).toNNReal
  have hc (n : ℕ) (j : ι n) : (c n j : ℝ≥0∞) = ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X n j ω) ∂P :=
    (lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral
      ((Measure.measurable_lintegral hm.coe_nnreal_ennreal).comp (hX n j))).symm
  have hc' (n : ℕ) (j : ι n) : 1 - (c n j : ℝ) = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X n j ω) ∂P := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (integral_expNeg_mem_Icc _).2), sub_sub_cancel]
  have hfB (μ : Measure S) : ∫⁻ s, f s ∂μ ≤ μ (Function.support f) := by
    rw [← lintegral_indicator_one hB]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Function.support f
    · simpa [Set.indicator_of_mem hs] using h1 s
    · simp [Function.notMem_support.1 hs]
  have hnull : Tendsto (fun n ↦ ⨆ j, min (c n j : ℝ≥0∞) 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hn.tendsto_iSup_lintegral _ hB hb)
      (fun _ ↦ zero_le) fun n ↦ iSup_mono fun j ↦ (min_le_left _ _).trans ?_
    rw [hc]
    exact lintegral_mono fun ω ↦ (oneSubExpNeg_le_min_self _).trans (min_le_min_right 1 (hfB _))
  have key := Kallenberg.tendsto_tprod_one_sub_iff_tendsto_tsum c hnull a
  simp_rw [hc, hc'] at key
  rwa [funext fun n ↦ product (hX n) (hn.iIndepFun_row n) hm.coe_nnreal_ennreal]

end Kallenberg.Internal.ParticleSystems.RowLaplace
