/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.Egorov
public import Kallenberg.Internal.Measure.LpSpaces

/-! # Integrals of kernels and `L^p` spaces

[kallenberg2021], 1.31, 1.33, 1.35. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory Topology

universe u

/-- [kallenberg2021], Theorem 1.31(i). The book's real exponents are translated
to extended nonnegative exponents with `ENNReal.ofReal`; `eLpNorm` allows infinite norms. -/
theorem Kallenberg.holder_eLpNorm {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {p q r : ℝ} (hpqr : Real.HolderTriple p q r)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f * g) (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have := hpqr.ennrealOfReal
  exact eLpNorm_smul_le_mul_eLpNorm hf hg

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 1.31(ii). The book's real exponent is translated
to an extended nonnegative exponent with `ENNReal.ofReal`. -/
theorem Kallenberg.minkowski_eLpNorm {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ := by
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

/-- [kallenberg2021], Lemma 1.33, case `1 ≤ p`. Cauchy convergence is expressed
on the directed product `ℕ × ℕ`, and convergence of representatives uses `eLpNorm`. -/
theorem Kallenberg.exists_memLp_tendsto_of_cauchy_eLpNorm_one_le
    {α : Type u} [MeasurableSpace α] {μ : Measure α} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfn : ∀ n, MemLp (fn n) p μ)
    (hcauchy : Tendsto (fun mn : ℕ × ℕ => eLpNorm (fn mn.1 - fn mn.2) p μ)
      atTop (𝓝 0)) :
    ∃ f : α → ℝ, MemLp f p μ ∧
      Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hF : CauchySeq (fun n => (hfn n).toLp (fn n)) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine hcauchy.congr fun mn => ?_
    apply eLpNorm_congr_ae
    filter_upwards [(hfn mn.1).coeFn_toLp, (hfn mn.2).coeFn_toLp] with x h1 h2
    simp only [Pi.sub_apply, h1, h2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨L, Lp.memLp L, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hL
  refine hL.congr fun n => ?_
  apply eLpNorm_congr_ae
  filter_upwards [(hfn n).coeFn_toLp] with x h1
  simp only [Pi.sub_apply, h1]

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 1.35. A closed linear subspace is a closed submodule
of the real Hilbert space `Lp ℝ 2 μ`; representatives make membership, decomposition,
orthogonality, and a.e. uniqueness function-level statements. -/
theorem Kallenberg.orthogonal_decomposition_l2
    {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (M : Submodule ℝ (Lp ℝ 2 μ)) (hM : IsClosed (M : Set (Lp ℝ 2 μ)))
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∃ g h : α → ℝ, ∃ hg : MemLp g 2 μ, ∃ hh : MemLp h 2 μ,
      hg.toLp g ∈ M ∧
      (∀ k : Lp ℝ 2 μ, k ∈ M → ∫ x, h x * k x ∂μ = 0) ∧
      f =ᵐ[μ] g + h ∧
      ∀ g' h' : α → ℝ, ∀ hg' : MemLp g' 2 μ, ∀ hh' : MemLp h' 2 μ,
        hg'.toLp g' ∈ M →
        (∀ k : Lp ℝ 2 μ, k ∈ M → ∫ x, h' x * k x ∂μ = 0) →
        f =ᵐ[μ] g' + h' → g =ᵐ[μ] g' ∧ h =ᵐ[μ] h' := by
  have : CompleteSpace M := hM.isComplete.completeSpace_coe
  have hFf : ((hf.toLp f : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] f := hf.coeFn_toLp
  generalize hf.toLp f = F at hFf
  have hGM : M.starProjection F ∈ M := M.starProjection_apply_mem F
  have hHM : F - M.starProjection F ∈ Mᗮ := M.sub_starProjection_mem_orthogonal F
  refine ⟨M.starProjection F, ((F - M.starProjection F : Lp ℝ 2 μ) : α → ℝ), Lp.memLp _,
    Lp.memLp _, ?_, ?_, ?_, ?_⟩
  · rwa [Lp.toLp_coeFn]
  · intro k hk
    rw [← MeasureTheory.L2.real_inner_eq_integral_mul]
    exact (Submodule.mem_orthogonal' M _).1 hHM k hk
  · filter_upwards [hFf, Lp.coeFn_sub F (M.starProjection F)] with x h1 h2
    rw [Pi.add_apply, h2, Pi.sub_apply, h1]
    ring
  · intro g' h' hg' _hh' hg'M hh'o hfe
    have hGG' : M.starProjection F = hg'.toLp g' := by
      refine M.eq_starProjection_of_mem_of_inner_eq_zero hg'M fun w hw => ?_
      rw [MeasureTheory.L2.real_inner_eq_integral_mul, ← hh'o w hw]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub F (hg'.toLp g'), hFf, hg'.coeFn_toLp, hfe] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply]
      ring
    rw [hGG']
    refine ⟨hg'.coeFn_toLp, ?_⟩
    filter_upwards [Lp.coeFn_sub F (hg'.toLp g'), hFf, hg'.coeFn_toLp, hfe] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply]
    ring
