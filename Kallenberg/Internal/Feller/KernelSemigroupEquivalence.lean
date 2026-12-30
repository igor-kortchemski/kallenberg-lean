/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Auxiliary results ([kallenberg2021], 17.1)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Semigroup`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

section AddSemigroupKernel

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 17.1: for a family of probability kernels `μ` indexed by an additive
type, the semigroup relation `μ (s + t) = μ t ∘ₖ μ s` is equivalent to the identity
`T_{s+t} = T_s T_t` for the associated transition operators, whether they act on bounded measurable
real functions, on measurable functions with values in `ℝ≥0`, or on measurable functions with values
in `ℝ≥0∞`. -/
theorem kernel_add_eq_comp_tfae {ι : Type*} [Add ι] (μ : ι → Kernel S S) [∀ t, IsMarkovKernel (μ t)]
    (s t : ι) :
    [μ (s + t) = μ t ∘ₖ μ s,
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        (μ (s + t)).transitionOp f = (μ s).transitionOp ((μ t).transitionOp f),
      ∀ f : S → ℝ≥0, Measurable f → (μ (s + t)).transitionOpENNReal (fun y ↦ (f y : ℝ≥0∞)) =
        (μ s).transitionOpENNReal ((μ t).transitionOpENNReal fun y ↦ (f y : ℝ≥0∞)),
      ∀ f : S → ℝ≥0∞, Measurable f → (μ (s + t)).transitionOpENNReal f =
        (μ s).transitionOpENNReal ((μ t).transitionOpENNReal f)].TFAE := by
  tfae_have 1 → 4 := by
    intro h f hf
    funext x
    change ∫⁻ y, f y ∂(μ (s + t)) x = ∫⁻ y, ∫⁻ z, f z ∂(μ t) y ∂(μ s) x
    rw [h]
    exact Kernel.lintegral_comp (μ t) (μ s) x hf
  tfae_have 4 → 3 := by
    intro h f hf
    exact h (fun y ↦ (f y : ℝ≥0∞)) hf.coe_nnreal_ennreal
  tfae_have 3 → 1 := by
    intro h
    ext x B hB
    let f : S → ℝ≥0 := B.indicator 1
    have hf : Measurable f := measurable_const.indicator hB
    have hf_coe : (fun y ↦ (f y : ℝ≥0∞)) = B.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ B <;> simp [f, hy]
    have hx := congrFun (h f hf) x
    have hL : (μ (s + t)).transitionOpENNReal (fun y ↦ (f y : ℝ≥0∞)) x = (μ (s + t) x) B := by
      rw [Kernel.transitionOpENNReal, hf_coe]
      exact lintegral_indicator_one hB
    have hinner : (μ t).transitionOpENNReal (fun y ↦ (f y : ℝ≥0∞)) = fun y ↦ (μ t y) B := by
      funext y
      rw [Kernel.transitionOpENNReal, hf_coe]
      exact lintegral_indicator_one hB
    have hR : (μ s).transitionOpENNReal ((μ t).transitionOpENNReal fun y ↦ (f y : ℝ≥0∞)) x =
        ((μ t) ∘ₖ (μ s)) x B := by
      rw [hinner, Kernel.transitionOpENNReal, Kernel.comp_apply' (μ t) (μ s) x hB]
    rw [← hL, hx, hR]
  tfae_have 1 → 2 := by
    intro h f hf hb
    obtain ⟨C, hC⟩ := hb
    funext x
    change ∫ y, f y ∂(μ (s + t)) x = ∫ y, ∫ z, f z ∂(μ t) y ∂(μ s) x
    rw [h]
    have hint : Integrable f ((μ t ∘ₖ μ s) x) := by
      refine Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun y ↦ ?_)
      simpa [Real.norm_eq_abs] using hC y
    exact ProbabilityTheory.Kernel.integral_comp (η := μ t) (κ := μ s) (a := x) (f := f) hint
  tfae_have 2 → 1 := by
    intro h
    ext x B hB
    let f : S → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hB
    have hfb : ∃ C, ∀ x, |f x| ≤ C := by
      refine ⟨1, fun y ↦ ?_⟩
      by_cases hy : y ∈ B <;> simp [f, hy]
    obtain ⟨C, hC⟩ := hfb
    have hx := congrFun (h f hf ⟨C, hC⟩) x
    have hL : (μ (s + t)).transitionOp f x = ((μ (s + t)) x).real B := by
      rw [Kernel.transitionOp]
      exact integral_indicator_one hB
    have hint : Integrable f ((μ t ∘ₖ μ s) x) := by
      refine Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun y ↦ ?_)
      simpa [Real.norm_eq_abs] using hC y
    have hR : (μ s).transitionOp ((μ t).transitionOp f) x = (((μ t) ∘ₖ (μ s)) x).real B := by
      rw [Kernel.transitionOp]
      change ∫ y, (∫ z, f z ∂(μ t) y) ∂(μ s) x = (((μ t) ∘ₖ (μ s)) x).real B
      rw [← ProbabilityTheory.Kernel.integral_comp (η := μ t) (κ := μ s) (a := x) (f := f) hint]
      exact integral_indicator_one hB
    have hreal : ((μ (s + t) x).real B) = (((μ t) ∘ₖ (μ s)) x).real B := by
      rw [← hL, hx, hR]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ((μ (s + t)) x) B)
      (measure_ne_top (((μ t) ∘ₖ (μ s)) x) B)).mp hreal
  tfae_finish

end AddSemigroupKernel

end Kallenberg.Internal.Feller
