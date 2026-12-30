/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.LimitTheorems.NullArrays
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Infinite products and integrals of the function `e^{-x}`

Lemmas for Laplace functionals: sums in the exponent, integrals of infinite products, integrals with
respect to kernels and conditional expectations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Infinite products -/

/-- The function `x ↦ e^{-x}` takes the sum of a family in `[0, ∞]` to the product of the
exponentials. -/
lemma expNeg_tsum_eq_tprod {ι : Type*} (c : ι → ℝ≥0∞) :
    ENNReal.expNeg (∑' i, c i) = ∏' i, ENNReal.expNeg (c i) := by
  have h : HasProd (fun i ↦ ENNReal.expNeg (c i)) (ENNReal.expNeg (∑' i, c i)) := by
    have hlim := (continuous_expNeg.tendsto _).comp (ENNReal.summable (f := c)).hasSum
    simpa only [HasProd, Function.comp_def, expNeg_sum] using hlim
  exact h.tprod_eq.symm

/-- The integral of a countable product of measurable functions with values in `[0, 1]`, with
respect to a product of probability measures, is the product of the integrals. -/
lemma integral_tprod_infinitePi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : ∀ i, X i → ℝ} (hg : ∀ i, Measurable (g i))
    (hg0 : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1) :
    ∫ x : (∀ i, X i), ∏' i, g i (x i) ∂(Measure.infinitePi μ) = ∏' i, ∫ y, g i y ∂(μ i) := by
  have hmeas (s : Finset ι) : Measurable fun x : (∀ i, X i) ↦ ∏ i ∈ s, g i (x i) :=
    Finset.measurable_prod s fun i _ ↦ (hg i).comp (measurable_pi_apply i)
  have hlim : Tendsto (fun s : Finset ι ↦ ∫ x, ∏ i ∈ s, g i (x i) ∂Measure.infinitePi μ) atTop
      (𝓝 (∫ x, ∏' i, g i (x i) ∂Measure.infinitePi μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun s ↦ (hmeas s).aestronglyMeasurable) (.of_forall fun s ↦ .of_forall fun x ↦ ?_)
      (integrable_const 1) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hg0 i (x i))]
      exact Finset.prod_le_one₀ (fun i _ ↦ hg0 i (x i)) fun i _ ↦ hg1 i (x i)
    · simpa [HasProd, SummationFilter.unconditional] using
        (Kallenberg.Internal.LimitTheorems.hasProd_iInf_prod_of_nonneg_le_one
          (fun i ↦ hg0 i (x i)) fun i ↦ hg1 i (x i)).multipliable.hasProd
  have hint (s : Finset ι) : ∫ x, ∏ i ∈ s, g i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫ y, g i y ∂(μ i) := by
    have hfs : Measurable fun y : (∀ i : s, X i) ↦ ∏ i : s, g (i : ι) (y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    have hmap := integral_map (μ := Measure.infinitePi μ) (φ := (s.restrict : (∀ i, X i) → (∀ i : s, X i)))
      (Finset.measurable_restrict s).aemeasurable hfs.aestronglyMeasurable
    rw [Measure.infinitePi_map_restrict,
      integral_fintype_prod_eq_prod (f := fun i : s ↦ g (i : ι)) (𝕜 := ℝ),
      Finset.prod_coe_sort s fun i ↦ ∫ y, g i y ∂(μ i)] at hmap
    rw [hmap]
    exact integral_congr_ae (.of_forall fun x ↦ (Finset.prod_coe_sort s fun i ↦ g i (x i)).symm)
  have h0 (i : ι) : 0 ≤ ∫ y, g i y ∂(μ i) := integral_nonneg (hg0 i)
  have h1 (i : ι) : ∫ y, g i y ∂(μ i) ≤ 1 := by
    have hle := integral_mono (.of_bound (hg i).aestronglyMeasurable 1
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg0 i y)]; exact hg1 i y)) (integrable_const (μ := μ i) 1) (hg1 i)
    simpa using hle
  simp_rw [hint] at hlim
  refine tendsto_nhds_unique hlim ?_
  simpa [HasProd, SummationFilter.unconditional] using
    (Kallenberg.Internal.LimitTheorems.hasProd_iInf_prod_of_nonneg_le_one h0 h1).multipliable.hasProd

/-! ### Kernels and conditional expectations -/

/-- For a kernel `ν` and a measurable `f : T → [0, ∞]`, the function `s ↦ ∫ e^{-f t} ν (s, dt)` is
measurable. -/
lemma measurable_integral_expNeg_kernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} {f : T → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun s : S ↦ ∫ t, ENNReal.expNeg (f t) ∂(ν s) :=
  (measurable_expNeg.comp hf).stronglyMeasurable.integral_kernel.measurable

/-- If the conditional expectation of `e^{-ξ f}` given `η` is `e^{-η g}`, then
`E e^{-ξ f} = E e^{-η g}`. -/
lemma integral_expNeg_eq_of_condExp {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ η : Ω → Measure S} (hη : Measurable η) {f g : S → ℝ≥0∞}
    (hcond : P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, g s ∂η ω)) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η ω) ∂P := by
  rw [← integral_condExp (μ := P) (m := MeasurableSpace.comap η inferInstance)
    (f := fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω)) hη.comap_le]
  exact integral_congr_ae hcond

/-- The conditional expectation of an integrable random variable that is almost surely positive is
almost surely positive. -/
lemma condExp_pos_of_ae_pos {Ω : Type*} {m' m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m' ≤ m) {F : Ω → ℝ}
    (hF_int : Integrable F P) (hF_pos : ∀ᵐ ω ∂P, 0 < F ω) :
    ∀ᵐ ω ∂P, 0 < P[F | m'] ω := by
  let A : Set Ω := {ω | P[F | m'] ω ≤ 0}
  have hA : MeasurableSet[m'] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hint : ∫ x in A, F x ∂P ≤ 0 := by
    rw [← setIntegral_condExp hm hF_int hA]
    exact setIntegral_nonpos (hm A hA) fun x hx ↦ hx
  have hsupp : P (Function.support F ∩ A) = P A := by
    refine measure_congr (eventuallyEqSet_iff.2 (hF_pos.mono fun x hx ↦ ?_))
    exact and_iff_right hx.ne'
  have hPA : P A = 0 := by
    by_contra hne
    exact ((setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (hF_pos.mono fun x hx ↦ hx.le)) hF_int.integrableOn).2
      (hsupp ▸ pos_iff_ne_zero.2 hne)).not_ge hint
  rw [ae_iff]
  simpa only [not_lt] using hPA

end Kallenberg.Internal.PointProcesses
