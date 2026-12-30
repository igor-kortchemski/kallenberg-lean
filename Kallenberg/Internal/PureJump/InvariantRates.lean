/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PureJump.BackwardDerivative
public import Mathlib.Probability.Kernel.Invariance
public import Kallenberg.Internal.JumpProcess.BackwardEquation
import all Kallenberg.Internal.JumpProcess.BackwardEquation
import Kallenberg.Internal.JumpProcess.Paths
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Invariant laws and normalized rate kernels Lemmas for [kallenberg2021], Proposition 13.10, on an arbitrary measurable state space.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

/-- Under an optional rate kernel, the rate measure at every state is a scalar multiple of
`Kernel.jumpKernel`, including at zero rate. -/
private theorem rate_eq_smul_jumpKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    (x : S) :
    α x = α x Set.univ • α.jumpKernel x := by
  have hfin : α x Set.univ < ∞ := hasOptionalRateKernel_lt_top hα x
  by_cases hc0 : α x Set.univ = 0
  · simp [Measure.measure_univ_eq_zero.mp hc0]
  · have hcne_top : α x Set.univ ≠ ∞ := ne_of_lt hfin
    have hjump : α.jumpKernel x = (α x Set.univ)⁻¹ • α x := by
      simp [Kernel.jumpKernel, hc0, hcne_top]
    rw [hjump, smul_smul, ENNReal.mul_inv_cancel hc0 hcne_top, one_smul]

/-- At time zero the semigroup is the identity kernel. -/
private theorem transition_zero_eq {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    {f : S → ℝ} (hf : Measurable f) (x : S) :
    ∫ z, f z ∂μ 0 x = f x := by
  rw [hμ.zero, Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]

/-- The transition integral of a bounded measurable function is bounded by the same constant. -/
private theorem abs_transition_integral_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) {f : S → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (t : ℝ≥0) (x : S) :
    |∫ z, f z ∂μ t x| ≤ C := by
  have : IsProbabilityMeasure (μ t x) := (hμ.isMarkovKernel t).isProbabilityMeasure x
  have h := norm_integral_le_of_norm_le_const (μ := μ t x) (f := f) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  simpa [Real.norm_eq_abs, measureReal_def, probReal_univ] using h

/-- Bound on the integrated jump generator of a bounded measurable function in terms of the total
jump rate. -/
private theorem abs_generator_integral_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) (t : ℝ≥0) (x : S) :
    |∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x| ≤
      2 * C * (α x Set.univ).toReal := by
  have hfin : IsFiniteMeasure (α x) :=
    ⟨by simpa using hasOptionalRateKernel_lt_top hα x⟩
  have h := norm_integral_le_of_norm_le_const (μ := α x)
    (f := fun y => (∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x)
    (C := 2 * C) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      have hy := abs_transition_integral_le hα.1 hC t y
      have hx := abs_transition_integral_le hα.1 hC t x
      calc
        |(∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x|
            ≤ |∫ z, f z ∂μ t y| + |∫ z, f z ∂μ t x| := abs_sub _ _
        _ ≤ C + C := add_le_add hy hx
        _ = 2 * C := by ring)
  simpa [Real.norm_eq_abs, Measure.real] using h

/-- The transition integral of a bounded measurable function differs from its value at time
zero by at most `2 C c(x) t`, where `c(x)` is the total jump rate. -/
private theorem abs_transition_sub_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (x : S) (t : ℝ≥0) :
    |∫ z, f z ∂μ t x - f x| ≤ 2 * C * (α x Set.univ).toReal * (t : ℝ) := by
  let T : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
  let D : ℝ≥0 → ℝ := fun u =>
    ∫ y, ((∫ z, f z ∂μ u y) - ∫ z, f z ∂μ u x) ∂α x
  have hder_all := hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hα hf ⟨C, hC⟩ x
  have hTcont : ContinuousOn T (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro s hs
    have hu : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    have hder := hder_all.1 s.toNNReal
    rw [hu] at hder
    exact hder.continuousWithinAt.mono (fun y hy => hy.1)
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) (t : ℝ),
      HasDerivWithinAt T (D s.toNNReal) (Set.Ici s) s := by
    intro s hs
    have hu : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    have hder := hder_all.1 s.toNNReal
    rw [hu] at hder
    exact hder.mono (fun y hy => le_trans hs.1 hy)
  have hDbound : ∀ s ∈ Set.Ico (0 : ℝ) (t : ℝ),
      ‖D s.toNNReal‖ ≤ 2 * C * (α x Set.univ).toReal := by
    intro s _
    have hfin : IsFiniteMeasure (α x) :=
      ⟨by simpa using hasOptionalRateKernel_lt_top hα x⟩
    have h := norm_integral_le_of_norm_le_const (μ := α x)
      (f := fun y => (∫ z, f z ∂μ s.toNNReal y) - ∫ z, f z ∂μ s.toNNReal x)
      (C := 2 * C) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        have hy := abs_transition_integral_le hα.1 hC s.toNNReal y
        have hx := abs_transition_integral_le hα.1 hC s.toNNReal x
        calc
          |(∫ z, f z ∂μ s.toNNReal y) - ∫ z, f z ∂μ s.toNNReal x|
              ≤ |∫ z, f z ∂μ s.toNNReal y| + |∫ z, f z ∂μ s.toNNReal x| :=
                abs_sub _ _
          _ ≤ C + C := add_le_add hy hx
          _ = 2 * C := by ring)
    simpa [D, Real.norm_eq_abs, Measure.real] using h
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
    (a := (0 : ℝ)) (b := (t : ℝ)) (f := T) (f' := fun s => D s.toNNReal)
    hTcont hderiv hDbound (t : ℝ) (Set.mem_Icc.mpr ⟨t.2, le_rfl⟩)
  have hT0 : T 0 = f x := by
    simpa [T] using transition_zero_eq hα.1 hf x
  have hTt : T (t : ℝ) = ∫ z, f z ∂μ t x := by
    simp only [T, Real.toNNReal_coe]
  simpa [Real.norm_eq_abs, hT0, hTt, sub_zero] using hseg

private theorem abs_quotient_transition_sub_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (x : S) {h : ℝ} (hh : 0 < h) :
    |(∫ z, f z ∂μ h.toNNReal x - f x) / h| ≤ 2 * C * (α x Set.univ).toReal := by
  have hb := abs_transition_sub_le hα hf hC x h.toNNReal
  rw [Real.coe_toNNReal h hh.le] at hb
  rw [abs_div, abs_of_pos hh]
  exact (div_le_iff₀ hh).2 hb

/-- The difference quotient of the transition integral against a probability law converges to
the time-zero jump generator integral. -/
private theorem tendsto_quotient_integral_of_hasOptionalRateKernel
    {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    Tendsto (fun n : ℕ => ∫ x,
        (((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) / Kallenberg.Internal.JumpProcess.invSuccReal n) ∂ν)
      atTop (𝓝 (∫ x, (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x) ∂ν)) := by
  obtain ⟨C0, hC0⟩ := hbdd
  let C : ℝ := max C0 0
  have hC : ∀ z, |f z| ≤ C := fun z => le_trans (hC0 z) (le_max_left C0 0)
  let bound : S → ℝ := fun x => 2 * C * (α x Set.univ).toReal
  have hcmeas : Measurable fun x => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_int : Integrable (fun x => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hbound_int : Integrable bound ν := by
    dsimp [bound]
    simpa [mul_assoc] using hc_int.const_mul (2 * C)
  let F : ℕ → S → ℝ := fun n x =>
    ((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) / Kallenberg.Internal.JumpProcess.invSuccReal n
  have hTmeas (s : ℝ≥0) : Measurable fun x : S => ∫ z, f z ∂μ s x :=
    (hf.stronglyMeasurable.integral_kernel (κ := μ s)).measurable
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) ν := by
    intro n
    dsimp [F]
    have h1 : Measurable fun x : S =>
        ((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) / Kallenberg.Internal.JumpProcess.invSuccReal n :=
      ((hTmeas (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal).sub hf).div_const _
    exact h1.aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ bound x := by
    intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    simpa [F, bound] using abs_quotient_transition_sub_le hα hf hC x (Kallenberg.Internal.JumpProcess.invSuccReal_pos n)
  have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun n : ℕ => F n x) atTop
      (𝓝 (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x)) := by
    filter_upwards with x
    let Tfun : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
    have hder0 := (hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hα hf ⟨C, hC⟩ x).1 0
    have hslope : Tendsto (slope Tfun 0) (𝓝[Set.Ici (0 : ℝ) \ {0}] 0)
        (𝓝 (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x)) := by
      exact (hasDerivWithinAt_iff_tendsto_slope).1 (by simpa [Tfun] using hder0)
    have hseq : Tendsto (fun n : ℕ => Kallenberg.Internal.JumpProcess.invSuccReal n) atTop
        (𝓝[Set.Ici (0 : ℝ) \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Kallenberg.Internal.JumpProcess.tendsto_invSuccReal, ?_⟩
      exact Eventually.of_forall fun n =>
        ⟨le_of_lt (Kallenberg.Internal.JumpProcess.invSuccReal_pos n), ne_of_gt (Kallenberg.Internal.JumpProcess.invSuccReal_pos n)⟩
    have hcomp := hslope.comp hseq
    have hF_eq : (fun n : ℕ => F n x) =
        fun n : ℕ => slope Tfun 0 (Kallenberg.Internal.JumpProcess.invSuccReal n) := by
      funext n
      rw [slope_def_field]
      simp only [F, Tfun, sub_zero, Real.toNNReal_zero]
      rw [transition_zero_eq hα.1 hf x]
    rw [hF_eq]
    exact hcomp
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

/-- Swapping a Bochner integral against a finite measure with an integral against its kernel
composition. -/
private theorem integral_kernel_eq_bind {S : Type v} [MeasurableSpace S] {κ : Kernel S S}
    {ν : Measure S} [IsFiniteMeasure (ν.bind κ)] {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, (∫ y, f y ∂κ x) ∂ν = ∫ y, f y ∂(ν.bind κ) := by
  have hInt : Integrable f (((κ ∘ₖ Kernel.const Unit ν) ())) := by
    rw [← Measure.comp_eq_comp_const_apply (μ := ν) (κ := κ)]
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  calc
    ∫ x, (∫ y, f y ∂κ x) ∂ν
        = ∫ y, f y ∂(((κ ∘ₖ Kernel.const Unit ν) ())) := by
          rw [ProbabilityTheory.Kernel.integral_comp hInt]
          simp [Kernel.const_apply]
    _ = ∫ y, f y ∂(ν.bind κ) := by
          rw [Measure.comp_eq_comp_const_apply]

/-- The Bochner integral against a measure with a finite density is the integral of the density
times the function. -/
private theorem integral_withDensity_eq_integral_mul_toReal
    {S : Type v} [MeasurableSpace S] {ν : Measure S} {c : S → ℝ≥0∞}
    (hcmeas : Measurable c) (hae : ∀ᵐ x ∂ν, c x < ∞) {g : S → ℝ} :
    ∫ x, g x * (c x).toReal ∂ν = ∫ x, g x ∂(ν.withDensity c) := by
  rw [integral_withDensity_eq_integral_toReal_smul hcmeas hae]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [smul_eq_mul, mul_comm]

/-- The rate-weighted measure integrates an indicator as the bind of the rate kernel. -/
private theorem integral_alpha_indicator_eq_bind {S : Type v} [MeasurableSpace S]
    {α : Kernel S S} {ν : Measure S} (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (α x B).toReal ∂ν = ((ν.bind α) B).toReal := by
  have hαB_meas : Measurable fun x : S => α x B := α.measurable_coe hB
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hae : ∀ᵐ x ∂ν, α x B < ∞ := by
    filter_upwards [ae_lt_top hcmeas (ne_of_lt hc)] with x hx
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ B)) hx
  rw [integral_toReal hαB_meas.aemeasurable hae,
    Measure.bind_apply hB α.aemeasurable]

/-- The density `c = α(·, S)` integrates an indicator as its with-density measure. -/
private theorem integral_withDensity_indicator {S : Type v} [MeasurableSpace S]
    {α : Kernel S S} {ν : Measure S} (hαfin : ∀ x, α x Set.univ < ∞)
    {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) x) * (α x Set.univ).toReal ∂ν =
      ((ν.withDensity fun x => α x Set.univ) B).toReal := by
  let c : S → ℝ≥0∞ := fun x => α x Set.univ
  have hcmeas : Measurable c := α.measurable_coe MeasurableSet.univ
  have hae_top : ∀ᵐ x ∂ν, c x < ∞ := Eventually.of_forall hαfin
  have h1 : ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) x) ∂(ν.withDensity c) =
      ((ν.withDensity c) B).toReal := by
    rw [integral_indicator hB]
    simp [Measure.real]
  rw [← h1]
  exact integral_withDensity_eq_integral_mul_toReal hcmeas hae_top

/-- The time-zero jump generator integral of a set indicator is the difference of the rate-weighted
measure and the with-density measure. -/
private theorem integral_zero_generator_indicator_eq {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (∫ y, ((∫ z, (Set.indicator B (fun _ => (1 : ℝ)) z) ∂μ 0 y) -
        (∫ z, (Set.indicator B (fun _ => (1 : ℝ)) z) ∂μ 0 x)) ∂α x) ∂ν =
      ((ν.bind α) B).toReal -
        ((ν.withDensity fun x => α x Set.univ) B).toReal := by
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hC : ∀ z, |f z| ≤ (1 : ℝ) := by
    intro z
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hαfin : ∀ z, α z Set.univ < ∞ := fun z => hasOptionalRateKernel_lt_top hα z
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_int : Integrable (fun x : S => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hpt : ∀ x : S,
      (∫ y, ((∫ z, f z ∂μ 0 y) - (∫ z, f z ∂μ 0 x)) ∂α x) =
        (α x B).toReal - f x * (α x Set.univ).toReal := by
    intro x
    have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
    have hmeasT0 : Measurable fun y : S => ∫ z, f z ∂μ 0 y :=
      (hf.stronglyMeasurable.integral_kernel (κ := μ 0)).measurable
    have hIntT0 : Integrable (fun y : S => ∫ z, f z ∂μ 0 y) (α x) :=
      Integrable.of_bound hmeasT0.aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          simpa [Real.norm_eq_abs] using abs_transition_integral_le hα.1 hC 0 y)
    have hIntConst : Integrable (fun _ : S => ∫ z, f z ∂μ 0 x) (α x) :=
      integrable_const _
    rw [integral_sub hIntT0 hIntConst]
    have h1 : (∫ y, (∫ z, f z ∂μ 0 y) ∂α x) = ∫ y, f y ∂α x := by
      rw [integral_congr_ae (Eventually.of_forall fun y => transition_zero_eq hα.1 hf y)]
    have h2 : (∫ _y, (∫ z, f z ∂μ 0 x) ∂α x) =
        (∫ _y, f x ∂α x) := by
      rw [integral_congr_ae (Eventually.of_forall fun _ => transition_zero_eq hα.1 hf x)]
    rw [h1, h2]
    have hT : ∫ y, f y ∂α x = (α x B).toReal := by
      rw [integral_indicator hB]
      simp [Measure.real]
    have hCint : ∫ _y : S, f x ∂α x = f x * (α x Set.univ).toReal := by
      rw [integral_const, smul_eq_mul, measureReal_def, mul_comm]
    rw [hT, hCint]
  rw [integral_congr_ae (Eventually.of_forall fun x => hpt x)]
  have hαB_meas : Measurable fun x : S => α x B := α.measurable_coe hB
  have hA_int : Integrable (fun x : S => (α x B).toReal) ν := by
    refine Integrable.mono' hc_int hαB_meas.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_of_lt (hαfin x)) (measure_mono (Set.subset_univ B))
  have hB_int : Integrable (fun x : S => f x * (α x Set.univ).toReal) ν := by
    refine Integrable.mono' hc_int (hf.mul hcmeas.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      |f x| * (α x Set.univ).toReal ≤ 1 * (α x Set.univ).toReal :=
        mul_le_mul_of_nonneg_right (hC x) ENNReal.toReal_nonneg
      _ = (α x Set.univ).toReal := one_mul _
  rw [integral_sub hA_int hB_int]
  rw [integral_alpha_indicator_eq_bind hc hB,
    integral_withDensity_indicator hαfin hB]

/-- Invariance under a pure-jump semigroup forces the rate-weighted law to satisfy the balance
equation `ν.bind α = c · ν`. -/
private theorem invariant_all_imp_bind_alpha {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hinv : ∀ t, (μ t).Invariant ν) :
    ν.bind α = ν.withDensity fun x => α x Set.univ := by
  refine Measure.ext fun B hB => ?_
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hC : ∀ z, |f z| ≤ (1 : ℝ) := by
    intro z
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hbdd : ∃ C, ∀ z, |f z| ≤ C := ⟨1, hC⟩
  have hlim := tendsto_quotient_integral_of_hasOptionalRateKernel hα hf hbdd ν hc
  have hTmeas (s : ℝ≥0) : Measurable fun x : S => ∫ z, f z ∂μ s x :=
    (hf.stronglyMeasurable.integral_kernel (κ := μ s)).measurable
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hT_int (s : ℝ≥0) : Integrable (fun x : S => ∫ z, f z ∂μ s x) ν :=
    Integrable.of_bound (hTmeas s).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_transition_integral_le hα.1 hC s x)
  have hT_eq_ν (s : ℝ≥0) : ∫ x, (∫ z, f z ∂μ s x) ∂ν = ∫ x, f x ∂ν := by
    have : IsMarkovKernel (μ s) := hα.1.isMarkovKernel s
    have : IsProbabilityMeasure (ν.bind (μ s)) := inferInstance
    rw [integral_kernel_eq_bind (κ := μ s) (ν := ν) hf hC, hinv s]
  have hquot_zero : ∀ n : ℕ,
      ∫ x, (((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) /
        Kallenberg.Internal.JumpProcess.invSuccReal n) ∂ν = 0 := by
    intro n
    have h1 : (fun x : S => ((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) /
        Kallenberg.Internal.JumpProcess.invSuccReal n) =
        fun x : S => (Kallenberg.Internal.JumpProcess.invSuccReal n)⁻¹ *
          ((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) := by
      funext x
      rw [div_eq_mul_inv, mul_comm]
    rw [h1, integral_const_mul,
      integral_sub (hT_int (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal) hf_int,
      hT_eq_ν (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal, sub_self, mul_zero]
  have hconst_lim : Tendsto (fun n : ℕ => ∫ x,
      (((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) /
        Kallenberg.Internal.JumpProcess.invSuccReal n) ∂ν) atTop (𝓝 0) := by
    have : (fun n : ℕ => ∫ x,
        (((∫ z, f z ∂μ (Kallenberg.Internal.JumpProcess.invSuccReal n).toNNReal x) - f x) /
          Kallenberg.Internal.JumpProcess.invSuccReal n) ∂ν) = fun _ => 0 := by
      funext n
      exact hquot_zero n
    rw [this]
    exact tendsto_const_nhds
  have hgen_zero : ∫ x, (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x) ∂ν = 0 :=
    tendsto_nhds_unique hlim hconst_lim
  have hident := integral_zero_generator_indicator_eq hα ν hc hB
  have hreal_toReal : ((ν.bind α) B).toReal =
      ((ν.withDensity fun x => α x Set.univ) B).toReal := by
    have hdiff : ((ν.bind α) B).toReal -
        ((ν.withDensity fun x => α x Set.univ) B).toReal = 0 := by
      rw [← hident]
      exact hgen_zero
    exact sub_eq_zero.1 hdiff
  have hνα_fin : IsFiniteMeasure (ν.bind α) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ α.aemeasurable]
    simpa using hc⟩
  have hw_fin : IsFiniteMeasure (ν.withDensity fun x => α x Set.univ) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using hc⟩
  have h1 : ENNReal.ofReal ((ν.bind α).real B) = (ν.bind α) B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ν.bind α) B)]
  have h2 : ENNReal.ofReal ((ν.withDensity fun x => α x Set.univ).real B) =
      (ν.withDensity fun x => α x Set.univ) B := by
    rw [Measure.real, ENNReal.ofReal_toReal
      (measure_ne_top (ν.withDensity fun x => α x Set.univ) B)]
  rw [← h1, ← h2]
  exact congrArg ENNReal.ofReal (by simpa [Measure.real] using hreal_toReal)

/-- The balance equation `ν.bind α = c · ν` is equivalent to invariance of the rate-weighted law
under the normalized jump kernel. -/
private theorem bind_alpha_eq_withDensity_iff {S : Type v} [MeasurableSpace S]
    {α : Kernel S S} (hαsmul : ∀ x, α x = α x Set.univ • α.jumpKernel x)
    (ν : Measure S) :
    ν.bind α = ν.withDensity (fun x => α x Set.univ) ↔
      α.jumpKernel.Invariant (ν.withDensity fun x => α x Set.univ) := by
  let c : S → ℝ≥0∞ := fun x => α x Set.univ
  have hcmeas : Measurable c := α.measurable_coe MeasurableSet.univ
  have hcomp : (ν.withDensity c).bind α.jumpKernel = ν.bind α := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB α.jumpKernel.aemeasurable,
      Measure.bind_apply hB α.aemeasurable]
    calc
      ∫⁻ x, α.jumpKernel x B ∂(ν.withDensity c)
          = ∫⁻ x, c x * α.jumpKernel x B ∂ν := by
            rw [lintegral_withDensity_eq_lintegral_mul ν hcmeas
              (α.jumpKernel.measurable_coe hB)]
            simp only [Pi.mul_apply]
      _ = ∫⁻ x, α x B ∂ν := by
            refine lintegral_congr fun x => ?_
            rw [hαsmul x, Measure.smul_apply, smul_eq_mul]
  constructor
  · intro h
    change (ν.withDensity c).bind α.jumpKernel = ν.withDensity c
    rw [hcomp]
    exact h
  · intro h
    change ν.bind α = ν.withDensity c
    rw [← hcomp]
    exact h

/-- The balance equation `ν.bind α = c · ν` annihilates every bounded jump-generator integral. -/
private theorem integral_generator_eq_zero_of_bind_alpha {S : Type v} [MeasurableSpace S]
    {α : Kernel S S} (hαfin : ∀ x, α x Set.univ < ∞) (ν : Measure S) [IsProbabilityMeasure ν]
    (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hνα : ν.bind α = ν.withDensity fun x => α x Set.univ)
    {g : S → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    ∫ x, (∫ y, (g y - g x) ∂α x) ∂ν = 0 := by
  let c : S → ℝ≥0∞ := fun x => α x Set.univ
  have hcmeas : Measurable c := α.measurable_coe MeasurableSet.univ
  have hc_real_int : Integrable (fun x : S => (c x).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hfin_bind : IsFiniteMeasure (ν.bind α) := ⟨by
    rw [hνα, withDensity_apply _ MeasurableSet.univ]
    simpa [c] using hc⟩
  have : IsFiniteMeasure (ν.bind α) := hfin_bind
  have hpt : ∀ x : S,
      (∫ y, (g y - g x) ∂α x) = (∫ y, g y ∂α x) - g x * (c x).toReal := by
    intro x
    have hfin : IsFiniteMeasure (α x) := ⟨by simpa [c] using hαfin x⟩
    have hIntG : Integrable g (α x) :=
      Integrable.of_bound hg.aestronglyMeasurable 1
        (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hg1 y)
    have hIntC : Integrable (fun _ : S => g x) (α x) := integrable_const _
    rw [integral_sub hIntG hIntC, integral_const]
    simp [c, Measure.real, smul_eq_mul, mul_comm]
  rw [integral_congr_ae (Eventually.of_forall fun x => hpt x)]
  have hGmeas : Measurable fun x : S => ∫ y, g y ∂α x :=
    hg.stronglyMeasurable.integral_kernel.measurable
  have hG_int : Integrable (fun x : S => ∫ y, g y ∂α x) ν := by
    refine Integrable.mono' hc_real_int hGmeas.aestronglyMeasurable ?_
    filter_upwards with x
    have hfin : IsFiniteMeasure (α x) := ⟨by simpa [c] using hαfin x⟩
    have h := norm_integral_le_of_norm_le_const (μ := α x) (f := g) (C := 1)
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hg1 y)
    simpa [Real.norm_eq_abs, Measure.real, c] using h
  have hB_int : Integrable (fun x : S => g x * (c x).toReal) ν := by
    refine Integrable.mono' hc_real_int (hg.mul hcmeas.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      |g x| * (c x).toReal ≤ 1 * (c x).toReal :=
        mul_le_mul_of_nonneg_right (hg1 x) ENNReal.toReal_nonneg
      _ = (c x).toReal := one_mul _
  rw [integral_sub hG_int hB_int]
  have hbind : ∫ x, (∫ y, g y ∂α x) ∂ν = ∫ y, g y ∂(ν.bind α) :=
    integral_kernel_eq_bind (κ := α) (ν := ν) hg hg1
  have hwith : ∫ x, g x * (c x).toReal ∂ν =
      ∫ x, g x ∂(ν.withDensity c) :=
    integral_withDensity_eq_integral_mul_toReal hcmeas
      (Eventually.of_forall fun x => by simpa [c] using hαfin x)
  rw [hbind, hwith, ← hνα]
  exact sub_self _

/-- The balance equation `ν.bind α = c · ν` implies invariance under every kernel of the pure-jump
semigroup. -/
private theorem bind_alpha_imp_invariant_all {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hνα : ν.bind α = ν.withDensity fun x => α x Set.univ) :
    ∀ t, (μ t).Invariant ν := by
  intro t
  have : IsMarkovKernel (μ t) := hα.1.isMarkovKernel t
  have : IsProbabilityMeasure (ν.bind (μ t)) := inferInstance
  refine Measure.ext fun B hB => ?_
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hC : ∀ z, |f z| ≤ (1 : ℝ) := by
    intro z
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hbdd : ∃ C, ∀ z, |f z| ≤ C := ⟨1, hC⟩
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_real_int : Integrable (fun x : S => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  let g : ℝ → ℝ := fun s => ∫ x, (∫ z, f z ∂μ s.toNNReal x) ∂ν
  have hT_meas (s : ℝ) : Measurable fun x : S => ∫ z, f z ∂μ s.toNNReal x :=
    (hf.stronglyMeasurable.integral_kernel (κ := μ s.toNNReal)).measurable
  have hTx_cont (x : S) : Continuous fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x :=
    (continuous_transition_of_hasOptionalRateKernel hα hf hbdd x).comp
      (continuous_real_toNNReal.comp continuous_id)
  have hg_cont : Continuous g := by
    refine continuous_of_dominated (μ := ν)
      (F := fun (s : ℝ) (x : S) => ∫ z, f z ∂μ s.toNNReal x)
      (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro s
      exact (hT_meas s).aestronglyMeasurable
    · intro s
      filter_upwards with x
      simpa [Real.norm_eq_abs] using abs_transition_integral_le hα.1 hC s.toNNReal x
    · exact integrable_const 1
    · exact Eventually.of_forall fun x => hTx_cont x
  have hg_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g 0 s := by
    intro s0 hs0
    let F : ℝ → S → ℝ := fun s x => ∫ z, f z ∂μ s.toNNReal x
    let F' : ℝ → S → ℝ := fun s x =>
      ∫ y, ((∫ z, f z ∂μ s.toNNReal y) - (∫ z, f z ∂μ s.toNNReal x)) ∂α x
    let bound : S → ℝ := fun x => 2 * (α x Set.univ).toReal
    have hT_u_meas : Measurable fun x : S => ∫ z, f z ∂μ s0.toNNReal x :=
      (hf.stronglyMeasurable.integral_kernel (κ := μ s0.toNNReal)).measurable
    have hF'_eq : F' s0 = fun x : S =>
        (∫ y, (∫ z, f z ∂μ s0.toNNReal y) ∂α x) -
          (∫ z, f z ∂μ s0.toNNReal x) * (α x Set.univ).toReal := by
      funext x
      have hfin : IsFiniteMeasure (α x) :=
        ⟨by simpa using hasOptionalRateKernel_lt_top hα x⟩
      have hInt1 : Integrable (fun y : S => ∫ z, f z ∂μ s0.toNNReal y) (α x) :=
        Integrable.of_bound hT_u_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun y => by
            simpa [Real.norm_eq_abs] using abs_transition_integral_le hα.1 hC s0.toNNReal y)
      have hInt2 : Integrable (fun _ : S => ∫ z, f z ∂μ s0.toNNReal x) (α x) :=
        integrable_const _
      dsimp [F']
      rw [integral_sub hInt1 hInt2, integral_const]
      simp [Measure.real, smul_eq_mul, mul_comm]
    have hF'_meas : AEStronglyMeasurable (F' s0) ν := by
      have hGmeas : Measurable fun x : S =>
          ∫ y, (∫ z, f z ∂μ s0.toNNReal y) ∂α x :=
        hT_u_meas.stronglyMeasurable.integral_kernel.measurable
      have hBmeas : Measurable fun x : S =>
          (∫ z, f z ∂μ s0.toNNReal x) * (α x Set.univ).toReal :=
        hT_u_meas.mul hcmeas.ennreal_toReal
      rw [hF'_eq]
      exact (hGmeas.sub hBmeas).aestronglyMeasurable
    have hInt_s0 : Integrable (F s0) ν := by
      refine Integrable.of_bound (hT_meas s0).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      simpa [F, Real.norm_eq_abs] using abs_transition_integral_le hα.1 hC s0.toNNReal x
    have hF_meas : ∀ᶠ s in 𝓝 s0, AEStronglyMeasurable (F s) ν :=
      Eventually.of_forall fun s => (hT_meas s).aestronglyMeasurable
    have hbound_int : Integrable bound ν := by
      dsimp [bound]
      simpa [mul_assoc] using hc_real_int.const_mul 2
    have hbound : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioi (0 : ℝ), ‖F' s x‖ ≤ bound x := by
      filter_upwards with x
      intro s _
      rw [Real.norm_eq_abs]
      simpa [F', bound] using abs_generator_integral_le hα hC s.toNNReal x
    have hdiff : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun r : ℝ => F r x) (F' s x) s := by
      filter_upwards with x
      intro s hs
      have hder := (hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hα hf hbdd x).1
        s.toNNReal
      have hsco : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s (le_of_lt hs)
      rw [hsco] at hder
      have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioi_mem_nhds hs) fun z hz => le_of_lt hz
      simpa [F, F'] using hder.hasDerivAt hmem
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := ν) (x₀ := s0) (s := Set.Ioi (0 : ℝ)) (F := F) (bound := bound)
      (Ioi_mem_nhds hs0) hF_meas hInt_s0 hF'_meas hbound hbound_int hdiff
    have hzero_der : ∫ x, F' s0 x ∂ν = 0 := by
      have hg1 : ∀ x : S, |∫ z, f z ∂μ s0.toNNReal x| ≤ 1 := fun x =>
        abs_transition_integral_le hα.1 hC s0.toNNReal x
      simpa [F'] using integral_generator_eq_zero_of_bind_alpha
        (fun x => hasOptionalRateKernel_lt_top hα x) ν hc hνα hT_u_meas hg1
    have hderiv0 : HasDerivAt (fun s : ℝ => ∫ x, F s x ∂ν) 0 s0 :=
      hres.2.congr_deriv hzero_der
    simpa [F, g] using hderiv0
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hg_deriv s hs).deriv)
  have hseq : Tendsto Kallenberg.Internal.JumpProcess.invSuccReal atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Kallenberg.Internal.JumpProcess.tendsto_invSuccReal,
      Eventually.of_forall fun n => Kallenberg.Internal.JumpProcess.invSuccReal_pos n⟩
  have h0lim : Tendsto (fun n => g (Kallenberg.Internal.JumpProcess.invSuccReal n)) atTop (𝓝 (g 0)) :=
    (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hseq
  have haclim : Tendsto (fun n => g (Kallenberg.Internal.JumpProcess.invSuccReal n)) atTop (𝓝 a) := by
    have : (fun n => g (Kallenberg.Internal.JumpProcess.invSuccReal n)) = fun _ => a := by
      funext n
      exact ha _ (Kallenberg.Internal.JumpProcess.invSuccReal_pos n)
    rw [this]
    exact tendsto_const_nhds
  have ha0 : a = g 0 := tendsto_nhds_unique haclim h0lim
  have hg_const (s : ℝ) (hs : 0 ≤ s) : g s = g 0 := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · rw [ha s hlt, ha0]
  have hT_eq : ∫ x, (∫ z, f z ∂μ t x) ∂ν = ∫ x, f x ∂ν := by
    have h1 : ∫ x, (∫ z, f z ∂μ t x) ∂ν = g (t : ℝ) := by
      dsimp [g]
      rw [Real.toNNReal_coe]
    rw [h1, hg_const (t : ℝ) (by positivity)]
    dsimp [g]
    rw [Real.toNNReal_zero]
    exact integral_congr_ae (Eventually.of_forall fun x => transition_zero_eq hα.1 hf x)
  have hbind : ∫ x, (∫ z, f z ∂μ t x) ∂ν = ∫ z, f z ∂(ν.bind (μ t)) :=
    integral_kernel_eq_bind (κ := μ t) (ν := ν) hf hC
  have hL : ∫ z, f z ∂(ν.bind (μ t)) = (ν.bind (μ t)).real B := by
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have hR : ∫ z, f z ∂ν = ν.real B := by
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have hreal : (ν.bind (μ t)).real B = ν.real B := by
    rw [← hL, ← hbind, hT_eq, hR]
  have h1 : ENNReal.ofReal ((ν.bind (μ t)).real B) = (ν.bind (μ t)) B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ν.bind (μ t)) B)]
  have h2 : ENNReal.ofReal (ν.real B) = ν B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν B)]
  rw [← h1, ← h2, hreal]

/-- [kallenberg2021], Proposition 13.10. For a probability law with integrable total jump rate,
invariance under the continuous-time semigroup is equivalent to invariance of the rate-weighted law
under the normalized rate kernel `α.jumpKernel`, which is the Dirac kernel where the rate is zero.
The weighted law is finite but need not be a probability and may be zero. -/
theorem invariant_iff_invariant_jumpKernel_of_hasOptionalRateKernel
    {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α) (ν : Measure S) [IsProbabilityMeasure ν]
    (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    (∀ t, (μ t).Invariant ν) ↔
      α.jumpKernel.Invariant (ν.withDensity fun x ↦ α x Set.univ) := by
  have hαsmul : ∀ x, α x = α x Set.univ • α.jumpKernel x :=
    rate_eq_smul_jumpKernel hα
  have hiff := bind_alpha_eq_withDensity_iff hαsmul ν
  constructor
  · intro hinv
    rw [← hiff]
    exact invariant_all_imp_bind_alpha hα ν hc hinv
  · intro hjump
    have hνα : ν.bind α = ν.withDensity fun x => α x Set.univ := hiff.2 hjump
    exact bind_alpha_imp_invariant_all hα ν hc hνα

end Kallenberg.Internal.PureJump
