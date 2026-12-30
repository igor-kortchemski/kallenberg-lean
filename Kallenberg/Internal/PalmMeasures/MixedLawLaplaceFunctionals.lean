/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions

import Kallenberg.Internal.PalmMeasures.PalmExpNeg
import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
import Kallenberg.Internal.PointProcesses.RandomMeasureBasics
import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
import Kallenberg.Internal.PointProcesses.BinomialLaw

/-! # Laplace functionals of mixed Poisson and mixed binomial laws

Checks of the definitions `mixedPoissonLaw` and `mixedBinomialLaw`, stated in
`Kallenberg.PalmMeasures.CompoundCampbell`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The Laplace functional of the Poisson kernel with boundedly finite intensity. -/
private lemma lintegral_ofReal_expNeg_poissonKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Measure S, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂x)) ∂(poissonKernel S μ) =
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ)) := by
  let ν : Measure (Measure S) := poissonKernel S μ
  have hprob : IsProbabilityMeasure ν :=
    ((Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel).isProbabilityMeasure μ
  have hproc : IsPoissonProcess (fun x : Measure S => x) μ ν :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have hψ := Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson hproc hf
  have hmeas_g : Measurable (fun x : Measure S =>
      ENNReal.oneSubExpNeg (∫⁻ s, f s ∂x)) :=
    Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp (Measure.measurable_lintegral hf)
  have hfin : ∫⁻ x : Measure S, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂x) ∂ν ≠ ∞ := by
    rw [hψ]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _)
  have hpt : ∀ x : Measure S,
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂x)) =
        1 - ENNReal.oneSubExpNeg (∫⁻ s, f s ∂x) :=
    fun x => ofReal_expNeg_eq_one_sub_oneSubExpNeg _
  calc
    ∫⁻ x : Measure S, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂x)) ∂ν
        = ∫⁻ x : Measure S, (1 - ENNReal.oneSubExpNeg (∫⁻ s, f s ∂x)) ∂ν := by
            simp_rw [hpt]
    _ = (∫⁻ _ : Measure S, (1 : ℝ≥0∞) ∂ν) -
          ∫⁻ x : Measure S, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂x) ∂ν :=
          lintegral_sub hmeas_g hfin
            (Eventually.of_forall fun x => Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _)
    _ = 1 - ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
          rw [lintegral_one, hψ, hprob.measure_univ]
    _ = 1 - ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) := by
          rw [lintegral_congr fun s => (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (f s)).symm]
    _ = ENNReal.ofReal
          (ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ)) :=
          (ofReal_expNeg_eq_one_sub_oneSubExpNeg _).symm

/-- Check of `mixedPoissonLaw`, [kallenberg2021], formula (6) of Chapter 31: the Laplace functional
is `φ(λ(1 - e^{-f}))`, with `φ(t) = ∫ e^{-ta} m(da)`. -/
theorem lintegral_expNeg_mixedPoissonLaw {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {lam : Measure S} (hlam : lam.IsBoundedlyFinite) (m : Measure ℝ≥0)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂(mixedPoissonLaw lam m) =
      ∫⁻ a, ENNReal.ofReal (ENNReal.expNeg (a * ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂lam)) ∂m := by
  have hG_meas : Measurable fun μ : Measure S =>
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂μ)) :=
    ENNReal.measurable_ofReal.comp
      (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf))
  have hκ_meas : Measurable fun a : ℝ≥0 => poissonKernel S ((a : ℝ≥0∞) • lam) :=
    (Kernel.measurable (poissonKernel S)).comp
      (Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure (μ := lam))
  rw [mixedPoissonLaw]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable hG_meas.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [lintegral_ofReal_expNeg_poissonKernel
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul _ ENNReal.coe_ne_top hlam) hf]
  have hsl : ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂((a : ℝ≥0∞) • lam) =
      (a : ℝ≥0∞) * ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂lam := by
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [hsl]

/-- The Laplace transform of the binomial process law at a probability measure. -/
private lemma binomialProcessLaw_integral_expNeg {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂(binomialProcessLaw μ n)
      = (∫ s, ENNReal.expNeg (f s) ∂μ) ^ n := by
  classical
  let F : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  have hF_meas : Measurable F :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf)
  let Ssum : (Fin n → S) → Measure S := fun x => ∑ i, Measure.dirac (x i)
  have hSsum : Measurable Ssum := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hpush : ∫ y, F y ∂(binomialProcessLaw μ n)
      = ∫ x : Fin n → S, F (Ssum x) ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [binomialProcessLaw]
    exact integral_map hSsum.aemeasurable hF_meas.aestronglyMeasurable
  have hpoint : ∀ x : Fin n → S, F (Ssum x) =
      ∏ i : Fin n, ENNReal.expNeg (f (x i)) := by
    intro x
    change ENNReal.expNeg (∫⁻ s, f s ∂(∑ i, Measure.dirac (x i))) = _
    rw [lintegral_finsetSum_measure Finset.univ f (fun i => Measure.dirac (x i))]
    simp_rw [lintegral_dirac' _ hf]
    exact ENNReal.expNeg_sum Finset.univ (fun i => f (x i))
  rw [hpush]
  simp_rw [hpoint]
  rw [integral_fintype_prod_eq_prod (f := fun _ : Fin n => fun s : S => ENNReal.expNeg (f s))
    (μ := fun _ : Fin n => μ) (𝕜 := ℝ)]
  simp

/-- The Laplace transform of the binomial process law in `[0, ∞]`. -/
private lemma lintegral_ofReal_expNeg_binomialProcessLaw {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂y)) ∂(binomialProcessLaw μ n)
      = (∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂μ) ^ n := by
  classical
  let F : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  have hF_meas : Measurable F :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hF_nn : 0 ≤ᵐ[binomialProcessLaw μ n] F :=
    Eventually.of_forall fun y => Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _
  have hF_bound : ∀ᵐ y ∂(binomialProcessLaw μ n), ‖F y‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _)]
    exact Kallenberg.Internal.LimitTheorems.Lind.expNeg_le_one _
  have hInt : Integrable F (binomialProcessLaw μ n) := by
    have hProbBinomial : IsProbabilityMeasure (binomialProcessLaw μ n) :=
      Kallenberg.Internal.PointProcesses.isProbabilityMeasure_binomialProcessLaw μ n
    exact Integrable.of_bound hF_meas.aestronglyMeasurable 1 hF_bound
  have hIntμ : Integrable (fun s : S => ENNReal.expNeg (f s)) μ :=
    Integrable.of_bound
      (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf).aestronglyMeasurable 1
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _)]
        exact Kallenberg.Internal.LimitTheorems.Lind.expNeg_le_one _)
  have hlin : ENNReal.ofReal (∫ y, F y ∂(binomialProcessLaw μ n))
      = ∫⁻ y, ENNReal.ofReal (F y) ∂(binomialProcessLaw μ n) :=
    ofReal_integral_eq_lintegral_ofReal hInt hF_nn
  have hlinμ : ENNReal.ofReal (∫ s, ENNReal.expNeg (f s) ∂μ)
      = ∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hIntμ
      (Eventually.of_forall fun s => Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _)
  calc
    ∫⁻ y, ENNReal.ofReal (F y) ∂(binomialProcessLaw μ n)
        = ENNReal.ofReal (∫ y, F y ∂(binomialProcessLaw μ n)) := hlin.symm
    _ = ENNReal.ofReal ((∫ s, ENNReal.expNeg (f s) ∂μ) ^ n) := by
          rw [binomialProcessLaw_integral_expNeg n hf]
    _ = (ENNReal.ofReal (∫ s, ENNReal.expNeg (f s) ∂μ)) ^ n := by
          rw [ENNReal.ofReal_pow
            (integral_nonneg fun s => Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _)]
    _ = (∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂μ) ^ n := by
          rw [hlinμ]

/-- Check of `mixedBinomialLaw`, [kallenberg2021], formula (6) of Chapter 31: the Laplace functional
is `∑ₙ m{n} (μ e^{-f})ⁿ`. For `μ = λ / ‖λ‖` this is `φ(λ(1 - e^{-f}))`, with
`φ(t) = ∑ₙ m{n} (1 - t / ‖λ‖)ⁿ`. -/
theorem lintegral_expNeg_mixedBinomialLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (m : Measure ℕ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ν, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂ν)) ∂(mixedBinomialLaw μ m) =
      ∫⁻ n, (∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂μ) ^ n ∂m := by
  have hG_meas : Measurable fun ν : Measure S =>
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂ν)) :=
    ENNReal.measurable_ofReal.comp
      (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf))
  have hκ_meas : Measurable fun n : ℕ => binomialProcessLaw μ n :=
    measurable_of_countable _
  rw [mixedBinomialLaw]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable hG_meas.aemeasurable]
  refine lintegral_congr fun n => ?_
  exact lintegral_ofReal_expNeg_binomialProcessLaw n hf

end Kallenberg.Internal.PalmMeasures
