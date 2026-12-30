/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
import Kallenberg.Internal.MalliavinCalculus.GraphLimits
import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Kallenberg.Internal.MalliavinCalculus.ZeroGradient
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Differentiable event indicators

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private abbrev indicatorKernel (t : ℝ) : ℝ := (1 - Real.cos (Real.pi * t)) / 2

private abbrev indicatorKernelFin (z : Fin 1 → ℝ) : ℝ := indicatorKernel (z 0)

private lemma hasDerivAt_indicatorKernel (t : ℝ) :
    HasDerivAt indicatorKernel (Real.pi / 2 * Real.sin (Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (Real.pi * s))
      (0 - (-Real.sin (Real.pi * t) * Real.pi)) t :=
    (hasDerivAt_const (c := (1 : ℝ)) (x := t)).sub hcos
  have hdiv := hsub.div_const 2
  convert hdiv using 1
  ring

private lemma partialDeriv_indicatorKernelFin (i : Fin 1) (z : Fin 1 → ℝ) :
    partialDeriv i indicatorKernelFin z =
      Real.pi / 2 * Real.sin (Real.pi * z 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [partialDeriv]
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) z)
  have hcomp := (hasDerivAt_indicatorKernel (z 0)).comp_hasFDerivAt z hproj
  have hF : HasFDerivAt indicatorKernelFin
      ((Real.pi / 2 * Real.sin (Real.pi * z 0)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) z := by
    change HasFDerivAt (fun z : Fin 1 → ℝ ↦ indicatorKernel (z 0))
      ((Real.pi / 2 * Real.sin (Real.pi * z 0)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) z
    exact hcomp
  rw [hF.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    ite_true, mul_one, smul_eq_mul]

private lemma indicatorKernelFin_contDiff : ContDiff ℝ 1 indicatorKernelFin := by
  unfold indicatorKernelFin indicatorKernel
  fun_prop

private lemma partialDeriv_indicatorKernelFin_norm_le (i : Fin 1) (z : Fin 1 → ℝ) :
    ‖partialDeriv i indicatorKernelFin z‖ ≤ Real.pi / 2 := by
  rw [partialDeriv_indicatorKernelFin, Real.norm_eq_abs]
  have hsin : |Real.sin (Real.pi * z 0)| ≤ 1 := Real.abs_sin_le_one _
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  calc
    |Real.pi / 2 * Real.sin (Real.pi * z 0)| =
        Real.pi / 2 * |Real.sin (Real.pi * z 0)| := by
      rw [abs_mul, abs_of_nonneg hpi]
    _ ≤ Real.pi / 2 * 1 := mul_le_mul_of_nonneg_left hsin hpi
    _ = Real.pi / 2 := mul_one _

private lemma indicatorKernelFin_indicator (s : Set Ω) (ω : Ω) :
    indicatorKernelFin (fun _ : Fin 1 ↦ s.indicator 1 ω) = s.indicator 1 ω := by
  by_cases hmem : ω ∈ s
  · simp [indicatorKernelFin, indicatorKernel, Set.indicator_of_mem hmem, Real.cos_pi]
  · simp [indicatorKernelFin, indicatorKernel, Set.indicator_of_notMem hmem]

private lemma partialDeriv_indicatorKernelFin_indicator (s : Set Ω) (ω : Ω) :
    partialDeriv (0 : Fin 1) indicatorKernelFin (fun _ : Fin 1 ↦ s.indicator 1 ω) = 0 := by
  rw [partialDeriv_indicatorKernelFin]
  by_cases hmem : ω ∈ s
  · simp [Set.indicator_of_mem hmem, Real.sin_pi]
  · simp [Set.indicator_of_notMem hmem]

private lemma isSmoothCylinderDerivative_const (ζ : H → Ω → ℝ) (c : ℝ) :
    IsSmoothCylinderDerivative ζ (fun _ : Ω ↦ c) (0 : Ω → H) := by
  refine ⟨0, Fin.elim0, fun _ ↦ c, contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl, ?_⟩
  funext ω
  simp

private lemma zero_derivative_of_indicator {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {A : Set Ω} {U : Ω → H}
    (hU : HasMalliavinDerivative ζ P 2 (A.indicator 1) U) :
    HasMalliavinDerivative ζ P 2 (A.indicator 1) (0 : Ω → H) := by
  classical
  let ξ : Ω → ℝ := A.indicator 1
  change HasMalliavinDerivative ζ P 2 ξ U at hU
  obtain ⟨hξmem, hUmem, X, V, hS, hXlim, hVlim⟩ := hU
  have hXm (n : ℕ) : AEStronglyMeasurable (X n) P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (p := 2) (by norm_num) (hS n)).1.1.aestronglyMeasurable
  have hVm (n : ℕ) : AEStronglyMeasurable (V n) P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (p := 2) (by norm_num) (hS n)).2.1.1.aestronglyMeasurable
  have hXlim' : Tendsto (fun n ↦ eLpNorm (X n - ξ) 2 P) atTop (𝓝 0) := hXlim
  have hTendsto : TendstoInMeasure P X atTop ξ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hXlim'
  obtain ⟨φ, hφmono, hφae⟩ := hTendsto.exists_seq_tendsto_ae
  have hXsub : Tendsto (fun n ↦ eLpNorm (X (φ n) - ξ) 2 P) atTop (𝓝 0) :=
    hXlim'.comp hφmono.tendsto_atTop
  have hVsub : Tendsto (fun n ↦ eLpNorm (V (φ n) - U) 2 P) atTop (𝓝 0) :=
    hVlim.comp hφmono.tendsto_atTop
  let Y : ℕ → Ω → ℝ := fun n w ↦ indicatorKernelFin (fun _ : Fin 1 ↦ X (φ n) w)
  let Z : ℕ → Ω → H := fun n w ↦
    ∑ i : Fin 1, partialDeriv i indicatorKernelFin
      (fun _ : Fin 1 ↦ X (φ n) w) • V (φ n) w
  have hSmooth (n : ℕ) : IsSmoothCylinderDerivative ζ (Y n) (Z n) := by
    exact CylinderComposition.compose (ζ := ζ) (n := 1)
      (X := fun _ : Fin 1 ↦ X (φ n)) (U := fun _ : Fin 1 ↦ V (φ n))
      (f := indicatorKernelFin) indicatorKernelFin_contDiff
      ⟨Real.pi / 2, fun i z ↦ partialDeriv_indicatorKernelFin_norm_le i z⟩
      (fun _ ↦ hS (φ n))
  have hYlim : Tendsto (fun n ↦ eLpNorm (Y n - ξ) 2 P) atTop (𝓝 0) := by
    obtain ⟨L, hLlip, -⟩ := CylinderComposition.bound indicatorKernelFin_contDiff.differentiable_one
      ⟨Real.pi / 2, fun i z ↦ partialDeriv_indicatorKernelFin_norm_le i z⟩
    have hmul : Tendsto (fun n ↦ ENNReal.ofReal (L : ℝ) *
        eLpNorm (X (φ n) - ξ) 2 P) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_coe_nnreal, mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L : ℝ)) hXsub
          (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hmeas : AEStronglyMeasurable (Y n - ξ) P := by
      exact (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
        (p := 2) (by norm_num) (hSmooth n)).1.1.aestronglyMeasurable.sub
          hξmem.1.aestronglyMeasurable
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ?_ 2
    filter_upwards with w
    have hξg : ξ w = indicatorKernelFin (fun _ : Fin 1 ↦ ξ w) := by
      exact (indicatorKernelFin_indicator A w).symm
    have hYval : Y n w = indicatorKernelFin (fun _ : Fin 1 ↦ X (φ n) w) := rfl
    have hdist := hLlip.dist_le_mul (fun _ : Fin 1 ↦ X (φ n) w)
      (fun _ : Fin 1 ↦ ξ w)
    have hdist' : dist (indicatorKernelFin (fun _ : Fin 1 ↦ X (φ n) w))
        (indicatorKernelFin (fun _ : Fin 1 ↦ ξ w)) ≤
          (L : ℝ) * dist (X (φ n) w) (ξ w) := by
      simpa only [dist_pi_const] using hdist
    calc
      ‖Y n w - ξ w‖ = dist (Y n w) (ξ w) := by rw [dist_eq_norm]
      _ = dist (indicatorKernelFin (fun _ : Fin 1 ↦ X (φ n) w))
          (indicatorKernelFin (fun _ : Fin 1 ↦ ξ w)) := by
        exact congrArg₂ dist hYval hξg
      _ ≤ (L : ℝ) * dist (X (φ n) w) (ξ w) := hdist'
      _ = (L : ℝ) * ‖X (φ n) w - ξ w‖ := by
        rw [Real.dist_eq, Real.norm_eq_abs]
  have hpartial_cont : Continuous (partialDeriv (0 : Fin 1) indicatorKernelFin) := by
    change Continuous fun z ↦ fderiv ℝ indicatorKernelFin z (Pi.single (0 : Fin 1) 1)
    exact (contDiff_one_iff_fderiv.mp indicatorKernelFin_contDiff).2.clm_apply continuous_const
  let coef : ℕ → Ω → ℝ := fun n w ↦
    partialDeriv (0 : Fin 1) indicatorKernelFin (fun _ : Fin 1 ↦ X (φ n) w)
  have hcoef_meas (n : ℕ) : AEStronglyMeasurable (coef n) P := by
    have htuple : AEStronglyMeasurable
        (fun w : Ω ↦ fun _ : Fin 1 ↦ X (φ n) w) P := by
      apply AEMeasurable.aestronglyMeasurable
      exact AEMeasurable.of_eval (fun _ : Fin 1 ↦ (hXm (φ n)).aemeasurable)
    exact hpartial_cont.comp_aestronglyMeasurable htuple
  let Aseq : ℕ → Ω → H := fun n w ↦ coef n w • (V (φ n) w - U w)
  let Dseq : ℕ → Ω → H := fun n w ↦ coef n w • U w
  have hAmeas (n : ℕ) : AEStronglyMeasurable (Aseq n) P :=
    (hcoef_meas n).smul ((hVm (φ n)).sub hUmem.1.aestronglyMeasurable)
  have hAbound (n : ℕ) : eLpNorm (Aseq n) 2 P ≤
      ENNReal.ofReal (Real.pi / 2) * eLpNorm (V (φ n) - U) 2 P := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hAmeas n)
    filter_upwards with w
    calc
      ‖Aseq n w‖ = ‖coef n w‖ * ‖V (φ n) w - U w‖ := by
        simp only [Aseq, norm_smul]
      _ ≤ (Real.pi / 2) * ‖V (φ n) w - U w‖ := by
        exact mul_le_mul_of_nonneg_right
          (partialDeriv_indicatorKernelFin_norm_le 0 _) (norm_nonneg _)
  have hAlim : Tendsto (fun n ↦ eLpNorm (Aseq n) 2 P) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ ENNReal.ofReal (Real.pi / 2) *
        eLpNorm (V (φ n) - U) 2 P) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_coe_nnreal, mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.pi / 2)) hVsub
          (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) hAbound
  have hDmeas (n : ℕ) : AEStronglyMeasurable (Dseq n) P :=
    (hcoef_meas n).smul hUmem.1.aestronglyMeasurable
  have hDbound (n : ℕ) (w : Ω) : ‖Dseq n w‖ ≤ (Real.pi / 2) * ‖U w‖ := by
    simp only [Dseq, norm_smul]
    exact mul_le_mul_of_nonneg_right
      (partialDeriv_indicatorKernelFin_norm_le 0 _) (norm_nonneg _)
  have hDpoint : ∀ᵐ w ∂P, Tendsto (fun n ↦ Dseq n w) atTop (𝓝 (0 : H)) := by
    filter_upwards [hφae] with w hw
    have htuple : Tendsto (fun n ↦ fun _ : Fin 1 ↦ X (φ n) w) atTop
        (𝓝 (fun _ : Fin 1 ↦ ξ w)) := tendsto_pi_nhds.2 fun _ ↦ hw
    have hcoef_lim : Tendsto (fun n ↦ coef n w) atTop
        (𝓝 (partialDeriv (0 : Fin 1) indicatorKernelFin
          (fun _ : Fin 1 ↦ ξ w))) :=
      hpartial_cont.continuousAt.tendsto.comp htuple
    have htarget : partialDeriv (0 : Fin 1) indicatorKernelFin
        (fun _ : Fin 1 ↦ ξ w) = 0 := by
      simpa only [ξ] using partialDeriv_indicatorKernelFin_indicator A w
    simpa only [Dseq, htarget, zero_smul] using hcoef_lim.smul_const (U w)
  have hDlim : Tendsto (fun n ↦ eLpNorm (Dseq n) 2 P) atTop (𝓝 0) := by
    have h0 := GraphLimits.dominated (P := P) (p := 2) (by norm_num) (by norm_num)
      (X := Dseq) (x := (0 : Ω → H)) (B := fun w ↦ (Real.pi / 2) * ‖U w‖)
      hDmeas (hUmem.1.norm.const_mul (Real.pi / 2))
      (fun n ↦ Eventually.of_forall (hDbound n)) hDpoint
    simpa using h0
  have hZdecomp (n : ℕ) : Z n = Aseq n + Dseq n := by
    funext w
    simp only [Z, Aseq, Dseq, coef, Fin.sum_univ_one, Pi.add_apply, smul_sub]
    abel
  have hZlim : Tendsto (fun n ↦ eLpNorm (Z n - (0 : Ω → H)) 2 P) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ eLpNorm (Aseq n) 2 P + eLpNorm (Dseq n) 2 P)
        atTop (𝓝 0) := by
      simpa using hAlim.add hDlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hEq : Z n - (0 : Ω → H) = Aseq n + Dseq n := by
      rw [hZdecomp n, sub_zero]
    rw [hEq]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨hξmem, memGaussianLp_zero ζ 2 P, Y, Z, hSmooth, hYlim, ?_⟩
  simpa using hZlim

/-- [kallenberg2021], Corollary 21.10: an indicator of an event in the generated σ-field has an `L²`
Malliavin derivative exactly when the event has probability zero or one. -/
theorem hasMalliavinDerivative_indicator_iff_measure_eq_zero_or_one {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} (hA : MeasurableSet[processMeasurableSpace ζ] A) :
    (∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (A.indicator 1) U) ↔ P A = 0 ∨ P A = 1 := by
  constructor
  · rintro ⟨U, hU⟩
    have hA_amb : MeasurableSet A := (processMeasurableSpace_le hζm) A hA
    have hzero : HasMalliavinDerivative ζ P 2 (A.indicator 1) (0 : Ω → H) :=
      zero_derivative_of_indicator hζ hU
    have h0 : (0 : Ω → H) =ᵐ[P] 0 := ae_eq_refl 0
    have hconst : A.indicator (1 : Ω → ℝ) =ᵐ[P]
        fun _ ↦ ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P :=
      (hasMalliavinDerivative_ae_eq_zero_iff_ae_eq_const hζ hzero).1 h0
    let c : ℝ := ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P
    obtain ⟨ω, hω⟩ := hconst.exists
    have hω' : A.indicator (1 : Ω → ℝ) ω = c := hω
    by_cases hmem : ω ∈ A
    · have hc1 : c = 1 := by
        simp only [Set.indicator_of_mem hmem, Pi.one_apply] at hω'
        exact hω'.symm
      have haeA : ∀ᵐ ω ∂P, ω ∈ A := by
        filter_upwards [hconst] with ω hω
        have h1 : A.indicator (1 : Ω → ℝ) ω = 1 := by
          simpa only [c, hc1] using hω
        exact (Set.indicator_eq_one_iff_mem (M₀ := ℝ)).1 h1
      have hAc : P Aᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [haeA] with ω hω
        simp [hω])
      exact Or.inr ((prob_compl_eq_zero_iff hA_amb).1 hAc)
    · have hc0 : c = 0 := by
        simp only [Set.indicator_of_notMem hmem] at hω'
        exact hω'.symm
      have haeNot : ∀ᵐ ω ∂P, ω ∉ A := by
        filter_upwards [hconst] with ω hω
        have h0' : A.indicator (1 : Ω → ℝ) ω = 0 := by
          simpa only [c, hc0] using hω
        exact (Set.indicator_eq_zero_iff_notMem (M₀ := ℝ)).1 h0'
      exact Or.inl (measure_eq_zero_iff_ae_notMem.mpr haeNot)
  · intro hprob
    have hA_amb : MeasurableSet A := (processMeasurableSpace_le hζm) A hA
    rcases hprob with h0 | h1
    · have hξ : A.indicator (1 : Ω → ℝ) =ᵐ[P] (fun _ : Ω ↦ (0 : ℝ)) := by
        exact indicator_meas_zero (μ := P) (s := A) (f := (1 : Ω → ℝ)) h0
      have hconst : HasMalliavinDerivative ζ P 2 (fun _ : Ω ↦ (0 : ℝ)) (0 : Ω → H) :=
        hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
          (p := 2) (by norm_num) (isSmoothCylinderDerivative_const ζ 0)
      refine ⟨0, ?_⟩
      exact hasMalliavinDerivative_congr hconst hξ.symm (ae_eq_refl 0)
    · have hAc : P Aᶜ = 0 := (prob_compl_eq_zero_iff hA_amb).2 h1
      have haeA : ∀ᵐ ω ∂P, ω ∈ A := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hAc] with ω hω
        simpa using hω
      have hξ : A.indicator (1 : Ω → ℝ) =ᵐ[P] (fun _ : Ω ↦ (1 : ℝ)) := by
        filter_upwards [haeA] with ω hω
        simp [Set.indicator_of_mem hω]
      have hconst : HasMalliavinDerivative ζ P 2 (fun _ : Ω ↦ (1 : ℝ)) (0 : Ω → H) :=
        hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
          (p := 2) (by norm_num) (isSmoothCylinderDerivative_const ζ 1)
      refine ⟨0, ?_⟩
      exact hasMalliavinDerivative_congr hconst hξ.symm (ae_eq_refl 0)

end
end Kallenberg.Internal.MalliavinCalculus
