/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus

import Kallenberg.Internal.MalliavinCalculus.AdjointTests
import Kallenberg.Internal.MalliavinCalculus.ClosedChain
import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
import all Kallenberg.Internal.MalliavinCalculus.ExponentTransfer -- for the private helper `hasMalliavinDerivative_mono`
import Kallenberg.Internal.MalliavinCalculus.GaussianStein
import Kallenberg.Internal.MalliavinCalculus.ProductStein
import Kallenberg.Internal.MalliavinCalculus.SmoothCore
import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Kallenberg.Internal.WienerChaos.ProcessVersions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Functionality down to exponent one

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrability of a product of an `L¹` function and an almost-everywhere bounded function. -/
private lemma integrable_mul_of_memLp_one_of_bounded {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} {C : ℝ}
    (hf : MemLp f 1 P) (hg : AEStronglyMeasurable g P)
    (hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  (hf.integrable le_rfl).mul_bdd hg hgb

/-- If an `L¹` sequence converges to zero in `L¹`, its products against a bounded multiplier
have integrals converging to zero. -/
private lemma tendsto_integral_mul_of_eLpNorm_one_tendsto_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hf : ∀ n, MemLp (f n) 1 P)
    (hg_bound : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 0) := by
  have hbound (n : ℕ) : |∫ ω, f n ω * g ω ∂P| ≤
      C * (eLpNorm (f n) 1 P).toReal := by
    calc
      |∫ ω, f n ω * g ω ∂P| ≤ ∫ ω, |f n ω * g ω| ∂P := abs_integral_le_integral_abs
      _ = ∫ ω, ‖f n ω * g ω‖ ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        simp [Real.norm_eq_abs]
      _ ≤ ∫ ω, C * ‖f n ω‖ ∂P := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun ω ↦ norm_nonneg _
        · exact (hf n).integrable le_rfl |>.norm.const_mul C
        · filter_upwards [hg_bound] with ω hω
          calc
            ‖f n ω * g ω‖ = ‖f n ω‖ * ‖g ω‖ := norm_mul _ _
            _ ≤ ‖f n ω‖ * C := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
            _ = C * ‖f n ω‖ := mul_comm _ _
      _ = C * (eLpNorm (f n) 1 P).toReal := by
        rw [integral_const_mul, toReal_eLpNorm,
          lpNorm_one_eq_integral_norm (hf n).aestronglyMeasurable]
  have htoReal : Tendsto (fun n ↦ (eLpNorm (f n) 1 P).toReal) atTop (𝓝 (0 : ℝ)) := by
    have hcomp := (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).comp hlim
    simpa [Function.comp_def] using hcomp
  have hlim_bound : Tendsto (fun n ↦ C * (eLpNorm (f n) 1 P).toReal) atTop (𝓝 0) := by
    simpa using htoReal.const_mul C
  have hlim_abs : Tendsto (fun n ↦ |∫ ω, f n ω * g ω ∂P|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_bound
      (fun _ ↦ abs_nonneg _) hbound
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim_abs)

/-- A smooth cylinder variable is measurable when every Gaussian coordinate is measurable. -/
private lemma measurable_of_isSmoothCylinderDerivative {ζ : H → Ω → ℝ}
    (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative ζ ξ U) : Measurable ξ := by
  obtain ⟨n, a, f, hf, -, rfl, -⟩ := h
  have hcoord : Measurable (fun ω (i : Fin n) ↦ ζ (a i) ω) :=
    Measurable.of_eval (fun i ↦ hζm (a i))
  exact hf.continuous.measurable.comp hcoord

/-- Convergence of the integrals of an `L¹` sequence against a fixed vector coordinate. -/
private lemma tendsto_integral_mul_inner_of_eLpNorm_one {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → H} {Y : Ω → H} {β : Ω → ℝ} {h : H} {C : ℝ}
    (hβ_meas : AEStronglyMeasurable β P)
    (hβb : ∀ᵐ ω ∂P, ‖β ω‖ ≤ C)
    (hU : ∀ n, MemLp (U n) 1 P) (hY : MemLp Y 1 P)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ U n ω - Y ω) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, β ω * inner ℝ (U n ω) h ∂P) atTop
      (𝓝 (∫ ω, β ω * inner ℝ (Y ω) h ∂P)) := by
  let f : ℕ → Ω → ℝ := fun n ω ↦ inner ℝ (U n ω - Y ω) h
  have hf_mem (n : ℕ) : MemLp (f n) 1 P :=
    ((hU n).sub hY).inner_const h
  have hf_lim : Tendsto (fun n ↦ eLpNorm (f n) 1 P) atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (f n) 1 P ≤
        ENNReal.ofReal ‖h‖ * eLpNorm (fun ω ↦ U n ω - Y ω) 1 P := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf_mem n).aestronglyMeasurable
      filter_upwards with ω
      calc
        ‖inner ℝ (U n ω - Y ω) h‖ ≤ ‖U n ω - Y ω‖ * ‖h‖ := norm_inner_le_norm _ _
        _ = ‖h‖ * ‖U n ω - Y ω‖ := mul_comm _ _
    have hconst : Tendsto (fun n ↦ ENNReal.ofReal ‖h‖ *
        eLpNorm (fun ω ↦ U n ω - Y ω) 1 P) atTop (𝓝 0) := by
      have hconst := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖h‖) hlim
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using hconst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hconst (fun _ ↦ zero_le) hle
  have hzero : Tendsto (fun n ↦ ∫ ω, f n ω * β ω ∂P) atTop (𝓝 0) :=
    tendsto_integral_mul_of_eLpNorm_one_tendsto_zero hf_mem hβb hf_lim
  have hintU (n : ℕ) : Integrable (fun ω ↦ β ω * inner ℝ (U n ω) h) P := by
    have h := integrable_mul_of_memLp_one_of_bounded ((hU n).inner_const h) hβ_meas hβb
    simpa [mul_comm] using h
  have hintY : Integrable (fun ω ↦ β ω * inner ℝ (Y ω) h) P := by
    have h := integrable_mul_of_memLp_one_of_bounded (hY.inner_const h) hβ_meas hβb
    simpa [mul_comm] using h
  have heq (n : ℕ) : ∫ ω, f n ω * β ω ∂P =
      (∫ ω, β ω * inner ℝ (U n ω) h ∂P) - ∫ ω, β ω * inner ℝ (Y ω) h ∂P := by
    rw [← integral_sub (hintU n) hintY]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [f, inner_sub_left]
    ring
  have hsub : Tendsto (fun n ↦ (∫ ω, β ω * inner ℝ (U n ω) h ∂P) -
      ∫ ω, β ω * inner ℝ (Y ω) h ∂P) atTop (𝓝 0) :=
    hzero.congr' (Eventually.of_forall heq)
  have hadd := hsub.add (tendsto_const_nhds (x := ∫ ω, β ω * inner ℝ (Y ω) h ∂P))
  simpa only [zero_add, sub_add_cancel] using hadd

/-- Testing a zero derivative against a bounded smooth cylinder whose product with a Gaussian
coordinate is bounded gives zero. -/
private lemma integral_smoothCylinder_test_eq_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Y : Ω → H}
    (hY : HasMalliavinDerivative ζ P p (0 : Ω → ℝ) Y)
    {h : H} {β : Ω → ℝ} {V : Ω → H} (hβ : IsSmoothCylinderDerivative ζ β V)
    {C : ℝ} (hβb : ∀ ω, |β ω| ≤ C)
    (hβζ : ∀ ω, |β ω * ζ h ω| ≤ C) :
    ∫ ω, β ω * inner ℝ (Y ω) h ∂P = 0 := by
  have hY1 := hasMalliavinDerivative_mono (r := 1) hp hY
  obtain ⟨-, hYmem, Xs, Us, hS, hXlim, hUlim⟩ := hY1
  have hXU (n : ℕ) : HasMalliavinDerivative ζ P 1 (Xs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (p := 1) (by norm_num) (hS n)
  have hXmem (n : ℕ) : MemLp (Xs n) 1 P := (hXU n).1.1
  have hUmem (n : ℕ) : MemLp (Us n) 1 P := (hXU n).2.1.1
  have hYmem' : MemLp Y 1 P := hYmem.1
  have hXlim' : Tendsto (fun n ↦ eLpNorm (Xs n) 1 P) atTop (𝓝 0) := by
    simpa using hXlim
  obtain ⟨CV, hCV⟩ := SmoothMoments.gradBound hβ
  have hβ_meas : AEStronglyMeasurable β P :=
    (measurable_of_isSmoothCylinderDerivative hζm hβ).aestronglyMeasurable
  have hLHS : Tendsto (fun n ↦ ∫ ω, Xs n ω * (β ω * ζ h ω) ∂P) atTop (𝓝 0) := by
    apply tendsto_integral_mul_of_eLpNorm_one_tendsto_zero hXmem
    · filter_upwards with ω
      simpa [Real.norm_eq_abs] using hβζ ω
    · exact hXlim'
  have hA : Tendsto (fun n ↦ ∫ ω, Xs n ω * inner ℝ (V ω) h ∂P) atTop (𝓝 0) := by
    have hbound : ∀ᵐ ω ∂P, ‖inner ℝ (V ω) h‖ ≤ |CV| * ‖h‖ := by
      filter_upwards with ω
      calc
        ‖inner ℝ (V ω) h‖ ≤ ‖V ω‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ |CV| * ‖h‖ := mul_le_mul_of_nonneg_right
          ((hCV ω).trans (le_abs_self CV)) (norm_nonneg h)
    apply tendsto_integral_mul_of_eLpNorm_one_tendsto_zero
      (C := |CV| * ‖h‖) hXmem hbound hXlim'
  have hB : Tendsto (fun n ↦ ∫ ω, β ω * inner ℝ (Us n ω) h ∂P) atTop
      (𝓝 (∫ ω, β ω * inner ℝ (Y ω) h ∂P)) := by
    apply tendsto_integral_mul_inner_of_eLpNorm_one hβ_meas
    · filter_upwards with ω
      simpa [Real.norm_eq_abs] using hβb ω
    · exact hUmem
    · exact hYmem'
    · exact hUlim
  have heq (n : ℕ) : (∫ ω, Xs n ω * (β ω * ζ h ω) ∂P) =
      (∫ ω, Xs n ω * inner ℝ (V ω) h ∂P) +
        ∫ ω, β ω * inner ℝ (Us n ω) h ∂P := by
    have hprod := integral_mul_smoothCylinderDerivative hζ (hS n) hβ h
    calc
      (∫ ω, Xs n ω * (β ω * ζ h ω) ∂P) = ∫ ω, Xs n ω * β ω * ζ h ω ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
      _ = (∫ ω, Xs n ω * inner ℝ (V ω) h ∂P) +
          ∫ ω, β ω * inner ℝ (Us n ω) h ∂P := hprod
  have hAB : Tendsto (fun n ↦ (∫ ω, Xs n ω * inner ℝ (V ω) h ∂P) +
      ∫ ω, β ω * inner ℝ (Us n ω) h ∂P) atTop (𝓝 0) := by
    apply hLHS.congr'
    exact Eventually.of_forall fun n ↦ (heq n)
  have hB0 : Tendsto (fun n ↦ ∫ ω, β ω * inner ℝ (Us n ω) h ∂P) atTop (𝓝 0) := by
    have h := hAB.sub hA
    simpa using h
  exact tendsto_nhds_unique hB hB0

/-- A product of two univariate `C¹` functions on two coordinates has bounded first partial
derivatives and the expected derivatives. -/
private lemma smoothFactor_contDiff_bounds (c d : ℝ → ℝ)
    (hc : ContDiff ℝ 1 c) (hd : ContDiff ℝ 1 d)
    {Cc Cd Bc Bd : ℝ}
    (hc_bound : ∀ x, |c x| ≤ Cc) (hd_bound : ∀ x, |d x| ≤ Cd)
    (hdc_bound : ∀ x, |deriv c x| ≤ Bc) (hdd_bound : ∀ x, |deriv d x| ≤ Bd) :
    let f : (Fin 2 → ℝ) → ℝ := fun z => c (z 0) * d (z 1)
    ContDiff ℝ 1 f ∧ (∃ C : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ C) ∧
      (∀ z, partialDeriv 0 f z = deriv c (z 0) * d (z 1)) ∧
      (∀ z, partialDeriv 1 f z = c (z 0) * deriv d (z 1)) := by
  let f : (Fin 2 → ℝ) → ℝ := fun z => c (z 0) * d (z 1)
  change ContDiff ℝ 1 f ∧ (∃ C : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ C) ∧
    (∀ z, partialDeriv 0 f z = deriv c (z 0) * d (z 1)) ∧
      (∀ z, partialDeriv 1 f z = c (z 0) * deriv d (z 1))
  have hc_diff : Differentiable ℝ c := hc.differentiable_one
  have hd_diff : Differentiable ℝ d := hd.differentiable_one
  have hf_cont : ContDiff ℝ 1 f := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => c (z 0)) :=
      hc.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2))
    have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => d (z 1)) :=
      hd.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2))
    simpa [f] using h0.mul h1
  let P0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have hF_diff : ∀ z : Fin 2 → ℝ, DifferentiableAt ℝ (fun z : Fin 2 → ℝ => c (z 0)) z :=
    fun z => DifferentiableAt.comp z hc_diff.differentiableAt
      (differentiableAt_apply (0 : Fin 2) z)
  have hG_diff : ∀ z : Fin 2 → ℝ, DifferentiableAt ℝ (fun z : Fin 2 → ℝ => d (z 1)) z :=
    fun z => DifferentiableAt.comp z hd_diff.differentiableAt
      (differentiableAt_apply (1 : Fin 2) z)
  have hF_fderiv : ∀ z : Fin 2 → ℝ, fderiv ℝ (fun z : Fin 2 → ℝ => c (z 0)) z =
      (fderiv ℝ c (z 0)).comp P0 := by
    intro z
    have hc_has : HasFDerivAt c (fderiv ℝ c (z 0)) (z 0) :=
      (hc_diff.differentiableAt).hasFDerivAt
    have hP : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) P0 z := P0.hasFDerivAt
    exact (hc_has.comp z hP).fderiv
  have hG_fderiv : ∀ z : Fin 2 → ℝ, fderiv ℝ (fun z : Fin 2 → ℝ => d (z 1)) z =
      (fderiv ℝ d (z 1)).comp P1 := by
    intro z
    have hd_has : HasFDerivAt d (fderiv ℝ d (z 1)) (z 1) :=
      (hd_diff.differentiableAt).hasFDerivAt
    have hP : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) P1 z := P1.hasFDerivAt
    exact (hd_has.comp z hP).fderiv
  have hpart0 : ∀ z : Fin 2 → ℝ, partialDeriv 0 f z = deriv c (z 0) * d (z 1) := by
    intro z
    have hfderiv := fderiv_fun_mul (c := fun z : Fin 2 → ℝ => c (z 0))
      (d := fun z : Fin 2 → ℝ => d (z 1)) (hF_diff z) (hG_diff z)
    simp only [partialDeriv, f, hfderiv, hF_fderiv z, hG_fderiv z,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fderiv_eq_deriv_mul, P0, P1, ContinuousLinearMap.proj_apply]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    ring
  have hpart1 : ∀ z : Fin 2 → ℝ, partialDeriv 1 f z = c (z 0) * deriv d (z 1) := by
    intro z
    have hfderiv := fderiv_fun_mul (c := fun z : Fin 2 → ℝ => c (z 0))
      (d := fun z : Fin 2 → ℝ => d (z 1)) (hF_diff z) (hG_diff z)
    simp only [partialDeriv, f, hfderiv, hF_fderiv z, hG_fderiv z,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fderiv_eq_deriv_mul, P0, P1, ContinuousLinearMap.proj_apply]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
  have hbounds : ∃ C : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ C := by
    refine ⟨max (|Bc| * |Cd|) (|Cc| * |Bd|), fun i z => ?_⟩
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [hpart0 z, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul ((hdc_bound (z 0)).trans (le_abs_self Bc))
        ((hd_bound (z 1)).trans (le_abs_self Cd)) (abs_nonneg _) (abs_nonneg Bc)).trans
        (le_max_left _ _)
    · rw [hpart1 z, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul ((hc_bound (z 0)).trans (le_abs_self Cc))
        ((hdd_bound (z 1)).trans (le_abs_self Bd)) (abs_nonneg _) (abs_nonneg Cc)).trans
        (le_max_right _ _)
  exact ⟨hf_cont, hbounds, hpart0, hpart1⟩

/-- The scalar dampener `z ↦ (1 + z²)⁻¹` is `C¹`. -/
private lemma dampener_contDiff : ContDiff ℝ 1 (fun z : ℝ => (1 + z ^ 2)⁻¹) := by
  have hden : ContDiff ℝ 1 (fun z : ℝ => 1 + z ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact hden.inv (fun z => by positivity)

/-- The derivative of the scalar dampener. -/
private lemma dampener_hasDerivAt (z : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-(2 * z) / (1 + z ^ 2) ^ 2) z := by
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
    have hraw := (hasDerivAt_const (x := z) (c := (1 : ℝ))).add (hasDerivAt_pow 2 z)
    convert hraw using 1
    ring
  exact hden.inv (by positivity)

/-- The scalar dampener is positive and bounded by one. -/
private lemma dampener_abs_le_one (z : ℝ) : |(1 + z ^ 2)⁻¹| ≤ 1 := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hle : 1 ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_le_one_of_one_le₀ hle

/-- The scalar dampener is positive. -/
private lemma dampener_pos (z : ℝ) : 0 < (1 + z ^ 2)⁻¹ := by positivity

/-- The derivative of the scalar dampener is bounded by one. -/
private lemma dampener_deriv_abs_le_one (z : ℝ) :
    |deriv (fun x : ℝ => (1 + x ^ 2)⁻¹) z| ≤ 1 := by
  rw [(dampener_hasDerivAt z).deriv]
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hz2 : 2 * |z| ≤ 1 + z ^ 2 := by
    have h := sq_nonneg (|z| - 1)
    have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith
  have hden_le : 1 + z ^ 2 ≤ (1 + z ^ 2) ^ 2 := by nlinarith [sq_nonneg z, hpos]
  have hcalc : |-(2 * z) / (1 + z ^ 2) ^ 2| = (2 * |z|) / (1 + z ^ 2) ^ 2 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2)]
  rw [hcalc, div_le_one (by positivity)]
  exact hz2.trans hden_le

/-- The product `z * (1 + z²)⁻¹` is bounded by one. -/
private lemma dampener_mul_abs_le_one (z : ℝ) : |z * (1 + z ^ 2)⁻¹| ≤ 1 := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hz_abs : |z| ≤ 1 + z ^ 2 := by
    have h := sq_nonneg (|z| - (1 / 2 : ℝ))
    have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith
  calc
    |z * (1 + z ^ 2)⁻¹| = |z| * |(1 + z ^ 2)⁻¹| := abs_mul _ _
    _ = |z| * (1 + z ^ 2)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hpos)]
    _ = |z| / (1 + z ^ 2) := by rw [div_eq_mul_inv]
    _ ≤ 1 := by
      rw [div_le_one hpos]
      exact hz_abs

/-- Coordinatewise nonpositivity implies vanishing of a zero Malliavin derivative. -/
private lemma inner_zero_derivative_le_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Y : Ω → H}
    (hY : HasMalliavinDerivative ζ P p (0 : Ω → ℝ) Y) (h : H) :
    ∀ᵐ ω ∂P, inner ℝ (Y ω) h ≤ 0 := by
  have hY1 := hasMalliavinDerivative_mono (r := 1) hp hY
  have hYproc : AEStronglyMeasurable[processMeasurableSpace ζ] Y P := hY1.2.1.2
  have hYmem : MemLp Y 1 P := hY1.2.1.1
  let D : Ω → ℝ := fun ω => inner ℝ (Y ω) h
  have hD_mem : MemLp D 1 P := hYmem.inner_const h
  have hD_proc : AEStronglyMeasurable[processMeasurableSpace ζ] D P := hYproc.inner_const
  let D₀ : Ω → ℝ := hD_proc.mk D
  have hD₀_strong : StronglyMeasurable[processMeasurableSpace ζ] D₀ := hD_proc.stronglyMeasurable_mk
  have hD₀_ae : D =ᵐ[P] D₀ := hD_proc.ae_eq_mk
  let A : Set Ω := {ω | 0 < D₀ ω}
  have hA_proc : MeasurableSet[processMeasurableSpace ζ] A := by
    change MeasurableSet[processMeasurableSpace ζ] (D₀ ⁻¹' Set.Ioi 0)
    exact hD₀_strong.measurable measurableSet_Ioi
  have hA_amb : MeasurableSet A := (processMeasurableSpace_le hζm) A hA_proc
  let oneA : Ω → ℝ := A.indicator fun _ => (1 : ℝ)
  have hA_proc_strong : StronglyMeasurable[processMeasurableSpace ζ] oneA :=
    stronglyMeasurable_const.indicator hA_proc
  have hA_amb_strong : StronglyMeasurable oneA :=
    stronglyMeasurable_const.indicator hA_amb
  have h1A_gauss : MemGaussianLp ζ oneA 2 P := by
    refine ⟨?_, hA_proc_strong.aestronglyMeasurable⟩
    apply MemLp.of_bound hA_amb_strong.aestronglyMeasurable 1
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · rw [show oneA ω = 1 from Set.indicator_of_mem hω _]
      simp
    · rw [show oneA ω = 0 from Set.indicator_of_notMem hω _]
      simp
  obtain ⟨T, W, hTW, hTlim⟩ := AdjointTests.approx hζ hζm h1A_gauss
  have hTmeas : TendstoInMeasure P T atTop oneA :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) hTlim
  obtain ⟨φ, -, hφ_ae⟩ := hTmeas.exists_seq_tendsto_ae
  obtain ⟨c, B, -, hc⟩ := GaussianStein.cutoff
  let c0 : ℝ → ℝ := c 0
  have hc0_cont : ContDiff ℝ 1 c0 := (hc 0).1
  have hc0_compact : HasCompactSupport c0 := (hc 0).2.1
  have hc0_deriv_abs : ∀ x, |deriv c0 x| ≤ B := fun x => ((hc 0).2.2.1 x).2
  have hc0_zero : c0 0 = 0 := by
    have := ((hc 0).2.2.2 0 (by norm_num)).1
    simpa [c0] using this
  have hc0_one : c0 1 = 1 := by
    have := ((hc 0).2.2.2 1 (by norm_num)).1
    simpa [c0] using this
  obtain ⟨Cc, hCc⟩ := hc0_compact.exists_bound_of_continuous hc0_cont.continuous
  have hCc_abs : ∀ x, |c0 x| ≤ Cc := fun x => by
    simpa [Real.norm_eq_abs] using hCc x
  have hCc_nonneg : 0 ≤ Cc := (abs_nonneg (c0 0)).trans (hCc_abs 0)
  let d : ℝ → ℝ := fun z => (1 + z ^ 2)⁻¹
  have hd_cont : ContDiff ℝ 1 d := by simpa [d] using dampener_contDiff
  have hd_abs : ∀ z, |d z| ≤ 1 := by simpa [d] using dampener_abs_le_one
  have hd_pos : ∀ z, 0 < d z := by simpa [d] using dampener_pos
  have hd_deriv_abs : ∀ z, |deriv d z| ≤ 1 := by
    intro z
    simpa [d] using dampener_deriv_abs_le_one z
  have hd_mul_abs : ∀ z, |z * d z| ≤ 1 := by
    intro z
    simpa [d] using dampener_mul_abs_le_one z
  obtain ⟨hf_cont, hf_bound, -, -⟩ :=
    smoothFactor_contDiff_bounds (c := c0) (d := d) hc0_cont hd_cont
      (Cc := Cc) (Cd := 1) (Bc := B) (Bd := 1)
      hCc_abs hd_abs hc0_deriv_abs hd_deriv_abs
  let X : ℕ → Fin 2 → Ω → ℝ := fun k => ![T (φ k), ζ h]
  let U : ℕ → Fin 2 → Ω → H := fun k => ![W (φ k), fun _ => h]
  let f : (Fin 2 → ℝ) → ℝ := fun z => c0 (z 0) * d (z 1)
  let β : ℕ → Ω → ℝ := fun k ω => f (fun i => X k i ω)
  let V : ℕ → Ω → H := fun k ω =>
    ∑ i, partialDeriv i f (fun j => X k j ω) • U k i ω
  have hβV (k : ℕ) : IsSmoothCylinderDerivative ζ (β k) (V k) := by
    have hXU (i : Fin 2) : IsSmoothCylinderDerivative ζ (X k i) (U k i) := by
      fin_cases i
      · simpa [X, U] using hTW (φ k)
      · simpa [X, U] using isSmoothCylinderDerivative_coordinate ζ h
    simpa [β, V] using CylinderComposition.compose (ζ := ζ) (n := 2)
      (X := X k) (U := U k) (f := f) hf_cont hf_bound hXU
  have hβ_bound (k : ℕ) (ω : Ω) : |β k ω| ≤ Cc := by
    have hβω : β k ω = c0 (T (φ k) ω) * d (ζ h ω) := by simp [β, f, X]
    rw [hβω, abs_mul]
    calc
      |c0 (T (φ k) ω)| * |d (ζ h ω)| ≤ Cc * 1 :=
        mul_le_mul (hCc_abs _) (hd_abs _) (abs_nonneg _) hCc_nonneg
      _ = Cc := mul_one _
  have hβζ_bound (k : ℕ) (ω : Ω) : |β k ω * ζ h ω| ≤ Cc := by
    have hβω : β k ω = c0 (T (φ k) ω) * d (ζ h ω) := by simp [β, f, X]
    rw [hβω, show c0 (T (φ k) ω) * d (ζ h ω) * ζ h ω =
        c0 (T (φ k) ω) * (ζ h ω * d (ζ h ω)) by ring, abs_mul]
    calc
      |c0 (T (φ k) ω)| * |ζ h ω * d (ζ h ω)| ≤ Cc * 1 :=
        mul_le_mul (hCc_abs _) (hd_mul_abs _) (abs_nonneg _) hCc_nonneg
      _ = Cc := mul_one _
  have htest (k : ℕ) : ∫ ω, β k ω * D ω ∂P = 0 := by
    simpa [D] using integral_smoothCylinder_test_eq_zero hζ hζm hp hY (hβV k)
      (hβ_bound k) (hβζ_bound k)
  have hc0_indicator (ω : Ω) : c0 (oneA ω) = oneA ω := by
    by_cases hω : ω ∈ A
    · have h1 : oneA ω = 1 := Set.indicator_of_mem hω _
      rw [h1, hc0_one]
    · have h0 : oneA ω = 0 := Set.indicator_of_notMem hω _
      rw [h0, hc0_zero]
  let F : Ω → ℝ := fun ω => (d (ζ h ω) * oneA ω) * D ω
  have hconv_ae : ∀ᵐ ω ∂P, Tendsto (fun k => β k ω * D ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hφ_ae] with ω hω
    have hc := (hc0_cont.continuous.tendsto (oneA ω)).comp hω
    rw [hc0_indicator ω] at hc
    have hc' : Tendsto (fun k => c0 (T (φ k) ω)) atTop (𝓝 (oneA ω)) := by
      simpa [Function.comp_def] using hc
    have hβlim : Tendsto (fun k => β k ω) atTop (𝓝 (d (ζ h ω) * oneA ω)) := by
      have hmul := hc'.mul_const (d (ζ h ω))
      have hβ_eq : (fun k => β k ω) = fun k => c0 (T (φ k) ω) * d (ζ h ω) := by
        funext k
        simp [β, f, X]
      rw [hβ_eq]
      simpa [mul_comm] using hmul
    simpa [F] using hβlim.mul_const (D ω)
  have hD_int : Integrable D P := hD_mem.integrable le_rfl
  have hbound_int : Integrable (fun ω => Cc * ‖D ω‖) P :=
    hD_int.norm.const_mul Cc
  have hFk_meas (k : ℕ) : AEStronglyMeasurable (fun ω => β k ω * D ω) P := by
    have hβ_meas : Measurable (β k) :=
      measurable_of_isSmoothCylinderDerivative hζm (hβV k)
    exact hβ_meas.aestronglyMeasurable.mul hD_mem.aestronglyMeasurable
  have hFk_bound (k : ℕ) : ∀ᵐ ω ∂P, ‖β k ω * D ω‖ ≤ Cc * ‖D ω‖ := by
    filter_upwards with ω
    calc
      ‖β k ω * D ω‖ = ‖β k ω‖ * ‖D ω‖ := norm_mul _ _
      _ = |β k ω| * |D ω| := by simp [Real.norm_eq_abs]
      _ ≤ Cc * |D ω| := mul_le_mul_of_nonneg_right (hβ_bound k ω) (abs_nonneg _)
      _ = Cc * ‖D ω‖ := by simp [Real.norm_eq_abs]
  have hdom := tendsto_integral_of_dominated_convergence
    (F := fun k ω => β k ω * D ω) (f := F)
    (fun ω => Cc * ‖D ω‖) hFk_meas hbound_int hFk_bound hconv_ae
  have hFzero_int : ∫ ω, F ω ∂P = 0 := by
    have hconst : (fun k => ∫ ω, β k ω * D ω ∂P) = fun _ => (0 : ℝ) := funext htest
    rw [hconst] at hdom
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  have hF_nonneg : 0 ≤ᵐ[P] F := by
    filter_upwards [hD₀_ae] with ω hω
    by_cases hAω : ω ∈ A
    · have h1 : oneA ω = 1 := Set.indicator_of_mem hAω _
      have hDpos : 0 < D ω := by
        rw [hω]
        exact hAω
      have hdpos : 0 < d (ζ h ω) := hd_pos _
      simp only [F, h1, mul_one]
      exact mul_nonneg hdpos.le hDpos.le
    · have h0 : oneA ω = 0 := Set.indicator_of_notMem hAω _
      simp [F, h0]
  have hgen_meas : AEStronglyMeasurable (fun ω => d (ζ h ω) * oneA ω) P := by
    have hd_meas : Measurable (fun ω => d (ζ h ω)) :=
      hd_cont.continuous.measurable.comp (hζm h)
    exact hd_meas.aestronglyMeasurable.mul hA_amb_strong.aestronglyMeasurable
  have hgen_bound : ∀ᵐ ω ∂P, ‖d (ζ h ω) * oneA ω‖ ≤ 1 := by
    filter_upwards with ω
    by_cases hAω : ω ∈ A
    · have h1 : oneA ω = 1 := Set.indicator_of_mem hAω _
      rw [h1, mul_one, Real.norm_eq_abs]
      exact hd_abs _
    · have h0 : oneA ω = 0 := Set.indicator_of_notMem hAω _
      simp [h0]
  have hF_int : Integrable F P := by
    have h := hD_int.mul_bdd hgen_meas hgen_bound
    simpa [F, mul_comm] using h
  have hFzero : F =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hF_nonneg hF_int).1 hFzero_int
  filter_upwards [hFzero, hD₀_ae] with ω hFω hDω
  by_contra hneg
  have hpos : 0 < D ω := not_le.mp hneg
  have hAω : ω ∈ A := by
    change 0 < D₀ ω
    rw [← hDω]
    exact hpos
  have h1 : oneA ω = 1 := Set.indicator_of_mem hAω _
  have hne : F ω ≠ 0 := by
    have hdpos : 0 < d (ζ h ω) := hd_pos _
    simp only [F, h1, mul_one]
    exact ne_of_gt (mul_pos hdpos hpos)
  exact hne hFω

/-- A zero Malliavin derivative of the zero variable vanishes almost surely. -/
private theorem hasMalliavinDerivative_ae_eq_of_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Y : Ω → H}
    (hY : HasMalliavinDerivative ζ P p (0 : Ω → ℝ) Y) : Y =ᵐ[P] 0 := by
  have hinner_eq (h : H) : ∀ᵐ ω ∂P, inner ℝ (Y ω) h = 0 := by
    have hle := inner_zero_derivative_le_zero hζ hζm hp hY h
    have hge := inner_zero_derivative_le_zero hζ hζm hp hY (-h)
    filter_upwards [hle, hge] with ω h1 h2
    rw [inner_neg_right] at h2
    linarith
  let u : ℕ → H := TopologicalSpace.denseSeq H
  have hu_dense : DenseRange u := TopologicalSpace.denseRange_denseSeq H
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, inner ℝ (Y ω) (u n) = 0 := by
    rw [ae_all_iff]
    exact fun n => hinner_eq (u n)
  filter_upwards [hall] with ω hω
  have hcont : Continuous (fun h : H => inner ℝ (Y ω) h) :=
    continuous_const.inner continuous_id
  have hzero : (fun h : H => inner ℝ (Y ω) h) = 0 := by
    apply Continuous.ext_on hu_dense hcont continuous_const
    intro h hh
    rcases hh with ⟨n, rfl⟩
    exact hω n
  have hself : inner ℝ (Y ω) (Y ω) = 0 := by
    simpa using congrFun hzero (Y ω)
  exact inner_self_eq_zero.mp hself

/-- [kallenberg2021], Lemma 21.4: the smooth-cylinder graph is closable in `L^p`, so its graph
closure is functional; the resulting derivative relation is closed and linear. -/
theorem hasMalliavinDerivative_ae_eq {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    (∀ ξ U V, HasMalliavinDerivative ζ P p ξ U → HasMalliavinDerivative ζ P p ξ V → U =ᵐ[P] V) ∧
      IsClosedLinearMalliavinRelation ζ P p (HasMalliavinDerivative ζ P p) := by
  constructor
  · intro ξ U V hU hV
    have hdiff := (ClosedChain.linear hζ hζm hp hp_top).2 1 (-1) ξ ξ U V hU hV
    have hdiff' : HasMalliavinDerivative ζ P p (0 : Ω → ℝ) (fun ω => U ω - V ω) :=
      hasMalliavinDerivative_congr hdiff
        (by filter_upwards with ω; simp)
        (by filter_upwards with ω; simp [sub_eq_add_neg])
    have hzero := hasMalliavinDerivative_ae_eq_of_zero hζ hζm hp hdiff'
    filter_upwards [hzero] with ω hω
    exact sub_eq_zero.mp hω
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ξ U h
      exact ⟨h.1, h.2.1⟩
    · exact (ClosedChain.linear hζ hζm hp hp_top).1
    · intro a b ξ η U V hξ hη
      exact (ClosedChain.linear hζ hζm hp hp_top).2 a b ξ η U V hξ hη
    · intro ξs Us ξ U hseq hξlim hUlim
      exact SmoothCore.closed hζm hp hp_top ξs Us ξ U hseq hξlim hUlim

end

end Kallenberg.Internal.MalliavinCalculus
