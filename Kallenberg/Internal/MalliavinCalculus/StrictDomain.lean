/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.IndicatorDomain
public import Kallenberg.Internal.MalliavinCalculus.CoordinateGraph
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
import Kallenberg.Internal.Exchangeability.RotationSignTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance

/-! # Auxiliary results: An independent nondifferentiable coefficient

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma gaussianReal_Iio_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal (0 : ℝ) v (Set.Iio (0 : ℝ)) ≠ 0 := by
  intro h0
  have h1 : volume (Set.Iio (0 : ℝ)) = 0 := gaussianReal_absolutelyContinuous' (0 : ℝ) hv h0
  rw [Real.volume_Iio] at h1
  exact ENNReal.top_ne_zero h1

private lemma smoothTransition_deriv_eq_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  exact (hasDerivAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq hev |>.deriv

private lemma smoothTransition_deriv_eq_zero_of_gt_one {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  exact (hasDerivAt_const (c := (1 : ℝ)) (x := x)).congr_of_eventuallyEq hev |>.deriv

private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M, hM_nonneg, fun x ↦ ?_⟩
  by_cases hx0 : x < 0
  · rw [smoothTransition_deriv_eq_zero_of_neg hx0]
    simpa using hM_nonneg
  · by_cases hx1 : 1 < x
    · rw [smoothTransition_deriv_eq_zero_of_gt_one hx1]
      simpa using hM_nonneg
    · exact hM x ⟨le_of_not_gt hx0, le_of_not_gt hx1⟩

private lemma contDiff_mul_smoothTransition (n : ℕ) :
    ContDiff ℝ 1 (fun z : Fin 1 → ℝ ↦ Real.smoothTransition ((n : ℝ) * z 0)) := by
  have hlin : ContDiff ℝ 1 (fun z : Fin 1 → ℝ ↦ (n : ℝ) * z 0) :=
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  exact (Real.smoothTransition.contDiff (n := 1)).comp hlin

private lemma partialDeriv_mul_smoothTransition (n : ℕ) (i : Fin 1) (z : Fin 1 → ℝ) :
    partialDeriv i (fun z : Fin 1 → ℝ ↦ Real.smoothTransition ((n : ℝ) * z 0)) z =
      (n : ℝ) * deriv Real.smoothTransition ((n : ℝ) * z 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [partialDeriv]
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) z)
  have hlin : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * y) (n : ℝ) (z 0) := by
    simpa using (hasDerivAt_id (z 0)).const_mul (n : ℝ)
  have hsmooth_diff : DifferentiableAt ℝ Real.smoothTransition ((n : ℝ) * z 0) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable_one _
  have hsmooth : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((n : ℝ) * z 0)) ((n : ℝ) * z 0) :=
    hsmooth_diff.hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition ((n : ℝ) * y))
      (deriv Real.smoothTransition ((n : ℝ) * z 0) * (n : ℝ)) (z 0) :=
    hsmooth.comp (z 0) hlin
  have hF : HasFDerivAt (fun z : Fin 1 → ℝ ↦ Real.smoothTransition ((n : ℝ) * z 0))
      ((deriv Real.smoothTransition ((n : ℝ) * z 0) * (n : ℝ)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) z := by
    exact HasDerivAt.comp_hasFDerivAt z hcomp hproj
  rw [hF.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, ite_true, mul_one,
    smul_eq_mul]
  ring

/-- [kallenberg2021], Corollary 21.16, strictness of the inclusion: two disjoint sets of positive
finite measure provide independent nondegenerate Gaussian directions. They yield a divergence-domain
element outside the jointly square-integrable Sobolev domain. Strictness is not asserted in
dimension zero or one. -/
theorem exists_hasDivergence_not_memMalliavinSobolevProcess_of_disjoint
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {A B : Set T}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hA0 : 0 < μ A) (hB0 : 0 < μ B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    ∃ (X : T → Ω → ℝ) (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
        ¬ ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  classical
  let a : Lp ℝ 2 μ := indicatorConstLp 2 hA hAfin (1 : ℝ)
  let b : Lp ℝ 2 μ := indicatorConstLp 2 hB hBfin (1 : ℝ)
  have hba : inner ℝ b a = 0 := by
    have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hB hA hBfin hAfin
    change inner ℝ b a = 0
    rw [h]
    have hinter : B ∩ A = ∅ := Set.disjoint_iff_inter_eq_empty.mp hAB.symm
    simp [hinter]
  have hb_norm_pos : 0 < ‖b‖ := by
    change 0 < ‖indicatorConstLp 2 hB hBfin (1 : ℝ)‖
    rw [norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num)]
    have hreal_pos : 0 < μ.real B := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hB0.ne' hBfin
    have hpow_pos : 0 < μ.real B ^ (1 / (2 : ℝ≥0∞).toReal) :=
      Real.rpow_pos_of_pos hreal_pos _
    simpa using hpow_pos
  have hb_ne : b ≠ 0 := norm_pos_iff.mp hb_norm_pos
  have hb_var_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hb_norm_pos
  have hv : (‖b‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hb_var_pos).ne'
  have hGb : HasGaussianLaw (ζ b) P := hζ.isGaussianProcess.hasGaussianLaw_eval b
  have hbmap : P.map (ζ b) = gaussianReal (0 : ℝ) (‖b‖ ^ 2).toNNReal := by
    rw [hGb.map_eq_gaussianReal, hζ.integral_eval, ← covariance_self hGb.aemeasurable,
      hζ.covariance_eval, real_inner_self_eq_norm_sq]
  let S : Set Ω := (ζ b) ⁻¹' Set.Ioi (0 : ℝ)
  have hS_proc : MeasurableSet[processMeasurableSpace ζ] S := by
    have hb_proc : Measurable[processMeasurableSpace ζ] (ζ b) :=
      Measurable.of_comap_le
        (le_iSup (fun h : Lp ℝ 2 μ ↦ MeasurableSpace.comap (ζ h) inferInstance) b)
    exact measurableSet_Ioi.preimage hb_proc
  have hS_amb : MeasurableSet S := (processMeasurableSpace_le hζm) S hS_proc
  have hPS_eq : P S = gaussianReal (0 : ℝ) (‖b‖ ^ 2).toNNReal (Set.Ioi (0 : ℝ)) := by
    rw [← hbmap, Measure.map_apply (hζm b) measurableSet_Ioi]
  have hPS_ne0 : P S ≠ 0 := by
    rw [hPS_eq]
    exact Kallenberg.Internal.Exchangeability.gaussianReal_setOf_pos_ne_zero hv
  have hPT_pos : 0 < P ((ζ b) ⁻¹' Set.Iio (0 : ℝ)) := by
    have hPT_eq : P ((ζ b) ⁻¹' Set.Iio (0 : ℝ)) =
        gaussianReal (0 : ℝ) (‖b‖ ^ 2).toNNReal (Set.Iio (0 : ℝ)) := by
      rw [← hbmap, Measure.map_apply (hζm b) measurableSet_Iio]
    rw [hPT_eq]
    exact pos_iff_ne_zero.mpr (gaussianReal_Iio_ne_zero hv)
  have hPS_ne_one : P S ≠ 1 := by
    intro h1
    have hSc0 : P Sᶜ = 0 := (prob_compl_eq_zero_iff hS_amb).mpr h1
    have hT_sub : (ζ b) ⁻¹' Set.Iio (0 : ℝ) ⊆ Sᶜ := by
      intro ω hω hmem
      have hmem' : 0 < ζ b ω := hmem
      have hlt : ζ b ω < 0 := hω
      exact lt_asymm hlt hmem'
    have hle : P ((ζ b) ⁻¹' Set.Iio (0 : ℝ)) ≤ P Sᶜ := measure_mono hT_sub
    rw [hSc0] at hle
    exact hPT_pos.ne' (le_antisymm hle zero_le)
  let F : Ω → ℝ := S.indicator (1 : Ω → ℝ)
  let Fn : ℕ → Ω → ℝ := fun n ω ↦ Real.smoothTransition ((n : ℝ) * ζ b ω)
  have hFn_nonneg (n : ℕ) (ω : Ω) : 0 ≤ Fn n ω := Real.smoothTransition.nonneg _
  have hFn_le_one (n : ℕ) (ω : Ω) : Fn n ω ≤ 1 := Real.smoothTransition.le_one _
  have hFn_norm_le_one (n : ℕ) (ω : Ω) : ‖Fn n ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hFn_nonneg n ω)]
    exact hFn_le_one n ω
  have hF_nonneg (ω : Ω) : 0 ≤ F ω := by
    by_cases h : ω ∈ S <;> simp [F, h]
  have hF_le_one (ω : Ω) : F ω ≤ 1 := by
    by_cases h : ω ∈ S <;> simp [F, h]
  have hF_norm_le_one (ω : Ω) : ‖F ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hF_nonneg ω)]
    exact hF_le_one ω
  have hFn_tendsto (ω : Ω) : Tendsto (fun n ↦ Fn n ω) atTop (𝓝 (F ω)) := by
    by_cases hpos : 0 < ζ b ω
    · have hFω : F ω = 1 := by simp [F, S, hpos]
      rw [hFω]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ζ b ω)
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop N] with n hn
      have hge : 1 ≤ (n : ℝ) * ζ b ω := by
        have hNlt : (1 : ℝ) < (N : ℝ) * ζ b ω := by
          have := mul_lt_mul_of_pos_right hN hpos
          rwa [div_mul_cancel₀ (1 : ℝ) hpos.ne'] at this
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        exact hNlt.le.trans (mul_le_mul_of_nonneg_right hNn hpos.le)
      exact (Real.smoothTransition.one_of_one_le hge).symm
    · have hle : ζ b ω ≤ 0 := le_of_not_gt hpos
      have hFω : F ω = 0 := by simp [F, S, hpos]
      rw [hFω]
      have hFn0 : ∀ n, Fn n ω = 0 := fun n ↦
        Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle)
      simp [hFn0]
  have hFn_meas (n : ℕ) : Measurable (Fn n) :=
    Real.smoothTransition.continuous.measurable.comp ((hζm b).const_mul (n : ℝ))
  have hYlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Fn n ω • a - F ω • a) 2 P) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ Fn n ω • a) P :=
      (hFn_meas n).aestronglyMeasurable.smul_const a
    have hb : MemLp (fun _ : Ω ↦ ‖a‖) 2 P := memLp_const ‖a‖
    have hle (n : ℕ) : ∀ᵐ ω ∂P, ‖Fn n ω • a‖ ≤ (fun _ : Ω ↦ ‖a‖) ω := by
      filter_upwards with ω
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg a) (hFn_norm_le_one n ω)
    have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Fn n ω • a) atTop (𝓝 (F ω • a)) :=
      Eventually.of_forall fun ω ↦ (hFn_tendsto ω).smul_const a
    have h0 := GraphLimits.dominated (P := P) (p := 2) (by norm_num) (by norm_num)
      (X := fun n ω ↦ Fn n ω • a) (x := fun ω ↦ F ω • a) (B := fun _ : Ω ↦ ‖a‖)
      hmeas hb hle hpoint
    simpa only [Pi.sub_def] using h0
  have hGa : HasGaussianLaw (ζ a) P := hζ.isGaussianProcess.hasGaussianLaw_eval a
  have hζa_mem : MemLp (ζ a) 2 P := hGa.memLp_two
  have hζa_norm_mem : MemLp (fun ω ↦ ‖ζ a ω‖) 2 P := hζa_mem.norm
  have hγlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Fn n ω * ζ a ω - F ω * ζ a ω) 2 P) atTop
      (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ Fn n ω * ζ a ω) P :=
      (hFn_meas n).aestronglyMeasurable.mul (hζm a).aestronglyMeasurable
    have hle (n : ℕ) : ∀ᵐ ω ∂P, ‖Fn n ω * ζ a ω‖ ≤ (fun ω ↦ ‖ζ a ω‖) ω := by
      filter_upwards with ω
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hFn_norm_le_one n ω)
    have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Fn n ω * ζ a ω) atTop (𝓝 (F ω * ζ a ω)) :=
      Eventually.of_forall fun ω ↦ (hFn_tendsto ω).mul_const (ζ a ω)
    have h0 := GraphLimits.dominated (P := P) (p := 2) (by norm_num) (by norm_num)
      (X := fun n ω ↦ Fn n ω * ζ a ω) (x := fun ω ↦ F ω * ζ a ω) (B := fun ω ↦ ‖ζ a ω‖)
      hmeas hζa_norm_mem hle hpoint
    simpa only [Pi.sub_def] using h0
  obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_smoothTransition_deriv_bound
  have hSmooth (n : ℕ) : IsSmoothCylinderDerivative ζ (Fn n)
      (fun ω ↦ ((n : ℝ) * deriv Real.smoothTransition ((n : ℝ) * ζ b ω)) • b) := by
    refine ⟨1, fun _ ↦ b, fun z : Fin 1 → ℝ ↦ Real.smoothTransition ((n : ℝ) * z 0),
      contDiff_mul_smoothTransition n, ⟨(n : ℝ) * M, ?_⟩, ?_, ?_⟩
    · intro i z
      rw [partialDeriv_mul_smoothTransition]
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hM_bound ((n : ℝ) * z 0)) (Nat.cast_nonneg n)
    · funext ω
      simp [Fn]
    · funext ω
      rw [Fin.sum_univ_one]
      rw [partialDeriv_mul_smoothTransition n 0 (fun _ : Fin 1 ↦ ζ b ω)]
  have hda (n : ℕ) (ω : Ω) :
      inner ℝ (((n : ℝ) * deriv Real.smoothTransition ((n : ℝ) * ζ b ω)) • b) a = 0 := by
    rw [real_inner_smul_left, hba, mul_zero]
  have hdiv (n : ℕ) : HasDivergence ζ P (fun ω ↦ Fn n ω • a) (fun ω ↦ Fn n ω * ζ a ω) := by
    convert SmoothDivergence.single hζ hζm (hSmooth n) a using 1
    funext ω
    rw [hda n ω]
    simp
  have hF_proc : AEStronglyMeasurable[processMeasurableSpace ζ] F P :=
    (measurable_const.indicator hS_proc).aestronglyMeasurable
  have hF_amb : AEStronglyMeasurable F P :=
    (measurable_const.indicator hS_amb).aestronglyMeasurable
  have hF_mem : MemGaussianLp ζ F 2 P := by
    refine ⟨?_, hF_proc⟩
    refine (memLp_const (1 : ℝ)).of_le hF_amb ?_
    filter_upwards with ω
    simpa using hF_norm_le_one ω
  let X : T → Ω → ℝ := fun t ω ↦ a t * F ω
  let Y : Ω → Lp ℝ 2 μ := fun ω ↦ F ω • a
  let γ : Ω → ℝ := fun ω ↦ F ω * ζ a ω
  have hY_mem : MemGaussianLp ζ Y 2 P := by
    refine ⟨?_, hF_proc.smul_const a⟩
    have hY_amb : AEStronglyMeasurable Y P := hF_amb.smul_const a
    refine (memLp_const ‖a‖).of_le hY_amb ?_
    filter_upwards with ω
    rw [norm_smul]
    simpa using mul_le_of_le_one_left (norm_nonneg a) (hF_norm_le_one ω)
  have hζa_proc : AEStronglyMeasurable[processMeasurableSpace ζ] (ζ a) P :=
    (Measurable.of_comap_le
      (le_iSup (fun h : Lp ℝ 2 μ ↦ MeasurableSpace.comap (ζ h) inferInstance) a)).aestronglyMeasurable
  have hγ_mem : MemGaussianLp ζ γ 2 P := by
    refine ⟨?_, hF_proc.mul hζa_proc⟩
    have hγ_amb : AEStronglyMeasurable γ P :=
      hF_amb.mul (hζm a).aestronglyMeasurable
    refine hζa_mem.of_le hγ_amb ?_
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hF_norm_le_one ω)
  have hDiv : HasDivergence ζ P Y γ := by
    refine AdjointTests.ofSmooth hζ hζm hY_mem hγ_mem ?_
    intro ξ U hU
    have hUder : HasMalliavinDerivative ζ P 2 ξ U :=
      hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) hU
    have hUmem : MemLp U 2 P := hUder.2.1.1
    have hξmem : MemLp ξ 2 P := hUder.1.1
    have hleft : Tendsto (fun n ↦ ∫ ω, inner ℝ (U ω) ((fun ω ↦ Fn n ω • a) ω) ∂P) atTop
        (𝓝 (∫ ω, inner ℝ (U ω) (Y ω) ∂P)) := by
      have h := AdjointTests.pairLimit (E := Lp ℝ 2 μ) (P := P)
        (X := fun n ω ↦ Fn n ω • a) (x := Y) (Y := U)
        (fun n ↦ (hdiv n).1.1) hY_mem.1 hUmem hYlim
      simpa only [real_inner_comm] using h
    have hright : Tendsto (fun n ↦ ∫ ω, ξ ω * ((fun ω ↦ Fn n ω * ζ a ω) ω) ∂P) atTop
        (𝓝 (∫ ω, ξ ω * γ ω ∂P)) := by
      have h := AdjointTests.pairLimit (E := ℝ) (P := P)
        (X := fun n ω ↦ Fn n ω * ζ a ω) (x := γ) (Y := ξ)
        (fun n ↦ (hdiv n).2.1.1) hγ_mem.1 hξmem hγlim
      simpa only [Real.inner_apply, mul_comm] using h
    have hseq : (fun n ↦ ∫ ω, inner ℝ (U ω) ((fun ω ↦ Fn n ω • a) ω) ∂P) =
        (fun n ↦ ∫ ω, ξ ω * ((fun ω ↦ Fn n ω * ζ a ω) ω) ∂P) :=
      funext fun n ↦ (hdiv n).2.2 ξ U hUder
    rw [hseq] at hleft
    exact tendsto_nhds_unique hleft hright
  refine ⟨X, Y, γ, CoordinateGraph.rank a hF_mem, hDiv, ?_⟩
  rintro ⟨W, hW⟩
  obtain ⟨-, -, -, hsec⟩ := hW
  have hmem1 : ∀ᵐ s ∂μ, s ∈ A → a s = 1 :=
    indicatorConstLp_coeFn_mem (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hAfin) (c := (1 : ℝ))
  have hex : ∃ s ∈ A, HasMalliavinDerivativeProcess ζ P (X s) (fun t ↦ W t s) ∧ a s = 1 := by
    by_contra hno
    push Not at hno
    have hnull : ∀ᵐ s ∂μ, s ∉ A := by
      filter_upwards [hsec, hmem1] with s hs hsa hmem
      exact hno s hmem hs (hsa hmem)
    have hA0' : μ A = 0 := measure_eq_zero_iff_ae_notMem.mpr hnull
    exact hA0.ne' hA0'
  obtain ⟨s, _, hsder, has1⟩ := hex
  have hXs : X s = F := by
    funext ω
    simp only [X, has1, one_mul]
  have hFder : HasMalliavinDerivativeProcess ζ P F (fun t ↦ W t s) := by
    rw [← hXs]
    exact hsder
  obtain ⟨V, hV, -⟩ := hFder
  have hexV : ∃ U : Ω → Lp ℝ 2 μ, HasMalliavinDerivative ζ P 2 (S.indicator 1) U :=
    ⟨V, by simpa [F] using hV⟩
  have hprob := (hasMalliavinDerivative_indicator_iff_measure_eq_zero_or_one hζ hζm hS_proc).1 hexV
  rcases hprob with h0 | h1
  · exact hPS_ne0 h0
  · exact hPS_ne_one h1

end
end Kallenberg.Internal.MalliavinCalculus
