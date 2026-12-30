/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Auxiliary results: Itô estimates for a deterministic clock

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

local instance itoEstimateSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- For a nonnegative real function, the `ofReal` of its Bochner integral is bounded by the Lebesgue
integral of `ofReal`, including in the nonintegrable branch. -/
private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hfi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)]
  · rw [integral_undef hfi, ENNReal.ofReal_zero]
    exact zero_le

/-- For a monotone continuous path `q`, the finite-variation integral of `V * V` against `q` is
bounded by the increasing integral of `‖V‖ₑ ^ 2` against `pathMeasure q`. -/
private lemma ofReal_finiteVariationIntegral_le_increasingIntegral {Ω : Type*} {q : ℝ≥0 → ℝ}
    (hc : Continuous q) (hm : Monotone q) (V : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (fun t _ ↦ q t) r ω) ≤
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (fun t _ ↦ q t) r ω := by
  have hqspec := (Kallenberg.Internal.StochasticCalculus.pathIntegral_spec
    (Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hm) hc.isRightContinuous).2.2.2 hm
  have hpath : finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (fun t _ ↦ q t) r ω =
      ∫ s in Set.Ioc 0 r, V s ω * V s ω ∂pathMeasure q := by
    unfold finiteVariationIntegral
    exact hqspec.2 (fun s : ℝ≥0 ↦ V s ω * V s ω) r
  rw [hpath]
  have hle := ofReal_integral_le_lintegral_ofReal
    (μ := (pathMeasure q).restrict (Set.Ioc 0 r)) (f := fun s : ℝ≥0 ↦ V s ω * V s ω)
    (fun s ↦ mul_self_nonneg (V s ω))
  refine hle.trans_eq ?_
  unfold increasingIntegral
  refine setLIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ ?_)
  calc ENNReal.ofReal (V s ω * V s ω)
      = ‖V s ω * V s ω‖ₑ := (Real.enorm_eq_ofReal (mul_self_nonneg _)).symm
    _ = ‖V s ω‖ₑ * ‖V s ω‖ₑ := enorm_mul _ _
    _ = ‖V s ω‖ₑ ^ 2 := (pow_two _).symm

/-- The Itô isometry for an integrand in `L(B)` when `[B]` is a deterministic clock `q` bounded by
Lebesgue measure: the `L²` norm of the integral at any time `r` is bounded by the `L²` norm of the
integrand for Lebesgue measure on `[0, ∞)` times `P`. -/
private lemma eLpNorm_integral_le_eLpNorm_prod {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] (hf : F.IsCompleteFor P)
    {B U I : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ} (hc : Continuous q) (hm : Monotone q)
    (hle : pathMeasure q ≤ lebesgueNNReal) (hq : IsCovariation F P B B (fun t _ ↦ q t))
    (hU : IsMartingaleIntegrand F P B U) (hI : IsStochasticIntegral F P B U I) (r : ℝ≥0) :
    eLpNorm (I r) 2 P ≤ eLpNorm (Function.uncurry U) 2 (lebesgueNNReal.prod P) := by
  let Q : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ U t ω * U t ω) (fun t _ ↦ q t)
  have hQcov : IsCovariation F P I I Q :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral hf hI hI hq
  have hsq := (Kallenberg.Internal.StochasticCalculus.lintegral_sq_le_of_covariation hf
    hI.isContinuousLocalMartingale hI.zero hQcov).1 r
  have hstep1 : ∫⁻ ω, ENNReal.ofReal (Q r ω) ∂P ≤
      ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) (fun t _ ↦ q t) r ω ∂P := by
    refine lintegral_mono (fun ω ↦ ?_)
    exact ofReal_finiteVariationIntegral_le_increasingIntegral hc hm U r ω
  have hstep2 : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) (fun t _ ↦ q t) r ω ∂P ≤
      ∫⁻ ω, ∫⁻ s, ‖U s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P := by
    refine lintegral_mono (fun ω ↦ ?_)
    unfold increasingIntegral
    calc ∫⁻ s in Set.Ioc 0 r, ‖U s ω‖ₑ ^ 2 ∂pathMeasure q
        ≤ ∫⁻ s in Set.Ioc 0 r, ‖U s ω‖ₑ ^ 2 ∂lebesgueNNReal :=
          lintegral_mono' (Measure.restrict_mono_measure hle (Set.Ioc 0 r)) le_rfl
      _ ≤ ∫⁻ s, ‖U s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
          simpa only [Measure.restrict_univ] using
            lintegral_mono_set (μ := lebesgueNNReal) (s := Set.Ioc 0 r) (t := Set.univ)
              (f := fun s : ℝ≥0 ↦ ‖U s ω‖ₑ ^ 2) (Set.subset_univ _)
  have hUmeas : Measurable (Function.uncurry U) :=
    IsStronglyProgressive.measurable_uncurry hU.isStronglyProgressive
  have hUprod_meas : AEMeasurable (fun z : ℝ≥0 × Ω ↦ ‖U z.1 z.2‖ₑ ^ 2)
      (lebesgueNNReal.prod P) :=
    (hUmeas.enorm.pow_const 2).aemeasurable
  have hTonelli : ∫⁻ ω, ∫⁻ s, ‖U s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P =
      ∫⁻ z : ℝ≥0 × Ω, ‖U z.1 z.2‖ₑ ^ 2 ∂(lebesgueNNReal.prod P) := by
    symm
    exact lintegral_prod_symm (fun z : ℝ≥0 × Ω ↦ ‖U z.1 z.2‖ₑ ^ 2) hUprod_meas
  have hUprod_eq : ∫⁻ z : ℝ≥0 × Ω, ‖U z.1 z.2‖ₑ ^ 2 ∂(lebesgueNNReal.prod P) =
      eLpNorm (Function.uncurry U) 2 (lebesgueNNReal.prod P) ^ (2 : ℝ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := lebesgueNNReal.prod P)
      (f := Function.uncurry U) (p := (2 : ℝ≥0)) (by norm_num) hUmeas.aestronglyMeasurable
    simpa [Function.uncurry, ENNReal.rpow_natCast] using h.symm
  have hI_eq : ∫⁻ ω, ENNReal.ofReal (I r ω ^ 2) ∂P =
      eLpNorm (I r) 2 P ^ (2 : ℝ) := by
    have hImeas : AEStronglyMeasurable (I r) P :=
      (hI.isContinuousLocalMartingale.stronglyAdapted.stronglyMeasurable (i := r)).aestronglyMeasurable
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := I r) (p := (2 : ℝ≥0))
      (by norm_num) hImeas
    have hof : ∀ ω, ‖I r ω‖ₑ ^ 2 = ENNReal.ofReal (I r ω ^ 2) := fun ω ↦ by
      rw [← enorm_pow, Real.enorm_eq_ofReal (sq_nonneg _)]
    simp_rw [← hof]
    simpa [ENNReal.rpow_natCast] using h.symm
  have hchain : ∫⁻ ω, ENNReal.ofReal (I r ω ^ 2) ∂P ≤
      ∫⁻ z : ℝ≥0 × Ω, ‖U z.1 z.2‖ₑ ^ 2 ∂(lebesgueNNReal.prod P) :=
    hsq.trans (hstep1.trans (hstep2.trans (le_of_eq hTonelli)))
  have hsq_le : eLpNorm (I r) 2 P ^ (2 : ℝ) ≤
      eLpNorm (Function.uncurry U) 2 (lebesgueNNReal.prod P) ^ (2 : ℝ) := by
    rw [← hI_eq, ← hUprod_eq]
    exact hchain
  have hsq_le' : eLpNorm (I r) 2 P ^ (2 : ℕ) ≤
      eLpNorm (Function.uncurry U) 2 (lebesgueNNReal.prod P) ^ (2 : ℕ) := by
    simpa [ENNReal.rpow_natCast] using hsq_le
  have hroot := ENNReal.rpow_le_rpow hsq_le' (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have hpow (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹ = x :=
    ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0) x
  simpa [hpow] using hroot

/-- For an adapted square-integrable process `X` and a continuous local martingale `B` whose
covariation is a deterministic clock `q` bounded by Lebesgue measure, there is a stochastic integral
`J = X · B` with an `L²` terminal variable `γ`, converging almost surely and in `L²`, and satisfying
the Itô isometry bounds for `J` and for its difference with the integral of any step process. -/
theorem ItoEstimate.integrate {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] (hf : F.IsCompleteFor P) {B X : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ}
    (hc : Continuous q) (hm : Monotone q) (hle : pathMeasure q ≤ lebesgueNNReal)
    (hb : IsContinuousLocalMartingale F P B) (hq : IsCovariation F P B B (fun t _ ↦ q t))
    (hp : IsStronglyProgressive F X) (hx : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) :
    ∃ (J : ℝ≥0 → Ω → ℝ) (γ : Ω → ℝ), IsStochasticIntegral F P B X J ∧ MemLp γ 2 P ∧
      (∀ᵐ w ∂P, Tendsto (fun t ↦ J t w) atTop (𝓝 (γ w))) ∧
      Tendsto (fun t ↦ eLpNorm (J t - γ) 2 P) atTop (𝓝 0) ∧
      (∀ r, eLpNorm (J r) 2 P ≤ eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P)) ∧
      ∀ (S : StepProcess F) r,
        eLpNorm (S.integral B r - J r) 2 P ≤
          eLpNorm (Function.uncurry (S.toProcess - X)) 2 (lebesgueNNReal.prod P) := by
  have hXmeas : Measurable (Function.uncurry X) :=
    IsStronglyProgressive.measurable_uncurry hp
  let E : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s : ℝ≥0, ‖X s ω‖ₑ ^ 2 ∂lebesgueNNReal
  have hE_meas : AEMeasurable E P := by
    have hprod_meas : Measurable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ₑ ^ 2) :=
      hXmeas.enorm.pow_const 2
    simpa [E, Function.uncurry] using
      (hprod_meas.aemeasurable.lintegral_prod_left' (μ := lebesgueNNReal) (ν := P))
  have hE_eq : ∫⁻ ω, E ω ∂P =
      ∫⁻ z : ℝ≥0 × Ω, ‖X z.1 z.2‖ₑ ^ 2 ∂(lebesgueNNReal.prod P) := by
    have hprod_meas : Measurable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ₑ ^ 2) :=
      hXmeas.enorm.pow_const 2
    simpa [E, Function.uncurry] using
      (lintegral_prod_symm (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ₑ ^ 2)
        hprod_meas.aemeasurable).symm
  have hE_eq' : ∫⁻ z : ℝ≥0 × Ω, ‖X z.1 z.2‖ₑ ^ 2 ∂(lebesgueNNReal.prod P) =
      eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) ^ (2 : ℝ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := lebesgueNNReal.prod P)
      (f := Function.uncurry X) (p := (2 : ℝ≥0)) (by norm_num) hx.aestronglyMeasurable
    simpa [Function.uncurry, ENNReal.rpow_natCast] using h.symm
  have hE_lt_top : ∫⁻ ω, E ω ∂P < ∞ := by
    rw [hE_eq, hE_eq']
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.ne
  have hE_ae : ∀ᵐ ω ∂P, E ω < ∞ := ae_lt_top' hE_meas hE_lt_top.ne
  have hX_fin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral (fun s ω ↦ ‖X s ω‖ₑ ^ 2) (fun t _ ↦ q t) t ω < ∞ := by
    filter_upwards [hE_ae] with ω hω t
    unfold increasingIntegral
    calc ∫⁻ s in Set.Ioc 0 t, ‖X s ω‖ₑ ^ 2 ∂pathMeasure q
        ≤ ∫⁻ s in Set.Ioc 0 t, ‖X s ω‖ₑ ^ 2 ∂lebesgueNNReal :=
          lintegral_mono' (Measure.restrict_mono_measure hle (Set.Ioc 0 t)) le_rfl
      _ ≤ ∫⁻ s, ‖X s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
          simpa only [Measure.restrict_univ] using
            lintegral_mono_set (μ := lebesgueNNReal) (s := Set.Ioc 0 t) (t := Set.univ)
              (f := fun s : ℝ≥0 ↦ ‖X s ω‖ₑ ^ 2) (Set.subset_univ _)
      _ = E ω := rfl
      _ < ∞ := hω
  have hXint : IsMartingaleIntegrand F P B X :=
    ((Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_iff_and_stepProcess hf hb hq).1 X).2
      ⟨hp, hX_fin⟩
  obtain ⟨J, hJ, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral hf hb hXint
  let QJ : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun t ω ↦ X t ω * X t ω) (fun t _ ↦ q t)
  have hJJ : IsCovariation F P J J QJ :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral hf hJ hJ hq
  have hQJ_le : ∀ ω, terminalValue QJ ω ≤ E ω := by
    intro ω
    refine iSup_le fun r ↦ ?_
    calc ENNReal.ofReal (QJ r ω)
        ≤ increasingIntegral (fun s ω ↦ ‖X s ω‖ₑ ^ 2) (fun t _ ↦ q t) r ω :=
          ofReal_finiteVariationIntegral_le_increasingIntegral hc hm X r ω
      _ = ∫⁻ s in Set.Ioc 0 r, ‖X s ω‖ₑ ^ 2 ∂pathMeasure q := rfl
      _ ≤ ∫⁻ s in Set.Ioc 0 r, ‖X s ω‖ₑ ^ 2 ∂lebesgueNNReal :=
          lintegral_mono' (Measure.restrict_mono_measure hle (Set.Ioc 0 r)) le_rfl
      _ ≤ ∫⁻ s, ‖X s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
          simpa only [Measure.restrict_univ] using
            lintegral_mono_set (μ := lebesgueNNReal) (s := Set.Ioc 0 r) (t := Set.univ)
              (f := fun s : ℝ≥0 ↦ ‖X s ω‖ₑ ^ 2) (Set.subset_univ _)
      _ = E ω := rfl
  have hQJ_int : ∫⁻ ω, terminalValue QJ ω ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono hQJ_le) hE_lt_top
  have hJM : IsL2BoundedContinuousMartingale F P J :=
    Kallenberg.Internal.StochasticCalculus.isL2BoundedContinuousMartingale_of_lintegral_covariation hf
      hJ.isContinuousLocalMartingale hJ.zero hJJ hQJ_int
  obtain ⟨γ, hγ_mem, hγ_ae, hγ_L2, -, -, -⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_terminal_of_isL2BoundedContinuousMartingale hJM
  refine ⟨J, γ, hJ, hγ_mem, hγ_ae, hγ_L2, ?_, ?_⟩
  · intro r
    exact eLpNorm_integral_le_eLpNorm_prod hf hc hm hle hq hXint hJ r
  · intro S r
    have hSI : IsStochasticIntegral F P B S.toProcess (S.integral B) :=
      Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_stepProcess hf hb S
    have hlin := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand hf hSI hJ 1 (-1)
    have hbound := eLpNorm_integral_le_eLpNorm_prod hf hc hm hle hq hlin.integrand hlin r
    have hIr : (fun ω ↦ 1 * S.integral B r ω + (-1) * J r ω) =
        S.integral B r - J r := by
      funext ω
      simp [sub_eq_add_neg]
    have hUf : Function.uncurry (fun t ω ↦ 1 * S.toProcess t ω + (-1) * X t ω) =
        Function.uncurry (S.toProcess - X) := by
      funext p
      simp [Function.uncurry]
      ring
    rw [hIr, hUf] at hbound
    exact hbound

end

end Kallenberg.Internal.MalliavinCalculus
