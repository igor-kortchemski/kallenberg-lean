/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.ElementaryIntegralCovariation
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks

/-! # Auxiliary results

After 18.11: uniqueness, step processes, bilinearity, covariation of integrals.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.MartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticCalculus

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.11, uniqueness: the integral `V · M` is almost surely unique. -/
theorem isStochasticIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hI' : IsStochasticIntegral 𝓕 P M V I') :
    Indistinguishable P I I' := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω - I' t ω
  have hDmart : IsContinuousLocalMartingale 𝓕 P D := by
    have h := IsContinuousLocalMartingale.add h𝓕 hI.isContinuousLocalMartingale
      (IsContinuousLocalMartingale.const_mul hI'.isContinuousLocalMartingale (-1))
    simpa [D, sub_eq_add_neg] using h
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hI.zero, hI'.zero] with ω h1 h2
    simp [D, h1, h2]
  obtain ⟨C, hC, -⟩ := exists_isCovariation h𝓕 hI.integrator hDmart
  let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V C
  have hIC : IsCovariation 𝓕 P I D F := hI.isCovariation D C hDmart hC
  have hI'C : IsCovariation 𝓕 P I' D F := hI'.isCovariation D C hDmart hC
  have hsub := isCovariation_linear h𝓕 hI.isContinuousLocalMartingale hI'.isContinuousLocalMartingale
    hDmart hIC hI'C 1 (-1)
  have hDD : IsCovariation 𝓕 P D D 0 := by
    refine IsCovariation.congr h𝓕 hsub ?_ (Indistinguishable.refl P D) ?_
    · exact .of_forall fun _ _ ↦ by ring
    · exact .of_forall fun _ _ ↦ by simp
  have hsq := (lintegral_sq_le_of_covariation h𝓕 hDmart hD0 hDD).1
  have hDt_ae : ∀ t : ℝ≥0, D t =ᵐ[P] 0 := by
    intro t
    have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (D t ω ^ 2)) P := by
      have hDmeas : Measurable (D t) := ((hDmart.stronglyAdapted t).mono (𝓕.le t)).measurable
      exact (hDmeas.pow_const 2).ennreal_ofReal.aemeasurable
    have hzero : ∫⁻ ω, ENNReal.ofReal (D t ω ^ 2) ∂P = 0 := by
      refine le_antisymm ?_ zero_le
      simpa using hsq t
    have hae := (lintegral_eq_zero_iff' hmeas).1 hzero
    filter_upwards [hae] with ω hω
    have hsq0 : D t ω ^ 2 = 0 := by
      have h1 : ENNReal.ofReal (D t ω ^ 2) = 0 := hω
      exact (ENNReal.ofReal_eq_zero.mp h1).antisymm (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hI_eq : ∀ t : ℝ≥0, I t =ᵐ[P] I' t := by
    intro t
    filter_upwards [hDt_ae t] with ω hω
    exact sub_eq_zero.mp hω
  exact indistinguishable_of_forall_ae_eq hI.isContinuousLocalMartingale.continuous
    hI'.isContinuousLocalMartingale.continuous hI_eq

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` extends the elementary integral.
This holds for all step processes, and in particular for those of the class `𝓔`. -/
theorem isStochasticIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (V : StepProcess 𝓕) :
    IsStochasticIntegral 𝓕 P M V.toProcess (V.integral M) := by
  obtain ⟨Q, hQ, -⟩ := exists_isCovariation h𝓕 hM hM
  have hstep : IsMartingaleIntegrand 𝓕 P M V.toProcess :=
    (isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ).2 V
  have hCLM : IsContinuousLocalMartingale 𝓕 P (V.integral M) :=
    (isCovariation_stepProcess_integral_of_optional h𝓕 hM hM hQ V V).1
  refine ⟨hM, hstep, hCLM, ?_, ?_⟩
  · filter_upwards with ω
    exact (stepProcess_integral_basic V M ω).1
  · intro N C hN hC
    exact isCovariation_stepProcess_integral_left h𝓕 hM hN hC V

/-- For real numbers `x` and `y`, the squared sup norm of `x + y` is at most the sum of twice the
squared sup norms. -/
private lemma enorm_sq_add_le (x y : ℝ) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have hsq (z : ℝ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg z), sq_abs]
  have hreal : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  rw [hsq, hsq, hsq]
  calc ENNReal.ofReal ((x + y) ^ 2)
      ≤ ENNReal.ofReal (2 * x ^ 2 + 2 * y ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * x ^ 2) + ENNReal.ofReal (2 * y ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]

/-- If the increments of a Stieltjes function are smaller, its interval length is smaller. -/
private lemma stieltjesFunction_length_mono {f g : StieltjesFunction ℝ≥0}
    (hinc : ∀ a b : ℝ≥0, a < b → f b - f a ≤ g b - g a) (s : Set ℝ≥0) :
    f.length s ≤ g.length s := by
  rw [f.length_eq s, g.length_eq s]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => ?_
  by_cases hlt : a < b
  · calc (⨅ (a : ℝ≥0) (b : ℝ≥0) (_ : s \ botSet ⊆ Set.Ioc a b),
          ENNReal.ofReal (f b - f a))
        ≤ ENNReal.ofReal (f b - f a) := iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hab le_rfl))
      _ ≤ ENNReal.ofReal (g b - g a) := ENNReal.ofReal_le_ofReal (hinc a b hlt)
  · have hba : b ≤ a := le_of_not_gt hlt
    have hempty : s \ botSet = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := hab hx
      exact (lt_irrefl a) (h1.trans_le (h2.trans hba))
    have hzero : (⨅ (a : ℝ≥0) (b : ℝ≥0) (_ : s \ botSet ⊆ Set.Ioc a b),
        ENNReal.ofReal (f b - f a)) = 0 := by
      rw [← f.length_eq s, ← f.length_sdiff_botSet (s := s), hempty, f.length_empty]
    rw [hzero]
    exact zero_le

/-- The measure associated to a Stieltjes function is smaller if its increments are smaller. -/
private lemma stieltjesMeasure_mono {f g : StieltjesFunction ℝ≥0}
    (hinc : ∀ a b : ℝ≥0, a < b → f b - f a ≤ g b - g a) :
    f.measure ≤ g.measure := by
  rw [StieltjesFunction.measure, StieltjesFunction.measure]
  refine Measure.le_iff'.2 fun s => ?_
  change f.outer s ≤ g.outer s
  rw [StieltjesFunction.outer, StieltjesFunction.outer, OuterMeasure.ofFunction_apply,
    OuterMeasure.ofFunction_apply]
  refine le_iInf fun t => le_iInf fun ht => ?_
  calc (⨅ (t : ℕ → Set ℝ≥0) (_ : s ⊆ ⋃ n, t n), ∑' n, f.length (t n))
      ≤ ∑' n, f.length (t n) := iInf_le_of_le t (iInf_le_of_le ht le_rfl)
    _ ≤ ∑' n, g.length (t n) := ENNReal.tsum_le_tsum fun n => stieltjesFunction_length_mono hinc (t n)

/-- If the difference of two nondecreasing right-continuous paths is nondecreasing, their
Lebesgue–Stieltjes measures are ordered. -/
private lemma pathMeasure_le_of_sub_monotone {a b : ℝ≥0 → ℝ} (ha : Monotone a)
    (hac : IsRightContinuous a) (hb : Monotone b) (hbc : IsRightContinuous b)
    (hsub : Monotone fun t ↦ b t - a t) :
    pathMeasure a ≤ pathMeasure b := by
  simp only [pathMeasure, dite_eq_left ha, dite_eq_left hb]
  refine stieltjesMeasure_mono fun s t hst => ?_
  have hsa : (⇑ha.stieltjesFunction : ℝ≥0 → ℝ) = a := funext fun t =>
    rightLim_eq_of_tendsto (hac t)
  have hsb : (⇑hb.stieltjesFunction : ℝ≥0 → ℝ) = b := funext fun t =>
    rightLim_eq_of_tendsto (hbc t)
  rw [hsa, hsb]
  have h := hsub hst.le
  linarith

/-- Multiplying a path by a constant preserves integrability for its variation measure. -/
private lemma integrableOn_pathVariationMeasure_const_mul {x : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ} {c : ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hVmeas : Measurable V)
    (hfin : ∫⁻ s in Set.Ioc 0 t, ‖V s‖ₑ ∂pathVariationMeasure x < ∞) :
    IntegrableOn V (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ c * x s) := by
  rw [pathVariationMeasure_const_mul c hx hrc]
  refine integrableOn_of_lintegral_lt_top hVmeas ?_
  rw [setLIntegral_smul_measure]
  simpa [smul_eq_mul] using ENNReal.mul_lt_top (enorm_lt_top (x := c)) hfin

/-- If `V` is an integrand of `L(M)` and of `L(N)`, it is an integrand of `L(a M + b N)`. -/
private lemma isMartingaleIntegrand_add_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hW : IsMartingaleIntegrand 𝓕 P N V) (a b : ℝ) :
    IsMartingaleIntegrand 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * M t ω + b * N t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * M t ω + (-b) * N t ω
  have hMX : IsContinuousLocalMartingale 𝓕 P X := by
    have h := IsContinuousLocalMartingale.add h𝓕
      (IsContinuousLocalMartingale.const_mul hM a)
      (IsContinuousLocalMartingale.const_mul hN b)
    simpa [X] using h
  have hMY : IsContinuousLocalMartingale 𝓕 P Y := by
    have h := IsContinuousLocalMartingale.add h𝓕
      (IsContinuousLocalMartingale.const_mul hM a)
      (IsContinuousLocalMartingale.const_mul hN (-b))
    simpa [Y] using h
  obtain ⟨C, hC, -⟩ := exists_isCovariation h𝓕 hM hN
  let QM : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  let QN : ℝ≥0 → Ω → ℝ := covariation 𝓕 P N N
  let QX : ℝ≥0 → Ω → ℝ := covariation 𝓕 P X X
  let QY : ℝ≥0 → Ω → ℝ := covariation 𝓕 P Y Y
  have hQM : IsCovariation 𝓕 P M M QM := (isCovariation_covariation h𝓕 hM hM).1
  have hQN : IsCovariation 𝓕 P N N QN := (isCovariation_covariation h𝓕 hN hN).1
  have hQX : IsCovariation 𝓕 P X X QX := (isCovariation_covariation h𝓕 hMX hMX).1
  have hQY : IsCovariation 𝓕 P Y Y QY := (isCovariation_covariation h𝓕 hMY hMY).1
  have hMX_N : IsCovariation 𝓕 P M X (fun t ω ↦ a * QM t ω + b * C t ω) :=
    isCovariation_linear_right h𝓕 hM hM hN hQM hC a b
  have hNX_N : IsCovariation 𝓕 P N X (fun t ω ↦ a * C t ω + b * QN t ω) :=
    isCovariation_linear_right h𝓕 hN hM hN (isCovariation_comm.1 hC) hQN a b
  have hXX_raw : IsCovariation 𝓕 P X X
      (fun t ω ↦ a * (a * QM t ω + b * C t ω) + b * (a * C t ω + b * QN t ω)) :=
    isCovariation_linear h𝓕 hM hN hMX hMX_N hNX_N a b
  let PX : ℝ≥0 → Ω → ℝ := fun t ω ↦ a ^ 2 * QM t ω + (2 * a * b) * C t ω + b ^ 2 * QN t ω
  have hXX : IsCovariation 𝓕 P X X PX := by
    refine IsCovariation.congr h𝓕 hXX_raw (Indistinguishable.refl P X) (Indistinguishable.refl P X) ?_
    exact .of_forall fun _ _ ↦ by dsimp [PX]; ring
  have hMY_N : IsCovariation 𝓕 P M Y (fun t ω ↦ a * QM t ω + (-b) * C t ω) :=
    isCovariation_linear_right h𝓕 hM hM hN hQM hC a (-b)
  have hNY_N : IsCovariation 𝓕 P N Y (fun t ω ↦ a * C t ω + (-b) * QN t ω) :=
    isCovariation_linear_right h𝓕 hN hM hN (isCovariation_comm.1 hC) hQN a (-b)
  have hYY_raw : IsCovariation 𝓕 P Y Y
      (fun t ω ↦ a * (a * QM t ω + (-b) * C t ω) + (-b) * (a * C t ω + (-b) * QN t ω)) :=
    isCovariation_linear h𝓕 hM hN hMY hMY_N hNY_N a (-b)
  let PY : ℝ≥0 → Ω → ℝ := fun t ω ↦ a ^ 2 * QM t ω - (2 * a * b) * C t ω + b ^ 2 * QN t ω
  have hYY : IsCovariation 𝓕 P Y Y PY := by
    refine IsCovariation.congr h𝓕 hYY_raw (Indistinguishable.refl P Y) (Indistinguishable.refl P Y) ?_
    exact .of_forall fun _ _ ↦ by dsimp [PY]; ring
  have hPX_ind : Indistinguishable P QX PX :=
    isCovariation_unique h𝓕 hMX hMX hQX hXX
  have hPY_ind : Indistinguishable P QY PY :=
    isCovariation_unique h𝓕 hMY hMY hQY hYY
  have hQM_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ QM t ω := by
    simpa [QM] using ae_monotone_covariation h𝓕 hM
  have hQN_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ QN t ω := by
    simpa [QN] using ae_monotone_covariation h𝓕 hN
  have hQY_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ QY t ω := by
    simpa [QY] using ae_monotone_covariation h𝓕 hMY
  have hQX_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ QX t ω := by
    simpa [QX] using ae_monotone_covariation h𝓕 hMX
  refine ⟨hV.isStronglyProgressive, ?_⟩
  filter_upwards [hPX_ind, hPY_ind, hQM_mono, hQN_mono, hQY_mono, hQX_mono, hQY.zero,
    hQM.continuous, hQN.continuous, hQX.continuous, hV.lt_top, hW.lt_top] with
    ω hPXω hPYω hQMmono hQNmono hQYmono hQXmono hQYzero hQMcont hQNcont hQXcont hVfin hWfin t
  have hx_mono : Monotone fun s : ℝ≥0 ↦ 2 * a ^ 2 * QM s ω :=
    fun s u hsu ↦ mul_le_mul_of_nonneg_left (hQMmono hsu) (by positivity)
  have hy_mono : Monotone fun s : ℝ≥0 ↦ 2 * b ^ 2 * QN s ω :=
    fun s u hsu ↦ mul_le_mul_of_nonneg_left (hQNmono hsu) (by positivity)
  have hBmono : Monotone fun s : ℝ≥0 ↦
      2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω := hx_mono.add hy_mono
  have hBcont : Continuous fun s : ℝ≥0 ↦
      2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω :=
    (continuous_const.mul hQMcont).add (continuous_const.mul hQNcont)
  have hBQX : ∀ s : ℝ≥0, (2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) - QX s ω = QY s ω := by
    intro s
    have h1 : QX s ω = PX s ω := hPXω s
    have h2 : QY s ω = PY s ω := hPYω s
    dsimp [PX, PY] at h1 h2
    linarith
  have hsub : Monotone fun s : ℝ≥0 ↦
      (2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) - QX s ω := by
    intro s u hsu
    dsimp only
    rw [hBQX s, hBQX u]
    exact hQYmono hsu
  have hmeas_le : pathMeasure (fun s ↦ QX s ω) ≤
      pathMeasure (fun s ↦ 2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) :=
    pathMeasure_le_of_sub_monotone hQXmono hQXcont.isRightContinuous hBmono
      hBcont.isRightContinuous hsub
  have hBmeasure : pathMeasure (fun s ↦ 2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) =
      ENNReal.ofReal (2 * a ^ 2) • pathMeasure (fun s ↦ QM s ω) +
        ENNReal.ofReal (2 * b ^ 2) • pathMeasure (fun s ↦ QN s ω) := by
    rw [pathMeasure_add hx_mono (continuous_const.mul hQMcont).isRightContinuous
        hy_mono (continuous_const.mul hQNcont).isRightContinuous,
      pathMeasure_const_mul hQMmono hQMcont.isRightContinuous (c := 2 * a ^ 2) (by positivity),
      pathMeasure_const_mul hQNmono hQNcont.isRightContinuous (c := 2 * b ^ 2) (by positivity)]
  have hBint : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (fun s ω ↦ 2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) t ω =
      ENNReal.ofReal (2 * a ^ 2) * increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QM t ω +
        ENNReal.ofReal (2 * b ^ 2) * increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QN t ω := by
    simp only [increasingIntegral]
    rw [hBmeasure, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp [smul_eq_mul]
  have hle_int : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QX t ω ≤
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (fun s ω ↦ 2 * a ^ 2 * QM s ω + 2 * b ^ 2 * QN s ω) t ω := by
    simp only [increasingIntegral]
    exact lintegral_mono' (Measure.restrict_mono_measure hmeas_le (Set.Ioc 0 t)) le_rfl
  rw [hBint] at hle_int
  have hVfin_t : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QM t ω < ∞ := by
    simpa [QM] using hVfin t
  have hWfin_t : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QN t ω < ∞ := by
    simpa [QN] using hWfin t
  have hfin1 : ENNReal.ofReal (2 * a ^ 2) *
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QM t ω < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVfin_t
  have hfin2 : ENNReal.ofReal (2 * b ^ 2) *
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) QN t ω < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWfin_t
  exact lt_of_le_of_lt hle_int (ENNReal.add_lt_top.2 ⟨hfin1, hfin2⟩)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If `U` and `V` are integrands of `L(M)`, so is any real linear combination. -/
private lemma isMartingaleIntegrand_linear {M U V : ℝ≥0 → Ω → ℝ}
    (hU : IsMartingaleIntegrand 𝓕 P M U) (hV : IsMartingaleIntegrand 𝓕 P M V) (a b : ℝ) :
    IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) := by
  refine ⟨?_, ?_⟩
  · exact fun t ↦ ((hU.isStronglyProgressive t).const_mul a).add
      ((hV.isStronglyProgressive t).const_mul b)
  · filter_upwards [hU.lt_top, hV.lt_top] with ω hUfin hVfin t
    simp only [increasingIntegral] at hUfin hVfin ⊢
    have hUmeas : Measurable fun s : ℝ≥0 ↦ U s ω :=
      (IsStronglyProgressive.measurable_uncurry hU.isStronglyProgressive).comp (measurable_id.prodMk measurable_const)
    have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      (IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive).comp (measurable_id.prodMk measurable_const)
    have hU2 : Measurable fun s : ℝ≥0 ↦ ‖U s ω‖ₑ ^ 2 := hUmeas.enorm.pow_const 2
    have hV2 : Measurable fun s : ℝ≥0 ↦ ‖V s ω‖ₑ ^ 2 := hVmeas.enorm.pow_const 2
    have hUa2 : Measurable fun s : ℝ≥0 ↦ ‖a * U s ω‖ₑ ^ 2 :=
      (hUmeas.const_mul a).enorm.pow_const 2
    have hVb2 : Measurable fun s : ℝ≥0 ↦ ‖b * V s ω‖ₑ ^ 2 :=
      (hVmeas.const_mul b).enorm.pow_const 2
    set μ : Measure ℝ≥0 := pathMeasure fun s ↦ covariation 𝓕 P M M s ω
    have hU_int : ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2 ∂μ < ∞ := hUfin t
    have hV_int : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂μ < ∞ := hVfin t
    have hmono : ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω + b * V s ω‖ₑ ^ 2 ∂μ ≤
        2 * ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω‖ₑ ^ 2 ∂μ +
          2 * ∫⁻ s in Set.Ioc 0 t, ‖b * V s ω‖ₑ ^ 2 ∂μ := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω + b * V s ω‖ₑ ^ 2 ∂μ
          ≤ ∫⁻ s in Set.Ioc 0 t, (2 * ‖a * U s ω‖ₑ ^ 2 + 2 * ‖b * V s ω‖ₑ ^ 2) ∂μ := by
              refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
              exact enorm_sq_add_le _ _
        _ = ∫⁻ s in Set.Ioc 0 t, 2 * ‖a * U s ω‖ₑ ^ 2 ∂μ +
              ∫⁻ s in Set.Ioc 0 t, 2 * ‖b * V s ω‖ₑ ^ 2 ∂μ := by
              rw [lintegral_add_left (f := fun s : ℝ≥0 ↦ 2 * ‖a * U s ω‖ₑ ^ 2)
                (g := fun s : ℝ≥0 ↦ 2 * ‖b * V s ω‖ₑ ^ 2) (measurable_const.mul hUa2)]
        _ = 2 * ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω‖ₑ ^ 2 ∂μ +
              2 * ∫⁻ s in Set.Ioc 0 t, ‖b * V s ω‖ₑ ^ 2 ∂μ := by
              rw [lintegral_const_mul 2 hUa2, lintegral_const_mul 2 hVb2]
    have hUa : ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω‖ₑ ^ 2 ∂μ =
        ‖a‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2 ∂μ := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω‖ₑ ^ 2 ∂μ
          = ∫⁻ s in Set.Ioc 0 t, ‖a‖ₑ ^ 2 * ‖U s ω‖ₑ ^ 2 ∂μ := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
              rw [enorm_mul, mul_pow]
        _ = ‖a‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2 ∂μ := by
              rw [lintegral_const_mul _ hU2]
    have hVb : ∫⁻ s in Set.Ioc 0 t, ‖b * V s ω‖ₑ ^ 2 ∂μ =
        ‖b‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂μ := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖b * V s ω‖ₑ ^ 2 ∂μ
          = ∫⁻ s in Set.Ioc 0 t, ‖b‖ₑ ^ 2 * ‖V s ω‖ₑ ^ 2 ∂μ := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
              rw [enorm_mul, mul_pow]
        _ = ‖b‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂μ := by
              rw [lintegral_const_mul _ hV2]
    rw [hUa, hVb] at hmono
    have hfin1 : 2 * (‖a‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2 ∂μ) < ∞ := by
      refine ENNReal.mul_lt_top ?_ ?_
      · norm_num
      · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := a))) hU_int
    have hfin2 : 2 * (‖b‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂μ) < ∞ := by
      refine ENNReal.mul_lt_top ?_ ?_
      · norm_num
      · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := b))) hV_int
    exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.2 ⟨hfin1, hfin2⟩)

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` is linear in `V`. In particular
`a U + b V` is in `L(M)`. -/
theorem isStochasticIntegral_linear_integrand (h𝓕 : 𝓕.IsCompleteFor P) {M U V I J : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M U I) (hJ : IsStochasticIntegral 𝓕 P M V J) (a b : ℝ) :
    IsStochasticIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * I t ω + b * J t ω := by
  refine ⟨hI.integrator, isMartingaleIntegrand_linear hI.integrand hJ.integrand a b, ?_, ?_, ?_⟩
  · have h := IsContinuousLocalMartingale.add h𝓕
      (IsContinuousLocalMartingale.const_mul hI.isContinuousLocalMartingale a)
      (IsContinuousLocalMartingale.const_mul hJ.isContinuousLocalMartingale b)
    simpa using h
  · filter_upwards [hI.zero, hJ.zero] with ω h1 h2
    simp [h1, h2]
  · intro N C hN hC
    have hIC := hI.isCovariation N C hN hC
    have hJC := hJ.isCovariation N C hN hC
    have hlin := isCovariation_linear h𝓕 hI.isContinuousLocalMartingale
      hJ.isContinuousLocalMartingale hN hIC hJC a b
    have hUvar : IsVariationIntegrand 𝓕 P C U :=
      isVariationIntegrand_covariation h𝓕 hI.integrator hN hI.integrand hC
    have hVvar : IsVariationIntegrand 𝓕 P C V :=
      isVariationIntegrand_covariation h𝓕 hJ.integrator hN hJ.integrand hC
    have hind : Indistinguishable P
        (finiteVariationIntegral (fun t ω ↦ a * U t ω + b * V t ω) C)
        (fun t ω ↦ a * finiteVariationIntegral U C t ω + b * finiteVariationIntegral V C t ω) := by
      filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hUvar.lt_top, hVvar.lt_top]
        with ω hvarC hcontC hUfin hVfin t
      have hrcC : IsRightContinuous fun s ↦ C s ω := hcontC.isRightContinuous
      have hUmeas : Measurable fun s : ℝ≥0 ↦ U s ω :=
        (IsStronglyProgressive.measurable_uncurry hI.integrand.isStronglyProgressive).comp
          (measurable_id.prodMk measurable_const)
      have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
        (IsStronglyProgressive.measurable_uncurry hJ.integrand.isStronglyProgressive).comp
          (measurable_id.prodMk measurable_const)
      have hUint : IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ C s ω) :=
        integrableOn_of_lintegral_lt_top hUmeas (hUfin t)
      have hVint : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ C s ω) :=
        integrableOn_of_lintegral_lt_top hVmeas (hVfin t)
      have hUa : IntegrableOn (fun s ↦ a * U s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ C s ω) := hUint.const_mul a
      have hVb : IntegrableOn (fun s ↦ b * V s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ C s ω) := hVint.const_mul b
      simp only [finiteVariationIntegral]
      rw [pathIntegral_add hvarC hrcC hUa hVb,
        pathIntegral_const_mul a (fun s ↦ U s ω) (fun s ↦ C s ω) t,
        pathIntegral_const_mul b (fun s ↦ V s ω) (fun s ↦ C s ω) t]
    exact IsCovariation.congr h𝓕 hlin (Indistinguishable.refl P _)
      (Indistinguishable.refl P N) hind.symm

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` is linear in `M`. In particular `V`
is in `L(a M + b N)` if it is in `L(M)` and in `L(N)`. -/
theorem isStochasticIntegral_linear_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M N V I J : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hJ : IsStochasticIntegral 𝓕 P N V J) (a b : ℝ) :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V
      fun t ω ↦ a * I t ω + b * J t ω := by
  have hMX : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) := by
    have h := IsContinuousLocalMartingale.add h𝓕
      (IsContinuousLocalMartingale.const_mul hI.integrator a)
      (IsContinuousLocalMartingale.const_mul hJ.integrator b)
    simpa using h
  refine ⟨hMX, isMartingaleIntegrand_add_integrator h𝓕 hI.integrator hJ.integrator
    hI.integrand hJ.integrand a b, ?_, ?_, ?_⟩
  · have h := IsContinuousLocalMartingale.add h𝓕
      (IsContinuousLocalMartingale.const_mul hI.isContinuousLocalMartingale a)
      (IsContinuousLocalMartingale.const_mul hJ.isContinuousLocalMartingale b)
    simpa using h
  · filter_upwards [hI.zero, hJ.zero] with ω h1 h2
    simp [h1, h2]
  · intro R C hR hC
    obtain ⟨C₁, hC₁, -⟩ := exists_isCovariation h𝓕 hI.integrator hR
    obtain ⟨C₂, hC₂, -⟩ := exists_isCovariation h𝓕 hJ.integrator hR
    have hsumC : IsCovariation 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) R
        (fun t ω ↦ a * C₁ t ω + b * C₂ t ω) :=
      isCovariation_comm.1 (isCovariation_linear_right h𝓕 hR hI.integrator hJ.integrator
        (isCovariation_comm.1 hC₁) (isCovariation_comm.1 hC₂) a b)
    have hCind : Indistinguishable P C (fun t ω ↦ a * C₁ t ω + b * C₂ t ω) :=
      isCovariation_unique h𝓕 hMX hR hC hsumC
    have hlin := isCovariation_linear h𝓕 hI.isContinuousLocalMartingale
      hJ.isContinuousLocalMartingale hR (hI.isCovariation R C₁ hR hC₁)
      (hJ.isCovariation R C₂ hR hC₂) a b
    have hVvar₁ : IsVariationIntegrand 𝓕 P C₁ V :=
      isVariationIntegrand_covariation h𝓕 hI.integrator hR hI.integrand hC₁
    have hVvar₂ : IsVariationIntegrand 𝓕 P C₂ V :=
      isVariationIntegrand_covariation h𝓕 hJ.integrator hR hJ.integrand hC₂
    have hVmeas : ∀ ω, Measurable fun s : ℝ≥0 ↦ V s ω := fun ω =>
      (IsStronglyProgressive.measurable_uncurry hI.integrand.isStronglyProgressive).comp
        (measurable_id.prodMk measurable_const)
    have hCV : ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V C t ω =
        finiteVariationIntegral V (fun t ω ↦ a * C₁ t ω + b * C₂ t ω) t ω :=
      (pathMeasure_congr_of_indistinguishable hCind).2.2 V
    have hind : Indistinguishable P (finiteVariationIntegral V C)
        (fun t ω ↦ a * finiteVariationIntegral V C₁ t ω + b * finiteVariationIntegral V C₂ t ω) := by
      filter_upwards [hCV, hC₁.hasLocallyFiniteVariation, hC₁.continuous,
        hC₂.hasLocallyFiniteVariation, hC₂.continuous, hVvar₁.lt_top, hVvar₂.lt_top]
        with ω hCVω hC1var hC1cont hC2var hC2cont hV1fin hV2fin t
      have hC1rc : IsRightContinuous fun s ↦ C₁ s ω := hC1cont.isRightContinuous
      have hC2rc : IsRightContinuous fun s ↦ C₂ s ω := hC2cont.isRightContinuous
      have hx := locallyBoundedVariationOn_const_mul hC1var a
      have hxc : IsRightContinuous fun s ↦ a * C₁ s ω :=
        (continuous_const.mul hC1cont).isRightContinuous
      have hy := locallyBoundedVariationOn_const_mul hC2var b
      have hyc : IsRightContinuous fun s ↦ b * C₂ s ω :=
        (continuous_const.mul hC2cont).isRightContinuous
      have hVx : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ a * C₁ s ω) :=
        integrableOn_pathVariationMeasure_const_mul hC1var hC1rc (hVmeas ω) (hV1fin t)
      have hVy : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
          (pathVariationMeasure fun s ↦ b * C₂ s ω) :=
        integrableOn_pathVariationMeasure_const_mul hC2var hC2rc (hVmeas ω) (hV2fin t)
      rw [hCVω t]
      simp only [finiteVariationIntegral]
      rw [pathIntegral_add_integrator hx hxc hy hyc hVx hVy,
        pathIntegral_const_mul_integrator a (fun s ↦ V s ω) hC1var hC1rc t,
        pathIntegral_const_mul_integrator b (fun s ↦ V s ω) hC2var hC2rc t]
    exact IsCovariation.congr h𝓕 hlin (Indistinguishable.refl P _)
      (Indistinguishable.refl P R) hind.symm

/-- [kallenberg2021], proof of Lemma 18.12, and formula (5) for general integrands:
`[U · M, V · N] = (U V) · [M, N]`. For `U = V` and `M = N` this is `[V · M] = V² · [M]`. -/
theorem isCovariation_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J C : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M U I) (hJ : IsStochasticIntegral 𝓕 P N V J)
    (hC : IsCovariation 𝓕 P M N C) :
    IsCovariation 𝓕 P I J (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C) := by
  have hIN : IsCovariation 𝓕 P I N (finiteVariationIntegral U C) :=
    hI.isCovariation N C hJ.integrator hC
  have hNI : IsCovariation 𝓕 P N I (finiteVariationIntegral U C) := isCovariation_comm.1 hIN
  have hJI : IsCovariation 𝓕 P J I (finiteVariationIntegral V (finiteVariationIntegral U C)) :=
    hJ.isCovariation I (finiteVariationIntegral U C) hI.isContinuousLocalMartingale hNI
  have hIJ : IsCovariation 𝓕 P I J (finiteVariationIntegral V (finiteVariationIntegral U C)) :=
    isCovariation_comm.1 hJI
  have hUvar : IsVariationIntegrand 𝓕 P C U :=
    isVariationIntegrand_covariation h𝓕 hI.integrator hJ.integrator hI.integrand hC
  have hUmeas : Measurable (Function.uncurry U) :=
    IsStronglyProgressive.measurable_uncurry hI.integrand.isStronglyProgressive
  have hVmeas : Measurable (Function.uncurry V) :=
    IsStronglyProgressive.measurable_uncurry hJ.integrand.isStronglyProgressive
  have hQM : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hQN : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) :=
    (isCovariation_covariation h𝓕 hJ.integrator hJ.integrator).1
  have hcauchy := ae_lintegral_enorm_mul_le h𝓕 hI.integrator hJ.integrator hC hQM hQN
    (U := U) (V := V) hUmeas hVmeas
  have hind : Indistinguishable P
      (finiteVariationIntegral V (finiteVariationIntegral U C))
      (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C) := by
    filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hUvar.lt_top,
      hcauchy, hI.integrand.lt_top, hJ.integrand.lt_top] with
      ω hCvar hCcont hUfin hcauchyω hUQ hVQ t
    have hCrc : IsRightContinuous fun s ↦ C s ω := hCcont.isRightContinuous
    have hUsec : Measurable fun s : ℝ≥0 ↦ U s ω :=
      hUmeas.comp (measurable_id.prodMk measurable_const)
    have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
      hVmeas.comp (measurable_id.prodMk measurable_const)
    have hUint : ∀ t, IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ C s ω) := fun t =>
      integrableOn_of_lintegral_lt_top hUsec (hUfin t)
    have hprod_fin : ∀ t, (∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ
        ∂pathVariationMeasure fun s ↦ C s ω) < ∞ := by
      intro t
      have h1 : increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω < ∞ :=
        hUQ t
      have h2 : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P N N) t ω < ∞ :=
        hVQ t
      have hprod : increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω *
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P N N) t ω < ∞ :=
        ENNReal.mul_lt_top h1 h2
      have hrhs : (increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω *
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P N N) t ω) ^
            (1 / 2 : ℝ) < ∞ :=
        ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ne_of_lt hprod)
      exact lt_of_le_of_lt (hcauchyω t) hrhs
    have hVUmeas : Measurable fun s : ℝ≥0 ↦ V s ω * U s ω := hVsec.mul hUsec
    have hprodVU : ∀ t, IntegrableOn (fun s ↦ V s ω * U s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ C s ω) := fun t => by
      refine integrableOn_of_lintegral_lt_top hVUmeas ?_
      simpa [mul_comm] using hprod_fin t
    simp only [finiteVariationIntegral]
    rw [pathIntegral_pathIntegral hCvar hCrc hUint (hprodVU t)]
    exact pathIntegral_congr (fun s ↦ C s ω) fun s _ _ ↦ mul_comm (V s ω) (U s ω)
  exact IsCovariation.congr h𝓕 hIJ (Indistinguishable.refl P I) (Indistinguishable.refl P J) hind

/-- For a complete filtration, the relation `I = V · M` is preserved when `M` and `I` are replaced
by indistinguishable processes. -/
theorem isStochasticIntegral_congr (h𝓕 : 𝓕.IsCompleteFor P) {M M' V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hM : Indistinguishable P M M')
    (hI' : Indistinguishable P I I') :
    IsStochasticIntegral 𝓕 P M' V I' := by
  have hM' : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hI.integrator hM
  have hQM : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hQM' : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M M) :=
    IsCovariation.congr h𝓕 hQM hM hM (Indistinguishable.refl P _)
  have hQind : Indistinguishable P (covariation 𝓕 P M M) (covariation 𝓕 P M' M') :=
    (isCovariation_covariation h𝓕 hM' hM').2 (covariation 𝓕 P M M) hQM'
  have hV' : IsMartingaleIntegrand 𝓕 P M' V := by
    refine ⟨hI.integrand.isStronglyProgressive, ?_⟩
    have hpm := (pathMeasure_congr_of_indistinguishable hQind).1
    filter_upwards [hI.integrand.lt_top, hpm] with ω hfin hpmω t
    have hfin' : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (covariation 𝓕 P M M) t ω < ∞ := hfin t
    simpa [increasingIntegral, hpmω] using hfin'
  refine ⟨hM', hV', IsContinuousLocalMartingale.congr h𝓕 hI.isContinuousLocalMartingale hI',
    ?_, ?_⟩
  · filter_upwards [hI.zero, hI'] with ω h1 h2
    rw [← h2 0, h1]
  · intro N C hN hC
    have hC' : IsCovariation 𝓕 P M N C :=
      IsCovariation.congr h𝓕 hC hM.symm (Indistinguishable.refl P N) (Indistinguishable.refl P C)
    exact IsCovariation.congr h𝓕 (hI.isCovariation N C hN hC') hI'
      (Indistinguishable.refl P N) (Indistinguishable.refl P _)

/-- If two integrands `V` and `V'` of `L(M)` agree almost surely, almost everywhere for `d[M]`, then
`I` is a version of `V · M` iff it is a version of `V' · M`. -/
theorem isStochasticIntegral_congr_ae (h𝓕 : 𝓕.IsCompleteFor P) {M V V' I : ℝ≥0 → Ω → ℝ}
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hV' : IsMartingaleIntegrand 𝓕 P M V')
    (hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), V s ω = V' s ω) :
    IsStochasticIntegral 𝓕 P M V I ↔ IsStochasticIntegral 𝓕 P M V' I := by
  have key : ∀ {W W' : ℝ≥0 → Ω → ℝ}, IsMartingaleIntegrand 𝓕 P M W' →
      (∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), W s ω = W' s ω) →
      IsStochasticIntegral 𝓕 P M W I → IsStochasticIntegral 𝓕 P M W' I := by
    intro W W' hW' hWW hI
    refine ⟨hI.integrator, hW', hI.isContinuousLocalMartingale, hI.zero, ?_⟩
    intro N C hN hC
    have hIN := hI.isCovariation N C hN hC
    have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
      (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
    have hR : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) :=
      (isCovariation_covariation h𝓕 hN hN).1
    have hac := ae_absolutelyContinuous_covariation h𝓕 hI.integrator hN hC hQ hR
    have hind : Indistinguishable P (finiteVariationIntegral W C) (finiteVariationIntegral W' C) := by
      filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hWW, hac] with
        ω hCvar hCcont hWWω hacω t
      have hCrc : IsRightContinuous fun s ↦ C s ω := hCcont.isRightContinuous
      have hae : (fun s : ℝ≥0 ↦ W s ω) =ᵐ[(pathVariationMeasure (fun s ↦ C s ω)).restrict (Set.Ioc 0 t)]
          (fun s : ℝ≥0 ↦ W' s ω) :=
        (hacω.restrict (Set.Ioc 0 t)).ae_eq (ae_restrict_of_ae hWWω)
      simpa only [finiteVariationIntegral] using pathIntegral_congr_ae hCvar hCrc hae
    exact IsCovariation.congr h𝓕 hIN (Indistinguishable.refl P I) (Indistinguishable.refl P N) hind
  constructor
  · exact fun hI ↦ key hV' hvv hI
  · intro hI
    refine key hV (by
      filter_upwards [hvv] with ω hω
      filter_upwards [hω] with s hs
      exact hs.symm) hI

end Main

end Kallenberg.Internal.StochasticCalculus
