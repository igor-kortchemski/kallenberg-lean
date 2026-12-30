/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.IntegralQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales

/-! # Auxiliary results ([kallenberg2021], 18.13: dominated convergence for stochastic integrals)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### General measurability and integrability helpers -/

/-- The squared extended norm of a real number is the of-real of the squared absolute value. -/
private lemma enorm_sq_eq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (|x| ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x)]

/-- The variation process of an adapted process with almost surely continuous paths is adapted. -/
private lemma adapted_pathVariation_of_ae_continuous {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) :
    Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t := by
  obtain ⟨A', hA'ad, hA'prop, hA'ind⟩ :=
    exists_continuous_indistinguishable_of_ae (p := fun x : ℝ≥0 → ℝ ↦ True)
      h𝓕 hA.stronglyAdapted hAc trivial (ae_of_all _ fun _ ↦ trivial)
  have hV' : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A' s ω) t :=
    adapted_pathVariation (fun t ↦ (hA'ad t).measurable) fun ω ↦ (hA'prop ω).1.isRightContinuous
  have hvar : Indistinguishable P (fun t ω ↦ pathVariation (fun s ↦ A s ω) t)
      (fun t ω ↦ pathVariation (fun s ↦ A' s ω) t) := by
    filter_upwards [hA'ind] with ω hω
    intro t
    rw [show (fun s ↦ A s ω) = fun s ↦ A' s ω from funext hω]
  intro t
  have hstrong : StronglyMeasurable[𝓕 t] (fun ω ↦ pathVariation (fun s ↦ A s ω) t) :=
    stronglyMeasurable_of_ae_eq h𝓕 (hV' t).stronglyMeasurable
      (by filter_upwards [hvar] with ω hω; exact (hω t).symm)
  exact hstrong.measurable

/-- A difference of two variation integrands of the same process is a variation integrand. -/
private lemma isVariationIntegrand_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {A U V : ℝ≥0 → Ω → ℝ}
    (hU : IsVariationIntegrand 𝓕 P A U) (hV : IsVariationIntegrand 𝓕 P A V) :
    IsVariationIntegrand 𝓕 P A (fun t ω ↦ U t ω - V t ω) := by
  refine ⟨fun t ↦ (hU.isStronglyProgressive t).sub (hV.isStronglyProgressive t), ?_⟩
  filter_upwards [hU.lt_top, hV.lt_top] with ω hUfin hVfin t
  have hUmeas : Measurable fun s : ℝ≥0 ↦ U s ω :=
    measurable_section_of_isStronglyProgressive hU.isStronglyProgressive ω
  have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
    measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω
  have hle : ∫⁻ s in Set.Ioc 0 t, ‖U s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω) ≤
      ∫⁻ s in Set.Ioc 0 t, (‖U s ω‖ₑ + ‖V s ω‖ₑ)
        ∂pathVariationMeasure (fun s ↦ A s ω) := by
    refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
    exact enorm_sub_le
  calc ∫⁻ s in Set.Ioc 0 t, ‖U s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω)
      ≤ ∫⁻ s in Set.Ioc 0 t, (‖U s ω‖ₑ + ‖V s ω‖ₑ)
          ∂pathVariationMeasure (fun s ↦ A s ω) := hle
    _ = (∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) +
          (∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) := by
        rw [lintegral_add_left hUmeas.enorm]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hUfin t, hVfin t⟩

/-- If `U` is in `L(X)` and a progressive process `F` is bounded by `U` almost everywhere for
`d[M] + |dA|`, then `F` is in `L(X)`. -/
private lemma isSemimartingaleIntegrand_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A U F : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hF : IsStronglyProgressive 𝓕 F)
    (hFU : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, |F s ω| ≤ U s ω) :
    IsSemimartingaleIntegrand 𝓕 P X F := by
  have hM := hX.isContinuousLocalMartingale
  have hQcov : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hUprog : IsStronglyProgressive 𝓕 U := by
    rcases hU with ⟨M', A', -, hMU', -⟩
    exact hMU'.isStronglyProgressive
  have hUM_A := (isSemimartingaleIntegrand_iff h𝓕 hX hQcov hUprog).1.mp hU
  have hFM : IsMartingaleIntegrand 𝓕 P M F := by
    refine ⟨hF, ?_⟩
    filter_upwards [hUM_A.1.lt_top, hFU] with ω hUfin hFUω
    intro t
    have hFU_M : ∀ᵐ s ∂ pathMeasure (fun r ↦ covariation 𝓕 P M M r ω), |F s ω| ≤ U s ω :=
      (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hFUω)).1
    have hFU_t : ∀ᵐ s ∂ (pathMeasure (fun r ↦ covariation 𝓕 P M M r ω)).restrict (Set.Ioc 0 t),
        |F s ω| ≤ U s ω := ae_restrict_of_ae hFU_M
    have hle : ∀ᵐ s ∂ (pathMeasure (fun r ↦ covariation 𝓕 P M M r ω)).restrict (Set.Ioc 0 t),
        ‖F s ω‖ₑ ^ 2 ≤ ‖U s ω‖ₑ ^ 2 := by
      filter_upwards [hFU_t] with s hs
      have hUnonneg : 0 ≤ U s ω := le_trans (abs_nonneg (F s ω)) hs
      have h1 : ‖F s ω‖ₑ ≤ ‖U s ω‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hUnonneg]
        exact ENNReal.ofReal_le_ofReal hs
      exact pow_le_pow_left' h1 2
    have hUint : ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2
        ∂ pathMeasure (fun r ↦ covariation 𝓕 P M M r ω) < ∞ := by
      simpa only [increasingIntegral] using hUfin t
    simp only [increasingIntegral]
    exact (lintegral_mono_ae hle).trans_lt hUint
  have hFA : IsVariationIntegrand 𝓕 P A F := by
    refine ⟨hF, ?_⟩
    filter_upwards [hUM_A.2.lt_top, hFU] with ω hUfin hFUω
    intro t
    have hFU_A : ∀ᵐ s ∂ pathVariationMeasure (fun r ↦ A r ω), |F s ω| ≤ U s ω :=
      (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hFUω)).2
    have hFU_t : ∀ᵐ s ∂ (pathVariationMeasure (fun r ↦ A r ω)).restrict (Set.Ioc 0 t),
        |F s ω| ≤ U s ω := ae_restrict_of_ae hFU_A
    have hle : ∀ᵐ s ∂ (pathVariationMeasure (fun r ↦ A r ω)).restrict (Set.Ioc 0 t),
        ‖F s ω‖ₑ ≤ ‖U s ω‖ₑ := by
      filter_upwards [hFU_t] with s hs
      have hUnonneg : 0 ≤ U s ω := le_trans (abs_nonneg (F s ω)) hs
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hUnonneg]
      exact ENNReal.ofReal_le_ofReal hs
    exact (lintegral_mono_ae hle).trans_lt (hUfin t)
  exact (isSemimartingaleIntegrand_iff h𝓕 hX hQcov hF).1.mpr ⟨hFM, hFA⟩

/-! ### Dominated convergence for a single path -/

/-- Dominated convergence for the squared extended norm on an arbitrary measure. -/
private lemma tendsto_lintegral_sq_enorm_sub_zero {W : ℕ → ℝ≥0 → ℝ} {V U : ℝ≥0 → ℝ}
    {μ : Measure ℝ≥0} (hWmeas : ∀ n, Measurable (W n)) (hVmeas : Measurable V) (hUmeas : Measurable U)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ W n s) atTop (𝓝 (V s)))
    (hbound : ∀ᵐ s ∂μ, (∀ n, |W n s| ≤ U s) ∧ |V s| ≤ U s)
    (hUfin : ∫⁻ s, ‖U s‖ₑ ^ 2 ∂μ < ∞) :
    Tendsto (fun n ↦ ∫⁻ s, ‖W n s - V s‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  let bound : ℝ≥0 → ℝ≥0∞ := fun s ↦ 4 * ‖U s‖ₑ ^ 2
  have hF_meas : ∀ n, AEMeasurable (fun s ↦ ‖W n s - V s‖ₑ ^ 2) μ := fun n ↦
    ((((hWmeas n).sub hVmeas).enorm).pow_const 2).aemeasurable
  have h_bound : ∀ n, (fun s ↦ ‖W n s - V s‖ₑ ^ 2) ≤ᵐ[μ] bound := by
    intro n
    filter_upwards [hbound] with s hs
    have hUnonneg : 0 ≤ U s := le_trans (abs_nonneg (W 0 s)) (hs.1 0)
    have hle2 : |W n s - V s| ≤ 2 * U s := by
      calc |W n s - V s| ≤ |W n s| + |V s| := abs_sub _ _
        _ ≤ U s + U s := add_le_add (hs.1 n) hs.2
        _ = 2 * U s := by ring
    have h1 : ‖W n s - V s‖ₑ ≤ 2 * ‖U s‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hUnonneg]
      calc ENNReal.ofReal |W n s - V s| ≤ ENNReal.ofReal (2 * U s) :=
            ENNReal.ofReal_le_ofReal hle2
        _ = ENNReal.ofReal 2 * ENNReal.ofReal (U s) := ENNReal.ofReal_mul (by norm_num)
        _ = 2 * ENNReal.ofReal (U s) := by norm_num
    calc ‖W n s - V s‖ₑ ^ 2 ≤ (2 * ‖U s‖ₑ) ^ 2 := pow_le_pow_left' h1 2
      _ = 4 * ‖U s‖ₑ ^ 2 := by rw [mul_pow]; norm_num
  have h_fin : ∫⁻ s, bound s ∂μ ≠ ∞ := by
    have hcongr : ∫⁻ s, bound s ∂μ = 4 * ∫⁻ s, ‖U s‖ₑ ^ 2 ∂μ := by
      simp only [bound]
      exact lintegral_const_mul 4 (hUmeas.enorm.pow_const 2)
    rw [hcongr]
    exact ENNReal.mul_ne_top (by norm_num) (ne_of_lt hUfin)
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ ‖W n s - V s‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hlim] with s hs
    have hsub : Tendsto (fun n ↦ W n s - V s) atTop (𝓝 0) := by
      simpa using hs.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ V s) atTop (𝓝 (V s)))
    have habs : Tendsto (fun n ↦ |W n s - V s|) atTop (𝓝 0) := by
      simpa using hsub.abs
    have hreal : Tendsto (fun n ↦ |W n s - V s| ^ 2) atTop (𝓝 0) := by
      simpa using habs.pow 2
    have hENN : Tendsto (fun n ↦ ENNReal.ofReal (|W n s - V s| ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hsquare : (fun n ↦ ‖W n s - V s‖ₑ ^ 2) =
        fun n ↦ ENNReal.ofReal (|W n s - V s| ^ 2) := by
      funext n
      exact enorm_sq_eq _
    rw [hsquare]
    exact hENN
  simpa using tendsto_lintegral_of_dominated_convergence' bound hF_meas h_bound h_fin h_lim

/-- Dominated convergence for the extended norm on an arbitrary measure. -/
private lemma tendsto_lintegral_enorm_sub_zero {W : ℕ → ℝ≥0 → ℝ} {V U : ℝ≥0 → ℝ}
    {μ : Measure ℝ≥0} (hWmeas : ∀ n, Measurable (W n)) (hVmeas : Measurable V) (hUmeas : Measurable U)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ W n s) atTop (𝓝 (V s)))
    (hbound : ∀ᵐ s ∂μ, (∀ n, |W n s| ≤ U s) ∧ |V s| ≤ U s)
    (hUfin : ∫⁻ s, ‖U s‖ₑ ∂μ < ∞) :
    Tendsto (fun n ↦ ∫⁻ s, ‖W n s - V s‖ₑ ∂μ) atTop (𝓝 0) := by
  let bound : ℝ≥0 → ℝ≥0∞ := fun s ↦ 2 * ‖U s‖ₑ
  have hF_meas : ∀ n, AEMeasurable (fun s ↦ ‖W n s - V s‖ₑ) μ := fun n ↦
    (((hWmeas n).sub hVmeas).enorm).aemeasurable
  have h_bound : ∀ n, (fun s ↦ ‖W n s - V s‖ₑ) ≤ᵐ[μ] bound := by
    intro n
    filter_upwards [hbound] with s hs
    have hUnonneg : 0 ≤ U s := le_trans (abs_nonneg (W 0 s)) (hs.1 0)
    have hle2 : |W n s - V s| ≤ 2 * U s := by
      calc |W n s - V s| ≤ |W n s| + |V s| := abs_sub _ _
        _ ≤ U s + U s := add_le_add (hs.1 n) hs.2
        _ = 2 * U s := by ring
    have h1 : ‖W n s - V s‖ₑ ≤ 2 * ‖U s‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hUnonneg]
      calc ENNReal.ofReal |W n s - V s| ≤ ENNReal.ofReal (2 * U s) :=
            ENNReal.ofReal_le_ofReal hle2
        _ = ENNReal.ofReal 2 * ENNReal.ofReal (U s) := ENNReal.ofReal_mul (by norm_num)
        _ = 2 * ENNReal.ofReal (U s) := by norm_num
    simpa only [bound] using h1
  have h_fin : ∫⁻ s, bound s ∂μ ≠ ∞ := by
    have hcongr : ∫⁻ s, bound s ∂μ = 2 * ∫⁻ s, ‖U s‖ₑ ∂μ := by
      simp only [bound]
      exact lintegral_const_mul 2 hUmeas.enorm
    rw [hcongr]
    exact ENNReal.mul_ne_top (by norm_num) (ne_of_lt hUfin)
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ ‖W n s - V s‖ₑ) atTop (𝓝 0) := by
    filter_upwards [hlim] with s hs
    have hsub : Tendsto (fun n ↦ W n s - V s) atTop (𝓝 0) := by
      simpa using hs.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ V s) atTop (𝓝 (V s)))
    have habs : Tendsto (fun n ↦ |W n s - V s|) atTop (𝓝 0) := by
      simpa using hsub.abs
    have hENN : Tendsto (fun n ↦ ENNReal.ofReal |W n s - V s|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp habs
    have hEq : (fun n ↦ ‖W n s - V s‖ₑ) = fun n ↦ ENNReal.ofReal |W n s - V s| := by
      funext n
      exact Real.enorm_eq_ofReal_abs _
    rw [hEq]
    exact hENN
  simpa using tendsto_lintegral_of_dominated_convergence' bound hF_meas h_bound h_fin h_lim

/-! ### Reduction to martingale and finite-variation error estimates -/

/-- [kallenberg2021], Corollary 18.13: If `X = M + A`, `V` and `W n` are in `L(X)`, `Y` and `Z n`
are versions of `V · X` and `W n · X`, and `∫_0^t (W n - V)² d[M]` and `∫_0^t |W n - V| |dA|` tend
to `0` in probability, then `(Z n - Y)^*_t` tends to `0` in probability. -/
theorem tendstoInMeasure_runningSup_integral_of_error {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    {Y : ℝ≥0 → Ω → ℝ} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hVmem : IsSemimartingaleIntegrand 𝓕 P X V) (hWmem : ∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n))
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) (hZ : ∀ n, IsSemimartingaleIntegral 𝓕 P X (W n) (Z n))
    (t : ℝ≥0)
    (hM : TendstoInMeasure P
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2)
        (covariation 𝓕 P M M) t) atTop (fun _ ↦ 0))
    (hA : TendstoInMeasure P
      (fun n ↦ fun ω ↦ ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
  have hV : IsStronglyProgressive 𝓕 V := by
    rcases hVmem with ⟨M', A', -, hMV', -⟩
    exact hMV'.isStronglyProgressive
  have hW : ∀ n, IsStronglyProgressive 𝓕 (W n) := fun n ↦ by
    rcases hWmem n with ⟨M', A', -, hMW', -⟩
    exact hMW'.isStronglyProgressive
  have hMlc := hX.isContinuousLocalMartingale
  have hQcov : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hMlc hMlc).1
  have hVM_A := (isSemimartingaleIntegrand_iff h𝓕 hX hQcov hV).1.mp hVmem
  have hWM_A : ∀ n, IsMartingaleIntegrand 𝓕 P M (W n) ∧ IsVariationIntegrand 𝓕 P A (W n) := fun n ↦
    (isSemimartingaleIntegrand_iff h𝓕 hX hQcov (hW n)).1.mp (hWmem n)
  -- Chosen stochastic integrals of `V` and `W n` with respect to `M`.
  obtain ⟨I_V, hI_V, -⟩ := exists_isStochasticIntegral h𝓕 hMlc hVM_A.1
  have hI_W_ex : ∀ n, ∃ I : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P M (W n) I := fun n ↦ by
    obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hMlc (hWM_A n).1
    exact ⟨I, hI⟩
  choose I_W hI_W_spec using hI_W_ex
  -- Versions of the integrals `Y` and `Z n` using the fixed decomposition.
  have hYind : Indistinguishable P Y
      (fun t ω ↦ I_V t ω + finiteVariationIntegral V A t ω) := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI_V hVM_A.2 ?_).mp hY
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hZind : ∀ n, Indistinguishable P (Z n)
      (fun t ω ↦ I_W n t ω + finiteVariationIntegral (W n) A t ω) := by
    intro n
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX (hI_W_spec n) (hWM_A n).2 ?_).mp (hZ n)
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  -- Linearity of the stochastic integral in the integrand.
  have hJ : ∀ n, IsStochasticIntegral 𝓕 P M (fun s ω ↦ W n s ω - V s ω)
      (fun s ω ↦ I_W n s ω - I_V s ω) := by
    intro n
    have hlin := isStochasticIntegral_linear_integrand h𝓕 (hI_W_spec n) hI_V 1 (-1)
    simpa [sub_eq_add_neg] using hlin
  -- Linearity of the finite-variation integral in the integrand.
  have hFdiff : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      finiteVariationIntegral (fun s ω ↦ W n s ω - V s ω) A t ω =
        finiteVariationIntegral (W n) A t ω - finiteVariationIntegral V A t ω := by
    intro n
    filter_upwards [hX.hasLocallyFiniteVariation, hX.continuous_variation,
      (hWM_A n).2.lt_top, hVM_A.2.lt_top] with ω hvar hcont hWnfin hVfin
    intro t
    have hrcA : IsRightContinuous fun s ↦ A s ω := hcont.isRightContinuous
    have hWmeas : Measurable fun s : ℝ≥0 ↦ W n s ω :=
      measurable_section_of_isStronglyProgressive (hW n) ω
    have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      measurable_section_of_isStronglyProgressive hV ω
    have hWint : IntegrableOn (fun s ↦ W n s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ A s ω) :=
      ⟨hWmeas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hWnfin t⟩
    have hVint : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ A s ω) :=
      ⟨hVmeas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hVfin t⟩
    simp only [finiteVariationIntegral]
    exact pathIntegral_sub hvar hrcA hWint hVint
  -- Rewrite `Z n - Y` as a stochastic integral plus a finite-variation integral.
  have hZY : ∀ n, Indistinguishable P (fun s ω ↦ Z n s ω - Y s ω)
      (fun s ω ↦ (I_W n s ω - I_V s ω) +
        finiteVariationIntegral (fun r ω ↦ W n r ω - V r ω) A s ω) := by
    intro n
    have h1 : Indistinguishable P (fun s ω ↦ Z n s ω - Y s ω)
        (fun s ω ↦ (I_W n s ω + finiteVariationIntegral (W n) A s ω) -
          (I_V s ω + finiteVariationIntegral V A s ω)) :=
      (hZind n).fun_comp₂ hYind (fun a b ↦ a - b)
    refine h1.trans ?_
    filter_upwards [hFdiff n] with ω hω
    intro s
    rw [hω s]
    ring
  -- The stochastic-integral part converges to `0` by Lemma 18.12.
  have hMart : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ I_W n s ω - I_V s ω) t) atTop (fun _ ↦ 0) := by
    have hQ : ∀ n : ℕ, IsCovariation 𝓕 P M M (covariation 𝓕 P M M) := fun _ ↦ hQcov
    have hiff := tendstoInMeasure_runningSup_integral_martingale_iff h𝓕 hJ hQ t
    exact hiff.mpr hM
  -- The finite-variation part is bounded by its total variation integral.
  have hVar : TendstoInMeasure P
      (fun n ↦ runningSup
        (fun s ω ↦ finiteVariationIntegral (fun r ω ↦ W n r ω - V r ω) A s ω) t)
      atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le ?_ hA
    intro n
    have hDA : IsVariationIntegrand 𝓕 P A (fun s ω ↦ W n s ω - V s ω) :=
      isVariationIntegrand_sub (hWM_A n).2 hVM_A.2
    filter_upwards [hX.hasLocallyFiniteVariation, hX.continuous_variation, hDA.lt_top] with
      ω hvar hcont hDfin
    have hrcA : IsRightContinuous fun s ↦ A s ω := hcont.isRightContinuous
    have hWmeas : Measurable fun s : ℝ≥0 ↦ W n s ω :=
      measurable_section_of_isStronglyProgressive (hW n) ω
    have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      measurable_section_of_isStronglyProgressive hV ω
    have hDmeas : Measurable fun s : ℝ≥0 ↦ W n s ω - V s ω := hWmeas.sub hVmeas
    have hDint : IntegrableOn (fun s ↦ W n s ω - V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ A s ω) :=
      ⟨hDmeas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hDfin t⟩
    exact iSup_enorm_pathIntegral_le hvar hrcA hDint
  -- Combine the two error estimates.
  have hsum : TendstoInMeasure P
      (fun n ω ↦ runningSup (fun s ω ↦ I_W n s ω - I_V s ω) t ω +
        runningSup (fun s ω ↦ finiteVariationIntegral (fun r ω ↦ W n r ω - V r ω) A s ω) t ω)
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_add hMart hVar
  refine tendstoInMeasure_zero_of_le ?_ hsum
  intro n
  filter_upwards [hZY n] with ω hω
  calc runningSup (fun s ω ↦ Z n s ω - Y s ω) t ω
      = runningSup (fun s ω ↦ (I_W n s ω - I_V s ω) +
          finiteVariationIntegral (fun r ω ↦ W n r ω - V r ω) A s ω) t ω := by
        refine runningSup_congr fun s ↦ ?_
        exact hω s
    _ ≤ runningSup (fun s ω ↦ I_W n s ω - I_V s ω) t ω +
          runningSup (fun s ω ↦ finiteVariationIntegral (fun r ω ↦ W n r ω - V r ω) A s ω) t ω :=
        runningSup_add_le _ _ t ω

/-! ### The statements -/

/-- [kallenberg2021], Corollary 18.13, under the natural weaker hypothesis: almost surely, `W n → V`
and `|W n| ≤ U` almost everywhere for `d[M] + |dA|`, where `X = M + A` is the canonical
decomposition. Convergence almost surely at each fixed time would not be enough. -/
theorem tendstoInMeasure_runningSup_integral_of_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A U V : ℝ≥0 → Ω → ℝ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsStronglyProgressive 𝓕 V) (hW : ∀ n, IsStronglyProgressive 𝓕 (W n))
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)))
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, ∀ n, |W n s ω| ≤ U s ω) :
    IsSemimartingaleIntegrand 𝓕 P X V ∧ (∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (Z : ℕ → ℝ≥0 → Ω → ℝ), IsSemimartingaleIntegral 𝓕 P X V Y →
        (∀ n, IsSemimartingaleIntegral 𝓕 P X (W n) (Z n)) →
          ∀ t, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
  -- Memberships of `W n` and `V` in `L(X)`.
  have hWmem : ∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n) := by
    intro n
    refine isSemimartingaleIntegrand_of_ae_bound h𝓕 hX hU (hW n) ?_
    filter_upwards [hbound] with ω hω
    filter_upwards [hω] with s hs
    exact hs n
  have hVbound : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, |V s ω| ≤ U s ω := by
    filter_upwards [hlim, hbound] with ω hlimω hboundω
    filter_upwards [hlimω, hboundω] with s hslim hsbound
    exact le_of_tendsto' hslim.abs hsbound
  have hVmem : IsSemimartingaleIntegrand 𝓕 P X V :=
    isSemimartingaleIntegrand_of_ae_bound h𝓕 hX hU hV hVbound
  refine ⟨hVmem, hWmem, ?_⟩
  intro Y Z hY hZ t
  -- The two integral errors converge to `0` almost surely, hence in probability.
  let Q : ℝ≥0 → Ω → ℝ := fun r ω ↦ covariation 𝓕 P M M r ω
  have hQcov : IsCovariation 𝓕 P M M Q :=
    (isCovariation_covariation h𝓕 hX.isContinuousLocalMartingale
      hX.isContinuousLocalMartingale).1
  have hUprog : IsStronglyProgressive 𝓕 U := by
    rcases hU with ⟨M', A', -, hMU', -⟩
    exact hMU'.isStronglyProgressive
  have hUM_A := (isSemimartingaleIntegrand_iff h𝓕 hX hQcov hUprog).1.mp hU
  have hM_meas : ∀ n, AEMeasurable
      (fun ω ↦ increasingIntegral (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) Q t ω) P := by
    intro n
    have hDprog : IsStronglyProgressive 𝓕 (fun s ω ↦ W n s ω - V s ω) :=
      fun i ↦ (hW n i).sub (hV i)
    have hcont_sq : Continuous fun x : ℝ ↦ ENNReal.ofReal (|x| ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hsqprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) := by
      have hfun : (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) =
          (fun s ω ↦ ENNReal.ofReal (|W n s ω - V s ω| ^ 2)) := by
        funext s ω
        exact enorm_sq_eq _
      rw [hfun]
      exact fun i ↦ hcont_sq.comp_stronglyMeasurable (hDprog i)
    have hQad : Adapted 𝓕 Q :=
      (stronglyAdapted_of_isCovariation hX.isContinuousLocalMartingale.stronglyAdapted
        hX.isContinuousLocalMartingale.stronglyAdapted hQcov).adapted
    have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_covariation h𝓕 hX.isContinuousLocalMartingale
    have hQcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Q t ω := hQcov.continuous
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQcont hsqprog).1 t
    have h' : Measurable[𝓕 t]
        (fun ω ↦ increasingIntegral (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) Q t ω) := h
    exact (h'.mono (𝓕.le t) le_rfl).aemeasurable
  have hA_meas : ∀ n, AEMeasurable
      (fun ω ↦ ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω)) P := by
    intro n
    have hDprog : IsStronglyProgressive 𝓕 (fun s ω ↦ W n s ω - V s ω) :=
      fun i ↦ (hW n i).sub (hV i)
    have hnprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖W n s ω - V s ω‖ₑ) :=
      fun i ↦ continuous_enorm.comp_stronglyMeasurable (hDprog i)
    have hAvar_ad : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t :=
      adapted_pathVariation_of_ae_continuous h𝓕 hX.adapted_variation hX.continuous_variation
    have hAvar_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ pathVariation (fun s ↦ A s ω) t := by
      filter_upwards [hX.hasLocallyFiniteVariation] with ω hω
      exact monotone_pathVariation hω
    have hAvar_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ pathVariation (fun s ↦ A s ω) t := by
      filter_upwards [hX.hasLocallyFiniteVariation, hX.continuous_variation] with ω hω hc
      exact continuous_pathVariation hω hc
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hAvar_ad hAvar_mono hAvar_cont hnprog).1 t
    have h' : Measurable[𝓕 t]
        (fun ω ↦ ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ
          ∂pathVariationMeasure (fun s ↦ A s ω)) := by
      simpa [increasingIntegral, pathVariationMeasure] using h
    exact (h'.mono (𝓕.le t) le_rfl).aemeasurable
  have h_limM : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) Q t ω) atTop (𝓝 0) := by
    filter_upwards [hlim, hbound, hUM_A.1.lt_top] with ω hlimω hboundω hUfin
    have hlim_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hlimω)
    have hbound_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hboundω)
    have hVboundω : ∀ᵐ s ∂ integratorMeasure 𝓕 P M A ω, |V s ω| ≤ U s ω := by
      filter_upwards [hlimω, hboundω] with s hslim hsbound
      exact le_of_tendsto' hslim.abs hsbound
    have hVbound_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hVboundω)
    let μM : Measure ℝ≥0 := (pathMeasure (fun r ↦ covariation 𝓕 P M M r ω)).restrict (Set.Ioc 0 t)
    have hlimM : ∀ᵐ s ∂ μM, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)) :=
      ae_restrict_of_ae hlim_split.1
    have hboundM : ∀ᵐ s ∂ μM, (∀ n, |W n s ω| ≤ U s ω) ∧ |V s ω| ≤ U s ω := by
      filter_upwards [ae_restrict_of_ae hbound_split.1, ae_restrict_of_ae hVbound_split.1] with s h1 h2
      exact ⟨h1, h2⟩
    have hUfinM : ∫⁻ s, ‖U s ω‖ₑ ^ 2 ∂ μM < ∞ := by
      simpa [μM, increasingIntegral] using hUfin t
    have hWmeas : ∀ n, Measurable fun s : ℝ≥0 ↦ W n s ω :=
      fun n ↦ measurable_section_of_isStronglyProgressive (hW n) ω
    have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      measurable_section_of_isStronglyProgressive hV ω
    have hUmeas : Measurable fun s : ℝ≥0 ↦ U s ω :=
      measurable_section_of_isStronglyProgressive hUprog ω
    have hconv := tendsto_lintegral_sq_enorm_sub_zero hWmeas hVmeas hUmeas hlimM hboundM hUfinM
    simpa [μM, Q, increasingIntegral] using hconv
  have h_limA : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω)) atTop (𝓝 0) := by
    filter_upwards [hlim, hbound, hUM_A.2.lt_top] with ω hlimω hboundω hUfin
    have hlim_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hlimω)
    have hbound_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hboundω)
    have hVboundω : ∀ᵐ s ∂ integratorMeasure 𝓕 P M A ω, |V s ω| ≤ U s ω := by
      filter_upwards [hlimω, hboundω] with s hslim hsbound
      exact le_of_tendsto' hslim.abs hsbound
    have hVbound_split := ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hVboundω)
    let μA : Measure ℝ≥0 := (pathVariationMeasure (fun r ↦ A r ω)).restrict (Set.Ioc 0 t)
    have hlimA : ∀ᵐ s ∂ μA, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)) :=
      ae_restrict_of_ae hlim_split.2
    have hboundA : ∀ᵐ s ∂ μA, (∀ n, |W n s ω| ≤ U s ω) ∧ |V s ω| ≤ U s ω := by
      filter_upwards [ae_restrict_of_ae hbound_split.2, ae_restrict_of_ae hVbound_split.2] with s h1 h2
      exact ⟨h1, h2⟩
    have hUfinA : ∫⁻ s, ‖U s ω‖ₑ ∂ μA < ∞ := by
      simpa [μA] using hUfin t
    have hWmeas : ∀ n, Measurable fun s : ℝ≥0 ↦ W n s ω :=
      fun n ↦ measurable_section_of_isStronglyProgressive (hW n) ω
    have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      measurable_section_of_isStronglyProgressive hV ω
    have hUmeas : Measurable fun s : ℝ≥0 ↦ U s ω :=
      measurable_section_of_isStronglyProgressive hUprog ω
    have hconv := tendsto_lintegral_enorm_sub_zero hWmeas hVmeas hUmeas hlimA hboundA hUfinA
    simpa [μA] using hconv
  have hM : TendstoInMeasure P
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω - V s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_of_ae hM_meas h_limM
  have hA : TendstoInMeasure P
      (fun n ↦ fun ω ↦ ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_of_ae hA_meas h_limA
  exact tendstoInMeasure_runningSup_integral_of_error h𝓕 hX hVmem hWmem hY hZ t
    (by simpa [Q] using hM) hA

/-- [kallenberg2021], Corollary 18.13: let `U` be in `L(X)`, and let `W n` and `V` be progressive
processes such that, outside one null set, `W n → V` and `|W n| ≤ U` at all times. Then `W n` and
`V` are in `L(X)`, and `(W n · X - V · X)*_t → 0` in probability for every `t`. The book assumes
that `W n` and `V` are in `L(X)`. -/
theorem tendstoInMeasure_runningSup_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X U V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsStronglyProgressive 𝓕 V) (hW : ∀ n, IsStronglyProgressive 𝓕 (W n))
    (hlim : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)))
    (hbound : ∀ᵐ ω ∂P, ∀ n s, |W n s ω| ≤ U s ω) :
    IsSemimartingaleIntegrand 𝓕 P X V ∧ (∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (Z : ℕ → ℝ≥0 → Ω → ℝ), IsSemimartingaleIntegral 𝓕 P X V Y →
        (∀ n, IsSemimartingaleIntegral 𝓕 P X (W n) (Z n)) →
          ∀ t, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
  obtain ⟨M, A, hX, hMU, hAU⟩ := hU
  have hlim_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)) := by
    filter_upwards [hlim] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hbound_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      ∀ n, |W n s ω| ≤ U s ω := by
    filter_upwards [hbound] with ω hω
    exact ae_of_all _ fun s n ↦ hω n s
  exact tendstoInMeasure_runningSup_integral_of_ae h𝓕 hX ⟨M, A, hX, hMU, hAU⟩ hV hW hlim_ae hbound_ae

end Kallenberg.Internal.StochasticCalculus
