/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.GronwallInequality
public import Kallenberg.Internal.StochasticEquations.DiffusionModulusCondition
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.OccupationDensity
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Local time at 0 of a difference of solutions; weak comparison

Used for the statements of `Kallenberg.StochasticEquations.PathwiseComparison`.

The difference `D` of two solutions of real equations with the same coefficient `σ` has local time
`0` at the level `0`, by the occupation formula. So Tanaka's formula writes `D⁺` as `D⁺_0`, plus a
continuous local martingale, plus `∫ 1{D > 0} dA`, where `A` is the part of finite variation of `D`.
If the last integral is at most `K ∫ D⁺ ds`, the lemma of Gronwall, after localization, gives
`D⁺ = 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal isFiniteMeasureOnCompacts_lebesgueNNReal

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### The local time at the level `0` -/

/-- Step for [kallenberg2021], proof of Theorem 33.3: let `Y` be a continuous semi-martingale with
`d[Y] = q² ds`, where `|q_s| ≤ w(σ, |Y_s|)` and the modulus of continuity `w(σ, ·)` satisfies the
condition (9). Then, for every regular version of the local times of `Y`, the local time at `0` is
almost surely `0` at all times. -/
theorem localTime_zero_eq_zero_of_hasDivergentModulus (h𝓕 : 𝓕.IsCompleteFor P) {σ : ℝ → ℝ} (hσ : HasDivergentModulus σ)
    {Y q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} (hqm : ∀ᵐ ω ∂P, Measurable fun s ↦ q s ω)
    (hqi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ q s ω ^ 2) (Set.Ioc 0 t) lebesgueNNReal)
    (hq : ∀ᵐ ω ∂P, ∀ s, ‖q s ω‖ₑ ≤ modulusOfContinuityOn Set.univ σ |Y s ω|)
    (hQ : IsSemimartingaleCovariation 𝓕 P Y Y fun t ω ↦ ∫ s in Set.Ioc 0 t, q s ω ^ 2 ∂lebesgueNNReal)
    (hL : IsSemimartingaleLocalTimeField 𝓕 P Y L) : ∀ᵐ ω ∂P, ∀ t, L 0 t ω = 0 := by
  have hwm := measurable_modulusOfContinuityOn_univ σ
  let f : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) 1).indicator fun x ↦ (modulusOfContinuityOn Set.univ σ x)⁻¹ ^ 2
  have hf : Measurable f := (hwm.inv.pow_const 2).indicator measurableSet_Ioc
  filter_upwards [hqm, hqi, hq, hL.tendstoUniformlyOn_right,
    ae_increasingIntegral_comp_eq_lintegral_mul_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL] with ω hqm hqi hq hr hocc hmono t
  have hL0 : 0 ≤ L 0 t ω := by
    have h := (hmono.1 0).2.1 (zero_le : (0 : ℝ≥0) ≤ t)
    simpa only [(hmono.1 0).1] using h
  by_contra hne
  have hpos : 0 < L 0 t ω := lt_of_le_of_ne hL0 (Ne.symm hne)
  -- the integral of `f` for the occupation density is finite
  have hfin : ∫⁻ x, f x * ENNReal.ofReal (L x t ω) < ∞ := by
    rw [← hocc f hf t, increasingIntegral, pathMeasure_integral_Ioc (fun s ↦ sq_nonneg (q s ω)) hqi, restrict_withDensity measurableSet_Ioc]
    refine lt_of_le_of_lt (lintegral_withDensity_le_lintegral_mul _ (hqm.pow_const 2).ennreal_ofReal _) ?_
    have hle (s : ℝ≥0) : ((fun s ↦ ENNReal.ofReal (q s ω ^ 2)) * fun s ↦ f (Y s ω)) s ≤ 1 := by
      rw [Pi.mul_apply]
      by_cases hY : Y s ω ∈ Set.Ioc (0 : ℝ) 1
      · have h1 : ENNReal.ofReal (q s ω ^ 2) = ‖q s ω‖ₑ ^ 2 := by
          rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
        have h2 := hq s
        rw [abs_of_pos hY.1] at h2
        simp only [f, Set.indicator_of_mem hY]
        rw [h1, ← mul_pow, ← div_eq_mul_inv]
        exact pow_le_one₀ zero_le ((ENNReal.div_le_div_right h2 _).trans ENNReal.div_self_le_one)
      · simp only [f, Set.indicator_of_notMem hY, mul_zero, zero_le]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_one, Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  -- by right-continuity in the level it is infinite
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), L 0 t ω / 2 < L x t ω :=
    ((hr 0 t).tendsto_at (Set.mem_Iic.2 le_rfl)).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hε : 0 < min u 1 := lt_min hu one_pos
  have hle : ENNReal.ofReal (L 0 t ω / 2) * ∫⁻ x in Set.Ioc 0 (min u 1), (modulusOfContinuityOn Set.univ σ x)⁻¹ ^ 2 ≤
      ∫⁻ x, f x * ENNReal.ofReal (L x t ω) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_).trans (setLIntegral_le_lintegral (Set.Ioc 0 (min u 1)) _)
    have hx1 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
    have hx2 : L 0 t ω / 2 < L x t ω := hsub ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    simp only [f, Set.indicator_of_mem hx1]
    rw [mul_comm]
    gcongr
  rw [hσ _ hε, ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos hpos)).ne'] at hle
  exact absurd hfin (not_lt.2 hle)

/-! ### Gronwall's lemma with a local martingale -/

/-- A nonnegative continuous adapted process `Z` with `Z_t ≤ N_t + K ∫_0^t Z_s ds` at all times, for
a continuous local martingale `N` with `N_0 = 0`, is almost surely `0`. The martingale property is
only used for `N` stopped at times where it is bounded. -/
theorem ae_forall_eq_zero_of_le_add_mul_integral (h𝓕 : 𝓕.IsCompleteFor P) {Z N : ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hZa : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZ0 : ∀ t ω, 0 ≤ Z t ω)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω ≤ N t ω + K * ∫ s in Set.Ioc 0 t, Z s ω ∂lebesgueNNReal) : ∀ᵐ ω ∂P, ∀ t, Z t ω = 0 := by
  obtain ⟨τ, hτ, hmart⟩ := exists_isLocalizingSequence_bounded h𝓕 hN
  have key (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, stoppedProcess Z (τ n) t ω = 0 := by
    obtain ⟨hMn, C, hC⟩ := hmart n
    let W : ℝ≥0 → Ω → ℝ := stoppedProcess Z (τ n)
    let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω
    have hWc (ω : Ω) : Continuous fun t ↦ W t ω := Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (hZc ω) (τ n)
    have hW0 (t : ℝ≥0) (ω : Ω) : 0 ≤ W t ω := hZ0 _ _
    have hWm (t : ℝ≥0) : StronglyMeasurable (W t) :=
      (hZa.stronglyMeasurable_stoppedProcess hZc (hτ.isStoppingTime n) t)
    have hWi (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ W s ω) (Set.Ioc 0 t) lebesgueNNReal :=
      ((hWc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    -- the inequality for the stopped processes
    have hineq : ∀ᵐ ω ∂P, ∀ t, W t ω ≤ R t ω + K * ∫ s in Set.Ioc 0 t, W s ω ∂lebesgueNNReal := by
      filter_upwards [h, hN0] with ω hω hω0 t
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (min (t : WithTop ℝ≥0) (τ n ω)).untopA := ⟨_, rfl⟩
      have hrmin : (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ n ω) := by
        rw [hr, Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
      have hrt : r ≤ t := WithTop.coe_le_coe.1 (hrmin.le.trans (min_le_left _ _))
      have hrτ : (r : WithTop ℝ≥0) ≤ τ n ω := hrmin.le.trans (min_le_right _ _)
      have h1 : W t ω = Z r ω := by
        rw [hr]
        rfl
      have h2 : R t ω = N r ω := by
        change N (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω - N 0 ω = N r ω
        rw [← hr, hω0, sub_zero]
      have h3 : ∫ s in Set.Ioc 0 r, Z s ω ∂lebesgueNNReal = ∫ s in Set.Ioc 0 r, W s ω ∂lebesgueNNReal :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs.2).trans hrτ)).symm
      have h4 : ∫ s in Set.Ioc 0 r, W s ω ∂lebesgueNNReal ≤ ∫ s in Set.Ioc 0 t, W s ω ∂lebesgueNNReal :=
        setIntegral_mono_set (hWi ω t) (.of_forall fun s ↦ hW0 s ω) (Set.Ioc_subset_Ioc_right hrt).eventuallyLE
      rw [h1, h2]
      refine (hω r).trans ?_
      rw [h3]
      gcongr
    -- the stopped process is bounded on bounded intervals
    have hbound : ∀ᵐ ω ∂P, ∀ t, W t ω ≤ C * Real.exp (K * t) := by
      filter_upwards [hineq, hC] with ω h1 h2 t
      exact le_mul_exp_of_le_add_mul_integral (hWc ω) hK
        (fun s ↦ (h1 s).trans (by gcongr; exact (le_abs_self _).trans (h2 s))) t
    have hC0 : 0 ≤ C := by
      obtain ⟨ω, hω⟩ := hC.exists
      exact (abs_nonneg _).trans (hω 0)
    have hbound' : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ s ≤ T, ‖W s ω‖ ≤ C * Real.exp (K * T) := by
      filter_upwards [hbound] with ω hω T s hs
      rw [Real.norm_of_nonneg (hW0 s ω)]
      refine (hω s).trans ?_
      gcongr
    have hWint (t : ℝ≥0) : Integrable (W t) P :=
      Integrable.of_bound (hWm t).aestronglyMeasurable (C * Real.exp (K * t)) (hbound'.mono fun ω hω ↦ hω t t le_rfl)
    let g : ℝ≥0 → ℝ := fun t ↦ ∫ ω, W t ω ∂P
    have hgc : Continuous g := by
      refine continuous_iff_continuousAt.2 fun t ↦ ?_
      refine continuousAt_of_dominated (bound := fun _ ↦ C * Real.exp (K * ((t + 1 : ℝ≥0) : ℝ)))
        (.of_forall fun s ↦ (hWm s).aestronglyMeasurable) ?_ (integrable_const _) (.of_forall fun ω ↦ (hWc ω).continuousAt)
      filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
      exact hbound'.mono fun ω hω ↦ hω (t + 1) s (le_of_lt hs)
    have hprod (t : ℝ≥0) : Integrable (Function.uncurry fun ω s ↦ W s ω) (P.prod (lebesgueNNReal.restrict (Set.Ioc 0 t))) := by
      have hsm : StronglyMeasurable (Function.uncurry fun ω s ↦ W s ω) :=
        (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hWc hWm).comp_measurable measurable_swap
      refine (integrable_prod_iff hsm.aestronglyMeasurable).2 ⟨.of_forall fun ω ↦ hWi ω t, ?_⟩
      refine Integrable.of_bound (C := C * Real.exp (K * t) * (lebesgueNNReal (Set.Ioc 0 t)).toReal)
        hsm.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hbound'] with ω hω
      refine norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Set.Ioc_subset_Icc_self))
        fun s hs ↦ ?_
      rw [norm_norm]
      exact hω t s hs.2
    have hRint (t : ℝ≥0) : ∫ ω, R t ω ∂P = 0 := by
      have h1 := hMn.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h1
      rw [← h1]
      simp [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
    have hRi (t : ℝ≥0) : Integrable (R t) P := hMn.integrable t
    have hIi (t : ℝ≥0) : Integrable (fun ω ↦ K * ∫ s in Set.Ioc 0 t, W s ω ∂lebesgueNNReal) P :=
      (hprod t).integral_prod_left.const_mul K
    have hgle (t : ℝ≥0) : g t ≤ 0 + K * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
      have h1 : ∫ ω, W t ω ∂P ≤ ∫ ω, (R t ω + K * ∫ s in Set.Ioc 0 t, W s ω ∂lebesgueNNReal) ∂P :=
        integral_mono_ae (hWint t) ((hRi t).add (hIi t)) (hineq.mono fun ω hω ↦ hω t)
      rw [integral_add (hRi t) (hIi t), hRint, integral_const_mul,
        integral_integral_swap (hprod t)] at h1
      exact h1
    have hg0 : g t ≤ 0 := by
      simpa using le_mul_exp_of_le_add_mul_integral hgc hK hgle t
    have hz : ∫ ω, W t ω ∂P = 0 := le_antisymm hg0 (integral_nonneg (hW0 t))
    exact (integral_eq_zero_iff_of_nonneg (hW0 t) (hWint t)).1 hz
  have hdense : ∀ᵐ ω ∂P, ∀ (n k : ℕ), stoppedProcess Z (τ n) (TopologicalSpace.denseSeq ℝ≥0 k) ω = 0 :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ key n _
  filter_upwards [hdense, hτ.tendsto_top] with ω hω hωτ
  have hk (k : ℕ) : Z (TopologicalSpace.denseSeq ℝ≥0 k) ω = 0 := by
    obtain ⟨n, hn⟩ := (hωτ.eventually (lt_mem_nhds (WithTop.coe_lt_top (TopologicalSpace.denseSeq ℝ≥0 k)))).exists
    rw [← hω n k, stoppedProcess_eq_of_le hn.le]
  have heq : (fun t ↦ Z t ω) = fun _ ↦ 0 :=
    Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hZc ω) continuous_const (by
      rintro _ ⟨k, rfl⟩
      exact hk k)
  exact fun t ↦ congrFun heq t

/-! ### Tanaka's formula for the positive part -/

/-- Used for [kallenberg2021], Theorem 33.5; a case of [kallenberg2021], Theorem 29.5 (ii) for the
function `x⁺`: let `D = M + ∫ β ds` be a continuous semi-martingale, with local time `L` at `0`.
Then `D⁺_t = D⁺_0 + N_t + ∫_0^t 1{D_s > 0} β_s ds + L_t / 2` for some continuous local martingale
`N` with `N_0 = 0`. -/
theorem exists_posPart_eq_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) {D M β L : ℝ≥0 → Ω → ℝ}
    (hβ : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ β s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hD : IsContinuousSemimartingaleDecomposition 𝓕 P D M fun t ω ↦ ∫ s in Set.Ioc 0 t, β s ω ∂lebesgueNNReal)
    (hL : IsSemimartingaleLocalTime 𝓕 P D 0 L) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N ∧ (∀ᵐ ω ∂P, N 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, max (D t ω) 0 = max (D 0 ω) 0 + N t ω +
        ∫ s in Set.Ioc 0 t, {s | 0 < D s ω}.indicator (fun s ↦ β s ω) s ∂lebesgueNNReal + L t ω / 2 := by
  obtain ⟨I, ⟨M', A', V', I₀, hdec, hI₀, hV', hae, hI⟩, hLI⟩ := hL
  have hA := (isContinuousSemimartingaleDecomposition_unique h𝓕 hdec hD).2
  have hM' := hdec.isContinuousLocalMartingale
  refine ⟨fun t ω ↦ 1 / 2 * (I₀ t ω + (M' t ω - M' 0 ω)),
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hI₀.isContinuousLocalMartingale
        (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hM')) _, ?_, ?_⟩
  · filter_upwards [hI₀.zero] with ω hω
    simp [hω]
  filter_upwards [hβ, hA, hae, hI, hLI, hdec.indistinguishable, hdec.hasLocallyFiniteVariation, hdec.continuous_variation, hM'.continuous,
    hI₀.zero] with ω hβ hA hae hI hLI hdecω hlbv hAc hMc hI0 t
  have hDc : Continuous fun t ↦ D t ω := (hMc.add hAc).congr fun t ↦ (hdecω t).symm
  have hApath : (fun s ↦ A' s ω) = fun t ↦ ∫ s in Set.Ioc 0 t, β s ω ∂lebesgueNNReal := funext hA
  have hsm : Measurable Real.leftSign := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hsb (x : ℝ) : ‖Real.leftSign x‖ ≤ 1 := by
    unfold Real.leftSign
    split_ifs <;> simp
  have hsint : IntegrableOn (fun s ↦ Real.leftSign (D s ω - 0) * β s ω) (Set.Ioc 0 t) lebesgueNNReal :=
    Integrable.bdd_mul (c := 1) (hβ t) (hsm.comp (hDc.measurable.sub_const 0)).aestronglyMeasurable (.of_forall fun s ↦ hsb _)
  have h1 : finiteVariationIntegral V' A' t ω = ∫ s in Set.Ioc 0 t, Real.leftSign (D s ω - 0) * β s ω ∂lebesgueNNReal := by
    have hae' : (fun s ↦ V' s ω) =ᵐ[(pathVariationMeasure fun s ↦ A' s ω).restrict (Set.Ioc 0 t)] fun s ↦ Real.leftSign (D s ω - 0) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_mono (Measure.le_add_left le_rfl) hae] with s hs using hs.symm
    rw [finiteVariationIntegral, Kallenberg.Internal.StochasticCalculus.pathIntegral_congr_ae hlbv hAc.isRightContinuous hae', hApath,
      Kallenberg.Internal.BrownianCalculus.pathIntegral_density hβ hsint]
  have h2 : ∫ s in Set.Ioc 0 t, {s | 0 < D s ω}.indicator (fun s ↦ β s ω) s ∂lebesgueNNReal =
      (∫ s in Set.Ioc 0 t, Real.leftSign (D s ω - 0) * β s ω ∂lebesgueNNReal + ∫ s in Set.Ioc 0 t, β s ω ∂lebesgueNNReal) / 2 := by
    rw [← integral_add hsint (hβ t), ← integral_div]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : 0 < D s ω
    · simp [Real.leftSign, hs]
    · simp [Real.leftSign, hs]
  have h3 (x : ℝ) : max x 0 = (|x| + x) / 2 := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
  have h4 := hLI t
  have h5 := hI t
  have h6 := hdecω t
  have h7 := hdecω 0
  have h8 : A' 0 ω = 0 := by rw [hA 0]; simp
  have h9 := hA t
  simp only [sub_zero] at h1 h4
  rw [h1] at h5
  rw [h2, h3, h3]
  simp only [sub_zero]
  linarith

end Processes

/-! ### Real equations -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b b₁ b₂ : ℝ → ℝ} {X X₁ X₂ : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- The coefficient `scalarDiffusion σ` is progressive, for a measurable function `σ`. -/
theorem isProgressiveFunctional_scalarDiffusion (hσ : Measurable σ) : IsProgressiveFunctional (scalarDiffusion σ) := by
  refine isProgressiveFunctional_stateFunctional ?_
  have hc : Continuous fun r : ℝ ↦ (Matrix.of fun _ _ ↦ r : Matrix (Fin 1) (Fin 1) ℝ) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id
  exact hc.comp_stronglyMeasurable (hσ.comp (measurable_pi_apply 0)).stronglyMeasurable

/-- The coefficient `scalarDrift b` is progressive, for a measurable function `b`. -/
theorem isProgressiveFunctional_scalarDrift (hb : Measurable b) : IsProgressiveFunctional (scalarDrift b) :=
  isProgressiveFunctional_stateFunctional
    (Measurable.of_eval fun _ ↦ hb.comp (measurable_pi_apply 0) : Measurable fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ b (x 0)).stronglyMeasurable

/-- Reformulation of [kallenberg2021], formula (1) of Chapter 33: for measurable `σ` and `b`, the
pair `(X, B)` solves the real equation `(σ, b)` iff `B` is a Brownian motion for the
right-continuous and complete filtration `𝓕`, `X` is adapted, `∫_0^t (σ(x_s)² + |b(x_s)|) ds < ∞`,
and `x_t = x_0 + ∫_0^t σ(x_s) dβ_s + ∫_0^t b(x_s) ds` at all times, almost surely, where `x` and `β`
are the coordinates of `X` and `B`. -/
theorem isSDESolution_scalar_iff (hσ : Measurable σ) (hb : Measurable b) :
    IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X ↔
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) ∧ Adapted 𝓕 (fun t ω ↦ X ω t) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, (‖σ (X ω s 0)‖ₑ ^ 2 + ‖b (X ω s 0)‖ₑ) ∂lebesgueNNReal < ∞) ∧
          ∃ J : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ σ (X ω t 0)) J ∧
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X ω t 0 = X ω 0 0 + J t ω + ∫ s in Set.Ioc 0 t, b (X ω s 0) ∂lebesgueNNReal := by
  rw [isSDESolution_iff (isProgressiveFunctional_scalarDiffusion hσ) (isProgressiveFunctional_scalarDrift hb)]
  simp only [scalarDiffusion, scalarDrift, stateFunctional, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply, Fin.isValue]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨J, hJ, h⟩
    exact ⟨J 0 0, hJ, h⟩
  · rintro ⟨J, hJ, h⟩
    exact ⟨fun _ _ ↦ J, hJ, h⟩

/-- For a solution of a real equation, `σ(x)²` and `b(x)` are almost surely locally integrable in
time. -/
theorem ae_integrableOn_of_isSDESolution (hσ : Measurable σ) (hb : Measurable b)
    (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ σ (X ω s 0) ^ 2) (Set.Ioc 0 t) lebesgueNNReal ∧
      IntegrableOn (fun s ↦ b (X ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := by
  filter_upwards [((isSDESolution_scalar_iff hσ hb).1 hX).2.2.2.2.1] with ω hω t
  have hx : Measurable fun s ↦ X ω s 0 := ((continuous_apply 0).comp (X ω).continuous).measurable
  refine ⟨Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top ((hσ.comp hx).pow_const 2)
    (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hω t)), Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (hb.comp hx)
    (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hω t))⟩
  · rw [enorm_pow]
    exact le_self_add
  · exact le_add_self

/-- Step for [kallenberg2021], proof of Theorem 33.3: the difference `D = x₂ - x₁` of two solutions
of real equations `(σ, b₁)` and `(σ, b₂)`, for the same filtration and the same Brownian motion `β`,
is a continuous semi-martingale with the canonical decomposition
`D = (D_0 + ∫ (σ(x₂) - σ(x₁)) dβ) + ∫ (b₂(x₂) - b₁(x₁)) ds`, and `[D] = ∫ (σ(x₂) - σ(x₁))² ds`. -/
theorem exists_decomposition_sub_of_isSDESolution (hσ : Measurable σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁) (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) :
    ∃ J : ℝ≥0 → Ω → ℝ,
      IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ σ (X₂ ω t 0) - σ (X₁ ω t 0)) J ∧
      IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X₂ ω t 0 - X₁ ω t 0) (fun t ω ↦ J t ω + (X₂ ω 0 0 - X₁ ω 0 0))
        (fun t ω ↦ ∫ s in Set.Ioc 0 t, (b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) ∂lebesgueNNReal) ∧
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X₂ ω t 0 - X₁ ω t 0) (fun t ω ↦ X₂ ω t 0 - X₁ ω t 0)
        fun t ω ↦ ∫ s in Set.Ioc 0 t, (σ (X₂ ω s 0) - σ (X₁ ω s 0)) ^ 2 ∂lebesgueNNReal := by
  obtain ⟨hrc, h𝓕, hB, hA₁, -, J₁, hJ₁, h₁⟩ := (isSDESolution_scalar_iff hσ hb₁).1 hX₁
  obtain ⟨-, -, -, hA₂, -, J₂, hJ₂, h₂⟩ := (isSDESolution_scalar_iff hσ hb₂).1 hX₂
  have hi₁ := ae_integrableOn_of_isSDESolution hσ hb₁ hX₁
  have hi₂ := ae_integrableOn_of_isSDESolution hσ hb₂ hX₂
  have hx₁ (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ X₁ ω t 0 := (measurable_pi_apply 0).comp (hA₁ t)
  have hx₂ (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ X₂ ω t 0 := (measurable_pi_apply 0).comp (hA₂ t)
  have hBc := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB
  have hβ : IsCovariation 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ B ω t 0) fun t _ ↦ (t : ℝ) := by
    simpa using hBc.2 0 0
  have hJ : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ σ (X₂ ω t 0) - σ (X₁ ω t 0)) fun t ω ↦ J₂ t ω - J₁ t ω := by
    have h := isStochasticIntegral_linear_integrand h𝓕 hJ₂ hJ₁ 1 (-1)
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using h
  have hξ : Measurable[𝓕 0] fun ω ↦ X₂ ω 0 0 - X₁ ω 0 0 := (hx₂ 0).sub (hx₁ 0)
  have hM : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ J₂ t ω - J₁ t ω + (X₂ ω 0 0 - X₁ ω 0 0) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hJ.isContinuousLocalMartingale (isCovariation_const hξ).1
  have hint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hi₁, hi₂] with ω h1 h2 t using (h2 t).2.sub (h1 t).2
  have hdrift (b : ℝ → ℝ) (hb : Measurable b) (X : Ω → C(ℝ≥0, Fin 1 → ℝ)) (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
      Adapted 𝓕 fun t ω ↦ ∫ s in Set.Ioc 0 t, b (X ω s 0) ∂lebesgueNNReal :=
    adapted_integral_comp hX (V := fun t x ↦ b (x t 0))
      ((isProgressiveFunctional_scalarDrift hb).apply (f := fun y : Fin 1 → ℝ ↦ y 0) (continuous_apply 0))
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X₂ ω t 0 - X₁ ω t 0)
      (fun t ω ↦ J₂ t ω - J₁ t ω + (X₂ ω 0 0 - X₁ ω 0 0))
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, (b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) ∂lebesgueNNReal) := by
    refine ⟨fun t ↦ (hx₂ t).sub (hx₁ t), hM, ?_, hint.mono fun ω hω ↦ continuous_integral_Ioc hω, .of_forall fun ω ↦ by simp,
      hint.mono fun ω hω ↦ locallyBoundedVariationOn_integral_Ioc hω, ?_⟩
    · have h : StronglyAdapted 𝓕 fun t ω ↦ ∫ s in Set.Ioc 0 t, b₂ (X₂ ω s 0) ∂lebesgueNNReal - ∫ s in Set.Ioc 0 t, b₁ (X₁ ω s 0) ∂lebesgueNNReal :=
        fun t ↦ ((hdrift b₂ hb₂ X₂ hA₂ t).sub (hdrift b₁ hb₁ X₁ hA₁ t)).stronglyMeasurable
      refine (Kallenberg.Internal.StochasticCalculus.stronglyAdapted_of_indistinguishable h𝓕 h ?_).adapted
      filter_upwards [hi₁, hi₂] with ω h1 h2 t
      exact (integral_sub (h2 t).2 (h1 t).2).symm
    · filter_upwards [hi₁, hi₂, h₁, h₂] with ω h1 h2 h3 h4 t
      rw [integral_sub (h2 t).2 (h1 t).2]
      have h5 := h3 t
      have h6 := h4 t
      linarith
  refine ⟨_, hJ, hdec, _, _, _, _, hdec, hdec, ?_⟩
  refine Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 hJ.isContinuousLocalMartingale hJ.isContinuousLocalMartingale ?_ hξ hξ
  have h := isCovariation_isStochasticIntegral h𝓕 hJ hJ hβ
  convert h using 1
  funext t ω
  rw [Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral]
  simp only [sq]

/-- Step for [kallenberg2021], proof of Theorem 33.3: if `σ` satisfies the condition (9), the
difference of two solutions of the real equations `(σ, b₁)` and `(σ, b₂)`, for the same filtration
and the same Brownian motion, has local time `0` at the level `0`, for every regular version of the
local times. -/
theorem localTime_zero_eq_zero_of_isSDESolution_sub (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁) (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂)
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P (fun t ω ↦ X₂ ω t 0 - X₁ ω t 0) L) :
    ∀ᵐ ω ∂P, ∀ t, L 0 t ω = 0 := by
  have hσm := HasDivergentModulus.measurable hσ
  have hrc := ((isSDESolution_scalar_iff hσm hb₁).1 hX₁).1
  have h𝓕 := ((isSDESolution_scalar_iff hσm hb₁).1 hX₁).2.1
  obtain ⟨J, -, -, hQ⟩ := exists_decomposition_sub_of_isSDESolution hσm hb₁ hb₂ hX₁ hX₂
  have hq (ω : Ω) : Measurable fun s ↦ σ (X₂ ω s 0) - σ (X₁ ω s 0) :=
    (hσm.comp ((continuous_apply 0).comp (X₂ ω).continuous).measurable).sub
      (hσm.comp ((continuous_apply 0).comp (X₁ ω).continuous).measurable)
  refine localTime_zero_eq_zero_of_hasDivergentModulus h𝓕 hσ (q := fun s ω ↦ σ (X₂ ω s 0) - σ (X₁ ω s 0)) (.of_forall hq) ?_
    (.of_forall fun ω s ↦ ?_) hQ hL
  · refine .of_forall fun ω t ↦ ?_
    have hc : Continuous fun s ↦ (σ (X₂ ω s 0) - σ (X₁ ω s 0)) ^ 2 := by
      have hσc := HasDivergentModulus.continuous hσ
      exact ((hσc.comp ((continuous_apply 0).comp (X₂ ω).continuous)).sub (hσc.comp ((continuous_apply 0).comp (X₁ ω).continuous))).pow 2
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  · rw [← edist_eq_enorm_sub]
    exact edist_le_modulus

/-- Step for [kallenberg2021], proof of Theorem 33.5, with the integrals at the time `s`: under the
condition (9) on `σ`, the positive part of the difference `D = x₂ - x₁` of two solutions of the real
equations `(σ, b₁)` and `(σ, b₂)` is
`D⁺_t = D⁺_0 + N_t + ∫_0^t 1{D_s > 0} (b₂(x₂(s)) - b₁(x₁(s))) ds`, for some continuous local
martingale `N` with `N_0 = 0`. -/
theorem exists_posPart_sub_eq_of_isSDESolution (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁) (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N ∧ (∀ᵐ ω ∂P, N 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, max (X₂ ω t 0 - X₁ ω t 0) 0 = max (X₂ ω 0 0 - X₁ ω 0 0) 0 + N t ω +
        ∫ s in Set.Ioc 0 t, {s | 0 < X₂ ω s 0 - X₁ ω s 0}.indicator (fun s ↦ b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) s ∂lebesgueNNReal := by
  have hσm := HasDivergentModulus.measurable hσ
  have hrc := ((isSDESolution_scalar_iff hσm hb₁).1 hX₁).1
  have h𝓕 := ((isSDESolution_scalar_iff hσm hb₁).1 hX₁).2.1
  obtain ⟨J, -, hdec, -⟩ := exists_decomposition_sub_of_isSDESolution hσm hb₁ hb₂ hX₁ hX₂
  obtain ⟨L, hL⟩ := exists_isSemimartingaleLocalTimeField h𝓕 ⟨_, _, hdec⟩
  have hβ : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [ae_integrableOn_of_isSDESolution hσm hb₁ hX₁, ae_integrableOn_of_isSDESolution hσm hb₂ hX₂] with ω h1 h2 t
      using (h2 t).2.sub (h1 t).2
  obtain ⟨N, hN, hN0, h⟩ := exists_posPart_eq_of_isSemimartingaleLocalTime h𝓕 (β := fun s ω ↦ b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) hβ hdec
    (hL.isSemimartingaleLocalTime 0)
  refine ⟨N, hN, hN0, ?_⟩
  filter_upwards [h, localTime_zero_eq_zero_of_isSDESolution_sub hσ hb₁ hb₂ hX₁ hX₂ hL] with ω h1 h2 t
  rw [h1 t, h2 t, zero_div, add_zero]

/-- [kallenberg2021], Theorem 33.5 (weak comparison; Skorohod, Yamada): let `X₁` and `X₂` solve the
equations `(σ, b₁)` and `(σ, b₂)` for the same filtration and the same Brownian motion, where `σ`
satisfies the condition (9) and `b₁` or `b₂` is Lipschitz continuous. If `b₁ ≥ b₂`, and `X₁ ≥ X₂`
almost surely at time `0`, then almost surely `X₁ ≥ X₂` at all times. -/
theorem ae_forall_le_of_drift_le (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hLip : (∃ K, LipschitzWith K b₁) ∨ ∃ K, LipschitzWith K b₂) (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁)
    (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) (hb : ∀ x, b₂ x ≤ b₁ x)
    (h0 : ∀ᵐ ω ∂P, X₂ ω 0 0 ≤ X₁ ω 0 0) : ∀ᵐ ω ∂P, ∀ t, X₂ ω t 0 ≤ X₁ ω t 0 := by
  have hσm := HasDivergentModulus.measurable hσ
  obtain ⟨hrc, h𝓕, -, hA₁, -⟩ := (isSDESolution_scalar_iff hσm hb₁).1 hX₁
  have hA₂ := ((isSDESolution_scalar_iff hσm hb₂).1 hX₂).2.2.2.1
  -- the drift of the positive part
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ x y : ℝ, x < y → b₂ y - b₁ x ≤ K * (y - x) := by
    have hlip {K : ℝ≥0} {b : ℝ → ℝ} (h : LipschitzWith K b) {x y : ℝ} (hxy : x < y) : b y - b x ≤ K * (y - x) := by
      have h1 := h.dist_le_mul y x
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hxy)] at h1
      exact (le_abs_self _).trans h1
    rcases hLip with ⟨K, h⟩ | ⟨K, h⟩
    · exact ⟨K, fun x y hxy ↦ by linarith [hlip h hxy, hb y]⟩
    · exact ⟨K, fun x y hxy ↦ by linarith [hlip h hxy, hb x]⟩
  obtain ⟨N, hN, hN0, h⟩ := exists_posPart_sub_eq_of_isSDESolution hσ hb₁ hb₂ hX₁ hX₂
  have hc (ω : Ω) : Continuous fun t ↦ max (X₂ ω t 0 - X₁ ω t 0) 0 :=
    (((continuous_apply 0).comp (X₂ ω).continuous).sub ((continuous_apply 0).comp (X₁ ω).continuous)).max continuous_const
  have hzero := ae_forall_eq_zero_of_le_add_mul_integral h𝓕 (Z := fun t ω ↦ max (X₂ ω t 0 - X₁ ω t 0) 0) (N := N) K.coe_nonneg
    (fun t ↦ ((((measurable_pi_apply 0).comp (hA₂ t)).sub ((measurable_pi_apply 0).comp (hA₁ t))).max measurable_const).stronglyMeasurable)
    hc (fun _ _ ↦ le_max_right _ _) hN hN0 (by
      filter_upwards [h, h0, ae_integrableOn_of_isSDESolution hσm hb₁ hX₁, ae_integrableOn_of_isSDESolution hσm hb₂ hX₂]
        with ω h1 h2 h3 h4 t
      have hms : MeasurableSet {s | 0 < X₂ ω s 0 - X₁ ω s 0} :=
        (isOpen_lt continuous_const (((continuous_apply 0).comp (X₂ ω).continuous).sub ((continuous_apply 0).comp (X₁ ω).continuous))).measurableSet
      rw [h1 t, max_eq_right (sub_nonpos.2 h2), zero_add, ← integral_const_mul]
      have hi : IntegrableOn (fun s ↦ b₂ (X₂ ω s 0) - b₁ (X₁ ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := (h4 t).2.sub (h3 t).2
      refine add_le_add_right (integral_mono (hi.indicator hms)
        ((((hc ω).const_mul (K : ℝ)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self) fun s ↦ ?_) _
      by_cases hs : 0 < X₂ ω s 0 - X₁ ω s 0
      · rw [Set.indicator_of_mem (show s ∈ {s | 0 < X₂ ω s 0 - X₁ ω s 0} from hs), max_eq_left hs.le]
        exact hK _ _ (sub_pos.1 hs)
      · rw [Set.indicator_of_notMem (show s ∉ {s | 0 < X₂ ω s 0 - X₁ ω s 0} from hs)]
        exact mul_nonneg K.coe_nonneg (le_max_right _ _))
  filter_upwards [hzero] with ω hω t
  have h1 := le_max_left (X₂ ω t 0 - X₁ ω t 0) 0
  rw [hω t] at h1
  exact sub_nonpos.1 h1

end Scalar

end Kallenberg.Internal.StochasticEquations
