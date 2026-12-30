/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Dyadic sampling and truncation of adapted processes

Dyadic sampling and truncation of adapted processes, with convergence estimates for
their integrals and an almost-everywhere approximation lemma.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.StochasticCalculus
attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The ambient sigma-field at a deterministic optional time is the filtration at that time. -/
noncomputable def dyadicGridTime (k j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) / 2 ^ k

/-- For fixed `k`, the dyadic grid `j ↦ j / 2^k` is monotone. -/
lemma dyadicGridTime_mono (k : ℕ) : Monotone (dyadicGridTime k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

/-- The left-continuous dyadic sampling of a process, represented as a step process. -/
noncomputable def dyadicSampledStep (W : ℝ≥0 → Ω → ℝ) (hW : Adapted 𝓕 W) (k : ℕ) : StepProcess 𝓕 where
  length := k * 2 ^ k
  time i _ := (dyadicGridTime k i : WithTop ℝ≥0)
  coeff j := W (dyadicGridTime k j)
  isStoppingTime i := isStoppingTime_const 𝓕 (dyadicGridTime k i)
  mono ω i j hij := by
    exact WithTop.coe_le_coe.2 (dyadicGridTime_mono k (show (i : ℕ) ≤ j from hij))
  measurable_coeff j := by
    change Measurable[(isStoppingTime_const 𝓕 (dyadicGridTime k j)).ambientSpace]
      (W (dyadicGridTime k j))
    rw [ambientSpace_isStoppingTime_const]
    exact hW _

private noncomputable def sampledIndex (k : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈t * 2 ^ k⌉₊ - 1

private lemma sampledStep_toProcess_of_pos_of_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : 0 < t) (htk : t ≤ k) (ω : Ω) :
    (dyadicSampledStep W hW k).toProcess t ω = W (dyadicGridTime k (sampledIndex k t)) ω := by
  classical
  have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
  have hceil : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have hceil_le : ⌈t * 2 ^ k⌉₊ ≤ k * 2 ^ k := by
    apply Nat.ceil_le.2
    exact_mod_cast mul_le_mul_of_nonneg_right htk (by positivity : (0 : ℝ≥0) ≤ 2 ^ k)
  have hidx : sampledIndex k t < k * 2 ^ k := by
    dsimp [sampledIndex]
    omega
  let j : Fin (k * 2 ^ k) := ⟨sampledIndex k t, hidx⟩
  have hj : (j : ℕ) + 1 = ⌈t * 2 ^ k⌉₊ := by
    dsimp [j, sampledIndex]
    omega
  have hjcast : ((j : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
  have hleft : dyadicGridTime k j < t := by
    rw [dyadicGridTime, div_lt_iff₀ (by positivity)]
    have h := Nat.ceil_lt_add_one (a := t * 2 ^ k) (by positivity)
    rw [← hjcast] at h
    exact add_lt_add_iff_right 1 |>.mp h
  have hright : t ≤ dyadicGridTime k (j + 1) := by
    rw [dyadicGridTime, le_div_iff₀ (by positivity)]
    rw [Nat.cast_add, Nat.cast_one, hjcast]
    exact Nat.le_ceil _
  change (dyadicSampledStep W hW k).toProcess t ω = W (dyadicGridTime k j) ω
  rw [StepProcess.toProcess]
  simp only [dyadicSampledStep]
  rw [Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem]
    exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩
  · intro i _ hij
    apply Set.indicator_of_notMem
    rintro ⟨hli, hri⟩
    rcases lt_or_gt_of_ne hij with hji | hjj
    · have hle : dyadicGridTime k (i + 1) ≤ dyadicGridTime k j :=
        dyadicGridTime_mono k (by omega)
      have hleft' : (dyadicGridTime k j : WithTop ℝ≥0) < t := by exact_mod_cast hleft
      have hri' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (i + 1) := by exact_mod_cast hri
      have hle' : (dyadicGridTime k (i + 1) : WithTop ℝ≥0) ≤ dyadicGridTime k j := by exact_mod_cast hle
      exact (not_lt_of_ge (hri'.trans hle')) hleft'
    · have hle : dyadicGridTime k (j + 1) ≤ dyadicGridTime k i :=
        dyadicGridTime_mono k (by omega)
      have hli' : (dyadicGridTime k i : WithTop ℝ≥0) < t := by exact_mod_cast hli
      have hright' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (j + 1) := by exact_mod_cast hright
      have hle' : (dyadicGridTime k (j + 1) : WithTop ℝ≥0) ≤ dyadicGridTime k i := by exact_mod_cast hle
      exact (not_lt_of_ge (hright'.trans hle')) hli'
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim

private lemma gridTime_mul_pow (k : ℕ) : dyadicGridTime k (k * 2 ^ k) = k := by
  rw [dyadicGridTime, div_eq_iff (by positivity)]
  norm_cast

private lemma sampledStep_toProcess_eq_zero {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : t = 0 ∨ k < t) (ω : Ω) :
    (dyadicSampledStep W hW k).toProcess t ω = 0 := by
  classical
  rw [StepProcess.toProcess]
  apply Finset.sum_eq_zero
  intro j _
  apply Set.indicator_of_notMem
  rintro ⟨hl, hr⟩
  rcases ht with rfl | hkt
  · have hl' : (0 : WithTop ℝ≥0) < 0 := by
      calc
        (0 : WithTop ℝ≥0) = dyadicGridTime k (0 : ℕ) := by simp [dyadicGridTime]
        _ ≤ dyadicGridTime k j := by exact_mod_cast dyadicGridTime_mono k (Nat.zero_le _)
        _ < 0 := hl
    exact (lt_irrefl 0 hl')
  · have hjlt : (j : ℕ) < k * 2 ^ k := j.isLt
    have hle : dyadicGridTime k (j + 1) ≤ k := by
      calc
        dyadicGridTime k (j + 1) ≤ dyadicGridTime k (k * 2 ^ k) := dyadicGridTime_mono k (by omega)
        _ = k := gridTime_mul_pow k
    have hr' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (j + 1) := hr
    have hle' : (dyadicGridTime k (j + 1) : WithTop ℝ≥0) ≤ k := by exact_mod_cast hle
    exact (not_lt_of_ge (hr'.trans hle')) (by exact_mod_cast hkt)

private lemma abs_sampledStep_toProcess_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C) (k : ℕ) (t : ℝ≥0) (ω : Ω) :
    |(dyadicSampledStep W hW k).toProcess t ω| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg (W 0 ω)).trans (hbound _ _)
  by_cases ht0 : t = 0
  · rw [sampledStep_toProcess_eq_zero hW (Or.inl ht0), abs_zero]
    exact hC
  by_cases htk : t ≤ k
  · rw [sampledStep_toProcess_of_pos_of_le hW (bot_lt_iff_ne_bot.mpr ht0) htk]
    exact hbound _ _
  · rw [sampledStep_toProcess_eq_zero hW (Or.inr (lt_of_not_ge htk)), abs_zero]
    exact hC

/-- The left-continuous dyadic sampling of a bounded adapted process is an elementary step process.
-/
lemma sampledStep_isElementary {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C) (k : ℕ) :
    (dyadicSampledStep W hW k).IsElementary := by
  refine ⟨fun i ↦ ⟨(dyadicGridTime k i : WithTop ℝ≥0), fun _ ↦ rfl⟩, ?_⟩
  exact ⟨C, abs_sampledStep_toProcess_le hW hbound k⟩

private lemma tendsto_gridTime_sampledIndex {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun k ↦ dyadicGridTime k (sampledIndex k t)) atTop (𝓝 t) := by
  have hzero : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) := by
    apply NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    norm_num
  have hleftlim : Tendsto (fun k : ℕ ↦ t - (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleftlim tendsto_const_nhds
  · filter_upwards [] with k
    have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
    have hc : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
    have hj : sampledIndex k t + 1 = ⌈t * 2 ^ k⌉₊ := by
      dsimp [sampledIndex]
      omega
    have hjcast : ((sampledIndex k t : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
    change t - (2⁻¹ : ℝ≥0) ^ k ≤ dyadicGridTime k (sampledIndex k t)
    simp only [inv_pow]
    rw [← one_div]
    change t - 1 / 2 ^ k ≤ dyadicGridTime k (sampledIndex k t)
    rw [tsub_le_iff_right, dyadicGridTime, ← add_div, le_div_iff₀ (by positivity)]
    rw [hjcast]
    exact Nat.le_ceil _
  · filter_upwards [] with k
    have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
    have hc : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
    have hj : sampledIndex k t + 1 = ⌈t * 2 ^ k⌉₊ := by
      dsimp [sampledIndex]
      omega
    have hjcast : ((sampledIndex k t : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
    have hlt : dyadicGridTime k (sampledIndex k t) < t := by
      rw [dyadicGridTime, div_lt_iff₀ (by positivity)]
      have h := Nat.ceil_lt_add_one (a := t * 2 ^ k) (by positivity)
      rw [← hjcast] at h
      exact add_lt_add_iff_right 1 |>.mp h
    exact hlt.le

private lemma tendsto_sampledStep {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Tendsto (fun k ↦ (dyadicSampledStep W hW k).toProcess t ω) atTop (𝓝 (W t ω)) := by
  have hgrid := (hcont ω).continuousAt.tendsto.comp (tendsto_gridTime_sampledIndex ht)
  apply hgrid.congr'
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
  have htk : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
  exact (sampledStep_toProcess_of_pos_of_le hW ht htk ω).symm

private lemma measurable_sampledStep_path {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    (k : ℕ) (ω : Ω) : Measurable fun t ↦ (dyadicSampledStep W hW k).toProcess t ω := by
  classical
  simp only [StepProcess.toProcess, dyadicSampledStep]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator measurable_const
  have hset : {t : ℝ≥0 | (dyadicGridTime k i.castSucc : WithTop ℝ≥0) < t ∧
      (t : WithTop ℝ≥0) ≤ dyadicGridTime k i.succ} = Set.Ioc (dyadicGridTime k i.castSucc) (dyadicGridTime k i.succ) := by
    ext t
    exact and_congr WithTop.coe_lt_coe WithTop.coe_le_coe
  change MeasurableSet {t : ℝ≥0 | (dyadicGridTime k i.castSucc : WithTop ℝ≥0) < t ∧
    (t : WithTop ℝ≥0) ≤ dyadicGridTime k i.succ}
  rw [hset]
  exact measurableSet_Ioc

/-- For a continuous bounded adapted process, the `L¹` distance between its dyadic sampling and the
process on `(0, T]` tends to `0`. -/
lemma tendsto_lintegral_sampledStep_sub {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C)
    {μ : Measure ℝ≥0} {T : ℝ≥0} (hμ : μ (Set.Ioc 0 T) < ∞) (ω : Ω) :
    Tendsto (fun k ↦ ∫⁻ s in Set.Ioc 0 T,
      ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ∂μ) atTop (𝓝 0) := by
  let bound : ℝ≥0∞ := ENNReal.ofReal (2 * C)
  have hbound' : ∀ k s, ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ≤ bound := by
    intro k s
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    calc
      |(dyadicSampledStep W hW k).toProcess s ω - W s ω| ≤
          |(dyadicSampledStep W hW k).toProcess s ω| + |W s ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_sampledStep_toProcess_le hW hbound k s ω) (hbound s ω)
      _ = 2 * C := by ring
  have hfin : ∫⁻ _ in Set.Ioc 0 T, bound ∂μ ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.ne
  have hmeas : ∀ k, Measurable fun s : ℝ≥0 ↦
      ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ := by
    intro k
    exact ((measurable_sampledStep_path hW k ω).sub (hcont ω).measurable).enorm
  have hlim : ∀ᵐ s ∂μ.restrict (Set.Ioc 0 T),
      Tendsto (fun k ↦ ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have h : Tendsto (fun k ↦ (dyadicSampledStep W hW k).toProcess s ω - W s ω) atTop
        (𝓝 (W s ω - W s ω)) :=
      (tendsto_sampledStep hW hcont hs0 ω).sub (tendsto_const_nhds (x := W s ω))
    simpa using h.enorm
  have h := tendsto_lintegral_of_dominated_convergence
    (μ := μ.restrict (Set.Ioc 0 T))
    (F := fun k s ↦ ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ)
    (f := fun _ ↦ 0) (fun _ ↦ bound) hmeas (fun k ↦ Eventually.of_forall (hbound' k)) hfin hlim
  simpa using h

/-- For a continuous bounded adapted process, the squared `L²` distance between its dyadic sampling
and the process on `(0, T]` tends to `0`. -/
lemma tendsto_lintegral_sampledStep_sub_sq {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C)
    {μ : Measure ℝ≥0} {T : ℝ≥0} (hμ : μ (Set.Ioc 0 T) < ∞) (ω : Ω) :
    Tendsto (fun k ↦ ∫⁻ s in Set.Ioc 0 T,
      ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  let bound : ℝ≥0∞ := ENNReal.ofReal (2 * C) ^ 2
  have hbound' : ∀ k s, ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ^ 2 ≤ bound := by
    intro k s
    apply pow_le_pow_left₀ (by simp)
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    calc
      |(dyadicSampledStep W hW k).toProcess s ω - W s ω| ≤
          |(dyadicSampledStep W hW k).toProcess s ω| + |W s ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_sampledStep_toProcess_le hW hbound k s ω) (hbound s ω)
      _ = 2 * C := by ring
  have hfin : ∫⁻ _ in Set.Ioc 0 T, bound ∂μ ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hμ.ne
  have hmeas : ∀ k, Measurable fun s : ℝ≥0 ↦
      ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ^ 2 := by
    intro k
    exact (((measurable_sampledStep_path hW k ω).sub (hcont ω).measurable).enorm).pow_const 2
  have hlim : ∀ᵐ s ∂μ.restrict (Set.Ioc 0 T),
      Tendsto (fun k ↦ ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have h : Tendsto (fun k ↦ (dyadicSampledStep W hW k).toProcess s ω - W s ω) atTop
        (𝓝 (W s ω - W s ω)) :=
      (tendsto_sampledStep hW hcont hs0 ω).sub (tendsto_const_nhds (x := W s ω))
    simpa using ENNReal.Tendsto.pow (n := 2) h.enorm
  have h := tendsto_lintegral_of_dominated_convergence
    (μ := μ.restrict (Set.Ioc 0 T))
    (F := fun k s ↦ ‖(dyadicSampledStep W hW k).toProcess s ω - W s ω‖ₑ ^ 2)
    (f := fun _ ↦ 0) (fun _ ↦ bound) hmeas (fun k ↦ Eventually.of_forall (hbound' k)) hfin hlim
  simpa using h

private lemma enorm_pathIntegral_le {x v : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hxc : Continuous x) (t : ℝ≥0) :
    ‖pathIntegral v x t‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x := by
  rw [← pathMeasure_posPart_add_negPart hx hxc.isRightContinuous, Measure.restrict_add,
    lintegral_add_measure]
  exact enorm_sub_le.trans
    (add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _))

/-- The running supremum of a finite-variation integral up to `T` is bounded by the `L¹` norm of the
integrand against the path variation measure on `(0, T]`. -/
lemma runningSup_finiteVariationIntegral_le {V A : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ω : Ω} (hx : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hxc : Continuous fun t ↦ A t ω) :
    runningSup (finiteVariationIntegral V A) T ω ≤
      ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂pathVariationMeasure (fun t ↦ A t ω) := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  exact (enorm_pathIntegral_le hx hxc t).trans
    (lintegral_mono_set (Set.Ioc_subset_Ioc_right ht))

/-- The process obtained from `V` by setting it to `0` where its absolute value exceeds `c`. -/
noncomputable def truncateProcess (V : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if |V t ω| ≤ c then V t ω else 0

private lemma abs_truncateProcess_le_abs (V : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    |truncateProcess V c t ω| ≤ |V t ω| := by
  simp only [truncateProcess]
  split_ifs <;> simp

private lemma abs_truncateProcess_sub_le_abs (V : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    |truncateProcess V c t ω - V t ω| ≤ |V t ω| := by
  simp only [truncateProcess]
  split_ifs <;> simp

/-- If `0 ≤ c`, the truncated process is bounded by `c` in absolute value. -/
lemma abs_truncateProcess_le (V : ℝ≥0 → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ≥0) (ω : Ω) : |truncateProcess V c t ω| ≤ c := by
  simp only [truncateProcess]
  split_ifs with h
  · exact h
  · simpa using hc

/-- Truncating a strongly progressive process preserves strong progressiveness. -/
lemma isStronglyProgressive_truncateProcess {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) (c : ℝ) :
    IsStronglyProgressive 𝓕 (truncateProcess V c) := by
  intro T
  classical
  unfold truncateProcess
  apply StronglyMeasurable.piecewise
  · exact measurableSet_le (hV T).norm.measurable measurable_const
  · exact hV T
  · exact stronglyMeasurable_const

private lemma tendsto_truncateProcess (V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ truncateProcess V n t ω) atTop (𝓝 (V t ω)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |V t ω|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |V t ω| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  simp [truncateProcess, hle]

private lemma measurable_path_on_Ioc_of_progressive {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) (T : ℝ≥0) (ω : Ω) :
    Measurable fun s : Set.Ioc 0 T ↦ V s ω := by
  have h := (hV T).measurable.comp (measurable_prodMk_right (y := ω))
  let ι : Set.Ioc 0 T → Set.Iic T := fun s ↦ ⟨s, s.2.2⟩
  have hι : Measurable ι := Measurable.subtype_mk measurable_subtype_coe
  exact h.comp hι

private lemma aemeasurable_path_of_progressive {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {μ : Measure ℝ≥0} (T : ℝ≥0) (ω : Ω) :
    AEMeasurable (fun s ↦ V s ω) (μ.restrict (Set.Ioc 0 T)) := by
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    (measurable_path_on_Ioc_of_progressive hV T ω)

private lemma tendsto_lintegral_truncateProcess_sub_pow {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {μ : Measure ℝ≥0} {T : ℝ≥0} (ω : Ω)
    (p : ℕ) (hp : 0 < p) (hfin : ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ^ p ∂μ < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 T,
      ‖truncateProcess V n s ω - V s ω‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun s ↦ ‖truncateProcess V n s ω - V s ω‖ₑ ^ p)
      (μ.restrict (Set.Ioc 0 T)) := by
    intro n
    exact (((aemeasurable_path_of_progressive
      (isStronglyProgressive_truncateProcess hV n) T ω).sub
      (aemeasurable_path_of_progressive hV T ω)).enorm).pow_const p
  have hbound : ∀ n : ℕ, (fun s ↦ ‖truncateProcess V n s ω - V s ω‖ₑ ^ p) ≤ᵐ[μ.restrict (Set.Ioc 0 T)]
      fun s ↦ ‖V s ω‖ₑ ^ p := by
    intro n
    apply Eventually.of_forall
    intro s
    apply pow_le_pow_left₀ (by simp)
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_truncateProcess_sub_le_abs V n s ω)
  have hlim : ∀ᵐ s ∂μ.restrict (Set.Ioc 0 T),
      Tendsto (fun n : ℕ ↦ ‖truncateProcess V n s ω - V s ω‖ₑ ^ p) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro s
    have h : Tendsto (fun n : ℕ ↦ truncateProcess V n s ω - V s ω) atTop
        (𝓝 (V s ω - V s ω)) := (tendsto_truncateProcess V s ω).sub tendsto_const_nhds
    simpa [zero_pow (Nat.ne_of_gt hp)] using ENNReal.Tendsto.pow (n := p) h.enorm
  have h := tendsto_lintegral_of_dominated_convergence'
    (μ := μ.restrict (Set.Ioc 0 T))
    (F := fun n s ↦ ‖truncateProcess V n s ω - V s ω‖ₑ ^ p)
    (f := fun _ ↦ 0) (fun s ↦ ‖V s ω‖ₑ ^ p) hmeas hbound hfin.ne hlim
  simpa using h

/-- If `V` is integrable on `(0, T]`, the `L¹` distance between its truncates and `V` on `(0, T]`
tends to `0`. -/
lemma tendsto_lintegral_truncateProcess_sub {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {μ : Measure ℝ≥0} {T : ℝ≥0} (ω : Ω)
    (hfin : ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂μ < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 T,
      ‖truncateProcess V n s ω - V s ω‖ₑ ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_lintegral_truncateProcess_sub_pow hV ω 1 (by norm_num) (by simpa using hfin)

/-- If `V` is square-integrable on `(0, T]`, the squared `L²` distance between its truncates and `V`
on `(0, T]` tends to `0`. -/
lemma tendsto_lintegral_truncateProcess_sub_sq {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {μ : Measure ℝ≥0} {T : ℝ≥0} (ω : Ω)
    (hfin : ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ^ 2 ∂μ < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 T,
      ‖truncateProcess V n s ω - V s ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  exact tendsto_lintegral_truncateProcess_sub_pow hV ω 2 (by norm_num) hfin

/-- A contractive family of operators that converges in `L¹` on bounded continuous functions
converges on every integrable function. -/
theorem tendsto_lintegral_smoothing {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} [NormalSpace α] [BorelSpace α] [μ.WeaklyRegular] (S : ℕ → (α → ℝ) → (α → ℝ))
    (hsub : ∀ n f g, Integrable f μ → Integrable g μ → S n (f - g) =ᵐ[μ] S n f - S n g)
    (hmeas : ∀ n f, Integrable f μ → AEStronglyMeasurable (S n f) μ)
    (hcontract : ∀ n f, Integrable f μ → ∫⁻ x, ‖S n f x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hcontinuous : ∀ g : α →ᵇ ℝ, Tendsto (fun n ↦ ∫⁻ x, ‖S n g x - g x‖ₑ ∂μ) atTop (𝓝 0))
    {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫⁻ x, ‖S n f x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hδ : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨g, hg, hgint⟩ := hf.exists_boundedContinuous_lintegral_sub_le hδ.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 (hcontinuous g)) (ε / 3) hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hA : ∫⁻ x, ‖S n (f - g) x‖ₑ ∂μ ≤ ε / 3 :=
    (hcontract n (f - g) (hf.sub hgint)).trans hg
  have hB : ∫⁻ x, ‖S n g x - g x‖ₑ ∂μ ≤ ε / 3 := hN n hn
  have hC : ∫⁻ x, ‖g x - f x‖ₑ ∂μ ≤ ε / 3 := by
    simpa only [enorm_sub_rev] using hg
  have hdecomp : ∀ᵐ x ∂μ, S n f x - f x = S n (f - g) x + (S n g x - g x) + (g x - f x) := by
    filter_upwards [hsub n f g hf hgint] with x hx
    rw [hx]
    dsimp
    abel
  calc
    (∫⁻ x, ‖S n f x - f x‖ₑ ∂μ) ≤
        ∫⁻ x, (‖S n (f - g) x‖ₑ + ‖S n g x - g x‖ₑ + ‖g x - f x‖ₑ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdecomp] with x hx
      rw [hx]
      exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
    _ = ((∫⁻ x, ‖S n (f - g) x‖ₑ ∂μ) + ∫⁻ x, ‖S n g x - g x‖ₑ ∂μ) +
        ∫⁻ x, ‖g x - f x‖ₑ ∂μ := by
      apply Eq.trans (lintegral_add_right'
        (fun x ↦ ‖S n (f - g) x‖ₑ + ‖S n g x - g x‖ₑ)
        (hgint.sub hf).aestronglyMeasurable.aemeasurable.enorm)
      exact congrArg (fun z ↦ z + ∫⁻ x, ‖g x - f x‖ₑ ∂μ)
        (lintegral_add_left' (hmeas n (f - g) (hf.sub hgint)).aemeasurable.enorm _)
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add hA hB) hC
    _ = ε := ENNReal.add_thirds ε

/-- For a horizon-monotone array of nonnegative errors tending to zero in measure, a common
selection has almost surely summable diagonal errors and almost sure convergence at every horizon.
-/
theorem exists_index_ae_tsum_lt_top_and_tendsto {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} (E : ℕ → ℕ → Ω → ℝ≥0∞)
    (hE : ∀ n ε, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤ E n k ω}) atTop (𝓝 0))
    (hmono : ∀ n k ω, E n k ω ≤ E (n + 1) k ω)
    (hfin : ∀ n k, ∀ᵐ ω ∂P, E n k ω < ∞) :
    ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, (∑' n, E n (k n) ω < ∞) ∧
      ∀ T, Tendsto (fun n ↦ E T (k n) ω) atTop (𝓝 0) := by
  have hquant : ∀ n, ∃ N, ∀ k ≥ N,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ E n k ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have h := hE n ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos (by simp) _)
    rw [ENNReal.tendsto_atTop_zero] at h
    exact h ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos (by simp) _)
  choose k hk using hquant
  have hk' : ∀ n, P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ E n (k n) ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    exact hk n (k n) le_rfl
  have hs : (∑' n, P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ E n (k n) ω}) ≠ ∞ := by
    apply ne_top_of_le_ne_top (show (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) ≠ ∞ by simp)
    exact ENNReal.tsum_le_tsum hk'
  have hfin_all : ∀ᵐ ω ∂P, ∀ n k, E n k ω < ∞ :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hfin n k
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → ∀ k ω, E a k ω ≤ E b k ω := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ ↦ le_rfl
    | succ b hab ih => exact fun k ω ↦ (ih k ω).trans (hmono b k ω)
  have hgeom : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  refine ⟨k, ?_⟩
  filter_upwards [ae_eventually_notMem hs, hfin_all] with ω hω hfinω
  have hbound : ∀ᶠ n in atTop, E n (k n) ω ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    filter_upwards [hω] with n hn
    exact le_of_not_ge hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  have hsum : ∑' n, E n (k n) ω < ∞ := by
    calc
      (∑' n, E n (k n) ω) = (∑ i ∈ Finset.range N, E i (k i) ω) +
          ∑' i, E (i + N) (k (i + N)) ω :=
        (ENNReal.summable (f := fun i ↦ E (i + N) (k (i + N)) ω)).sum_add_tsum_nat_add'
          (k := N) |>.symm
      _ < ∞ := by
        apply ENNReal.add_lt_top.2
        constructor
        · exact WithTop.sum_lt_top.2 fun i _ ↦ hfinω i (k i)
        · apply lt_of_le_of_lt (b := ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (i + N))
          · exact ENNReal.tsum_le_tsum fun i ↦ hN (i + N) (Nat.le_add_left N i)
          · simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
            exact ENNReal.mul_lt_top (by norm_num) (by simp)
  refine ⟨hsum, fun T ↦ ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.1 hgeom) ε hε
  refine ⟨max T (max N M), fun n hn ↦ ?_⟩
  have hTn : T ≤ n := (le_max_left T (max N M)).trans hn
  have hNn : N ≤ n := (le_max_left N M).trans ((le_max_right T (max N M)).trans hn)
  have hMn : M ≤ n := (le_max_right N M).trans ((le_max_right T (max N M)).trans hn)
  exact (hmono_le hTn (k n) ω).trans ((hN n hNn).trans (hM n hMn))

end Kallenberg.Internal.StochasticCalculus
