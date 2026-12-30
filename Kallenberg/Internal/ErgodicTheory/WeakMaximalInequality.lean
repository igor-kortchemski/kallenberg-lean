/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.HopfMaximalInequalities
public import Kallenberg.Internal.ErgodicTheory.LpContractionBounds
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionSupremumBound

/-! # Auxiliary results ([kallenberg2021], 26.3 (ii): the weak maximum inequality on L¹)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.OperatorErgodicTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- If `B` is a measurable set of finite measure on which `M g > r` almost everywhere, for a
nonnegative `g` in `L¹`, then `r μ(B) ≤ ∫ g`. This is the finite-horizon Hopf inequality of
[kallenberg2021], Lemma 26.3, applied to the class of `g - r 1_B`. -/
private lemma mul_measure_le_lintegral_of_inter_subset
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ 1 μ) (hg : 0 ≤ g) {r : ℝ} (hr : 0 < r)
    {B : Set S} (hB_meas : MeasurableSet B) (hB_fin : μ B ≠ ∞)
    (hB_sub : ∀ᵐ s ∂μ, s ∈ B → (r : EReal) < maximalAverage T g s) :
    ENNReal.ofReal r * μ B ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ := by
  classical
  set ind : Lp ℝ 1 μ := indicatorConstLp (μ := μ) 1 hB_meas hB_fin (1 : ℝ) with hind_def
  set h : Lp ℝ 1 μ := g - r • ind with hh_def
  have hval_h : ∀ᵐ s ∂μ, (h : S → ℝ) s = g s - r * (ind : S → ℝ) s := by
    filter_upwards [Lp.coeFn_sub g (r • ind), Lp.coeFn_smul r ind] with s hsub hsmul
    rw [hsub]
    simp only [Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hind_le_one : ∀ᵐ s ∂μ, ∀ k : ℕ, (T^[k] ind : Lp ℝ 1 μ) s ≤ 1 := by
    rw [ae_all_iff]
    intro k
    refine ae_iterate_map_le_of_ae_le hT ind (c := 1) zero_le_one ?_ k
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (s := B) (hs := hB_meas)
      (hμs := hB_fin) (c := (1 : ℝ))] with s hs
    rw [hs]
    by_cases hmem : s ∈ B <;> simp [hmem]
  have hB_sub_E_ae : ∀ᵐ s ∂μ, s ∈ B → (0 : EReal) < maximalAverage T h s := by
    filter_upwards [hB_sub,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffAverage_coe_eq (U := T) g,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffAverage_coe_eq (U := T) h,
      ae_birkhoffSum_sub_apply g (r • ind),
      ae_birkhoffSum_smul_apply r ind,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffSum_eq_sum (T := T) ind,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffSum_eq_sum (T := T) g,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffSum_eq_sum (T := T) h,
      hind_le_one] with s hsB hAvg_g hAvg_h hS_sub hS_smul hS_ind hS_g hS_h hind_le
    intro hs_mem
    have hsG : (r : EReal) < maximalAverage T g s := hsB hs_mem
    rw [maximalAverage, lt_iSup_iff] at hsG
    obtain ⟨n, hn⟩ := hsG
    rw [EReal.coe_lt_coe_iff] at hn
    rw [hAvg_g (n + 1)] at hn
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hSg_gt : r * ((n + 1 : ℕ) : ℝ) < (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s := by
      rw [hS_g (n + 1)]
      have h' := mul_lt_mul_of_pos_left hn hNpos
      have h2 : ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range (n + 1), (T^[k] g : Lp ℝ 1 μ) s) =
          ∑ k ∈ Finset.range (n + 1), (T^[k] g : Lp ℝ 1 μ) s := by
        rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      have hcomm : ((n + 1 : ℕ) : ℝ) * r = r * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
      rwa [h2, hcomm] at h'
    have hSind_le : (birkhoffSum T id (n + 1) ind : Lp ℝ 1 μ) s ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [hS_ind (n + 1)]
      calc ∑ k ∈ Finset.range (n + 1), (T^[k] ind : Lp ℝ 1 μ) s
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => hind_le k
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    have hSh_pos : 0 < (birkhoffSum T id (n + 1) h : Lp ℝ 1 μ) s := by
      rw [hS_sub (n + 1), hS_smul (n + 1)]
      have hmul_le : r * (birkhoffSum T id (n + 1) ind : Lp ℝ 1 μ) s ≤
          r * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hSind_le hr.le
      linarith
    have hAh_pos : 0 < (birkhoffAverage ℝ T id (n + 1) h : Lp ℝ 1 μ) s := by
      rw [hAvg_h (n + 1), ← hS_h (n + 1)]
      exact mul_pos (inv_pos.mpr hNpos) hSh_pos
    rw [maximalAverage]
    have hcoe : (0 : EReal) < ((birkhoffAverage ℝ T id (n + 1) h : Lp ℝ 1 μ) s : ℝ) :=
      EReal.coe_pos.mpr hAh_pos
    exact lt_of_lt_of_le hcoe (le_iSup (fun m : ℕ =>
      (((birkhoffAverage ℝ T id (m + 1) h : Lp ℝ 1 μ) s : ℝ) : EReal)) n)
  set E : Set S := {s | 0 < maximalAverage T h s} with hE_def
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_maximalAverage (U := T) h)
  have hEB : μ (B ∩ E) = μ B := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    refine measure_mono_ae ?_
    filter_upwards [hB_sub_E_ae] with s hs hBs
    exact ⟨hBs, hs hBs⟩
  have hHopf : 0 ≤ ∫ s in E, (h : S → ℝ) s ∂μ :=
    setIntegral_maximalAverage_pos_nonneg hT.toIsPositiveLpContraction h
  have h_g_int : Integrable (g : S → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have h_ind_int : Integrable (ind : S → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp ind)
  have h_ind_set : ∫ s in E, (ind : S → ℝ) s ∂μ = μ.real (B ∩ E) := by
    have hset := setIntegral_indicatorConstLp (p := 1) (μ := μ) (s := E) (t := B)
      hE_meas hB_meas hB_fin (1 : ℝ)
    simpa [ind, smul_eq_mul] using hset
  have hint_eq : ∫ s in E, (h : S → ℝ) s ∂μ =
      ∫ s in E, (g : S → ℝ) s ∂μ - r * μ.real (B ∩ E) := by
    have h1 : ∫ s in E, (h : S → ℝ) s ∂μ =
        ∫ s in E, ((g : S → ℝ) s - r * (ind : S → ℝ) s) ∂μ := by
      refine setIntegral_congr_ae hE_meas ?_
      filter_upwards [hval_h] with s hs _
      exact hs
    rw [h1]
    rw [integral_sub h_g_int.integrableOn (h_ind_int.const_mul r).integrableOn]
    rw [integral_const_mul, h_ind_set]
  have hEB_real : μ.real (B ∩ E) = μ.real B := by
    rw [Measure.real, Measure.real, hEB]
  have hreal_le : r * μ.real B ≤ ∫ s in E, (g : S → ℝ) s ∂μ := by
    rw [hint_eq, hEB_real] at hHopf
    linarith
  calc ENNReal.ofReal r * μ B
      = ENNReal.ofReal r * ENNReal.ofReal (μ.real B) := by
          rw [MeasureTheory.ofReal_measureReal hB_fin]
    _ = ENNReal.ofReal (r * μ.real B) := (ENNReal.ofReal_mul hr.le).symm
    _ ≤ ENNReal.ofReal (∫ s in E, (g : S → ℝ) s ∂μ) := ENNReal.ofReal_le_ofReal hreal_le
    _ ≤ ENNReal.ofReal (∫ s, (g : S → ℝ) s ∂μ) :=
          ENNReal.ofReal_le_ofReal
            (setIntegral_le_integral h_g_int ((Lp.coeFn_nonneg g).mpr hg))
    _ = ∫⁻ s, ENNReal.ofReal (g s) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal h_g_int ((Lp.coeFn_nonneg g).mpr hg)

/-- Step for [kallenberg2021], Lemma 26.3 (ii), in the finite-measure form needed for the weak type
inequality: for a nonnegative `g` in `L¹` and `r > 0`, one has `r μ{M g > r} ≤ ∫ g`. The proof
exhausts `{M g > r}` by the increasing union of the sets
`B_m = {M g > r} ∩ ⋃_{k < m} {T^k g > 1 / (m + 1)}`, whose measures are finite, and applies the
finite-horizon Hopf inequality on each `B_m`. -/
theorem mul_measure_maximalAverage_gt_le_lintegral (hT : IsPositiveL1LinftyContractionOnL1 T)
    (g : Lp ℝ 1 μ) (hg : 0 ≤ g) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {s | (r : EReal) < maximalAverage T g s} ≤
      ∫⁻ s, ENNReal.ofReal (g s) ∂μ := by
  classical
  set G : Set S := {s | (r : EReal) < maximalAverage T g s} with hG_def
  have hG_meas : MeasurableSet G :=
    measurableSet_lt measurable_const (measurable_maximalAverage (U := T) g)
  set B : ℕ → Set S := fun m =>
    G ∩ ⋃ k ∈ Finset.range m, {s | (1 : ℝ) / ((m : ℝ) + 1) < (T^[k] g : Lp ℝ 1 μ) s} with hB_def
  have hB_meas : ∀ m, MeasurableSet (B m) := by
    intro m
    refine hG_meas.inter ?_
    refine Finset.measurableSet_biUnion (Finset.range m) ?_
    intro k _
    exact measurableSet_lt measurable_const
      (Lp.stronglyMeasurable (T^[k] g : Lp ℝ 1 μ)).measurable
  have hB_fin : ∀ m, μ (B m) < ∞ := by
    intro m
    refine lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_
    refine measure_biUnion_lt_top (Finset.range m).finite_toSet ?_
    intro k _
    have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    exact (memLp_one_iff_integrable.mp (Lp.memLp (T^[k] g : Lp ℝ 1 μ))).measure_gt_lt_top hpos
  have hB_mono : Monotone B := by
    intro m m' hmm' s hs
    obtain ⟨k, hk, hkpos⟩ := Set.mem_iUnion₂.mp hs.2
    refine ⟨hs.1, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hmm')
    · have hkpos' : (1 : ℝ) / ((m : ℝ) + 1) < (T^[k] g : Lp ℝ 1 μ) s := by simpa using hkpos
      exact (Nat.one_div_le_one_div (α := ℝ) hmm').trans_lt hkpos'
  have hG_le_union : ∀ᵐ s ∂μ, s ∈ G → s ∈ ⋃ m : ℕ, B m := by
    filter_upwards [ae_all_iff.2 fun n : ℕ => ae_birkhoffAverage_coe_eq (U := T) g,
      ae_all_iff.2 fun n : ℕ => ae_birkhoffSum_eq_sum (T := T) g] with s hAvg hSum
    intro hsG
    have hsG' : (r : EReal) < maximalAverage T g s := hsG
    rw [maximalAverage, lt_iSup_iff] at hsG'
    obtain ⟨n, hn⟩ := hsG'
    rw [EReal.coe_lt_coe_iff] at hn
    rw [hAvg (n + 1)] at hn
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hSg_gt : 0 < (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s := by
      rw [hSum (n + 1)]
      have h' := mul_lt_mul_of_pos_left hn hNpos
      have h2 : ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range (n + 1), (T^[k] g : Lp ℝ 1 μ) s) =
          ∑ k ∈ Finset.range (n + 1), (T^[k] g : Lp ℝ 1 μ) s := by
        rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [h2] at h'
      have hpos : 0 < r * ((n + 1 : ℕ) : ℝ) := mul_pos hr hNpos
      have hcomm : ((n + 1 : ℕ) : ℝ) * r = r * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
      rw [hcomm] at h'
      exact lt_trans hpos h'
    have hex : ∃ k ∈ Finset.range (n + 1), 0 < (T^[k] g : Lp ℝ 1 μ) s := by
      by_contra hcon
      push Not at hcon
      have hnonpos : ∑ k ∈ Finset.range (n + 1), (T^[k] g : Lp ℝ 1 μ) s ≤ 0 :=
        Finset.sum_nonpos fun k hk => hcon k hk
      rw [hSum (n + 1)] at hSg_gt
      linarith
    obtain ⟨k, hk_mem, hk_pos⟩ := hex
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (K := ℝ) hk_pos
    set m : ℕ := max k m₀ + 1 with hm_def
    refine Set.mem_iUnion.mpr ⟨m, hsG, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
    · exact Finset.mem_range.mpr
        (lt_of_le_of_lt (le_max_left k m₀) (Nat.lt_succ_self (max k m₀)))
    · have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((m₀ : ℝ) + 1) :=
        Nat.one_div_le_one_div (le_max_right k m₀ |>.trans (Nat.le_succ (max k m₀)))
      exact hle.trans_lt hm₀
  have hbound : ∀ m : ℕ, ENNReal.ofReal r * μ (B m) ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ := by
    intro m
    exact mul_measure_le_lintegral_of_inter_subset hT g hg hr (hB_meas m) (hB_fin m).ne
      (Eventually.of_forall fun s hs => hs.1)
  have hunion_eq : μ G = ⨆ m : ℕ, μ (B m) := by
    have h₁ : μ G ≤ μ (⋃ m : ℕ, B m) := by
      refine measure_mono_ae ?_
      filter_upwards [hG_le_union] with s hs hG_s
      exact hs hG_s
    have h₂ : μ (⋃ m : ℕ, B m) ≤ μ G := by
      refine measure_mono ?_
      intro s hs
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
      exact hm.1
    have h₃ : μ (⋃ m : ℕ, B m) = ⨆ m : ℕ, μ (B m) := hB_mono.measure_iUnion
    rw [← h₃]
    exact le_antisymm h₁ h₂
  calc ENNReal.ofReal r * μ G
      = ENNReal.ofReal r * ⨆ m : ℕ, μ (B m) := by rw [hunion_eq]
    _ = ⨆ m : ℕ, ENNReal.ofReal r * μ (B m) := ENNReal.mul_iSup _ _
    _ ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ := iSup_le hbound

/-- [kallenberg2021], Lemma 26.3 (ii), generalized to operators that satisfy the condition on `L¹`
alone: for `f` in `L¹` and `r > 0`, one has `r μ{M f > 2r} ≤ μ(f ; f > r)`. Both sides are written
in `[0, ∞]`, and the right-hand side is finite. -/
theorem mul_measure_maximalAverage_gt_le_of_onL1 (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage T f s} ≤
      ∫⁻ s in {s | r < f s}, ENNReal.ofReal (f s) ∂μ := by
  classical
  set G : Set S := {s | r < f s} with hG_def
  have hG_meas : MeasurableSet G :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable
  have hG_null : NullMeasurableSet G μ := hG_meas.nullMeasurableSet
  set g : Lp ℝ 1 μ := ((Lp.memLp f).indicator hG_null).toLp (G.indicator (f : S → ℝ)) with hg_def
  have hg_coe : (g : S → ℝ) =ᵐ[μ] G.indicator (f : S → ℝ) :=
    MemLp.coeFn_toLp ((Lp.memLp f).indicator hG_null)
  have hg_nonneg : 0 ≤ g := by
    refine (Lp.coeFn_nonneg g).mp ?_
    filter_upwards [hg_coe] with s hs
    rw [hs]
    simp only [Pi.zero_apply]
    by_cases hsG : s ∈ G
    · rw [Set.indicator_of_mem hsG]
      have : r < f s := hsG
      linarith
    · rw [Set.indicator_of_notMem hsG]
  have hfg_le : ∀ᵐ s ∂μ, (f - g : Lp ℝ 1 μ) s ≤ r := by
    filter_upwards [hg_coe, Lp.coeFn_sub f g] with s hgs hsub
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hgs]
    by_cases hsG : s ∈ G
    · rw [Set.indicator_of_mem hsG]
      linarith
    · rw [Set.indicator_of_notMem hsG]
      have : ¬ (r < f s) := hsG
      linarith
  have hiter : ∀ᵐ s ∂μ, ∀ k : ℕ, (T^[k] (f - g) : Lp ℝ 1 μ) s ≤ r :=
    ae_all_iff.2 fun k => ae_iterate_map_le_of_ae_le hT (f - g) hr.le hfg_le k
  have hsubS := ae_birkhoffSum_sub_apply (T := T) f g
  have hsumfg := ae_birkhoffSum_eq_sum (T := T) (f - g)
  have hsumf := ae_birkhoffSum_eq_sum (T := T) f
  have hsumg := ae_birkhoffSum_eq_sum (T := T) g
  have hAvgf := ae_birkhoffAverage_coe_eq (U := T) f
  have hAvgg := ae_birkhoffAverage_coe_eq (U := T) g
  have hA_le : ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffAverage ℝ T id (n + 1) f : Lp ℝ 1 μ) s ≤
        (birkhoffAverage ℝ T id (n + 1) g : Lp ℝ 1 μ) s + r := by
    filter_upwards [hiter, hsubS, hsumfg, hsumf, hsumg, hAvgf, hAvgg] with s hiter hsubS
      hsumfg hsumf hsumg hAvgf hAvgg n
    have hsum_le : ∑ k ∈ Finset.range (n + 1), (T^[k] (f - g) : Lp ℝ 1 μ) s ≤
        ((n + 1 : ℕ) : ℝ) * r := by
      calc ∑ k ∈ Finset.range (n + 1), (T^[k] (f - g) : Lp ℝ 1 μ) s
          ≤ ∑ _k ∈ Finset.range (n + 1), r := Finset.sum_le_sum fun k _ => hiter k
        _ = ((n + 1 : ℕ) : ℝ) * r := by simp
    have hS_le : (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ) s ≤
        (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s + ((n + 1 : ℕ) : ℝ) * r := by
      have h1 := hsubS (n + 1)
      rw [hsumfg (n + 1)] at h1
      linarith
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hAvgf (n + 1), hAvgg (n + 1), ← hsumf (n + 1), ← hsumg (n + 1)]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ) s
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
            ((birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s + ((n + 1 : ℕ) : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hNpos.le)
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ * (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s + r := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hsubset : ∀ᵐ s ∂μ, ((2 * r : ℝ) : EReal) < maximalAverage T f s →
      (r : EReal) < maximalAverage T g s := by
    filter_upwards [hA_le] with s hA_le hlt
    rw [maximalAverage, lt_iSup_iff] at hlt
    obtain ⟨n, hn⟩ := hlt
    rw [EReal.coe_lt_coe_iff] at hn
    have hle := hA_le n
    have hlt' : r < (birkhoffAverage ℝ T id (n + 1) g : Lp ℝ 1 μ) s := by linarith
    calc (r : EReal) < ((birkhoffAverage ℝ T id (n + 1) g : Lp ℝ 1 μ) s : ℝ) :=
          EReal.coe_lt_coe_iff.mpr hlt'
      _ ≤ maximalAverage T g s := by
          rw [maximalAverage]
          exact le_iSup (fun m : ℕ =>
            (((birkhoffAverage ℝ T id (m + 1) g : Lp ℝ 1 μ) s : ℝ) : EReal)) n
  have hmeasure_le :
      μ {s | ((2 * r : ℝ) : EReal) < maximalAverage T f s} ≤
        μ {s | (r : EReal) < maximalAverage T g s} := by
    refine measure_mono_ae ?_
    filter_upwards [hsubset] with s hs
    exact hs
  have hlintegral_eq : ∫⁻ s, ENNReal.ofReal (g s) ∂μ =
      ∫⁻ s in G, ENNReal.ofReal (f s) ∂μ := by
    have h_ae : (fun s => ENNReal.ofReal (g s)) =ᵐ[μ]
        G.indicator (fun s => ENNReal.ofReal (f s)) := by
      filter_upwards [hg_coe] with s hgs
      rw [hgs]
      by_cases hsG : s ∈ G
      · rw [Set.indicator_of_mem hsG, Set.indicator_of_mem hsG]
      · rw [Set.indicator_of_notMem hsG, Set.indicator_of_notMem hsG, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae h_ae, lintegral_indicator hG_meas]
  calc ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage T f s}
      ≤ ENNReal.ofReal r * μ {s | (r : EReal) < maximalAverage T g s} := by
        gcongr
    _ ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ :=
        mul_measure_maximalAverage_gt_le_lintegral hT g hg_nonneg hr
    _ = ∫⁻ s in G, ENNReal.ofReal (f s) ∂μ := hlintegral_eq

end Kallenberg.Internal.ErgodicTheory
