/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real

/-! # Auxiliary results: Theorem 10.24

Helper lemmas for the existence of a global solution to the linear equation of
`[kallenberg2021], Theorem 10.24`, as an iteration of a contraction. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

/-! ### General regularity of primitive integrals -/

private lemma nodeHazExi_integral_Ioc_rightContinuous {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) (t₀ : ℝ≥0) :
    ContinuousWithinAt (fun t => ∫ s in Set.Ioc 0 t, g s ∂a) (Set.Ioi t₀) t₀ := by
  have hF : ∀ r, (∫ s in Set.Ioc 0 r, g s ∂a) = ∫ s, (Set.Ioc 0 r).indicator g s ∂a :=
    fun r => (integral_indicator measurableSet_Ioc).symm
  have hbound : Integrable ((Set.Ioc 0 (t₀ + 1)).indicator (fun s => |g s|)) a := by
    exact integrable_indicator_Ioc_of_abs_le (a := a)
      (continuous_abs.measurable.comp hgm) (C := C)
      (fun s => by simpa using hg s) (t₀ + 1)
  have hmeas : ∀ᶠ r in 𝓝[>] t₀,
      AEStronglyMeasurable ((Set.Ioc 0 r).indicator g) a :=
    Eventually.of_forall (fun r => (hgm.indicator measurableSet_Ioc).aestronglyMeasurable)
  have hbd : ∀ᶠ r in 𝓝[>] t₀,
      ∀ᵐ s ∂a,
        ‖(Set.Ioc 0 r).indicator g s‖ ≤ (Set.Ioc 0 (t₀ + 1)).indicator (fun s => |g s|) s := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ zero_lt_one)] with r hr
    refine Eventually.of_forall (fun s => ?_)
    by_cases hs : s ∈ Set.Ioc 0 r
    · have hs' : s ∈ Set.Ioc 0 (t₀ + 1) := Set.Ioc_subset_Ioc_right hr.2.le hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) s
  have hlim : ∀ᵐ s ∂a,
      Tendsto (fun r => (Set.Ioc 0 r).indicator g s) (𝓝[>] t₀)
        (𝓝 ((Set.Ioc 0 t₀).indicator g s)) := by
    refine Eventually.of_forall (fun s => ?_)
    by_cases hs : s ∈ Set.Ioc 0 t₀
    · have hev : ∀ᶠ r in 𝓝[>] t₀, (Set.Ioc 0 r).indicator g s = g s := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact Set.indicator_of_mem (show s ∈ Set.Ioc 0 r from ⟨hs.1, le_trans hs.2 hr.le⟩) g
      rw [Set.indicator_of_mem hs]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
    · have hev : ∀ᶠ r in 𝓝[>] t₀, (Set.Ioc 0 r).indicator g s = 0 := by
        by_cases hs0 : 0 < s
        · have hst : t₀ < s := lt_of_not_ge (fun h => hs ⟨hs0, h⟩)
          filter_upwards [Ioo_mem_nhdsGT hst] with r hr
          exact Set.indicator_of_notMem (fun h => not_lt_of_ge h.2 hr.2) g
        · exact Eventually.of_forall (fun r =>
            Set.indicator_of_notMem (fun h => hs0 h.1) g)
      rw [Set.indicator_of_notMem hs]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  have hmain : Tendsto (fun r => ∫ s, (Set.Ioc 0 r).indicator g s ∂a) (𝓝[>] t₀)
      (𝓝 (∫ s, (Set.Ioc 0 t₀).indicator g s ∂a)) :=
    tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc 0 (t₀ + 1)).indicator (fun s => |g s|)) hmeas hbd hbound hlim
  change Tendsto (fun t => ∫ s in Set.Ioc 0 t, g s ∂a) (𝓝[>] t₀)
    (𝓝 (∫ s in Set.Ioc 0 t₀, g s ∂a))
  rw [hF t₀]
  exact hmain.congr' (Eventually.of_forall (fun r => Eq.symm (hF r)))

private lemma nodeHazExi_integral_Ioc_tendsto_nhdsLT_zero {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) (t₀ : ℝ≥0) :
    Tendsto (fun r => ∫ s in Set.Ioc 0 r, g s ∂a) (𝓝[<] t₀)
      (𝓝 (∫ s in Set.Ioo 0 t₀, g s ∂a)) := by
  by_cases ht : t₀ = 0
  · subst ht
    have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [hbot]
    exact tendsto_bot
  · exact tendsto_integral_Ioc_nhdsLT hgm hg (pos_iff_ne_zero.mpr ht)

private lemma nodeHazExi_integral_Ioc_isCadlag {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) :
    IsCadlag (fun t => ∫ s in Set.Ioc 0 t, g s ∂a) ∧
      ∀ t, Function.leftLim (fun t => ∫ s in Set.Ioc 0 t, g s ∂a) t =
        ∫ s in Set.Ioo 0 t, g s ∂a := by
  constructor
  · refine ⟨fun t₀ => nodeHazExi_integral_Ioc_rightContinuous hgm hg t₀, fun t₀ => ?_⟩
    exact ⟨∫ s in Set.Ioo 0 t₀, g s ∂a,
      nodeHazExi_integral_Ioc_tendsto_nhdsLT_zero hgm hg t₀⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      rw [leftLim_eq_of_isBot (f := fun t => ∫ s in Set.Ioc 0 t, g s ∂a) (a := 0)
        (fun _ => zero_le)]
      simp
    · have ht₀ : 0 < t := pos_iff_ne_zero.mpr ht
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
      exact leftLim_eq_of_tendsto (tendsto_integral_Ioc_nhdsLT hgm hg ht₀)

/-! ### Measurability of càdlàg functions and their left limits -/

private lemma nodeHazExi_integrableOn_leftLim_of_bound {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (t : ℝ≥0) :
    IntegrableOn (Function.leftLim f) (Set.Ioc 0 t) a := by
  refine IntegrableOn.of_bound (measure_lt_top a _)
    (measurable_leftLim_of_isCadlag hf).aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => by
    rw [Real.norm_eq_abs]
    exact abs_leftLim_le_of_abs_le hf hC s)

/-! ### The measure function and its exponential weight -/

private noncomputable def nodeHazExi_A (a : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  a.real (Set.Ioc 0 t)

private noncomputable def nodeHazExi_E (a : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  Real.exp (2 * nodeHazExi_A a t)

private noncomputable def nodeHazExi_B (a : Measure ℝ≥0) : ℝ :=
  Real.exp (2 * a.real Set.univ)

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_A_eq_integral (t : ℝ≥0) :
    nodeHazExi_A a t = ∫ _ in Set.Ioc 0 t, (1 : ℝ) ∂a := by
  rw [setIntegral_one_eq_measureReal]
  rfl

private lemma nodeHazExi_A_monotone : Monotone (nodeHazExi_A a) := fun _ _ hst =>
  measureReal_mono (Set.Ioc_subset_Ioc_right hst) (measure_ne_top a _)

private lemma nodeHazExi_A_le_univ (t : ℝ≥0) : nodeHazExi_A a t ≤ a.real Set.univ :=
  measureReal_mono (Set.subset_univ _) (measure_ne_top a _)

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_A_zero : nodeHazExi_A a 0 = 0 := by
  simp [nodeHazExi_A]

private lemma nodeHazExi_A_isCadlag : IsCadlag (nodeHazExi_A a) := by
  have h := (nodeHazExi_integral_Ioc_isCadlag (a := a) (g := fun _ : ℝ≥0 => (1 : ℝ))
    measurable_const (C := 1) (fun t => by simp)).1
  convert h using 1
  funext t
  exact nodeHazExi_A_eq_integral (a := a) t

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_E_pos (t : ℝ≥0) : 0 < nodeHazExi_E a t := Real.exp_pos _

private lemma nodeHazExi_E_monotone : Monotone (nodeHazExi_E a) := by
  intro s t hst
  unfold nodeHazExi_E
  exact Real.exp_le_exp.mpr (by linarith [nodeHazExi_A_monotone (a := a) hst])

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_E_zero : nodeHazExi_E a 0 = 1 := by
  simp [nodeHazExi_E, nodeHazExi_A_zero]

private lemma nodeHazExi_E_le_B (t : ℝ≥0) : nodeHazExi_E a t ≤ nodeHazExi_B a := by
  unfold nodeHazExi_E nodeHazExi_B
  exact Real.exp_le_exp.mpr (by linarith [nodeHazExi_A_le_univ (a := a) t])

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_B_pos : 0 < nodeHazExi_B a := Real.exp_pos _

private lemma nodeHazExi_E_isCadlag : IsCadlag (nodeHazExi_E a) := by
  have hfun : nodeHazExi_E a = (fun x : ℝ => Real.exp (2 * x)) ∘ nodeHazExi_A a := rfl
  rw [hfun]
  exact nodeHazExi_A_isCadlag.continuous_comp (by fun_prop)

private lemma nodeHazExi_one_le_E_leftLim (s : ℝ≥0) :
    1 ≤ Function.leftLim (nodeHazExi_E a) s := by
  by_cases hs : s = 0
  · subst hs
    rw [leftLim_eq_of_isBot (f := nodeHazExi_E a) (a := 0) (fun _ => zero_le)]
    rw [nodeHazExi_E_zero]
  · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
    have h := (nodeHazExi_E_monotone (a := a)).le_leftLim (x := 0) (y := s) hs0
    rwa [nodeHazExi_E_zero] at h

private lemma nodeHazExi_E_leftLim_le_B (s : ℝ≥0) :
    Function.leftLim (nodeHazExi_E a) s ≤ nodeHazExi_B a :=
  ((nodeHazExi_E_monotone (a := a)).leftLim_le le_rfl).trans (nodeHazExi_E_le_B (a := a) s)

/-! ### The exponential weight estimate -/

private noncomputable def nodeHazExi_q (N : ℕ) : ℕ := 2 ^ N

private lemma nodeHazExi_q_pos (N : ℕ) : 0 < nodeHazExi_q N := Nat.two_pow_pos N

private noncomputable def nodeHazExi_u (t : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  t * (k : ℝ≥0) / (nodeHazExi_q N : ℝ≥0)

private lemma nodeHazExi_u_zero (t : ℝ≥0) (N : ℕ) : nodeHazExi_u t N 0 = 0 := by
  simp [nodeHazExi_u]

private lemma nodeHazExi_u_last (t : ℝ≥0) (N : ℕ) :
    nodeHazExi_u t N (nodeHazExi_q N) = t := by
  unfold nodeHazExi_u
  have hq : (nodeHazExi_q N : ℝ≥0) ≠ 0 := by
    exact_mod_cast (nodeHazExi_q_pos N).ne'
  exact mul_div_cancel_right₀ t hq

private lemma nodeHazExi_u_mono (t : ℝ≥0) (N : ℕ) : Monotone (nodeHazExi_u t N) := by
  intro k l hkl
  unfold nodeHazExi_u
  have hcast : (k : ℝ≥0) ≤ (l : ℝ≥0) := by exact_mod_cast hkl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (bot_le)) (bot_le)

private lemma nodeHazExi_cell_spec {t s : ℝ≥0} (ht : 0 < t) (hs : s ∈ Set.Ioc 0 t) (N : ℕ) :
    ⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1 < nodeHazExi_q N ∧
      nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1) < s ∧
        s ≤ nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1 + 1) := by
  set q : ℕ := nodeHazExi_q N with hqdef
  set y : ℝ≥0 := s * (q : ℝ≥0) / t with hydef
  set idx : ℕ := ⌈y⌉₊ - 1 with hidxdef
  have hqpos : 0 < q := nodeHazExi_q_pos N
  have hypos : 0 < y := by
    rw [hydef]
    exact div_pos (mul_pos hs.1 (Nat.cast_pos.mpr hqpos)) ht
  have hy_le_q : y ≤ (q : ℝ≥0) := by
    rw [hydef, div_le_iff₀ ht]
    calc s * (q : ℝ≥0) ≤ t * (q : ℝ≥0) := mul_le_mul_of_nonneg_right hs.2 (bot_le)
      _ = (q : ℝ≥0) * t := mul_comm _ _
  have hceil_pos : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr hypos
  have hidx_spec := (Nat.ceil_eq_iff (a := y) (n := ⌈y⌉₊) (by omega : ⌈y⌉₊ ≠ 0)).mp rfl
  have hidx_lt_y : (idx : ℝ≥0) < y := by
    simpa [hidxdef] using hidx_spec.1
  have hy_le_succ : y ≤ ((idx + 1 : ℕ) : ℝ≥0) := by
    have h : idx + 1 = ⌈y⌉₊ := by
      rw [hidxdef]
      exact Nat.sub_add_cancel hceil_pos
    rw [h]
    exact Nat.le_ceil y
  have hidx_lt_q : idx < q := by
    have hceilq : ⌈y⌉₊ ≤ q := Nat.ceil_le.mpr hy_le_q
    omega
  refine ⟨hidx_lt_q, ?_, ?_⟩
  · unfold nodeHazExi_u
    change t * (idx : ℝ≥0) / (q : ℝ≥0) < s
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hqpos)]
    have h1 : (idx : ℝ≥0) * t < s * (q : ℝ≥0) := by
      have h2 := mul_lt_mul_of_pos_right hidx_lt_y ht
      rwa [div_mul_cancel₀ _ ht.ne'] at h2
    calc t * (idx : ℝ≥0) = (idx : ℝ≥0) * t := mul_comm _ _
      _ < s * (q : ℝ≥0) := h1
  · unfold nodeHazExi_u
    change s ≤ t * ((idx + 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hqpos)]
    have h1 := mul_le_mul_of_nonneg_right hy_le_succ ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at h1
    rwa [mul_comm (((idx + 1 : ℕ) : ℝ≥0)) t] at h1

private lemma nodeHazExi_tendsto_div_q (t : ℝ≥0) :
    Tendsto (fun N => t / (nodeHazExi_q N : ℝ≥0)) atTop (𝓝 0) := by
  have hco : Tendsto (fun N : ℕ => (((t / (nodeHazExi_q N : ℝ≥0) : ℝ≥0)) : ℝ))
      atTop (𝓝 ((0 : ℝ≥0) : ℝ)) := by
    have hcast : ∀ N, (((t / (nodeHazExi_q N : ℝ≥0)) : ℝ≥0) : ℝ) =
        (t : ℝ) / (2 : ℝ) ^ N := by
      intro N
      simp [nodeHazExi_q, NNReal.coe_div, NNReal.coe_pow]
    simp_rw [hcast]
    have hpow : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hmul : Tendsto (fun N : ℕ => (t : ℝ) * ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 ((t : ℝ) * 0)) :=
      tendsto_const_nhds.mul hpow
    simpa [div_eq_mul_inv] using hmul
  exact NNReal.tendsto_coe.mp hco

private lemma nodeHazExi_u_idx_tendsto {t s : ℝ≥0} (ht : 0 < t) (hs : s ∈ Set.Ioc 0 t) :
    Tendsto (fun N => nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1))
      atTop (𝓝 s) := by
  have hle : ∀ N, s - t / (nodeHazExi_q N : ℝ≥0) ≤
      nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1) := by
    intro N
    have hspec := (nodeHazExi_cell_spec ht hs N).2.2
    have hsucc : nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1 + 1) =
        nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1) +
          t / (nodeHazExi_q N : ℝ≥0) := by
      unfold nodeHazExi_u
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div]
    rw [hsucc] at hspec
    exact tsub_le_iff_right.mpr hspec
  have hlower : Tendsto (fun N => s - t / (nodeHazExi_q N : ℝ≥0)) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub (nodeHazExi_tendsto_div_q t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds hle
    (fun N => (nodeHazExi_cell_spec ht hs N).2.1.le)

private noncomputable def nodeHazExi_step (a : Measure ℝ≥0) (t : ℝ≥0) (N : ℕ) (s : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range (nodeHazExi_q N),
    (Set.Ioc (nodeHazExi_u t N k) (nodeHazExi_u t N (k + 1))).indicator
      (fun _ => nodeHazExi_E a (nodeHazExi_u t N k)) s

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_step_measurable (t : ℝ≥0) (N : ℕ) :
    Measurable (nodeHazExi_step a t N) := by
  unfold nodeHazExi_step
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.indicator measurableSet_Ioc

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_step_eq_of_mem {t s : ℝ≥0} (ht : 0 < t) (hs : s ∈ Set.Ioc 0 t) (N : ℕ) :
    nodeHazExi_step a t N s =
      nodeHazExi_E a (nodeHazExi_u t N (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1)) := by
  set idx : ℕ := ⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1 with hidxdef
  have hspec := nodeHazExi_cell_spec ht hs N
  unfold nodeHazExi_step
  rw [Finset.sum_eq_single idx]
  · exact Set.indicator_of_mem
      (show s ∈ Set.Ioc (nodeHazExi_u t N idx) (nodeHazExi_u t N (idx + 1)) from
        ⟨hspec.2.1, hspec.2.2⟩) _
  · intro k _ hne
    have hnot : s ∉ Set.Ioc (nodeHazExi_u t N k) (nodeHazExi_u t N (k + 1)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · intro hmem
        have hle : nodeHazExi_u t N (k + 1) ≤ nodeHazExi_u t N idx :=
          nodeHazExi_u_mono t N (Nat.succ_le_of_lt hlt)
        exact not_lt_of_ge (hmem.2.trans hle) hspec.2.1
      · intro hmem
        have hle : nodeHazExi_u t N (idx + 1) ≤ nodeHazExi_u t N k :=
          nodeHazExi_u_mono t N (Nat.succ_le_of_lt hgt)
        exact not_lt_of_ge (hspec.2.2.trans hle) hmem.1
    exact Set.indicator_of_notMem hnot _
  · intro hidx
    exact absurd (Finset.mem_range.mpr hspec.1) hidx

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_step_compl {t s : ℝ≥0} (hs : s ∉ Set.Ioc 0 t) (N : ℕ) :
    nodeHazExi_step a t N s = 0 := by
  unfold nodeHazExi_step
  refine Finset.sum_eq_zero (fun k hk => ?_)
  rw [Set.indicator_of_notMem]
  intro hmem
  have hklt : k < nodeHazExi_q N := Finset.mem_range.mp hk
  have h1 : (0 : ℝ≥0) ≤ nodeHazExi_u t N k := bot_le
  have h2 : nodeHazExi_u t N (k + 1) ≤ t := by
    calc nodeHazExi_u t N (k + 1) ≤ nodeHazExi_u t N (nodeHazExi_q N) :=
          nodeHazExi_u_mono t N (Nat.succ_le_of_lt hklt)
      _ = t := nodeHazExi_u_last t N
  exact hs ⟨lt_of_le_of_lt h1 hmem.1, hmem.2.trans h2⟩

private lemma nodeHazExi_integral_step (t : ℝ≥0) (N : ℕ) :
    (∫ s in Set.Ioc 0 t, nodeHazExi_step a t N s ∂a) =
      ∑ k ∈ Finset.range (nodeHazExi_q N),
        nodeHazExi_E a (nodeHazExi_u t N k) *
          a.real (Set.Ioc (nodeHazExi_u t N k) (nodeHazExi_u t N (k + 1))) := by
  have hcompl : ∀ s, s ∉ Set.Ioc 0 t → nodeHazExi_step a t N s = 0 :=
    fun s hs => nodeHazExi_step_compl hs N
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  unfold nodeHazExi_step
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm]
  · intro k _
    exact (integrableOn_const (C := nodeHazExi_E a (nodeHazExi_u t N k))
      (s := Set.Ioc (nodeHazExi_u t N k) (nodeHazExi_u t N (k + 1)))
      (measure_ne_top a _)).integrable_indicator measurableSet_Ioc

private lemma nodeHazExi_E_sub_ge {u v : ℝ≥0} (huv : u ≤ v) :
    2 * nodeHazExi_E a u * a.real (Set.Ioc u v) ≤
      nodeHazExi_E a v - nodeHazExi_E a u := by
  have hunion : Set.Ioc 0 v = Set.Ioc 0 u ∪ Set.Ioc u v := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨h0x, hxv⟩
      rcases le_or_gt x u with hxu | hxu
      · exact Or.inl ⟨h0x, hxu⟩
      · exact Or.inr ⟨hxu, hxv⟩
    · rintro (⟨h0x, hxu⟩ | ⟨hux, hxv⟩)
      · exact ⟨h0x, hxu.trans huv⟩
      · exact ⟨lt_of_le_of_lt (bot_le) hux, hxv⟩
  have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioc u v) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2.1
  have hreal : nodeHazExi_A a v = nodeHazExi_A a u + a.real (Set.Ioc u v) := by
    unfold nodeHazExi_A
    rw [hunion, measureReal_union hdisj measurableSet_Ioc]
  have hE : nodeHazExi_E a v =
      nodeHazExi_E a u * Real.exp (2 * a.real (Set.Ioc u v)) := by
    unfold nodeHazExi_E
    rw [hreal, mul_add, Real.exp_add]
  have hexp : 1 + 2 * a.real (Set.Ioc u v) ≤ Real.exp (2 * a.real (Set.Ioc u v)) := by
    linarith [Real.add_one_le_exp (2 * a.real (Set.Ioc u v))]
  have hEu : 0 < nodeHazExi_E a u := nodeHazExi_E_pos u
  have hmul := mul_le_mul_of_nonneg_left hexp hEu.le
  rw [hE]
  nlinarith

private lemma nodeHazExi_integral_step_le (t : ℝ≥0) (N : ℕ) :
    (∫ s in Set.Ioc 0 t, nodeHazExi_step a t N s ∂a) ≤
      ∑ k ∈ Finset.range (nodeHazExi_q N),
        (nodeHazExi_E a (nodeHazExi_u t N (k + 1)) -
          nodeHazExi_E a (nodeHazExi_u t N k)) / 2 := by
  rw [nodeHazExi_integral_step]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have huv : nodeHazExi_u t N k ≤ nodeHazExi_u t N (k + 1) :=
    nodeHazExi_u_mono t N (Nat.le_succ k)
  have h := nodeHazExi_E_sub_ge (a := a) huv
  linarith

private lemma nodeHazExi_sum_range_sub (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, (f (k + 1) - f k) = f M - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma nodeHazExi_step_bound (t : ℝ≥0) (N : ℕ) :
    (∫ s in Set.Ioc 0 t, nodeHazExi_step a t N s ∂a) ≤
      (nodeHazExi_E a t - 1) / 2 := by
  refine (nodeHazExi_integral_step_le t N).trans ?_
  have hsum : (∑ k ∈ Finset.range (nodeHazExi_q N),
      (nodeHazExi_E a (nodeHazExi_u t N (k + 1)) -
        nodeHazExi_E a (nodeHazExi_u t N k)) / 2) = (nodeHazExi_E a t - 1) / 2 := by
    rw [← Finset.sum_div,
      nodeHazExi_sum_range_sub (fun k => nodeHazExi_E a (nodeHazExi_u t N k))]
    rw [nodeHazExi_u_last, nodeHazExi_u_zero, nodeHazExi_E_zero]
  rw [hsum]

private lemma nodeHazExi_weight_le (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_E a) s ∂a) ≤
      (nodeHazExi_E a t - 1) / 2 := by
  by_cases ht : t = 0
  · subst ht
    simp [nodeHazExi_E_zero]
  · have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    have hlim : ∀ᵐ s ∂(a.restrict (Set.Ioc 0 t)),
        Tendsto (fun N => nodeHazExi_step a t N s) atTop
          (𝓝 (Function.leftLim (nodeHazExi_E a) s)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
      have hmem : Tendsto (fun N => nodeHazExi_u t N
          (⌈s * (nodeHazExi_q N : ℝ≥0) / t⌉₊ - 1)) atTop (𝓝[<] s) :=
        tendsto_nhdsWithin_iff.2 ⟨nodeHazExi_u_idx_tendsto ht0 hs,
          Eventually.of_forall (fun N => (nodeHazExi_cell_spec ht0 hs N).2.1)⟩
      have hE := ((nodeHazExi_E_isCadlag (a := a)).tendsto_nhdsLT_leftLim s).comp hmem
      refine hE.congr' (Eventually.of_forall (fun N => ?_))
      exact (nodeHazExi_step_eq_of_mem ht0 hs N).symm
    have hmeas : ∀ N, AEStronglyMeasurable (nodeHazExi_step a t N)
        (a.restrict (Set.Ioc 0 t)) :=
      fun N => (nodeHazExi_step_measurable (a := a) t N).aestronglyMeasurable
    have hbound : Integrable (fun _ : ℝ≥0 => nodeHazExi_B a)
        (a.restrict (Set.Ioc 0 t)) :=
      integrableOn_const (C := nodeHazExi_B a) (s := Set.Ioc 0 t) (measure_ne_top a _)
    have hbdd : ∀ N, ∀ᵐ s ∂(a.restrict (Set.Ioc 0 t)),
        ‖nodeHazExi_step a t N s‖ ≤ nodeHazExi_B a := by
      intro N
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
      rw [Real.norm_eq_abs, nodeHazExi_step_eq_of_mem ht0 hs N,
        abs_of_pos (nodeHazExi_E_pos (a := a) (nodeHazExi_u t N _))]
      exact nodeHazExi_E_le_B (a := a) _
    have hconv := tendsto_integral_of_dominated_convergence
      (μ := a.restrict (Set.Ioc 0 t))
      (F := fun N => nodeHazExi_step a t N)
      (f := Function.leftLim (nodeHazExi_E a))
      (fun _ => nodeHazExi_B a) hmeas hbound hbdd hlim
    exact le_of_tendsto hconv
      (Eventually.of_forall (fun N => nodeHazExi_step_bound t N))

/-! ### The contraction estimate -/

private lemma nodeHazExi_abs_leftLim_le_mul {d : ℝ≥0 → ℝ} (hd : IsCadlag d) {C : ℝ}
    (hd_bound : ∀ t, |d t| ≤ C * nodeHazExi_E a t) {s : ℝ≥0} (hs : 0 < s) :
    |Function.leftLim d s| ≤ C * Function.leftLim (nodeHazExi_E a) s := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hf : Tendsto (fun x => |d x|) (𝓝[<] s) (𝓝 |Function.leftLim d s|) :=
    (continuous_abs.tendsto _).comp (hd.tendsto_nhdsLT_leftLim s)
  have hg : Tendsto (fun x => C * nodeHazExi_E a x) (𝓝[<] s)
      (𝓝 (C * Function.leftLim (nodeHazExi_E a) s)) :=
    (tendsto_const_nhds (x := C)).mul
      ((nodeHazExi_E_isCadlag (a := a)).tendsto_nhdsLT_leftLim s)
  exact le_of_tendsto_of_tendsto' hf hg hd_bound

private lemma nodeHazExi_contraction {d : ℝ≥0 → ℝ} (hd : IsCadlag d) {C : ℝ} (hC0 : 0 ≤ C)
    (hd_bound : ∀ t, |d t| ≤ C * nodeHazExi_E a t) (t : ℝ≥0) :
    |∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a| ≤ (C / 2) * nodeHazExi_E a t := by
  by_cases ht : t = 0
  · subst ht
    simp [nodeHazExi_E_zero]
    linarith
  · have hbound_d : ∀ s, |d s| ≤ C * nodeHazExi_B a := fun s => by
      have hE := nodeHazExi_E_le_B (a := a) s
      exact (hd_bound s).trans (mul_le_mul_of_nonneg_left hE hC0)
    have hint_abs : IntegrableOn (fun s => |Function.leftLim d s|) (Set.Ioc 0 t) a := by
      refine integrableOn_Ioc_of_abs_le ?_ (C := C * nodeHazExi_B a) ?_ t
      · exact continuous_abs.measurable.comp
          (measurable_leftLim_of_isCadlag hd)
      · intro s
        rw [abs_abs]
        exact abs_leftLim_le_of_abs_le hd hbound_d s
    have hint_CE : IntegrableOn (fun s => C * Function.leftLim (nodeHazExi_E a) s)
        (Set.Ioc 0 t) a := by
      refine integrableOn_Ioc_of_abs_le ?_ (C := C * nodeHazExi_B a) ?_ t
      · exact measurable_const.mul (measurable_leftLim_of_isCadlag
          (nodeHazExi_E_isCadlag (a := a)))
      · intro s
        rw [abs_mul, abs_of_nonneg hC0,
          abs_of_nonneg (le_trans zero_le_one (nodeHazExi_one_le_E_leftLim s))]
        exact mul_le_mul_of_nonneg_left (nodeHazExi_E_leftLim_le_B s) hC0
    calc
      |∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a|
          ≤ ∫ s in Set.Ioc 0 t, |Function.leftLim d s| ∂a := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc 0 t, C * Function.leftLim (nodeHazExi_E a) s ∂a := by
            refine setIntegral_mono_on hint_abs hint_CE measurableSet_Ioc (fun s hs => ?_)
            exact nodeHazExi_abs_leftLim_le_mul hd hd_bound hs.1
      _ = C * ∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_E a) s ∂a := by
            rw [integral_const_mul]
      _ ≤ C * ((nodeHazExi_E a t - 1) / 2) := by
            gcongr
            exact nodeHazExi_weight_le (a := a) t
      _ ≤ (C / 2) * nodeHazExi_E a t := by
            nlinarith [hC0, nodeHazExi_E_pos (a := a) t]

/-! ### The iterated solution and its convergence -/

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_leftLim_const (c : ℝ) (s : ℝ≥0) :
    Function.leftLim (fun _ : ℝ≥0 => c) s = c := by
  by_cases hs : s = 0
  · subst hs
    rw [leftLim_eq_of_isBot (f := fun _ : ℝ≥0 => c) (a := 0) (fun _ => zero_le)]
  · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    exact leftLim_eq_of_tendsto tendsto_const_nhds

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_leftLim_sub {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (s : ℝ≥0) :
    Function.leftLim (fun t => f t - g t) s =
      Function.leftLim f s - Function.leftLim g s := by
  by_cases hs : s = 0
  · subst hs
    rw [leftLim_eq_of_isBot (f := fun t => f t - g t) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := g) (a := 0) (fun _ => zero_le)]
  · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).sub (hg.tendsto_nhdsLT_leftLim s))

private lemma nodeHazExi_leftLim_le_of_tendsto {f g : ℝ≥0 → ℝ} {ε : ℝ}
    (hf : IsCadlag f) (hg : IsCadlag g) (hfg : ∀ t, |f t - g t| ≤ ε) (t : ℝ≥0) :
    |Function.leftLim f t - Function.leftLim g t| ≤ ε := by
  by_cases ht : t = 0
  · subst ht
    rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := g) (a := 0) (fun _ => zero_le)]
    exact hfg 0
  · have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hdiff : Tendsto (fun s => f s - g s) (𝓝[<] t)
        (𝓝 (Function.leftLim f t - Function.leftLim g t)) :=
      (hf.tendsto_nhdsLT_leftLim t).sub (hg.tendsto_nhdsLT_leftLim t)
    have hnorm : Tendsto (fun s => |f s - g s|) (𝓝[<] t)
        (𝓝 |Function.leftLim f t - Function.leftLim g t|) :=
      (continuous_abs.tendsto _).comp hdiff
    exact le_of_tendsto hnorm (Eventually.of_forall hfg)

private noncomputable def nodeHazExi_z (a : Measure ℝ≥0) : ℕ → ℝ≥0 → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => 1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_z a n) s ∂a

private noncomputable def nodeHazExi_d (a : Measure ℝ≥0) (n : ℕ) : ℝ≥0 → ℝ :=
  fun t => nodeHazExi_z a (n + 1) t - nodeHazExi_z a n t

private lemma nodeHazExi_z_induction (n : ℕ) :
    IsCadlag (nodeHazExi_z a n) ∧
      (∀ t, |nodeHazExi_z a n t| ≤ 1 + (1 - (1 / 2 : ℝ) ^ n) * nodeHazExi_B a) ∧
      (∀ t, |nodeHazExi_d a n t| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * nodeHazExi_E a t) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · change IsCadlag (fun _ : ℝ≥0 => (1 : ℝ))
      exact IsCadlag.const
    · intro t
      change |(1 : ℝ)| ≤ 1 + (1 - (1 / 2 : ℝ) ^ 0) * nodeHazExi_B a
      simp
    · intro t
      have hz0 : nodeHazExi_z a 0 t = 1 := rfl
      have hz1 : nodeHazExi_z a 1 t =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_z a 0) s ∂a := rfl
      have hleft : Function.leftLim (nodeHazExi_z a 0) =
          fun _ : ℝ≥0 => (1 : ℝ) := by
        funext s
        change Function.leftLim (fun _ : ℝ≥0 => (1 : ℝ)) s = 1
        exact nodeHazExi_leftLim_const 1 s
      have hint : (∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_z a 0) s ∂a) =
          nodeHazExi_A a t := by
        rw [hleft]
        exact (nodeHazExi_A_eq_integral (a := a) t).symm
      have hdt : nodeHazExi_d a 0 t = - nodeHazExi_A a t := by
        unfold nodeHazExi_d
        rw [hz1, hz0, hint]
        ring
      rw [hdt, abs_neg, pow_zero, mul_one]
      have hA_nonneg : 0 ≤ nodeHazExi_A a t := measureReal_nonneg
      rw [abs_of_nonneg hA_nonneg]
      have hexp : 1 + 2 * nodeHazExi_A a t ≤ nodeHazExi_E a t := by
        unfold nodeHazExi_E
        linarith [Real.add_one_le_exp (2 * nodeHazExi_A a t)]
      linarith
  | succ n ih =>
    rcases ih with ⟨hz_cad, hz_bdd, hd_bdd⟩
    have hleft_meas : Measurable (Function.leftLim (nodeHazExi_z a n)) :=
      measurable_leftLim_of_isCadlag hz_cad
    have hleft_bdd : ∀ s, |Function.leftLim (nodeHazExi_z a n) s| ≤
        1 + (1 - (1 / 2 : ℝ) ^ n) * nodeHazExi_B a :=
      fun s => abs_leftLim_le_of_abs_le hz_cad hz_bdd s
    have hF_cad : IsCadlag (fun t => ∫ s in Set.Ioc 0 t,
        Function.leftLim (nodeHazExi_z a n) s ∂a) :=
      (nodeHazExi_integral_Ioc_isCadlag (a := a) hleft_meas hleft_bdd).1
    have hz_succ_cad : IsCadlag (nodeHazExi_z a (n + 1)) := by
      have hfun : nodeHazExi_z a (n + 1) =
          (fun x : ℝ => 1 - x) ∘ (fun t => ∫ s in Set.Ioc 0 t,
            Function.leftLim (nodeHazExi_z a n) s ∂a) := rfl
      rw [hfun]
      exact hF_cad.continuous_comp (by fun_prop)
    have hz_succ_bdd : ∀ t, |nodeHazExi_z a (n + 1) t| ≤
        1 + (1 - (1 / 2 : ℝ) ^ (n + 1)) * nodeHazExi_B a := by
      intro t
      have htri : |nodeHazExi_z a (n + 1) t| ≤
          |nodeHazExi_z a n t| + |nodeHazExi_d a n t| := by
        have hsum : nodeHazExi_z a (n + 1) t =
            nodeHazExi_z a n t + nodeHazExi_d a n t := by
          unfold nodeHazExi_d
          ring
        rw [hsum]
        exact abs_add_le _ _
      have hdE : |nodeHazExi_d a n t| ≤
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * nodeHazExi_B a := by
        have h1 := hd_bdd t
        have hE := nodeHazExi_E_le_B (a := a) t
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
        exact h1.trans (mul_le_mul_of_nonneg_left hE hnonneg)
      have hpow : (1 - (1 / 2 : ℝ) ^ n) + (1 / 2) * (1 / 2 : ℝ) ^ n =
          1 - (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      calc |nodeHazExi_z a (n + 1) t|
          ≤ |nodeHazExi_z a n t| + |nodeHazExi_d a n t| := htri
        _ ≤ (1 + (1 - (1 / 2 : ℝ) ^ n) * nodeHazExi_B a) +
              (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * nodeHazExi_B a :=
            add_le_add (hz_bdd t) hdE
        _ = 1 + (1 - (1 / 2 : ℝ) ^ (n + 1)) * nodeHazExi_B a := by
            rw [← hpow]
            ring
    have hd_cad : IsCadlag (nodeHazExi_d a n) := by
      have hsub : IsCadlag (fun t => nodeHazExi_z a (n + 1) t - nodeHazExi_z a n t) :=
        hz_succ_cad.sub hz_cad
      change IsCadlag (fun t => nodeHazExi_z a (n + 1) t - nodeHazExi_z a n t)
      exact hsub
    have hrel : ∀ t, nodeHazExi_d a (n + 1) t =
        -(∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_d a n) s ∂a) := by
      intro t
      have h1 : nodeHazExi_z a (n + 1 + 1) t =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_z a (n + 1)) s ∂a := rfl
      have h2 : nodeHazExi_z a (n + 1) t =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_z a n) s ∂a := rfl
      have hsub : Function.leftLim (nodeHazExi_d a n) =
          fun s => Function.leftLim (nodeHazExi_z a (n + 1)) s -
            Function.leftLim (nodeHazExi_z a n) s := by
        funext s
        exact nodeHazExi_leftLim_sub hz_succ_cad hz_cad s
      have hint1 : IntegrableOn (Function.leftLim (nodeHazExi_z a (n + 1)))
          (Set.Ioc 0 t) a :=
        nodeHazExi_integrableOn_leftLim_of_bound hz_succ_cad hz_succ_bdd t
      have hint2 : IntegrableOn (Function.leftLim (nodeHazExi_z a n)) (Set.Ioc 0 t) a :=
        nodeHazExi_integrableOn_leftLim_of_bound hz_cad hz_bdd t
      change nodeHazExi_z a (n + 1 + 1) t - nodeHazExi_z a (n + 1) t =
        -(∫ s in Set.Ioc 0 t, Function.leftLim (nodeHazExi_d a n) s ∂a)
      rw [h1, h2]
      simp_rw [hsub]
      rw [integral_sub hint1 hint2]
      ring
    refine ⟨hz_succ_cad, hz_succ_bdd, ?_⟩
    intro t
    have hcontr := nodeHazExi_contraction (a := a) hd_cad
      (C := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) (by positivity) hd_bdd t
    have hcoef : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) / 2 =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [hcoef] at hcontr
    rw [hrel t, abs_neg]
    exact hcontr

private lemma nodeHazExi_z_cadlag (n : ℕ) : IsCadlag (nodeHazExi_z a n) :=
  (nodeHazExi_z_induction (a := a) n).1

private lemma nodeHazExi_z_bound (n : ℕ) (t : ℝ≥0) :
    |nodeHazExi_z a n t| ≤ 1 + (1 - (1 / 2 : ℝ) ^ n) * nodeHazExi_B a :=
  (nodeHazExi_z_induction (a := a) n).2.1 t

private lemma nodeHazExi_d_bound (n : ℕ) (t : ℝ≥0) :
    |nodeHazExi_d a n t| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * nodeHazExi_E a t :=
  (nodeHazExi_z_induction (a := a) n).2.2 t

private lemma nodeHazExi_z_dist_succ (t : ℝ≥0) (n : ℕ) :
    dist (nodeHazExi_z a n t) (nodeHazExi_z a (n + 1) t) ≤
      ((1 / 2 : ℝ) * nodeHazExi_B a) * (1 / 2 : ℝ) ^ n := by
  rw [Real.dist_eq]
  have hd := nodeHazExi_d_bound (a := a) n t
  have habs : |nodeHazExi_z a n t - nodeHazExi_z a (n + 1) t| =
      |nodeHazExi_d a n t| := by
    unfold nodeHazExi_d
    rw [abs_sub_comm]
  rw [habs]
  have hEt := nodeHazExi_E_le_B (a := a) t
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
  have h := hd.trans (mul_le_mul_of_nonneg_left hEt hnonneg)
  calc |nodeHazExi_d a n t|
      ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * nodeHazExi_B a := h
    _ = ((1 / 2 : ℝ) * nodeHazExi_B a) * (1 / 2 : ℝ) ^ n := by ring

private lemma nodeHazExi_z_cauchy (t : ℝ≥0) :
    CauchySeq (fun n => nodeHazExi_z a n t) := by
  refine cauchySeq_of_le_geometric (f := fun n => nodeHazExi_z a n t)
    (1 / 2 : ℝ) ((1 / 2 : ℝ) * nodeHazExi_B a) (by norm_num) ?_
  intro n
  exact nodeHazExi_z_dist_succ (a := a) t n

private lemma nodeHazExi_z_tendsto_exists (t : ℝ≥0) :
    ∃ yt : ℝ, Tendsto (fun n => nodeHazExi_z a n t) atTop (𝓝 yt) :=
  cauchySeq_tendsto_of_complete (nodeHazExi_z_cauchy (a := a) t)

private lemma nodeHazExi_z_dist_le_limit (t : ℝ≥0) {yt : ℝ}
    (hy : Tendsto (fun n => nodeHazExi_z a n t) atTop (𝓝 yt)) (n : ℕ) :
    |nodeHazExi_z a n t - yt| ≤ nodeHazExi_B a * (1 / 2 : ℝ) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (f := fun n => nodeHazExi_z a n t)
    (r := (1 / 2 : ℝ)) (C := (1 / 2 : ℝ) * nodeHazExi_B a)
    (by norm_num) (nodeHazExi_z_dist_succ (a := a) t) hy n
  rw [Real.dist_eq] at h
  have hsimp : ((1 / 2 : ℝ) * nodeHazExi_B a) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) =
      nodeHazExi_B a * (1 / 2 : ℝ) ^ n := by
    norm_num
    ring
  rwa [hsimp] at h

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_tendsto_B_mul_half_pow :
    Tendsto (fun n : ℕ => nodeHazExi_B a * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := nodeHazExi_B a)).mul hpow

omit [IsFiniteMeasure a] in
private lemma nodeHazExi_leftLim_tendsto (z : ℕ → ℝ≥0 → ℝ) (y : ℝ≥0 → ℝ)
    (hz : ∀ n, IsCadlag (z n)) (hy : IsCadlag y)
    (hbd : ∀ n t, |z n t - y t| ≤ nodeHazExi_B a * (1 / 2 : ℝ) ^ n) (t : ℝ≥0) :
    Tendsto (fun n => Function.leftLim (z n) t) atTop (𝓝 (Function.leftLim y t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, nodeHazExi_B a * (1 / 2 : ℝ) ^ n < ε := by
    have h := (Metric.tendsto_nhds.mp (nodeHazExi_tendsto_B_mul_half_pow (a := a))) ε hε
    filter_upwards [h] with n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (nodeHazExi_B_pos (a := a)).le (by positivity))] at hn
  filter_upwards [hsmall] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (nodeHazExi_leftLim_le_of_tendsto (hz n) hy (fun s => hbd n s) t) hn

/-- [kallenberg2021], Theorem 10.24: there exists a sequence of càdlàg solutions of the linear
equation starting from `1` that converges uniformly to a càdlàg solution, together with the
left limits of the iterates. -/
theorem exists_linearSolution (a : Measure ℝ≥0) [IsFiniteMeasure a] :
    ∃ z : ℕ → ℝ≥0 → ℝ, z 0 = (fun _ ↦ 1) ∧
      (∀ n t, z (n + 1) t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a) ∧ (∀ n, IsCadlag (z n)) ∧
      ∃ y : ℝ≥0 → ℝ, IsCadlag y ∧ (∀ t, y t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a) ∧
        (∀ t, Tendsto (fun n ↦ z n t) atTop (𝓝 (y t))) ∧
          ∀ t, Tendsto (fun n ↦ Function.leftLim (z n) t) atTop (𝓝 (Function.leftLim y t)) := by
  classical
  let z : ℕ → ℝ≥0 → ℝ := nodeHazExi_z a
  have hz0 : z 0 = fun _ => (1 : ℝ) := rfl
  have hzsucc : ∀ n t, z (n + 1) t =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a := fun _ _ => rfl
  have hzcad : ∀ n, IsCadlag (z n) := fun n => nodeHazExi_z_cadlag (a := a) n
  have h_exists : ∀ t, ∃ yt : ℝ, Tendsto (fun n => z n t) atTop (𝓝 yt) := fun t =>
    nodeHazExi_z_tendsto_exists (a := a) t
  choose y hy using h_exists
  have hy_bd : ∀ n t, |z n t - y t| ≤ nodeHazExi_B a * (1 / 2 : ℝ) ^ n := by
    intro n t
    exact nodeHazExi_z_dist_le_limit (a := a) t (hy t) n
  have hy_cad : IsCadlag y := by
    refine isCadlag_of_uniform_limit hzcad ?_
    intro ε hε
    have hsmall := (Metric.tendsto_nhds.mp (nodeHazExi_tendsto_B_mul_half_pow (a := a))) ε hε
    rw [Filter.eventually_atTop] at hsmall
    obtain ⟨N, hN⟩ := hsmall
    refine ⟨N, fun n hn t => ?_⟩
    have hb := hy_bd n t
    have hpow_lt : nodeHazExi_B a * (1 / 2 : ℝ) ^ n < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (nodeHazExi_B_pos (a := a)).le (by positivity))] at h
    exact hb.trans hpow_lt.le
  have hleft_tendsto : ∀ t, Tendsto (fun n => Function.leftLim (z n) t) atTop
      (𝓝 (Function.leftLim y t)) :=
    fun t => nodeHazExi_leftLim_tendsto (a := a) z y hzcad hy_cad hy_bd t
  have hy_eq : ∀ t, y t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a := by
    intro t
    have hmeas : ∀ n, AEStronglyMeasurable (Function.leftLim (z n))
        (a.restrict (Set.Ioc 0 t)) :=
      fun n => (measurable_leftLim_of_isCadlag (hzcad n)).aestronglyMeasurable
    have hbound_int : Integrable (fun _ : ℝ≥0 => 1 + nodeHazExi_B a)
        (a.restrict (Set.Ioc 0 t)) :=
      integrableOn_const (C := 1 + nodeHazExi_B a) (s := Set.Ioc 0 t) (measure_ne_top a _)
    have hbdd : ∀ n, ∀ᵐ s ∂(a.restrict (Set.Ioc 0 t)),
        ‖Function.leftLim (z n) s‖ ≤ 1 + nodeHazExi_B a := by
      intro n
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => ?_)
      rw [Real.norm_eq_abs]
      have hzBdd : ∀ r, |nodeHazExi_z a n r| ≤ 1 + nodeHazExi_B a := by
        intro r
        refine (nodeHazExi_z_bound (a := a) n r).trans ?_
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        have hB := (nodeHazExi_B_pos (a := a)).le
        nlinarith
      exact abs_leftLim_le_of_abs_le (hzcad n) hzBdd s
    have hInt : Tendsto (fun n => ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a)
        atTop (𝓝 (∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a)) :=
      tendsto_integral_of_dominated_convergence
        (μ := a.restrict (Set.Ioc 0 t))
        (F := fun n => Function.leftLim (z n))
        (f := Function.leftLim y)
        (fun _ => 1 + nodeHazExi_B a) hmeas hbound_int hbdd
        (Filter.Eventually.of_forall hleft_tendsto)
    have hlim1 : Tendsto (fun n => 1 - ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a)
        atTop (𝓝 (1 - ∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a)) :=
      tendsto_const_nhds.sub hInt
    have hzshift : Tendsto (fun n => z (n + 1) t) atTop (𝓝 (y t)) :=
      (hy t).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n => 1 - ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a)
        atTop (𝓝 (y t)) :=
      Tendsto.congr' (Eventually.of_forall (fun n => (hzsucc n t).symm)) hzshift
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  exact ⟨z, hz0, hzsucc, hzcad, y, hy_cad, hy_eq, hy, hleft_tendsto⟩

end Kallenberg.Internal.Discounted
