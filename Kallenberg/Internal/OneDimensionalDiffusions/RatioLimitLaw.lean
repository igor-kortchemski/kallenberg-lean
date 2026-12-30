/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.CycleRewards
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Interpolate between complete cycles

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace RatioLimitLaw

/-- The strong law of large numbers for pairwise independent, identically distributed `ℝ≥0∞`-valued
variables of finite mean. -/
private theorem strong_law_ennreal_of_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (Y n))
    (hi : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hd : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hfin : ∫⁻ w, Y 0 w ∂μ ≠ ∞) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i w) / (n : ℝ≥0∞)) atTop
      (𝓝 (∫⁻ w, Y 0 w ∂μ)) := by
  have hfin_n : ∀ n, ∫⁻ w, Y n w ∂μ ≠ ∞ := fun n ↦ by
    simpa [(hd n).lintegral_eq] using hfin
  have htop : ∀ᵐ w ∂μ, ∀ n, Y n w ≠ ∞ := by
    rw [ae_all_iff]
    intro n
    exact (ae_lt_top (hm n) (hfin_n n)).mono fun _ hw ↦ hw.ne
  have htop0 : ∀ᵐ w ∂μ, Y 0 w < ∞ := ae_lt_top (hm 0) hfin
  let X : ℕ → Ω → ℝ := fun n w ↦ (Y n w).toReal
  have hXind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := fun i j hij ↦
    (hi hij).comp (Measurable.ennreal_toReal measurable_id) (Measurable.ennreal_toReal measurable_id)
  have hXid : ∀ n, IdentDistrib (X n) (X 0) μ μ := fun n ↦
    (hd n).comp (Measurable.ennreal_toReal measurable_id)
  have hInt : Integrable (X 0) μ :=
    integrable_toReal_of_lintegral_ne_top (hm 0).aemeasurable hfin
  have hreal := strong_law_ae_real X hInt hXind hXid
  have hIntEq : ∫ w, X 0 w ∂μ = (∫⁻ w, Y 0 w ∂μ).toReal :=
    integral_toReal (hm 0).aemeasurable htop0
  filter_upwards [htop, hreal] with w hw hlim
  have hlim' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.range n, X i w) / (n : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (∫ w, X 0 w ∂μ))) :=
    ENNReal.tendsto_ofReal hlim
  rw [hIntEq, ENNReal.ofReal_toReal hfin] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hXn_nonneg : ∀ i ∈ Finset.range n, 0 ≤ X i w := fun _ _ ↦ ENNReal.toReal_nonneg
  have hYeq : ∀ i, ENNReal.ofReal (X i w) = Y i w := fun i ↦ ENNReal.ofReal_toReal (hw i)
  have hsum : ENNReal.ofReal (∑ i ∈ Finset.range n, X i w) = ∑ i ∈ Finset.range n, Y i w := by
    rw [ENNReal.ofReal_sum_of_nonneg hXn_nonneg]
    exact Finset.sum_congr rfl fun i _ ↦ hYeq i
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [ENNReal.ofReal_div_of_pos hnpos, hsum, ENNReal.ofReal_natCast]

/-- A pointwise natural-number truncation of an element of `[0, ∞]` has that element as its
supremum. -/
private lemma iSup_min_natCast (a : ℝ≥0∞) : (⨆ k : ℕ, min a (k : ℝ≥0∞)) = a :=
  (inf_iSup_eq a _).symm.trans (by rw [ENNReal.iSup_natCast, inf_top_eq])
/-- The strong law of large numbers for pairwise independent, identically distributed `ℝ≥0∞`-valued
variables, with possibly infinite mean. -/
theorem law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (Y n))
    (hi : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hd : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i w) / (n : ℝ≥0∞)) atTop
      (𝓝 (∫⁻ w, Y 0 w ∂μ)) := by
  by_cases hfin : ∫⁻ w, Y 0 w ∂μ ≠ ∞
  · exact strong_law_ennreal_of_ne_top hm hi hd hfin
  · have hmean : ∫⁻ w, Y 0 w ∂μ = ∞ := not_not.mp hfin
    let Z : ℕ → ℕ → Ω → ℝ≥0∞ := fun k n w ↦ min (Y n w) (k : ℝ≥0∞)
    have hZmeas : ∀ k n, Measurable (Z k n) := fun k n ↦ (hm n).min measurable_const
    have hZind : ∀ k, Pairwise (fun i j ↦ IndepFun (Z k i) (Z k j) μ) := fun k i j hij ↦
      (hi hij).comp (measurable_id.min measurable_const) (measurable_id.min measurable_const)
    have hZid : ∀ k n, IdentDistrib (Z k n) (Z k 0) μ μ := fun k n ↦
      (hd n).comp (measurable_id.min measurable_const)
    have hZfin : ∀ k, ∫⁻ w, Z k 0 w ∂μ ≠ ∞ := fun k ↦ by
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) ?_
      calc ∫⁻ w, Z k 0 w ∂μ ≤ ∫⁻ _w, (k : ℝ≥0∞) ∂μ := lintegral_mono fun _ ↦ min_le_right _ _
        _ = k := by simp
    have hk_law : ∀ k, ∀ᵐ w ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Z k i w) / (n : ℝ≥0∞))
        atTop (𝓝 (∫⁻ w, Z k 0 w ∂μ)) := fun k ↦
      strong_law_ennreal_of_ne_top (hZmeas k) (hZind k) (hZid k) (hZfin k)
    have hmean_mono : Tendsto (fun k : ℕ ↦ ∫⁻ w, Z k 0 w ∂μ) atTop (𝓝 ∞) := by
      have hmono : Monotone (fun k : ℕ ↦ ∫⁻ w, Z k 0 w ∂μ) := fun k l hkl ↦
        lintegral_mono fun w ↦ min_le_min_left _ (by exact_mod_cast hkl)
      have hsup : ⨆ k : ℕ, ∫⁻ w, Z k 0 w ∂μ = ∞ := by
        rw [← lintegral_iSup (fun k ↦ hZmeas k 0) (fun k l hkl w ↦ min_le_min_left _ (by exact_mod_cast hkl))]
        have hpt : (fun w ↦ ⨆ k : ℕ, Z k 0 w) = Y 0 := by
          funext w
          exact iSup_min_natCast (Y 0 w)
        rw [hpt, hmean]
      rw [← hsup]
      exact tendsto_atTop_iSup hmono
    filter_upwards [ae_all_iff.2 hk_law] with w hw
    rw [hmean]
    refine ENNReal.tendsto_nhds_top_iff_nat.2 fun j ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop, (j : ℝ≥0∞) < ∫⁻ w, Z k 0 w ∂μ :=
      (ENNReal.tendsto_nhds_top_iff_nat.1 hmean_mono) j
    obtain ⟨k, hk⟩ := hev.exists
    have hev2 : ∀ᶠ n : ℕ in atTop, (j : ℝ≥0∞) < (∑ i ∈ Finset.range n, Z k i w) / (n : ℝ≥0∞) :=
      (tendsto_order.1 (hw k)).1 _ hk
    filter_upwards [hev2] with n hn
    refine lt_of_lt_of_le hn (ENNReal.div_le_div_right ?_ _)
    exact Finset.sum_le_sum fun i _ ↦ min_le_left _ _

/-- The reward functional is monotone in the time horizon. -/
private lemma cycleRewards_monotone (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) :
    Monotone (CycleRewards.reward f w) := fun _ _ h ↦
  lintegral_mono_set (Set.Iic_subset_Iic.2 h)

/-- The ratio `(n + 1) / n` tends to `1` in `[0, ∞]` as `n → ∞`. -/
private lemma tendsto_succ_div_natCast :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
  have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 1) := by
    simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  refine hof.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- If a monotone cumulative reward `S` is sampled at an increasing clock `T` and divided by a
natural index `n t`, then the interpolation between consecutive clock values gives the same limit
for `S t / n t`. -/
private lemma tendsto_div_of_index {S : ℝ≥0 → ℝ≥0∞} (hS : Monotone S) {T : ℕ → ℝ≥0}
    {n : ℝ≥0 → ℕ} {L : ℝ≥0∞}
    (hn_top : Tendsto n atTop atTop)
    (hT_le : ∀ᶠ t : ℝ≥0 in atTop, T (n t) ≤ t)
    (ht_lt : ∀ᶠ t : ℝ≥0 in atTop, t < T (n t + 1))
    (hG : Tendsto (fun m : ℕ ↦ S (T m) / (m : ℝ≥0∞)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ S t / (n t : ℝ≥0∞)) atTop (𝓝 L) := by
  have hlow : Tendsto (fun t : ℝ≥0 ↦ S (T (n t)) / (n t : ℝ≥0∞)) atTop (𝓝 L) :=
    hG.comp hn_top
  have hshift : Tendsto (fun t : ℝ≥0 ↦ n t + 1) atTop atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp hn_top
  have hup1 : Tendsto (fun t : ℝ≥0 ↦ S (T (n t + 1)) / ((n t + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 L) :=
    hG.comp hshift
  have hup2 : Tendsto (fun t : ℝ≥0 ↦ ((n t + 1 : ℕ) : ℝ≥0∞) / (n t : ℝ≥0∞)) atTop (𝓝 1) :=
    tendsto_succ_div_natCast.comp hn_top
  have hup : Tendsto (fun t : ℝ≥0 ↦
      (S (T (n t + 1)) / ((n t + 1 : ℕ) : ℝ≥0∞)) * (((n t + 1 : ℕ) : ℝ≥0∞) / (n t : ℝ≥0∞)))
      atTop (𝓝 L) := by
    have hmul := ENNReal.Tendsto.mul hup1 (Or.inr ENNReal.one_ne_top) hup2 (Or.inl one_ne_zero)
    simpa using hmul
  have hup' : Tendsto (fun t : ℝ≥0 ↦ S (T (n t + 1)) / (n t : ℝ≥0∞)) atTop (𝓝 L) := by
    refine hup.congr' ?_
    filter_upwards with t
    exact ENNReal.div_mul_div_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) (ENNReal.natCast_ne_top _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup' ?_ ?_
  · filter_upwards [hT_le] with t ht
    exact ENNReal.div_le_div_right (hS ht) _
  · filter_upwards [ht_lt] with t ht
    exact ENNReal.div_le_div_right (hS ht.le) _

end RatioLimitLaw

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Theorem 33.14 (Derman, Motoo and Watanabe): let `X` be a regular, recurrent
diffusion in `I`, on a natural scale, with speed measure `ν`. If `f, g ≥ 0` are measurable with
`ν f < ∞` and `ν g > 0`, then `∫_0^t f(X_s) ds / ∫_0^t g(X_s) ds → ν f / ν g` as `t → ∞`, almost
surely under `P_x`, for every `x ∈ I`. The quotients are in `[0, ∞]`. If `ν g = ∞` the limit is `0`.
-/
theorem ae_tendsto_lintegral_div_lintegral (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hνf : ∫⁻ y, f y ∂ν ≠ ∞) (hνg : ∫⁻ y, g y ∂ν ≠ 0) {x : ℝ} (hx : x ∈ I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Iic t, f (ω.1 s).toReal ∂lebesgueNNReal) /
      ∫⁻ s in Set.Iic t, g (ω.1 s).toReal ∂lebesgueNNReal) atTop (𝓝 ((∫⁻ y, f y ∂ν) / ∫⁻ y, g y ∂ν)) := by
  obtain ⟨T, c, hc0, hctop, hTgood, hcycles⟩ := CycleRewards.cycles hP hr hν hx
  obtain ⟨Yf, hYfm, hYfind, hYfid, hYfmean, hYfrew⟩ := hcycles f hf
  obtain ⟨Yg, hYgm, hYgind, hYgid, hYgmean, hYgrew⟩ := hcycles g hg
  have : IsProbabilityMeasure (P (x : EReal)) := hP.isMarkovKernel.isProbabilityMeasure (x : EReal)
  have hSLf := RatioLimitLaw.law hYfm hYfind hYfid
  have hSLg := RatioLimitLaw.law hYgm hYgind hYgid
  filter_upwards [hTgood, hYfrew, hYgrew, hSLf, hSLg] with w hTw hfw hgw hfSL hgSL
  obtain ⟨hTstrict, hTtop⟩ := hTw
  rw [hYfmean] at hfSL
  rw [hYgmean] at hgSL
  let Sf : ℝ≥0 → ℝ≥0∞ := CycleRewards.reward f w
  let Sg : ℝ≥0 → ℝ≥0∞ := CycleRewards.reward g w
  have hGf : Tendsto (fun m : ℕ ↦ Sf (T m w) / (m : ℝ≥0∞)) atTop (𝓝 (c * ∫⁻ y, f y ∂ν)) := by
    refine hfSL.congr' ?_
    filter_upwards with m
    rw [show Sf (T m w) = ∑ i ∈ Finset.range m, Yf i w from hfw m]
  have hGg : Tendsto (fun m : ℕ ↦ Sg (T m w) / (m : ℝ≥0∞)) atTop (𝓝 (c * ∫⁻ y, g y ∂ν)) := by
    refine hgSL.congr' ?_
    filter_upwards with m
    rw [show Sg (T m w) = ∑ i ∈ Finset.range m, Yg i w from hgw m]
  let T' : ℕ → ℝ≥0 := fun k ↦ T k w
  have hT'strict : StrictMono T' := hTstrict
  have hT'top : Tendsto T' atTop atTop := hTtop
  have hex : ∀ t : ℝ≥0, ∃ k : ℕ, t < T' k := fun t ↦ (hT'top.eventually_gt_atTop t).exists
  let kf : ℝ≥0 → ℕ := fun t ↦ Nat.find (hex t)
  let nf : ℝ≥0 → ℕ := fun t ↦ kf t - 1
  have hnf_top : Tendsto nf atTop atTop := by
    refine tendsto_atTop.2 fun K ↦ ?_
    filter_upwards [Filter.eventually_gt_atTop (T' (K + 1))] with t ht
    have hgt : K + 1 < kf t := by
      by_contra hle
      push Not at hle
      have hp : t < T' (kf t) := Nat.find_spec (hex t)
      have hle' : T' (kf t) ≤ T' (K + 1) := hT'strict.monotone hle
      exact not_lt_of_ge (le_trans hle' ht.le) hp
    show K ≤ nf t
    simp only [nf]
    omega
  have hkf0 : ∀ᶠ t : ℝ≥0 in atTop, kf t ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (T' 0)] with t ht h0
    have hp : t < T' (kf t) := Nat.find_spec (hex t)
    rw [h0] at hp
    exact not_lt_of_ge ht hp
  have hT_le : ∀ᶠ t : ℝ≥0 in atTop, T' (nf t) ≤ t := by
    filter_upwards [hkf0] with t ht
    have hnf_lt : nf t < kf t := by
      simp only [nf]
      omega
    exact not_lt.mp (Nat.find_min (hex t) hnf_lt)
  have ht_lt : ∀ᶠ t : ℝ≥0 in atTop, t < T' (nf t + 1) := by
    filter_upwards [hkf0] with t ht
    have hsucc : nf t + 1 = kf t := by
      simp only [nf]
      omega
    rw [hsucc]
    exact Nat.find_spec (hex t)
  have hf_avg : Tendsto (fun t : ℝ≥0 ↦ Sf t / (nf t : ℝ≥0∞)) atTop (𝓝 (c * ∫⁻ y, f y ∂ν)) :=
    RatioLimitLaw.tendsto_div_of_index (RatioLimitLaw.cycleRewards_monotone f w) hnf_top hT_le ht_lt hGf
  have hg_avg : Tendsto (fun t : ℝ≥0 ↦ Sg t / (nf t : ℝ≥0∞)) atTop (𝓝 (c * ∫⁻ y, g y ∂ν)) :=
    RatioLimitLaw.tendsto_div_of_index (RatioLimitLaw.cycleRewards_monotone g w) hnf_top hT_le ht_lt hGg
  have hdiv : Tendsto (fun t : ℝ≥0 ↦ (Sf t / (nf t : ℝ≥0∞)) / (Sg t / (nf t : ℝ≥0∞))) atTop
      (𝓝 ((c * ∫⁻ y, f y ∂ν) / (c * ∫⁻ y, g y ∂ν))) := by
    refine ENNReal.Tendsto.div hf_avg (Or.inr ?_) hg_avg (Or.inr ?_)
    · exact mul_ne_zero hc0.ne' hνg
    · exact ENNReal.mul_ne_top hctop.ne hνf
  rw [ENNReal.mul_div_mul_left (∫⁻ y, f y ∂ν) (∫⁻ y, g y ∂ν) hc0.ne' hctop.ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hnf_top.eventually_ge_atTop 1] with t ht1
  have hn0 : (nf t : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show nf t ≠ 0 by omega)
  have hntop : (nf t : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : Sf t / (nf t : ℝ≥0∞) = (nf t : ℝ≥0∞)⁻¹ * Sf t := ENNReal.div_eq_inv_mul
  have h2 : Sg t / (nf t : ℝ≥0∞) = (nf t : ℝ≥0∞)⁻¹ * Sg t := ENNReal.div_eq_inv_mul
  rw [h1, h2]
  exact ENNReal.mul_div_mul_left (Sf t) (Sg t) (ENNReal.inv_ne_zero.2 hntop) (ENNReal.inv_ne_top.2 hn0)

end Kallenberg.Internal.OneDimensionalDiffusions
