/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.MartingaleTailEstimates

/-! # Power estimates for bounded martingales

Comparisons between the `p`-th moment of the running supremum and the `(p/2)`-th moment
of the terminal covariation of a bounded continuous martingale.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

private lemma rpow_div_four {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    (s ^ 2 / 4) ^ q = (4 : ℝ) ^ (-q) * s ^ (2 * q) := by
  rw [Real.div_rpow (sq_nonneg s) (by norm_num : (0:ℝ) ≤ 4) q]
  have h2 : (s : ℝ) ^ 2 = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
  rw [h2, ← Real.rpow_mul hs (2 : ℝ) q]
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  ring

private lemma rpow_div_nnreal {r : ℝ} {c : ℝ≥0} (hr : 0 ≤ r) (q : ℝ) :
    (r / (c : ℝ)) ^ q = (c : ℝ) ^ (-q) * r ^ q := by
  rw [Real.div_rpow hr (NNReal.coe_nonneg c) q]
  rw [div_eq_mul_inv, ← Real.rpow_neg (NNReal.coe_nonneg c)]
  ring

private lemma rpow_div_two {r : ℝ} (hr : 0 ≤ r) (q : ℝ) :
    (r / 2) ^ q = (2 : ℝ) ^ (-q) * r ^ q := by
  rw [Real.div_rpow hr (by norm_num : (0:ℝ) ≤ 2) q]
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  ring

private lemma rpow_sq {s : ℝ} (hs : 0 ≤ s) {q p : ℝ} (h2q : 2 * q = p) :
    (s ^ 2) ^ q = s ^ p := by
  have h2 : (s : ℝ) ^ 2 = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
  rw [h2, ← Real.rpow_mul hs (2 : ℝ) q, h2q]

private lemma tail_set_lt_div {s u : ℝ} : 4 * u < s ^ 2 ↔ u < s ^ 2 / 4 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

private lemma tail_set_le_div {r : ℝ} {c : ℝ≥0} (hc : 0 < c) {u : ℝ} :
    (c : ℝ) * u ≤ r ↔ u ≤ r / (c : ℝ) := by
  rw [le_div_iff₀ (NNReal.coe_pos.mpr hc)]
  constructor <;> intro h <;> linarith

/-- For a bounded continuous local martingale, the `p`-th moment of the running supremum is bounded
by a constant multiple of the `(p/2)`-th moment of the terminal covariation. -/
lemma lintegral_totalSup_rpow_le_lintegral_terminalValue_rpow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hMbdd : ∀ ω t, |M t ω| ≤ B)
    (hQ : IsCovariation 𝓕 P M M Q)
    (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0)
    (hQbdd : ∀ ω t, |Q t ω| ≤ B)
    {p : ℝ} (hp : 0 < p)
    {c C : ℝ≥0} (hc : 0 < c) (hc1 : c < 1)
    (hsmall : (c : ℝ) / (1 - (c : ℝ)) ≤ (4 : ℝ) ^ (-(p / 2)) / 2)
    (hC : 2 * (4 : ℝ) ^ (p / 2) * (c : ℝ) ^ (-(p / 2)) ≤ (C : ℝ)) :
    ∫⁻ ω, totalSup M ω ^ p ∂P ≤ ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
  classical
  let q : ℝ := p / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have h2q : 2 * q = p := by dsimp [q]; ring
  let s : Ω → ℝ := fun ω => (totalSup M ω).toReal
  let r : Ω → ℝ := fun ω => (terminalValue Q ω).toReal
  have hs_meas : Measurable s := measurable_totalSup_toReal h𝓕 hM
  have hr_meas : Measurable r := measurable_terminalValue_toReal h𝓕 hM hQ hQmono
  have hSfin : ∀ ω, totalSup M ω < ⊤ := fun ω =>
    lt_of_le_of_lt (totalSup_le_ofReal_of_abs_le (hMbdd ω)) ENNReal.ofReal_lt_top
  have hRfin : ∀ ω, terminalValue Q ω < ⊤ := fun ω =>
    lt_of_le_of_lt (terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2))
      ENNReal.ofReal_lt_top
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω => ENNReal.toReal_nonneg
  have hr_nn : ∀ ω, 0 ≤ r ω := fun ω => ENNReal.toReal_nonneg
  have hs_eq : ∀ ω, ENNReal.ofReal (s ω) = totalSup M ω := fun ω => ENNReal.ofReal_toReal (hSfin ω).ne
  have hr_eq : ∀ ω, ENNReal.ofReal (r ω) = terminalValue Q ω := fun ω => ENNReal.ofReal_toReal (hRfin ω).ne
  have hs_le_B : ∀ ω, s ω ≤ B := by
    intro ω
    have h1 : totalSup M ω ≤ ENNReal.ofReal B := totalSup_le_ofReal_of_abs_le (hMbdd ω)
    rw [← hs_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  have hr_le_B : ∀ ω, r ω ≤ B := by
    intro ω
    have h1 : terminalValue Q ω ≤ ENNReal.ofReal B :=
      terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2)
    rw [← hr_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  -- integrability of s^p and r^q
  have hs_rpow_meas : Measurable fun ω => s ω ^ p :=
    (Real.continuous_rpow_const hp.le).measurable.comp hs_meas
  have hr_rpow_meas : Measurable fun ω => r ω ^ q :=
    (Real.continuous_rpow_const hq.le).measurable.comp hr_meas
  have hs_rpow_int : Integrable (fun ω => s ω ^ p) P := by
    refine Integrable.of_bound hs_rpow_meas.aestronglyMeasurable (B ^ p) ?_
    filter_upwards with ω
    have h1 : s ω ^ p ≤ B ^ p := Real.rpow_le_rpow (hs_nn ω) (hs_le_B ω) hp.le
    have h2 : 0 ≤ s ω ^ p := Real.rpow_nonneg (hs_nn ω) p
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  have hr_rpow_int : Integrable (fun ω => r ω ^ q) P := by
    refine Integrable.of_bound hr_rpow_meas.aestronglyMeasurable (B ^ q) ?_
    filter_upwards with ω
    have h1 : r ω ^ q ≤ B ^ q := Real.rpow_le_rpow (hr_nn ω) (hr_le_B ω) hq.le
    have h2 : 0 ≤ r ω ^ q := Real.rpow_nonneg (hr_nn ω) q
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  let sInt : ℝ := ∫ ω, s ω ^ p ∂P
  let rInt : ℝ := ∫ ω, r ω ^ q ∂P
  have hsInt_nn : 0 ≤ sInt := integral_nonneg fun ω => Real.rpow_nonneg (hs_nn ω) p
  have hrInt_nn : 0 ≤ rInt := integral_nonneg fun ω => Real.rpow_nonneg (hr_nn ω) q
  let ES : ℝ≥0∞ := ∫⁻ ω, totalSup M ω ^ p ∂P
  let ER : ℝ≥0∞ := ∫⁻ ω, terminalValue Q ω ^ q ∂P
  have hES_eq : ES = ENNReal.ofReal sInt := by
    have h1 : ES = ∫⁻ ω, ENNReal.ofReal (s ω ^ p) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← hs_eq ω, ENNReal.ofReal_rpow_of_nonneg (hs_nn ω) hp.le]
    rw [h1]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hs_rpow_int
      (.of_forall fun ω => Real.rpow_nonneg (hs_nn ω) p)).symm
  have hER_eq : ER = ENNReal.ofReal rInt := by
    have h1 : ER = ∫⁻ ω, ENNReal.ofReal (r ω ^ q) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← hr_eq ω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) hq.le]
    rw [h1]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr_rpow_int
      (.of_forall fun ω => Real.rpow_nonneg (hr_nn ω) q)).symm
  have hES_fin : ES < ⊤ := by rw [hES_eq]; exact ENNReal.ofReal_lt_top
  have hER_fin : ER < ⊤ := by rw [hER_eq]; exact ENNReal.ofReal_lt_top
  -- weight
  let w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u ^ (q - 1))
  have hw_ae : AEMeasurable w (volume.restrict (Set.Ioi (0:ℝ))) := by
    have hcont : ContinuousOn (fun u : ℝ => u ^ (q - 1)) (Set.Ioi (0:ℝ)) := by
      intro u hu
      exact (Real.continuousAt_rpow_const u (q - 1) (Or.inl hu.ne')).continuousWithinAt
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hcont.aemeasurable measurableSet_Ioi)
  -- the three weighted tail integrals
  let I1 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | 4 * u < s ω ^ 2} * w u
  let I2 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | (c : ℝ) * u ≤ r ω} * w u
  let I3 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | u ≤ s ω ^ 2} * w u
  let coeffU : ℝ≥0 := c / (1 - c)
  have hU := fun u (hu : 0 < u) => measure_totalSup_sq_gt_le h𝓕 hM hMcont hM0 hMbdd hQ hQcont hQmono hQ0 hQbdd hc hc1 hu
  -- measurability of measure functions
  have hmeasA : Measurable fun u : ℝ => P {ω | u < s ω ^ 2 / 4} :=
    measurable_measure_lt (fun ω => s ω ^ 2 / 4)
  have hmeasB : Measurable fun u : ℝ => P {ω | u ≤ r ω / (c : ℝ)} :=
    measurable_measure_le (fun ω => r ω / (c : ℝ))
  have hmeasC : Measurable fun u : ℝ => P {ω | u ≤ s ω ^ 2} :=
    measurable_measure_le (fun ω => s ω ^ 2)
  have hmeasA' : Measurable fun u : ℝ => P {ω | 4 * u < s ω ^ 2} := by
    have heq : (fun u : ℝ => P {ω | u < s ω ^ 2 / 4}) =
        fun u : ℝ => P {ω | 4 * u < s ω ^ 2} := by
      funext u
      congr 1
      ext ω
      exact tail_set_lt_div.symm
    rwa [heq] at hmeasA
  have hmeasB' : Measurable fun u : ℝ => P {ω | (c : ℝ) * u ≤ r ω} := by
    have heq : (fun u : ℝ => P {ω | u ≤ r ω / (c : ℝ)}) =
        fun u : ℝ => P {ω | (c : ℝ) * u ≤ r ω} := by
      funext u
      congr 1
      ext ω
      exact (tail_set_le_div hc).symm
    rwa [heq] at hmeasB
  have hI1_le : I1 ≤ I2 + ((coeffU : ℝ≥0) : ℝ≥0∞) * I3 := by
    have hmono : I1 ≤ ∫⁻ u in Set.Ioi (0:ℝ),
        (P {ω | (c : ℝ) * u ≤ r ω} + ((coeffU : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ s ω ^ 2}) * w u := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_le_mul_of_nonneg_right (hU u hu) (bot_le : (0 : ℝ≥0∞) ≤ w u)
    have hsplit : (fun u : ℝ =>
        (P {ω | (c : ℝ) * u ≤ r ω} + ((coeffU : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ s ω ^ 2}) * w u) =
        fun u : ℝ => P {ω | (c : ℝ) * u ≤ r ω} * w u +
          ((coeffU : ℝ≥0) : ℝ≥0∞) * (P {ω | u ≤ s ω ^ 2} * w u) := by
      funext u
      rw [add_mul, mul_assoc]
    rw [hsplit] at hmono
    have hmeas1 : AEMeasurable (fun u : ℝ => P {ω | (c : ℝ) * u ≤ r ω} * w u)
        (volume.restrict (Set.Ioi (0:ℝ))) :=
      (hmeasB'.aemeasurable.mul hw_ae)
    have hmeas3 : AEMeasurable (fun u : ℝ => P {ω | u ≤ s ω ^ 2} * w u)
        (volume.restrict (Set.Ioi (0:ℝ))) :=
      (hmeasC.aemeasurable.mul hw_ae)
    have h1 := lintegral_add_left' (μ := volume.restrict (Set.Ioi (0:ℝ))) hmeas1
      (fun u : ℝ => ((coeffU : ℝ≥0) : ℝ≥0∞) * (P {ω | u ≤ s ω ^ 2} * w u))
    have h2 := lintegral_const_mul'' (μ := volume.restrict (Set.Ioi (0:ℝ)))
      ((coeffU : ℝ≥0) : ℝ≥0∞) hmeas3
    calc I1 ≤ _ := hmono
      _ = I2 + ((coeffU : ℝ≥0) : ℝ≥0∞) * I3 := by rw [h1, h2]
  -- layer cake identities
  let kS : ℝ≥0 := Real.toNNReal ((4 : ℝ) ^ (-q))
  let kR : ℝ≥0 := Real.toNNReal ((c : ℝ) ^ (-q))
  have hkS_cast : (kS : ℝ) = (4 : ℝ) ^ (-q) := Real.coe_toNNReal _ (by positivity)
  have hkR_cast : (kR : ℝ) = (c : ℝ) ^ (-q) := Real.coe_toNNReal _ (by positivity)
  have hkS_enn : ((kS : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((4 : ℝ) ^ (-q)) := by
    rw [← hkS_cast]; simp [ENNReal.ofReal_coe_nnreal]
  have hkR_enn : ((kR : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) ^ (-q)) := by
    rw [← hkR_cast]; simp [ENNReal.ofReal_coe_nnreal]
  -- I1 = (1 / q) * kS * ES
  have hLC1 : ENNReal.ofReal q * I1 = ((kS : ℝ≥0) : ℝ≥0∞) * ES := by
    have hf1_nn : 0 ≤ᵐ[P] (fun ω : Ω => s ω ^ 2 / 4) :=
      .of_forall fun ω => div_nonneg (sq_nonneg _) (by norm_num)
    have hf1_meas : AEMeasurable (fun ω : Ω => s ω ^ 2 / 4) P :=
      ((hs_meas.pow_const 2).div_const 4).aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul P hf1_nn hf1_meas hq
    have hset : (fun u : ℝ => P {ω : Ω | u < s ω ^ 2 / 4} * w u) =
        (fun u : ℝ => P {ω | 4 * u < s ω ^ 2} * w u) := by
      funext u
      congr 2
      ext ω
      exact tail_set_lt_div.symm
    rw [hset] at hlc
    have hpoint : (fun ω : Ω => ENNReal.ofReal ((s ω ^ 2 / 4) ^ q)) =
        fun ω : Ω => ((kS : ℝ≥0) : ℝ≥0∞) * totalSup M ω ^ p := by
      funext ω
      rw [rpow_div_four (hs_nn ω) q, h2q]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (-q))]
      rw [← hkS_enn]
      have hsp : totalSup M ω ^ p = ENNReal.ofReal (s ω ^ p) := by
        rw [← hs_eq ω, ENNReal.ofReal_rpow_of_nonneg (hs_nn ω) hp.le]
      rw [hsp]
    rw [hpoint] at hlc
    have hS_ae : AEMeasurable (fun ω : Ω => (totalSup M ω) ^ p) P := by
      have h1 : Measurable (totalSup M) := by
        have heq : totalSup M = fun ω => ENNReal.ofReal (s ω) := by
          funext ω; exact (hs_eq ω).symm
        rw [heq]; exact ENNReal.measurable_ofReal.comp hs_meas
      exact (ENNReal.continuous_rpow_const.measurable.comp h1).aemeasurable
    have h3 : ∫⁻ ω, ((kS : ℝ≥0) : ℝ≥0∞) * totalSup M ω ^ p ∂P = ((kS : ℝ≥0) : ℝ≥0∞) * ES :=
      lintegral_const_mul'' ((kS : ℝ≥0) : ℝ≥0∞) hS_ae
    rw [h3] at hlc
    exact hlc.symm
  -- I2 = (1 / q) * kR * ER
  have hLC2 : ENNReal.ofReal q * I2 = ((kR : ℝ≥0) : ℝ≥0∞) * ER := by
    have hf2_nn : 0 ≤ᵐ[P] (fun ω : Ω => r ω / (c : ℝ)) :=
      .of_forall fun ω => div_nonneg (hr_nn ω) (NNReal.coe_nonneg c)
    have hf2_meas : AEMeasurable (fun ω : Ω => r ω / (c : ℝ)) P :=
      (hr_meas.div_const (c : ℝ)).aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul P hf2_nn hf2_meas hq
    have hset : (fun u : ℝ => P {ω : Ω | u ≤ r ω / (c : ℝ)} * w u) =
        (fun u : ℝ => P {ω | (c : ℝ) * u ≤ r ω} * w u) := by
      funext u
      congr 2
      ext ω
      exact (tail_set_le_div hc).symm
    rw [hset] at hlc
    have hpoint : (fun ω : Ω => ENNReal.ofReal ((r ω / (c : ℝ)) ^ q)) =
        fun ω : Ω => ((kR : ℝ≥0) : ℝ≥0∞) * terminalValue Q ω ^ q := by
      funext ω
      rw [rpow_div_nnreal (hr_nn ω) q]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ (-q))]
      rw [← hkR_enn]
      have hrq : terminalValue Q ω ^ q = ENNReal.ofReal (r ω ^ q) := by
        rw [← hr_eq ω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) hq.le]
      rw [hrq]
    rw [hpoint] at hlc
    have hR_ae : AEMeasurable (fun ω : Ω => terminalValue Q ω ^ q) P := by
      have h1 : Measurable (terminalValue Q) := by
        have heq : terminalValue Q = fun ω => ENNReal.ofReal (r ω) := by
          funext ω; exact (hr_eq ω).symm
        rw [heq]; exact ENNReal.measurable_ofReal.comp hr_meas
      exact (ENNReal.continuous_rpow_const.measurable.comp h1).aemeasurable
    have h4 : ∫⁻ ω, ((kR : ℝ≥0) : ℝ≥0∞) * terminalValue Q ω ^ q ∂P = ((kR : ℝ≥0) : ℝ≥0∞) * ER :=
      lintegral_const_mul'' ((kR : ℝ≥0) : ℝ≥0∞) hR_ae
    rw [h4] at hlc
    exact hlc.symm
  -- I3 = (1 / q) * ES
  have hLC3 : ENNReal.ofReal q * I3 = ES := by
    have hf3_nn : 0 ≤ᵐ[P] (fun ω : Ω => s ω ^ 2) := .of_forall fun ω => sq_nonneg _
    have hf3_meas : AEMeasurable (fun ω : Ω => s ω ^ 2) P :=
      (hs_meas.pow_const 2).aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul P hf3_nn hf3_meas hq
    have hpoint : (fun ω : Ω => ENNReal.ofReal ((s ω ^ 2) ^ q)) =
        fun ω : Ω => totalSup M ω ^ p := by
      funext ω
      rw [rpow_sq (hs_nn ω) h2q]
      rw [← hs_eq ω, ENNReal.ofReal_rpow_of_nonneg (hs_nn ω) hp.le]
    rw [hpoint] at hlc
    exact hlc.symm
  -- combine
  have hIntU_enn' : ((kS : ℝ≥0) : ℝ≥0∞) * ES ≤
      ((kR : ℝ≥0) : ℝ≥0∞) * ER + ((coeffU : ℝ≥0) : ℝ≥0∞) * ES := by
    calc ((kS : ℝ≥0) : ℝ≥0∞) * ES = ENNReal.ofReal q * I1 := hLC1.symm
      _ ≤ ENNReal.ofReal q * (I2 + ((coeffU : ℝ≥0) : ℝ≥0∞) * I3) :=
          mul_le_mul_of_nonneg_left hI1_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal q)
      _ = ENNReal.ofReal q * I2 + ((coeffU : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal q * I3) := by
          rw [mul_add]
          congr 1
          ring
      _ = ((kR : ℝ≥0) : ℝ≥0∞) * ER + ((coeffU : ℝ≥0) : ℝ≥0∞) * ES := by rw [hLC2, hLC3]
  -- pass to reals
  rw [hES_eq, hER_eq] at hIntU_enn'
  have hkR_fin : (((kR : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal rInt) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hcoeffU_fin : (((coeffU : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal sInt) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hRHS_fin : (((kR : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal rInt +
      ((coeffU : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal sInt) ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hkR_fin, lt_top_iff_ne_top.mpr hcoeffU_fin⟩).ne
  have hle_real := ENNReal.toReal_mono hRHS_fin hIntU_enn'
  have hrealU : (kS : ℝ) * sInt ≤ (kR : ℝ) * rInt + (coeffU : ℝ) * sInt := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_add hkR_fin hcoeffU_fin,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal hrInt_nn, ENNReal.toReal_ofReal hsInt_nn] using hle_real
  have hcoeffU_cast : (coeffU : ℝ) = (c : ℝ) / (1 - (c : ℝ)) := by
    rw [show coeffU = c / (1 - c) from rfl, NNReal.coe_div, NNReal.coe_sub hc1.le]
    norm_num
  have hsmall' : (coeffU : ℝ) ≤ (kS : ℝ) / 2 := by
    rw [hcoeffU_cast, hkS_cast]
    simpa only [q] using hsmall
  have hdiff : ((kS : ℝ) - (coeffU : ℝ)) * sInt ≤ (kR : ℝ) * rInt := by
    have h1 := hrealU
    ring_nf at h1 ⊢
    linarith
  have hhalf : ((kS : ℝ) / 2) * sInt ≤ (kR : ℝ) * rInt := by
    have hk : ((kS : ℝ) / 2) ≤ (kS : ℝ) - (coeffU : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right hk hsInt_nn).trans hdiff
  have hkS_pos : (0 : ℝ) < (kS : ℝ) := by rw [hkS_cast]; positivity
  have hmult := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 / (kS : ℝ) by positivity)
  have hleft : (2 / (kS : ℝ)) * (((kS : ℝ) / 2) * sInt) = sInt := by
    field_simp [hkS_pos.ne']
  have hright : (2 / (kS : ℝ)) * ((kR : ℝ) * rInt) =
      (2 * (4 : ℝ) ^ q * (c : ℝ) ^ (-q)) * rInt := by
    rw [hkS_cast, hkR_cast]
    have h4inv : (4 : ℝ) ^ (-q) = ((4 : ℝ) ^ q)⁻¹ := Real.rpow_neg (by norm_num) q
    have hcinv : (c : ℝ) ^ (-q) = ((c : ℝ) ^ q)⁻¹ := Real.rpow_neg (NNReal.coe_nonneg c) q
    rw [h4inv, hcinv]
    have h4q : (4 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    have hcq : (c : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hc) q).ne'
    field_simp [h4q, hcq]
  have hsInt_le_const : sInt ≤ (2 * (4 : ℝ) ^ q * (c : ℝ) ^ (-q)) * rInt := by
    simpa only [hleft, hright] using hmult
  have hC_bound : 2 * (4 : ℝ) ^ q * (c : ℝ) ^ (-q) ≤ (C : ℝ) := by
    simpa only [q] using hC
  have hsInt_le_C : sInt ≤ (C : ℝ) * rInt :=
    hsInt_le_const.trans (mul_le_mul_of_nonneg_right hC_bound hrInt_nn)
  calc ∫⁻ ω, totalSup M ω ^ p ∂P = ES := rfl
    _ ≤ ((C : ℝ≥0) : ℝ≥0∞) * ER := by
        rw [hES_eq]
        calc ENNReal.ofReal sInt ≤ ENNReal.ofReal ((C : ℝ) * rInt) :=
              ENNReal.ofReal_le_ofReal hsInt_le_C
          _ = ((C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal rInt := by
              rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
              congr 1
              exact ENNReal.ofReal_coe_nnreal
          _ = ((C : ℝ≥0) : ℝ≥0∞) * ER := by rw [hER_eq]
    _ = ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
        dsimp [ER, q]

/-- For a bounded continuous local martingale, the `(p/2)`-th moment of the terminal covariation is
bounded by a constant multiple of the `p`-th moment of the running supremum. -/
lemma lintegral_terminalValue_rpow_le_lintegral_totalSup_rpow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hMbdd : ∀ ω t, |M t ω| ≤ B)
    (hQ : IsCovariation 𝓕 P M M Q)
    (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0)
    (hQbdd : ∀ ω t, |Q t ω| ≤ B)
    {p : ℝ} (hp : 0 < p)
    {c C : ℝ≥0} (hc : 0 < c) (hc4 : 4 * c < 1)
    (hsmall : (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) ≤ (2 : ℝ) ^ (-(p / 2)) / 2)
    (hC : 2 * (2 : ℝ) ^ (p / 2) * (c : ℝ) ^ (-(p / 2)) ≤ (C : ℝ)) :
    ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  classical
  let q : ℝ := p / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have h2q : 2 * q = p := by dsimp [q]; ring
  let s : Ω → ℝ := fun ω => (totalSup M ω).toReal
  let r : Ω → ℝ := fun ω => (terminalValue Q ω).toReal
  have hs_meas : Measurable s := measurable_totalSup_toReal h𝓕 hM
  have hr_meas : Measurable r := measurable_terminalValue_toReal h𝓕 hM hQ hQmono
  have hSfin : ∀ ω, totalSup M ω < ⊤ := fun ω =>
    lt_of_le_of_lt (totalSup_le_ofReal_of_abs_le (hMbdd ω)) ENNReal.ofReal_lt_top
  have hRfin : ∀ ω, terminalValue Q ω < ⊤ := fun ω =>
    lt_of_le_of_lt (terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2))
      ENNReal.ofReal_lt_top
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω => ENNReal.toReal_nonneg
  have hr_nn : ∀ ω, 0 ≤ r ω := fun ω => ENNReal.toReal_nonneg
  have hs_eq : ∀ ω, ENNReal.ofReal (s ω) = totalSup M ω := fun ω => ENNReal.ofReal_toReal (hSfin ω).ne
  have hr_eq : ∀ ω, ENNReal.ofReal (r ω) = terminalValue Q ω := fun ω => ENNReal.ofReal_toReal (hRfin ω).ne
  have hs_le_B : ∀ ω, s ω ≤ B := by
    intro ω
    have h1 : totalSup M ω ≤ ENNReal.ofReal B := totalSup_le_ofReal_of_abs_le (hMbdd ω)
    rw [← hs_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  have hr_le_B : ∀ ω, r ω ≤ B := by
    intro ω
    have h1 : terminalValue Q ω ≤ ENNReal.ofReal B :=
      terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2)
    rw [← hr_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  have hs_rpow_meas : Measurable fun ω => s ω ^ p :=
    (Real.continuous_rpow_const hp.le).measurable.comp hs_meas
  have hr_rpow_meas : Measurable fun ω => r ω ^ q :=
    (Real.continuous_rpow_const hq.le).measurable.comp hr_meas
  have hs_rpow_int : Integrable (fun ω => s ω ^ p) P := by
    refine Integrable.of_bound hs_rpow_meas.aestronglyMeasurable (B ^ p) ?_
    filter_upwards with ω
    have h1 : s ω ^ p ≤ B ^ p := Real.rpow_le_rpow (hs_nn ω) (hs_le_B ω) hp.le
    have h2 : 0 ≤ s ω ^ p := Real.rpow_nonneg (hs_nn ω) p
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  have hr_rpow_int : Integrable (fun ω => r ω ^ q) P := by
    refine Integrable.of_bound hr_rpow_meas.aestronglyMeasurable (B ^ q) ?_
    filter_upwards with ω
    have h1 : r ω ^ q ≤ B ^ q := Real.rpow_le_rpow (hr_nn ω) (hr_le_B ω) hq.le
    have h2 : 0 ≤ r ω ^ q := Real.rpow_nonneg (hr_nn ω) q
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  let sInt : ℝ := ∫ ω, s ω ^ p ∂P
  let rInt : ℝ := ∫ ω, r ω ^ q ∂P
  have hsInt_nn : 0 ≤ sInt := integral_nonneg fun ω => Real.rpow_nonneg (hs_nn ω) p
  have hrInt_nn : 0 ≤ rInt := integral_nonneg fun ω => Real.rpow_nonneg (hr_nn ω) q
  let ES : ℝ≥0∞ := ∫⁻ ω, totalSup M ω ^ p ∂P
  let ER : ℝ≥0∞ := ∫⁻ ω, terminalValue Q ω ^ q ∂P
  have hES_eq : ES = ENNReal.ofReal sInt := by
    have h1 : ES = ∫⁻ ω, ENNReal.ofReal (s ω ^ p) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← hs_eq ω, ENNReal.ofReal_rpow_of_nonneg (hs_nn ω) hp.le]
    rw [h1]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hs_rpow_int
      (.of_forall fun ω => Real.rpow_nonneg (hs_nn ω) p)).symm
  have hER_eq : ER = ENNReal.ofReal rInt := by
    have h1 : ER = ∫⁻ ω, ENNReal.ofReal (r ω ^ q) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← hr_eq ω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) hq.le]
    rw [h1]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr_rpow_int
      (.of_forall fun ω => Real.rpow_nonneg (hr_nn ω) q)).symm
  let w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u ^ (q - 1))
  have hw_ae : AEMeasurable w (volume.restrict (Set.Ioi (0:ℝ))) := by
    have hcont : ContinuousOn (fun u : ℝ => u ^ (q - 1)) (Set.Ioi (0:ℝ)) := by
      intro u hu
      exact (Real.continuousAt_rpow_const u (q - 1) (Or.inl hu.ne')).continuousWithinAt
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hcont.aemeasurable measurableSet_Ioi)
  let J1 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | 2 * u < r ω} * w u
  let J2 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | (c : ℝ) * u ≤ s ω ^ 2} * w u
  let J3 : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0:ℝ), P {ω | u ≤ r ω} * w u
  let coeffL : ℝ≥0 := 4 * c / (1 - 4 * c)
  have hL := fun u (hu : 0 < u) =>
    measure_terminalValue_gt_le h𝓕 hM hMcont hM0 hMbdd hQ hQcont hQmono hQ0 hQbdd hc hc4 hu
  have hmeasA : Measurable fun u : ℝ => P {ω | u < r ω / 2} :=
    measurable_measure_lt (fun ω => r ω / 2)
  have hmeasB : Measurable fun u : ℝ => P {ω | u ≤ s ω ^ 2 / (c : ℝ)} :=
    measurable_measure_le (fun ω => s ω ^ 2 / (c : ℝ))
  have hmeasC : Measurable fun u : ℝ => P {ω | u ≤ r ω} :=
    measurable_measure_le (fun ω => r ω)
  have hmeasA' : Measurable fun u : ℝ => P {ω | 2 * u < r ω} := by
    have heq : (fun u : ℝ => P {ω | u < r ω / 2}) = fun u : ℝ => P {ω | 2 * u < r ω} := by
      funext u
      congr 1
      ext ω
      change u < r ω / 2 ↔ 2 * u < r ω
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> intro h <;> linarith
    rwa [heq] at hmeasA
  have hmeasB' : Measurable fun u : ℝ => P {ω | (c : ℝ) * u ≤ s ω ^ 2} := by
    have heq : (fun u : ℝ => P {ω | u ≤ s ω ^ 2 / (c : ℝ)}) =
        fun u : ℝ => P {ω | (c : ℝ) * u ≤ s ω ^ 2} := by
      funext u
      congr 1
      ext ω
      exact (tail_set_le_div hc (r := s ω ^ 2) (u := u)).symm
    rwa [heq] at hmeasB
  have hJ1_le : J1 ≤ J2 + ((coeffL : ℝ≥0) : ℝ≥0∞) * J3 := by
    have hmono : J1 ≤ ∫⁻ u in Set.Ioi (0:ℝ),
        (P {ω | (c : ℝ) * u ≤ s ω ^ 2} + ((coeffL : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ r ω}) * w u := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_le_mul_of_nonneg_right (hL u hu) (bot_le : (0 : ℝ≥0∞) ≤ w u)
    have hsplit : (fun u : ℝ =>
        (P {ω | (c : ℝ) * u ≤ s ω ^ 2} + ((coeffL : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ r ω}) * w u) =
        fun u : ℝ => P {ω | (c : ℝ) * u ≤ s ω ^ 2} * w u +
          ((coeffL : ℝ≥0) : ℝ≥0∞) * (P {ω | u ≤ r ω} * w u) := by
      funext u
      rw [add_mul, mul_assoc]
    rw [hsplit] at hmono
    have hmeas1 : AEMeasurable (fun u : ℝ => P {ω | (c : ℝ) * u ≤ s ω ^ 2} * w u)
        (volume.restrict (Set.Ioi (0:ℝ))) :=
      (hmeasB'.aemeasurable.mul hw_ae)
    have hmeas3 : AEMeasurable (fun u : ℝ => P {ω | u ≤ r ω} * w u)
        (volume.restrict (Set.Ioi (0:ℝ))) :=
      (hmeasC.aemeasurable.mul hw_ae)
    have h1 := lintegral_add_left' (μ := volume.restrict (Set.Ioi (0:ℝ))) hmeas1
      (fun u : ℝ => ((coeffL : ℝ≥0) : ℝ≥0∞) * (P {ω | u ≤ r ω} * w u))
    have h2 := lintegral_const_mul'' (μ := volume.restrict (Set.Ioi (0:ℝ)))
      ((coeffL : ℝ≥0) : ℝ≥0∞) hmeas3
    calc J1 ≤ _ := hmono
      _ = J2 + ((coeffL : ℝ≥0) : ℝ≥0∞) * J3 := by rw [h1, h2]
  let kL : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ (-q))
  let kR : ℝ≥0 := Real.toNNReal ((c : ℝ) ^ (-q))
  have hkL_cast : (kL : ℝ) = (2 : ℝ) ^ (-q) := Real.coe_toNNReal _ (by positivity)
  have hkR_cast : (kR : ℝ) = (c : ℝ) ^ (-q) := Real.coe_toNNReal _ (by positivity)
  have hkL_enn : ((kL : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (-q)) := by
    rw [← hkL_cast]; simp [ENNReal.ofReal_coe_nnreal]
  have hkR_enn : ((kR : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) ^ (-q)) := by
    rw [← hkR_cast]; simp [ENNReal.ofReal_coe_nnreal]
  -- J1 layer cake
  have hLC1 : ENNReal.ofReal q * J1 = ((kL : ℝ≥0) : ℝ≥0∞) * ER := by
    have hf1_nn : 0 ≤ᵐ[P] (fun ω : Ω => r ω / 2) :=
      .of_forall fun ω => div_nonneg (hr_nn ω) (by norm_num)
    have hf1_meas : AEMeasurable (fun ω : Ω => r ω / 2) P :=
      (hr_meas.div_const 2).aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul P hf1_nn hf1_meas hq
    have hset : (fun u : ℝ => P {ω : Ω | u < r ω / 2} * w u) =
        (fun u : ℝ => P {ω | 2 * u < r ω} * w u) := by
      funext u
      congr 2
      ext ω
      change u < r ω / 2 ↔ 2 * u < r ω
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> intro h <;> linarith
    rw [hset] at hlc
    have hpoint : (fun ω : Ω => ENNReal.ofReal ((r ω / 2) ^ q)) =
        fun ω : Ω => ((kL : ℝ≥0) : ℝ≥0∞) * terminalValue Q ω ^ q := by
      funext ω
      rw [rpow_div_two (hr_nn ω) q]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-q))]
      rw [← hkL_enn]
      have hrq : terminalValue Q ω ^ q = ENNReal.ofReal (r ω ^ q) := by
        rw [← hr_eq ω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) hq.le]
      rw [hrq]
    rw [hpoint] at hlc
    have hR_ae : AEMeasurable (fun ω : Ω => terminalValue Q ω ^ q) P := by
      have h1 : Measurable (terminalValue Q) := by
        have heq : terminalValue Q = fun ω => ENNReal.ofReal (r ω) := by
          funext ω; exact (hr_eq ω).symm
        rw [heq]; exact ENNReal.measurable_ofReal.comp hr_meas
      exact (ENNReal.continuous_rpow_const.measurable.comp h1).aemeasurable
    have h4 : ∫⁻ ω, ((kL : ℝ≥0) : ℝ≥0∞) * terminalValue Q ω ^ q ∂P = ((kL : ℝ≥0) : ℝ≥0∞) * ER :=
      lintegral_const_mul'' ((kL : ℝ≥0) : ℝ≥0∞) hR_ae
    rw [h4] at hlc
    exact hlc.symm
  -- J2 layer cake
  have hLC2 : ENNReal.ofReal q * J2 = ((kR : ℝ≥0) : ℝ≥0∞) * ES := by
    have hf2_nn : 0 ≤ᵐ[P] (fun ω : Ω => s ω ^ 2 / (c : ℝ)) :=
      .of_forall fun ω => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg c)
    have hf2_meas : AEMeasurable (fun ω : Ω => s ω ^ 2 / (c : ℝ)) P :=
      ((hs_meas.pow_const 2).div_const (c : ℝ)).aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul P hf2_nn hf2_meas hq
    have hset : (fun u : ℝ => P {ω : Ω | u ≤ s ω ^ 2 / (c : ℝ)} * w u) =
        (fun u : ℝ => P {ω | (c : ℝ) * u ≤ s ω ^ 2} * w u) := by
      funext u
      congr 2
      ext ω
      exact (tail_set_le_div hc (r := s ω ^ 2) (u := u)).symm
    rw [hset] at hlc
    have hpoint : (fun ω : Ω => ENNReal.ofReal ((s ω ^ 2 / (c : ℝ)) ^ q)) =
        fun ω : Ω => ((kR : ℝ≥0) : ℝ≥0∞) * totalSup M ω ^ p := by
      funext ω
      rw [rpow_div_nnreal (sq_nonneg (s ω)) q]
      rw [rpow_sq (hs_nn ω) h2q]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ (-q))]
      rw [← hkR_enn]
      have hsp : totalSup M ω ^ p = ENNReal.ofReal (s ω ^ p) := by
        rw [← hs_eq ω, ENNReal.ofReal_rpow_of_nonneg (hs_nn ω) hp.le]
      rw [hsp]
    rw [hpoint] at hlc
    have hS_ae : AEMeasurable (fun ω : Ω => (totalSup M ω) ^ p) P := by
      have h1 : Measurable (totalSup M) := by
        have heq : totalSup M = fun ω => ENNReal.ofReal (s ω) := by
          funext ω; exact (hs_eq ω).symm
        rw [heq]; exact ENNReal.measurable_ofReal.comp hs_meas
      exact (ENNReal.continuous_rpow_const.measurable.comp h1).aemeasurable
    have h4 : ∫⁻ ω, ((kR : ℝ≥0) : ℝ≥0∞) * totalSup M ω ^ p ∂P = ((kR : ℝ≥0) : ℝ≥0∞) * ES :=
      lintegral_const_mul'' ((kR : ℝ≥0) : ℝ≥0∞) hS_ae
    rw [h4] at hlc
    exact hlc.symm
  -- J3 layer cake
  have hLC3 : ENNReal.ofReal q * J3 = ER := by
    have hf3_nn : 0 ≤ᵐ[P] (fun ω : Ω => r ω) := .of_forall hr_nn
    have hf3_meas : AEMeasurable (fun ω : Ω => r ω) P := hr_meas.aemeasurable
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul P hf3_nn hf3_meas hq
    have hpoint : (fun ω : Ω => ENNReal.ofReal (r ω ^ q)) = fun ω : Ω => terminalValue Q ω ^ q := by
      funext ω
      rw [← hr_eq ω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) hq.le]
    rw [hpoint] at hlc
    exact hlc.symm
  -- combine
  have hIntL_enn : ((kL : ℝ≥0) : ℝ≥0∞) * ER ≤
      ((kR : ℝ≥0) : ℝ≥0∞) * ES + ((coeffL : ℝ≥0) : ℝ≥0∞) * ER := by
    calc ((kL : ℝ≥0) : ℝ≥0∞) * ER = ENNReal.ofReal q * J1 := hLC1.symm
      _ ≤ ENNReal.ofReal q * (J2 + ((coeffL : ℝ≥0) : ℝ≥0∞) * J3) :=
          mul_le_mul_of_nonneg_left hJ1_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal q)
      _ = ENNReal.ofReal q * J2 + ((coeffL : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal q * J3) := by
          rw [mul_add]
          congr 1
          ring
      _ = ((kR : ℝ≥0) : ℝ≥0∞) * ES + ((coeffL : ℝ≥0) : ℝ≥0∞) * ER := by rw [hLC2, hLC3]
  rw [hES_eq, hER_eq] at hIntL_enn
  have hkR_fin : (((kR : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal sInt) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hcoeffL_fin : (((coeffL : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal rInt) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hRHS_fin : (((kR : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal sInt +
      ((coeffL : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal rInt) ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hkR_fin, lt_top_iff_ne_top.mpr hcoeffL_fin⟩).ne
  have hle_real := ENNReal.toReal_mono hRHS_fin hIntL_enn
  have hrealL : (kL : ℝ) * rInt ≤ (kR : ℝ) * sInt + (coeffL : ℝ) * rInt := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_add hkR_fin hcoeffL_fin,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal hsInt_nn, ENNReal.toReal_ofReal hrInt_nn] using hle_real
  have hcoeffL_cast : (coeffL : ℝ) = (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) := by
    rw [show coeffL = 4 * c / (1 - 4 * c) from rfl, NNReal.coe_div, NNReal.coe_sub hc4.le]
    norm_num
  have hsmall' : (coeffL : ℝ) ≤ (kL : ℝ) / 2 := by
    rw [hcoeffL_cast, hkL_cast]
    simpa only [q] using hsmall
  have hdiff : ((kL : ℝ) - (coeffL : ℝ)) * rInt ≤ (kR : ℝ) * sInt := by
    have h1 := hrealL
    ring_nf at h1 ⊢
    linarith
  have hhalf : ((kL : ℝ) / 2) * rInt ≤ (kR : ℝ) * sInt := by
    have hk : ((kL : ℝ) / 2) ≤ (kL : ℝ) - (coeffL : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right hk hrInt_nn).trans hdiff
  have hkL_pos : (0 : ℝ) < (kL : ℝ) := by rw [hkL_cast]; positivity
  have hmult := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 / (kL : ℝ) by positivity)
  have hleft : (2 / (kL : ℝ)) * (((kL : ℝ) / 2) * rInt) = rInt := by
    field_simp [hkL_pos.ne']
  have hright : (2 / (kL : ℝ)) * ((kR : ℝ) * sInt) =
      (2 * (2 : ℝ) ^ q * (c : ℝ) ^ (-q)) * sInt := by
    rw [hkL_cast, hkR_cast]
    have h2inv : (2 : ℝ) ^ (-q) = ((2 : ℝ) ^ q)⁻¹ := Real.rpow_neg (by norm_num) q
    have hcinv : (c : ℝ) ^ (-q) = ((c : ℝ) ^ q)⁻¹ := Real.rpow_neg (NNReal.coe_nonneg c) q
    rw [h2inv, hcinv]
    have h2q : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    have hcq : (c : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hc) q).ne'
    field_simp [h2q, hcq]
  have hrInt_le_const : rInt ≤ (2 * (2 : ℝ) ^ q * (c : ℝ) ^ (-q)) * sInt := by
    simpa only [hleft, hright] using hmult
  have hC_bound : 2 * (2 : ℝ) ^ q * (c : ℝ) ^ (-q) ≤ (C : ℝ) := by
    simpa only [q] using hC
  have hrInt_le_C : rInt ≤ (C : ℝ) * sInt :=
    hrInt_le_const.trans (mul_le_mul_of_nonneg_right hC_bound hsInt_nn)
  calc ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P = ER := rfl
    _ ≤ ((C : ℝ≥0) : ℝ≥0∞) * ES := by
        rw [hER_eq]
        calc ENNReal.ofReal rInt ≤ ENNReal.ofReal ((C : ℝ) * sInt) :=
              ENNReal.ofReal_le_ofReal hrInt_le_C
          _ = ((C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal sInt := by
              rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
              congr 1
              exact ENNReal.ofReal_coe_nnreal
          _ = ((C : ℝ≥0) : ℝ≥0∞) * ES := by rw [hES_eq]
    _ = ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, totalSup M ω ^ p ∂P := by
        dsimp [ES]

end Kallenberg.Internal.StochasticCalculus
