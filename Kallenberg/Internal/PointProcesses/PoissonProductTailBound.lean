/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Auxiliary results ([kallenberg2021], 15.23)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DoublePoissonIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

private lemma one_sub_exp_neg_le_two_mul_div {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ 2 * x / (2 + x) := by
  have hden : 0 < 2 + x := by linarith
  by_cases hx2 : x < 2
  · have hnum : 0 < 2 - x := by linarith
    have hexp := Real.exp_le_two_add_div_two_sub hx hx2
    have hmul : (2 - x) * Real.exp x ≤ 2 + x := by
      rw [mul_comm, ← le_div_iff₀ hnum]
      exact hexp
    rw [Real.exp_neg]
    rw [le_div_iff₀ hden]
    rw [← sub_nonneg]
    have hexp_pos := Real.exp_pos x
    have hid : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    have hgoal : 0 ≤ 2 * x - (1 - (Real.exp x)⁻¹) * (2 + x) := by
      have hrepr : 2 * x - (1 - (Real.exp x)⁻¹) * (2 + x) =
          (Real.exp x)⁻¹ * (2 + x - (2 - x) * Real.exp x) := by
        field_simp
        ring
      rw [hrepr]
      exact mul_nonneg (inv_nonneg.mpr hexp_pos.le) (sub_nonneg.mpr hmul)
    exact hgoal
  · have hx2' : 2 ≤ x := le_of_not_gt hx2
    have hrational : 1 ≤ 2 * x / (2 + x) := by
      rw [le_div_iff₀ hden]
      linarith
    have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    linarith

private lemma sq_div_two_le_measure_gt_mul_lintegral_sq_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {m : ℝ≥0∞}
    (hm : ∫⁻ ω, X ω ∂P = m) (hmfin : m < ∞) :
    (m / 2) ^ 2 ≤ P {ω | m / 2 < X ω} * ∫⁻ ω, (X ω) ^ 2 ∂P := by
  let A : Set Ω := {ω | m / 2 < X ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hX
  have hpoint : ∀ ω, X ω ≤ m / 2 + A.indicator X ω := by
    intro ω
    by_cases hω : m / 2 < X ω
    · simp [A, hω]
    · simp [A, hω, le_of_not_gt hω]
  have hmean : m ≤ m / 2 + ∫⁻ ω, A.indicator X ω ∂P := by
    calc m = ∫⁻ ω, X ω ∂P := hm.symm
      _ ≤ ∫⁻ ω, (m / 2 + A.indicator X ω) ∂P := lintegral_mono hpoint
      _ = m / 2 + ∫⁻ ω, A.indicator X ω ∂P := by
        rw [lintegral_add_left measurable_const]
        simp
  have hmhalf : m / 2 + m / 2 = m := by
    rw [← ENNReal.add_div, ← two_mul, mul_comm 2 m]
    exact ENNReal.mul_div_cancel_right (a := m) (b := 2) (by norm_num) (by norm_num)
  have hmean' : m / 2 ≤ ∫⁻ ω, A.indicator X ω ∂P := by
    apply ENNReal.le_of_add_le_add_left (a := m / 2) (by exact ne_of_lt (ENNReal.div_lt_top hmfin.ne (by norm_num)))
    rw [hmhalf]
    exact hmean
  have hI : ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P A := lintegral_indicator_one hA
  have hIpow : ∫⁻ ω, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂P = P A := by
    rw [← hI]
    congr with ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hJ : ∫⁻ ω, A.indicator X ω ∂P = ∫⁻ ω, (X * (A.indicator (fun _ ↦ (1 : ℝ≥0∞)))) ω ∂P := by
    congr with ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (f := X)
    (g := A.indicator (fun _ ↦ (1 : ℝ≥0∞))) hX.aemeasurable (measurable_const.indicator hA).aemeasurable
  rw [← hJ, hIpow] at hholder
  have hsqrt (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    convert ENNReal.rpow_inv_natCast_pow (x := a) (n := 2) (by norm_num) using 1
    norm_num
  have hholder_sq : (∫⁻ ω, A.indicator X ω ∂P) ^ 2 ≤
      P A * ∫⁻ ω, (X ω) ^ 2 ∂P := by
    calc (∫⁻ ω, A.indicator X ω ∂P) ^ 2
        ≤ ((∫⁻ ω, (X ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
          (P A) ^ (1 / (2 : ℝ))) ^ 2 := by
          apply ENNReal.pow_le_pow_left
          simpa only [ENNReal.rpow_two, one_div] using hholder
      _ = P A * ∫⁻ ω, (X ω) ^ 2 ∂P := by
        rw [mul_pow, hsqrt, hsqrt, mul_comm]
        simp only [ENNReal.rpow_two]
  exact (ENNReal.pow_le_pow_left hmean' (n := 2)).trans hholder_sq

private lemma sq_div_two_le_measure_gt_mul_lintegral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {m : ℝ≥0∞}
    (hm : ∫⁻ ω, X ω ∂P = m) (hmfin : m < ∞) :
    (m / 2) ^ 2 ≤ P {ω | m / 2 < X ω} * ∫⁻ ω, (X ω) ^ 2 ∂P := by
  let Y : Ω → ℝ≥0∞ := hX.mk X
  have hY : Measurable Y := hX.measurable_mk
  have hXY : X =ᵐ[P] Y := hX.ae_eq_mk
  have hmY : ∫⁻ ω, Y ω ∂P = m := by
    rw [← hm]
    exact lintegral_congr_ae hXY.symm
  have hsq : ∫⁻ ω, (X ω) ^ 2 ∂P = ∫⁻ ω, (Y ω) ^ 2 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hXY] with ω hω
    rw [hω]
  have hset : {ω | m / 2 < X ω} =ᵐ[P] {ω | m / 2 < Y ω} := by
    filter_upwards [hXY] with ω hω
    simp [hω]
  rw [measure_congr hset, hsq]
  exact sq_div_two_le_measure_gt_mul_lintegral_sq_of_measurable hY hmY hmfin

private lemma lintegral_sq_lintegral_prod_poisson_le
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) (hf_le : ∀ z, f z ≤ 1) :
    ∫⁻ ω, (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ^ 2 ∂P ≤
      (∫⁻ z, f z ∂μ.prod ν) +
        2 * max (essSup (fun s ↦ ∫⁻ t, f (s, t) ∂ν) μ)
          (essSup (fun t ↦ ∫⁻ s, f (s, t) ∂μ) ν) * (∫⁻ z, f z ∂μ.prod ν) +
        (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
  let _ := hξ.sigmaFinite
  let _ := hη.sigmaFinite
  let f₁ : S → ℝ≥0∞ := fun s ↦ ∫⁻ t, f (s, t) ∂ν
  let f₂ : T → ℝ≥0∞ := fun t ↦ ∫⁻ s, f (s, t) ∂μ
  let M : ℝ≥0∞ := max (essSup f₁ μ) (essSup f₂ ν)
  have hf₁ : Measurable f₁ := hf.lintegral_prod_right'
  have hf₂ : Measurable f₂ := hf.lintegral_prod_left'
  have hfsq : ∫⁻ z, f z ^ 2 ∂μ.prod ν ≤ ∫⁻ z, f z ∂μ.prod ν := by
    apply lintegral_mono
    intro z
    simpa only [pow_two, mul_one] using mul_le_mul_right (hf_le z) (f z)
  have h₁ : ∫⁻ s, (f₁ s) ^ 2 ∂μ ≤ M * ∫⁻ z, f z ∂μ.prod ν := by
    calc ∫⁻ s, (f₁ s) ^ 2 ∂μ ≤ ∫⁻ s, M * f₁ s ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ENNReal.ae_le_essSup f₁] with s hs
          have hsM : f₁ s ≤ M := hs.trans (le_max_left _ _)
          simpa only [pow_two] using mul_le_mul_left hsM (f₁ s)
      _ = M * ∫⁻ s, f₁ s ∂μ := lintegral_const_mul M hf₁
      _ = M * ∫⁻ z, f z ∂μ.prod ν := by rw [← MeasureTheory.lintegral_prod _ hf.aemeasurable]
  have h₂ : ∫⁻ t, (f₂ t) ^ 2 ∂ν ≤ M * ∫⁻ z, f z ∂μ.prod ν := by
    calc ∫⁻ t, (f₂ t) ^ 2 ∂ν ≤ ∫⁻ t, M * f₂ t ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ENNReal.ae_le_essSup f₂] with t ht
          have htM : f₂ t ≤ M := ht.trans (le_max_right _ _)
          simpa only [pow_two] using mul_le_mul_left htM (f₂ t)
      _ = M * ∫⁻ t, f₂ t ∂ν := lintegral_const_mul M hf₂
      _ = M * ∫⁻ z, f z ∂μ.prod ν := by rw [← MeasureTheory.lintegral_prod_symm _ hf.aemeasurable]
  rw [lintegral_sq_lintegral_prod_poisson hξ hη hind hf]
  calc ∫⁻ z, f z ^ 2 ∂μ.prod ν + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν +
        ∫⁻ s, (∫⁻ t, f (s, t) ∂ν) ^ 2 ∂μ + (∫⁻ z, f z ∂μ.prod ν) ^ 2
      ≤ (∫⁻ z, f z ∂μ.prod ν) + M * (∫⁻ z, f z ∂μ.prod ν) +
        M * (∫⁻ z, f z ∂μ.prod ν) + (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
        exact add_le_add (add_le_add (add_le_add hfsq h₂) h₁) le_rfl
    _ = (∫⁻ z, f z ∂μ.prod ν) + 2 * M * (∫⁻ z, f z ∂μ.prod ν) +
        (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by ring

private lemma one_sub_exp_neg_div_eight_le_of_moments {r K p Q : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hp : 0 ≤ p) (hpaley : (r / 2) ^ 2 ≤ p * Q)
    (hQ : Q ≤ r + 2 * K * r + r ^ 2) :
    (1 - Real.exp (-(r / (1 + K)))) / 8 ≤ p := by
  let D : ℝ := r + 2 + 2 * K
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hQD : Q ≤ r * D := by
    dsimp [D]
    nlinarith
  have hprod : p * Q ≤ p * (r * D) := mul_le_mul_of_nonneg_left hQD hp
  have hscaled : r * r ≤ (4 * p * D) * r := by
    nlinarith
  have hr4 : r ≤ 4 * p * D := le_of_mul_le_mul_right hscaled hr
  have hpD : r / (4 * D) ≤ p := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * D)]
    nlinarith
  have hx : 0 ≤ r / (1 + K) := div_nonneg hr.le (by positivity)
  calc (1 - Real.exp (-(r / (1 + K)))) / 8
      ≤ (2 * (r / (1 + K)) / (2 + r / (1 + K))) / 8 := by
        gcongr
        exact one_sub_exp_neg_le_two_mul_div hx
    _ = r / (4 * D) := by
      dsimp [D]
      have h1 : 0 < 1 + K := by linarith
      field_simp
      ring
    _ ≤ p := hpD

/-- [kallenberg2021], Lemma 15.23: the second-moment tail bound for the integral against the
product of two independent Poisson processes. -/
theorem oneSubExpNeg_div_le_measure_lintegral_prod_gt
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    (hind : IndepFun ξ η P) {f : S × T → ℝ≥0∞} (hf : Measurable f) (hf_le : ∀ z, f z ≤ 1)
    (hfin : ∫⁻ z, f z ∂μ.prod ν < ∞) :
    ENNReal.oneSubExpNeg ((∫⁻ z, f z ∂μ.prod ν) /
        (1 + max (essSup (fun s ↦ ∫⁻ t, f (s, t) ∂ν) μ) (essSup (fun t ↦ ∫⁻ s, f (s, t) ∂μ) ν))) / 8 ≤
      P {ω | (∫⁻ z, f z ∂μ.prod ν) / 2 < ∫⁻ z, f z ∂(ξ ω).prod (η ω)} := by
  let m : ℝ≥0∞ := ∫⁻ z, f z ∂μ.prod ν
  let M : ℝ≥0∞ := max (essSup (fun s ↦ ∫⁻ t, f (s, t) ∂ν) μ)
    (essSup (fun t ↦ ∫⁻ s, f (s, t) ∂μ) ν)
  let X : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, f z ∂(ξ ω).prod (η ω)
  let q : ℝ≥0∞ := ∫⁻ ω, (X ω) ^ 2 ∂P
  let A : Set Ω := {ω | m / 2 < X ω}
  change ENNReal.oneSubExpNeg (m / (1 + M)) / 8 ≤ P A
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  have hm : ∫⁻ ω, X ω ∂P = m := lintegral_lintegral_prod_poisson hξ hη hind hf
  have hX : AEMeasurable X P := aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hf
  have hmfin : m < ∞ := hfin
  by_cases hm0 : m = 0
  · simp [hm0, oneSubExpNeg_zero]
  by_cases hMtop : M = ∞
  · simp [hMtop, oneSubExpNeg_zero]
  have hpaley : (m / 2) ^ 2 ≤ P A * q :=
    sq_div_two_le_measure_gt_mul_lintegral_sq hX hm hmfin
  have hqbound : q ≤ m + 2 * M * m + m ^ 2 :=
    lintegral_sq_lintegral_prod_poisson_le hξ hη hind hf hf_le
  have hmtop : m ≠ ∞ := hmfin.ne
  have hprodtop : 2 * M * m ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hMtop) hmtop
  have hsqtop : m ^ 2 ≠ ∞ := by
    rw [pow_two]
    exact ENNReal.mul_ne_top hmtop hmtop
  have haddtop : m + 2 * M * m ≠ ∞ := ENNReal.add_ne_top.2 ⟨hmtop, hprodtop⟩
  have hboundtop : m + 2 * M * m + m ^ 2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨haddtop, hsqtop⟩
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top hboundtop hqbound
  have hpaleyR : (m.toReal / 2) ^ 2 ≤ (P A).toReal * q.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top P A) hqtop) hpaley
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] using h
  have hreal_bound : (m + 2 * M * m + m ^ 2).toReal =
      m.toReal + 2 * M.toReal * m.toReal + m.toReal ^ 2 := by
    rw [ENNReal.toReal_add haddtop hsqtop,
      ENNReal.toReal_add hmtop hprodtop, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hqR : q.toReal ≤ m.toReal + 2 * M.toReal * m.toReal + m.toReal ^ 2 := by
    have h := ENNReal.toReal_mono hboundtop hqbound
    rwa [hreal_bound] at h
  have hr : 0 < m.toReal := ENNReal.toReal_pos hm0 hmfin.ne
  have hreal : (1 - Real.exp (-(m.toReal / (1 + M.toReal)))) / 8 ≤ (P A).toReal :=
    one_sub_exp_neg_div_eight_le_of_moments hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hpaleyR hqR
  have hxfin : m / (1 + M) ≠ ∞ := ENNReal.div_ne_top hmfin.ne (by simp)
  have hxreal : (m / (1 + M)).toReal = m.toReal / (1 + M.toReal) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top hMtop, ENNReal.toReal_one]
  have hxψ : ENNReal.oneSubExpNeg (m / (1 + M)) =
      ENNReal.ofReal (1 - Real.exp (-(m.toReal / (1 + M.toReal)))) := by
    let x : ℝ≥0 := (m / (1 + M)).toNNReal
    have hx : (x : ℝ≥0∞) = m / (1 + M) := ENNReal.coe_toNNReal hxfin
    rw [← hx, oneSubExpNeg_spec.1]
    congr 2
    have hxr : (x : ℝ) = m.toReal / (1 + M.toReal) := by
      change (m / (1 + M)).toReal = m.toReal / (1 + M.toReal)
      exact hxreal
    rw [hxr]
  rw [hxψ]
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal (measure_ne_top P A)] at hof
  exact hof

end Kallenberg.Internal.PointProcesses
