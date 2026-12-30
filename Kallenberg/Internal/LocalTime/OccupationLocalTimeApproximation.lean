/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.LocalTime.BrownianLocalTimeMean
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Auxiliary results: Approximation of the local time by occupation measures

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.SpatialApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For a finite occupation measure with density `x ↦ L_t^x` in the level, its real measure of a
measurable set is the integral of `x ↦ L_t^x` over that set. -/
private theorem clockOccupationMeasure_real_eq_integral
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hη : clockOccupationMeasure X Q t ω =
      volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω))
    (hmeas : Measurable fun x ↦ L x t ω) (h0 : ∀ x, 0 ≤ L x t ω) :
    (clockOccupationMeasure X Q t ω).real s = ∫ x in s, L x t ω := by
  rw [Measure.real, hη, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hmeas.aestronglyMeasurable).symm

/-- For an occupation measure with density in the level, the real measure of `[a, b)` is the
integral over `(a, b)`. -/
private theorem clockOccupationMeasure_real_Ico_eq_integral_Ioo
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {a b : ℝ}
    (hη : clockOccupationMeasure X Q t ω =
      volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω))
    (hmeas : Measurable fun x ↦ L x t ω) (h0 : ∀ x, 0 ≤ L x t ω) :
    (clockOccupationMeasure X Q t ω).real (Set.Ico a b) = ∫ x in Set.Ioo a b, L x t ω := by
  rw [clockOccupationMeasure_real_eq_integral (s := Set.Ico a b) measurableSet_Ico hη hmeas h0,
    integral_Ico_eq_integral_Ioo]

/-- Uniform convergence on bounded time intervals of right averages over `(x, x + h)` as `h ↓ 0`,
from uniform right-continuity in the level and uniform boundedness in time. -/
private theorem tendstoUniformlyOn_inv_mul_integral_Ioo_right {f : ℝ → ℝ≥0 → ℝ} {x : ℝ} {T : ℝ≥0} {C : ℝ}
    (hmeas : ∀ t : ℝ≥0, Measurable fun y ↦ f y t)
    (hbdd : ∀ (y : ℝ) (t : ℝ≥0), t ≤ T → |f y t| ≤ C)
    (hcont : TendstoUniformlyOn (fun y t ↦ f y t) (fun t ↦ f x t) (𝓝[>] x) (Set.Iic T)) :
    TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * ∫ y in Set.Ioo x (x + h), f y t)
      (fun t ↦ f x t) (𝓝[>] 0) (Set.Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h2ε : 0 < ε / 2 := by positivity
  have hev := (Metric.tendstoUniformlyOn_iff.mp hcont) (ε / 2) h2ε
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨u, hxu, hu⟩ := hev
  let δ : ℝ := u - x
  have hδ : 0 < δ := sub_pos.mpr hxu
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh t ht
  have hhpos : 0 < h := hh.1
  let s : Set ℝ := Set.Ioo x (x + h)
  have hsm : MeasurableSet s := measurableSet_Ioo
  have hsfin : volume s < ∞ := by
    have hsub : s ⊆ Set.Icc x (x + h) := Set.Ioo_subset_Icc_self
    exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  have hInt : IntegrableOn (fun y ↦ f y t) s volume :=
    Measure.integrableOn_of_bounded hsfin.ne (hmeas t).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbdd y t ht)
  have hConstInt : IntegrableOn (fun _ : ℝ ↦ f x t) s volume :=
    integrableOn_const (μ := volume) (s := s) hsfin.ne
  have hreal : volume.real s = h := by
    dsimp [s]
    rw [Real.volume_real_Ioo_of_le (by linarith : x ≤ x + h)]
    ring
  have hconst : (∫ y in s, f x t) = volume.real s * f x t := by
    rw [setIntegral_const]
    simp [smul_eq_mul]
  have hsubint : (∫ y in s, f y t) - (∫ y in s, f x t) = ∫ y in s, (f y t - f x t) :=
    (integral_sub hInt hConstInt).symm
  have hrewrite : f x t * h - (∫ y in s, f y t) = -∫ y in s, (f y t - f x t) := by
    have h1 : f x t * h = ∫ y in s, f x t := by
      rw [hconst, ← hreal, mul_comm]
    rw [h1, ← neg_sub (∫ y in s, f y t) (∫ y in s, f x t), hsubint]
  have hdiff : ‖∫ y in s, (f y t - f x t)‖ ≤ (ε / 2) * h := by
    rw [← hreal]
    refine norm_setIntegral_le_of_norm_le_const hsfin fun y hy ↦ ?_
    have hyu : y ∈ Set.Ioo x u := ⟨hy.1, by
      have : y < x + h := hy.2
      have : h < δ := hh.2
      dsimp [δ] at this
      linarith⟩
    have hdist := hu hyu t ht
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist.le
  have hmain : dist (f x t) (h⁻¹ * ∫ y in s, f y t) < ε := by
    rw [Real.dist_eq]
    calc
      |f x t - h⁻¹ * ∫ y in s, f y t|
          = |h⁻¹ * (f x t * h - ∫ y in s, f y t)| := by
              congr 1
              field_simp [hhpos.ne']
      _ = h⁻¹ * |f x t * h - ∫ y in s, f y t| := by
              rw [abs_mul, abs_inv, abs_of_pos hhpos]
      _ = h⁻¹ * ‖∫ y in s, (f y t - f x t)‖ := by
              rw [hrewrite, abs_neg, Real.norm_eq_abs]
      _ ≤ h⁻¹ * ((ε / 2) * h) := by gcongr
      _ = ε / 2 := by field_simp [hhpos.ne']
      _ < ε := by linarith
  simpa [s] using hmain

/-- Uniform convergence on bounded time intervals of left averages over `(x - h, x)` as `h ↓ 0`,
from uniform left limits in the level and uniform boundedness in time. -/
private theorem tendstoUniformlyOn_inv_mul_integral_Ioo_left {f : ℝ → ℝ≥0 → ℝ} {x : ℝ} {T : ℝ≥0} {C : ℝ}
    {l : ℝ≥0 → ℝ}
    (hmeas : ∀ t : ℝ≥0, Measurable fun y ↦ f y t)
    (hbdd : ∀ (y : ℝ) (t : ℝ≥0), t ≤ T → |f y t| ≤ C)
    (hcont : TendstoUniformlyOn (fun y t ↦ f y t) l (𝓝[<] x) (Set.Iic T)) :
    TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * ∫ y in Set.Ioo (x - h) x, f y t)
      l (𝓝[>] 0) (Set.Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h2ε : 0 < ε / 2 := by positivity
  have hev := (Metric.tendstoUniformlyOn_iff.mp hcont) (ε / 2) h2ε
  rw [Filter.eventually_iff, mem_nhdsLT_iff_exists_Ioo_subset] at hev
  obtain ⟨u, hux, hu⟩ := hev
  let δ : ℝ := x - u
  have hδ : 0 < δ := sub_pos.mpr hux
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh t ht
  have hhpos : 0 < h := hh.1
  let s : Set ℝ := Set.Ioo (x - h) x
  have hsfin : volume s < ∞ := by
    have hsub : s ⊆ Set.Icc (x - h) x := Set.Ioo_subset_Icc_self
    exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  have hInt : IntegrableOn (fun y ↦ f y t) s volume :=
    Measure.integrableOn_of_bounded hsfin.ne (hmeas t).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbdd y t ht)
  have hConstInt : IntegrableOn (fun _ : ℝ ↦ l t) s volume :=
    integrableOn_const (μ := volume) (s := s) hsfin.ne
  have hreal : volume.real s = h := by
    dsimp [s]
    rw [Real.volume_real_Ioo_of_le (by linarith : x - h ≤ x)]
    ring
  have hconst : (∫ y in s, l t) = volume.real s * l t := by
    rw [setIntegral_const]
    simp [smul_eq_mul]
  have hsubint : (∫ y in s, f y t) - (∫ y in s, l t) = ∫ y in s, (f y t - l t) :=
    (integral_sub hInt hConstInt).symm
  have hrewrite : l t * h - (∫ y in s, f y t) = -∫ y in s, (f y t - l t) := by
    have h1 : l t * h = ∫ y in s, l t := by
      rw [hconst, ← hreal, mul_comm]
    rw [h1, ← neg_sub (∫ y in s, f y t) (∫ y in s, l t), hsubint]
  have hdiff : ‖∫ y in s, (f y t - l t)‖ ≤ (ε / 2) * h := by
    rw [← hreal]
    refine norm_setIntegral_le_of_norm_le_const hsfin fun y hy ↦ ?_
    have hyu : y ∈ Set.Ioo u x := ⟨by
      have : x - h < y := hy.1
      have : h < δ := hh.2
      dsimp [δ] at this
      linarith, hy.2⟩
    have hdist := hu hyu t ht
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist.le
  have hmain : dist (l t) (h⁻¹ * ∫ y in s, f y t) < ε := by
    rw [Real.dist_eq]
    calc
      |l t - h⁻¹ * ∫ y in s, f y t|
          = |h⁻¹ * (l t * h - ∫ y in s, f y t)| := by
              congr 1
              field_simp [hhpos.ne']
      _ = h⁻¹ * |l t * h - ∫ y in s, f y t| := by
              rw [abs_mul, abs_inv, abs_of_pos hhpos]
      _ = h⁻¹ * ‖∫ y in s, (f y t - l t)‖ := by
              rw [hrewrite, abs_neg, Real.norm_eq_abs]
      _ ≤ h⁻¹ * ((ε / 2) * h) := by gcongr
      _ = ε / 2 := by field_simp [hhpos.ne']
      _ < ε := by linarith
  simpa [s] using hmain

/-- [kallenberg2021], Corollary 29.6: outside one null set, `L_t^x = lim h⁻¹ η_t [x, x + h)` as
`h > 0` tends to `0`, for all `x` and `t`. The convergence is moreover uniform for `t` in bounded
intervals. -/
theorem ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h)))
        (fun t ↦ L x t ω) (𝓝[>] 0) (Set.Iic T) := by
  filter_upwards [ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_measurable_level_of_isSemimartingaleLocalTimeField hL,
    ae_exists_forall_abs_le_of_isSemimartingaleLocalTimeField h𝓕 hL,
    hL.tendstoUniformlyOn_right] with ω hη hprop hmeas hbdd hcont
  intro x T
  obtain ⟨C, K, hC0, hC, hK⟩ := hbdd T
  have hright := tendstoUniformlyOn_inv_mul_integral_Ioo_right (f := fun y t ↦ L y t ω)
    (x := x) (T := T) (C := C) hmeas hC (hcont x T)
  refine hright.congr ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
  intro t ht
  dsimp only
  have h0 : ∀ y, 0 ≤ L y t ω := by
    intro y
    obtain ⟨hz, hm, -⟩ := hprop.1 y
    exact hz ▸ hm (zero_le : (0 : ℝ≥0) ≤ t)
  have hreal := clockOccupationMeasure_real_eq_integral (X := X) (Q := Q) (L := L) (t := t) (ω := ω)
    (s := Set.Ico x (x + h)) measurableSet_Ico (hη t).2 (hmeas t) h0
  rw [hreal, integral_Ico_eq_integral_Ioo]

/-- Complement to [kallenberg2021], Corollary 29.6: the intervals to the left of `x` give the left
limit `L_t^{x-}`, and the symmetric intervals give the mean of `L_t^x` and `L_t^{x-}`, outside one
null set, uniformly for `t` in bounded intervals. -/
theorem ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_and_Ioo_nhdsGT (h𝓕 : 𝓕.IsCompleteFor P)
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x))
        (fun t ↦ Function.leftLim (fun y ↦ L y t ω) x) (𝓝[>] 0) (Set.Iic T) ∧
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ (2 * h)⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ioo (x - h) (x + h)))
        (fun t ↦ (L x t ω + Function.leftLim (fun y ↦ L y t ω) x) / 2) (𝓝[>] 0) (Set.Iic T) := by
  filter_upwards [ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL hQ,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_measurable_level_of_isSemimartingaleLocalTimeField hL,
    ae_exists_forall_abs_le_of_isSemimartingaleLocalTimeField h𝓕 hL,
    hL.tendstoUniformlyOn_right, hL.exists_tendstoUniformlyOn_left] with ω hη hprop hmeas hbdd hright_cont hleft_cont
  intro x T
  obtain ⟨C, K, hC0, hC, hK⟩ := hbdd T
  obtain ⟨l, hl⟩ := hleft_cont x
  have hlT : TendstoUniformlyOn (fun b t ↦ L b t ω) l (𝓝[<] x) (Set.Iic T) := hl T
  have hleft_ioo := tendstoUniformlyOn_inv_mul_integral_Ioo_left (f := fun y t ↦ L y t ω)
    (x := x) (T := T) (C := C) (l := l) hmeas hC hlT
  have hright_ioo := tendstoUniformlyOn_inv_mul_integral_Ioo_right (f := fun y t ↦ L y t ω)
    (x := x) (T := T) (C := C) hmeas hC (hright_cont x T)
  have hleft_target : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x))
      (fun t ↦ Function.leftLim (fun y ↦ L y t ω) x) (𝓝[>] 0) (Set.Iic T) := by
    have hleft_eta : TendstoUniformlyOn
        (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x))
        l (𝓝[>] 0) (Set.Iic T) := by
      refine hleft_ioo.congr ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
      intro t ht
      dsimp only
      have h0 : ∀ y, 0 ≤ L y t ω := by
        intro y
        obtain ⟨hz, hm, -⟩ := hprop.1 y
        exact hz ▸ hm (zero_le : (0 : ℝ≥0) ≤ t)
      rw [clockOccupationMeasure_real_Ico_eq_integral_Ioo (a := x - h) (b := x) (hη t).2 (hmeas t) h0]
    refine hleft_eta.congr_right ?_
    intro t ht
    have htend : Tendsto (fun y ↦ L y t ω) (𝓝[<] x) (𝓝 (l t)) := hlT.tendsto_at ht
    exact (leftLim_eq_of_tendsto htend).symm
  have hright_target : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h)))
      (fun t ↦ L x t ω) (𝓝[>] 0) (Set.Iic T) := by
    refine hright_ioo.congr ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
    intro t ht
    dsimp only
    have h0 : ∀ y, 0 ≤ L y t ω := by
      intro y
      obtain ⟨hz, hm, -⟩ := hprop.1 y
      exact hz ▸ hm (zero_le : (0 : ℝ≥0) ≤ t)
    rw [clockOccupationMeasure_real_Ico_eq_integral_Ioo (a := x) (b := x + h) (hη t).2 (hmeas t) h0]
  refine ⟨hleft_target, ?_⟩
  let c : ℝ := 1 / 2
  have hcL : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x)))
      (fun t ↦ c * Function.leftLim (fun y ↦ L y t ω) x) (𝓝[>] 0) (Set.Iic T) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (uniformContinuous_const_smul (c := c)).comp_tendstoUniformlyOn hleft_target
  have hcR : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦ c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))))
      (fun t ↦ c * L x t ω) (𝓝[>] 0) (Set.Iic T) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (uniformContinuous_const_smul (c := c)).comp_tendstoUniformlyOn hright_target
  have hcomb : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦
        c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x)) +
          c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))))
      (fun t ↦ c * Function.leftLim (fun y ↦ L y t ω) x + c * L x t ω) (𝓝[>] 0) (Set.Iic T) :=
    hcL.add hcR
  have hcomb_target : TendstoUniformlyOn
      (fun (h : ℝ) (t : ℝ≥0) ↦
        c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x)) +
          c * (h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))))
      (fun t ↦ (L x t ω + Function.leftLim (fun y ↦ L y t ω) x) / 2) (𝓝[>] 0) (Set.Iic T) := by
    refine hcomb.congr_right ?_
    intro t ht
    dsimp [c]
    ring
  refine hcomb_target.congr ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
  intro t ht
  dsimp only
  have hhpos : 0 < h := hh.1
  have h0 : ∀ y, 0 ≤ L y t ω := by
    intro y
    obtain ⟨hz, hm, -⟩ := hprop.1 y
    exact hz ▸ hm (zero_le : (0 : ℝ≥0) ≤ t)
  have hIcoL : (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x) =
      ∫ y in Set.Ioo (x - h) x, L y t ω :=
    clockOccupationMeasure_real_Ico_eq_integral_Ioo (a := x - h) (b := x) (hη t).2 (hmeas t) h0
  have hIcoR : (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h)) =
      ∫ y in Set.Ioo x (x + h), L y t ω :=
    clockOccupationMeasure_real_Ico_eq_integral_Ioo (a := x) (b := x + h) (hη t).2 (hmeas t) h0
  have hIoo : (clockOccupationMeasure X Q t ω).real (Set.Ioo (x - h) (x + h)) =
      ∫ y in Set.Ioo (x - h) (x + h), L y t ω :=
    clockOccupationMeasure_real_eq_integral (s := Set.Ioo (x - h) (x + h)) measurableSet_Ioo
      (hη t).2 (hmeas t) h0
  have hIntOn : ∀ a b : ℝ, IntegrableOn (fun y ↦ L y t ω) (Set.Ioc a b) volume := by
    intro a b
    have hsfin : volume (Set.Ioc a b) < ∞ :=
      (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    exact Measure.integrableOn_of_bounded hsfin.ne (hmeas t).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC y t ht)
  have hIoc_union : Set.Ioc (x - h) (x + h) = Set.Ioc (x - h) x ∪ Set.Ioc x (x + h) := by
    ext y
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : y ≤ x
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith)⟩
      · exact ⟨lt_trans (by linarith) h1, h2⟩
  have hdisj : Disjoint (Set.Ioc (x - h) x) (Set.Ioc x (x + h)) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ (not_lt_of_ge hy1.2) hy2.1
  have hsplit : (∫ y in Set.Ioo (x - h) (x + h), L y t ω) =
      (∫ y in Set.Ioo (x - h) x, L y t ω) + (∫ y in Set.Ioo x (x + h), L y t ω) := by
    rw [← integral_Ioc_eq_integral_Ioo (f := fun y ↦ L y t ω) (x := x - h) (y := x + h)]
    rw [hIoc_union, setIntegral_union hdisj measurableSet_Ioc (hIntOn (x - h) x) (hIntOn x (x + h))]
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  rw [hIcoL, hIcoR, hIoo, hsplit]
  dsimp [c]
  field_simp [hhpos.ne']

/-- [kallenberg2021], Corollary 29.6, read with `h` of both signs, fails wherever the local time is
not `0`: for `h < 0` the interval `[x, x + h)` is empty. -/
theorem ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_iff_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0),
      Tendsto (fun h : ℝ ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))) (𝓝[≠] 0) (𝓝 (L x t ω)) ↔
        L x t ω = 0 := by
  filter_upwards [ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT h𝓕 hL hQ] with ω hright
  intro x t
  let f : ℝ → ℝ := fun h ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))
  have hleft_zero : Tendsto f (𝓝[<] 0) (𝓝 0) := by
    have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[<] 0] f := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)) (a := (0 : ℝ))] with h hh
      have hhlt : h < 0 := hh
      have hempty : Set.Ico x (x + h) = ∅ := Set.Ico_eq_empty_of_le (by linarith)
      simp [f, hempty]
    exact tendsto_const_nhds.congr' heq
  constructor
  · intro htend
    have hlim_left : Tendsto f (𝓝[<] 0) (𝓝 (L x t ω)) :=
      htend.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
    exact tendsto_nhds_unique hlim_left hleft_zero
  · intro hzero
    rw [hzero]
    have hright_lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hTU := hright x t
      have hlim := hTU.tendsto_at (Set.mem_Iic.2 le_rfl)
      simpa [f, hzero] using hlim
    rw [← nhdsLT_sup_nhdsGT (0 : ℝ)]
    exact tendsto_sup.mpr ⟨hleft_zero, hright_lim⟩

/-- [kallenberg2021], Corollary 29.6, the reading with `h` of both signs does not hold: for an
`𝓕`-Brownian motion, `x = 0` and `t = 1`, it is not almost surely true that `h⁻¹ η_t [x, x + h)`
tends to `L_t^x` as `h ≠ 0` tends to `0`. -/
theorem not_ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P)
    {B Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    (hQ : IsSemimartingaleCovariation 𝓕 P B B Q) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun h : ℝ ↦ h⁻¹ * (clockOccupationMeasure B Q 1 ω).real (Set.Ico 0 (0 + h))) (𝓝[≠] 0)
      (𝓝 (L 0 1 ω)) := by
  intro hae
  have hiff := ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_iff_eq_zero h𝓕 hL hQ
  have hae0 : ∀ᵐ ω ∂P, L 0 1 ω = 0 := by
    filter_upwards [hiff, hae] with ω hω htend
    exact (hω 0 1).mp htend
  have hnull : P {ω | 0 < L 0 1 ω} = 0 := by
    rw [ae_iff] at hae0
    refine measure_mono_null ?_ hae0
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact ne_of_gt hω
  have hpos : 0 < P {ω | 0 < L 0 1 ω} := by
    simpa using measure_localTime_pos_of_isBrownianReal h𝓕 hB hB𝓕 (hL.isSemimartingaleLocalTime 0)
  exact (ne_of_gt hpos) hnull

end Stochastic

end Kallenberg.Internal.LocalTime
