/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.ExponentialCoefficientBounds
public import Kallenberg.Internal.Semimartingales.OptionalBracketExponential
public import Kallenberg.Internal.Semimartingales.PredictableBracketExponential
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.PredictableCovariationAlgebra
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.BoundedJumpDecomposition
public import Kallenberg.Internal.Semimartingales.ContinuousBracketAgreement
public import Kallenberg.Internal.Semimartingales.ContinuousCovariationIdentity
public import Kallenberg.Internal.Martingale.Inequalities
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.Semimartingales.ExponentCoefficient
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Exponential bounds for the maximum

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ExponentialInequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### The real inequalities -/

/-- The optional exponential coefficient is at most `1 / (2 (1 - z))` for `0 ≤ z < 1`. -/
private lemma optionalExponentCoeff_le_one_div_two_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    optionalExponentCoeff z ≤ 1 / (2 * (1 - z)) := by
  rw [optionalExponentCoeff_eq_integral hz1]
  have h2 : 0 < 1 - z := by linarith
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - z * s := by
    intro s hs
    have hzs : z * s ≤ z := by nlinarith [hs.2, hz0]
    linarith
  have hchord : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 / (1 - z * s) ≤ (1 - s) + s / (1 - z) := by
    intro s hs
    have h1 : 0 < 1 - z * s := hden_pos s hs
    rw [div_le_iff₀ h1]
    have heq : ((1 - s) + s / (1 - z)) * (1 - z * s) = (1 - z + z ^ 2 * (s - s ^ 2)) / (1 - z) := by
      field_simp [ne_of_gt h1, ne_of_gt h2]
      ring
    rw [heq, le_div_iff₀ h2]
    have hnn : 0 ≤ z ^ 2 * (s - s ^ 2) := by
      apply mul_nonneg (sq_nonneg z)
      nlinarith [hs.1, hs.2]
    nlinarith
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s / (1 - z * s) ≤ s * (1 - s) + s ^ 2 / (1 - z) := by
    intro s hs
    have h := mul_le_mul_of_nonneg_left (hchord s hs) hs.1
    calc s / (1 - z * s) = s * (1 / (1 - z * s)) := by ring
      _ ≤ s * ((1 - s) + s / (1 - z)) := h
      _ = s * (1 - s) + s ^ 2 / (1 - z) := by ring
  have hint1 : IntervalIntegrable (fun s : ℝ => s / (1 - z * s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine ContinuousOn.div continuousOn_id ?_ ?_
    · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    · intro s hs
      exact ne_of_gt (hden_pos s hs)
  have hint2 : IntervalIntegrable (fun s : ℝ => s * (1 - s) + s ^ 2 / (1 - z)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun_prop
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hbound
  have hA : ∫ s in (0 : ℝ)..1, s * (1 - s) = 1 / 6 := by
    have hfun : (fun s : ℝ => s * (1 - s)) = fun s : ℝ => s - s ^ 2 := by funext s; ring
    have hI1 : IntervalIntegrable (fun s : ℝ => s) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable _ _
    have hsubint : ∫ s in (0 : ℝ)..1, (s - s ^ 2) = (∫ s in (0 : ℝ)..1, s) - ∫ s in (0 : ℝ)..1, s ^ 2 := by
      simpa only [Pi.sub_apply] using intervalIntegral.integral_sub hI1 hI2
    rw [hfun, hsubint, integral_id, integral_pow]
    norm_num
  have hB : ∫ s in (0 : ℝ)..1, s ^ 2 / (1 - z) = 1 / (3 * (1 - z)) := by
    have hfun : (fun s : ℝ => s ^ 2 / (1 - z)) = fun s => (1 - z)⁻¹ * s ^ 2 := by
      funext s; rw [div_eq_mul_inv, mul_comm]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hsum : ∫ s in (0 : ℝ)..1, (s * (1 - s) + s ^ 2 / (1 - z)) =
      1 / 6 + 1 / (3 * (1 - z)) := by
    have hI1 : IntervalIntegrable (fun s : ℝ => s * (1 - s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      fun_prop
    have hI2 : IntervalIntegrable (fun s : ℝ => s ^ 2 / (1 - z)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      fun_prop
    rw [intervalIntegral.integral_add hI1 hI2, hA, hB]
  rw [hsum] at hmono
  refine hmono.trans ?_
  have hfin : 1 / 6 + 1 / (3 * (1 - z)) ≤ 1 / (2 * (1 - z)) := by
    rw [div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hfin

/-- The predictable exponential coefficient satisfies `2 z g(z) ≤ e^z - 1` for `z ≥ 0`. -/
private lemma two_mul_predictableExponentCoeff_le_exp_sub_one {z : ℝ} (hz : 0 ≤ z) :
    2 * z * predictableExponentCoeff z ≤ Real.exp z - 1 := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · simp [predictableExponentCoeff]
  · have hz0 : z ≠ 0 := ne_of_gt hzpos
    have hform : predictableExponentCoeff z = (Real.exp z - 1 - z) / z ^ 2 := by
      simp [predictableExponentCoeff, hz0]
    rw [hform]
    have hmul : 2 * z * ((Real.exp z - 1 - z) / z ^ 2) = 2 * (Real.exp z - 1 - z) / z := by
      field_simp [hz0]
    rw [hmul, div_le_iff₀ hzpos]
    have hstep : ∀ t : ℝ, 0 ≤ t → (1 - t) * Real.exp t ≤ 1 := by
      intro t ht
      rcases le_total t 1 with ht1 | ht1
      · have h : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
              mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
          _ = 1 := by rw [← Real.exp_add]; simp
      · have h : 1 - t ≤ 0 := by linarith
        exact (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos t).le).trans zero_le_one
    have hmono : MonotoneOn (fun t : ℝ => (2 + t) - (2 - t) * Real.exp t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 ≤ x := le_of_lt hx
        have hd : HasDerivAt (fun t : ℝ => (2 + t) - (2 - t) * Real.exp t)
            (1 - (1 - x) * Real.exp x) x := by
          have h1 : HasDerivAt (fun t : ℝ => 2 + t) 1 x := by
            simpa using (hasDerivAt_id x).const_add 2
          have h2 : HasDerivAt (fun t : ℝ => 2 - t) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 2
          have h3 := h2.mul (Real.hasDerivAt_exp x)
          have h4 := h1.sub h3
          convert h4 using 1
          ring
        rw [hd.deriv]
        linarith [hstep x hx0]
    have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show z ∈ Set.Ici 0 from hz) hz
    have h0 : (2 + (0 : ℝ)) - (2 - 0) * Real.exp 0 = 0 := by norm_num
    change (2 + (0 : ℝ)) - (2 - 0) * Real.exp 0 ≤ (2 + z) - (2 - z) * Real.exp z at hle
    rw [h0] at hle
    nlinarith

/-! ### A maximal inequality for nonnegative supermartingales -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- Maximal inequality for a nonnegative supermartingale with almost surely right-continuous paths:
for `a > 0`, `a * P(sup_t X_t ≥ a) ≤ E X_0`. -/
theorem mul_measureReal_totalSup_ge_le_integral_of_supermartingale {X : ℝ≥0 → Ω → ℝ}
    (hX : Supermartingale X 𝓕 P) (hnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | ENNReal.ofReal a ≤ totalSup X ω} ≤ ∫ ω, X 0 ω ∂P := by
  let 𝓕ℚ : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun p q hpq ↦ 𝓕.mono (by exact_mod_cast hpq)
      le' := fun q ↦ 𝓕.le (q : ℝ≥0) }
  let Y : ℚ≥0 → Ω → ℝ := fun q ω ↦ -X (q : ℝ≥0) ω
  have hY : Submartingale Y 𝓕ℚ P := by
    refine ⟨fun q ↦ (hX.neg).stronglyAdapted (q : ℝ≥0), ?_, fun q ↦ (hX.neg).2.2 (q : ℝ≥0)⟩
    intro p q hpq
    exact (hX.neg).2.1 (p : ℝ≥0) (q : ℝ≥0) (by exact_mod_cast hpq)
  have hFinite : ∀ (b : ℝ) (F : Finset ℚ≥0),
      b * P.real {ω | ∃ q ∈ F, b < X (q : ℝ≥0) ω} ≤ ∫ ω, X 0 ω ∂P := by
    intro b F
    rcases F.eq_empty_or_nonempty with rfl | hne
    · have hzero : {ω | ∃ q ∈ (∅ : Finset ℚ≥0), b < X (q : ℝ≥0) ω} = ∅ := by
        ext ω; simp
      rw [hzero, measureReal_empty, mul_zero]
      exact integral_nonneg_of_ae (hnonneg.mono fun ω h => h 0)
    · let u : ℚ≥0 := F.max' hne
      have hv : ∀ t ∈ F, (0 : ℚ≥0) ≤ t := fun t _ => (zero_le : (0 : ℚ≥0) ≤ t)
      have hF : ∀ t ∈ F, t ≤ u := fun t ht => F.le_max' t ht
      have h := Kallenberg.Internal.Martingale.integral_add_mul_measureReal_exists_lt_le (𝓕 := 𝓕ℚ) (X := Y) hY b
        (u := u) (v := 0) (zero_le : (0 : ℚ≥0) ≤ u) F hv hF
      have hset : {ω | ∃ t ∈ F, Y t ω < -b} = {ω | ∃ t ∈ F, b < X (t : ℝ≥0) ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Y, neg_lt_neg_iff]
      rw [hset] at h
      have hY0 : ∫ ω, Y 0 ω ∂P = -∫ ω, X 0 ω ∂P := by
        have hfun : Y 0 = fun ω => -X 0 ω := by funext ω; simp [Y]
        rw [hfun]
        exact integral_neg (f := fun ω => X 0 ω) (μ := P)
      have hYu_nonpos : ∫ ω in {ω | ∃ t ∈ F, b < X (t : ℝ≥0) ω}ᶜ, Y u ω ∂P ≤ 0 := by
        refine setIntegral_nonpos_of_ae ?_
        filter_upwards [hnonneg] with ω hω
        simp only [Y, Pi.zero_apply, neg_nonpos]
        exact hω (u : ℝ≥0)
      rw [hY0] at h
      linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℚ≥0, Function.Surjective e := exists_surjective_nat ℚ≥0
  let F : ℕ → Finset ℚ≥0 := fun n => (Finset.range (n + 1)).image e
  have hFmono : Monotone F := by
    intro n m hnm
    exact Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hnm))
  have hUnion (b : ℝ) (hb : 0 < b) :
      b * P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} ≤ ∫ ω, X 0 ω ∂P := by
    let E : ℕ → Set Ω := fun n => {ω | ∃ q ∈ F n, b < X (q : ℝ≥0) ω}
    have hEmono : Monotone E := fun n m hnm ω ⟨q, hq, h⟩ => ⟨q, hFmono hnm hq, h⟩
    have hEunion : (⋃ n, E n) = {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨n, q, hq, h⟩
        exact ⟨q, h⟩
      · rintro ⟨q, hq⟩
        obtain ⟨n, rfl⟩ := he q
        exact ⟨n, e n,
          Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩, hq⟩
    rw [← hEunion]
    have hmonoU : Tendsto (fun n => P.real (E n)) atTop (𝓝 (P.real (⋃ n, E n))) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := P) hEmono
      have hfin : P (⋃ n, E n) ≠ ∞ := measure_ne_top P _
      have h2 := ENNReal.tendsto_toReal hfin
      simpa [measureReal_def, Function.comp_def] using h2.comp h1
    have hbound (n : ℕ) : P.real (E n) ≤ (∫ ω, X 0 ω ∂P) / b := by
      have h := hFinite b (F n)
      change b * P.real (E n) ≤ ∫ ω, X 0 ω ∂P at h
      exact (le_div_iff₀ hb).2 (by simpa [mul_comm] using h)
    have hle : P.real (⋃ n, E n) ≤ (∫ ω, X 0 ω ∂P) / b :=
      le_of_tendsto' hmonoU hbound
    exact (le_div_iff₀ hb).1 hle |> fun h => by simpa [mul_comm] using h
  let G : Set Ω := {ω | (IsRightContinuous fun t ↦ X t ω) ∧ ∀ t, 0 ≤ X t ω}
  have hG : P Gᶜ = 0 := by
    have h1 : P {ω | ¬ IsRightContinuous fun t ↦ X t ω} = 0 := ae_iff.mp hrc
    have h2 : P {ω | ¬ ∀ t, 0 ≤ X t ω} = 0 := ae_iff.mp hnonneg
    have hGsub : Gᶜ ⊆ {ω | ¬ IsRightContinuous fun t ↦ X t ω} ∪ {ω | ¬ ∀ t, 0 ≤ X t ω} := by
      intro ω hω
      by_cases h1 : IsRightContinuous fun t ↦ X t ω
      · right
        intro h2
        exact hω ⟨h1, h2⟩
      · left
        exact h1
    exact measure_mono_null hGsub (measure_union_null h1 h2)
  have hGreal : P.real Gᶜ = 0 := by simp [measureReal_def, hG]
  have hsub (b : ℝ) (hb : 0 < b) (hba : b < a) :
      {ω | ENNReal.ofReal a ≤ totalSup X ω} ⊆
        {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} ∪ Gᶜ := by
    intro ω hω
    by_cases hgood : ω ∈ G
    · left
      have htot : totalSup X ω = ⨆ q : ℚ≥0, ‖X (q : ℝ≥0) ω‖ₑ :=
        totalSup_eq_iSup_rat X ω hgood.1
      have hlt : ENNReal.ofReal b < ⨆ q : ℚ≥0, ‖X (q : ℝ≥0) ω‖ₑ := by
        rw [← htot]
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hba) hω
      obtain ⟨q, hq⟩ := lt_iSup_iff.mp hlt
      have hq' : ENNReal.ofReal b < ENNReal.ofReal (X (q : ℝ≥0) ω) := by
        rwa [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hgood.2 (q : ℝ≥0))] at hq
      exact ⟨q, (ENNReal.ofReal_lt_ofReal_iff'.mp hq').1⟩
    · exact Or.inr hgood
  have hbound_b (b : ℝ) (hb : 0 < b) (hba : b < a) :
      b * P.real {ω | ENNReal.ofReal a ≤ totalSup X ω} ≤ ∫ ω, X 0 ω ∂P := by
    have h1 : P.real {ω | ENNReal.ofReal a ≤ totalSup X ω} ≤
        P.real ({ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} ∪ Gᶜ) :=
      measureReal_mono (hsub b hb hba)
    have h2 : P.real ({ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} ∪ Gᶜ) ≤
        P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} + P.real Gᶜ :=
      measureReal_union_le _ _
    have h3 : P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} + P.real Gᶜ =
        P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} := by rw [hGreal, add_zero]
    have h4 : b * P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} ≤ ∫ ω, X 0 ω ∂P := hUnion b hb
    have h5 : b * P.real {ω | ENNReal.ofReal a ≤ totalSup X ω} ≤
        b * P.real {ω | ∃ q : ℚ≥0, b < X (q : ℝ≥0) ω} :=
      mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) hb.le
    exact h5.trans h4
  let s : ℕ → ℝ := fun n => a - a / ((n : ℝ) + 2)
  have hs_pos (n : ℕ) : 0 < s n := by
    have hlt : a / ((n : ℝ) + 2) < a := by
      rw [div_lt_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    simp only [s]
    linarith
  have hs_lt (n : ℕ) : s n < a := by
    have hpos : 0 < a / ((n : ℝ) + 2) := by positivity
    simp only [s]
    linarith
  have hlim_s : Tendsto s atTop (𝓝 a) := by
    have hdiv : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcomp)
    simpa [s] using tendsto_const_nhds.sub hdiv
  have htend : Tendsto (fun n : ℕ => s n * P.real {ω | ENNReal.ofReal a ≤ totalSup X ω})
      atTop (𝓝 (a * P.real {ω | ENNReal.ofReal a ≤ totalSup X ω})) :=
    hlim_s.mul tendsto_const_nhds
  exact le_of_tendsto' htend (fun n => hbound_b (s n) (hs_pos n) (hs_lt n))

/-! ### From an exponential supermartingale to a one-sided tail bound -/

omit [𝓕.IsRightContinuous] in
/-- If `exp (u M - f u² Q)` is a supermartingale starting at `1`, with `u, f ≥ 0` and `Q_t ≤ 1`
almost surely, then `P (∃ t, M_t > b) ≤ exp (-(u b - f u²))`. -/
private lemma measureReal_exists_gt_le_of_supermartingale_exp {M Q : ℝ≥0 → Ω → ℝ} {u f b : ℝ}
    (hX : Supermartingale (fun t ω ↦ Real.exp (u * M t ω - f * (u ^ 2 * Q t ω))) 𝓕 P)
    (hXrc : ∀ᵐ ω ∂P,
      IsRightContinuous fun t ↦ Real.exp (u * M t ω - f * (u ^ 2 * Q t ω)))
    (hX0 : ∀ᵐ ω ∂P, Real.exp (u * M 0 ω - f * (u ^ 2 * Q 0 ω)) = 1)
    (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hQ₁ : ∀ᵐ ω ∂P, terminalValue Q ω ≤ 1) :
    P.real {ω | ∃ t : ℝ≥0, b < M t ω} ≤ Real.exp (-(u * b - f * u ^ 2)) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (u * M t ω - f * (u ^ 2 * Q t ω))
  have hX' : Supermartingale X 𝓕 P := hX
  have hXpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω := Eventually.of_forall fun ω t => (Real.exp_pos _).le
  have ha_pos : 0 < Real.exp (u * b - f * u ^ 2) := Real.exp_pos _
  have hmax := mul_measureReal_totalSup_ge_le_integral_of_supermartingale hX' hXpos hXrc ha_pos
  have hX0int : ∫ ω, X 0 ω ∂P = 1 := by
    have h : X 0 =ᵐ[P] fun _ => (1 : ℝ) := hX0
    calc ∫ ω, X 0 ω ∂P = ∫ _ω, (1 : ℝ) ∂P := integral_congr_ae h
      _ = 1 := by simp [measureReal_def]
  have hQgood : ∀ᵐ ω ∂P, ∀ t, Q t ω ≤ 1 := by
    filter_upwards [hQ₁] with ω hω t
    have h1 : ENNReal.ofReal (Q t ω) ≤ 1 := by
      exact le_trans (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t) hω
    exact ENNReal.ofReal_le_one.mp h1
  let G : Set Ω := {ω | ∀ t, Q t ω ≤ 1}
  have hG : P Gᶜ = 0 := ae_iff.mp hQgood
  have hGreal : P.real Gᶜ = 0 := by simp [measureReal_def, hG]
  let E : Set Ω := {ω | ∃ t : ℝ≥0, b < M t ω}
  let B : Set Ω := {ω | ENNReal.ofReal (Real.exp (u * b - f * u ^ 2)) ≤ totalSup X ω}
  have hsub : E ⊆ B ∪ Gᶜ := by
    intro ω hE
    by_cases hg : ω ∈ G
    · left
      obtain ⟨t, ht⟩ := hE
      have hexp : u * b - f * u ^ 2 ≤ u * M t ω - f * (u ^ 2 * Q t ω) := by
        have h1 : u * b ≤ u * M t ω := mul_le_mul_of_nonneg_left ht.le hu
        have hQle : u ^ 2 * Q t ω ≤ u ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left (hg t) (sq_nonneg u)
        have h2 : f * (u ^ 2 * Q t ω) ≤ f * u ^ 2 := mul_le_mul_of_nonneg_left hQle hf
        linarith
      have hXt : Real.exp (u * b - f * u ^ 2) ≤ X t ω := Real.exp_le_exp.mpr hexp
      have hnorm : ‖X t ω‖ₑ = ENNReal.ofReal (X t ω) := by
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hle : ENNReal.ofReal (Real.exp (u * b - f * u ^ 2)) ≤ ‖X t ω‖ₑ := by
        rw [hnorm]
        exact ENNReal.ofReal_le_ofReal hXt
      exact hle.trans (le_iSup (fun s : ℝ≥0 => ‖X s ω‖ₑ) t)
    · exact Or.inr hg
  have hPbound : P.real E ≤ P.real B := by
    have h1 : P.real E ≤ P.real (B ∪ Gᶜ) := measureReal_mono hsub
    have h2 : P.real (B ∪ Gᶜ) ≤ P.real B + P.real Gᶜ := measureReal_union_le _ _
    have h3 : P.real B + P.real Gᶜ = P.real B := by rw [hGreal, add_zero]
    exact h1.trans (h2.trans h3.le)
  have hmax' : Real.exp (u * b - f * u ^ 2) * P.real B ≤ 1 := by
    have h := hmax
    change Real.exp (u * b - f * u ^ 2) * P.real B ≤ ∫ ω, X 0 ω ∂P at h
    rwa [hX0int] at h
  have hdiv : P.real B ≤ 1 / Real.exp (u * b - f * u ^ 2) :=
    (le_div_iff₀ ha_pos).2 (by simpa [mul_comm] using hmax')
  calc P.real {ω | ∃ t : ℝ≥0, b < M t ω} = P.real E := rfl
    _ ≤ P.real B := hPbound
    _ ≤ 1 / Real.exp (u * b - f * u ^ 2) := hdiv
    _ = Real.exp (-(u * b - f * u ^ 2)) := by rw [one_div, ← Real.exp_neg]

omit [IsProbabilityMeasure P] in
/-- Passing a tail bound from all `b < r` to `b = r`. -/
private lemma measureReal_le_mul_exp_of_forall_lt {A : Set Ω} {u f r C : ℝ} (hr : 0 < r)
    (h : ∀ b : ℝ, 0 < b → b < r → P.real A ≤ C * Real.exp (-(u * b - f * u ^ 2))) :
    P.real A ≤ C * Real.exp (-(u * r - f * u ^ 2)) := by
  let s : ℕ → ℝ := fun n => r - r / ((n : ℝ) + 2)
  have hs_pos (n : ℕ) : 0 < s n := by
    have hlt : r / ((n : ℝ) + 2) < r := by
      rw [div_lt_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    simp only [s]
    linarith
  have hs_lt (n : ℕ) : s n < r := by
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    simp only [s]
    linarith
  have hlim_s : Tendsto s atTop (𝓝 r) := by
    have hdiv : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcomp)
    simpa [s] using tendsto_const_nhds.sub hdiv
  have hcont : Tendsto (fun n : ℕ => C * Real.exp (-(u * s n - f * u ^ 2))) atTop
      (𝓝 (C * Real.exp (-(u * r - f * u ^ 2)))) := by
    have h1 : Tendsto (fun n : ℕ => u * s n - f * u ^ 2) atTop
        (𝓝 (u * r - f * u ^ 2)) :=
      (tendsto_const_nhds.mul hlim_s).sub tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => -(u * s n - f * u ^ 2)) atTop
        (𝓝 (-(u * r - f * u ^ 2))) := h1.neg
    have h3 := (Real.continuous_exp.tendsto _).comp h2
    exact tendsto_const_nhds.mul h3
  exact ge_of_tendsto' hcont (fun n => h (s n) (hs_pos n) (hs_lt n))

/-! ### Covariations of constant multiples -/

/-- The optional quadratic variation of a multiple is the square of the multiple times the original.
-/
private lemma isOptionalCovariation_const_mul (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P M M Q) (a : ℝ) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ a * M t ω) (fun t ω ↦ a * M t ω)
      (fun t ω ↦ a ^ 2 * Q t ω) := by
  have h1 : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * M t ω) M (fun t ω ↦ a * Q t ω) := by
    simpa using isOptionalCovariation_linear h𝓕 hQ hQ a 0
  have h2 : IsOptionalCovariation 𝓕 P M (fun t ω ↦ a * M t ω) (fun t ω ↦ a * Q t ω) :=
    isOptionalCovariation_comm.1 h1
  have h3 := isOptionalCovariation_linear h𝓕 h2 h2 a 0
  simpa [mul_assoc, sq] using h3

/-- The predictable quadratic variation of a multiple is the square of the multiple times the
original. -/
private lemma isPredictableCovariation_const_mul (h𝓕 : 𝓕.IsCompleteFor P)
    {M R : ℝ≥0 → Ω → ℝ} {a : ℝ} (hR : IsPredictableCovariation 𝓕 P M M R) :
    IsPredictableCovariation 𝓕 P (fun t ω ↦ a * M t ω) (fun t ω ↦ a * M t ω)
      (fun t ω ↦ a ^ 2 * R t ω) := by
  have h1 : IsPredictableCovariation 𝓕 P (fun t ω ↦ a * M t ω) M (fun t ω ↦ a * R t ω) := by
    simpa using isPredictableCovariation_linear h𝓕 hR hR a 0
  have h2 : IsPredictableCovariation 𝓕 P M (fun t ω ↦ a * M t ω) (fun t ω ↦ a * R t ω) :=
    isPredictableCovariation_comm.1 h1
  have h3 := isPredictableCovariation_linear h𝓕 h2 h2 a 0
  simpa [mul_assoc, sq] using h3

/-! ### One-sided tail bounds -/

/-- One-sided bound for the optional bracket. -/
private lemma optional_one_sided_measureReal_le (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) (hQ₁ : ∀ᵐ ω ∂P, terminalValue Q ω ≤ 1)
    {u b : ℝ} (hu : 0 ≤ u) (huc_lt_one : u * c < 1) :
    P.real {ω | ∃ t : ℝ≥0, b < M t ω} ≤
      Real.exp (-(u * b - optionalExponentCoeff (u * c) * u ^ 2)) := by
  have hc0 : 0 ≤ c := by
    obtain ⟨ω, hω⟩ := hc.exists
    have h0 := hω 0
    rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero] at h0
    exact h0
  let f : ℝ := optionalExponentCoeff (u * c)
  have hf : 0 ≤ f := by
    have h := (continuousOn_exponentCoeff_and_exp_le.2.2.1 (u * c) 0 huc_lt_one
      (by simpa using mul_nonneg hu hc0)).1
    have h' : (1 / 2 : ℝ) ≤ f := h
    linarith
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ u * M t ω
  let Q' : ℝ≥0 → Ω → ℝ := fun t ω ↦ u ^ 2 * Q t ω
  have hM' : IsLocalMartingale 𝓕 P M' := IsLocalMartingale.const_mul hM u
  have hcad' : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω :=
    hcad.mono fun ω hω ↦ hω.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ u * z)
  have hM₀' : ∀ᵐ ω ∂P, M' 0 ω = 0 := hM₀.mono fun ω h ↦ by simp [M', h]
  have hc' : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M' s ω) t| ≤ u * c := by
    filter_upwards [hcad, hc] with ω hωcad hωc t
    change |pathJump (fun s ↦ u * M s ω) t| ≤ u * c
    rw [pathJump_const_mul_of_isCadlag hωcad u t, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hωc t) hu
  have hQ' : IsOptionalCovariation 𝓕 P M' M' Q' := isOptionalCovariation_const_mul h𝓕 hQ u
  have hXsuper : Supermartingale (fun t ω ↦ Real.exp (u * M t ω - f * (u ^ 2 * Q t ω))) 𝓕 P := by
    simpa only [M', Q', f] using
      supermartingale_exp_sub_optionalCovariation h𝓕 hM' hM₀' hQ' hc' huc_lt_one
  have hMsm : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hQdata := (exists_isOptionalCovariation_and_unique h𝓕 hMsm hMsm).2.2 Q hQ
  have hQcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω := hQdata.2.1
  have hQzero : ∀ᵐ ω ∂P, Q 0 ω = 0 := hQdata.2.2.1
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      Real.exp (u * M t ω - f * (u ^ 2 * Q t ω)) := by
    filter_upwards [hcad, hQcad] with ω hMω hQω
    have h1 : IsRightContinuous fun t : ℝ≥0 ↦ u * M t ω :=
      hMω.isRightContinuous.fun_continuous_comp (continuous_const.mul continuous_id)
    have h2 : IsRightContinuous fun t : ℝ≥0 ↦ u ^ 2 * Q t ω :=
      hQω.isRightContinuous.fun_continuous_comp (continuous_const.mul continuous_id)
    have h3 : IsRightContinuous fun t : ℝ≥0 ↦ f * (u ^ 2 * Q t ω) :=
      h2.fun_continuous_comp (continuous_const.mul continuous_id)
    exact (h1.fun_sub h3).fun_continuous_comp Real.continuous_exp
  have hX0 : ∀ᵐ ω ∂P, Real.exp (u * M 0 ω - f * (u ^ 2 * Q 0 ω)) = 1 := by
    filter_upwards [hM₀, hQzero] with ω hM0 hQ0
    simp [hM0, hQ0]
  exact measureReal_exists_gt_le_of_supermartingale_exp hXsuper hXrc hX0 hu hf hQ₁

/-- One-sided bound for the predictable bracket. -/
private lemma predictable_one_sided_measureReal_le (h𝓕 : 𝓕.IsCompleteFor P)
    {M R : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ} (hc₀ : 0 < c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c)
    (hR : IsPredictableCovariation 𝓕 P M M R) (hR₁ : ∀ᵐ ω ∂P, terminalValue R ω ≤ 1)
    {u b : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∃ t : ℝ≥0, b < M t ω} ≤
      Real.exp (-(u * b - predictableExponentCoeff (u * c) * u ^ 2)) := by
  let f : ℝ := predictableExponentCoeff (u * c)
  have hf : 0 ≤ f := by
    have h := (continuousOn_exponentCoeff_and_exp_le.2.2.2 (u * c) 0
      (by simpa using mul_nonneg hu hc₀.le)).1
    have h' : (1 / 2 : ℝ) ≤ f := h
    linarith
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ u * M t ω
  let R' : ℝ≥0 → Ω → ℝ := fun t ω ↦ u ^ 2 * R t ω
  have hM' : IsLocalMartingale 𝓕 P M' := IsLocalMartingale.const_mul hM u
  have hcad' : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω :=
    hcad.mono fun ω hω ↦ hω.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ u * z)
  have hM₀' : ∀ᵐ ω ∂P, M' 0 ω = 0 := hM₀.mono fun ω h ↦ by simp [M', h]
  have hc' : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M' s ω) t| ≤ u * c := by
    filter_upwards [hcad, hc] with ω hωcad hωc t
    change |pathJump (fun s ↦ u * M s ω) t| ≤ u * c
    rw [pathJump_const_mul_of_isCadlag hωcad u t, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hωc t) hu
  have hR' : IsPredictableCovariation 𝓕 P M' M' R' :=
    isPredictableCovariation_const_mul h𝓕 hR
  have hXsuper : Supermartingale (fun t ω ↦ Real.exp (u * M t ω - f * (u ^ 2 * R t ω))) 𝓕 P := by
    simpa only [M', R', f] using
      (supermartingale_exp_sub_predictableCovariation h𝓕 hM' hcad' hM₀' hc').2 R' hR'
  have hRcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := hR.isCadlag_compensator
  have hRzero : ∀ᵐ ω ∂P, R 0 ω = 0 := hR.zero
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      Real.exp (u * M t ω - f * (u ^ 2 * R t ω)) := by
    filter_upwards [hcad, hRcad] with ω hMω hRω
    have h1 : IsRightContinuous fun t : ℝ≥0 ↦ u * M t ω :=
      hMω.isRightContinuous.fun_continuous_comp (continuous_const.mul continuous_id)
    have h2 : IsRightContinuous fun t : ℝ≥0 ↦ u ^ 2 * R t ω :=
      hRω.isRightContinuous.fun_continuous_comp (continuous_const.mul continuous_id)
    have h3 : IsRightContinuous fun t : ℝ≥0 ↦ f * (u ^ 2 * R t ω) :=
      h2.fun_continuous_comp (continuous_const.mul continuous_id)
    exact (h1.fun_sub h3).fun_continuous_comp Real.continuous_exp
  have hX0 : ∀ᵐ ω ∂P, Real.exp (u * M 0 ω - f * (u ^ 2 * R 0 ω)) = 1 := by
    filter_upwards [hM₀, hRzero] with ω hM0 hR0
    simp [hM0, hR0]
  exact measureReal_exists_gt_le_of_supermartingale_exp hXsuper hXrc hX0 hu hf hR₁

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Hypotheses for the negation of a regular local martingale with bounded jumps. -/
private lemma neg_hyps_of_abs_pathJump_le {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ -M t ω) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t ↦ -M t ω) ∧
      (∀ᵐ ω ∂P, (fun t ω ↦ -M t ω) 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ -M s ω) t| ≤ c) := by
  refine ⟨IsLocalMartingale.neg hM, ?_, ?_, ?_⟩
  · exact hcad.mono fun ω hω ↦ hω.continuous_comp continuous_neg
  · exact hM₀.mono fun ω h => by simp [h]
  · filter_upwards [hcad, hc] with ω hωcad hωc t
    have hj : pathJump (fun s : ℝ≥0 ↦ -M s ω) t = -pathJump (fun s ↦ M s ω) t := by
      simpa using pathJump_const_mul_of_isCadlag hωcad (-1) t
    rw [hj, abs_neg]
    exact hωc t

/-- [kallenberg2021], Theorem 20.17 (i) (Kallenberg and Sztencel): let `M` be a regular local
martingale with `M_0 = 0`, `|ΔM| ≤ c` and `[M]_∞ ≤ 1` almost surely. Then
`P (M* ≥ r) ≤ 2 exp (-r² / (2 (1 + r c)))` for `r ≥ 0`. Here `M* = sup_t |M_t|` and `Q = [M]`. The
book has an unspecified constant instead of `2`, and assumes `c ≤ 1`, which is not needed. -/
theorem measure_totalSup_ge_le_of_optionalCovariation_le_one (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hQ₁ : ∀ᵐ ω ∂P, terminalValue Q ω ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / (2 * (1 + r * c))))) := by
  by_cases hr0 : r = 0
  · subst r
    have hRHS : ENNReal.ofReal (2 * Real.exp (-((0 : ℝ) ^ 2 / (2 * (1 + 0 * c))))) = 2 := by norm_num
    rw [hRHS]
    calc P {ω | ENNReal.ofReal 0 ≤ totalSup M ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ 2 := by norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hc0 : 0 ≤ c := by
      obtain ⟨ω, hω⟩ := hc.exists
      have h0 := hω 0
      rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero] at h0
      exact h0
    have hden_pos : 0 < 1 + r * c := by nlinarith [mul_nonneg hr hc0]
    let u : ℝ := r / (1 + r * c)
    have hu_pos : 0 < u := div_pos hrpos hden_pos
    have hu_nonneg : 0 ≤ u := hu_pos.le
    have huc_nonneg : 0 ≤ u * c := mul_nonneg hu_nonneg hc0
    have huc_eq : u * c = (r * c) / (1 + r * c) := by
      simp only [u]
      field_simp [ne_of_gt hden_pos]
    have huc_lt_one : u * c < 1 := by
      rw [huc_eq, div_lt_one hden_pos]
      linarith
    have hone_sub : 1 - u * c = 1 / (1 + r * c) := by
      rw [huc_eq]
      field_simp [ne_of_gt hden_pos]
      ring
    let f : ℝ := optionalExponentCoeff (u * c)
    have hf_le : f ≤ 1 / (2 * (1 - u * c)) := by
      simpa only [f] using optionalExponentCoeff_le_one_div_two_one_sub huc_nonneg huc_lt_one
    obtain ⟨hMneg, hcadneg, hM₀neg, hcneg⟩ := neg_hyps_of_abs_pathJump_le hM hcad hM₀ hc
    have hQneg : IsOptionalCovariation 𝓕 P (fun t ω ↦ -M t ω) (fun t ω ↦ -M t ω) Q := by
      have h := isOptionalCovariation_const_mul h𝓕 hQ (-1)
      simpa using h
    have htail (b : ℝ) (hb : 0 < b) (hbr : b < r) :
        P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
          2 * Real.exp (-(u * b - f * u ^ 2)) := by
      have hpos := optional_one_sided_measureReal_le h𝓕 hM hcad hM₀ hc hQ hQ₁ hu_nonneg huc_lt_one
        (b := b)
      have hnegt := optional_one_sided_measureReal_le h𝓕 hMneg hcadneg hM₀neg hcneg hQneg hQ₁
        hu_nonneg huc_lt_one (b := b)
      have hsub : {ω | ENNReal.ofReal r ≤ totalSup M ω} ⊆
          {ω | ∃ t : ℝ≥0, b < M t ω} ∪ {ω | ∃ t : ℝ≥0, b < -M t ω} := by
        intro ω hω
        have hlt : ENNReal.ofReal b < totalSup M ω :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hbr) hω
        change ENNReal.ofReal b < ⨆ t, ‖M t ω‖ₑ at hlt
        obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
        have ht' : b < |M t ω| := by
          rw [Real.enorm_eq_ofReal_abs] at ht
          exact (ENNReal.ofReal_lt_ofReal_iff'.mp ht).1
        rcases lt_abs.mp ht' with h | h
        · exact Or.inl ⟨t, h⟩
        · exact Or.inr ⟨t, by linarith⟩
      have hsum : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
          P.real {ω | ∃ t : ℝ≥0, b < M t ω} + P.real {ω | ∃ t : ℝ≥0, b < -M t ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      calc P.real {ω | ENNReal.ofReal r ≤ totalSup M ω}
          ≤ P.real {ω | ∃ t : ℝ≥0, b < M t ω} + P.real {ω | ∃ t : ℝ≥0, b < -M t ω} := hsum
        _ ≤ Real.exp (-(u * b - f * u ^ 2)) + Real.exp (-(u * b - f * u ^ 2)) :=
            add_le_add hpos hnegt
        _ = 2 * Real.exp (-(u * b - f * u ^ 2)) := by ring
    have hreal_bound : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
        2 * Real.exp (-(u * r - f * u ^ 2)) :=
      measureReal_le_mul_exp_of_forall_lt hrpos htail
    have hexp_bound : -(u * r - f * u ^ 2) ≤ -(r ^ 2 / (2 * (1 + r * c))) := by
      have hf_ineq : f * u ^ 2 ≤ r ^ 2 / (2 * (1 + r * c)) := by
        have h1 := hf_le
        rw [hone_sub] at h1
        have h2 : 1 / (2 * (1 / (1 + r * c))) = (1 + r * c) / 2 := by
          field_simp [ne_of_gt hden_pos]
        rw [h2] at h1
        have hu_sq : u ^ 2 * (1 + r * c) = r ^ 2 / (1 + r * c) := by
          simp only [u]
          field_simp [ne_of_gt hden_pos]
        have h3 : u ^ 2 * f ≤ u ^ 2 * ((1 + r * c) / 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
        have h4 : u ^ 2 * ((1 + r * c) / 2) = r ^ 2 / (2 * (1 + r * c)) := by
          have h4a : u ^ 2 * ((1 + r * c) / 2) = (u ^ 2 * (1 + r * c)) / 2 := by ring
          rw [h4a, hu_sq]
          field_simp [ne_of_gt hden_pos]
        calc f * u ^ 2 = u ^ 2 * f := by ring
          _ ≤ u ^ 2 * ((1 + r * c) / 2) := h3
          _ = r ^ 2 / (2 * (1 + r * c)) := h4
      have hur : u * r = r ^ 2 / (1 + r * c) := by
        simp only [u]
        field_simp [ne_of_gt hden_pos]
      have hr2 : r ^ 2 / (2 * (1 + r * c)) ≤ u * r - f * u ^ 2 := by
        rw [hur]
        have hdiff : r ^ 2 / (1 + r * c) - r ^ 2 / (2 * (1 + r * c)) =
            r ^ 2 / (2 * (1 + r * c)) := by
          field_simp [ne_of_gt hden_pos]
          ring
        linarith
      linarith
    have hexp_le : 2 * Real.exp (-(u * r - f * u ^ 2)) ≤
        2 * Real.exp (-(r ^ 2 / (2 * (1 + r * c)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
    have hreal_final : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
        2 * Real.exp (-(r ^ 2 / (2 * (1 + r * c)))) :=
      hreal_bound.trans hexp_le
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hreal_final

/-- [kallenberg2021], Theorem 20.17 (ii), for `c > 0`: let `M` be a regular local martingale with
`M_0 = 0`, `|ΔM| ≤ c` and `⟨M⟩_∞ ≤ 1` almost surely. Then
`P (M* ≥ r) ≤ 2 exp (-r log (1 + r c) / (2 c))` for `r ≥ 0`. Here `R = ⟨M⟩`. The case `c = 0`, where
the bound is read as its limit `2 exp (-r² / 2)`, is `measure_totalSup_ge_le_of_pathJump_eq_zero`.
The condition `c ≤ 1` of the book is not needed. -/
theorem measure_totalSup_ge_le_of_predictableCovariation_le_one (h𝓕 : 𝓕.IsCompleteFor P) {M R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ} (hc₀ : 0 < c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hR : IsPredictableCovariation 𝓕 P M M R)
    (hR₁ : ∀ᵐ ω ∂P, terminalValue R ω ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r * Real.log (1 + r * c) / (2 * c)))) := by
  by_cases hr0 : r = 0
  · subst r
    have hRHS : ENNReal.ofReal (2 * Real.exp (-((0 : ℝ) * Real.log (1 + 0 * c) / (2 * c)))) = 2 := by
      norm_num
    rw [hRHS]
    calc P {ω | ENNReal.ofReal 0 ≤ totalSup M ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ 2 := by norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hpos_rc : 0 < r * c := mul_pos hrpos hc₀
    let u : ℝ := Real.log (1 + r * c) / c
    have hlog_pos : 0 < Real.log (1 + r * c) := by
      apply Real.log_pos
      linarith
    have hu_pos : 0 < u := div_pos hlog_pos hc₀
    have hu_nonneg : 0 ≤ u := hu_pos.le
    have huc_eq : u * c = Real.log (1 + r * c) := by
      simp only [u]
      field_simp [ne_of_gt hc₀]
    have huc_nonneg : 0 ≤ u * c := by rw [huc_eq]; exact hlog_pos.le
    let g : ℝ := predictableExponentCoeff (u * c)
    obtain ⟨hMneg, hcadneg, hM₀neg, hcneg⟩ := neg_hyps_of_abs_pathJump_le hM hcad hM₀ hc
    have hRneg : IsPredictableCovariation 𝓕 P (fun t ω ↦ -M t ω) (fun t ω ↦ -M t ω) R := by
      have h := isPredictableCovariation_const_mul (a := -1) h𝓕 hR
      simpa using h
    have htail (b : ℝ) (hb : 0 < b) (hbr : b < r) :
        P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
          2 * Real.exp (-(u * b - g * u ^ 2)) := by
      have hpos := predictable_one_sided_measureReal_le h𝓕 hM hcad hM₀ hc₀ hc hR hR₁ hu_nonneg (b := b)
      have hnegt := predictable_one_sided_measureReal_le h𝓕 hMneg hcadneg hM₀neg hc₀ hcneg hRneg hR₁
        hu_nonneg (b := b)
      have hsub : {ω | ENNReal.ofReal r ≤ totalSup M ω} ⊆
          {ω | ∃ t : ℝ≥0, b < M t ω} ∪ {ω | ∃ t : ℝ≥0, b < -M t ω} := by
        intro ω hω
        have hlt : ENNReal.ofReal b < totalSup M ω :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hbr) hω
        change ENNReal.ofReal b < ⨆ t, ‖M t ω‖ₑ at hlt
        obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
        have ht' : b < |M t ω| := by
          rw [Real.enorm_eq_ofReal_abs] at ht
          exact (ENNReal.ofReal_lt_ofReal_iff'.mp ht).1
        rcases lt_abs.mp ht' with h | h
        · exact Or.inl ⟨t, h⟩
        · exact Or.inr ⟨t, by linarith⟩
      have hsum : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
          P.real {ω | ∃ t : ℝ≥0, b < M t ω} + P.real {ω | ∃ t : ℝ≥0, b < -M t ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      calc P.real {ω | ENNReal.ofReal r ≤ totalSup M ω}
          ≤ P.real {ω | ∃ t : ℝ≥0, b < M t ω} + P.real {ω | ∃ t : ℝ≥0, b < -M t ω} := hsum
        _ ≤ Real.exp (-(u * b - g * u ^ 2)) + Real.exp (-(u * b - g * u ^ 2)) :=
            add_le_add hpos hnegt
        _ = 2 * Real.exp (-(u * b - g * u ^ 2)) := by ring
    have hreal_bound : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
        2 * Real.exp (-(u * r - g * u ^ 2)) :=
      measureReal_le_mul_exp_of_forall_lt hrpos htail
    have hexp_bound : -(u * r - g * u ^ 2) ≤ -(r * Real.log (1 + r * c) / (2 * c)) := by
      have hg_ineq : g * u ^ 2 ≤ u * r / 2 := by
        have h2 := two_mul_predictableExponentCoeff_le_exp_sub_one huc_nonneg
        have hexp_log : Real.exp (u * c) - 1 = r * c := by
          rw [huc_eq, Real.exp_log (by linarith)]
          ring
        rw [hexp_log] at h2
        have h2' : 2 * u * g ≤ r := by
          have h2c : (2 * u * g) * c ≤ r * c := by
            calc (2 * u * g) * c = 2 * (u * c) * g := by ring
              _ ≤ r * c := h2
          exact le_of_mul_le_mul_right h2c hc₀
        have hmul := mul_le_mul_of_nonneg_left h2' (show 0 ≤ u / 2 by positivity)
        nlinarith
      have hur : u * r = r * Real.log (1 + r * c) / c := by
        simp only [u]
        field_simp [ne_of_gt hc₀]
      have hhalf : u * r / 2 = r * Real.log (1 + r * c) / (2 * c) := by
        rw [hur]
        field_simp [ne_of_gt hc₀]
      linarith
    have hexp_le : 2 * Real.exp (-(u * r - g * u ^ 2)) ≤
        2 * Real.exp (-(r * Real.log (1 + r * c) / (2 * c))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
    have hreal_final : P.real {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤
        2 * Real.exp (-(r * Real.log (1 + r * c) / (2 * c))) :=
      hreal_bound.trans hexp_le
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hreal_final

/-- [kallenberg2021], Theorem 20.17 for `c = 0`, and the remark after it: if a regular local
martingale `M` with `M_0 = 0` has almost surely no jumps, then its paths are almost surely
continuous and `⟨M⟩ = [M]`. If `[M]_∞ ≤ 1` almost surely, then `P (M* ≥ r) ≤ 2 exp (-r² / 2)` for
`r ≥ 0`. Both bounds of the theorem have this limit as `c → 0`. -/
theorem measure_totalSup_ge_le_of_pathJump_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ M s ω) t = 0) :
    IsContinuousLocalMartingale 𝓕 P M ∧ (IsPredictableCovariation 𝓕 P M M Q ↔ IsOptionalCovariation 𝓕 P M M Q) ∧
      (IsOptionalCovariation 𝓕 P M M Q → (∀ᵐ ω ∂P, terminalValue Q ω ≤ 1) → ∀ r : ℝ, 0 ≤ r →
        P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / 2)))) := by
  have hcont : IsContinuousLocalMartingale 𝓕 P M := by
    refine ⟨hM, ?_⟩
    filter_upwards [hcad, hc] with ω hcadω hcω
    exact continuous_of_isCadlag_of_pathJump_eq_zero hcadω hcω
  have hcov_iff : ∀ V : ℝ≥0 → Ω → ℝ,
      IsPredictableCovariation 𝓕 P M M V ↔ IsOptionalCovariation 𝓕 P M M V := by
    intro V
    let hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
      { adapted := hcont.stronglyAdapted.adapted
        isContinuousLocalMartingale := hcont
        adapted_variation := adapted_const 𝓕 (0 : ℝ)
        continuous_variation := .of_forall fun _ => continuous_const
        zero_variation := .of_forall fun _ => rfl
        hasLocallyFiniteVariation := .of_forall fun _ => locallyBoundedVariationOn_zero
        indistinguishable := .of_forall fun ω t => by simp }
    have hsem : IsContinuousSemimartingale 𝓕 P M := ⟨M, 0, hdec⟩
    rw [isPredictableCovariation_iff_isCovariation h𝓕 hcont hcont V]
    exact ((isOptionalCovariation_iff_isSemimartingaleCovariation h𝓕 hsem hsem V).trans
      (isSemimartingaleCovariation_iff h𝓕 hdec hdec V)).symm
  refine ⟨hcont, hcov_iff Q, ?_⟩
  intro hQ hQ₁ r hr
  have hc0 : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ 0 := by
    filter_upwards [hc] with ω hω t
    rw [hω t, abs_zero]
  simpa using measure_totalSup_ge_le_of_optionalCovariation_le_one h𝓕 hM hcad hM₀ hc0 hQ hQ₁ hr

end Kallenberg.Internal.Semimartingales
