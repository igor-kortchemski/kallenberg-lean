/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.PredictableCovariationAlgebra
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-! # Monotonicity of ⟨M⟩ and the Cauchy-Schwarz inequality for the variation of ⟨M, N⟩

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Monotonicity of the predictable quadratic variation -/

/-- [kallenberg2021], Proposition 20.1 (ii): `⟨M⟩ = ⟨M, M⟩` is almost surely nondecreasing. -/
theorem ae_monotone_of_isPredictableCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hQ : IsPredictableCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  obtain ⟨-, Q₀, hQ₀, hiff⟩ :=
    isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  filter_upwards [(hiff Q).1 hQ] with ω hω
  intro s t hst
  change Q s ω ≤ Q t ω
  rw [hω s, hω t]
  exact hQ₀.isIncreasingProcess.mono ω hst

/-! ### Deterministic Cauchy-Schwarz inequalities for paths with positive-semidefinite increments -/

/-- From positivity of `a² ΔQ + 2 a b ΔC + b² ΔR` for rational `a, b`, one gets
`|ΔC| ≤ (e ΔQ + e⁻¹ ΔR) / 2` for every positive rational `e`. -/
private lemma abs_sub_le_of_psd_increments {Q R C : ℝ≥0 → ℝ} {e : ℚ} (he : 0 < e)
    (hpsd : ∀ a b : ℚ, ∀ s t : ℝ≥0, s ≤ t →
      0 ≤ (a : ℝ) ^ 2 * (Q t - Q s) + 2 * (a : ℝ) * (b : ℝ) * (C t - C s) +
        (b : ℝ) ^ 2 * (R t - R s))
    {s t : ℝ≥0} (hst : s ≤ t) :
    |C t - C s| ≤ ((e : ℝ) * (Q t - Q s) + ((e : ℝ)⁻¹) * (R t - R s)) / 2 := by
  have h1 := hpsd e 1 s t hst
  have h2 := hpsd e (-1) s t hst
  norm_num at h1 h2
  have hepos : 0 < (e : ℝ) := by exact_mod_cast he
  have h3 : 2 * (e : ℝ) * |C t - C s| ≤ (e : ℝ) ^ 2 * (Q t - Q s) + (R t - R s) := by
    rcases le_total 0 (C t - C s) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      linarith
    · rw [abs_of_nonpos hnonpos]
      linarith
  have h4 : |C t - C s| ≤ ((e : ℝ) ^ 2 * (Q t - Q s) + (R t - R s)) / (2 * (e : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h5 : ((e : ℝ) ^ 2 * (Q t - Q s) + (R t - R s)) / (2 * (e : ℝ)) =
      ((e : ℝ) * (Q t - Q s) + ((e : ℝ)⁻¹) * (R t - R s)) / 2 := by
    field_simp [hepos.ne']
  linarith [h4, h5.symm]

/-- If the increments of a path `C` satisfy the positive-semidefiniteness inequalities, then for
every positive rational `e`, the variation measure of `C` is bounded by `(e dQ + e⁻¹ dR) / 2`. -/
private lemma pathVariationMeasure_le_of_psd_increments {Q R C : ℝ≥0 → ℝ}
    (hQrc : IsRightContinuous Q) (hRrc : IsRightContinuous R) (hCrc : IsRightContinuous C)
    (hpsd : ∀ a b : ℚ, ∀ s t : ℝ≥0, s ≤ t →
      0 ≤ (a : ℝ) ^ 2 * (Q t - Q s) + 2 * (a : ℝ) * (b : ℝ) * (C t - C s) +
        (b : ℝ) ^ 2 * (R t - R s))
    {e : ℚ} (he : 0 < e) :
    pathVariationMeasure C ≤
      ENNReal.ofReal (1 / 2 : ℝ) •
        (ENNReal.ofReal (e : ℝ) • pathMeasure Q + ENNReal.ofReal ((e : ℝ)⁻¹) • pathMeasure R) := by
  have hepos : 0 < (e : ℝ) := by exact_mod_cast he
  have hQmono : Monotone Q := by
    intro s t hst
    have h := hpsd 1 0 s t hst
    norm_num at h
    linarith
  have hRmono : Monotone R := by
    intro s t hst
    have h := hpsd 0 1 s t hst
    norm_num at h
    linarith
  let g : ℝ≥0 → ℝ := fun t => ((e : ℝ) * Q t + ((e : ℝ)⁻¹) * R t) / 2
  have hle_abs : ∀ s t : ℝ≥0, s ≤ t → |C t - C s| ≤ g t - g s := by
    intro s t hst
    have h' : g t - g s =
        ((e : ℝ) * (Q t - Q s) + ((e : ℝ)⁻¹) * (R t - R s)) / 2 := by
      dsimp only [g]
      ring
    rw [h']
    exact abs_sub_le_of_psd_increments he hpsd hst
  have hgrc : IsRightContinuous g := by
    have hx : IsRightContinuous fun t : ℝ≥0 => (e : ℝ) * Q t :=
      hQrc.continuous_comp (continuous_const.mul continuous_id)
    have hy : IsRightContinuous fun t : ℝ≥0 => ((e : ℝ)⁻¹) * R t :=
      hRrc.continuous_comp (continuous_const.mul continuous_id)
    exact (hx.add hy).continuous_comp (g := fun y : ℝ => y / 2) (continuous_id.div_const 2)
  have hmeas := pathVariationMeasure_le_of_abs_sub_le hCrc hgrc hle_abs
  have hsum_mono : Monotone (fun t : ℝ≥0 => (e : ℝ) * Q t + ((e : ℝ)⁻¹) * R t) :=
    fun s t hst => add_le_add (mul_le_mul_of_nonneg_left (hQmono hst) hepos.le)
      (mul_le_mul_of_nonneg_left (hRmono hst) (inv_nonneg.2 hepos.le))
  have hsum_rc : IsRightContinuous (fun t : ℝ≥0 => (e : ℝ) * Q t + ((e : ℝ)⁻¹) * R t) := by
    have hx : IsRightContinuous fun t : ℝ≥0 => (e : ℝ) * Q t :=
      hQrc.continuous_comp (continuous_const.mul continuous_id)
    have hy : IsRightContinuous fun t : ℝ≥0 => ((e : ℝ)⁻¹) * R t :=
      hRrc.continuous_comp (continuous_const.mul continuous_id)
    exact hx.add hy
  have hx_mono : Monotone (fun t : ℝ≥0 => (e : ℝ) * Q t) :=
    fun s t hst => mul_le_mul_of_nonneg_left (hQmono hst) hepos.le
  have hx_rc : IsRightContinuous (fun t : ℝ≥0 => (e : ℝ) * Q t) :=
    hQrc.continuous_comp (continuous_const.mul continuous_id)
  have hy_mono : Monotone (fun t : ℝ≥0 => ((e : ℝ)⁻¹) * R t) :=
    fun s t hst => mul_le_mul_of_nonneg_left (hRmono hst) (inv_nonneg.2 hepos.le)
  have hy_rc : IsRightContinuous (fun t : ℝ≥0 => ((e : ℝ)⁻¹) * R t) :=
    hRrc.continuous_comp (continuous_const.mul continuous_id)
  have hlin : pathMeasure (fun t : ℝ≥0 => (e : ℝ) * Q t + ((e : ℝ)⁻¹) * R t) =
      ENNReal.ofReal (e : ℝ) • pathMeasure Q + ENNReal.ofReal ((e : ℝ)⁻¹) • pathMeasure R := by
    rw [pathMeasure_add hx_mono hx_rc hy_mono hy_rc,
      pathMeasure_const_mul hQmono hQrc hepos.le,
      pathMeasure_const_mul hRmono hRrc (inv_nonneg.2 hepos.le)]
  have hg_eq_fun : g = fun t : ℝ≥0 => (1 / 2 : ℝ) * ((e : ℝ) * Q t + ((e : ℝ)⁻¹) * R t) := by
    funext t
    dsimp only [g]
    ring
  have hg_eq : pathMeasure g =
      ENNReal.ofReal (1 / 2 : ℝ) •
        (ENNReal.ofReal (e : ℝ) • pathMeasure Q + ENNReal.ofReal ((e : ℝ)⁻¹) • pathMeasure R) := by
    rw [hg_eq_fun, pathMeasure_const_mul hsum_mono hsum_rc (by norm_num : (0 : ℝ) ≤ 1 / 2), hlin]
  rw [← hg_eq]
  exact hmeas

/-- A nonnegative extended real `a` bounded by `(e⁻¹ b) / 2` for all positive rational `e`, with `b`
finite, is `0`. -/
private lemma eq_zero_of_le_half_inv_mul {a b : ℝ≥0∞} (ha : a < ∞) (hb : b < ∞)
    (h : ∀ e : ℚ, 0 < e → a ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((e : ℝ)⁻¹) * b)) :
    a = 0 := by
  have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
  have hrhs_ne_top (e : ℚ) :
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((e : ℝ)⁻¹) * b) ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne)
  have ha0 : a.toReal = 0 := by
    refine le_antisymm ?_ (by positivity)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hb0 : b = 0
    · have h1 := h 1 (by norm_num)
      have h2 : a ≤ 0 := by simpa [hb0] using h1
      have : a.toReal ≤ 0 := ENNReal.toReal_mono ENNReal.zero_ne_top h2
      exact this.trans (by positivity)
    · have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb.ne
      obtain ⟨q, hq⟩ := exists_nat_gt (b.toReal / (2 * (ε : ℝ)))
      have hqpos : 0 < (q : ℝ) := by
        have : 0 < b.toReal / (2 * (ε : ℝ)) := div_pos hbpos (by positivity)
        exact this.trans hq
      let e : ℚ := ((q + 1 : ℕ) : ℚ)
      have he : 0 < e := by
        dsimp only [e]
        positivity
      have hepos : 0 < (e : ℝ) := by exact_mod_cast he
      have h1 := h e he
      have h1_toReal : a.toReal ≤
          (ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((e : ℝ)⁻¹) * b)).toReal :=
        ENNReal.toReal_mono (hrhs_ne_top e) h1
      have hrhs_toReal :
          (ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((e : ℝ)⁻¹) * b)).toReal =
            (1 / 2 : ℝ) * ((e : ℝ)⁻¹ * b.toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.toReal_ofReal (by positivity), hb_eq, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      have he_ge : (q : ℝ) < (e : ℝ) := by
        dsimp only [e]
        push_cast
        linarith
      have h_inv_le : (e : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hqpos he_ge.le
      have h_b_lt : b.toReal < (q : ℝ) * (2 * (ε : ℝ)) := by
        have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))).1 hq
        linarith
      have h_real_bound : (1 / 2 : ℝ) * ((e : ℝ)⁻¹ * b.toReal) < (ε : ℝ) := by
        calc
          (1 / 2 : ℝ) * ((e : ℝ)⁻¹ * b.toReal) ≤ (1 / 2 : ℝ) * ((q : ℝ)⁻¹ * b.toReal) := by
            gcongr
          _ < (1 / 2 : ℝ) * ((q : ℝ)⁻¹ * ((q : ℝ) * (2 * (ε : ℝ)))) := by
            gcongr
          _ = (ε : ℝ) := by
            field_simp [hqpos.ne']
      linarith
  have ha0' := (ENNReal.toReal_eq_zero_iff a).1 ha0
  exact ha0'.resolve_right ha.ne

/-- A nonnegative extended real `a` bounded by `(e b) / 2` for all positive rational `e`, with `b`
finite, is `0`. -/
private lemma eq_zero_of_le_half_mul {a b : ℝ≥0∞} (ha : a < ∞) (hb : b < ∞)
    (h : ∀ e : ℚ, 0 < e → a ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (e : ℝ) * b)) :
    a = 0 := by
  have h' : ∀ e : ℚ, 0 < e → a ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal ((e : ℝ)⁻¹) * b) := by
    intro e he
    have hinv : 0 < e⁻¹ := inv_pos.2 he
    have h1 := h e⁻¹ hinv
    have heq : (e⁻¹ : ℚ)⁻¹ = e := inv_inv e
    simpa [heq] using h1
  exact eq_zero_of_le_half_inv_mul ha hb h'

/-- If the increments of `C` satisfy the positive-semidefiniteness inequalities, then its variation
measure is absolutely continuous with respect to the measures of `Q` and of `R`. -/
private lemma pathVariationMeasure_absolutelyContinuous_of_psd {Q R C : ℝ≥0 → ℝ}
    (hQrc : IsRightContinuous Q) (hRrc : IsRightContinuous R) (hCrc : IsRightContinuous C)
    (hpsd : ∀ a b : ℚ, ∀ s t : ℝ≥0, s ≤ t →
      0 ≤ (a : ℝ) ^ 2 * (Q t - Q s) + 2 * (a : ℝ) * (b : ℝ) * (C t - C s) +
        (b : ℝ) ^ 2 * (R t - R s)) :
    pathVariationMeasure C ≪ pathMeasure Q ∧ pathVariationMeasure C ≪ pathMeasure R := by
  let ρ := pathVariationMeasure C
  let μ := pathMeasure Q
  let ν := pathMeasure R
  let lam := μ + ν
  have hle : ∀ e : ℚ, 0 < e →
      ρ ≤ ENNReal.ofReal (1 / 2 : ℝ) • (ENNReal.ofReal (e : ℝ) • μ + ENNReal.ofReal ((e : ℝ)⁻¹) • ν) :=
    fun e he => pathVariationMeasure_le_of_psd_increments hQrc hRrc hCrc hpsd he
  have hμ_le_lam : μ ≤ lam := Measure.le_add_right le_rfl
  have hν_le_lam : ν ≤ lam := Measure.le_add_left le_rfl
  have hρ_le_lam : ρ ≤ lam := by
    have h1 := hle 1 (by norm_num)
    refine h1.trans ?_
    intro s
    simp only [lam, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    norm_num
    calc ENNReal.ofReal (1 / 2 : ℝ) * (μ s + ν s) ≤ 1 * (μ s + ν s) := by
          gcongr
          exact (ENNReal.ofReal_le_one).2 (by norm_num)
      _ = μ s + ν s := one_mul _
  have hρμ : ρ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s _ hμs
    have hcover : s = ⋃ n : ℕ, s ∩ spanningSets lam n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hpiece : ∀ n : ℕ, ρ (s ∩ spanningSets lam n) = 0 := by
      intro n
      let t := s ∩ spanningSets lam n
      have hμt : μ t = 0 := measure_mono_null Set.inter_subset_left hμs
      have hνt : ν t < ∞ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right)
          (lt_of_le_of_lt (hν_le_lam (spanningSets lam n)) (measure_spanningSets_lt_top lam n))
      have hρt : ρ t < ∞ :=
        lt_of_le_of_lt (hρ_le_lam t)
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top lam n))
      have hρt_eq : ρ t = 0 := by
        refine eq_zero_of_le_half_inv_mul hρt hνt fun e he => ?_
        have h1 := hle e he
        have h2 := h1 t
        simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
          hμt, mul_zero, zero_add] at h2
        exact h2
      exact hρt_eq
    refine le_antisymm ?_ bot_le
    calc
      ρ s = ρ (⋃ n : ℕ, s ∩ spanningSets lam n) := by rw [← hcover]
      _ ≤ ∑' n : ℕ, ρ (s ∩ spanningSets lam n) := measure_iUnion_le _
      _ = 0 := by simp [hpiece]
  have hρν : ρ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s _ hνs
    have hcover : s = ⋃ n : ℕ, s ∩ spanningSets lam n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hpiece : ∀ n : ℕ, ρ (s ∩ spanningSets lam n) = 0 := by
      intro n
      let t := s ∩ spanningSets lam n
      have hνt : ν t = 0 := measure_mono_null Set.inter_subset_left hνs
      have hμt : μ t < ∞ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right)
          (lt_of_le_of_lt (hμ_le_lam (spanningSets lam n)) (measure_spanningSets_lt_top lam n))
      have hρt : ρ t < ∞ :=
        lt_of_le_of_lt (hρ_le_lam t)
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top lam n))
      have hρt_eq : ρ t = 0 := by
        refine eq_zero_of_le_half_mul hρt hμt fun e he => ?_
        have h1 := hle e he
        have h2 := h1 t
        simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
          hνt, mul_zero, add_zero] at h2
        exact h2
      exact hρt_eq
    refine le_antisymm ?_ bot_le
    calc
      ρ s = ρ (⋃ n : ℕ, s ∩ spanningSets lam n) := by rw [← hcover]
      _ ≤ ∑' n : ℕ, ρ (s ∩ spanningSets lam n) := measure_iUnion_le _
      _ = 0 := by simp [hpiece]
  exact ⟨hρμ, hρν⟩

/-- Pointwise real optimization: if `W ≤ (e A + e⁻¹ B) / 2` for all positive rationals `e`, then
`W ≤ √(A B)`. -/
private lemma real_le_sqrt_mul_of_forall_rat {A B W : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ e : ℚ, 0 < e → W ≤ ((e : ℝ) * A + ((e : ℝ)⁻¹) * B) / 2) :
    W ≤ Real.sqrt (A * B) := by
  by_contra hnot
  push Not at hnot
  let e0 : ℝ := Real.sqrt (B / A)
  have he0pos : 0 < e0 := Real.sqrt_pos.2 (div_pos hB hA)
  have he0_sq : e0 ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have h_e0A : e0 * A = Real.sqrt (A * B) := by
    rw [show e0 * A = Real.sqrt (B / A) * Real.sqrt (A ^ 2) by
      rw [Real.sqrt_sq hA.le]]
    rw [← Real.sqrt_mul (div_nonneg hB.le hA.le) (A ^ 2)]
    congr 1
    field_simp [hA.ne']
  have h_inv : e0⁻¹ * B = e0 * A := by
    have hBeq : B = e0 ^ 2 * A := by
      rw [he0_sq]
      field_simp [hA.ne']
    calc
      e0⁻¹ * B = e0⁻¹ * (e0 ^ 2 * A) := by rw [hBeq]
      _ = e0 * A := by field_simp [he0pos.ne']
  have hF0 : (e0 * A + e0⁻¹ * B) / 2 = Real.sqrt (A * B) := by
    rw [h_inv, h_e0A]
    ring
  have hlt0 : (e0 * A + e0⁻¹ * B) / 2 < W := by
    rw [hF0]
    exact hnot
  have hcont : ContinuousAt (fun e : ℝ => (e * A + e⁻¹ * B) / 2) e0 := by
    have hinv : ContinuousAt (fun e : ℝ => e⁻¹) e0 := continuousAt_inv₀ he0pos.ne'
    fun_prop
  have hev : ∀ᶠ e in 𝓝 e0, (e * A + e⁻¹ * B) / 2 < W :=
    hcont.eventually (Iio_mem_nhds hlt0)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  let δ' : ℝ := min δ (e0 / 2)
  have hδ'pos : 0 < δ' := lt_min hδpos (half_pos he0pos)
  obtain ⟨q, hq_mem⟩ := exists_rat_btwn (show e0 - δ' < e0 by linarith)
  have hq_pos : 0 < q := by
    have hq_gt0 : (0 : ℝ) < (q : ℝ) := by
      have h1 : e0 - δ' ≥ e0 / 2 := by
        dsimp only [δ']
        have := min_le_right δ (e0 / 2)
        linarith
      linarith [hq_mem.1]
    exact_mod_cast hq_gt0
  have hq_dist : dist (q : ℝ) e0 < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq_mem.2.le)]
    have h1 : δ' ≤ δ := min_le_left δ (e0 / 2)
    linarith [hq_mem.1]
  have hq_lt : ((q : ℝ) * A + ((q : ℝ)⁻¹) * B) / 2 < W := hδ hq_dist
  have hq_le : W ≤ ((q : ℝ) * A + ((q : ℝ)⁻¹) * B) / 2 := by
    simpa using h q hq_pos
  linarith

/-- Pointwise extended-real optimization: if `w ≤ (e u + e⁻¹ v) / 2` for all positive rationals `e`,
and `w` vanishes where `u` or `v` vanishes, then `w ≤ √(u v)`. -/
private lemma ennreal_le_sqrt_mul_of_forall_rat {u v w : ℝ≥0∞}
    (hu0 : u = 0 → w = 0) (hv0 : v = 0 → w = 0)
    (h : ∀ e : ℚ, 0 < e →
      w ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (e : ℝ) * u + ENNReal.ofReal ((e : ℝ)⁻¹) * v)) :
    w ≤ (u * v) ^ (1 / 2 : ℝ) := by
  by_cases hu : u = 0
  · rw [hu0 hu, hu, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  by_cases hv : v = 0
  · rw [hv0 hv, hv, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  by_cases hutop : u = ⊤
  · have hprod : u * v = ⊤ := by
      rw [hutop]
      exact ENNReal.top_mul hv
    rw [hprod, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_top
  by_cases hvt : v = ⊤
  · have hprod : u * v = ⊤ := by
      rw [hvt]
      exact ENNReal.mul_top hu
    rw [hprod, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_top
  have hw_fin : w ≠ ⊤ := by
    have h1 := h 1 (by norm_num)
    have hfin : ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (((1 : ℚ) : ℝ)) * u + ENNReal.ofReal ((((1 : ℚ) : ℝ))⁻¹) * v) ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hutop,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt⟩)
    exact ne_top_of_le_ne_top hfin h1
  let A : ℝ := u.toReal
  let B : ℝ := v.toReal
  let W : ℝ := w.toReal
  have hA : 0 < A := ENNReal.toReal_pos hu hutop
  have hB : 0 < B := ENNReal.toReal_pos hv hvt
  have hu_eq : u = ENNReal.ofReal A := (ENNReal.ofReal_toReal hutop).symm
  have hv_eq : v = ENNReal.ofReal B := (ENNReal.ofReal_toReal hvt).symm
  have hw_eq : w = ENNReal.ofReal W := (ENNReal.ofReal_toReal hw_fin).symm
  have hreal : ∀ e : ℚ, 0 < e → W ≤ ((e : ℝ) * A + ((e : ℝ)⁻¹) * B) / 2 := by
    intro e he
    have hepos : 0 < (e : ℝ) := by exact_mod_cast he
    have h1 := h e he
    have hrhs : ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (e : ℝ) * u + ENNReal.ofReal ((e : ℝ)⁻¹) * v) =
          ENNReal.ofReal (((e : ℝ) * A + ((e : ℝ)⁻¹) * B) / 2) := by
      rw [hu_eq, hv_eq, ← ENNReal.ofReal_mul hepos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hepos.le),
        ← ENNReal.ofReal_add (mul_nonneg hepos.le hA.le)
          (mul_nonneg (inv_nonneg.2 hepos.le) hB.le),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      ring
    have h2 : ENNReal.ofReal W ≤
        ENNReal.ofReal (((e : ℝ) * A + ((e : ℝ)⁻¹) * B) / 2) := by
      rw [← hw_eq, ← hrhs]
      exact h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hW_sqrt : W ≤ Real.sqrt (A * B) := real_le_sqrt_mul_of_forall_rat hA hB hreal
  calc
    w = ENNReal.ofReal W := hw_eq
    _ ≤ ENNReal.ofReal (Real.sqrt (A * B)) := ENNReal.ofReal_le_ofReal hW_sqrt
    _ = (u * v) ^ (1 / 2 : ℝ) := by
      rw [hu_eq, hv_eq, ← ENNReal.ofReal_mul hA.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA.le hB.le) (by norm_num),
        ← Real.sqrt_eq_rpow]

/-- Measures bounded by `(e μ + e⁻¹ ν) / 2` for all positive rationals `e`, and absolutely
continuous with respect to `μ` and `ν`, satisfy the weighted Cauchy–Schwarz inequality for every
measurable integrands and measurable set. -/
private lemma lintegral_enorm_mul_le_of_measure_le {μ ν ρ : Measure ℝ≥0}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hle : ∀ e : ℚ, 0 < e →
      ρ ≤ ENNReal.ofReal (1 / 2 : ℝ) •
        (ENNReal.ofReal (e : ℝ) • μ + ENNReal.ofReal ((e : ℝ)⁻¹) • ν))
    (hρμ : ρ ≪ μ) (hρν : ρ ≪ ν)
    {A : Set ℝ≥0} (hA : MeasurableSet A) {f g : ℝ≥0 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ s in A, ‖f s * g s‖ₑ ∂ρ ≤
      ((∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ) * (∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂ν)) ^ (1 / 2 : ℝ) := by
  let lam := μ + ν
  have hμ_le_lam : μ ≤ lam := Measure.le_add_right le_rfl
  have hν_le_lam : ν ≤ lam := Measure.le_add_left le_rfl
  have hμ_lam : μ ≪ lam := Measure.absolutelyContinuous_of_le hμ_le_lam
  have hν_lam : ν ≪ lam := Measure.absolutelyContinuous_of_le hν_le_lam
  have hρ_le_lam : ρ ≤ lam := by
    have h1 := hle 1 (by norm_num)
    refine h1.trans ?_
    intro s
    simp only [lam, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    norm_num
    calc ENNReal.ofReal (1 / 2 : ℝ) * (μ s + ν s) ≤ 1 * (μ s + ν s) := by
          gcongr
          exact (ENNReal.ofReal_le_one).2 (by norm_num)
      _ = μ s + ν s := one_mul _
  have hρ_lam : ρ ≪ lam := Measure.absolutelyContinuous_of_le hρ_le_lam
  let u := μ.rnDeriv lam
  let v := ν.rnDeriv lam
  let w := ρ.rnDeriv lam
  have hu : lam.withDensity u = μ := Measure.withDensity_rnDeriv_eq μ lam hμ_lam
  have hv : lam.withDensity v = ν := Measure.withDensity_rnDeriv_eq ν lam hν_lam
  have hw : lam.withDensity w = ρ := Measure.withDensity_rnDeriv_eq ρ lam hρ_lam
  have hu_meas : Measurable u := Measure.measurable_rnDeriv μ lam
  have hv_meas : Measurable v := Measure.measurable_rnDeriv ν lam
  have hw_meas : Measurable w := Measure.measurable_rnDeriv ρ lam
  have hw_bound (e : ℚ) (he : 0 < e) :
      ∀ᵐ x ∂lam, w x ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (e : ℝ) * u x + ENNReal.ofReal ((e : ℝ)⁻¹) * v x) := by
    let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
    let a : ℝ≥0∞ := ENNReal.ofReal (e : ℝ)
    let b : ℝ≥0∞ := ENNReal.ofReal ((e : ℝ)⁻¹)
    have hmeas_au : Measurable (a • u) := hu_meas.const_smul a
    have hmeas_bv : Measurable (b • v) := hv_meas.const_smul b
    have h_rhs : c • (a • μ + b • ν) = lam.withDensity (c • (a • u + b • v)) := by
      calc
        c • (a • μ + b • ν)
            = c • (a • lam.withDensity u + b • lam.withDensity v) := by rw [hu, hv]
        _ = c • (lam.withDensity (a • u) + lam.withDensity (b • v)) := by
              rw [← withDensity_smul a hu_meas, ← withDensity_smul b hv_meas]
        _ = c • lam.withDensity (a • u + b • v) := by
              rw [← withDensity_add_left hmeas_au (b • v)]
        _ = lam.withDensity (c • (a • u + b • v)) := by
              rw [← withDensity_smul c (hmeas_au.add hmeas_bv)]
    have hle_density : lam.withDensity w ≤ lam.withDensity (c • (a • u + b • v)) := by
      rw [hw]
      exact (hle e he).trans_eq h_rhs
    have hg_meas : Measurable (c • (a • u + b • v)) :=
      (hmeas_au.add hmeas_bv).const_smul c
    have hae : w ≤ᵐ[lam] c • (a • u + b • v) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hw_meas fun s hs _ => ?_
      rw [← withDensity_apply w hs, ← withDensity_apply (c • (a • u + b • v)) hs]
      exact hle_density s
    filter_upwards [hae] with x hx
    simpa [c, a, b, Pi.smul_apply, smul_eq_mul, Pi.add_apply] using hx
  have hw_all : ∀ᵐ x ∂lam, ∀ e : ℚ, 0 < e →
      w x ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (e : ℝ) * u x + ENNReal.ofReal ((e : ℝ)⁻¹) * v x) := by
    have hcount : ∀ e : ℚ, ∀ᵐ x ∂lam, (0 < e →
        w x ≤ ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal (e : ℝ) * u x + ENNReal.ofReal ((e : ℝ)⁻¹) * v x)) := by
      intro e
      by_cases he : 0 < e
      · filter_upwards [hw_bound e he] with x hx
        exact fun _ => hx
      · exact ae_of_all _ fun _ h => absurd h he
    exact ae_all_iff.2 hcount
  have hw_u0 : ∀ᵐ x ∂lam, u x = 0 → w x = 0 := by
    have hμ_u0 : μ {x | u x = 0} = 0 := by
      rw [← hu, withDensity_apply_eq_zero hu_meas]
      rw [show {x : ℝ≥0 | u x ≠ 0} ∩ {x : ℝ≥0 | u x = 0} = ∅ by
        ext x
        simp]
      simp
    have hρ_u0 : ρ {x | u x = 0} = 0 := hρμ hμ_u0
    have hmeas_u0 : MeasurableSet {x : ℝ≥0 | u x = 0} := hu_meas (measurableSet_singleton 0)
    have h_int : ∫⁻ x in {x | u x = 0}, w x ∂lam = 0 := by
      rw [← withDensity_apply w hmeas_u0, hw, hρ_u0]
    have h0 : w =ᵐ[lam.restrict {x | u x = 0}] 0 :=
      (lintegral_eq_zero_iff' hw_meas.aemeasurable).1 h_int
    exact (ae_restrict_iff' hmeas_u0).1 h0
  have hw_v0 : ∀ᵐ x ∂lam, v x = 0 → w x = 0 := by
    have hν_v0 : ν {x | v x = 0} = 0 := by
      rw [← hv, withDensity_apply_eq_zero hv_meas]
      rw [show {x : ℝ≥0 | v x ≠ 0} ∩ {x : ℝ≥0 | v x = 0} = ∅ by
        ext x
        simp]
      simp
    have hρ_v0 : ρ {x | v x = 0} = 0 := hρν hν_v0
    have hmeas_v0 : MeasurableSet {x : ℝ≥0 | v x = 0} := hv_meas (measurableSet_singleton 0)
    have h_int : ∫⁻ x in {x | v x = 0}, w x ∂lam = 0 := by
      rw [← withDensity_apply w hmeas_v0, hw, hρ_v0]
    have h0 : w =ᵐ[lam.restrict {x | v x = 0}] 0 :=
      (lintegral_eq_zero_iff' hw_meas.aemeasurable).1 h_int
    exact (ae_restrict_iff' hmeas_v0).1 h0
  have hpoint : w ≤ᵐ[lam] fun x => (u x * v x) ^ (1 / 2 : ℝ) := by
    filter_upwards [hw_all, hw_u0, hw_v0] with x hx hux hvx
    exact ennreal_le_sqrt_mul_of_forall_rat hux hvx hx
  have hpoint' : w ≤ᵐ[lam] fun x => u x ^ (1 / 2 : ℝ) * v x ^ (1 / 2 : ℝ) := by
    filter_upwards [hpoint] with x hx
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  have hρ_int (h : ℝ≥0 → ℝ≥0∞) (hh : Measurable h) :
      ∫⁻ s in A, h s ∂ρ = ∫⁻ s in A, w s * h s ∂lam := by
    rw [← hw]
    exact setLIntegral_withDensity_eq_setLIntegral_mul lam hw_meas hh hA
  have h_meas_fg : Measurable fun s : ℝ≥0 => ‖f s * g s‖ₑ := (hf.mul hg).enorm
  have hdom : ∫⁻ s in A, ‖f s * g s‖ₑ ∂ρ ≤
      ∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) * (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ∂lam := by
    rw [hρ_int _ h_meas_fg]
    calc
      ∫⁻ s in A, w s * ‖f s * g s‖ₑ ∂lam
          ≤ ∫⁻ s in A, (u s ^ (1 / 2 : ℝ) * v s ^ (1 / 2 : ℝ)) * ‖f s * g s‖ₑ ∂lam := by
            refine setLIntegral_mono_ae' hA ?_
            filter_upwards [hpoint'] with x hx _
            exact mul_le_mul_left hx (‖f x * g x‖ₑ)
      _ = ∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) * (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ∂lam := by
            apply lintegral_congr
            intro x
            rw [enorm_mul]
            ring
  have hF_meas : AEMeasurable (fun x : ℝ≥0 => ‖f x‖ₑ * u x ^ (1 / 2 : ℝ)) (lam.restrict A) :=
    (hf.enorm.mul (ENNReal.continuous_rpow_const.measurable.comp hu_meas)).aemeasurable.restrict
  have hG_meas : AEMeasurable (fun x : ℝ≥0 => ‖g x‖ₑ * v x ^ (1 / 2 : ℝ)) (lam.restrict A) :=
    (hg.enorm.mul (ENNReal.continuous_rpow_const.measurable.comp hv_meas)).aemeasurable.restrict
  have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (lam.restrict A) hpq hF_meas hG_meas
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    intro a
    simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) a
  have hF_sq : ∀ x : ℝ≥0, (‖f x‖ₑ * u x ^ (1 / 2 : ℝ)) ^ 2 = ‖f x‖ₑ ^ 2 * u x := by
    intro x
    rw [mul_pow, hsq]
  have hG_sq : ∀ x : ℝ≥0, (‖g x‖ₑ * v x ^ (1 / 2 : ℝ)) ^ 2 = ‖g x‖ₑ ^ 2 * v x := by
    intro x
    rw [mul_pow, hsq]
  have hintF : ∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) ^ 2 ∂lam =
      ∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ := by
    calc
      ∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) ^ 2 ∂lam
          = ∫⁻ s in A, ‖f s‖ₑ ^ 2 * u s ∂lam := by
            apply lintegral_congr
            intro x
            exact hF_sq x
      _ = ∫⁻ s in A, u s * ‖f s‖ₑ ^ 2 ∂lam := by
            apply lintegral_congr
            intro x
            rw [mul_comm]
      _ = ∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂(lam.withDensity u) := by
            exact (setLIntegral_withDensity_eq_setLIntegral_mul lam hu_meas
              (hf.enorm.pow_const (2 : ℕ)) hA).symm
      _ = ∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ := by rw [hu]
  have hintG : ∫⁻ s in A, (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ^ 2 ∂lam =
      ∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂ν := by
    calc
      ∫⁻ s in A, (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ^ 2 ∂lam
          = ∫⁻ s in A, ‖g s‖ₑ ^ 2 * v s ∂lam := by
            apply lintegral_congr
            intro x
            exact hG_sq x
      _ = ∫⁻ s in A, v s * ‖g s‖ₑ ^ 2 ∂lam := by
            apply lintegral_congr
            intro x
            rw [mul_comm]
      _ = ∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂(lam.withDensity v) := by
            exact (setLIntegral_withDensity_eq_setLIntegral_mul lam hv_meas
              (hg.enorm.pow_const (2 : ℕ)) hA).symm
      _ = ∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂ν := by rw [hv]
  calc
    ∫⁻ s in A, ‖f s * g s‖ₑ ∂ρ
        ≤ ∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) *
            (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ∂lam := hdom
    _ ≤ (∫⁻ s in A, (‖f s‖ₑ * u s ^ (1 / 2 : ℝ)) ^ 2 ∂lam) ^ (1 / 2 : ℝ) *
          (∫⁻ s in A, (‖g s‖ₑ * v s ^ (1 / 2 : ℝ)) ^ 2 ∂lam) ^ (1 / 2 : ℝ) := by
          simpa using hHolder
    _ = (∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
          congrArg₂ (fun x y : ℝ≥0∞ => x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) hintF hintG
    _ = ((∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ) * (∫⁻ s in A, ‖g s‖ₑ ^ 2 ∂ν)) ^ (1 / 2 : ℝ) :=
          (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm

/-- A real nonnegative `w` bounded by `(e⁻¹ y) / 2` for every positive rational `e` is `0`. -/
private lemma eq_zero_of_forall_rat_le_half_inv_mul {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y)
    (h : ∀ e : ℚ, 0 < e → w ≤ ((e : ℝ)⁻¹ * y) / 2) : w = 0 := by
  by_contra hne
  have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hne)
  obtain ⟨e, he⟩ := exists_rat_gt (y / (2 * w))
  have hydiv : 0 ≤ y / (2 * w) := div_nonneg hy (by positivity)
  have hepos_real : 0 < (e : ℝ) := lt_of_le_of_lt hydiv he
  have hepos : 0 < e := by exact_mod_cast hepos_real
  have h1 := h e hepos
  have hlt : ((e : ℝ)⁻¹ * y) / 2 < w := by
    have hy_lt : y < 2 * w * (e : ℝ) := by
      have h2 : y / (2 * w) < (e : ℝ) := he
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * w)] at h2
      linarith
    calc
      ((e : ℝ)⁻¹ * y) / 2 < ((e : ℝ)⁻¹ * (2 * w * (e : ℝ))) / 2 := by
        gcongr
      _ = w := by field_simp [hepos_real.ne']
  linarith

/-- A real nonnegative `w` bounded by `(e x) / 2` for every positive rational `e` is `0`. -/
private lemma eq_zero_of_forall_rat_le_half_mul {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h : ∀ e : ℚ, 0 < e → w ≤ ((e : ℝ) * x) / 2) : w = 0 := by
  by_cases hx0 : x = 0
  · have h1 := h 1 (by norm_num)
    rw [hx0, mul_zero, zero_div] at h1
    exact le_antisymm h1 hw
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_contra hne
    have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hne)
    have hpos : 0 < 2 * w / x := div_pos (by positivity) hxpos
    obtain ⟨e, he0, he⟩ := exists_rat_btwn hpos
    have hepos_real : 0 < (e : ℝ) := he0
    have hepos : 0 < e := by exact_mod_cast hepos_real
    have h1 := h e hepos
    have hlt : ((e : ℝ) * x) / 2 < w := by
      have h2 : (e : ℝ) * x < 2 * w := by
        have := (lt_div_iff₀ hxpos).1 he
        linarith
      linarith
    linarith

/-- Pointwise square-root bound for a path with positive-semidefinite increments: for `s ≤ t`,
`|c t - c s| ≤ sqrt ((q t - q s) (r t - r s))`. -/
private lemma abs_sub_le_sqrt_mul_of_forall_monotone {c q r : ℝ≥0 → ℝ}
    (hpsd : ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * q t + 2 * (a : ℝ) * (b : ℝ) * c t + (b : ℝ) ^ 2 * r t)
    {s t : ℝ≥0} (hst : s ≤ t) :
    |c t - c s| ≤ Real.sqrt ((q t - q s) * (r t - r s)) := by
  have hqmono : Monotone q := fun s t hst => by
    have h := hpsd 1 0 hst
    norm_num at h
    exact h
  have hrmono : Monotone r := fun s t hst => by
    have h := hpsd 0 1 hst
    norm_num at h
    exact h
  have hpsd_diff : ∀ a b : ℚ, ∀ s t : ℝ≥0, s ≤ t →
      0 ≤ (a : ℝ) ^ 2 * (q t - q s) + 2 * (a : ℝ) * (b : ℝ) * (c t - c s) +
        (b : ℝ) ^ 2 * (r t - r s) := by
    intro a b s t hst
    have h := sub_nonneg.2 (hpsd a b hst)
    convert h using 1; ring
  have hbound : ∀ e : ℚ, 0 < e →
      |c t - c s| ≤ ((e : ℝ) * (q t - q s) + ((e : ℝ)⁻¹) * (r t - r s)) / 2 :=
    fun e he => abs_sub_le_of_psd_increments he hpsd_diff hst
  have hx : 0 ≤ q t - q s := sub_nonneg.2 (hqmono hst)
  have hy : 0 ≤ r t - r s := sub_nonneg.2 (hrmono hst)
  rcases hx.eq_or_lt with hx0 | hxpos
  · have hzero : |c t - c s| = 0 := by
      refine eq_zero_of_forall_rat_le_half_inv_mul (abs_nonneg _) hy fun e he => ?_
      have h := hbound e he
      rw [← hx0, mul_zero, zero_add] at h
      simpa using h
    rw [hzero]
    have hprod0 : (q t - q s) * (r t - r s) = 0 := by rw [← hx0, zero_mul]
    rw [hprod0, Real.sqrt_zero]
  · rcases hy.eq_or_lt with hy0 | hypos
    · have hzero : |c t - c s| = 0 := by
        refine eq_zero_of_forall_rat_le_half_mul (abs_nonneg _) hxpos.le fun e he => ?_
        have h := hbound e he
        rw [← hy0, mul_zero, add_zero] at h
        simpa using h
      rw [hzero]
      have hprod0 : (q t - q s) * (r t - r s) = 0 := by rw [← hy0, mul_zero]
      rw [hprod0, Real.sqrt_zero]
    · exact real_le_sqrt_mul_of_forall_rat hxpos hypos hbound

/-- Step for [kallenberg2021], Proposition 20.1 (iii): if `a² q + 2 a b c + b² r` is nondecreasing
for all rational `a, b`, then the variation of `c` on `[s, t]` is at most
`sqrt ((q t - q s) (r t - r s))`. -/
theorem eVariationOn_Icc_le_of_forall_monotone {c q r : ℝ≥0 → ℝ}
    (hpsd : ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * q t + 2 * (a : ℝ) * (b : ℝ) * c t + (b : ℝ) ^ 2 * r t)
    (s t : ℝ≥0) :
    eVariationOn c (Set.Icc s t) ≤
      ENNReal.ofReal (Real.sqrt ((q t - q s) * (r t - r s))) := by
  have hqmono : Monotone q := fun s t hst => by
    have h := hpsd 1 0 hst
    norm_num at h
    exact h
  have hrmono : Monotone r := fun s t hst => by
    have h := hpsd 0 1 hst
    norm_num at h
    exact h
  refine iSup_le ?_
  rintro ⟨n, u, humono, humem⟩
  calc
    ∑ i ∈ Finset.range n, edist (c (u (i + 1))) (c (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
            (Real.sqrt ((q (u (i + 1)) - q (u i)) * (r (u (i + 1)) - r (u i)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal
            (abs_sub_le_sqrt_mul_of_forall_monotone hpsd (humono i.le_succ))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
            Real.sqrt ((q (u (i + 1)) - q (u i)) * (r (u (i + 1)) - r (u i)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact Real.sqrt_nonneg _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
            Real.sqrt (q (u (i + 1)) - q (u i)) * Real.sqrt (r (u (i + 1)) - r (u i))) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.sqrt_mul (sub_nonneg.2 (hqmono (humono i.le_succ)))]
    _ ≤ ENNReal.ofReal (Real.sqrt
          ((∑ i ∈ Finset.range n, (q (u (i + 1)) - q (u i))) *
            (∑ i ∈ Finset.range n, (r (u (i + 1)) - r (u i))))) := by
          apply ENNReal.ofReal_le_ofReal
          calc
            ∑ i ∈ Finset.range n,
                Real.sqrt (q (u (i + 1)) - q (u i)) * Real.sqrt (r (u (i + 1)) - r (u i))
                ≤ Real.sqrt (∑ i ∈ Finset.range n, (q (u (i + 1)) - q (u i))) *
                    Real.sqrt (∑ i ∈ Finset.range n, (r (u (i + 1)) - r (u i))) :=
                  Real.sum_sqrt_mul_sqrt_le _
                    (fun i => sub_nonneg.2 (hqmono (humono i.le_succ)))
                    (fun i => sub_nonneg.2 (hrmono (humono i.le_succ)))
            _ = Real.sqrt ((∑ i ∈ Finset.range n, (q (u (i + 1)) - q (u i))) *
                    (∑ i ∈ Finset.range n, (r (u (i + 1)) - r (u i)))) := by
                  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hqmono (humono i.le_succ)))]
    _ ≤ ENNReal.ofReal (Real.sqrt ((q t - q s) * (r t - r s))) := by
          apply ENNReal.ofReal_le_ofReal
          have hsumq : ∑ i ∈ Finset.range n, (q (u (i + 1)) - q (u i)) = q (u n) - q (u 0) :=
            Finset.sum_range_sub (fun i => q (u i)) n
          have hsumr : ∑ i ∈ Finset.range n, (r (u (i + 1)) - r (u i)) = r (u n) - r (u 0) :=
            Finset.sum_range_sub (fun i => r (u i)) n
          rw [hsumq, hsumr]
          have hu0 : s ≤ u 0 := (humem 0).1
          have hun : u n ≤ t := (humem n).2
          have hqle : q (u n) - q (u 0) ≤ q t - q s :=
            sub_le_sub (hqmono hun) (hqmono hu0)
          have hrle : r (u n) - r (u 0) ≤ r t - r s :=
            sub_le_sub (hrmono hun) (hrmono hu0)
          have hq0 : 0 ≤ q (u n) - q (u 0) :=
            sub_nonneg.2 (hqmono (humono (Nat.zero_le n)))
          have hr0 : 0 ≤ r (u n) - r (u 0) :=
            sub_nonneg.2 (hrmono (humono (Nat.zero_le n)))
          exact Real.sqrt_le_sqrt (mul_le_mul hqle hrle hr0 (by linarith))

/-- Step for [kallenberg2021], Proposition 20.1 (iii): for measurable `f, g`, if
`a² q + 2 a b c + b² r` is nondecreasing for all rational `a, b`, and `c, q, r` are
right-continuous, then `∫_{(0, t]} |f g| d|c| ≤ (∫_{(0, t]} f² dq)^{1/2} (∫_{(0, t]} g² dr)^{1/2}`
in `[0, ∞]`. -/
theorem lintegral_enorm_mul_le_of_forall_monotone {c q r : ℝ≥0 → ℝ}
    (hc : IsRightContinuous c) (hq : IsRightContinuous q) (hr : IsRightContinuous r)
    (hpsd : ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * q t + 2 * (a : ℝ) * (b : ℝ) * c t + (b : ℝ) ^ 2 * r t)
    {f g : ℝ≥0 → ℝ} (hf : Measurable f) (hg : Measurable g) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖f s * g s‖ₑ ∂pathVariationMeasure c ≤
      ((∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂pathMeasure q) *
        (∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂pathMeasure r)) ^ (1 / 2 : ℝ) := by
  have hpsd_diff : ∀ a b : ℚ, ∀ s t : ℝ≥0, s ≤ t →
      0 ≤ (a : ℝ) ^ 2 * (q t - q s) + 2 * (a : ℝ) * (b : ℝ) * (c t - c s) +
        (b : ℝ) ^ 2 * (r t - r s) := by
    intro a b s t hst
    have h := sub_nonneg.2 (hpsd a b hst)
    convert h using 1; ring
  have hle : ∀ e : ℚ, 0 < e →
      pathVariationMeasure c ≤ ENNReal.ofReal (1 / 2 : ℝ) •
        (ENNReal.ofReal (e : ℝ) • pathMeasure q + ENNReal.ofReal ((e : ℝ)⁻¹) • pathMeasure r) :=
    fun e he => pathVariationMeasure_le_of_psd_increments hq hr hc hpsd_diff he
  obtain ⟨hρμ, hρν⟩ := pathVariationMeasure_absolutelyContinuous_of_psd hq hr hc hpsd_diff
  exact lintegral_enorm_mul_le_of_measure_le hle hρμ hρν measurableSet_Ioc hf hg

/-! ### Stochastic consequences for predictable covariations -/

/-- Almost surely, all the path regularity properties and the positive-semidefiniteness inequalities
for rational coefficients of two predictable covariations hold simultaneously. -/
private theorem ae_predictableCovariation_good (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N)
    (hC : IsPredictableCovariation 𝓕 P M N C) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hR : IsPredictableCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P,
      IsRightContinuous (fun t ↦ C t ω) ∧ C 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ ∧
      IsRightContinuous (fun t ↦ Q t ω) ∧ Q 0 ω = 0 ∧ Monotone (fun t ↦ Q t ω) ∧
      IsRightContinuous (fun t ↦ R t ω) ∧ R 0 ω = 0 ∧ Monotone (fun t ↦ R t ω) ∧
      (∀ a b : ℚ, Monotone fun t ↦
        (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω + (b : ℝ) ^ 2 * R t ω) := by
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    ae_monotone_of_isPredictableCovariation_self h𝓕 hN hR
  have hquad : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P,
      Monotone fun t ↦ (q.1 : ℝ) ^ 2 * Q t ω + 2 * (q.1 : ℝ) * (q.2 : ℝ) * C t ω +
        (q.2 : ℝ) ^ 2 * R t ω := by
    rintro ⟨a, b⟩
    let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (a : ℝ) * M t ω + (b : ℝ) * N t ω
    have hL : IsLocalL2Martingale 𝓕 P L :=
      (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).2 (a : ℝ) (b : ℝ)
    have h1 : IsPredictableCovariation 𝓕 P L M
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isPredictableCovariation_linear h𝓕 hQ
        (isPredictableCovariation_comm.mp hC) (a : ℝ) (b : ℝ)
    have h2 : IsPredictableCovariation 𝓕 P L N
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isPredictableCovariation_linear h𝓕 hC hR (a : ℝ) (b : ℝ)
    have hML : IsPredictableCovariation 𝓕 P M L
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isPredictableCovariation_comm.mpr h1
    have hNL : IsPredictableCovariation 𝓕 P N L
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isPredictableCovariation_comm.mpr h2
    have hVlin : IsPredictableCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) * ((a : ℝ) * Q t ω + (b : ℝ) * C t ω) +
          (b : ℝ) * ((a : ℝ) * C t ω + (b : ℝ) * R t ω)) :=
      isPredictableCovariation_linear h𝓕 hML hNL (a : ℝ) (b : ℝ)
    have hV : IsPredictableCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω +
          (b : ℝ) ^ 2 * R t ω) := by
      refine IsPredictableCovariation.congr h𝓕 hVlin (Indistinguishable.refl P L)
        (Indistinguishable.refl P L) ?_
      exact .of_forall fun t ω ↦ by ring
    exact ae_monotone_of_isPredictableCovariation_self h𝓕 hL hV
  have hPSD : ∀ᵐ ω ∂P, ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω + (b : ℝ) ^ 2 * R t ω := by
    filter_upwards [ae_all_iff.2 hquad] with ω hω a b
    exact hω (a, b)
  filter_upwards [hC.isCadlag_compensator, hC.zero,
    hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hQ.isCadlag_compensator, hQ.zero,
    hQmono, hR.isCadlag_compensator, hR.zero, hRmono, hPSD]
    with ω hCrc hC0 hCv hQrc hQ0 hQm hRrc hR0 hRm hPSDω
  exact ⟨hCrc.isRightContinuous, hC0, hCv, hQrc.isRightContinuous, hQ0, hQm,
    hRrc.isRightContinuous, hR0, hRm, hPSDω⟩

/-- Step for [kallenberg2021], Proposition 20.1 (iii): almost surely, for all measurable `f` and `g`
of time together and all `t`, the weighted Cauchy–Schwarz inequality holds for the variation of
`⟨M, N⟩`. -/
theorem ae_forall_lintegral_enorm_mul_predictableCovariation_le (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N)
    (hC : IsPredictableCovariation 𝓕 P M N C) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hR : IsPredictableCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P, ∀ f g : ℝ≥0 → ℝ, Measurable f → Measurable g → ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖f s * g s‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) ≤
        ((∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂pathMeasure fun s ↦ Q s ω) *
          ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂pathMeasure fun s ↦ R s ω) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_predictableCovariation_good h𝓕 hM hN hC hQ hR] with ω hgood
  obtain ⟨hCrc, -, -, hQrc, -, -, hRrc, -, -, hPSD⟩ := hgood
  intro f g hf hg t
  exact lintegral_enorm_mul_le_of_forall_monotone hCrc hQrc hRrc hPSD hf hg t

/-- [kallenberg2021], Proposition 20.1 (iii): almost surely, for all `t`,
`|⟨M, N⟩_t| ≤ ∫_0^t |d⟨M, N⟩| ≤ (⟨M⟩_t ⟨N⟩_t)^{1/2}`. Here `C = ⟨M, N⟩`,
`Q = ⟨M⟩`, `R = ⟨N⟩`, and the middle term is the total variation of `C` on `[0, t]`. -/
theorem ae_enorm_predictableCovariation_le (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N)
    (hC : IsPredictableCovariation 𝓕 P M N C) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hR : IsPredictableCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P, ∀ t, ‖C t ω‖ₑ ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ∧
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
        (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_predictableCovariation_good h𝓕 hM hN hC hQ hR,
    ae_forall_lintegral_enorm_mul_predictableCovariation_le h𝓕 hM hN hC hQ hR] with ω hgood hlin
  obtain ⟨hCc, hC0, hCv, hQc, hQ0, hQm, hRc, hR0, hRm, hPSD⟩ := hgood
  intro t
  constructor
  · have hed := eVariationOn.edist_le (fun s ↦ C s ω) (x := 0) (y := t)
      (Set.mem_Icc.2 ⟨le_rfl, zero_le⟩) (Set.mem_Icc.2 ⟨zero_le, le_rfl⟩)
    have hed' : edist (C t ω) (C 0 ω) ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) := by
      rwa [edist_comm] at hed
    rwa [edist_eq_enorm_sub, hC0, sub_zero] at hed'
  · have hspec := pathIntegral_spec hCv hCc
    have hvar_eq : pathVariationMeasure (fun s ↦ C s ω) (Set.Ioc 0 t) =
        eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) := hspec.1 0 t
    have hμ : pathMeasure (fun s ↦ Q s ω) (Set.Ioc 0 t) = ENNReal.ofReal (Q t ω - Q 0 ω) :=
      (Kallenberg.Internal.Compensator.pathMeasure_spec hQm hQc).1 0 t
    have hν : pathMeasure (fun s ↦ R s ω) (Set.Ioc 0 t) = ENNReal.ofReal (R t ω - R 0 ω) :=
      (Kallenberg.Internal.Compensator.pathMeasure_spec hRm hRc).1 0 t
    have h1 := hlin (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) measurable_const measurable_const t
    have h1' : pathVariationMeasure (fun s ↦ C s ω) (Set.Ioc 0 t) ≤
        (pathMeasure (fun s ↦ Q s ω) (Set.Ioc 0 t) *
          pathMeasure (fun s ↦ R s ω) (Set.Ioc 0 t)) ^ (1 / 2 : ℝ) := by
      simpa using h1
    calc
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t)
          = pathVariationMeasure (fun s ↦ C s ω) (Set.Ioc 0 t) := hvar_eq.symm
      _ ≤ (pathMeasure (fun s ↦ Q s ω) (Set.Ioc 0 t) *
            pathMeasure (fun s ↦ R s ω) (Set.Ioc 0 t)) ^ (1 / 2 : ℝ) := h1'
      _ = (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
            rw [hμ, hν, hQ0, hR0, sub_zero, sub_zero]

end Kallenberg.Internal.Semimartingales
