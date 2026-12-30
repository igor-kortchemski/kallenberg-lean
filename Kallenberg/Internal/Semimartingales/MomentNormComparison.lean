/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.FirstMomentNormComparison
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.RunningSupremumPaths
public import Kallenberg.Internal.Semimartingales.IncreasingProcessNorms
public import Kallenberg.Internal.Semimartingales.ConditionalNormComparison

/-! # The norm comparison for all p ≥ 1

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.NormComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- A version of the covariation of a semi-martingale with itself which is càdlàg, nondecreasing
and zero at time `0` for every path. -/
private lemma exists_isOptionalCovariation_and_path_props {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    {Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    ∃ Q' : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X X Q' ∧
      Indistinguishable P Q Q' ∧ Adapted 𝓕 Q' ∧
      (∀ ω, IsCadlag fun t => Q' t ω) ∧ (∀ ω, Monotone fun t => Q' t ω) ∧
      (∀ ω, Q' 0 ω = 0) := by
  obtain ⟨hQad, hQcad, hQzero, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ
  obtain ⟨Q1, hQ1ad, hQ1cad, hQQ1⟩ :=
    exists_adapted_isCadlag_indistinguishable h𝓕 hQad hQcad
  have hQ1mono : ∀ᵐ ω ∂P, Monotone fun t => Q1 t ω := by
    filter_upwards [ae_monotone_of_isOptionalCovariation_self h𝓕 hQ, hQQ1] with ω hmono hω
    intro s t hst
    have h := hmono hst
    change Q s ω ≤ Q t ω at h
    rw [hω s, hω t] at h
    exact h
  have hQ1zero : ∀ᵐ ω ∂P, Q1 0 ω = 0 := by
    filter_upwards [hQzero, hQQ1] with ω h0 hω
    rw [← hω 0]
    exact h0
  classical
  let N : Set Ω := {ω | ¬ ((Monotone fun t => Q1 t ω) ∧ Q1 0 ω = 0)}
  have hN : P N = 0 := by
    have h1 : ∀ᵐ ω ∂P, ω ∉ N := by
      filter_upwards [hQ1mono, hQ1zero] with ω hm hz
      exact fun h => h ⟨hm, hz⟩
    rw [ae_iff] at h1
    simpa using h1
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let Q' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else Q1 t ω
  have hNmeas_t : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] N := fun t => 𝓕.mono zero_le N hNmeas
  have hQ'ad : Adapted 𝓕 Q' := by
    intro t
    exact Measurable.ite (hNmeas_t t) measurable_const (hQ1ad t)
  have hQ'cad : ∀ ω, IsCadlag fun t => Q' t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t => Q' t ω) = fun _ => (0 : ℝ) := by funext t; simp [Q', hω]
      rw [hfun]
      exact IsCadlag.const
    · have hfun : (fun t => Q' t ω) = fun t => Q1 t ω := by funext t; simp [Q', hω]
      rw [hfun]
      exact hQ1cad ω
  have hQ'mono : ∀ ω, Monotone fun t => Q' t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t => Q' t ω) = fun _ => (0 : ℝ) := by funext t; simp [Q', hω]
      rw [hfun]
      exact monotone_const
    · have hfun : (fun t => Q' t ω) = fun t => Q1 t ω := by funext t; simp [Q', hω]
      rw [hfun]
      have hp : (Monotone fun t => Q1 t ω) ∧ Q1 0 ω = 0 := by simpa [N] using hω
      exact hp.1
  have hQ'zero : ∀ ω, Q' 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [Q', hω]
    · have hfun : Q' 0 ω = Q1 0 ω := by simp [Q', hω]
      rw [hfun]
      have hp : (Monotone fun t => Q1 t ω) ∧ Q1 0 ω = 0 := by simpa [N] using hω
      exact hp.2
  have hQQ' : Indistinguishable P Q Q' := by
    filter_upwards [hQQ1, measure_eq_zero_iff_ae_notMem.1 hN] with ω hω hnot
    intro t
    rw [hω t]
    simp [Q', hnot]
  refine ⟨Q', ?_, hQQ', hQ'ad, hQ'cad, hQ'mono, hQ'zero⟩
  exact IsOptionalCovariation.congr h𝓕 hQ (.refl P X) (.refl P X) hQQ'

/-- The left limit of the square root of a càdlàg nonnegative path is the square root of its
left limit. -/
private lemma leftLim_sqrt_eq {Q : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t) (hQ : IsCadlag Q) :
    Function.leftLim (fun s => Real.sqrt (Q s)) t = Real.sqrt (Function.leftLim Q t) := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hlim : Tendsto (fun s => Real.sqrt (Q s)) (𝓝[<] t)
      (𝓝 (Real.sqrt (Function.leftLim Q t))) :=
    (Real.continuous_sqrt.tendsto (Function.leftLim Q t)).comp (hQ.tendsto_nhdsLT_leftLim t)
  exact leftLim_eq_of_tendsto (h := hne) hlim

/-- For `p > 1`, finiteness of `∫ f^(p/2)` implies finiteness of `∫ f^(1/2)`. -/
private lemma lintegral_rpow_half_lt_top_of_rpow_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hTmeas : Measurable T) (hT : ∫⁻ ω, T ω ^ (p / 2 : ℝ) ∂P < ∞) :
    ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
  have hle : ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P +
      ∫⁻ ω, T ω ^ (p / 2 : ℝ) ∂P := by
    calc ∫⁻ ω, T ω ^ (1 / 2 : ℝ) ∂P
        ≤ ∫⁻ ω, (1 + T ω ^ (p / 2 : ℝ)) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h1 : T ω ≤ 1
          · exact (ENNReal.rpow_le_one h1 (by norm_num)).trans (le_add_of_nonneg_right zero_le)
          · have h1' : 1 ≤ T ω := le_of_not_ge h1
            have hpow : T ω ^ (1 / 2 : ℝ) ≤ T ω ^ (p / 2 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le h1' (by linarith)
            exact hpow.trans (le_add_of_nonneg_left zero_le)
      _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, T ω ^ (p / 2 : ℝ) ∂P :=
        lintegral_add_right (fun _ : Ω => (1 : ℝ≥0∞))
          ((ENNReal.continuous_rpow_const (y := p / 2)).measurable.comp hTmeas)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨by simp, hT⟩)

/-- The difference of two square roots is at most the square root of the difference. -/
private lemma sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : √y - √x ≤ √(y - x) := by
  rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (sub_nonneg.2 hxy), mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (y - x))]

/-- The difference of square roots in `[0, ∞]` is bounded by the square root of the difference. -/
private lemma ofReal_rpow_half_sub_sqrt_le {T : ℝ≥0∞} {x : ℝ}
    (hT : T ≠ ∞) (hx0 : 0 ≤ x) (hxT : ENNReal.ofReal x ≤ T) :
    ENNReal.ofReal (T.toReal ^ (1 / 2 : ℝ) - Real.sqrt x) ≤
      (T - ENNReal.ofReal x) ^ (1 / 2 : ℝ) := by
  have hx_le : x ≤ T.toReal := by
    have h1 := ENNReal.toReal_mono hT hxT
    rwa [ENNReal.toReal_ofReal hx0] at h1
  have hsub : T - ENNReal.ofReal x ≠ ∞ := by
    have hle : T - ENNReal.ofReal x ≤ T := tsub_le_self
    exact ne_top_of_le_ne_top hT hle
  have hsub_toReal : (T - ENNReal.ofReal x).toReal = T.toReal - x := by
    rw [ENNReal.toReal_sub_of_le hxT hT, ENNReal.toReal_ofReal hx0]
  have hrpow : (T - ENNReal.ofReal x) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (T.toReal - x)) := by
    have hTsub : T - ENNReal.ofReal x = ENNReal.ofReal ((T - ENNReal.ofReal x).toReal) :=
      (ENNReal.ofReal_toReal hsub).symm
    rw [hTsub, ← ofReal_sqrt_eq_rpow_half]
    rw [hsub_toReal]
  rw [hrpow, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)]
  have hsqrt : T.toReal ^ (1 / 2 : ℝ) = Real.sqrt T.toReal := by
    rw [Real.sqrt_eq_rpow]
  rw [hsqrt]
  exact sqrt_sub_sqrt_le hx0 hx_le

/-- If `ΔQ = (ΔY)²` for a nonnegative nondecreasing path `Q`, then `|ΔY| ≤ √Q_t`. -/
private lemma abs_pathJump_le_sqrt_Q {q : ℝ≥0 → ℝ} {t : ℝ≥0} {k : ℝ}
    (hmono : Monotone q) (h0 : q 0 = 0) (hJump : pathJump q t = k ^ 2) :
    |k| ≤ Real.sqrt (q t) := by
  have hleft_nonneg : 0 ≤ Function.leftLim q t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · have hl : Function.leftLim q 0 = q 0 :=
        leftLim_eq_of_isBot (f := q) (a := (0 : ℝ≥0)) (fun b => bot_le)
      rw [hl, h0]
    · have hl : q 0 ≤ Function.leftLim q t := hmono.le_leftLim ht
      rw [h0] at hl
      exact hl
  have hΔ : pathJump q t = q t - Function.leftLim q t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · have hl : Function.leftLim q 0 = q 0 :=
        leftLim_eq_of_isBot (f := q) (a := (0 : ℝ≥0)) (fun b => bot_le)
      rw [Kallenberg.Internal.Compensator.pathJump_zero, hl, sub_self]
    · rfl
  have hk2 : k ^ 2 ≤ q t := by
    rw [← hJump, hΔ]
    exact sub_le_self _ hleft_nonneg
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hk2

/-- If `ΔQ = (ΔY)²` for a nonnegative nondecreasing càdlàg path `Q`, the jump of `√Q` is bounded
by `|ΔY|`. -/
private lemma sqrtQ_sub_leftLim_le_abs_pathJump {q : ℝ≥0 → ℝ} {t : ℝ≥0} {k : ℝ}
    (hmono : Monotone q) (h0 : q 0 = 0) (hcad : IsCadlag q) (hJump : pathJump q t = k ^ 2) :
    Real.sqrt (q t) - Function.leftLim (fun s => Real.sqrt (q s)) t ≤ |k| := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · have hl : Function.leftLim (fun s : ℝ≥0 => Real.sqrt (q s)) 0 = Real.sqrt (q 0) :=
      leftLim_eq_of_isBot (f := fun s : ℝ≥0 => Real.sqrt (q s)) (a := (0 : ℝ≥0)) (fun b => bot_le)
    rw [hl, h0, Real.sqrt_zero, sub_self]
    exact abs_nonneg _
  · have hleft : Function.leftLim (fun s => Real.sqrt (q s)) t =
        Real.sqrt (Function.leftLim q t) := leftLim_sqrt_eq ht hcad
    have hleft_nonneg : 0 ≤ Function.leftLim q t := by
      have hl : q 0 ≤ Function.leftLim q t := hmono.le_leftLim ht
      rw [h0] at hl
      exact hl
    have hqle : Function.leftLim q t ≤ q t := hmono.leftLim_le le_rfl
    rw [hleft]
    have h1 : Real.sqrt (q t) - Real.sqrt (Function.leftLim q t) ≤
        Real.sqrt (q t - Function.leftLim q t) := sqrt_sub_sqrt_le hleft_nonneg hqle
    have hsubeq : q t - Function.leftLim q t = k ^ 2 := hJump
    have h1' : Real.sqrt (q t) - Real.sqrt (Function.leftLim q t) ≤ Real.sqrt (k ^ 2) := by
      simpa [hsubeq] using h1
    simpa [Real.sqrt_sq_eq_abs] using h1'

/-- `eLpNorm` of an `ℝ≥0∞`-valued function as an integral. -/
private lemma eLpNorm_ennreal_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (le_of_lt hp)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable, htoReal]
  simp_rw [enorm_eq_self]

/-- From an `eLpNorm` bound of the form `‖f‖_p ≤ p ‖c ζ‖_p`, get the bound on the integrals of the
`p`-th powers. -/
private lemma lintegral_rpow_le_of_eLpNorm_ennreal_mul_le {α : Type*} [MeasurableSpace α]
    {P : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {ζ : α → ℝ} (hζmeas : Measurable ζ) (hζnonneg : 0 ≤ᵐ[P] ζ)
    {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f (ENNReal.ofReal p) P ≤
      ENNReal.ofReal p * eLpNorm (fun ω => c * ζ ω) (ENNReal.ofReal p) P) :
    ∫⁻ ω, f ω ^ p ∂P ≤
      ENNReal.ofReal ((p * c) ^ p) * ∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ p ∂P := by
  let I := ∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ p ∂P
  have hζ_eLp : eLpNorm ζ (ENNReal.ofReal p) P = I ^ (1 / p) := by
    rw [eLpNorm_ofReal_eq_lintegral hp hζmeas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hζnonneg] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
  have hζ'_smul : (fun ω => c * ζ ω) = c • ζ := by
    funext ω
    simp [Pi.smul_apply, smul_eq_mul]
  have hζ_eLp' : eLpNorm (fun ω => c * ζ ω) (ENNReal.ofReal p) P =
      ENNReal.ofReal c * I ^ (1 / p) := by
    rw [hζ'_smul, eLpNorm_const_smul]
    have hc_enorm : ‖c‖ₑ = ENNReal.ofReal c := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]
    rw [hc_enorm, hζ_eLp]
  have hf_eLp : eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, f ω ^ p ∂P) ^ (1 / p) :=
    eLpNorm_ennreal_eq_lintegral hf hp
  have h1 : (∫⁻ ω, f ω ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (p * c) * I ^ (1 / p) := by
    rw [hf_eLp, hζ_eLp'] at h
    calc (∫⁻ ω, f ω ^ p ∂P) ^ (1 / p)
        ≤ ENNReal.ofReal p * (ENNReal.ofReal c * I ^ (1 / p)) := h
      _ = (ENNReal.ofReal p * ENNReal.ofReal c) * I ^ (1 / p) := by rw [← mul_assoc]
      _ = ENNReal.ofReal (p * c) * I ^ (1 / p) := by
          rw [← ENNReal.ofReal_mul hp.le]
  have hpow := ENNReal.rpow_le_rpow h1 hp.le
  have hL : ((∫⁻ ω, f ω ^ p ∂P) ^ (1 / p)) ^ p = ∫⁻ ω, f ω ^ p ∂P := by
    rw [one_div, ENNReal.rpow_inv_rpow (ne_of_gt hp)]
  have hR : (ENNReal.ofReal (p * c) * I ^ (1 / p)) ^ p =
      ENNReal.ofReal ((p * c) ^ p) * I := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have h1 : (ENNReal.ofReal (p * c)) ^ p = ENNReal.ofReal ((p * c) ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hp.le hc) hp.le]
    have h2 : (I ^ (1 / p)) ^ p = I := by
      rw [one_div, ENNReal.rpow_inv_rpow (ne_of_gt hp)]
    rw [h1, h2]
  rw [hL, hR] at hpow
  exact hpow

/-- The first BDG inequality for `p > 1`, obtained from the `p = 1` conditional estimate and
Proposition 10.20. -/
private lemma totalSup_rpow_le_of_conditional {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {c₁ : ℝ≥0} (hc₁ : 0 < c₁)
    (hone : ∀ M Q : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M →
      (∀ᵐ ω ∂P, IsCadlag fun t => M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
      IsOptionalCovariation 𝓕 P M M Q →
      ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ∧
        ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P)
    {Y Q : ℝ≥0 → Ω → ℝ} (hY : IsLocalMartingale 𝓕 P Y)
    (hYad : Adapted 𝓕 Y) (hYcad : ∀ ω, IsCadlag fun t => Y t ω)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hQ : IsOptionalCovariation 𝓕 P Y Y Q) (hQad : Adapted 𝓕 Q)
    (hQcad : ∀ ω, IsCadlag fun t => Q t ω) (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQzero : ∀ ω, Q 0 ω = 0) {p : ℝ} (hp1 : 1 < p) :
    ∫⁻ ω, totalSup Y ω ^ p ∂P ≤
      ENNReal.ofReal ((p * ((c₁ : ℝ) + 1)) ^ p) *
        ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P := by
  classical
  let c : ℝ := (c₁ : ℝ) + 1
  have hcpos : 0 < c := by
    have : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
    dsimp [c]
    linarith
  have hcnonneg : 0 ≤ c := hcpos.le
  have hp0 : 0 < p := by linarith
  have hTmeas : Measurable (terminalValue Q) :=
    Kallenberg.Internal.BrownianCalculus.measurable_terminalValue hQmono fun t => (hQad t).mono (𝓕.le t) le_rfl
  have hSmeas : Measurable (totalSup Y) := measurable_totalSup_of_isCadlag hYad hYcad
  by_cases hfinite : ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P < ∞
  · have hThalf : ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P < ∞ :=
      lintegral_rpow_half_lt_top_of_rpow_lt_top hp1 hTmeas hfinite
    have h1 := hone Y Q hY (Filter.Eventually.of_forall hYcad) hY0 hQ
    have hSlt : ∫⁻ ω, totalSup Y ω ∂P < ∞ := by
      have hle : ∫⁻ ω, totalSup Y ω ∂P ≤ c₁ * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P := by
        simpa only [ENNReal.rpow_one] using h1.1
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top hThalf)
    have hTpowmeas : Measurable fun ω => terminalValue Q ω ^ (1 / 2 : ℝ) :=
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp hTmeas
    have hTfin : ∀ᵐ ω ∂P, terminalValue Q ω ≠ ∞ := by
      have hlt : ∀ᵐ ω ∂P, terminalValue Q ω ^ (p / 2 : ℝ) < ∞ :=
        ae_lt_top ((ENNReal.continuous_rpow_const (y := p / 2)).measurable.comp hTmeas) hfinite.ne
      filter_upwards [hlt] with ω hω
      intro hTtop
      have hpos : 0 < p / 2 := by linarith
      rw [hTtop, ENNReal.top_rpow_of_pos hpos] at hω
      exact (lt_irrefl ∞) hω
    have hSfin : ∀ᵐ ω ∂P, totalSup Y ω ≠ ∞ :=
      (ae_lt_top hSmeas hSlt.ne).mono fun ω hω => ne_of_lt hω
    let A : ℝ≥0 → Ω → ℝ := fun t ω => (runningSup Y t ω).toReal
    have hAad : Adapted 𝓕 A := fun t =>
      measurable_runningSup_toReal_of_adapted hYad (fun ω => (hYcad ω).isRightContinuous) t
    have hAmono : ∀ ω, Monotone fun t => A t ω := fun ω s t hst =>
      ENNReal.toReal_mono (runningSup_lt_top_of_isCadlag (hYcad ω) t).ne
        ((monotone_runningSup_and_iSup_eq Y ω).1 hst)
    have hArc : ∀ ω, IsRightContinuous fun t => A t ω := fun ω =>
      isRightContinuous_runningSup_toReal (hYcad ω)
    have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 := by
      filter_upwards [hY0] with ω h0
      have hrun0 : runningSup Y 0 ω = ‖Y 0 ω‖ₑ := by
        unfold runningSup
        simp
      simp [A, hrun0, h0]
    have hAnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω :=
      .of_forall fun ω t => ENNReal.toReal_nonneg
    have hTV_A : ∀ ω, terminalValue A ω = totalSup Y ω := fun ω =>
      terminalValue_runningSup_toReal Y ω
        (fun t => (runningSup_lt_top_of_isCadlag (hYcad ω) t).ne)
    have hintA : HasIntegrableLimit P A := by
      rw [HasIntegrableLimit]
      rw [show terminalValue A = totalSup Y from funext hTV_A]
      exact hSlt
    let ζ : Ω → ℝ := fun ω => (terminalValue Q ω ^ (1 / 2 : ℝ)).toReal
    have hζmeas : Measurable ζ := hTpowmeas.ennreal_toReal
    have hζnonneg : 0 ≤ᵐ[P] ζ := .of_forall fun _ => ENNReal.toReal_nonneg
    have hζ_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (ζ ω) = terminalValue Q ω ^ (1 / 2 : ℝ) := by
      filter_upwards [hTfin] with ω hω
      have hζval : ζ ω = (terminalValue Q ω).toReal ^ (1 / 2 : ℝ) := by
        dsimp [ζ]
        exact (ENNReal.toReal_rpow _ _).symm
      have hT_ofReal : terminalValue Q ω = ENNReal.ofReal ((terminalValue Q ω).toReal) :=
        (ENNReal.ofReal_toReal hω).symm
      calc ENNReal.ofReal (ζ ω)
          = ENNReal.ofReal ((terminalValue Q ω).toReal ^ (1 / 2 : ℝ)) := by rw [hζval]
        _ = ENNReal.ofReal ((terminalValue Q ω).toReal) ^ (1 / 2 : ℝ) :=
              (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)).symm
        _ = terminalValue Q ω ^ (1 / 2 : ℝ) := by rw [← hT_ofReal]
    have hζint : Integrable ζ P := by
      refine ⟨hζmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hEq : ∀ᵐ ω ∂P, ‖ζ ω‖ₑ = terminalValue Q ω ^ (1 / 2 : ℝ) := by
        filter_upwards [hζ_ofReal] with ω hω
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hω
      rw [lintegral_congr_ae hEq]
      exact hThalf
    have hS_toreal_int : Integrable (fun ω => (totalSup Y ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hSmeas.aemeasurable hSlt.ne
    have hA_t_int (t : ℝ≥0) : Integrable (A t) P := by
      refine hS_toreal_int.mono' ((hAad t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
      filter_upwards [hSfin] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.toReal_mono hω ?_
      calc runningSup Y t ω ≤ ⨆ s, runningSup Y s ω := le_iSup (fun s : ℝ≥0 => runningSup Y s ω) t
        _ = totalSup Y ω := (monotone_runningSup_and_iSup_eq Y ω).2
    have hcond : ∀ t : ℝ≥0, ∀ s : Set Ω, MeasurableSet[𝓕 t] s →
        ∫ x in s, ((terminalValue A x).toReal - A t x) ∂P ≤ (c₁ : ℝ) * ∫ x in s, ζ x ∂P := by
      intro t B hB
      let f : Ω → ℝ := fun ω => (totalSup Y ω).toReal - (runningSup Y t ω).toReal
      have hf_int : Integrable f P := hS_toreal_int.sub (hA_t_int t)
      have hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω := by
        filter_upwards [hSfin] with ω hω
        refine sub_nonneg.mpr (ENNReal.toReal_mono hω ?_)
        calc runningSup Y t ω ≤ ⨆ s, runningSup Y s ω := le_iSup (fun s : ℝ≥0 => runningSup Y s ω) t
          _ = totalSup Y ω := (monotone_runningSup_and_iSup_eq Y ω).2
      have hf_le_X : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω) ≤
          totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t : WithTop ℝ≥0)) s ω) ω := by
        filter_upwards [hSfin] with ω hω
        exact ofReal_totalSup_sub_runningSup_le_totalSup_sub_stoppedProcess hYcad t ω hω
      have hT_sub_le : ∀ᵐ ω ∂P, (terminalValue Q ω - ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (ζ ω) := by
        filter_upwards [hζ_ofReal] with ω hω
        rw [hω]
        exact ENNReal.rpow_le_rpow tsub_le_self (by norm_num)
      have h_enn : ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P ≤
          c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
        have hleft : ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P ≤
            ∫⁻ ω in B, totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t : WithTop ℝ≥0)) s ω) ω ∂P :=
          lintegral_mono_ae (ae_restrict_of_ae hf_le_X)
        have hright : ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) ∂P ≤
            ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P :=
          lintegral_mono_ae (ae_restrict_of_ae hT_sub_le)
        have hl := setLIntegral_totalSup_sub_stoppedProcess_le_and_le h𝓕 hone hY (Filter.Eventually.of_forall hYcad) hQ t hB
        calc ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P
            ≤ ∫⁻ ω in B, totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t : WithTop ℝ≥0)) s ω) ω ∂P := hleft
          _ ≤ c₁ * ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) ∂P := hl.1
          _ ≤ c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P :=
              mul_le_mul_right hright _
      have hLHS_ofReal : ENNReal.ofReal (∫ x in B, f x ∂P) =
          ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P := by
        have := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict B) (f := f)
          hf_int.integrableOn (ae_restrict_of_ae hf_nonneg)
        simpa using this
      have hζB_nonneg : 0 ≤ ∫ x in B, ζ x ∂P :=
        integral_nonneg_of_ae (ae_restrict_of_ae hζnonneg)
      have hRHS_ofReal : ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) =
          c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
        have hc₁_nonneg : 0 ≤ (c₁ : ℝ) := by exact_mod_cast hc₁.le
        have h1 : ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) =
            ENNReal.ofReal (c₁ : ℝ) * ENNReal.ofReal (∫ x in B, ζ x ∂P) :=
          ENNReal.ofReal_mul hc₁_nonneg
        have h2 : ENNReal.ofReal (∫ x in B, ζ x ∂P) =
            ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
          have := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict B) (f := ζ)
            hζint.integrableOn (ae_restrict_of_ae hζnonneg)
          simpa using this
        rw [h1, h2]
        simp only [ENNReal.ofReal_coe_nnreal]
      have hreal_ofReal : ENNReal.ofReal (∫ x in B, f x ∂P) ≤
          ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) := by
        rw [hLHS_ofReal, hRHS_ofReal]
        exact h_enn
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hζB_nonneg)).1 hreal_ofReal
      simpa only [f, A, fun ω => hTV_A ω] using hreal
    have hQnonneg : ∀ ω t, 0 ≤ Q t ω := fun ω t => by
      rw [← hQzero ω]
      exact hQmono ω zero_le
    let Bfun : ℝ≥0 → Ω → ℝ := fun t ω => Real.sqrt (Q t ω)
    have hBad : ∀ t, Measurable[𝓕 t] (Bfun t) := fun t =>
      Real.continuous_sqrt.measurable.comp (hQad t)
    have hBrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Bfun t ω := by
      filter_upwards [Filter.Eventually.of_forall hQcad] with ω hQrc
      have h0 := hQrc.isRightContinuous.continuous_comp Real.continuous_sqrt
      convert h0 using 1
      funext s
      rfl
    have hBnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Bfun t ω := .of_forall fun ω t => Real.sqrt_nonneg _
    have hBleζ : ∀ᵐ ω ∂P, ∀ t, Bfun t ω ≤ ζ ω := by
      filter_upwards [hζ_ofReal, hTfin] with ω hω hfin
      intro t
      have hQleT : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t
      have h1 : ENNReal.ofReal (Bfun t ω) ≤ terminalValue Q ω ^ (1 / 2 : ℝ) := by
        dsimp [Bfun]
        rw [ofReal_sqrt_eq_rpow_half]
        exact ENNReal.rpow_le_rpow hQleT (by norm_num)
      rw [← hω] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1
    have hjump : ∀ᵐ ω ∂P, ∀ t, A t ω - leftLimProcess A t ω ≤ Bfun t ω := by
      filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQ] with ω hω
      intro t
      have hJump : pathJump (fun s => Q s ω) t = (pathJump (fun s => Y s ω) t) ^ 2 := by
        have := hω t
        rw [this]
        ring
      exact (runningSup_toReal_sub_leftLim_le_abs_pathJump (hYcad ω) t).trans
        (abs_pathJump_le_sqrt_Q (hQmono ω) (hQzero ω) hJump)
    have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp1.le
    have hgoal := eLpNorm_terminalValue_le_of_setIntegral_le (P := P) (𝓕 := 𝓕)
      h𝓕 hc₁ hAad hAmono hArc hA0 hAnonneg hintA hζnonneg hζint
      hBad hBrc hBnonneg hBleζ hjump hcond hpENN
    have hgoal' : eLpNorm (totalSup Y) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal p * eLpNorm (fun ω => c * ζ ω) (ENNReal.ofReal p) P := by
      have hTV : terminalValue A = totalSup Y := funext hTV_A
      rwa [hTV] at hgoal
    have hmul := lintegral_rpow_le_of_eLpNorm_ennreal_mul_le hSmeas hζmeas hζnonneg hp0 hcnonneg hgoal'
    have hζpow : ∀ᵐ ω ∂P, (ENNReal.ofReal (ζ ω)) ^ p = terminalValue Q ω ^ (p / 2 : ℝ) := by
      filter_upwards [hζ_ofReal] with ω hω
      rw [hω, ← ENNReal.rpow_mul]
      congr 1
      ring
    rw [lintegral_congr_ae hζpow] at hmul
    simpa [c] using hmul
  · have hinf : ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P = ∞ :=
      top_le_iff.mp (not_lt.mp hfinite)
    have hbase : 0 < p * ((c₁ : ℝ) + 1) := by
      have hc1 : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
      positivity
    have hpowpos : 0 < (p * ((c₁ : ℝ) + 1)) ^ p := Real.rpow_pos_of_pos hbase p
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpowpos)]
    exact le_top

/-- For `p > 1`, finiteness of `∫ f^p` implies finiteness of `∫ f`. -/
private lemma lintegral_self_lt_top_of_rpow_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hSmeas : Measurable S) (hS : ∫⁻ ω, S ω ^ p ∂P < ∞) : ∫⁻ ω, S ω ∂P < ∞ := by
  have hle : ∫⁻ ω, S ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, S ω ^ p ∂P := by
    calc ∫⁻ ω, S ω ∂P
        ≤ ∫⁻ ω, (1 + S ω ^ p) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h1 : S ω ≤ 1
          · exact h1.trans (le_add_of_nonneg_right zero_le)
          · have h1' : 1 ≤ S ω := le_of_not_ge h1
            have hpow : S ω ≤ S ω ^ p := by
              simpa using ENNReal.le_rpow_self_of_one_le h1' hp.le
            exact hpow.trans (le_add_of_nonneg_left zero_le)
      _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, S ω ^ p ∂P :=
          lintegral_add_right (fun _ : Ω => (1 : ℝ≥0∞))
            ((ENNReal.continuous_rpow_const (y := p)).measurable.comp hSmeas)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨by simp, hS⟩)

/-- The terminal value of `√Q` is the square root of the terminal value of `Q`. -/
private lemma terminalValue_sqrt_eq_rpow {Ω : Type*} (Q : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    terminalValue (fun t ω => Real.sqrt (Q t ω)) ω = terminalValue Q ω ^ (1 / 2 : ℝ) := by
  unfold terminalValue
  have hfun : (fun t : ℝ≥0 => ENNReal.ofReal (Real.sqrt (Q t ω))) =
      fun t => (ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) := by
    funext t
    rw [ofReal_sqrt_eq_rpow_half]
  rw [hfun]
  exact ((ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)).map_iSup
    (fun t : ℝ≥0 => ENNReal.ofReal (Q t ω))).symm

/-- The second BDG inequality for `p > 1`, obtained from the `p = 1` conditional estimate and
Proposition 10.20. -/
private lemma terminalValue_rpow_half_le_of_conditional {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {c₁ : ℝ≥0} (hc₁ : 0 < c₁)
    (hone : ∀ M Q : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M →
      (∀ᵐ ω ∂P, IsCadlag fun t => M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
      IsOptionalCovariation 𝓕 P M M Q →
      ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ∧
        ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P)
    {Y Q : ℝ≥0 → Ω → ℝ} (hY : IsLocalMartingale 𝓕 P Y)
    (hYad : Adapted 𝓕 Y) (hYcad : ∀ ω, IsCadlag fun t => Y t ω)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hQ : IsOptionalCovariation 𝓕 P Y Y Q) (hQad : Adapted 𝓕 Q)
    (hQcad : ∀ ω, IsCadlag fun t => Q t ω) (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQzero : ∀ ω, Q 0 ω = 0) {p : ℝ} (hp1 : 1 < p) :
    ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P ≤
      ENNReal.ofReal ((2 * p * ((c₁ : ℝ) + 1)) ^ p) * ∫⁻ ω, totalSup Y ω ^ p ∂P := by
  classical
  let c : ℝ := (c₁ : ℝ) + 1
  have hcpos : 0 < c := by
    have : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
    dsimp [c]
    linarith
  have hcnonneg : 0 ≤ c := hcpos.le
  have hp0 : 0 < p := by linarith
  have hQnonneg : ∀ ω t, 0 ≤ Q t ω := fun ω t => by
    rw [← hQzero ω]
    exact hQmono ω zero_le
  have hTmeas : Measurable (terminalValue Q) :=
    Kallenberg.Internal.BrownianCalculus.measurable_terminalValue hQmono fun t => (hQad t).mono (𝓕.le t) le_rfl
  have hSmeas : Measurable (totalSup Y) := measurable_totalSup_of_isCadlag hYad hYcad
  by_cases hfinite : ∫⁻ ω, totalSup Y ω ^ p ∂P < ∞
  · have hSself_lt : ∫⁻ ω, totalSup Y ω ∂P < ∞ :=
      lintegral_self_lt_top_of_rpow_lt_top hp1 hSmeas hfinite
    have hSfin : ∀ᵐ ω ∂P, totalSup Y ω ≠ ∞ :=
      (ae_lt_top hSmeas hSself_lt.ne).mono fun ω hω => ne_of_lt hω
    have h1 := hone Y Q hY (Filter.Eventually.of_forall hYcad) hY0 hQ
    have hThalf : ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
      have hle : ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, totalSup Y ω ∂P := by
        simpa only [ENNReal.rpow_one] using h1.2
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top hSself_lt)
    have hTpowmeas : Measurable fun ω => terminalValue Q ω ^ (1 / 2 : ℝ) :=
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp hTmeas
    have hTfin : ∀ᵐ ω ∂P, terminalValue Q ω ≠ ∞ := by
      have hlt : ∀ᵐ ω ∂P, terminalValue Q ω ^ (1 / 2 : ℝ) < ∞ :=
        ae_lt_top hTpowmeas hThalf.ne
      filter_upwards [hlt] with ω hω
      intro hTtop
      rw [hTtop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hω
      exact (lt_irrefl ∞) hω
    let A : ℝ≥0 → Ω → ℝ := fun t ω => Real.sqrt (Q t ω)
    have hAad : Adapted 𝓕 A := fun t => Real.continuous_sqrt.measurable.comp (hQad t)
    have hAmono : ∀ ω, Monotone fun t => A t ω := fun ω s t hst =>
      Real.sqrt_le_sqrt (hQmono ω hst)
    have hArc : ∀ ω, IsRightContinuous fun t => A t ω := fun ω t => by
      have h0 : ContinuousWithinAt (fun s : ℝ≥0 => Q s ω) (Set.Ioi t) t :=
        (hQcad ω).isRightContinuous t
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 :=
      Filter.Eventually.of_forall fun ω => by simp [A, hQzero ω]
    have hAnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω := .of_forall fun ω t => Real.sqrt_nonneg _
    have hTV_A : ∀ ω, terminalValue A ω = terminalValue Q ω ^ (1 / 2 : ℝ) := fun ω =>
      terminalValue_sqrt_eq_rpow Q ω
    have hTpow_toreal_int : Integrable (fun ω => (terminalValue Q ω ^ (1 / 2 : ℝ)).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hTpowmeas.aemeasurable hThalf.ne
    have hA_t_int (t : ℝ≥0) : Integrable (A t) P := by
      refine hTpow_toreal_int.mono' ((hAad t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
      filter_upwards [hTfin] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hleT : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t
      have h1 : ENNReal.ofReal (A t ω) ≤ terminalValue Q ω ^ (1 / 2 : ℝ) := by
        dsimp [A]
        rw [ofReal_sqrt_eq_rpow_half]
        exact ENNReal.rpow_le_rpow hleT (by norm_num)
      have hTpowlt : terminalValue Q ω ^ (1 / 2 : ℝ) < ∞ := by
        calc terminalValue Q ω ^ (1 / 2 : ℝ)
            = (ENNReal.ofReal ((terminalValue Q ω).toReal)) ^ (1 / 2 : ℝ) := by
                rw [ENNReal.ofReal_toReal hω]
          _ = ENNReal.ofReal ((terminalValue Q ω).toReal ^ (1 / 2 : ℝ)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
          _ < ∞ := ENNReal.ofReal_lt_top
      have h2 : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal ((terminalValue Q ω ^ (1 / 2 : ℝ)).toReal) := by
        rw [← ENNReal.ofReal_toReal hTpowlt.ne] at h1
        exact h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2
    have hintA : HasIntegrableLimit P A := by
      rw [HasIntegrableLimit]
      rw [show terminalValue A = fun ω => terminalValue Q ω ^ (1 / 2 : ℝ) from funext hTV_A]
      exact hThalf
    let ζ : Ω → ℝ := fun ω => 2 * (totalSup Y ω).toReal
    have hζmeas : Measurable ζ := by
      dsimp [ζ]
      exact hSmeas.ennreal_toReal.const_mul 2
    have hζnonneg : 0 ≤ᵐ[P] ζ := .of_forall fun _ => by dsimp [ζ]; positivity
    have hS_toreal_int : Integrable (fun ω => (totalSup Y ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hSmeas.aemeasurable hSself_lt.ne
    have hζint : Integrable ζ P := by
      dsimp [ζ]
      exact hS_toreal_int.const_mul 2
    have hζ_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (ζ ω) = 2 * totalSup Y ω := by
      filter_upwards [hSfin] with ω hω
      dsimp [ζ]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [ENNReal.ofReal_toReal hω]
    have hS_eq_zeta : ∀ᵐ ω ∂P, ENNReal.ofReal (ζ ω) = 2 * totalSup Y ω := hζ_ofReal
    have hcond : ∀ t : ℝ≥0, ∀ s : Set Ω, MeasurableSet[𝓕 t] s →
        ∫ x in s, ((terminalValue A x).toReal - A t x) ∂P ≤ (c₁ : ℝ) * ∫ x in s, ζ x ∂P := by
      intro t B hB
      let f : Ω → ℝ := fun ω => (terminalValue Q ω ^ (1 / 2 : ℝ)).toReal - Real.sqrt (Q t ω)
      have hf_int : Integrable f P := hTpow_toreal_int.sub (hA_t_int t)
      have hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω := by
        filter_upwards [hTfin] with ω hω
        have hleT : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
          le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t
        have h1 : ENNReal.ofReal (Real.sqrt (Q t ω)) ≤ terminalValue Q ω ^ (1 / 2 : ℝ) := by
          rw [ofReal_sqrt_eq_rpow_half]
          exact ENNReal.rpow_le_rpow hleT (by norm_num)
        have h2 : Real.sqrt (Q t ω) ≤ (terminalValue Q ω ^ (1 / 2 : ℝ)).toReal := by
          have hTpowlt : terminalValue Q ω ^ (1 / 2 : ℝ) < ∞ := by
            calc terminalValue Q ω ^ (1 / 2 : ℝ)
                = (ENNReal.ofReal ((terminalValue Q ω).toReal)) ^ (1 / 2 : ℝ) := by
                    rw [ENNReal.ofReal_toReal hω]
              _ = ENNReal.ofReal ((terminalValue Q ω).toReal ^ (1 / 2 : ℝ)) := by
                    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
              _ < ∞ := ENNReal.ofReal_lt_top
          have h3 : ENNReal.ofReal (Real.sqrt (Q t ω)) ≤
              ENNReal.ofReal ((terminalValue Q ω ^ (1 / 2 : ℝ)).toReal) := by
            rw [← ENNReal.ofReal_toReal hTpowlt.ne] at h1
            exact h1
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h3
        simp only [f]
        linarith
      have hf_le_X : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω) ≤
          (terminalValue Q ω - ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) := by
        filter_upwards [hTfin] with ω hω
        have hleT : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
          le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t
        have hval : (terminalValue Q ω ^ (1 / 2 : ℝ)).toReal = (terminalValue Q ω).toReal ^ (1 / 2 : ℝ) := by
          exact (ENNReal.toReal_rpow _ _).symm
        have hAval : Real.sqrt (Q t ω) = Real.sqrt (Q t ω) := rfl
        simp only [f, hval]
        exact ofReal_rpow_half_sub_sqrt_le hω (hQnonneg ω t) hleT
      have hX_le_zeta : ∀ᵐ ω ∂P,
          totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t : WithTop ℝ≥0)) s ω) ω ≤
            ENNReal.ofReal (ζ ω) := by
        filter_upwards [hζ_ofReal] with ω hω
        rw [hω]
        exact totalSup_sub_stoppedProcess_const_le Y t ω
      have h_enn : ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P ≤
          c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
        have hl := setLIntegral_totalSup_sub_stoppedProcess_le_and_le h𝓕 hone hY (Filter.Eventually.of_forall hYcad) hQ t hB
        have hright : ∫⁻ ω in B,
            (terminalValue Q ω - ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) ∂P ≤
            c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
          refine hl.2.trans (mul_le_mul_right ?_ _)
          exact lintegral_mono_ae (ae_restrict_of_ae hX_le_zeta)
        exact (lintegral_mono_ae (ae_restrict_of_ae hf_le_X)).trans hright
      have hLHS_ofReal : ENNReal.ofReal (∫ x in B, f x ∂P) =
          ∫⁻ ω in B, ENNReal.ofReal (f ω) ∂P := by
        have := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict B) (f := f)
          hf_int.integrableOn (ae_restrict_of_ae hf_nonneg)
        simpa using this
      have hζB_nonneg : 0 ≤ ∫ x in B, ζ x ∂P :=
        integral_nonneg_of_ae (ae_restrict_of_ae hζnonneg)
      have hRHS_ofReal : ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) =
          c₁ * ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
        have hc₁_nonneg : 0 ≤ (c₁ : ℝ) := by exact_mod_cast hc₁.le
        have h1 : ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) =
            ENNReal.ofReal (c₁ : ℝ) * ENNReal.ofReal (∫ x in B, ζ x ∂P) :=
          ENNReal.ofReal_mul hc₁_nonneg
        have h2 : ENNReal.ofReal (∫ x in B, ζ x ∂P) =
            ∫⁻ ω in B, ENNReal.ofReal (ζ ω) ∂P := by
          have := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict B) (f := ζ)
            hζint.integrableOn (ae_restrict_of_ae hζnonneg)
          simpa using this
        rw [h1, h2]
        simp only [ENNReal.ofReal_coe_nnreal]
      have hreal_ofReal : ENNReal.ofReal (∫ x in B, f x ∂P) ≤
          ENNReal.ofReal ((c₁ : ℝ) * ∫ x in B, ζ x ∂P) := by
        rw [hLHS_ofReal, hRHS_ofReal]
        exact h_enn
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hζB_nonneg)).1 hreal_ofReal
      have hTV_fun : (fun x => (terminalValue A x).toReal - A t x) = f := by
        funext x
        simp only [f, A]
        rw [hTV_A x]
      rw [hTV_fun]
      exact hreal
    let Bfun : ℝ≥0 → Ω → ℝ := fun t ω => 2 * (runningSup Y t ω).toReal
    have hBad : ∀ t, Measurable[𝓕 t] (Bfun t) := fun t => by
      dsimp [Bfun]
      exact (measurable_runningSup_toReal_of_adapted hYad (fun ω => (hYcad ω).isRightContinuous) t).const_mul 2
    have hBrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Bfun t ω := by
      filter_upwards [Filter.Eventually.of_forall hYcad] with ω hYω
      have h0 := (isRightContinuous_runningSup_toReal hYω).continuous_comp
        (g := fun x : ℝ => 2 * x) (continuous_const.mul continuous_id)
      convert h0 using 1
      funext s
      rfl
    have hBnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Bfun t ω := .of_forall fun ω t => by
      dsimp [Bfun]
      positivity
    have hBleζ : ∀ᵐ ω ∂P, ∀ t, Bfun t ω ≤ ζ ω := by
      filter_upwards [hSfin] with ω hω
      intro t
      have hle : (runningSup Y t ω).toReal ≤ (totalSup Y ω).toReal := by
        refine ENNReal.toReal_mono hω ?_
        calc runningSup Y t ω ≤ ⨆ s, runningSup Y s ω := le_iSup (fun s : ℝ≥0 => runningSup Y s ω) t
          _ = totalSup Y ω := (monotone_runningSup_and_iSup_eq Y ω).2
      dsimp [Bfun, ζ]
      linarith
    have hjump : ∀ᵐ ω ∂P, ∀ t, A t ω - leftLimProcess A t ω ≤ Bfun t ω := by
      filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQ] with ω hω
      intro t
      have hJump : pathJump (fun s => Q s ω) t = (pathJump (fun s => Y s ω) t) ^ 2 := by
        have := hω t
        rw [this]
        ring
      have hsqrt := sqrtQ_sub_leftLim_le_abs_pathJump (hQmono ω) (hQzero ω) (hQcad ω) hJump
      have htwo := abs_pathJump_le_two_mul_runningSup_toReal (hYcad ω) t
      dsimp [A, Bfun]
      exact hsqrt.trans htwo
    have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp1.le
    have hgoal := eLpNorm_terminalValue_le_of_setIntegral_le (P := P) (𝓕 := 𝓕)
      h𝓕 hc₁ hAad hAmono hArc hA0 hAnonneg hintA hζnonneg hζint
      hBad hBrc hBnonneg hBleζ hjump hcond hpENN
    have hgoal' : eLpNorm (fun ω => terminalValue Q ω ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal p * eLpNorm (fun ω => c * ζ ω) (ENNReal.ofReal p) P := by
      have hTV : terminalValue A = fun ω => terminalValue Q ω ^ (1 / 2 : ℝ) := funext hTV_A
      rwa [hTV] at hgoal
    have hmul := lintegral_rpow_le_of_eLpNorm_ennreal_mul_le hTpowmeas hζmeas hζnonneg hp0 hcnonneg hgoal'
    have hTpow : ∀ ω, (terminalValue Q ω ^ (1 / 2 : ℝ)) ^ p = terminalValue Q ω ^ (p / 2 : ℝ) := by
      intro ω
      rw [← ENNReal.rpow_mul]
      congr 1
      ring
    rw [lintegral_congr hTpow] at hmul
    have hζpow : ∀ᵐ ω ∂P, (ENNReal.ofReal (ζ ω)) ^ p =
        ENNReal.ofReal ((2 : ℝ) ^ p) * totalSup Y ω ^ p := by
      filter_upwards [hζ_ofReal] with ω hω
      have h2 : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        exact ENNReal.ofReal_rpow_of_nonneg (x := (2 : ℝ)) (p := p) (by norm_num) hp0.le
      calc (ENNReal.ofReal (ζ ω)) ^ p
          = (2 * totalSup Y ω) ^ p := by rw [hω]
        _ = (2 : ℝ≥0∞) ^ p * totalSup Y ω ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = ENNReal.ofReal ((2 : ℝ) ^ p) * totalSup Y ω ^ p := by rw [h2]
    rw [lintegral_congr_ae hζpow, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul
    have hconst : ENNReal.ofReal (p * c) ^ p * ENNReal.ofReal ((2 : ℝ) ^ p) =
        ENNReal.ofReal ((2 * p * ((c₁ : ℝ) + 1)) ^ p) := by
      have hpcle : 0 ≤ p * c := mul_nonneg hp0.le hcnonneg
      rw [ENNReal.ofReal_rpow_of_nonneg (x := p * c) (p := p) hpcle hp0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpcle p)]
      congr 1
      have hprod : (p * c) ^ p * (2 : ℝ) ^ p = (2 * (p * c)) ^ p := by
        rw [mul_comm ((p * c) ^ p) ((2 : ℝ) ^ p),
          ← Real.mul_rpow (x := (2 : ℝ)) (y := p * c) (z := p) (by norm_num) hpcle]
      rw [hprod]
      congr 1
      dsimp [c]
      ring
    -- hmul has ENNReal.ofReal ((p * c) ^ p) * (ENNReal.ofReal (2 ^ p) * ∫ S^p)
    have hmul' : ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P ≤
        ENNReal.ofReal ((p * c) ^ p) * (ENNReal.ofReal ((2 : ℝ) ^ p) *
          ∫⁻ ω, totalSup Y ω ^ p ∂P) := hmul
    calc ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P
        ≤ ENNReal.ofReal ((p * c) ^ p) * (ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∫⁻ ω, totalSup Y ω ^ p ∂P) := hmul'
      _ = (ENNReal.ofReal (p * c) ^ p * ENNReal.ofReal ((2 : ℝ) ^ p)) *
            ∫⁻ ω, totalSup Y ω ^ p ∂P := by
          have hpcle : 0 ≤ p * c := mul_nonneg hp0.le hcnonneg
          have hbase : ENNReal.ofReal ((p * c) ^ p) = ENNReal.ofReal (p * c) ^ p := by
            rw [ENNReal.ofReal_rpow_of_nonneg hpcle hp0.le]
          rw [hbase, ← mul_assoc]
      _ = ENNReal.ofReal ((2 * p * ((c₁ : ℝ) + 1)) ^ p) *
            ∫⁻ ω, totalSup Y ω ^ p ∂P := by
          rw [hconst]
  · have hinf : ∫⁻ ω, totalSup Y ω ^ p ∂P = ∞ :=
      top_le_iff.mp (not_lt.mp hfinite)
    have hbase : 0 < 2 * p * ((c₁ : ℝ) + 1) := by
      have hc1 : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
      positivity
    have hpowpos : 0 < (2 * p * ((c₁ : ℝ) + 1)) ^ p := Real.rpow_pos_of_pos hbase p
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpowpos)]
    exact le_top

/-- [kallenberg2021], Theorem 20.12 (Burkholder, Davis, Gundy): for every `p ≥ 1` there is a
constant `c`, depending on `p` only, such that for every regular local martingale `M` starting at
`0`, with `Q = [M]`, `E M*^p ≤ c E [M]_∞^{p/2}` and `E [M]_∞^{p/2} ≤ c E M*^p`. The expectations are
in `[0, ∞]`. -/
theorem exists_lintegral_totalSup_rpow_le_optionalCovariation {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t => M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
        IsOptionalCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ∧
            ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ c * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := exists_lintegral_totalSup_rpow_one_le_optionalCovariation
  rcases eq_or_lt_of_le hp with rfl | hp1
  · refine ⟨c₁, hc₁pos, fun Ω m P _ 𝓕 _ h𝓕 M Q hM hcad h0 hQ => ?_⟩
    simpa using hc₁ Ω m P 𝓕 h𝓕 M Q hM hcad h0 hQ
  · have hp0 : 0 < p := by linarith
    have hc1real : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁pos
    let K : ℝ := 2 * p * ((c₁ : ℝ) + 1)
    have hKpos : 0 < K := by
      dsimp [K]
      positivity
    let c : ℝ≥0 := Real.toNNReal (K ^ p)
    have hcpos : 0 < c := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hKpos p)
    have hc_coe : (c : ℝ≥0∞) = ENNReal.ofReal (K ^ p) := by
      dsimp [c]
      rfl
    refine ⟨c, hcpos, fun Ω m P _ 𝓕 _ h𝓕 M Q hM hcad h0 hQ => ?_⟩
    have hMad : Adapted 𝓕 M := hM.stronglyAdapted.adapted
    obtain ⟨Y, hYad, hYcad, hMY⟩ :=
      exists_adapted_isCadlag_indistinguishable h𝓕 hMad hcad
    have hYlm : IsLocalMartingale 𝓕 P Y :=
      IsLocalMartingale.congr_indistinguishable h𝓕 hM hMY
    have hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
      filter_upwards [h0, hMY] with ω h0ω hω
      rw [← hω 0]
      exact h0ω
    have hS_eq : ∀ᵐ ω ∂P, totalSup M ω = totalSup Y ω := by
      filter_upwards [hMY] with ω hω
      unfold totalSup
      exact iSup_congr fun t => by rw [hω t]
    have hQY : IsOptionalCovariation 𝓕 P Y Y Q :=
      IsOptionalCovariation.congr h𝓕 hQ hMY hMY (Indistinguishable.refl P Q)
    have hYsem : IsSemimartingale 𝓕 P Y :=
      (isSemimartingale_of_isOptionalCovariation hQY).1
    obtain ⟨Q', hQ'cov, hQQ', hQ'ad, hQ'cad, hQ'mono, hQ'zero⟩ :=
      exists_isOptionalCovariation_and_path_props h𝓕 hYsem hQY
    have hTVQ_eq : ∀ᵐ ω ∂P, terminalValue Q ω = terminalValue Q' ω := by
      filter_upwards [hQQ'] with ω hω
      unfold terminalValue
      exact iSup_congr fun t => by rw [hω t]
    have hone : ∀ M Q : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, IsCadlag fun t => M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
        IsOptionalCovariation 𝓕 P M M Q →
        ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ∧
          ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P :=
      fun M Q hM hcad h0 hQ => hc₁ Ω m P 𝓕 h𝓕 M Q hM hcad h0 hQ
    have hfirst := totalSup_rpow_le_of_conditional h𝓕 hc₁pos hone hYlm hYad hYcad hY0
      hQ'cov hQ'ad hQ'cad hQ'mono hQ'zero hp1
    have hsecond := terminalValue_rpow_half_le_of_conditional h𝓕 hc₁pos hone hYlm hYad hYcad hY0
      hQ'cov hQ'ad hQ'cad hQ'mono hQ'zero hp1
    have hK1_le : p * ((c₁ : ℝ) + 1) ≤ K := by
      dsimp [K]
      have hp0le : 0 ≤ p := hp0.le
      have hc1le : 0 ≤ (c₁ : ℝ) + 1 := by positivity
      nlinarith
    have hK1_nonneg : 0 ≤ p * ((c₁ : ℝ) + 1) := by positivity
    have hKpow_le : (p * ((c₁ : ℝ) + 1)) ^ p ≤ K ^ p :=
      Real.rpow_le_rpow hK1_nonneg hK1_le hp0.le
    have hconst_le : ENNReal.ofReal ((p * ((c₁ : ℝ) + 1)) ^ p) ≤ ENNReal.ofReal (K ^ p) :=
      ENNReal.ofReal_le_ofReal hKpow_le
    have hQ'_to_Q : ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P =
        ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hTVQ_eq] with ω hω
      rw [hω]
    have hQ_to_Q' : ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P =
        ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P := hQ'_to_Q.symm
    have hM_to_Y : ∫⁻ ω, totalSup M ω ^ p ∂P = ∫⁻ ω, totalSup Y ω ^ p ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hS_eq] with ω hω
      rw [hω]
    have hY_to_M : ∫⁻ ω, totalSup Y ω ^ p ∂P = ∫⁻ ω, totalSup M ω ^ p ∂P := hM_to_Y.symm
    constructor
    · calc ∫⁻ ω, totalSup M ω ^ p ∂P
          = ∫⁻ ω, totalSup Y ω ^ p ∂P := hM_to_Y
        _ ≤ ENNReal.ofReal ((p * ((c₁ : ℝ) + 1)) ^ p) *
              ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P := hfirst
        _ ≤ ENNReal.ofReal (K ^ p) *
              ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P :=
              mul_le_mul_left hconst_le _
        _ = (c : ℝ≥0∞) * ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P := by rw [hc_coe]
        _ = (c : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P := by rw [hQ'_to_Q]
    · calc ∫⁻ ω, terminalValue Q ω ^ (p / 2 : ℝ) ∂P
          = ∫⁻ ω, terminalValue Q' ω ^ (p / 2 : ℝ) ∂P := hQ_to_Q'
        _ ≤ ENNReal.ofReal (K ^ p) * ∫⁻ ω, totalSup Y ω ^ p ∂P := hsecond
        _ = (c : ℝ≥0∞) * ∫⁻ ω, totalSup Y ω ^ p ∂P := by rw [hc_coe]
        _ = (c : ℝ≥0∞) * ∫⁻ ω, totalSup M ω ^ p ∂P := by rw [hY_to_M]

end Kallenberg.Internal.Semimartingales
