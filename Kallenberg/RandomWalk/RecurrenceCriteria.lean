/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.Internal.RandomWalk.LowDimension
public import Kallenberg.Internal.RandomWalk.CharFunCriteria
public import Kallenberg.Internal.RandomWalk.EffectiveDimension

/-! # Criteria of recurrence and transience

[kallenberg2021], 12.2 and 12.4 to 12.8.

The integrals of the real part of `1 / (1 - r φ)` are lower Lebesgue integrals, with values in
`[0, ∞]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

/-- Check of `effectiveDim`: a linear subspace carries `μ` iff it contains the span of the support
of `μ`. So the effective dimension is the least dimension of a linear subspace that carries `μ`. -/
theorem measure_compl_submodule_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] (V : Submodule ℝ E) :
    μ (V : Set E)ᶜ = 0 ↔ Submodule.span ℝ μ.support ≤ V := by
  exact Kallenberg.Internal.RandomWalk.measure_compl_submodule_eq_zero_iff μ V

/-- Check of `effectiveDim`: it is `0` exactly for the walk that stays at `0`. -/
theorem effectiveDim_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] :
    μ.effectiveDim = 0 ↔ μ = Measure.dirac 0 := by
  exact Kallenberg.Internal.RandomWalk.effectiveDim_eq_zero_iff μ

/-- Check for the integrand of [kallenberg2021], formula (1): for `0 < r < 1`, the real part of
`1 / (1 - r μ̂)` is nonnegative and at most `1 / (1 - r)`. So its integral over a ball is finite for
each `r`, and `ENNReal.ofReal` loses nothing. -/
theorem re_one_div_one_sub_mul_charFun_mem_Icc (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : E) :
    (1 / (1 - r * charFun μ t)).re ∈ Set.Icc 0 (1 / (1 - r)) := by
  exact Kallenberg.Internal.RandomWalk.re_one_div_one_sub_mul_charFun_mem_Icc μ hr t

/-- Check for [kallenberg2021], formula (1): the integral in `[0, ∞]` is the ordinary integral. -/
theorem lintegral_re_one_div_eq_ofReal_integral (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) :
    ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re =
      ENNReal.ofReal (∫ t in Metric.ball (0 : E) ε, (1 / (1 - r * charFun μ t)).re) := by
  exact Kallenberg.Internal.RandomWalk.lintegral_re_one_div_eq_ofReal_integral μ hr ε

/-- The set where the characteristic function is `1` has Lebesgue measure `0`, except for the walk
that stays at `0`, where it is the whole space. So the value of the integrands of 12.7 on this set
only matters for that walk. -/
theorem volume_charFun_eq_one_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] :
    volume {t : E | charFun μ t = 1} = 0 ↔ μ ≠ Measure.dirac 0 := by
  exact Kallenberg.Internal.RandomWalk.volume_charFun_eq_one_eq_zero_iff μ

/-- Check of `extendedReInv`: at `1 - z`, with `|z| ≤ 1`, it is the limit of the real part of
`1 / (1 - r z)` as `r` increases to `1`, also for `z = 1`. -/
theorem tendsto_ofReal_re_one_div_one_sub_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (1 / (1 - r * z)).re) (𝓝[<] 1) (𝓝 (extendedReInv (1 - z))) := by
  exact Kallenberg.Internal.RandomWalk.tendsto_ofReal_re_one_div_one_sub_mul hz

/-- Check of the conventions in 12.7: for the walk that stays at `0`, which is recurrent, both
integrals are infinite. So part (i) applies to it and part (ii) does not. -/
theorem lintegral_charFun_dirac_zero_eq_top {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in Metric.ball (0 : E) ε, extendedReInv (1 - charFun (Measure.dirac (0 : E)) t)) = ∞ ∧
      (∫⁻ t in Metric.ball (0 : E) ε,
        (ENNReal.ofReal (1 - (charFun (Measure.dirac (0 : E)) t).re))⁻¹) = ∞ := by
  exact Kallenberg.Internal.RandomWalk.lintegral_charFun_dirac_zero_eq_top hε

omit [IsProbabilityMeasure P] in
/-- The condition `E ξ ∈ (0, ∞]` for a real variable: the integral of the negative part is less than
the integral of the positive part, in `[0, ∞]`. It means that `ξ` is integrable with positive mean,
or that its negative part is integrable and its positive part is not. -/
theorem lintegral_neg_lt_lintegral_pos_iff {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) :
    ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P < ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P ↔
      (Integrable ξ P ∧ 0 < ∫ ω, ξ ω ∂P) ∨
        (∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P < ∞ ∧ ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P = ∞) := by
  exact Kallenberg.Internal.RandomWalk.lintegral_neg_lt_lintegral_pos_iff hξ

end Checks

/-! ### 12.1 to 12.8 -/

section Items

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

/-- [kallenberg2021], Theorem 12.2, `d = 1`: a random walk in `ℝ` with `X n / n → 0` in probability
is recurrent. -/
theorem isRecurrentWalk_of_tendstoInMeasure_div {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P)
    (hlim : TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω / n) atTop fun _ ↦ 0) : IsRecurrentWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_of_tendstoInMeasure_div hX hlim

/-- [kallenberg2021], Theorem 12.2, `d = 2`: a random walk in `ℝ²` whose steps have mean zero and a
finite second moment is recurrent. -/
theorem isRecurrentWalk_of_integral_eq_zero_of_integrable_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsRandomWalk X P) (hmean : ∫ ω, X 1 ω ∂P = 0) (hsq : Integrable (fun ω ↦ ‖X 1 ω‖ ^ 2) P) :
    IsRecurrentWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_of_integral_eq_zero_of_integrable_sq hX hmean hsq

/-- [kallenberg2021], after Theorem 12.2: in dimension one, the condition `X n / n → 0` in
probability holds when the steps are integrable with mean zero, and the walk is then recurrent. -/
theorem tendstoInMeasure_div_and_isRecurrentWalk_of_integral_eq_zero {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) (hint : Integrable (X 1) P) (hmean : ∫ ω, X 1 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω / n) atTop (fun _ ↦ 0) ∧ IsRecurrentWalk X P := by
  exact Kallenberg.Internal.RandomWalk.tendstoInMeasure_div_and_isRecurrentWalk_of_integral_eq_zero hX hint hmean

/-- [kallenberg2021], after Theorem 12.2: in dimension one, if the mean of the steps is in `(0, ∞]`,
then `X n → ∞` almost surely, and the walk is transient. The hypothesis is explained by
`lintegral_neg_lt_lintegral_pos_iff`. -/
theorem ae_tendsto_atTop_and_isTransientWalk_of_mean_pos {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P)
    (hmean : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧ IsTransientWalk X P := by
  exact Kallenberg.Internal.RandomWalk.ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hX hmean

/-- [kallenberg2021], Theorem 12.4: for any fixed `ε > 0`, a random walk with step law `μ` is
recurrent iff the integrals over the ball `B_ε` of the real part of `1 / (1 - r μ̂)`, for
`0 < r < 1`, are unbounded. -/
theorem isRecurrentWalk_iff_iSup_lintegral_eq_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε) :
    IsRecurrentWalk X P ↔
      (⨆ r ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re) = ∞ := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_iff_iSup_lintegral_eq_top hX hμ hε

/-- [kallenberg2021], after Theorem 12.4: if the step law `μ` is symmetric, then `μ̂` is real, and
the walk is recurrent iff the integral of `1 / (1 - μ̂)` over the ball `B_ε` is infinite. The
integrand is `∞` where `μ̂ = 1`. -/
theorem charFun_im_eq_zero_and_isRecurrentWalk_iff_of_symmetric {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {ε : ℝ} (hε : 0 < ε) :
    (∀ t, (charFun μ t).im = 0) ∧
      (IsRecurrentWalk X P ↔
        (∫⁻ t in Metric.ball (0 : E) ε, (ENNReal.ofReal (1 - (charFun μ t).re))⁻¹) = ∞) := by
  exact Kallenberg.Internal.RandomWalk.charFun_im_eq_zero_and_isRecurrentWalk_iff_of_symmetric hX hμ hsymm hε

/-- [kallenberg2021], Lemma 12.5: `∫ μ̂ dν = ∫ ν̂ dμ` for two probability measures. Both integrands
are integrable. -/
theorem integral_charFun_comm (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (charFun μ) ν ∧ Integrable (charFun ν) μ ∧ ∫ t, charFun μ t ∂ν = ∫ t, charFun ν t ∂μ := by
  exact Kallenberg.Internal.RandomWalk.integral_charFun_comm μ ν

/-- [kallenberg2021], Corollary 12.6: if a random walk `X` is recurrent and `X'` is an independent
copy of `X`, then the symmetrization `X - X'` is recurrent. -/
theorem isRecurrentWalk_sub_of_isRecurrentWalk {X' : ℕ → Ω → E} (hX : IsRandomWalk X P)
    (hcopy : IdentDistrib (fun ω n ↦ X' n ω) (fun ω n ↦ X n ω) P P)
    (hindep : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P) (hrec : IsRecurrentWalk X P) :
    IsRecurrentWalk (fun n ω ↦ X n ω - X' n ω) P := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_sub_of_isRecurrentWalk hX hcopy hindep hrec

/-- [kallenberg2021], Corollary 12.7 (i): if, for some `ε > 0`, the integral over `B_ε` of the real
part of `1 / (1 - μ̂)` is infinite, then the walk is recurrent. The integrand is `∞` where `μ̂ = 1`.
-/
theorem isRecurrentWalk_of_lintegral_extendedReInv_eq_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ t in Metric.ball (0 : E) ε, extendedReInv (1 - charFun μ t)) = ∞) : IsRecurrentWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_of_lintegral_extendedReInv_eq_top hX hμ hε h

/-- [kallenberg2021], Corollary 12.7 (ii): if, for some `ε > 0`, the integral over `B_ε` of
`1 / (1 - re μ̂)` is finite, then the walk is transient. The integrand is `∞` where `μ̂ = 1`. -/
theorem isTransientWalk_of_lintegral_inv_lt_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ t in Metric.ball (0 : E) ε, (ENNReal.ofReal (1 - (charFun μ t).re))⁻¹) < ∞) :
    IsTransientWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isTransientWalk_of_lintegral_inv_lt_top hX hμ hε h

/-- [kallenberg2021], Theorem 12.8: a random walk in `ℝᵈ` of effective dimension `d ≥ 3` is
transient. -/
theorem isTransientWalk_of_effectiveDim_eq {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRandomWalk X P) (hdim : (P.map (X 1)).effectiveDim = d) (hd : 3 ≤ d) : IsTransientWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isTransientWalk_of_effectiveDim_eq hX hdim hd

/-- [kallenberg2021], Theorem 12.8, for a walk in a space of any larger dimension: effective
dimension at least `3` gives transience. -/
theorem isTransientWalk_of_three_le_effectiveDim (hX : IsRandomWalk X P)
    (hdim : 3 ≤ (P.map (X 1)).effectiveDim) : IsTransientWalk X P := by
  exact Kallenberg.Internal.RandomWalk.isTransientWalk_of_three_le_effectiveDim hX hdim

end Items

end Kallenberg

