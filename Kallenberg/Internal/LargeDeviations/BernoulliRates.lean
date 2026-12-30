/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Auxiliary results: Bernoulli laws

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The exponential integral of the law of a Bernoulli variable taking values `0` and `1`, with
`P {ξ = 1} = p`, is `1 - p + p exp u`. -/
private lemma lintegral_exp_mul_map_eq_of_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hξ01 : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : P {ω | ξ ω = 1} = ENNReal.ofReal p) (u : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (u * y)) ∂(P.map ξ) =
      ENNReal.ofReal (1 - p + p * Real.exp u) := by
  have hf : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (u * y))) (P.map ξ) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)) |>.aemeasurable
  rw [lintegral_map' hf hξ]
  set A : Set Ω := {ω | ξ ω = 1} with hAdef
  have hA : NullMeasurableSet A P := hξ.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hAint : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P =
      ENNReal.ofReal (Real.exp u) * P A := by
    rw [setLIntegral_congr_fun₀ hA (fun ω hω => by rw [hω, mul_one]), setLIntegral_const]
  have hAcint : ∫⁻ ω in Aᶜ, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P = P Aᶜ := by
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun_ae₀ hA.compl ?_
    filter_upwards [hξ01] with ω hω hmem
    have h0 : ξ ω = 0 := by
      rcases hω with h0 | h1
      · exact h0
      · exact absurd h1 hmem
    simp [h0]
  have hAc : P Aᶜ = ENNReal.ofReal (1 - p) := by
    rw [measure_compl₀ hA (by simp), measure_univ, hp]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0.le]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P
      = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P +
          ∫⁻ ω in Aᶜ, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P :=
        (lintegral_add_compl₀ _ hA).symm
    _ = ENNReal.ofReal (Real.exp u) * P A + P Aᶜ := by rw [hAint, hAcint]
    _ = ENNReal.ofReal (Real.exp u) * ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
        rw [show P A = ENNReal.ofReal p from hp, hAc]
    _ = ENNReal.ofReal (1 - p + p * Real.exp u) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos u).le,
          ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos u).le hp0.le) (sub_nonneg.mpr hp1.le)]
        congr 1
        ring

/-- The cumulant function of the Bernoulli law taking values `0` and `1`, with `P {ξ = 1} = p`,
is `u ↦ log (1 - p + p exp u)`. -/
private lemma cumulantFunction_map_eq_of_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hξ01 : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : P {ω | ξ ω = 1} = ENNReal.ofReal p) (u : ℝ) :
    cumulantFunction (P.map ξ) u = (Real.log (1 - p + p * Real.exp u) : EReal) := by
  unfold cumulantFunction cumulantFunctional
  simp only [Real.inner_apply]
  rw [lintegral_exp_mul_map_eq_of_eq_zero_or_one hξ hξ01 hp0 hp1 hp u]
  have hpos : 0 < 1 - p + p * Real.exp u := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  rw [ENNReal.log_ofReal_of_pos hpos]

/-- The Legendre transform of the Bernoulli law is the supremum of
`u x - log (1 - p + p exp u)`. -/
private lemma cumulantTransform_map_eq_iSup_of_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P)
    (hξ01 : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : P {ω | ξ ω = 1} = ENNReal.ofReal p) (x : ℝ) :
    cumulantTransform (P.map ξ) x =
      ⨆ u : ℝ, ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) := by
  unfold cumulantTransform legendreFenchel
  simp only [Real.inner_apply]
  refine iSup_congr fun u => ?_
  rw [cumulantFunction_map_eq_of_eq_zero_or_one hξ hξ01 hp0 hp1 hp u]

/-- Upper bound for the Legendre transform of the Bernoulli law on `(0, 1)`. -/
private lemma bernoulli_log_mgf_interior_le {p x u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    u * x - Real.log (1 - p + p * Real.exp u) ≤
      x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let a : ℝ := p * Real.exp u / x
  let b : ℝ := (1 - p) / (1 - x)
  have ha : a ∈ Set.Ioi (0 : ℝ) := by
    change 0 < a
    dsimp only [a]
    positivity
  have hb : b ∈ Set.Ioi (0 : ℝ) := by
    change 0 < b
    dsimp only [b]
    positivity
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 ha hb hx0.le h1x.le
    (by ring : x + (1 - x) = (1 : ℝ))
  simp only [smul_eq_mul] at hconc
  have harg : x * a + (1 - x) * b = 1 - p + p * Real.exp u := by
    dsimp only [a, b]
    field_simp [hx0.ne', h1x.ne']
    ring
  rw [harg] at hconc
  have hlog1 : Real.log a = Real.log p + u - Real.log x := by
    dsimp only [a]
    rw [Real.log_div (mul_ne_zero hp0.ne' (Real.exp_pos u).ne') hx0.ne',
      Real.log_mul hp0.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hlog2 : Real.log b = Real.log (1 - p) - Real.log (1 - x) := by
    dsimp only [b]
    rw [Real.log_div h1p.ne' h1x.ne']
  have hlog3 : Real.log (x / p) = Real.log x - Real.log p := Real.log_div hx0.ne' hp0.ne'
  have hlog4 : Real.log ((1 - x) / (1 - p)) = Real.log (1 - x) - Real.log (1 - p) :=
    Real.log_div h1x.ne' h1p.ne'
  rw [hlog1, hlog2] at hconc
  rw [hlog3, hlog4]
  linarith

/-- Upper bound for the Legendre transform of the Bernoulli law at `0`. -/
private lemma bernoulli_log_mgf_zero_le {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    u * 0 - Real.log (1 - p + p * Real.exp u) ≤
      0 * Real.log (0 / p) + (1 - 0) * Real.log ((1 - 0) / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hge : 1 - p ≤ 1 - p + p * Real.exp u := by
    have : 0 ≤ p * Real.exp u := mul_nonneg hp0.le (Real.exp_pos u).le
    linarith
  have hlog : Real.log (1 - p) ≤ Real.log (1 - p + p * Real.exp u) :=
    Real.log_le_log h1p hge
  have hcalc : u * 0 - Real.log (1 - p + p * Real.exp u) ≤ -Real.log (1 - p) := by
    rw [mul_zero, zero_sub]
    linarith
  have hrhs : 0 * Real.log (0 / p) + (1 - 0) * Real.log ((1 - 0) / (1 - p)) =
      -Real.log (1 - p) := by
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, one_mul]
    rw [Real.log_div one_ne_zero h1p.ne']
    simp
  rw [hrhs]
  exact hcalc

/-- Upper bound for the Legendre transform of the Bernoulli law at `1`. -/
private lemma bernoulli_log_mgf_one_le {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    u * 1 - Real.log (1 - p + p * Real.exp u) ≤
      1 * Real.log (1 / p) + (1 - 1) * Real.log ((1 - 1) / (1 - p)) := by
  have hpos : 0 < 1 - p + p * Real.exp u := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hge : p * Real.exp u ≤ 1 - p + p * Real.exp u := by
    have : 0 ≤ 1 - p := (sub_pos.mpr hp1).le
    linarith
  have hlog : Real.log (p * Real.exp u) ≤ Real.log (1 - p + p * Real.exp u) :=
    Real.log_le_log (by positivity) hge
  rw [Real.log_mul hp0.ne' (Real.exp_pos u).ne', Real.log_exp] at hlog
  have hcalc : u * 1 - Real.log (1 - p + p * Real.exp u) ≤ -Real.log p := by
    linarith
  have hrhs : 1 * Real.log (1 / p) + (1 - 1) * Real.log ((1 - 1) / (1 - p)) =
      -Real.log p := by
    rw [Real.log_div one_ne_zero hp0.ne', Real.log_one]
    ring
  rw [hrhs]
  exact hcalc

/-- Upper bound for the Legendre transform of the Bernoulli law on `[0, 1]`. -/
private lemma bernoulli_log_mgf_le {p x u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    u * x - Real.log (1 - p + p * Real.exp u) ≤
      x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
  rcases lt_or_eq_of_le hx0 with hxpos | rfl
  · rcases lt_or_eq_of_le hx1 with hxlt1 | rfl
    · exact bernoulli_log_mgf_interior_le hp0 hp1 hxpos hxlt1
    · simpa using bernoulli_log_mgf_one_le (p := p) (u := u) hp0 hp1
  · simpa using bernoulli_log_mgf_zero_le (p := p) (u := u) hp0 hp1

/-- Equality in the Legendre transform of the Bernoulli law at an interior point `0 < x < 1`. -/
private lemma bernoulli_log_mgf_eq_interior {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ u : ℝ, u * x - Real.log (1 - p + p * Real.exp u) =
      x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let u₀ : ℝ := Real.log (x * (1 - p) / (p * (1 - x)))
  refine ⟨u₀, ?_⟩
  have hq : 0 < x * (1 - p) / (p * (1 - x)) := by positivity
  have hexp : Real.exp u₀ = x * (1 - p) / (p * (1 - x)) := Real.exp_log hq
  have hsum : 1 - p + p * Real.exp u₀ = (1 - p) / (1 - x) := by
    rw [hexp]
    field_simp [hp0.ne', h1x.ne', hx0.ne']
    ring
  have hlogsum : Real.log (1 - p + p * Real.exp u₀) = Real.log ((1 - p) / (1 - x)) := by
    rw [hsum]
  have hlogratio : Real.log ((1 - p) / (1 - x)) = Real.log (1 - p) - Real.log (1 - x) :=
    Real.log_div h1p.ne' h1x.ne'
  have hlogratio' : Real.log (1 - p) - Real.log (1 - x) =
      -Real.log ((1 - x) / (1 - p)) := by
    rw [Real.log_div h1x.ne' h1p.ne']
    ring
  have hlogq : Real.log (x * (1 - p) / (p * (1 - x))) =
      Real.log (x / p) - Real.log ((1 - x) / (1 - p)) := by
    rw [Real.log_div (mul_pos hx0 h1p).ne' (mul_pos hp0 h1x).ne']
    rw [Real.log_mul hx0.ne' h1p.ne', Real.log_mul hp0.ne' h1x.ne']
    rw [Real.log_div hx0.ne' hp0.ne', Real.log_div h1x.ne' h1p.ne']
    ring
  rw [hlogsum, hlogratio, hlogratio']
  dsimp only [u₀]
  rw [hlogq]
  ring

/-- As `u → -∞`, the value at `x = 0` of the Legendre objective tends to
`-log (1 - p)`. -/
private lemma bernoulli_tendsto_zero_atBot {p : ℝ} (hp1 : p < 1) :
    Tendsto (fun u : ℝ => ((u * 0 : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal))
      atBot (𝓝 ((-Real.log (1 - p) : ℝ) : EReal)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbase : Tendsto (fun u : ℝ => 1 - p + p * Real.exp u) atBot (𝓝 (1 - p)) := by
    have hexp : Tendsto (fun u : ℝ => p * Real.exp u) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul Real.tendsto_exp_atBot)
    simpa using hexp.const_add (1 - p)
  have hlog : Tendsto (fun u : ℝ => Real.log (1 - p + p * Real.exp u)) atBot
      (𝓝 (Real.log (1 - p))) :=
    (Real.continuousAt_log h1p.ne').tendsto.comp hbase
  have hreal : Tendsto (fun u : ℝ => u * 0 - Real.log (1 - p + p * Real.exp u)) atBot
      (𝓝 (-Real.log (1 - p))) := by
    simpa [mul_zero, zero_sub] using hlog.neg
  have hcoe : Tendsto
      (fun u : ℝ => ((u * 0 - Real.log (1 - p + p * Real.exp u) : ℝ) : EReal)) atBot
      (𝓝 ((-Real.log (1 - p) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto (-Real.log (1 - p))).comp hreal
  simpa only [EReal.coe_sub] using hcoe

/-- As `u → ∞`, the value at `x = 1` of the Legendre objective tends to `-log p`. -/
private lemma bernoulli_tendsto_one_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun u : ℝ => ((u * 1 : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal))
      atTop (𝓝 ((-Real.log p : ℝ) : EReal)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hfun_eq : (fun u : ℝ => u * 1 - Real.log (1 - p + p * Real.exp u)) =
      (fun u : ℝ => -Real.log ((1 - p) * Real.exp (-u) + p)) := by
    ext u
    have hpos : 0 < 1 - p + p * Real.exp u := by positivity
    have hexp : 0 < Real.exp u := Real.exp_pos u
    have harg : (1 - p + p * Real.exp u) / Real.exp u = (1 - p) * Real.exp (-u) + p := by
      rw [Real.exp_neg]
      field_simp [hexp.ne']
    calc u * 1 - Real.log (1 - p + p * Real.exp u)
        = -(Real.log (1 - p + p * Real.exp u) - u) := by ring
      _ = -(Real.log (1 - p + p * Real.exp u) - Real.log (Real.exp u)) := by rw [Real.log_exp]
      _ = -(Real.log ((1 - p + p * Real.exp u) / Real.exp u)) := by
            rw [Real.log_div hpos.ne' hexp.ne']
      _ = -(Real.log ((1 - p) * Real.exp (-u) + p)) := by rw [harg]
  have hbase : Tendsto (fun u : ℝ => (1 - p) * Real.exp (-u) + p) atTop (𝓝 p) := by
    have hexp : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hmul : Tendsto (fun u : ℝ => (1 - p) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hexp)
    simpa using hmul.add tendsto_const_nhds
  have hlog : Tendsto (fun u : ℝ => Real.log ((1 - p) * Real.exp (-u) + p)) atTop
      (𝓝 (Real.log p)) :=
    (Real.continuousAt_log hp0.ne').tendsto.comp hbase
  have hreal : Tendsto (fun u : ℝ => u * 1 - Real.log (1 - p + p * Real.exp u)) atTop
      (𝓝 (-Real.log p)) := by
    rw [hfun_eq]
    exact hlog.neg
  have hcoe : Tendsto
      (fun u : ℝ => ((u * 1 - Real.log (1 - p + p * Real.exp u) : ℝ) : EReal)) atTop
      (𝓝 ((-Real.log p : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto (-Real.log p)).comp hreal
  simpa only [EReal.coe_sub] using hcoe

/-- For `x > 1`, the Legendre objective is unbounded above. -/
private lemma bernoulli_exists_lt_of_one_lt {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx1 : 1 < x) :
    ∃ u : ℝ, y < u * x - Real.log (1 - p + p * Real.exp u) := by
  have h1p : 0 ≤ 1 - p := (sub_pos.mpr hp1).le
  let u : ℝ := max 0 ((y + 1) / (x - 1))
  refine ⟨u, ?_⟩
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu_ge : (y + 1) / (x - 1) ≤ u := le_max_right _ _
  have hx1pos : 0 < x - 1 := sub_pos.mpr hx1
  have hle : 1 - p + p * Real.exp u ≤ Real.exp u := by
    have he : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have h1p_le : 1 - p ≤ (1 - p) * Real.exp u := by
      calc 1 - p = (1 - p) * 1 := (mul_one _).symm
        _ ≤ (1 - p) * Real.exp u := mul_le_mul_of_nonneg_left he h1p
    have hpl : p ≤ p * Real.exp u := by
      calc p = p * 1 := (mul_one _).symm
        _ ≤ p * Real.exp u := mul_le_mul_of_nonneg_left he hp0.le
    linarith
  have hlog : Real.log (1 - p + p * Real.exp u) ≤ u := by
    have hpos : 0 < 1 - p + p * Real.exp u := by
      have h1p' : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    calc Real.log (1 - p + p * Real.exp u) ≤ Real.log (Real.exp u) :=
          Real.log_le_log hpos hle
      _ = u := Real.log_exp u
  have hux : y < u * (x - 1) := by
    calc y < y + 1 := by linarith
      _ = ((y + 1) / (x - 1)) * (x - 1) := by field_simp [hx1pos.ne']
      _ ≤ u * (x - 1) := mul_le_mul_of_nonneg_right hu_ge hx1pos.le
  nlinarith

/-- For `x < 0`, the Legendre objective is unbounded above. -/
private lemma bernoulli_exists_lt_of_lt_zero {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : x < 0) :
    ∃ u : ℝ, y < u * x - Real.log (1 - p + p * Real.exp u) := by
  let u : ℝ := min 0 (y / x - 1)
  refine ⟨u, ?_⟩
  have hu0 : u ≤ 0 := min_le_left _ _
  have hu_le : u ≤ y / x - 1 := min_le_right _ _
  have hux : y < u * x := by
    have hult : u < y / x := by linarith
    have hmul := mul_lt_mul_of_neg_right hult hx0
    have hdiv : y / x * x = y := by field_simp [hx0.ne]
    linarith
  have hle : 1 - p + p * Real.exp u ≤ 1 := by
    have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
    have hpl : p * Real.exp u ≤ p := by
      calc p * Real.exp u ≤ p * 1 := mul_le_mul_of_nonneg_left he hp0.le
        _ = p := mul_one p
    linarith
  have hlog : Real.log (1 - p + p * Real.exp u) ≤ 0 := by
    have hpos : 0 < 1 - p + p * Real.exp u := by
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    calc Real.log (1 - p + p * Real.exp u) ≤ Real.log 1 := Real.log_le_log hpos hle
      _ = 0 := Real.log_one
  linarith

/-- [kallenberg2021], Lemma 24.2 (ii): if `ξ` takes the values `0` and `1`, and `P {ξ = 1} = p` with
`0 < p < 1`, then `Λ*(x) = x log (x / p) + (1 - x) log ((1 - x) / (1 - p))` for `x ∈ [0, 1]`, with
`0 log 0 = 0`, and `Λ*(x) = ∞` for the other `x`. -/
theorem cumulantTransform_map_of_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) (hξ01 : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : P {ω | ξ ω = 1} = ENNReal.ofReal p)
    (x : ℝ) :
    (x ∈ Set.Icc 0 1 →
      cumulantTransform (P.map ξ) x = ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal)) ∧
      (x ∉ Set.Icc 0 1 → cumulantTransform (P.map ξ) x = ⊤) := by
  constructor
  · intro hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [cumulantTransform_map_eq_iSup_of_eq_zero_or_one hξ hξ01 hp0 hp1 hp x]
    apply le_antisymm
    · apply iSup_le
      intro u
      rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (bernoulli_log_mgf_le hp0 hp1 hx0 hx1)
    · rcases lt_or_eq_of_le hx0 with hxpos | rfl
      · rcases lt_or_eq_of_le hx1 with hxlt1 | rfl
        · obtain ⟨u, hu⟩ := bernoulli_log_mgf_eq_interior hp0 hp1 hxpos hxlt1
          calc ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal)
              = ((u * x - Real.log (1 - p + p * Real.exp u) : ℝ) : EReal) := by rw [hu]
            _ = ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) := by
                  rw [EReal.coe_sub]
            _ ≤ ⨆ u : ℝ, ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) :=
                  le_iSup (fun u : ℝ => ((u * x : ℝ) : EReal) -
                    (Real.log (1 - p + p * Real.exp u) : EReal)) u
        · have hL1 : 1 * Real.log (1 / p) + (1 - 1) * Real.log ((1 - 1) / (1 - p)) =
              -Real.log p := by
            rw [Real.log_div one_ne_zero hp0.ne', Real.log_one]
            ring
          rw [hL1]
          exact le_of_tendsto (bernoulli_tendsto_one_atTop hp0 hp1)
            (Eventually.of_forall fun u =>
              le_iSup (fun u : ℝ => ((u * 1 : ℝ) : EReal) -
                (Real.log (1 - p + p * Real.exp u) : EReal)) u)
      · have hL0 : 0 * Real.log (0 / p) + (1 - 0) * Real.log ((1 - 0) / (1 - p)) =
            -Real.log (1 - p) := by
          have h1p : 0 < 1 - p := sub_pos.mpr hp1
          simp only [zero_div, Real.log_zero, mul_zero, sub_zero, one_mul]
          rw [Real.log_div one_ne_zero h1p.ne']
          simp
        rw [hL0]
        exact le_of_tendsto (bernoulli_tendsto_zero_atBot hp1)
          (Eventually.of_forall fun u =>
            le_iSup (fun u : ℝ => ((u * 0 : ℝ) : EReal) -
              (Real.log (1 - p + p * Real.exp u) : EReal)) u)
  · intro hxnot
    rw [cumulantTransform_map_eq_iSup_of_eq_zero_or_one hξ hξ01 hp0 hp1 hp x]
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    rcases lt_or_ge x 0 with hxneg | hx0
    · obtain ⟨u, hu⟩ := bernoulli_exists_lt_of_lt_zero hp0 hp1 hxneg (y := y)
      calc (y : EReal)
          < ((u * x - Real.log (1 - p + p * Real.exp u) : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr hu
        _ = ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) := by
              rw [EReal.coe_sub]
        _ ≤ ⨆ u : ℝ, ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) :=
              le_iSup (fun u : ℝ => ((u * x : ℝ) : EReal) -
                (Real.log (1 - p + p * Real.exp u) : EReal)) u
    · have hx1 : 1 < x := lt_of_not_ge (fun hxle => hxnot ⟨hx0, hxle⟩)
      obtain ⟨u, hu⟩ := bernoulli_exists_lt_of_one_lt hp0 hp1 hx1 (y := y)
      calc (y : EReal)
          < ((u * x - Real.log (1 - p + p * Real.exp u) : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr hu
        _ = ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) := by
              rw [EReal.coe_sub]
        _ ≤ ⨆ u : ℝ, ((u * x : ℝ) : EReal) - (Real.log (1 - p + p * Real.exp u) : EReal) :=
              le_iSup (fun u : ℝ => ((u * x : ℝ) : EReal) -
                (Real.log (1 - p + p * Real.exp u) : EReal)) u

end Kallenberg.Internal.LargeDeviations
