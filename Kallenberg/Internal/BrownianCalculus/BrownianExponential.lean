/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Brownian.StrongMarkov
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ConditionalExpectation

/-! # Auxiliary results: the exponential martingale of a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Exponential`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
private lemma hasLaw_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (h : s ≤ t) : HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h1 := hB.hasLaw_sub t s
  have h2 : nndist t.1 s.1 = t - s := by
    ext
    rw [coe_nndist, NNReal.coe_sub h, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 h)
  rw [h2] at h1
  exact h1

omit [IsProbabilityMeasure P] in
private lemma integrable_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * X ω)) P := by
  simpa only [Function.comp_def] using hX.integrable_comp (integrable_exp_mul_gaussianReal a)

omit [IsProbabilityMeasure P] in
private lemma integral_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    ∫ ω, Real.exp (a * X ω) ∂P = Real.exp ((v : ℝ) * a ^ 2 / 2) := by
  change mgf X P a = _
  rw [mgf_gaussianReal hX]
  simp only [zero_mul, zero_add]

omit [IsProbabilityMeasure P] in
private lemma integrable_normalized_exp_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * X ω - a ^ 2 * (v : ℝ) / 2)) P := by
  have h := (integrable_exp_mul_of_hasLaw_gaussianReal hX a).mul_const
    (Real.exp (-(a ^ 2 * (v : ℝ) / 2)))
  simpa only [← Real.exp_add, sub_eq_add_neg] using h

omit [IsProbabilityMeasure P] in
private lemma integral_normalized_exp_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    ∫ ω, Real.exp (a * X ω - a ^ 2 * (v : ℝ) / 2) ∂P = 1 := by
  have hfun : (fun ω ↦ Real.exp (a * X ω - a ^ 2 * (v : ℝ) / 2)) =
      fun ω ↦ Real.exp (a * X ω) * Real.exp (-(a ^ 2 * (v : ℝ) / 2)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
  rw [hfun, integral_mul_const, integral_exp_mul_of_hasLaw_gaussianReal hX, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

/-- Project helper: for a real filtration Brownian motion, every constant multiple has a normalized
exponential martingale. -/
theorem martingale_exp_mul_brownian {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (a : ℝ) :
    Martingale (fun t ω ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2)) 𝓕 P := by
  have hpre := hB.isBrownianReal.toIsPreBrownianReal
  have had : StronglyAdapted 𝓕 (fun t ω ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2)) := by
    intro t
    exact (((hB.hasIndepFutureIncrements.adapted t).const_mul a).sub measurable_const).exp.stronglyMeasurable
  refine ⟨had, fun s t hst ↦ ?_⟩
  let Δ : Ω → ℝ := fun ω ↦ B t ω - B s ω
  let G : Ω → ℝ := fun ω ↦ Real.exp (a * Δ ω - a ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2)
  have hlawΔ : HasLaw Δ (gaussianReal 0 (t - s)) P := hasLaw_increment hpre hst
  have hGint : Integrable G P := integrable_normalized_exp_of_hasLaw_gaussianReal hlawΔ a
  have hGmean : ∫ ω, G ω ∂P = 1 := integral_normalized_exp_of_hasLaw_gaussianReal hlawΔ a
  have hprod : (fun ω ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2)) * G =
      (fun ω ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2)) := by
    funext ω
    dsimp only [Pi.mul_apply, G, Δ]
    rw [← Real.exp_add, NNReal.coe_sub hst]
    congr 1
    ring
  have hprodInt : Integrable ((fun ω ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2)) * G) P := by
    rw [hprod]
    exact integrable_normalized_exp_of_hasLaw_gaussianReal (hpre.hasLaw_eval t) a
  have hBm (u : ℝ≥0) : Measurable (B u) :=
    (hB.hasIndepFutureIncrements.adapted u).mono (𝓕.le u) le_rfl
  have hΔm : Measurable Δ := (hBm t).sub (hBm s)
  have hGm : Measurable G := by
    exact ((hΔm.const_mul a).sub measurable_const).exp
  have hindΔ : Indep (MeasurableSpace.comap Δ inferInstance) (𝓕 s) P :=
    (Kallenberg.hasIndepFutureIncrements_iff_forall_le.1 hB.hasIndepFutureIncrements).2 s t hst
  have hle : MeasurableSpace.comap G inferInstance ≤ MeasurableSpace.comap Δ inferInstance := by
    let φ : ℝ → ℝ := fun x ↦ Real.exp (a * x - a ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2)
    have hφ : Measurable φ := by fun_prop
    change MeasurableSpace.comap (φ ∘ Δ) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have hindG : Indep (MeasurableSpace.comap G inferInstance) (𝓕 s) P :=
    indep_of_indep_of_le_left hindΔ hle
  have hcondG : P[G | 𝓕 s] =ᵐ[P] fun _ ↦ ∫ ω, G ω ∂P :=
    condExp_indep_eq hGm.comap_le (𝓕.le s) (comap_measurable G).stronglyMeasurable hindG
  change P[(fun ω ↦ Real.exp (a * B t ω - a ^ 2 * (t : ℝ) / 2)) | 𝓕 s] =ᵐ[P]
    (fun ω ↦ Real.exp (a * B s ω - a ^ 2 * (s : ℝ) / 2))
  rw [← hprod]
  refine (condExp_mul_of_stronglyMeasurable_left (had s) hprodInt hGint).trans ?_
  filter_upwards [hcondG] with ω hω
  simp only [Pi.mul_apply, hω, hGmean, mul_one]

omit [IsProbabilityMeasure P] in
private lemma measureReal_ge_le_exp_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ X ω} ≤ Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
  have h : HasSubgaussianMGF X v P := by
    refine ⟨fun t ↦ ?_, fun t ↦ (mgf_gaussianReal hX t).le.trans (by simp)⟩
    have h1 : Integrable (fun x ↦ Real.exp (t * x)) (P.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    exact h1.comp_aemeasurable hX.aemeasurable
  exact h.measure_ge_le hx

private lemma tendstoInMeasure_realExponential_brownian {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    TendstoInMeasure P (fun n : ℕ ↦ realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0)) atTop
      (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let L := Real.log ε
  have hset (n : ℕ) :
      {x | ε ≤ ‖realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) x - (0 : Ω → ℝ) x‖} =
        {ω | L + (n : ℝ) / 2 ≤ B (n : ℝ≥0) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, realExponential,
      NNReal.coe_natCast, abs_of_pos (Real.exp_pos _)]
    change (ε ≤ Real.exp (B (n : ℝ≥0) ω - (n : ℝ) / 2)) ↔ _
    rw [← Real.log_le_iff_le_exp hε]
    dsimp only [L]
    constructor <;> intro h <;> linarith
  have hlin : Tendsto (fun n : ℕ ↦ |L| / 2 - (n : ℝ) / 8) atTop atBot := by
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) / 8) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num)
    have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) / 8)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp htop
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (|L| / 2) hneg
  have hexponent : Tendsto (fun n : ℕ ↦ -(L + (n : ℝ) / 2) ^ 2 / (2 * (n : ℝ))) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hnpos : 0 ≤ (n : ℝ) := by positivity
    have hsq : (n : ℝ) ^ 2 / 4 - |L| * (n : ℝ) ≤ (L + (n : ℝ) / 2) ^ 2 := by
      by_cases hL : 0 ≤ L
      · rw [abs_of_nonneg hL]
        nlinarith [sq_nonneg L, mul_nonneg hL hnpos]
      · rw [abs_of_neg (lt_of_not_ge hL)]
        nlinarith [sq_nonneg L]
    have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * (n : ℝ) by positivity)
    calc
      -(L + (n : ℝ) / 2) ^ 2 / (2 * (n : ℝ)) ≤
          -((n : ℝ) ^ 2 / 4 - |L| * (n : ℝ)) / (2 * (n : ℝ)) := by simpa only [neg_div] using neg_le_neg hdiv
      _ = |L| / 2 - (n : ℝ) / 8 := by
        field_simp
        ring
  have hbound : Tendsto (fun n : ℕ ↦ Real.exp (-(L + (n : ℝ) / 2) ^ 2 / (2 * (n : ℝ))))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hexponent
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have htop : Tendsto (fun n : ℕ ↦ L + (n : ℝ) / 2) atTop atTop := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num)
    exact tendsto_atTop_add_const_left atTop L h
  filter_upwards [htop.eventually (eventually_ge_atTop 0)] with n hn
  rw [hset]
  exact measureReal_ge_le_exp_of_hasLaw_gaussianReal (hB.hasLaw_eval (n : ℝ≥0)) hn

private lemma not_uniformIntegrable_realExponential_brownian {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) :
    ¬ UniformIntegrable (realExponential B fun t _ ↦ (t : ℝ)) 1 P := by
  intro hUI
  have hpre := hB.isBrownianReal.toIsPreBrownianReal
  have hUInat : UnifIntegrable
      (fun n : ℕ ↦ realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0)) 1 P := by
    rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.1 hUI.unifIntegrable ε hε
    exact ⟨δ, hδ, fun n s hs ↦ hbound (n : ℝ≥0) s hs⟩
  have hLp := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun n : ℕ ↦ hUI.aestronglyMeasurable (n : ℝ≥0)) MemLp.zero hUInat
    (tendstoInMeasure_realExponential_brownian hpre)
  have hnorm (n : ℕ) : eLpNorm (realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0)) 1 P = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm (hUI.aestronglyMeasurable (n : ℝ≥0))]
    have hnonneg : 0 ≤ᵐ[P] realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) :=
      Eventually.of_forall fun ω ↦ (Real.exp_pos _).le
    have hof := ofReal_integral_eq_lintegral_ofReal
      (memLp_one_iff_integrable.1 (hUI.memLp (n : ℝ≥0))) hnonneg
    have hmgf : ∫ ω, Real.exp (B (n : ℝ≥0) ω) ∂P = Real.exp ((n : ℝ) / 2) := by
      have h := mgf_gaussianReal (hpre.hasLaw_eval (n : ℝ≥0)) 1
      simpa only [mgf, zero_mul, zero_add, one_mul, one_pow, mul_one, NNReal.coe_natCast] using h
    have hfun : realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) =
        fun ω ↦ Real.exp (B (n : ℝ≥0) ω) * Real.exp (-((n : ℝ) / 2)) := by
      funext ω
      rw [realExponential, ← Real.exp_add]
      congr 1
    have hmean : ∫ ω, realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) ω ∂P = 1 := by
      rw [hfun, integral_mul_const, hmgf, ← Real.exp_add]
      simp
    rw [hmean] at hof
    calc
      (∫⁻ x, ‖realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) x‖ₑ ∂P) =
          ∫⁻ x, ENNReal.ofReal (realExponential B (fun t _ ↦ (t : ℝ)) (n : ℝ≥0) x) ∂P := by
        apply lintegral_congr
        intro ω
        exact Real.enorm_eq_ofReal (Real.exp_pos _).le
      _ = ENNReal.ofReal 1 := hof.symm
      _ = 1 := ENNReal.ofReal_one
  have hzero : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [sub_zero, hnorm] using hLp
  exact one_ne_zero (tendsto_const_nhds_iff.1 hzero)

/-- Check of `realExponential`: the real exponential of Brownian motion is a martingale but is not
uniformly integrable. -/
theorem martingale_and_not_uniformIntegrable_realExponential_brownian {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) :
    Martingale (realExponential B fun t _ ↦ (t : ℝ)) 𝓕 P ∧
      ¬ UniformIntegrable (realExponential B fun t _ ↦ (t : ℝ)) 1 P := by
  refine ⟨?_, not_uniformIntegrable_realExponential_brownian hB⟩
  change Martingale (fun t ω ↦ Real.exp (B t ω - (t : ℝ) / 2)) 𝓕 P
  simpa only [one_mul, one_pow] using martingale_exp_mul_brownian hB 1

end Kallenberg.Internal.BrownianCalculus
