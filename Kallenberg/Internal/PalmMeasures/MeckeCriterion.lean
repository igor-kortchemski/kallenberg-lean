/- Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/ module
public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.Internal.PalmMeasures.PalmExpNeg
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Restrict
/-! # The Mecke equation

Proof of the Mecke criterion, stated in `Kallenberg.PalmMeasures.PalmCriteria`: a random measure `ξ`
with a σ-finite intensity is a Poisson process iff `E ∫ f(s, ξ) ξ(ds) = E ∫ f(s, ξ + δ_s) E ξ(ds)`
for all measurable `f ≥ 0`. For a Poisson process, the two sides have the same Laplace transform.
Conversely, the equation gives a differential equation for the Laplace transform of `ξ`. -/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.PointProcesses
open scoped ENNReal NNReal Topology
namespace Kallenberg.Internal.PalmMeasures
private lemma oneSubExpNeg_add_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.oneSubExpNeg (a + b) = ENNReal.oneSubExpNeg a + expNegENN a * ENNReal.oneSubExpNeg b := by
  have hab : a + b ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
  rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal_toReal hab, Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal_toReal ha, Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal_toReal hb, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_exp_of_ne_top ha]
  rw [ENNReal.toReal_add ha hb]
  have hx : 0 ≤ 1 - Real.exp (-a.toReal) := by
    have h1 : Real.exp (-a.toReal) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ENNReal.toReal_nonneg (a := a)])
    linarith [Real.exp_pos (-a.toReal)]
  have hy : 0 ≤ Real.exp (-a.toReal) * (1 - Real.exp (-b.toReal)) := by
    have h1 : 0 ≤ 1 - Real.exp (-b.toReal) := by
      have h2 : Real.exp (-b.toReal) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ENNReal.toReal_nonneg (a := b)])
      linarith [Real.exp_pos (-b.toReal)]
    exact mul_nonneg (Real.exp_pos _).le h1
  rw [← ENNReal.ofReal_mul (Real.exp_pos (-a.toReal)).le, ← ENNReal.ofReal_add hx hy]
  congr 1
  rw [show -(a.toReal + b.toReal) = -a.toReal + (-b.toReal) by ring, Real.exp_add]
  ring
private lemma integral_expNeg_eq_toReal_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (f ω) ∂P = (∫⁻ ω, expNegENN (f ω) ∂P).toReal := by
  have hmeas : AEMeasurable (fun ω => expNegENN (f ω)) P := (measurable_expNegENN.comp hf).aemeasurable
  have hfin : ∀ᵐ ω ∂P, expNegENN (f ω) < ∞ := Eventually.of_forall fun ω =>
      lt_of_le_of_lt (Kallenberg.Internal.PointProcesses.expNegENN_le_one _) ENNReal.one_lt_top
  have h := MeasureTheory.integral_toReal hmeas hfin
  calc
    ∫ ω, ENNReal.expNeg (f ω) ∂P = ∫ ω, (expNegENN (f ω)).toReal ∂P := by
      congr 1
      funext ω
      rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
      exact (ENNReal.toReal_ofReal (Kallenberg.Internal.PointProcesses.expNeg_nonneg (f ω))).symm
    _ = (∫⁻ ω, expNegENN (f ω) ∂P).toReal := h
private lemma lintegral_expNegENN_eq_ofReal_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hint : Integrable (fun ω => ENNReal.expNeg (f ω)) P) :
    ∫⁻ ω, expNegENN (f ω) ∂P = ENNReal.ofReal (∫ ω, ENNReal.expNeg (f ω) ∂P) := by
  have hreal : (fun ω => ENNReal.expNeg (f ω)) = fun ω => (expNegENN (f ω)).toReal := by
    funext ω
    rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
    exact (ENNReal.toReal_ofReal (Kallenberg.Internal.PointProcesses.expNeg_nonneg (f ω))).symm
  rw [hreal] at hint ⊢
  have hfin : ∀ᵐ ω ∂P, expNegENN (f ω) < ∞ := Eventually.of_forall fun ω =>
      lt_of_le_of_lt (Kallenberg.Internal.PointProcesses.expNegENN_le_one _) ENNReal.one_lt_top
  have hto := MeasureTheory.integral_toReal (μ := P) (f := fun ω => expNegENN (f ω))
    (measurable_expNegENN.comp hf).aemeasurable hfin
  rw [hto]
  rw [ENNReal.ofReal_toReal]
  have hlt : ∫⁻ ω, expNegENN (f ω) ∂P < ∞ := by
    rw [show (fun ω => expNegENN (f ω)) = fun ω => ENNReal.ofReal ((expNegENN (f ω)).toReal) by
      funext ω
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one _))]]
    exact hint.lintegral_lt_top
  exact ne_of_lt hlt
section Calculus
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma hasDerivAt_laplace_integral {X : Ω → ℝ} (hX : Measurable X)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => ∫ ω, Real.exp (-t * X ω) ∂P)
      (-∫ ω, X ω * Real.exp (-t₀ * X ω) ∂P) t₀ := by
  let sball : Set ℝ := Metric.ball t₀ (t₀ / 2)
  have hs : sball ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (by positivity)
  let F : ℝ → Ω → ℝ := fun t ω => Real.exp (-t * X ω)
  let F' : ℝ → Ω → ℝ := fun t ω => -X ω * Real.exp (-t * X ω)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) P := by
    refine Eventually.of_forall fun t => ?_
    exact ((Real.continuous_exp.measurable.comp (hX.const_mul (-t))).aestronglyMeasurable)
  have hF_int : Integrable (F t₀) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp (hX.const_mul (-t₀))).aestronglyMeasurable)
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, ht₀])
  have hF'_meas : AEStronglyMeasurable (F' t₀) P := by
    have hm : Measurable fun ω => -X ω * Real.exp (-t₀ * X ω) := hX.neg.mul (Real.continuous_exp.measurable.comp (hX.const_mul (-t₀)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ sball, ‖F' t ω‖ ≤ X ω := by
    refine Eventually.of_forall fun ω t ht => ?_
    have ht_pos : 0 < t := by
      have habs : |t - t₀| < t₀ / 2 := by
        have hdist : dist t t₀ < t₀ / 2 := by simpa [sball, Metric.mem_ball] using ht
        simpa [Real.dist_eq] using hdist
      have h1 := (abs_lt.mp habs).1
      linarith
    have hnorm : ‖F' t ω‖ = X ω * Real.exp (-t * X ω) := by
      change ‖-X ω * Real.exp (-t * X ω)‖ = X ω * Real.exp (-t * X ω)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hX_nn ω), abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    have hexp_le : Real.exp (-t * X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, ht_pos])
    calc X ω * Real.exp (-t * X ω) ≤ X ω * 1 := mul_le_mul_of_nonneg_left hexp_le (hX_nn ω)
      _ = X ω := mul_one _
  have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ sball, HasDerivAt (fun u : ℝ => F u ω) (F' t ω) t := by
    refine Eventually.of_forall fun ω t _ => ?_
    have hlin : HasDerivAt (fun u : ℝ => -u * X ω) (-X ω) t := by
      have h := ((hasDerivAt_id t).neg).mul_const (X ω)
      simpa using h
    have hexp := (Real.hasDerivAt_exp (-t * X ω)).comp t hlin
    have hder : HasDerivAt (fun u : ℝ => F u ω) (-X ω * Real.exp (-t * X ω)) t := by
      simpa [Function.comp_def, F, mul_comm] using hexp
    simpa [F'] using hder
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := X) hs hF_meas hF_int hF'_meas h_bound hX_int h_diff
  have hneg : (∫ ω, F' t₀ ω ∂P) = -∫ ω, X ω * Real.exp (-t₀ * X ω) ∂P := by
    have hfun : (fun ω => F' t₀ ω) = fun ω => -(X ω * Real.exp (-t₀ * X ω)) := by
      funext ω
      change -X ω * Real.exp (-t₀ * X ω) = -(X ω * Real.exp (-t₀ * X ω))
      ring
    rw [hfun, integral_neg]
  simpa [F, hneg] using hmain.2
private lemma hasDerivAt_oneSubExpNeg_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {g : S → ℝ≥0} (hg : Measurable g) (hgi : Integrable (fun s => (g s : ℝ)) μ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => ∫ s, (1 - Real.exp (-(t * (g s : ℝ)))) ∂μ)
      (∫ s, (g s : ℝ) * Real.exp (-(t₀ * (g s : ℝ))) ∂μ) t₀ := by
  let sball : Set ℝ := Metric.ball t₀ (t₀ / 2)
  have hs : sball ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (by positivity)
  have hgc : Measurable fun s => (g s : ℝ) := NNReal.continuous_coe.measurable.comp hg
  let F : ℝ → S → ℝ := fun t s => 1 - Real.exp (-(t * (g s : ℝ)))
  let F' : ℝ → S → ℝ := fun t s => (g s : ℝ) * Real.exp (-(t * (g s : ℝ)))
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    refine Eventually.of_forall fun t => ?_
    have hm : Measurable fun s => Real.exp (-(t * (g s : ℝ))) := Real.continuous_exp.measurable.comp (hgc.const_mul t).neg
    exact (measurable_const.sub hm).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ := by
    refine Integrable.mono' (hgi.const_mul t₀) ?_ ?_
    · have hm : Measurable fun s => Real.exp (-(t₀ * (g s : ℝ))) := Real.continuous_exp.measurable.comp (hgc.const_mul t₀).neg
      exact (measurable_const.sub hm).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have hx0 : -(t₀ * (g x : ℝ)) ≤ 0 := by nlinarith [NNReal.coe_nonneg (g x), ht₀]
      have hexp : Real.exp (-(t₀ * (g x : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr hx0
      have hnonneg : 0 ≤ 1 - Real.exp (-(t₀ * (g x : ℝ))) := sub_nonneg.mpr hexp
      have hle : 1 - Real.exp (-(t₀ * (g x : ℝ))) ≤ t₀ * (g x : ℝ) := by
        have := Real.add_one_le_exp (-(t₀ * (g x : ℝ)))
        linarith
      calc ‖F t₀ x‖ = |1 - Real.exp (-(t₀ * (g x : ℝ)))| := rfl
        _ = 1 - Real.exp (-(t₀ * (g x : ℝ))) := abs_of_nonneg hnonneg
        _ ≤ t₀ * (g x : ℝ) := hle
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    have hm : Measurable fun s => Real.exp (-(t₀ * (g s : ℝ))) := Real.continuous_exp.measurable.comp (hgc.const_mul t₀).neg
    exact (hgc.mul hm).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ sball, ‖F' t x‖ ≤ (g x : ℝ) := by
    refine Eventually.of_forall fun x t ht => ?_
    have ht_pos : 0 < t := by
      have habs : |t - t₀| < t₀ / 2 := by
        have hdist : dist t t₀ < t₀ / 2 := by simpa [sball, Metric.mem_ball] using ht
        simpa [Real.dist_eq] using hdist
      have h1 := (abs_lt.mp habs).1
      linarith
    have hnorm : ‖F' t x‖ = (g x : ℝ) * Real.exp (-(t * (g x : ℝ))) := by
      change ‖(g x : ℝ) * Real.exp (-(t * (g x : ℝ)))‖ = (g x : ℝ) * Real.exp (-(t * (g x : ℝ)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    have hexp_le : Real.exp (-(t * (g x : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (g x), ht_pos])
    calc (g x : ℝ) * Real.exp (-(t * (g x : ℝ))) ≤ (g x : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le (NNReal.coe_nonneg _)
      _ = (g x : ℝ) := mul_one _
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ sball, HasDerivAt (fun u : ℝ => F u x) (F' t x) t := by
    refine Eventually.of_forall fun x t _ => ?_
    have hlin : HasDerivAt (fun u : ℝ => -(u * (g x : ℝ))) (-(g x : ℝ)) t := by
      have h : HasDerivAt (fun u : ℝ => u * (g x : ℝ)) (g x : ℝ) t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (g x : ℝ)
      convert h.neg using 1
    have hexp := (Real.hasDerivAt_exp (-(t * (g x : ℝ)))).comp t hlin
    have hder0 := (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub hexp
    have hder : HasDerivAt (fun u : ℝ => F u x) ((g x : ℝ) * Real.exp (-(t * (g x : ℝ)))) t := by
      have hval : (0 : ℝ) - Real.exp (-(t * (g x : ℝ))) * (-(g x : ℝ)) = (g x : ℝ) * Real.exp (-(t * (g x : ℝ))) := by ring
      rw [show (fun u : ℝ => F u x) = fun u : ℝ => 1 - Real.exp (-(u * (g x : ℝ))) from rfl]
      rw [show ((g x : ℝ) * Real.exp (-(t * (g x : ℝ)))) = (0 : ℝ) - Real.exp (-(t * (g x : ℝ))) * (-(g x : ℝ)) by rw [hval]]
      exact hder0
    exact hder
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun x => (g x : ℝ)) hs hF_meas hF_int hF'_meas
    h_bound hgi h_diff).2
private lemma hasDerivAt_piecewise_exp_neg_zero (X Y : ℝ) :
    HasDerivAt (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y))
      (-Y * Real.exp (-X)) 0 := by
  have hlin : HasDerivAt (fun u : ℝ => Real.exp (-X) * (1 - u * Y)) (-Y * Real.exp (-X)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u * Y) Y 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id' (x := (0 : ℝ))).mul_const Y
    have h2 : HasDerivAt (fun u : ℝ => 1 - u * Y) (-Y) 0 := h1.const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-X) * (1 - u * Y))
        (Real.exp (-X) * (-Y)) 0 := h2.const_mul (Real.exp (-X))
    simpa [mul_comm] using h3
  have hleft_eq : (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y)) =ᶠ[𝓝[<] (0 : ℝ)] fun u => Real.exp (-X) * (1 - u * Y) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hnot : ¬ 0 ≤ u := not_le.mpr hu
    simp [hnot]
  have hleft : HasDerivWithinAt (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y))
      (-Y * Real.exp (-X)) (Set.Iio 0) 0 := by
    have h := (hlin.hasDerivWithinAt.mono (Set.subset_univ (Set.Iio 0)))
    have h0 : (if (0 : ℝ) ≤ 0 then Real.exp (-(X + 0 * Y)) else Real.exp (-X) * (1 - 0 * Y)) = Real.exp (-X) * (1 - 0 * Y) := by simp
    exact h.congr_of_eventuallyEq hleft_eq h0
  have hright_eq : (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y)) =ᶠ[𝓝[>] (0 : ℝ)] fun u => Real.exp (-(X + u * Y)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hge : 0 ≤ u := le_of_lt hu
    simp [hge]
  have hright : HasDerivWithinAt (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y))
      (-Y * Real.exp (-X)) (Set.Ioi 0) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => -(X + u * Y)) (-Y) 0 := by
      have h : HasDerivAt (fun u : ℝ => X + u * Y) Y 0 := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (x := (0 : ℝ))).mul_const Y).const_add X
      have hc : HasDerivAt (fun u : ℝ => (-1 : ℝ) * (X + u * Y)) ((-1 : ℝ) * Y) 0 := h.const_mul (-1 : ℝ)
      have hc' : HasDerivAt (fun u : ℝ => (-1 : ℝ) * (X + u * Y)) (-Y) 0 := hc.congr_deriv (by ring)
      exact hc'.congr_of_eventuallyEq
        (Eventually.of_forall fun u : ℝ => by ring)
    have h2 := (Real.hasDerivAt_exp (-(X + 0 * Y))).comp 0 h1
    have h2' : HasDerivAt (fun u : ℝ => Real.exp (-(X + u * Y)))
        (Real.exp (-(X + 0 * Y)) * (-Y)) 0 := by
      simpa only [Function.comp_def] using h2
    have hlin2 : HasDerivAt (fun u : ℝ => Real.exp (-(X + u * Y))) (-Y * Real.exp (-X)) 0 := h2'.congr_deriv (by ring_nf)
    have h := hlin2.hasDerivWithinAt.mono (Set.subset_univ (Set.Ioi 0))
    have h0 : (if (0 : ℝ) ≤ 0 then Real.exp (-(X + 0 * Y)) else Real.exp (-X) * (1 - 0 * Y)) = Real.exp (-(X + 0 * Y)) := by simp
    exact h.congr_of_eventuallyEq hright_eq h0
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Iio 0)).1 hleft
  · exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).1 hright
private lemma hasDerivAt_piecewise_exp_neg_at (X Y t : ℝ) :
    HasDerivAt (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y))
      (if 0 ≤ t then -Y * Real.exp (-(X + t * Y)) else -Y * Real.exp (-X)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have heq : (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y)) =ᶠ[𝓝 t] fun u => Real.exp (-X) * (1 - u * Y) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      have hnot : ¬ 0 ≤ u := not_le.mpr hu
      simp [hnot]
    have hlin : HasDerivAt (fun u : ℝ => Real.exp (-X) * (1 - u * Y)) (-Y * Real.exp (-X)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u * Y) Y t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id' (x := t)).mul_const Y
      have h2 : HasDerivAt (fun u : ℝ => 1 - u * Y) (-Y) t := h1.const_sub (1 : ℝ)
      have h3 : HasDerivAt (fun u : ℝ => Real.exp (-X) * (1 - u * Y))
          (Real.exp (-X) * (-Y)) t := h2.const_mul (Real.exp (-X))
      exact h3.congr_deriv (by ring)
    have hder := hlin.congr_of_eventuallyEq heq
    have hnot : ¬ 0 ≤ t := not_le.mpr hlt
    simpa [hnot] using hder
  · simpa using hasDerivAt_piecewise_exp_neg_zero X Y
  · have heq : (fun u : ℝ => if 0 ≤ u then Real.exp (-(X + u * Y)) else Real.exp (-X) * (1 - u * Y)) =ᶠ[𝓝 t] fun u => Real.exp (-(X + u * Y)) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      have hge : 0 ≤ u := le_of_lt hu
      simp [hge]
    have hlin : HasDerivAt (fun u : ℝ => -(X + u * Y)) (-Y) t := by
      have h : HasDerivAt (fun u : ℝ => X + u * Y) Y t := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (x := t)).mul_const Y).const_add X
      have hc : HasDerivAt (fun u : ℝ => (-1 : ℝ) * (X + u * Y)) ((-1 : ℝ) * Y) t := h.const_mul (-1 : ℝ)
      have hc' : HasDerivAt (fun u : ℝ => (-1 : ℝ) * (X + u * Y)) (-Y) t := hc.congr_deriv (by ring)
      exact hc'.congr_of_eventuallyEq
        (Eventually.of_forall fun u : ℝ => by ring)
    have h2 := (Real.hasDerivAt_exp (-(X + t * Y))).comp t hlin
    have h2' : HasDerivAt (fun u : ℝ => Real.exp (-(X + u * Y)))
        (Real.exp (-(X + t * Y)) * (-Y)) t := by
      simpa only [Function.comp_def] using h2
    have hlin2 : HasDerivAt (fun u : ℝ => Real.exp (-(X + u * Y))) (-Y * Real.exp (-(X + t * Y))) t := h2'.congr_deriv (by ring_nf)
    have hder := hlin2.congr_of_eventuallyEq heq
    simpa [hgt.le] using hder
private lemma hasDerivWithinAt_laplace_linear {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P)
      (-∫ ω, Y ω * Real.exp (-X ω) ∂P) (Set.Ici 0) 0 := by
  let sball : Set ℝ := Metric.ball (0 : ℝ) 1
  have hs : sball ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
  let F : ℝ → Ω → ℝ := fun t ω =>
    if 0 ≤ t then Real.exp (-(X ω + t * Y ω)) else Real.exp (-X ω) * (1 - t * Y ω)
  let F' : ℝ → Ω → ℝ := fun t ω =>
    if 0 ≤ t then -Y ω * Real.exp (-(X ω + t * Y ω)) else -Y ω * Real.exp (-X ω)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) P := by
    refine Eventually.of_forall fun t => ?_
    by_cases ht : 0 ≤ t
    · have hm : Measurable fun ω => Real.exp (-(X ω + t * Y ω)) := Real.continuous_exp.measurable.comp (hX.add (hY.const_mul t) |>.neg)
      simpa [F, ht] using hm.aestronglyMeasurable
    · have hm : Measurable fun ω => Real.exp (-X ω) * (1 - t * Y ω) := (Real.continuous_exp.measurable.comp hX.neg).mul
          (measurable_const.sub (hY.const_mul t))
      simpa [F, ht] using hm.aestronglyMeasurable
  have hF_int : Integrable (F 0) P := by
    have hF0 : F 0 = fun ω => Real.exp (-X ω) := by
      funext ω
      simp [F]
    rw [hF0]
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (Real.continuous_exp.measurable.comp hX.neg).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hX_nn ω])
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    have hF'0 : F' 0 = fun ω => -Y ω * Real.exp (-X ω) := by
      funext ω
      simp [F']
    rw [hF'0]
    exact (hY.neg.mul (Real.continuous_exp.measurable.comp hX.neg)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ sball, ‖F' t ω‖ ≤ Y ω := by
    refine Eventually.of_forall fun ω t ht => ?_
    have ht_abs : |t| < 1 := by simpa [sball, Metric.mem_ball, Real.dist_eq] using ht
    by_cases h0 : 0 ≤ t
    · have hnorm : ‖F' t ω‖ = Y ω * Real.exp (-(X ω + t * Y ω)) := by
        simp only [F', h0, ite_true]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hY_nn ω), abs_of_pos (Real.exp_pos _)]
      rw [hnorm]
      have hexp_le : Real.exp (-(X ω + t * Y ω)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, hY_nn ω, h0])
      calc Y ω * Real.exp (-(X ω + t * Y ω)) ≤ Y ω * 1 := mul_le_mul_of_nonneg_left hexp_le (hY_nn ω)
        _ = Y ω := mul_one _
    · have hnorm : ‖F' t ω‖ = Y ω * Real.exp (-X ω) := by
        simp only [F', h0, ite_false]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hY_nn ω), abs_of_pos (Real.exp_pos _)]
      rw [hnorm]
      have hexp_le : Real.exp (-X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hX_nn ω])
      calc Y ω * Real.exp (-X ω) ≤ Y ω * 1 := mul_le_mul_of_nonneg_left hexp_le (hY_nn ω)
        _ = Y ω := mul_one _
  have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ sball, HasDerivAt (fun u : ℝ => F u ω) (F' t ω) t := by
    refine Eventually.of_forall fun ω t _ => ?_
    exact hasDerivAt_piecewise_exp_neg_at (X ω) (Y ω) t
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := Y) hs hF_meas hF_int hF'_meas h_bound hY_int h_diff
  have hneg : (∫ ω, F' 0 ω ∂P) = -∫ ω, Y ω * Real.exp (-X ω) ∂P := by
    have hfun : (fun ω => F' 0 ω) = fun ω => -(Y ω * Real.exp (-X ω)) := by
      funext ω
      simp [F', zero_mul]
    rw [hfun, integral_neg]
  have hderiv : HasDerivAt (fun t : ℝ => ∫ ω, F t ω ∂P) (-∫ ω, Y ω * Real.exp (-X ω) ∂P) 0 := by
    simpa [hneg] using hmain.2
  have hcongr : (fun t : ℝ => ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P) =ᶠ[𝓝[Set.Ici 0] (0 : ℝ)] fun t : ℝ => ∫ ω, F t ω ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := ht
    congr 1
    funext ω
    simp [F, ht0]
  have h0eq : (∫ ω, Real.exp (-(X ω + 0 * Y ω)) ∂P) = ∫ ω, F 0 ω ∂P := by
    congr 1
    funext ω
    simp [F]
  exact (hderiv.hasDerivWithinAt).congr_of_eventuallyEq hcongr h0eq
private lemma continuousOn_laplace_integral {X : Ω → ℝ} (hX : Measurable X)
    (hX_nn : ∀ ω, 0 ≤ X ω) :
    ContinuousOn (fun t : ℝ => ∫ ω, Real.exp (-t * X ω) ∂P) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (μ := P) (F := fun t ω => Real.exp (-t * X ω))
    (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · intro t _
    exact ((Real.continuous_exp.measurable.comp (hX.const_mul (-t))).aestronglyMeasurable)
  · intro t ht
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, ht.1])
  · refine Eventually.of_forall fun ω => ?_
    have hcont : Continuous fun t : ℝ => Real.exp (-t * X ω) := Real.continuous_exp.comp ((continuous_neg : Continuous fun t : ℝ => -t).mul continuous_const)
    exact hcont.continuousOn
private lemma continuousOn_oneSubExpNeg_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {g : S → ℝ≥0} (hg : Measurable g) (hgi : Integrable (fun s => (g s : ℝ)) μ) :
    ContinuousOn (fun t : ℝ => ∫ s, (1 - Real.exp (-(t * (g s : ℝ)))) ∂μ) (Set.Icc 0 1) := by
  have hgc : Measurable fun s => (g s : ℝ) := NNReal.continuous_coe.measurable.comp hg
  refine continuousOn_of_dominated (μ := μ) (F := fun t s => 1 - Real.exp (-(t * (g s : ℝ))))
    (bound := fun s => (g s : ℝ)) ?_ ?_ hgi ?_
  · intro t _
    have hm : Measurable fun s => Real.exp (-(t * (g s : ℝ))) := Real.continuous_exp.measurable.comp (hgc.const_mul t |>.neg)
    exact (measurable_const.sub hm).aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    have hx0 : -(t * (g x : ℝ)) ≤ 0 := by
      have : 0 ≤ t * (g x : ℝ) := mul_nonneg ht.1 (NNReal.coe_nonneg _)
      linarith
    have hexp : Real.exp (-(t * (g x : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr hx0
    have hnonneg : 0 ≤ 1 - Real.exp (-(t * (g x : ℝ))) := sub_nonneg.mpr hexp
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hle : 1 - Real.exp (-(t * (g x : ℝ))) ≤ t * (g x : ℝ) := by
      have := Real.add_one_le_exp (-(t * (g x : ℝ)))
      linarith
    calc 1 - Real.exp (-(t * (g x : ℝ))) ≤ t * (g x : ℝ) := hle
      _ ≤ 1 * (g x : ℝ) := by
          exact mul_le_mul_of_nonneg_right ht.2 (NNReal.coe_nonneg _)
      _ = (g x : ℝ) := one_mul _
  · refine Eventually.of_forall fun x => ?_
    have hinner : Continuous fun t : ℝ => -(t * (g x : ℝ)) := ((continuous_id : Continuous fun t : ℝ => t).mul continuous_const).neg
    exact (continuous_const.sub (Real.continuous_exp.comp hinner)).continuousOn
end Calculus
section PoissonLaplace
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {ξ : Ω → Measure S} {μ : Measure S}
private lemma lintegral_expNegENN_of_isPoissonProcess
    (hPois : IsPoissonProcess ξ μ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have hmeas : Measurable fun ω => expNegENN (∫⁻ s, f s ∂ξ ω) := measurable_expNegENN.comp ((Measure.measurable_lintegral hf).comp hPois.measurable)
  have hle : ∀ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ≤ 1 := fun ω => Kallenberg.Internal.PointProcesses.expNegENN_le_one _
  have hle1 : ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P ≤ 1 := by
    calc ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hle
      _ = 1 := by simp
  have hfin : ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P ≠ ∞ := ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
  have h1 := Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson hPois hf
  have h2 : ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P = 1 - ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P := by
    rw [show (fun ω => ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω)) = fun ω => (1 : ℝ≥0∞) - expNegENN (∫⁻ s, f s ∂ξ ω) from rfl]
    rw [lintegral_sub hmeas hfin (Eventually.of_forall hle)]
    simp
  rw [h2] at h1
  have h3 : ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) = 1 - expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := rfl
  rw [h3] at h1
  exact (ENNReal.sub_right_inj ENNReal.one_ne_top hle1
    (Kallenberg.Internal.PointProcesses.expNegENN_le_one _)).1 h1
private lemma integral_expNeg_of_isPoissonProcess
    (hPois : IsPoissonProcess ξ μ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have h := lintegral_expNegENN_of_isPoissonProcess hPois hf
  have hmeas : Measurable fun ω => ∫⁻ s, f s ∂ξ ω := (Measure.measurable_lintegral hf).comp hPois.measurable
  have hL := integral_expNeg_eq_toReal_lintegral (P := P) hmeas
  have hR : (expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ)).toReal = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
    rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
    exact ENNReal.toReal_ofReal (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)
  calc
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = (∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P).toReal := hL
    _ = (expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ)).toReal := by rw [h]
    _ = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := hR
end PoissonLaplace
section DirectPoisson
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
omit [LocalizedSpace S] in
private lemma mecke_laplace_first_moment
    (hPois : IsPoissonProcess ξ μ P) (hμbf : μ.IsBoundedlyFinite)
    {g : S → ℝ≥0} (hg : Measurable g) (hg1 : ∀ s, g s ≤ 1)
    (hg_supp : Bornology.IsBounded (Function.support g))
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∫⁻ ω, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) * ξ ω B ∂P = (∫⁻ ω, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P) * (∫⁻ s in B, expNegENN (g s) ∂μ) := by
  classical
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  have hsupport_meas : MeasurableSet (Function.support g) := measurableSet_support hg
  have hμB_fin : μ B < ∞ := hμbf.measure_lt_top_of_isBounded hBb
  have hμg_fin : ∫⁻ s, (g s : ℝ≥0∞) ∂μ < ∞ := by
    have hle : (fun s : S => (g s : ℝ≥0∞)) ≤ (Function.support g).indicator (fun _ => (1 : ℝ≥0∞)) := by
      intro s
      by_cases hs : s ∈ Function.support g
      · rw [Set.indicator_of_mem hs]
        simpa using (ENNReal.coe_le_coe.mpr (hg1 s))
      · have hz : g s = 0 := by simpa [Function.mem_support] using hs
        simp [hz]
    calc ∫⁻ s, (g s : ℝ≥0∞) ∂μ ≤ ∫⁻ s, (Function.support g).indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ := lintegral_mono hle
      _ = μ (Function.support g) := lintegral_indicator_one hsupport_meas
      _ < ∞ := hμbf.measure_lt_top_of_isBounded hg_supp
  let Xe : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω
  let Ye : Ω → ℝ≥0∞ := fun ω => ξ ω B
  have hXe_meas : Measurable Xe := (Measure.measurable_lintegral hg_enn).comp hPois.measurable
  have hYe_meas : Measurable Ye := (Measure.measurable_coe hB).comp hPois.measurable
  have hInt_g : ∫⁻ ω, Xe ω ∂P = ∫⁻ s, (g s : ℝ≥0∞) ∂μ := Kallenberg.Internal.PointProcesses.lintegral_lintegral_of_isPoissonProcess hPois hg_enn
  have hInt_B : ∫⁻ ω, Ye ω ∂P = μ B := by
    rw [← Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hPois]
    exact (Measure.bind_apply hB hPois.measurable.aemeasurable).symm
  have hXe_fin : ∀ᵐ ω ∂P, Xe ω < ∞ := ae_lt_top hXe_meas (by rw [hInt_g]; exact ne_of_lt hμg_fin)
  have hYe_fin : ∀ᵐ ω ∂P, Ye ω < ∞ := ae_lt_top hYe_meas (by rw [hInt_B]; exact ne_of_lt hμB_fin)
  let X : Ω → ℝ := fun ω => (Xe ω).toReal
  let Y : Ω → ℝ := fun ω => (Ye ω).toReal
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp hXe_meas
  have hY_meas : Measurable Y := ENNReal.measurable_toReal.comp hYe_meas
  have hX_nn : ∀ ω, 0 ≤ X ω := fun _ => ENNReal.toReal_nonneg
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun _ => ENNReal.toReal_nonneg
  have hX_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) = Xe ω := hXe_fin.mono fun ω hω => ENNReal.ofReal_toReal (ne_of_lt hω)
  have hY_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (Y ω) = Ye ω := hYe_fin.mono fun ω hω => ENNReal.ofReal_toReal (ne_of_lt hω)
  have hX_lint_lt : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ∞ := by
    rw [lintegral_congr_ae hX_ofReal, hInt_g]
    exact hμg_fin
  have hY_lint_lt : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ∞ := by
    rw [lintegral_congr_ae hY_ofReal, hInt_B]
    exact hμB_fin
  have hX_int : Integrable X P := ⟨hX_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX_nn)).mpr hX_lint_lt⟩
  have hY_int : Integrable Y P := ⟨hY_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hY_nn)).mpr hY_lint_lt⟩
  let A₀e : ℝ≥0∞ := ∫⁻ s, ENNReal.oneSubExpNeg (g s) ∂μ
  let Ce : ℝ≥0∞ := ∫⁻ s in B, expNegENN (g s) ∂μ
  let A₀ : ℝ := A₀e.toReal
  let C : ℝ := Ce.toReal
  have hA₀e_fin : A₀e < ∞ := by
    have hle : (fun s : S => ENNReal.oneSubExpNeg (g s)) ≤ fun s : S => (g s : ℝ≥0∞) := fun s => oneSubExpNeg_le_self _
    exact lt_of_le_of_lt (lintegral_mono hle) hμg_fin
  have hCe_fin : Ce < ∞ := by
    have hle : (fun s : S => expNegENN (g s)) ≤ fun _ : S => (1 : ℝ≥0∞) := fun s => Kallenberg.Internal.PointProcesses.expNegENN_le_one _
    calc Ce = ∫⁻ s in B, expNegENN (g s) ∂μ := rfl
      _ ≤ ∫⁻ s in B, (1 : ℝ≥0∞) ∂μ := lintegral_mono hle
      _ = μ B := by simp
      _ < ∞ := hμB_fin
  have hLap : ∀ t : ℝ, 0 ≤ t → ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P = Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)) := by
    intro t ht
    let ft : S → ℝ≥0∞ := fun s => (g s : ℝ≥0∞) + ENNReal.ofReal t * B.indicator (fun _ => 1) s
    have hft_meas : Measurable ft := hg_enn.add (measurable_const.mul (measurable_const.indicator hB))
    have hft_lin : ∀ ω, ∫⁻ s, ft s ∂ξ ω = Xe ω + ENNReal.ofReal t * Ye ω := by
      intro ω
      dsimp only [ft, Xe, Ye]
      rw [lintegral_add_left hg_enn, lintegral_const_mul _ (measurable_const.indicator hB)]
      congr 1
      congr 1
      change ∫⁻ (a : S), B.indicator (1 : S → ℝ≥0∞) a ∂ξ ω = ξ ω B
      rw [lintegral_indicator_one hB]
    have hA_ft : ∫⁻ s, ENNReal.oneSubExpNeg (ft s) ∂μ = A₀e + ENNReal.oneSubExpNeg (ENNReal.ofReal t) * Ce := by
      have hpoint : ∀ s, ENNReal.oneSubExpNeg (ft s) = ENNReal.oneSubExpNeg (g s) + expNegENN (g s) * (B.indicator (fun _ => ENNReal.oneSubExpNeg (ENNReal.ofReal t)) s) := by
        intro s
        dsimp only [ft]
        have hb_fin : ENNReal.ofReal t * B.indicator (fun _ => (1 : ℝ≥0∞)) s ≠ ∞ := by
          by_cases hs : s ∈ B
          · rw [Set.indicator_of_mem hs]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top
          · rw [Set.indicator_of_notMem hs]
            simp
        rw [oneSubExpNeg_add_of_ne_top (ENNReal.coe_ne_top) hb_fin]
        congr 1
        by_cases hs : s ∈ B
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
          simp
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
          simp [Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
      rw [lintegral_congr hpoint]
      have hmeas1 : Measurable fun s : S => ENNReal.oneSubExpNeg (g s) := Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg_enn
      rw [lintegral_add_left hmeas1]
      congr 1
      have hstep : (fun s => expNegENN (g s) * B.indicator (fun _ => ENNReal.oneSubExpNeg (ENNReal.ofReal t)) s) = B.indicator (fun s => expNegENN (g s) * ENNReal.oneSubExpNeg (ENNReal.ofReal t)) := by
        funext s
        by_cases hs : s ∈ B <;> simp [hs]
      have hmeas_exp : Measurable fun s : S => expNegENN (g s) := measurable_expNegENN.comp hg_enn
      rw [hstep, lintegral_indicator hB, lintegral_mul_const _ hmeas_exp, mul_comm]
    have hLHS : ∫ ω, ENNReal.expNeg (∫⁻ s, ft s ∂ξ ω) ∂P = ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXe_fin, hYe_fin] with ω hXf hYf
      rw [hft_lin ω]
      have hmul_fin : ENNReal.ofReal t * Ye ω ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hYf)
      have hsum_fin : Xe ω + ENNReal.ofReal t * Ye ω ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ne_of_lt hXf, hmul_fin⟩
      rw [ENNReal.expNeg, ite_eq_right hsum_fin]
      congr 1
      rw [ENNReal.toReal_add (ne_of_lt hXf) hmul_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
    have hRHS : ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (ft s) ∂μ) = Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)) := by
      rw [hA_ft]
      have hc : ENNReal.oneSubExpNeg (ENNReal.ofReal t) = ENNReal.ofReal (1 - Real.exp (-t)) := Kallenberg.Internal.PointProcesses.oneSubExpNeg_ofReal ht
      have hA₀e_eq : A₀e = ENNReal.ofReal A₀ := (ENNReal.ofReal_toReal (ne_of_lt hA₀e_fin)).symm
      have hCe_eq : Ce = ENNReal.ofReal C := (ENNReal.ofReal_toReal (ne_of_lt hCe_fin)).symm
      have h1 : 0 ≤ 1 - Real.exp (-t) := by
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
      have hA₀_nn : 0 ≤ A₀ := ENNReal.toReal_nonneg
      rw [hc, hA₀e_eq, hCe_eq, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add hA₀_nn (mul_nonneg h1 hC_nn)]
      have harg_nn : 0 ≤ A₀ + (1 - Real.exp (-t)) * C := add_nonneg hA₀_nn (mul_nonneg h1 hC_nn)
      rw [Kallenberg.Internal.PointProcesses.expNeg_ofReal harg_nn]
    have hPoisson := integral_expNeg_of_isPoissonProcess hPois hft_meas
    calc
      ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, ft s ∂ξ ω) ∂P := hLHS.symm
      _ = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (ft s) ∂μ) := hPoisson
      _ = Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)) := hRHS
  have hR_deriv : HasDerivAt (fun t : ℝ => Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)))
      (-Real.exp (-A₀) * C) 0 := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
    have hexp_neg0 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 hneg
      simpa [Function.comp_def] using h
    have hsub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
      have h := hexp_neg0.const_sub (1 : ℝ)
      simpa using h
    have hmul : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) * C) C 0 := by
      have h := hsub.mul_const C
      simpa using h
    have hadd : HasDerivAt (fun t : ℝ => A₀ + (1 - Real.exp (-t)) * C) C 0 := by
      have h := hmul.const_add A₀
      simpa using h
    have hneg2 : HasDerivAt (fun t : ℝ => -(A₀ + (1 - Real.exp (-t)) * C)) (-C) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (-1 : ℝ) * (A₀ + (1 - Real.exp (-t)) * C)) ((-1 : ℝ) * C) 0 := hadd.const_mul (-1 : ℝ)
      have hc' : HasDerivAt (fun t : ℝ => (-1 : ℝ) * (A₀ + (1 - Real.exp (-t)) * C)) (-C) 0 := by
        simpa using hc
      exact hc'.congr_of_eventuallyEq (Eventually.of_forall fun t : ℝ => by ring)
    have hcomp := (Real.hasDerivAt_exp (-(A₀ + (1 - Real.exp (-(0 : ℝ))) * C))).comp 0 hneg2
    have hcomp' : HasDerivAt (fun t : ℝ => Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)))
        (Real.exp (-(A₀ + (1 - Real.exp (-0)) * C)) * (-C)) 0 := by
      simpa only [Function.comp_def] using hcomp
    have hder_eq : Real.exp (-(A₀ + (1 - Real.exp (-0)) * C)) * (-C) = -Real.exp (-A₀) * C := by
      simp only [neg_zero, Real.exp_zero, sub_self, zero_mul, add_zero]
      ring
    exact hcomp'.congr_deriv hder_eq
  have hL_deriv := hasDerivWithinAt_laplace_linear hX_meas hY_meas hX_nn hY_nn hY_int
  have hR_within : HasDerivWithinAt (fun t : ℝ => Real.exp (-(A₀ + (1 - Real.exp (-t)) * C)))
      (-Real.exp (-A₀) * C) (Set.Ici 0) 0 := hR_deriv.hasDerivWithinAt
  have hL_deriv' : HasDerivWithinAt (fun t : ℝ => ∫ ω, Real.exp (-(X ω + t * Y ω)) ∂P)
      (-Real.exp (-A₀) * C) (Set.Ici 0) 0 := by
    refine hR_within.congr ?_ ?_
    · intro t ht
      exact hLap t ht
    · exact hLap 0 le_rfl
  have hder1 := hL_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hder2 := hL_deriv'.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hder_vals : -∫ ω, Y ω * Real.exp (-X ω) ∂P = -Real.exp (-A₀) * C := by
    rw [← hder1, ← hder2]
  have hfirst : ∫ ω, Y ω * Real.exp (-X ω) ∂P = Real.exp (-A₀) * C := by
    have := congrArg Neg.neg hder_vals
    simpa using this
  have h0lap : ∫ ω, Real.exp (-X ω) ∂P = Real.exp (-A₀) := by
    have h := hLap 0 le_rfl
    simpa using h
  have hreal : ∫ ω, Y ω * Real.exp (-X ω) ∂P = (∫ ω, Real.exp (-X ω) ∂P) * C := by
    rw [h0lap, hfirst]
  have hYexp_int : Integrable (fun ω => Y ω * Real.exp (-X ω)) P := by
    refine Integrable.mono' hY_int ?_ ?_
    · exact (hY_meas.mul (Real.continuous_exp.measurable.comp hX_meas.neg)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      have hexp : Real.exp (-X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hX_nn ω])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hY_nn ω), abs_of_pos (Real.exp_pos _)]
      calc Y ω * Real.exp (-X ω) ≤ Y ω * 1 := mul_le_mul_of_nonneg_left hexp (hY_nn ω)
        _ = Y ω := mul_one _
  have hprod_lint : ∫⁻ ω, expNegENN (Xe ω) * Ye ω ∂P = ENNReal.ofReal (∫ ω, Y ω * Real.exp (-X ω) ∂P) := by
    have hae : (fun ω => expNegENN (Xe ω) * Ye ω) =ᵐ[P]
        fun ω => ENNReal.ofReal (Y ω * Real.exp (-X ω)) := by
      filter_upwards [hXe_fin, hYe_fin] with ω hXf hYf
      have hXdef : X ω = (Xe ω).toReal := rfl
      have hYdef : Y ω = (Ye ω).toReal := rfl
      have hYe_ofReal : Ye ω = ENNReal.ofReal ((Ye ω).toReal) := (ENNReal.ofReal_toReal (ne_of_lt hYf)).symm
      have hstep1 : expNegENN (Xe ω) * Ye ω = ENNReal.ofReal (ENNReal.expNeg (Xe ω)) * ENNReal.ofReal ((Ye ω).toReal) := by
        conv_lhs => rw [hYe_ofReal, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
      calc
        expNegENN (Xe ω) * Ye ω = ENNReal.ofReal (ENNReal.expNeg (Xe ω)) * ENNReal.ofReal ((Ye ω).toReal) := hstep1
        _ = ENNReal.ofReal (ENNReal.expNeg (Xe ω) * (Ye ω).toReal) := by
                rw [ENNReal.ofReal_mul (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        _ = ENNReal.ofReal ((Ye ω).toReal * Real.exp (-X ω)) := by
                congr 1
                rw [ENNReal.expNeg, ite_eq_right (ne_of_lt hXf), hXdef]
                ring
        _ = ENNReal.ofReal (Y ω * Real.exp (-X ω)) := by
                rw [hYdef]
    rw [lintegral_congr_ae hae]
    rw [← ofReal_integral_eq_lintegral_ofReal hYexp_int
      (Eventually.of_forall fun ω => mul_nonneg (hY_nn ω) (Real.exp_pos _).le)]
  have h_exp_lint : ∫⁻ ω, expNegENN (Xe ω) ∂P = ENNReal.ofReal (∫ ω, Real.exp (-X ω) ∂P) := by
    have hint : Integrable (fun ω => ENNReal.expNeg (Xe ω)) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable.comp hXe_meas).aestronglyMeasurable
      · refine Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
    have hL := lintegral_expNegENN_eq_ofReal_integral (P := P) hXe_meas hint
    have hEq : ∫ ω, ENNReal.expNeg (Xe ω) ∂P = ∫ ω, Real.exp (-X ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXe_fin] with ω hω
      dsimp only [X]
      rw [ENNReal.expNeg, ite_eq_right (ne_of_lt hω)]
    rw [hL, hEq]
  have hCe_eq_ofReal : ENNReal.ofReal C = Ce := ENNReal.ofReal_toReal (ne_of_lt hCe_fin)
  calc
    ∫⁻ ω, expNegENN (Xe ω) * Ye ω ∂P = ENNReal.ofReal (∫ ω, Y ω * Real.exp (-X ω) ∂P) := hprod_lint
    _ = ENNReal.ofReal ((∫ ω, Real.exp (-X ω) ∂P) * C) := by rw [hreal]
    _ = ENNReal.ofReal (∫ ω, Real.exp (-X ω) ∂P) * ENNReal.ofReal C := by
        rw [ENNReal.ofReal_mul (integral_nonneg fun ω => (Real.exp_pos _).le)]
    _ = (∫⁻ ω, expNegENN (Xe ω) ∂P) * Ce := by
        rw [← h_exp_lint, hCe_eq_ofReal]
end DirectPoisson
section DirectMeasures
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
/-- The law of `ξ` under the measure with density `ξ B` with respect to `P`. -/
private noncomputable def directLeftMeasure (ξ : Ω → Measure S) (P : Measure Ω) (B : Set S) :
    Measure (Measure S) := (P.withDensity (fun ω => ξ ω B)).map (fun ω => ξ ω)
/-- The mixture of the laws of `ξ + δ_s`, for `s ∈ B`, with respect to the intensity of `ξ`. -/
private noncomputable def directRightMeasure (ξ : Ω → Measure S) (P : Measure Ω) (B : Set S) :
    Measure (Measure S) := ((P.bind ξ).restrict B).bind (fun s => P.map (fun ω => ξ ω + Measure.dirac s))
omit [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S] in
private lemma directLeftMeasure_univ (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) :
    directLeftMeasure ξ P B Set.univ = (P.bind ξ) B := by
  rw [directLeftMeasure, Measure.map_apply hξ MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (Measure.bind_apply hB hξ.aemeasurable).symm
omit [Bornology S] [LocalizedSpace S] in
private lemma directRightMeasure_univ (hξ : Measurable ξ) {B : Set S} :
    directRightMeasure ξ P B Set.univ = (P.bind ξ) B := by
  have hF : Measurable fun s : S => P.map (fun ω => ξ ω + Measure.dirac s) := measurable_map_add_dirac hξ
  rw [directRightMeasure, Measure.bind_apply MeasurableSet.univ hF.aemeasurable]
  have hmap_univ : ∀ s : S, (P.map (fun ω => ξ ω + Measure.dirac s)) Set.univ = 1 := by
    intro s
    have hfm : Measurable fun ω : Ω => ξ ω + Measure.dirac s := (measurable_add_dirac hξ).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfm MeasurableSet.univ]
    simp
  simp [hmap_univ]
omit [IsProbabilityMeasure P] in
private lemma directLeftMeasure_ae_isBoundedlyFinite (hξ : IsRandomMeasure ξ P)
    {B : Set S} :
    ∀ᵐ m ∂directLeftMeasure ξ P B, m.IsBoundedlyFinite := by
  rw [ae_iff]
  let S0 : Set (Measure S) := {m | ¬ m.IsBoundedlyFinite}
  have hS0 : MeasurableSet S0 := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl
  have hnull : P (ξ ⁻¹' S0) = 0 := by
    simpa [S0] using ae_iff.mp hξ.ae_isBoundedlyFinite
  rw [directLeftMeasure, Measure.map_apply hξ.measurable hS0, withDensity_apply _ (hξ.measurable hS0)]
  change ∫⁻ a, ξ a B ∂(P.restrict (ξ ⁻¹' S0)) = 0
  rw [Measure.restrict_eq_zero.mpr hnull]
  simp
private lemma directRightMeasure_ae_isBoundedlyFinite (hξ : IsRandomMeasure ξ P)
    {B : Set S} :
    ∀ᵐ m ∂directRightMeasure ξ P B, m.IsBoundedlyFinite := by
  rw [ae_iff]
  let S0 : Set (Measure S) := {m | ¬ m.IsBoundedlyFinite}
  have hS0 : MeasurableSet S0 := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl
  have hF : Measurable fun s : S => P.map (fun ω => ξ ω + Measure.dirac s) := measurable_map_add_dirac hξ.measurable
  rw [directRightMeasure, Measure.bind_apply hS0 hF.aemeasurable]
  have hzero : ∀ s : S, (P.map (fun ω => ξ ω + Measure.dirac s)) S0 = 0 := by
    intro s
    have hfm : Measurable fun ω : Ω => ξ ω + Measure.dirac s := (measurable_add_dirac hξ.measurable).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfm hS0]
    have hsum_ae : ∀ᵐ ω ∂P, (ξ ω + Measure.dirac s).IsBoundedlyFinite := by
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω using isBoundedlyFinite_add_dirac hω s
    simpa [S0] using ae_iff.mp hsum_ae
  simp [hzero]
omit [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S] in
private lemma lintegral_directLeftMeasure (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B)
    {g : S → ℝ≥0} (hg : Measurable g) :
    ∫⁻ m, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directLeftMeasure ξ P B = ∫⁻ ω, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) * ξ ω B ∂P := by
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  have hm : Measurable fun m : Measure S => expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) := measurable_expNegENN.comp (Measure.measurable_lintegral hg_enn)
  have hdB : Measurable fun ω : Ω => ξ ω B := (Measure.measurable_coe hB).comp hξ
  have hmξ : Measurable fun ω : Ω => expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) := measurable_expNegENN.comp ((Measure.measurable_lintegral hg_enn).comp hξ)
  rw [directLeftMeasure, lintegral_map hm hξ, lintegral_withDensity_eq_lintegral_mul _ hdB hmξ]
  congr 1
  funext ω
  exact mul_comm _ _
omit [Bornology S] [LocalizedSpace S] in
private lemma lintegral_directRightMeasure (hξ : Measurable ξ) {B : Set S}
    {g : S → ℝ≥0} (hg : Measurable g) :
    ∫⁻ m, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directRightMeasure ξ P B = (∫⁻ ω, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P) * (∫⁻ s in B, expNegENN (g s) ∂(P.bind ξ)) := by
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  have hm : Measurable fun m : Measure S => expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) := measurable_expNegENN.comp (Measure.measurable_lintegral hg_enn)
  have hF : Measurable fun s : S => P.map (fun ω => ξ ω + Measure.dirac s) := measurable_map_add_dirac hξ
  rw [directRightMeasure, Measure.lintegral_bind hF.aemeasurable (hm.aemeasurable)]
  have hmeas_ξ : Measurable fun ω : Ω => expNegENN (∫⁻ t, (g t : ℝ≥0∞) ∂ξ ω) := measurable_expNegENN.comp ((Measure.measurable_lintegral hg_enn).comp hξ)
  have hmeas_g : Measurable fun s : S => expNegENN (g s) := measurable_expNegENN.comp hg_enn
  have hinner : ∀ s : S, ∫⁻ m, expNegENN (∫⁻ t, (g t : ℝ≥0∞) ∂m)
      ∂(P.map (fun ω => ξ ω + Measure.dirac s)) = (∫⁻ ω, expNegENN (∫⁻ t, (g t : ℝ≥0∞) ∂ξ ω) ∂P) * expNegENN (g s) := by
    intro s
    have hfm : Measurable fun ω : Ω => ξ ω + Measure.dirac s := (measurable_add_dirac hξ).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hm hfm]
    have hpt : ∀ ω : Ω, ∫⁻ t, (g t : ℝ≥0∞) ∂(ξ ω + Measure.dirac s) = (∫⁻ t, (g t : ℝ≥0∞) ∂ξ ω) + (g s : ℝ≥0∞) := by
      intro ω
      rw [lintegral_add_measure _ (ξ ω) (Measure.dirac s), lintegral_dirac' s hg_enn]
    simp_rw [hpt, Kallenberg.Internal.PointProcesses.expNegENN_add]
    rw [lintegral_mul_const _ hmeas_ξ]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hmeas_g]
omit [LocalizedSpace S] in
private lemma laplace_directMeasure_eq (hξ : IsRandomMeasure ξ P)
    (hPois : IsPoissonProcess ξ (P.bind ξ) P)
    (hμbf : (P.bind ξ).IsBoundedlyFinite)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {g : S → ℝ≥0} (hg : Measurable g) (hg1 : ∀ s, g s ≤ 1)
    (hg_supp : Bornology.IsBounded (Function.support g)) :
    ∫ m, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directLeftMeasure ξ P B = ∫ m, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directRightMeasure ξ P B := by
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  have hφmeas : Measurable fun m : Measure S => ∫⁻ s, (g s : ℝ≥0∞) ∂m := Measure.measurable_lintegral hg_enn
  have hleft_int := lintegral_directLeftMeasure (P := P) (B := B) hξ.measurable hB hg
  have hright_int := lintegral_directRightMeasure (P := P) (B := B) hξ.measurable hg
  have hfirst := mecke_laplace_first_moment (P := P) hPois hμbf hg hg1 hg_supp hB hBb
  have hlint_eq : ∫⁻ m, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directLeftMeasure ξ P B = ∫⁻ m, expNegENN (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂directRightMeasure ξ P B := by
    rw [hleft_int, hright_int]
    exact hfirst
  have hconv1 := integral_expNeg_eq_toReal_lintegral (P := directLeftMeasure ξ P B) hφmeas
  have hconv2 := integral_expNeg_eq_toReal_lintegral (P := directRightMeasure ξ P B) hφmeas
  rw [hconv1, hconv2, hlint_eq]
/-- The two measures of the direct part of the Mecke equation coincide. -/
private lemma directLeftMeasure_eq_directRightMeasure (hξ : IsRandomMeasure ξ P)
    (hPois : IsPoissonProcess ξ (P.bind ξ) P) (hμbf : (P.bind ξ).IsBoundedlyFinite)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    directLeftMeasure ξ P B = directRightMeasure ξ P B := by
  classical
  have hμB_fin : (P.bind ξ) B < ∞ := hμbf.measure_lt_top_of_isBounded hBb
  have hR₁_univ := directLeftMeasure_univ (P := P) hξ.measurable hB
  have hR₂_univ := directRightMeasure_univ (P := P) (B := B) hξ.measurable
  by_cases h0 : (P.bind ξ) B = 0
  · have hR₁0 : directLeftMeasure ξ P B = 0 := by
      rw [← Measure.measure_univ_eq_zero, hR₁_univ, h0]
    have hR₂0 : directRightMeasure ξ P B = 0 := by
      rw [← Measure.measure_univ_eq_zero, hR₂_univ, h0]
    rw [hR₁0, hR₂0]
  · have hfin : (P.bind ξ) B ≠ ∞ := ne_of_lt hμB_fin
    let c : ℝ≥0∞ := ((P.bind ξ) B)⁻¹
    let P₁ : Measure (Measure S) := c • directLeftMeasure ξ P B
    let P₂ : Measure (Measure S) := c • directRightMeasure ξ P B
    have hP₁ : IsProbabilityMeasure P₁ := by
      refine ⟨?_⟩
      simp only [P₁, Measure.smul_apply, smul_eq_mul, hR₁_univ]
      exact ENNReal.inv_mul_cancel h0 hfin
    have hP₂ : IsProbabilityMeasure P₂ := by
      refine ⟨?_⟩
      simp only [P₂, Measure.smul_apply, smul_eq_mul, hR₂_univ]
      exact ENNReal.inv_mul_cancel h0 hfin
    have hrm₁ : IsRandomMeasure (fun m : Measure S => m) P₁ := by
      refine ⟨measurable_id, ?_⟩
      have hR := directLeftMeasure_ae_isBoundedlyFinite (P := P) (B := B) hξ
      rw [ae_iff] at hR ⊢
      simp [P₁, hR]
    have hrm₂ : IsRandomMeasure (fun m : Measure S => m) P₂ := by
      refine ⟨measurable_id, ?_⟩
      have hR := directRightMeasure_ae_isBoundedlyFinite (P := P) (B := B) hξ
      rw [ae_iff] at hR ⊢
      simp [P₂, hR]
    have hlaplace : ∀ g : S → ℝ≥0, IsSimpleOver {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} g → (∀ s, g s ≤ 1) → ∫ m, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂P₁ = ∫ m, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂m) ∂P₂ := by
      intro g hg hg1
      have hspec := (Kallenberg.Internal.PointProcesses.isSimpleOver_spec
        Kallenberg.Internal.PointProcesses.isDissectingSemiring_boundedMeasurable).1 g hg
      have hg_meas : Measurable g := hspec.1
      have hg_supp : Bornology.IsBounded (Function.support g) := hspec.2.2
      have hRlap := laplace_directMeasure_eq (P := P) hξ hPois hμbf hB hBb hg_meas hg1 hg_supp
      simp only [P₁, P₂, integral_smul_measure, hRlap]
    have hC : IsDissectingSemiring {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} := Kallenberg.Internal.PointProcesses.isDissectingSemiring_boundedMeasurable
    have hident : IdentDistrib (fun m : Measure S => m) (fun m : Measure S => m) P₁ P₂ := Kallenberg.identDistrib_of_integral_expNeg_eq_simple_le_one hrm₁ hrm₂ hC hlaplace
    have hPeq : P₁ = P₂ := by
      simpa using hident.map_eq
    have hscale : (P.bind ξ) B * c = 1 := ENNReal.mul_inv_cancel h0 hfin
    have hR₁_eq : (P.bind ξ) B • P₁ = directLeftMeasure ξ P B := by
      simp only [P₁, smul_smul, hscale, one_smul]
    have hR₂_eq : (P.bind ξ) B • P₂ = directRightMeasure ξ P B := by
      simp only [P₂, smul_smul, hscale, one_smul]
    rw [← hR₁_eq, ← hR₂_eq, hPeq]
omit [IsProbabilityMeasure P] in
private lemma campbellMeasure_prod_apply (hξ : IsRandomMeasure ξ P)
    {B : Set S} (hB : MeasurableSet B) {A : Set (Measure S)} (hA : MeasurableSet A) :
    campbellMeasure ξ (fun ω => ξ ω) P (B ×ˢ A) = directLeftMeasure ξ P B A := by
  have hprod : MeasurableSet (B ×ˢ A) := hB.prod hA
  have h1 := Kallenberg.Internal.PalmMeasures.lintegral_campbellMeasure (P := P) hξ
    (η := fun ω : Ω => ξ ω) hξ.measurable
    (f := (B ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hprod)
  have h1' : campbellMeasure ξ (fun ω => ξ ω) P (B ×ˢ A) = ∫⁻ ω, ∫⁻ s, (B ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (s, ξ ω) ∂ξ ω ∂P := by
    rw [lintegral_indicator hprod (fun _ => (1 : ℝ≥0∞))] at h1
    simpa only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] using h1
  have hinner : ∀ ω : Ω, ∫⁻ s, (B ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (s, ξ ω) ∂ξ ω = A.indicator (fun m : Measure S => m B) (ξ ω) := by
    intro ω
    by_cases hmem : ξ ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      have hfun : (fun s : S => (B ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (s, ξ ω)) = B.indicator (1 : S → ℝ≥0∞) := by
        funext s
        by_cases hs : s ∈ B <;> simp [hs, hmem]
      rw [hfun, lintegral_indicator_one hB]
    · rw [Set.indicator_of_notMem hmem]
      have hfun : (fun s : S => (B ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (s, ξ ω)) = fun _ => 0 := by
        funext s
        by_cases hs : s ∈ B <;> simp [hs, hmem]
      rw [hfun]
      simp
  rw [h1']
  simp_rw [hinner]
  rw [directLeftMeasure, Measure.map_apply hξ.measurable hA, withDensity_apply _ (hξ.measurable hA)]
  rw [← lintegral_indicator (hξ.measurable hA)]
  refine lintegral_congr fun ω => ?_
  by_cases hmem : ξ ω ∈ A <;> simp [Set.indicator, hmem]
omit [Bornology S] [LocalizedSpace S] in
private lemma measurable_map_prod_add_dirac {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    Measurable fun s : S => P.map (fun ω => (s, ξ ω + Measure.dirac s)) := by
  have := isSFiniteKernel_addDiracKernel (P.map ξ)
  have h (s : S) : P.map (fun ω => (s, ξ ω + Measure.dirac s)) =
      (Kernel.deterministic id measurable_id ×ₖ addDiracKernel (P.map ξ)) s := by
    have hadd : Measurable fun ω => ξ ω + Measure.dirac s := hξ.add measurable_const
    rw [Kernel.prod_apply, Kernel.deterministic_apply, addDiracKernel_map_apply hξ, Measure.dirac_prod, Measure.map_map measurable_prodMk_left hadd]
    rfl
  simp_rw [h]
  exact Kernel.measurable _
omit [Bornology S] [LocalizedSpace S] in
private lemma bind_shift_prod_apply (hξ : Measurable ξ)
    {B : Set S} (hB : MeasurableSet B) {A : Set (Measure S)} (hA : MeasurableSet A) :
    ((P.bind ξ).bind (fun s => P.map (fun ω => (s, ξ ω + Measure.dirac s)))) (B ×ˢ A) = directRightMeasure ξ P B A := by
  have hF : Measurable fun s : S => P.map (fun ω => (s, ξ ω + Measure.dirac s)) := measurable_map_prod_add_dirac (P := P) hξ
  have hF2 : Measurable fun s : S => P.map (fun ω => ξ ω + Measure.dirac s) := measurable_map_add_dirac (P := P) hξ
  rw [Measure.bind_apply (hB.prod hA) hF.aemeasurable]
  rw [directRightMeasure, Measure.bind_apply hA hF2.aemeasurable]
  have hinner : ∀ s : S, (P.map (fun ω => (s, ξ ω + Measure.dirac s))) (B ×ˢ A) = B.indicator (fun s => (P.map (fun ω => ξ ω + Measure.dirac s)) A) s := by
    intro s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
      have hfm : Measurable fun ω : Ω => (s, ξ ω + Measure.dirac s) := measurable_const.prodMk
          ((measurable_add_dirac hξ).comp (measurable_const.prodMk measurable_id))
      rw [Measure.map_apply hfm (hB.prod hA)]
      have hpre : (fun ω : Ω => (s, ξ ω + Measure.dirac s)) ⁻¹' (B ×ˢ A) = {ω | ξ ω + Measure.dirac s ∈ A} := by
        ext ω
        simp [hs]
      rw [hpre]
      have hfm2 : Measurable fun ω : Ω => ξ ω + Measure.dirac s := (measurable_add_dirac hξ).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hfm2 hA]
      rfl
    · rw [Set.indicator_of_notMem hs]
      have hfm : Measurable fun ω : Ω => (s, ξ ω + Measure.dirac s) := measurable_const.prodMk
          ((measurable_add_dirac hξ).comp (measurable_const.prodMk measurable_id))
      rw [Measure.map_apply hfm (hB.prod hA)]
      have hpre : (fun ω : Ω => (s, ξ ω + Measure.dirac s)) ⁻¹' (B ×ˢ A) = ∅ := by
        ext ω
        simp [hs]
      rw [hpre, measure_empty]
  simp_rw [hinner]
  rw [lintegral_indicator hB (fun s => (P.map (fun ω => ξ ω + Measure.dirac s)) A)]
private lemma campbellMeasure_eq_bind_shift (hξ : IsRandomMeasure ξ P)
    (hPois : IsPoissonProcess ξ (P.bind ξ) P) (hμbf : (P.bind ξ).IsBoundedlyFinite) :
    campbellMeasure ξ (fun ω => ξ ω) P = (P.bind ξ).bind (fun s => P.map (fun ω => (s, ξ ω + Measure.dirac s))) := by
  classical
  let CB : Set (Set S) := {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B}
  let D : Set (Set (Measure S)) := {A : Set (Measure S) | MeasurableSet A}
  let C : Set (Set (S × Measure S)) := Set.image2 (· ×ˢ ·) CB D
  have hCB_gen : MeasurableSpace.generateFrom CB = ‹MeasurableSpace S› := Kallenberg.Internal.PointProcesses.isDissectingSemiring_boundedMeasurable.generate
  have hCB_span : IsCountablySpanning CB := by
    refine ⟨LocalizedSpace.seq S, ?_, LocalizedSpace.iUnion_seq⟩
    intro n
    exact ⟨LocalizedSpace.measurableSet_seq n, LocalizedSpace.isBounded_seq n⟩
  have hgen : (inferInstance : MeasurableSpace (S × Measure S)) = MeasurableSpace.generateFrom C := by
    have h := generateFrom_eq_prod hCB_gen MeasurableSpace.generateFrom_measurableSet hCB_span
      (isCountablySpanning_measurableSet (α := Measure S))
    exact h.symm
  have hpiCB : IsPiSystem CB := by
    intro B₁ h₁ B₂ h₂ _
    exact ⟨h₁.1.inter h₂.1, h₁.2.subset Set.inter_subset_left⟩
  have hpi : IsPiSystem C := hpiCB.prod MeasurableSpace.isPiSystem_measurableSet
  let K : ℕ → Set (S × Measure S) := fun n => LocalizedSpace.seq S n ×ˢ Set.univ
  have hcover : ⋃ n, K n = Set.univ := by
    ext p
    constructor
    · intro _; trivial
    · intro _
      have hp : p.1 ∈ ⋃ n, LocalizedSpace.seq S n := by
        rw [LocalizedSpace.iUnion_seq]
        trivial
      rw [Set.mem_iUnion] at hp ⊢
      obtain ⟨n, hn⟩ := hp
      exact ⟨n, hn, trivial⟩
  have hKmem : ∀ n, K n ∈ C := by
    intro n
    refine Set.mem_image2_of_mem
      ⟨LocalizedSpace.measurableSet_seq n, LocalizedSpace.isBounded_seq n⟩ ?_
    change MeasurableSet (Set.univ : Set (Measure S))
    exact MeasurableSet.univ
  have hμK : ∀ n, campbellMeasure ξ (fun ω => ξ ω) P (K n) ≠ ∞ := by
    intro n
    rw [show K n = LocalizedSpace.seq S n ×ˢ Set.univ from rfl, campbellMeasure_prod_apply hξ (LocalizedSpace.measurableSet_seq n) MeasurableSet.univ, directLeftMeasure_univ (P := P) hξ.measurable (LocalizedSpace.measurableSet_seq n)]
    exact (hμbf.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
  refine Measure.ext_of_generateFrom_of_iUnion C K hgen hpi hcover hKmem hμK ?_
  rintro s ⟨B, hB, A, hA, rfl⟩
  rw [campbellMeasure_prod_apply hξ hB.1 hA, bind_shift_prod_apply hξ.measurable hB.1 hA, directLeftMeasure_eq_directRightMeasure hξ hPois hμbf hB.1 hB.2]
end DirectMeasures
section ConverseODE
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
omit [LocalizedSpace S] in
private lemma mecke_ode_bounded
    (hξ : IsRandomMeasure ξ P)
    (hmecke : ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ))
    {g : S → ℝ≥0} (hg : Measurable g)
    (hgμ : ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) < ∞)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω).toReal * Real.exp (-t * (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω).toReal) ∂P = (∫ ω, Real.exp (-t * (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω).toReal) ∂P) * (∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) := by
  classical
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  let Xe : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω
  let X : Ω → ℝ := fun ω => (Xe ω).toReal
  have hXe_meas : Measurable Xe := (Measure.measurable_lintegral hg_enn).comp hξ.measurable
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp hXe_meas
  have hX_nn : ∀ ω, 0 ≤ X ω := fun _ => ENNReal.toReal_nonneg
  have hXe_fin : ∀ᵐ ω ∂P, Xe ω < ∞ := by
    have hM := hmecke (fun p : S × Measure S => (g p.1 : ℝ≥0∞))
      (hg_enn.comp measurable_fst)
    have hR : ∫⁻ s, ∫⁻ ω, (g s : ℝ≥0∞) ∂P ∂(P.bind ξ) = ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) := by
      congr 1
      funext s
      simp
    have hL : ∫⁻ ω, ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω ∂P = ∫⁻ ω, Xe ω ∂P := rfl
    have hInt : ∫⁻ ω, Xe ω ∂P < ∞ := by
      rw [← hL, hM, hR]
      exact hgμ
    exact ae_lt_top hXe_meas (ne_of_lt hInt)
  have hX_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) = Xe ω := hXe_fin.mono fun ω hω => ENNReal.ofReal_toReal (ne_of_lt hω)
  have hX_lint_lt : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ∞ := by
    rw [lintegral_congr_ae hX_ofReal]
    have hM := hmecke (fun p : S × Measure S => (g p.1 : ℝ≥0∞))
      (hg_enn.comp measurable_fst)
    have hR : ∫⁻ s, ∫⁻ ω, (g s : ℝ≥0∞) ∂P ∂(P.bind ξ) = ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) := by
      congr 1
      funext s
      simp
    have hL : ∫⁻ ω, ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω ∂P = ∫⁻ ω, Xe ω ∂P := rfl
    rw [← hL, hM, hR]
    exact hgμ
  have hX_int : Integrable X P := ⟨hX_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX_nn)).mpr hX_lint_lt⟩
  have hgs_lint_lt : ∫⁻ s, ENNReal.ofReal (g s : ℝ) ∂(P.bind ξ) < ∞ := by
    have hfun : (fun s : S => ENNReal.ofReal (g s : ℝ)) = fun s : S => (g s : ℝ≥0∞) := by
      funext s
      simp
    rw [hfun]
    exact hgμ
  have hgs_int : Integrable (fun s : S => (g s : ℝ)) (P.bind ξ) := ⟨(NNReal.continuous_coe.measurable.comp hg).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => NNReal.coe_nonneg _)).mpr
        hgs_lint_lt⟩
  let Fe : S × Measure S → ℝ≥0∞ := fun p =>
    (g p.1 : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * ∫⁻ u, (g u : ℝ≥0∞) ∂p.2)
  have hFe_meas : Measurable Fe := by
    have h1 : Measurable fun p : S × Measure S => (g p.1 : ℝ≥0∞) := hg_enn.comp measurable_fst
    have h2 : Measurable fun p : S × Measure S => ∫⁻ u, (g u : ℝ≥0∞) ∂p.2 := (Measure.measurable_lintegral hg_enn).comp measurable_snd
    exact h1.mul (measurable_expNegENN.comp (measurable_const.mul h2))
  have hmeas_Xt : Measurable fun ω : Ω => expNegENN (ENNReal.ofReal t * Xe ω) := measurable_expNegENN.comp (measurable_const.mul hXe_meas)
  have hmeas_gt : Measurable fun s : S => (g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞)) := hg_enn.mul (measurable_expNegENN.comp (measurable_const.mul hg_enn))
  have hmecke_Fe := hmecke Fe hFe_meas
  have hL_eval : ∫⁻ ω, ∫⁻ s, Fe (s, ξ ω) ∂ξ ω ∂P = ∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) * Xe ω ∂P := by
    refine lintegral_congr fun ω => ?_
    dsimp only [Fe, Xe]
    rw [lintegral_mul_const _ hg_enn, mul_comm]
  have hR_eval : ∫⁻ s, ∫⁻ ω, Fe (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) = (∫⁻ s, (g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞)) ∂(P.bind ξ)) * (∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) ∂P) := by
    have hinner : ∀ s : S, ∫⁻ ω, Fe (s, ξ ω + Measure.dirac s) ∂P = ((g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞))) * (∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) ∂P) := by
      intro s
      have hpt : ∀ ω : Ω, Fe (s, ξ ω + Measure.dirac s) = ((g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞))) * expNegENN (ENNReal.ofReal t * Xe ω) := by
        intro ω
        dsimp only [Fe, Xe]
        rw [lintegral_add_measure _ (ξ ω) (Measure.dirac s), lintegral_dirac' s hg_enn]
        rw [mul_add, Kallenberg.Internal.PointProcesses.expNegENN_add]
        ring
      simp_rw [hpt]
      rw [lintegral_const_mul _ hmeas_Xt]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hmeas_gt]
  have hXexp_int : Integrable (fun ω : Ω => X ω * Real.exp (-t * X ω)) P := by
    refine Integrable.mono' hX_int ?_ ?_
    · exact (hX_meas.mul (Real.continuous_exp.measurable.comp (hX_meas.const_mul (-t)))).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      have hexp : Real.exp (-t * X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, ht])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX_nn ω), abs_of_pos (Real.exp_pos _)]
      calc X ω * Real.exp (-t * X ω) ≤ X ω * 1 := mul_le_mul_of_nonneg_left hexp (hX_nn ω)
        _ = X ω := mul_one _
  have hExp_int : Integrable (fun ω : Ω => Real.exp (-t * X ω)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (Real.continuous_exp.measurable.comp (hX_meas.const_mul (-t))).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω, ht])
  have hgt_int : Integrable (fun s : S => (g s : ℝ) * Real.exp (-(t * (g s : ℝ)))) (P.bind ξ) := by
    refine Integrable.mono' hgs_int ?_ ?_
    · exact ((NNReal.continuous_coe.measurable.comp hg).mul
        (Real.continuous_exp.measurable.comp
          ((NNReal.continuous_coe.measurable.comp hg).const_mul t |>.neg))).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      have hexp : Real.exp (-(t * (g s : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (g s), ht])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_pos (Real.exp_pos _)]
      calc (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ≤ (g s : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (NNReal.coe_nonneg _)
        _ = (g s : ℝ) := mul_one _
  have hL_real : ∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) * Xe ω ∂P = ENNReal.ofReal (∫ ω, X ω * Real.exp (-t * X ω) ∂P) := by
    have hae : (fun ω : Ω => expNegENN (ENNReal.ofReal t * Xe ω) * Xe ω) =ᵐ[P]
        fun ω => ENNReal.ofReal (X ω * Real.exp (-t * X ω)) := by
      filter_upwards [hXe_fin] with ω hXf
      have hXeq : ENNReal.ofReal (X ω) = Xe ω := ENNReal.ofReal_toReal (ne_of_lt hXf)
      conv_lhs => rw [← hXeq, ← ENNReal.ofReal_mul ht, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, Kallenberg.Internal.PointProcesses.expNeg_ofReal (mul_nonneg ht ENNReal.toReal_nonneg)]
      rw [show -(t * X ω) = (-t) * X ω by ring]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring
    rw [lintegral_congr_ae hae]
    rw [← ofReal_integral_eq_lintegral_ofReal hXexp_int
      (Eventually.of_forall fun ω => mul_nonneg (hX_nn ω) (Real.exp_pos _).le)]
  have hXexp_lint : ∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) ∂P = ENNReal.ofReal (∫ ω, Real.exp (-t * X ω) ∂P) := by
    have hae : (fun ω : Ω => expNegENN (ENNReal.ofReal t * Xe ω)) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp (-t * X ω)) := by
      filter_upwards [hXe_fin] with ω hXf
      have hXeq : ENNReal.ofReal (X ω) = Xe ω := ENNReal.ofReal_toReal (ne_of_lt hXf)
      conv_lhs => rw [← hXeq, ← ENNReal.ofReal_mul ht, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, Kallenberg.Internal.PointProcesses.expNeg_ofReal (mul_nonneg ht ENNReal.toReal_nonneg)]
      rw [show -(t * X ω) = (-t) * X ω by ring]
    rw [lintegral_congr_ae hae]
    rw [← ofReal_integral_eq_lintegral_ofReal hExp_int
      (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  have hS_lint : ∫⁻ s, (g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞)) ∂(P.bind ξ) = ENNReal.ofReal (∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) := by
    have hae : (fun s : S => (g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞))) = fun s : S => ENNReal.ofReal ((g s : ℝ) * Real.exp (-(t * (g s : ℝ)))) := by
      funext s
      have hgs_eq : (g s : ℝ≥0∞) = ENNReal.ofReal (g s : ℝ) := by simp
      rw [hgs_eq, ← ENNReal.ofReal_mul ht, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, Kallenberg.Internal.PointProcesses.expNeg_ofReal (mul_nonneg ht (NNReal.coe_nonneg _))]
      rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg (g s))]
    rw [hae]
    rw [← ofReal_integral_eq_lintegral_ofReal hgt_int
      (Eventually.of_forall fun s => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le)]
  have hENN : ENNReal.ofReal (∫ ω, X ω * Real.exp (-t * X ω) ∂P) = ENNReal.ofReal ((∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) * (∫ ω, Real.exp (-t * X ω) ∂P)) := by
    calc
      ENNReal.ofReal (∫ ω, X ω * Real.exp (-t * X ω) ∂P) = ∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) * Xe ω ∂P := hL_real.symm
      _ = ∫⁻ s, ∫⁻ ω, Fe (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := by
            rw [← hL_eval, hmecke_Fe]
      _ = (∫⁻ s, (g s : ℝ≥0∞) * expNegENN (ENNReal.ofReal t * (g s : ℝ≥0∞)) ∂(P.bind ξ)) * (∫⁻ ω, expNegENN (ENNReal.ofReal t * Xe ω) ∂P) := hR_eval
      _ = ENNReal.ofReal (∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) * ENNReal.ofReal (∫ ω, Real.exp (-t * X ω) ∂P) := by rw [hS_lint, hXexp_lint]
      _ = ENNReal.ofReal ((∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) * (∫ ω, Real.exp (-t * X ω) ∂P)) := by
            rw [ENNReal.ofReal_mul (integral_nonneg fun s =>
              mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le)]
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun ω => mul_nonneg (hX_nn ω) (Real.exp_pos _).le)
    (mul_nonneg (integral_nonneg fun s => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le)
      (integral_nonneg fun ω => (Real.exp_pos _).le))).1 hENN
  calc
    ∫ ω, X ω * Real.exp (-t * X ω) ∂P = (∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) * (∫ ω, Real.exp (-t * X ω) ∂P) := hreal
    _ = (∫ ω, Real.exp (-t * X ω) ∂P) * (∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)) := mul_comm _ _
private lemma integral_oneSubExpNeg_eq_toReal_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0} (hg : Measurable g) :
    ∫ x, (1 - Real.exp (-(g x : ℝ))) ∂μ = (∫⁻ x, ENNReal.oneSubExpNeg (g x) ∂μ).toReal := by
  have hg_enn : Measurable fun x => (g x : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  have hmeas : AEMeasurable (fun x => ENNReal.oneSubExpNeg (g x)) μ := (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg_enn).aemeasurable
  have hfin : ∀ᵐ x ∂μ, ENNReal.oneSubExpNeg (g x) < ∞ := Eventually.of_forall fun x =>
      lt_of_le_of_lt (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _) ENNReal.one_lt_top
  have htoReal : ∀ x, (ENNReal.oneSubExpNeg (g x)).toReal = 1 - Real.exp (-(g x : ℝ)) := by
    intro x
    rw [show ENNReal.oneSubExpNeg (g x) = ENNReal.oneSubExpNeg (ENNReal.ofReal (g x : ℝ)) by simp, Kallenberg.Internal.PointProcesses.oneSubExpNeg_ofReal (NNReal.coe_nonneg _)]
    have hnonneg : 0 ≤ 1 - Real.exp (-(g x : ℝ)) := by
      have hexp : Real.exp (-(g x : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_nonneg (g x)])
      linarith
    exact ENNReal.toReal_ofReal hnonneg
  calc
    ∫ x, (1 - Real.exp (-(g x : ℝ))) ∂μ = ∫ x, (ENNReal.oneSubExpNeg (g x)).toReal ∂μ := by
            congr 1
            funext x
            exact (htoReal x).symm
    _ = (∫⁻ x, ENNReal.oneSubExpNeg (g x) ∂μ).toReal := MeasureTheory.integral_toReal hmeas hfin
private lemma continuousOn_Icc_eq_of_const_Ioo {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hconst : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, f x = f y) :
    f 0 = f 1 := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1
    ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have hmem0 : ∀ n : ℕ, (1 : ℝ) / (n + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    refine ⟨by positivity, ?_⟩
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    exact (div_lt_one (by positivity)).mpr h2
  have hmem1 : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have hlt : (1 : ℝ) / (n + 2) < 1 := (div_lt_one (by positivity)).mpr h2
    have hpos : (0 : ℝ) < 1 / (n + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hhalf : ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h0 : f 0 = f ((1 : ℝ) / 2) := by
    have ht : Tendsto (fun n : ℕ => f (1 / (n + 2 : ℝ))) atTop (𝓝 (f 0)) := (hcont 0 (by norm_num)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hlim, Eventually.of_forall fun n => ⟨(hmem0 n).1.le, (hmem0 n).2.le⟩⟩
    have hc : (fun n : ℕ => f (1 / (n + 2 : ℝ))) =ᶠ[atTop] fun _ => f ((1 : ℝ) / 2) := Eventually.of_forall fun n => hconst _ (hmem0 n) _ hhalf
    exact tendsto_nhds_unique (ht.congr' hc) tendsto_const_nhds
  have h1 : f 1 = f ((1 : ℝ) / 2) := by
    have hlim1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      simpa using this
    have ht : Tendsto (fun n : ℕ => f (1 - 1 / (n + 2 : ℝ))) atTop (𝓝 (f 1)) := (hcont 1 (by norm_num)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hlim1, Eventually.of_forall fun n => ⟨(hmem1 n).1.le, (hmem1 n).2.le⟩⟩
    have hc : (fun n : ℕ => f (1 - 1 / (n + 2 : ℝ))) =ᶠ[atTop] fun _ => f ((1 : ℝ) / 2) := Eventually.of_forall fun n => hconst _ (hmem1 n) _ hhalf
    exact tendsto_nhds_unique (ht.congr' hc) tendsto_const_nhds
  rw [h0, h1]
end ConverseODE
section ConverseLaplace
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure S}
private lemma laplace_eq_of_mecke_bounded
    (hξ : IsRandomMeasure ξ P)
    (hmecke : ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ))
    {g : S → ℝ≥0} (hg : Measurable g)
    (hgμ : ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) < ∞) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (g s) ∂(P.bind ξ)) := by
  classical
  have hg_enn : Measurable fun s : S => (g s : ℝ≥0∞) := ENNReal.continuous_coe.measurable.comp hg
  let Xe : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω
  let X : Ω → ℝ := fun ω => (Xe ω).toReal
  let A₀e : ℝ≥0∞ := ∫⁻ s, ENNReal.oneSubExpNeg (g s) ∂(P.bind ξ)
  let A₀ : ℝ := A₀e.toReal
  have hXe_meas : Measurable Xe := (Measure.measurable_lintegral hg_enn).comp hξ.measurable
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp hXe_meas
  have hX_nn : ∀ ω, 0 ≤ X ω := fun _ => ENNReal.toReal_nonneg
  have hXe_fin : ∀ᵐ ω ∂P, Xe ω < ∞ := by
    have hM := hmecke (fun p : S × Measure S => (g p.1 : ℝ≥0∞))
      (hg_enn.comp measurable_fst)
    have hR : ∫⁻ s, ∫⁻ ω, (g s : ℝ≥0∞) ∂P ∂(P.bind ξ) = ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) := by
      congr 1; funext s; simp
    have hL : ∫⁻ ω, ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω ∂P = ∫⁻ ω, Xe ω ∂P := rfl
    exact ae_lt_top hXe_meas (by rw [← hL, hM, hR]; exact ne_of_lt hgμ)
  have hX_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) = Xe ω := hXe_fin.mono fun ω hω => ENNReal.ofReal_toReal (ne_of_lt hω)
  have hX_lint_lt : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ∞ := by
    rw [lintegral_congr_ae hX_ofReal]
    have hM := hmecke (fun p : S × Measure S => (g p.1 : ℝ≥0∞))
      (hg_enn.comp measurable_fst)
    have hR : ∫⁻ s, ∫⁻ ω, (g s : ℝ≥0∞) ∂P ∂(P.bind ξ) = ∫⁻ s, (g s : ℝ≥0∞) ∂(P.bind ξ) := by
      congr 1; funext s; simp
    have hL : ∫⁻ ω, ∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω ∂P = ∫⁻ ω, Xe ω ∂P := rfl
    rw [← hL, hM, hR]; exact hgμ
  have hX_int : Integrable X P := ⟨hX_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX_nn)).mpr hX_lint_lt⟩
  have hgs_int : Integrable (fun s : S => (g s : ℝ)) (P.bind ξ) := by
    have hlt : ∫⁻ s, ENNReal.ofReal (g s : ℝ) ∂(P.bind ξ) < ∞ := by
      rw [show (fun s : S => ENNReal.ofReal (g s : ℝ)) = fun s => (g s : ℝ≥0∞) by
        funext s; simp]
      exact hgμ
    exact ⟨(NNReal.continuous_coe.measurable.comp hg).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => NNReal.coe_nonneg _)).mpr hlt⟩
  have hA₀e_fin : A₀e < ∞ := by
    exact lt_of_le_of_lt (lintegral_mono fun s => oneSubExpNeg_le_self (g s)) hgμ
  let φ : ℝ → ℝ := fun t => ∫ ω, Real.exp (-t * X ω) ∂P
  let Ψ : ℝ → ℝ := fun t => ∫ s, (1 - Real.exp (-(t * (g s : ℝ)))) ∂(P.bind ξ)
  let ψ : ℝ → ℝ := fun t => ∫ s, (g s : ℝ) * Real.exp (-(t * (g s : ℝ))) ∂(P.bind ξ)
  let F : ℝ → ℝ := fun t => φ t * Real.exp (Ψ t)
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (-∫ ω, X ω * Real.exp (-t * X ω) ∂P) t := fun t ht => hasDerivAt_laplace_integral hX_meas hX_nn hX_int ht
  have hΨ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt Ψ (ψ t) t := fun t ht => hasDerivAt_oneSubExpNeg_integral hg hgs_int ht
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have hφ := hφ_deriv t ht.1
    have hψ := hΨ_deriv t ht.1
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (Ψ u)) (Real.exp (Ψ t) * ψ t) t := (Real.hasDerivAt_exp (Ψ t)).comp t hψ
    have hmul := hφ.mul hexp
    have hODE := mecke_ode_bounded (P := P) hξ (fun f hf => hmecke f hf) hg hgμ ht.1.le
    have hderiv_eq : (-∫ ω, X ω * Real.exp (-t * X ω) ∂P) * Real.exp (Ψ t) + (∫ ω, Real.exp (-t * X ω) ∂P) * (Real.exp (Ψ t) * ψ t) = 0 := by
      have hD : ∫ ω, X ω * Real.exp (-t * X ω) ∂P = (∫ ω, Real.exp (-t * X ω) ∂P) * ψ t := hODE
      rw [hD]; ring
    have hder : HasDerivAt (fun u : ℝ => φ u * Real.exp (Ψ u)) 0 t := hmul.congr_deriv hderiv_eq
    simpa [F] using hder
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_laplace_integral hX_meas hX_nn
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) := continuousOn_oneSubExpNeg_integral hg hgs_int
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have hexp_cont : ContinuousOn (fun t : ℝ => Real.exp (Ψ t)) (Set.Icc 0 1) := Real.continuous_exp.comp_continuousOn hΨ_cont
    exact hφ_cont.mul hexp_cont
  have hF_const : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, F x = F y := by
    have hs : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
    have hdiff : DifferentiableOn ℝ F (Set.Ioo (0 : ℝ) 1) := fun t ht =>
      (hF_deriv t ht).differentiableAt.differentiableWithinAt
    have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fderivWithin ℝ F (Set.Ioo (0 : ℝ) 1) t = 0 := by
      intro t ht
      rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
      have hf' : HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) t := (hF_deriv t ht).hasFDerivAt
      rw [hf'.fderiv]
      simp
    intro x hx y hy
    exact Convex.is_const_of_fderivWithin_eq_zero hs hdiff hder hx hy
  have hF_end : F 0 = F 1 := continuousOn_Icc_eq_of_const_Ioo hF_cont hF_const
  have hF0 : F 0 = 1 := by
    dsimp only [F, φ, Ψ]
    simp
  have hF1 : F 1 = (∫ ω, Real.exp (-X ω) ∂P) * Real.exp (∫ s, (1 - Real.exp (-(g s : ℝ))) ∂(P.bind ξ)) := by
    dsimp only [F, φ, Ψ]
    simp only [neg_one_mul, one_mul]
  have hmul_eq : (∫ ω, Real.exp (-X ω) ∂P) * Real.exp (∫ s, (1 - Real.exp (-(g s : ℝ))) ∂(P.bind ξ)) = 1 := by
    rw [← hF1, ← hF_end, hF0]
  have hphi1 : ∫ ω, Real.exp (-X ω) ∂P = Real.exp (-∫ s, (1 - Real.exp (-(g s : ℝ))) ∂(P.bind ξ)) := by
    have hne : Real.exp (∫ s, (1 - Real.exp (-(g s : ℝ))) ∂(P.bind ξ)) ≠ 0 := Real.exp_ne_zero _
    have hdiv := eq_div_of_mul_eq hne hmul_eq
    rw [hdiv, one_div, ← Real.exp_neg]
  have hPsi1 : ∫ s, (1 - Real.exp (-(g s : ℝ))) ∂(P.bind ξ) = A₀ := by
    rw [integral_oneSubExpNeg_eq_toReal_lintegral hg]
  have hphi1' : ∫ ω, Real.exp (-X ω) ∂P = Real.exp (-A₀) := by
    rw [hphi1, hPsi1]
  have hXe_exp_eq : (fun ω : Ω => ENNReal.expNeg (Xe ω)) =ᵐ[P] fun ω => Real.exp (-X ω) := by
    filter_upwards [hXe_fin] with ω hω
    dsimp only [X]
    rw [ENNReal.expNeg, ite_eq_right (ne_of_lt hω)]
  have hA0_exp : Real.exp (-A₀) = ENNReal.expNeg A₀e := by
    dsimp only [A₀]
    rw [ENNReal.expNeg, ite_eq_right (ne_of_lt hA₀e_fin)]
  calc
    ∫ ω, ENNReal.expNeg (Xe ω) ∂P = ∫ ω, Real.exp (-X ω) ∂P := integral_congr_ae hXe_exp_eq
    _ = Real.exp (-A₀) := hphi1'
    _ = ENNReal.expNeg A₀e := hA0_exp
private lemma iSup_min_natCast (x : ℝ≥0∞) : (⨆ n : ℕ, min x (n : ℝ≥0∞)) = x :=
  (inf_iSup_eq x _).symm.trans (by rw [ENNReal.iSup_natCast, inf_top_eq])
private lemma laplace_eq_of_mecke
    (hξ : IsRandomMeasure ξ P) [SigmaFinite (P.bind ξ)]
    (hmecke : ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ))
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂(P.bind ξ)) := by
  classical
  let μ : Measure S := P.bind ξ
  have : SigmaFinite μ := by change SigmaFinite (P.bind ξ); infer_instance
  let B : ℕ → Set S := spanningSets μ
  let g : ℕ → S → ℝ≥0 := fun n s => if s ∈ B n then (min (f s) (n : ℝ≥0∞)).toNNReal else 0
  have hB_meas : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets μ
  have hB_mono : Monotone B := monotone_spanningSets μ
  have hB_fin : ∀ n, μ (B n) < ∞ := measure_spanningSets_lt_top μ
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    exact Measurable.ite (hB_meas n)
      (ENNReal.measurable_toNNReal.comp (hf.min measurable_const)) measurable_const
  have hgn_coe : ∀ n s, (g n s : ℝ≥0∞) = if s ∈ B n then min (f s) (n : ℝ≥0∞) else 0 := by
    intro n s
    by_cases hs : s ∈ B n
    · simp only [g, hs, ite_true]
      rw [ENNReal.coe_toNNReal (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp)))]
    · simp [g, hs]
  have hgn_mono : Monotone fun n => fun s => (g n s : ℝ≥0∞) := by
    intro m n hmn s
    dsimp only
    rw [hgn_coe m s, hgn_coe n s]
    by_cases hs : s ∈ B m
    · have hsn : s ∈ B n := hB_mono hmn hs
      simp only [hs, hsn, ite_true]
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · simp [hs]
  have hgn_sup : ∀ s, ⨆ n, (g n s : ℝ≥0∞) = f s := by
    intro s
    have hs : ∃ n, s ∈ B n := by
      have : s ∈ ⋃ n, B n := by rw [iUnion_spanningSets μ]; trivial
      simpa using Set.mem_iUnion.mp this
    obtain ⟨n0, hn0⟩ := hs
    have hge : ∀ n, n0 ≤ n → (g n s : ℝ≥0∞) = min (f s) (n : ℝ≥0∞) := by
      intro n hmn
      rw [hgn_coe n s]
      simp [hB_mono hmn hn0]
    have hsup : (⨆ n : ℕ, (g n s : ℝ≥0∞)) = ⨆ n : ℕ, min (f s) (n : ℝ≥0∞) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ?_
        by_cases hmn : n0 ≤ n
        · rw [hge n hmn]
          exact le_iSup (fun k : ℕ => min (f s) (k : ℝ≥0∞)) n
        · rw [hgn_coe n s]
          by_cases hsn : s ∈ B n
          · rw [ite_eq_left hsn]
            exact le_iSup (fun k : ℕ => min (f s) (k : ℝ≥0∞)) n
          · rw [ite_eq_right hsn]
            exact zero_le
      · refine iSup_le fun n => ?_
        have h := le_iSup (fun k => (g k s : ℝ≥0∞)) (max n n0)
        rw [hge (max n n0) (le_max_right _ _)] at h
        exact le_trans (min_le_min le_rfl (by exact_mod_cast le_max_left n n0)) h
    rw [hsup, iSup_min_natCast]
  have hgμ : ∀ n, ∫⁻ s, (g n s : ℝ≥0∞) ∂μ < ∞ := by
    intro n
    have hle : (fun s => (g n s : ℝ≥0∞)) ≤ fun s => (n : ℝ≥0∞) * (B n).indicator (fun _ => (1 : ℝ≥0∞)) s := by
      intro s
      dsimp only
      rw [hgn_coe n s]
      by_cases hs : s ∈ B n
      · rw [ite_eq_left hs, Set.indicator_of_mem hs, mul_one]
        exact min_le_right _ _
      · rw [ite_eq_right hs, Set.indicator_of_notMem hs, mul_zero]
    have h : ∫⁻ s, (n : ℝ≥0∞) * (B n).indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ = (n : ℝ≥0∞) * μ (B n) := by
      rw [lintegral_const_mul _ (measurable_const.indicator (hB_meas n))]
      congr 1
      rw [lintegral_indicator (hB_meas n) (fun _ => (1 : ℝ≥0∞))]
      simp
    calc ∫⁻ s, (g n s : ℝ≥0∞) ∂μ ≤ ∫⁻ s, (n : ℝ≥0∞) * (B n).indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ := lintegral_mono hle
      _ = (n : ℝ≥0∞) * μ (B n) := h
      _ < ∞ := ENNReal.mul_lt_top (by simp) (hB_fin n)
  have hgn_meas : ∀ n, Measurable fun s => (g n s : ℝ≥0∞) := by
    intro n
    simpa only [Function.comp_def] using ENNReal.continuous_coe.measurable.comp (hg_meas n)
  have hstep : ∀ n, ∫⁻ ω, expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω) ∂P = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ) := by
    intro n
    have hreal := laplace_eq_of_mecke_bounded (P := P) hξ hmecke (hg_meas n) (hgμ n)
    have hφ : Measurable fun ω : Ω => ∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω := (Measure.measurable_lintegral (hgn_meas n)).comp hξ.measurable
    have hint : Integrable (fun ω : Ω => ENNReal.expNeg (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω)) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable.comp hφ).aestronglyMeasurable
      · refine Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
    have hL := lintegral_expNegENN_eq_ofReal_integral (P := P) hφ hint
    have hR := Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg
      (∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ)
    rw [hL, hR, hreal]
  have hX_mono : Monotone fun n => fun ω => ∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω := fun m n hmn ω => lintegral_mono fun s => hgn_mono hmn s
  have hX_sup : ∀ ω, ⨆ n, ∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω = ∫⁻ s, f s ∂ξ ω := by
    intro ω
    rw [← lintegral_iSup hgn_meas hgn_mono]
    congr 1; funext s; exact hgn_sup s
  have hF_meas : ∀ n, Measurable fun ω : Ω => expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω) := by
    intro n
    exact measurable_expNegENN.comp ((Measure.measurable_lintegral (hgn_meas n)).comp hξ.measurable)
  have hF_anti : Antitone fun n => fun ω : Ω => expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω) := fun m n hmn ω => Kallenberg.Internal.PointProcesses.expNegENN_antitone (hX_mono hmn ω)
  have hF_fin : ∫⁻ ω, expNegENN (∫⁻ s, (g 0 s : ℝ≥0∞) ∂ξ ω) ∂P ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∫⁻ ω, expNegENN (∫⁻ s, (g 0 s : ℝ≥0∞) ∂ξ ω) ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => Kallenberg.Internal.PointProcesses.expNegENN_le_one _
      _ = 1 := by simp
  have hA_pt_mono : Monotone fun n => fun s => ENNReal.oneSubExpNeg (g n s) := fun m n hmn s => Kallenberg.Internal.PointProcesses.oneSubExpNeg_mono (hgn_mono hmn s)
  have hA_meas : ∀ n, Measurable fun s => ENNReal.oneSubExpNeg (g n s) := by
    intro n
    simpa only [Function.comp_def] using
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp (hgn_meas n)
  have hA_mono : Monotone fun n => ∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ := fun m n hmn => lintegral_mono (hA_pt_mono hmn)
  have hA_sup : (⨆ n, ∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ) = ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ := by
    rw [← lintegral_iSup hA_meas hA_pt_mono]
    congr 1; funext s
    rw [← hgn_sup s, Kallenberg.Internal.PointProcesses.oneSubExpNeg_iSup (fun m n hmn => hgn_mono hmn s)]
  have hpoint : ∀ ω : Ω, (⨅ n, expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω)) = expNegENN (∫⁻ s, f s ∂ξ ω) := by
    intro ω
    rw [← hX_sup ω]
    exact (Kallenberg.Internal.PointProcesses.expNegENN_iSup (fun m n hmn => hX_mono hmn ω)).symm
  calc
    ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P = ∫⁻ ω, ⨅ n, expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω) ∂P := by
            congr 1; funext ω; exact (hpoint ω).symm
    _ = ⨅ n, ∫⁻ ω, expNegENN (∫⁻ s, (g n s : ℝ≥0∞) ∂ξ ω) ∂P := lintegral_iInf hF_meas hF_anti hF_fin
    _ = ⨅ n, expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ) := iInf_congr hstep
    _ = expNegENN (⨆ n, ∫⁻ s, ENNReal.oneSubExpNeg (g n s) ∂μ) := (Kallenberg.Internal.PointProcesses.expNegENN_iSup hA_mono).symm
    _ = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by rw [hA_sup]
end ConverseLaplace
section Main
variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
/-- The direct part of the Mecke equation: a Poisson process satisfies it for every measurable
nonnegative test function. -/
private lemma mecke_of_isPoissonProcess (hξ : IsRandomMeasure ξ P)
    (hPois : IsPoissonProcess ξ (P.bind ξ) P) :
    ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := by
  intro f hf
  have hμbf : (P.bind ξ).IsBoundedlyFinite := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hPois
      hξ.ae_isBoundedlyFinite
  have hmeas_eq := campbellMeasure_eq_bind_shift (P := P) hξ hPois hμbf
  have hL := Kallenberg.Internal.PalmMeasures.lintegral_campbellMeasure (P := P) hξ
    (η := fun ω : Ω => ξ ω) hξ.measurable (f := f) hf
  have hF : Measurable fun s : S => P.map (fun ω => (s, ξ ω + Measure.dirac s)) := measurable_map_prod_add_dirac (P := P) hξ.measurable
  have hR : ∫⁻ z, f z ∂((P.bind ξ).bind (fun s => P.map (fun ω => (s, ξ ω + Measure.dirac s)))) = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := by
    rw [Measure.lintegral_bind hF.aemeasurable hf.aemeasurable]
    refine lintegral_congr fun s => ?_
    have hfm : Measurable fun ω : Ω => (s, ξ ω + Measure.dirac s) := measurable_const.prodMk
        ((measurable_add_dirac hξ.measurable).comp (measurable_const.prodMk measurable_id))
    exact lintegral_map hf hfm
  calc
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ z, f z ∂(campbellMeasure ξ (fun ω => ξ ω) P) := hL.symm
    _ = ∫⁻ z, f z ∂((P.bind ξ).bind (fun s => P.map (fun ω => (s, ξ ω + Measure.dirac s)))) := by
        rw [hmeas_eq]
    _ = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := hR
/-- [kallenberg2021], after Corollary 31.11, the Mecke equation: a random measure `ξ` with
σ-finite intensity is a Poisson process iff `∫ f(s, ξ) ξ(ds) = ∫ E f(s, ξ + δ_s) E ξ(ds)` for
every measurable `f ≥ 0`. -/
theorem isPoissonProcess_iff_mecke (hξ : IsRandomMeasure ξ P) [SigmaFinite (P.bind ξ)] :
    IsPoissonProcess ξ (P.bind ξ) P ↔ ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂ξ ω ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := by
  constructor
  · intro hPois
    exact mecke_of_isPoissonProcess (P := P) hξ hPois
  · intro hmecke
    exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_of_laplace (P := P) hξ.measurable
      fun f hf _ => laplace_eq_of_mecke (P := P) hξ hmecke hf
end Main
end Kallenberg.Internal.PalmMeasures
