/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Kallenberg.Brownian.StrongMarkov

/-! # Auxiliary results: Gaussian square and planar transition

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RayKnightLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.LocalTime

/-- For a centered Gaussian variable with variance `h` and `s ≥ 0`, the Laplace transform
of the square of a shifted Gaussian variable is `exp (-s z² / D) / √D`, with `D = 1 + 2 h s`. -/
private lemma integral_gaussianReal_exp_neg_mul_sq_add (h : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    ∫ x, Real.exp (-(s * (z + x) ^ 2)) ∂(gaussianReal 0 h) =
      Real.exp (-(s * z ^ 2 / (1 + 2 * (h : ℝ) * s))) / Real.sqrt (1 + 2 * (h : ℝ) * s) := by
  by_cases hh : h = 0
  · subst hh
    simp [gaussianReal_zero_var]
  · let D : ℝ := 1 + 2 * (h : ℝ) * s
    let b : ℝ := D / (2 * (h : ℝ))
    let c : ℝ := 2 * (h : ℝ) * s * z / D
    have hR : 0 < (h : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hh)
    have hD : 0 < D := by
      have hmul : 0 ≤ 2 * (h : ℝ) * s := by positivity
      dsimp [D]
      linarith
    have hDne : D ≠ 0 := ne_of_gt hD
    have hRne : (h : ℝ) ≠ 0 := ne_of_gt hR
    have hstep :
        ∫ x, Real.exp (-(s * (z + x) ^ 2)) ∂(gaussianReal 0 h) =
          ∫ x, gaussianPDFReal 0 h x * Real.exp (-(s * (z + x) ^ 2)) := by
      rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := h) (f := fun x : ℝ ↦
        Real.exp (-(s * (z + x) ^ 2))) hh]
      simp only [smul_eq_mul]
    rw [hstep]
    have hcongr :
        (fun x : ℝ ↦ gaussianPDFReal 0 h x * Real.exp (-(s * (z + x) ^ 2))) =
          fun x : ℝ ↦ (√(2 * Real.pi * (h : ℝ)))⁻¹ *
            Real.exp (-b * (x + c) ^ 2 - s * z ^ 2 / D) := by
      funext x
      rw [gaussianPDFReal_def]
      simp only [sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      rw [Real.exp_eq_exp]
      have hD' : 1 + 2 * (h : ℝ) * s ≠ 0 := by simpa [D] using hDne
      dsimp only [D, b, c]
      field_simp [hRne, hD']
      ring
    rw [hcongr]
    have hsplit : ∀ x : ℝ,
        Real.exp (-b * (x + c) ^ 2 - s * z ^ 2 / D) =
          Real.exp (-(s * z ^ 2 / D)) * Real.exp (-b * (x + c) ^ 2) := by
      intro x
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_const_mul]
    have htrans :
        ∫ x : ℝ, Real.exp (-b * (x + c) ^ 2) =
          ∫ x : ℝ, Real.exp (-b * x ^ 2) :=
      integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) c
    rw [htrans, integral_gaussian b]
    have hsqrt : √(Real.pi / b) = √(2 * Real.pi * (h : ℝ)) / √D := by
      have hval : Real.pi / b = 2 * Real.pi * (h : ℝ) / D := by
        dsimp only [b]
        field_simp [hRne, hDne]
      rw [hval, Real.sqrt_div (by positivity)]
    rw [hsqrt]
    have hnum : √(2 * Real.pi * (h : ℝ)) ≠ 0 := by positivity
    have hsqD : √D ≠ 0 := Real.sqrt_ne_zero'.2 hD
    have hDeq : D = 1 + 2 * (h : ℝ) * s := rfl
    rw [hDeq]
    field_simp [hDne, hsqD, hnum]

/-- For a nonnegative `D`, `(√D)⁻¹ ^ d` is `D^{-d/2}`. -/
private lemma inv_sqrt_pow_eq_rpow {D : ℝ} (hD : 0 < D) (d : ℕ) :
    (Real.sqrt D)⁻¹ ^ d = D ^ (-(d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_mul_natCast hD.le (1 / 2 : ℝ) d,
    ← Real.rpow_neg hD.le]
  congr 1
  ring

/-- For `d` independent centered Gaussian coordinates of variance `h`, the Laplace transform
of `∑ (x_i + Y_i)²` is `(√D)⁻¹ ^ d * exp (-s / D * ∑ x_i²)`, with `D = 1 + 2 h s`. -/
private lemma integral_exp_neg_sum_sq_of_hasLaw_gaussianReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {h : ℝ≥0} {Y : Fin d → Ω → ℝ}
    (hY : iIndepFun Y P)
    (hLaw : ∀ i, HasLaw (Y i) (gaussianReal 0 h) P)
    {s : ℝ} (hs : 0 ≤ s) (x : Fin d → ℝ) :
    ∫ ω, Real.exp (-(s * ∑ i, (x i + Y i ω) ^ 2)) ∂P =
      (Real.sqrt (1 + 2 * (h : ℝ) * s))⁻¹ ^ d *
        Real.exp (-(s / (1 + 2 * (h : ℝ) * s) * ∑ i, x i ^ 2)) := by
  let D : ℝ := 1 + 2 * (h : ℝ) * s
  have hprod_exp : ∀ ω, Real.exp (-(s * ∑ i, (x i + Y i ω) ^ 2)) =
      ∏ i, Real.exp (-(s * (x i + Y i ω) ^ 2)) := by
    intro ω
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [hprod_exp]
  have hmY : ∀ i, AEMeasurable (Y i) P := fun i => (hLaw i).aemeasurable
  have hf : ∀ i, AEStronglyMeasurable (fun y : ℝ => Real.exp (-(s * (x i + y) ^ 2)))
      (Measure.map (Y i) P) := by
    intro i
    exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(s * (x i + y) ^ 2))).aestronglyMeasurable
  rw [hY.integral_fun_prod_comp hmY hf]
  have hfac : ∀ i, ∫ ω, Real.exp (-(s * (x i + Y i ω) ^ 2)) ∂P =
      Real.exp (-(s * x i ^ 2 / D)) / Real.sqrt D := by
    intro i
    have hcomp := (hLaw i).integral_comp
      (f := fun y : ℝ => Real.exp (-(s * (x i + y) ^ 2))) (by fun_prop)
    have hcomp' : ∫ ω, Real.exp (-(s * (x i + Y i ω) ^ 2)) ∂P =
        ∫ y, Real.exp (-(s * (x i + y) ^ 2)) ∂(gaussianReal 0 h) := by
      simpa [Function.comp_def] using hcomp
    rw [hcomp']
    simpa [D] using integral_gaussianReal_exp_neg_mul_sq_add h hs (x i)
  simp_rw [hfac]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  have hsum : ∑ i : Fin d, -(s * x i ^ 2 / D) = -(s / D * ∑ i : Fin d, x i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, div_eq_mul_inv, ← inv_pow]
  rw [mul_comm]

/-- For a Brownian motion `W` in `ℝᵈ` and `s ≥ 0`, the Laplace transform of `‖W t‖²`
is `(1 + 2 s t)^{-d/2}`. -/
private lemma integral_exp_neg_norm_sq_of_isBrownianVec
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsBrownianVec W P)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0) :
    ∫ ω, Real.exp (-(s * ‖W t ω‖ ^ 2)) ∂P =
      (1 + 2 * s * (t : ℝ)) ^ (-(d : ℝ) / 2) := by
  let Y : Fin d → Ω → ℝ := fun i ω => W t ω i
  have hYind : iIndepFun Y P := by
    have h := hW.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) => f t) (fun _ => measurable_pi_apply t)
    simpa [Y, Function.comp_def] using h
  have hYlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 t) P := fun i =>
    (hW.isBrownianReal i).toIsPreBrownianReal.hasLaw_eval t
  have hsum := integral_exp_neg_sum_sq_of_hasLaw_gaussianReal
    (h := t) (Y := Y) (P := P) hYind hYlaw (s := s) hs (fun _ => (0 : ℝ))
  have hnorm : ∫ ω, Real.exp (-(s * ‖W t ω‖ ^ 2)) ∂P =
      ∫ ω, Real.exp (-(s * ∑ i, ((fun _ : Fin d => (0 : ℝ)) i + Y i ω) ^ 2)) ∂P := by
    congr 1
    funext ω
    congr 1
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [Y]
  rw [hnorm, hsum]
  simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, neg_zero, Real.exp_zero,
    mul_one]
  have hD : 0 < 1 + 2 * s * (t : ℝ) := by
    have hmul : 0 ≤ 2 * s * (t : ℝ) := by positivity
    linarith
  rw [show 1 + 2 * (t : ℝ) * s = 1 + 2 * s * (t : ℝ) from by ring]
  exact inv_sqrt_pow_eq_rpow hD d

/-- The Laplace transform of the square of a squared Bessel process of order `d` on `[0, 1]`
at time `t` is `(1 + 2 s t)^{-d/2}`. -/
theorem integral_exp_neg_of_isSquaredBesselOnUnitInterval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {X : I → Ω → ℝ}
    (hX : IsSquaredBesselOnUnitInterval d X P) (s : ℝ≥0) (t : I) :
    ∫ ω, Real.exp (-(s * X t ω)) ∂P = (1 + 2 * s * (t : ℝ)) ^ (-(d : ℝ) / 2) := by
  rcases hX.exists_identDistrib with ⟨Ω', m', P', W, hP', hW, hident⟩
  have h1 : IdentDistrib (fun ω => X t ω) (fun ω => ‖W (unitInterval.toNNReal t) ω‖ ^ 2) P P' := by
    have h := hident.comp (measurable_pi_apply t)
    simpa [Function.comp_def] using h
  have h2 : IdentDistrib (fun ω => Real.exp (-((s : ℝ) * X t ω)))
      (fun ω => Real.exp (-((s : ℝ) * ‖W (unitInterval.toNNReal t) ω‖ ^ 2))) P P' := by
    have hv : Measurable (fun x : ℝ => Real.exp (-((s : ℝ) * x))) := by fun_prop
    simpa [Function.comp_def] using h1.comp hv
  rw [h2.integral_eq]
  have hvec := integral_exp_neg_norm_sq_of_isBrownianVec (s := (s : ℝ)) hW s.coe_nonneg
    (unitInterval.toNNReal t)
  simpa using hvec

/-- Planar transition for a two-dimensional Brownian motion: for `q ≤ t`, `s ≥ 0` and a
bounded variable `Z` measurable at time `q`, `E[Z exp (-s ‖W t‖²)]` equals
`D⁻¹ E[Z exp (-(s / D) ‖W q‖²)]`, with `D = 1 + 2 s (t - q)`. -/
theorem planar_step {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hWm : ∀ t, Measurable (W t))
    (hW : IsBrownianVec W P) {q t : ℝ≥0} (hqt : q ≤ t) {s : ℝ} (hs : 0 ≤ s)
    {Z : Ω → ℝ} (hZ : Measurable[Filtration.induced W hWm q] Z) (hZb : ∀ ω, |Z ω| ≤ 1) :
    ∫ ω, Z ω * Real.exp (-(s * ‖W t ω‖ ^ 2)) ∂P =
      (1 + 2 * ((t - q : ℝ≥0) : ℝ) * s)⁻¹ *
        ∫ ω, Z ω * Real.exp (-((s / (1 + 2 * ((t - q : ℝ≥0) : ℝ) * s)) * ‖W q ω‖ ^ 2)) ∂P := by
  let h : ℝ≥0 := t - q
  let D : ℝ := 1 + 2 * (h : ℝ) * s
  have hD : 0 < D := by
    have hmul : 0 ≤ 2 * (h : ℝ) * s := by positivity
    dsimp [D]
    linarith
  -- Measurability and independence of the increment
  let Y : Ω → EuclideanSpace ℝ (Fin 2) := fun ω => W t ω - W q ω
  let Yc : Fin 2 → Ω → ℝ := fun i ω => W t ω i - W q ω i
  have hY_meas : Measurable Y := (hWm t).sub (hWm q)
  have hZ_meas : Measurable Z := hZ.mono ((Filtration.induced W hWm).le q) le_rfl
  have hpair_meas : Measurable (fun ω => (Z ω, W q ω)) := hZ_meas.prodMk (hWm q)
  have hWq_induced : Measurable[Filtration.induced W hWm q] (W q) := by
    have hle : MeasurableSpace.comap (W q) inferInstance ≤ Filtration.induced W hWm q := by
      change MeasurableSpace.comap (W q) inferInstance ≤
        ⨆ r, ⨆ (_ : r ≤ q), MeasurableSpace.comap (W r) inferInstance
      exact le_iSup₂_of_le q le_rfl le_rfl
    exact Measurable.of_comap_le hle
  have hpair_induced : Measurable[Filtration.induced W hWm q] (fun ω => (Z ω, W q ω)) :=
    hZ.prodMk hWq_induced
  have hYc_indep : iIndepFun Yc P := by
    have hcomp := hW.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) => f t - f q)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply q))
    simpa [Yc, Function.comp_def] using hcomp
  have hnd : nndist (t : ℝ) (q : ℝ) = (t - q : ℝ≥0) := by
    ext
    rw [coe_nndist, NNReal.coe_sub hqt, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hqt))
  have hYc_law : ∀ i, HasLaw (Yc i) (gaussianReal 0 h) P := by
    intro i
    have h1 := (hW.isBrownianReal i).toIsPreBrownianReal.hasLaw_sub t q
    have hnd' : nndist (t : ℝ) (q : ℝ) = h := by simpa [h] using hnd
    have h1m : HasLaw ((fun ω => (W t ω).ofLp i) - fun ω => (W q ω).ofLp i)
        (gaussianReal 0 h) P := by
      simpa [hnd'] using h1
    refine h1m.congr ?_
    exact Filter.Eventually.of_forall fun ω => by simp [Yc, Pi.sub_apply]
  have hFI := Kallenberg.hasIndepFutureIncrements_induced hWm hW
  have hind_path := hFI.indep q
  have hY_le_path : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun ω (u : ℝ≥0) => W (q + u) ω - W q ω) inferInstance := by
    have e : Y = (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin 2) => f (t - q)) ∘
        (fun ω (u : ℝ≥0) => W (q + u) ω - W q ω) := by
      funext ω
      simp [Y, add_tsub_cancel_of_le hqt]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (t - q)).comap_le
  have hIndY : Indep (MeasurableSpace.comap Y inferInstance) (Filtration.induced W hWm q) P :=
    indep_of_indep_of_le_left hind_path hY_le_path
  have hpair_le : MeasurableSpace.comap (fun ω => (Z ω, W q ω)) inferInstance ≤
      Filtration.induced W hWm q := hpair_induced.comap_le
  have hIndPair : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap (fun ω => (Z ω, W q ω)) inferInstance) P :=
    indep_of_indep_of_le_right hIndY hpair_le
  have hIndFun : Y ⟂ᵢ[P] (fun ω => (Z ω, W q ω)) :=
    (IndepFun_iff_Indep Y (fun ω => (Z ω, W q ω)) P).2 hIndPair
  have hprod_map : P.map (fun ω => (Y ω, (Z ω, W q ω))) =
      (P.map Y).prod (P.map (fun ω => (Z ω, W q ω))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hpair_meas.aemeasurable).1 hIndFun
  -- The integrand on the product space
  let G : EuclideanSpace ℝ (Fin 2) × (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun p => p.2.1 * Real.exp (-(s * ‖p.2.2 + p.1‖ ^ 2))
  have hG_meas : Measurable G := by fun_prop
  have hpair_ae : ∀ᵐ z ∂(P.map (fun ω => (Z ω, W q ω))), |z.1| ≤ 1 := by
    rw [ae_map_iff hpair_meas.aemeasurable
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => |z.1|)
        measurable_const)]
    filter_upwards with ω using hZb ω
  have hbound : ∀ᵐ p ∂((P.map Y).prod (P.map (fun ω => (Z ω, W q ω)))), ‖G p‖ ≤ 1 := by
    have hmeas : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 2) × (ℝ × EuclideanSpace ℝ (Fin 2)) | ‖G p‖ ≤ 1} :=
      measurableSet_le (continuous_norm.measurable.comp hG_meas) measurable_const
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards with y
    filter_upwards [hpair_ae] with z hz
    have hnorm : ‖G (y, z)‖ = |z.1| * Real.exp (-(s * ‖z.2 + y‖ ^ 2)) := by
      simp [G, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    have hnonneg : 0 ≤ s * ‖z.2 + y‖ ^ 2 := mul_nonneg hs (sq_nonneg _)
    have hexp : Real.exp (-(s * ‖z.2 + y‖ ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul hz hexp (Real.exp_pos _).le zero_le_one
    simpa using hmul
  have hG_int : Integrable G ((P.map Y).prod (P.map (fun ω => (Z ω, W q ω)))) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 hbound
  -- Compute the inner integral over the increment
  have hinner_basic (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      ∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-(s * ‖z.2 + y‖ ^ 2)) ∂(P.map Y) =
        ∫ ω, Real.exp (-(s * ∑ i, (z.2 i + Yc i ω) ^ 2)) ∂P := by
    rw [integral_map hY_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) =>
        Real.exp (-(s * ‖z.2 + y‖ ^ 2))) (P.map Y))]
    congr 1
    funext ω
    congr 1
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
  have hinner_eval (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      ∫ y : EuclideanSpace ℝ (Fin 2), G (y, z) ∂(P.map Y) =
        z.1 * (D⁻¹ * Real.exp (-(s / D * ‖z.2‖ ^ 2))) := by
    simp only [G]
    rw [integral_const_mul]
    congr 1
    rw [hinner_basic z]
    have hsum := integral_exp_neg_sum_sq_of_hasLaw_gaussianReal
      (h := h) (Y := Yc) (P := P) hYc_indep hYc_law (s := s) hs (fun i => z.2 i)
    rw [hsum]
    have hsq : ∑ i : Fin 2, z.2 i ^ 2 = ‖z.2‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hsq]
    have hsqrt_two : (Real.sqrt D)⁻¹ ^ 2 = D⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hD.le]
    rw [hsqrt_two]
  -- Put the pieces together
  have hLHS_pull : ∫ ω, Z ω * Real.exp (-(s * ‖W t ω‖ ^ 2)) ∂P =
      ∫ p, G p ∂((P.map Y).prod (P.map (fun ω => (Z ω, W q ω)))) := by
    have heq : (fun ω => Z ω * Real.exp (-(s * ‖W t ω‖ ^ 2))) =
        fun ω => G (Y ω, (Z ω, W q ω)) := by
      funext ω
      simp only [G, Y]
      rw [show W q ω + (W t ω - W q ω) = W t ω by abel]
    rw [heq]
    have hmap_int : ∫ ω, G (Y ω, (Z ω, W q ω)) ∂P =
        ∫ p, G p ∂(P.map (fun ω => (Y ω, (Z ω, W q ω)))) :=
      (integral_map (hY_meas.prodMk hpair_meas).aemeasurable
        (by rw [hprod_map]; exact hG_meas.aestronglyMeasurable)).symm
    rw [hmap_int, hprod_map]
  have hinner_int : ∫ p, G p ∂((P.map Y).prod (P.map (fun ω => (Z ω, W q ω)))) =
      D⁻¹ * ∫ ω, Z ω * Real.exp (-((s / D) * ‖W q ω‖ ^ 2)) ∂P := by
    rw [integral_prod_symm G hG_int]
    simp_rw [hinner_eval]
    have hconst : ∫ z : ℝ × EuclideanSpace ℝ (Fin 2),
        z.1 * (D⁻¹ * Real.exp (-(s / D * ‖z.2‖ ^ 2)))
          ∂(P.map (fun ω => (Z ω, W q ω))) =
        D⁻¹ * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2),
          z.1 * Real.exp (-(s / D * ‖z.2‖ ^ 2))
            ∂(P.map (fun ω => (Z ω, W q ω))) := by
      simp_rw [show ∀ z : ℝ × EuclideanSpace ℝ (Fin 2),
          z.1 * (D⁻¹ * Real.exp (-(s / D * ‖z.2‖ ^ 2))) =
          D⁻¹ * (z.1 * Real.exp (-(s / D * ‖z.2‖ ^ 2))) from fun z => by ring]
      rw [integral_const_mul]
    rw [hconst]
    congr 1
    rw [integral_map hpair_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        z.1 * Real.exp (-(s / D * ‖z.2‖ ^ 2)))
        (P.map (fun ω => (Z ω, W q ω))))]
  rw [hLHS_pull, hinner_int]

end Kallenberg.Internal.LocalTime
