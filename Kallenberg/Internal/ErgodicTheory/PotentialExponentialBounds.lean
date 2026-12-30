/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Auxiliary results: the bound U_h h ≤ 1; exponential identities along a path

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### The primitive of a bounded measurable function on `ℝ≥0` -/

private noncomputable def extendToReal (g : ℝ≥0 → ℝ≥0∞) : ℝ → ℝ :=
  Kallenberg.Internal.BrownianCalculus.extendNNReal (fun r : ℝ≥0 => (g r).toReal)

private noncomputable def primitive (g : ℝ≥0 → ℝ≥0∞) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, extendToReal g y

private lemma measurable_extendToReal {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (extendToReal g) :=
  Kallenberg.Internal.BrownianCalculus.measurable_extendNNReal (ENNReal.measurable_toReal.comp hg)

private lemma extendToReal_of_nonneg {g : ℝ≥0 → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) :
    extendToReal g x = (g x.toNNReal).toReal := by
  simp [extendToReal, Kallenberg.Internal.BrownianCalculus.extendNNReal, hx]

private lemma extendToReal_nonneg (g : ℝ≥0 → ℝ≥0∞) (x : ℝ) : 0 ≤ extendToReal g x := by
  unfold extendToReal Kallenberg.Internal.BrownianCalculus.extendNNReal
  split_ifs with hx
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma extendToReal_le {g : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0} (hC : ∀ t, g t ≤ C) (x : ℝ) :
    extendToReal g x ≤ C.toReal := by
  unfold extendToReal Kallenberg.Internal.BrownianCalculus.extendNNReal
  split_ifs with hx
  · exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC x.toNNReal)
  · exact C.coe_nonneg

private lemma intervalIntegrable_extendToReal {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ t, g t ≤ C) (a b : ℝ) :
    IntervalIntegrable (extendToReal g) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound ?_ (measurable_extendToReal hg).aestronglyMeasurable C.toReal ?_
  · rw [Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (extendToReal_nonneg g x)]
    exact extendToReal_le hC x

private lemma continuous_primitive {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ t, g t ≤ C) : Continuous (primitive g) :=
  intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_extendToReal hg hC a b) 0

private lemma primitive_zero (g : ℝ≥0 → ℝ≥0∞) : primitive g 0 = 0 := by
  simp [primitive]

private lemma primitive_nonneg {g : ℝ≥0 → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ primitive g x :=
  intervalIntegral.integral_nonneg hx (fun _ _ => extendToReal_nonneg g _)

private lemma primitive_le {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0} (hC : ∀ t, g t ≤ C)
    {x : ℝ} (hx : 0 ≤ x) : primitive g x ≤ C.toReal * x := by
  have h1 : IntervalIntegrable (extendToReal g) volume (0 : ℝ) x :=
    intervalIntegrable_extendToReal hg hC 0 x
  have h2 : IntervalIntegrable (fun _ : ℝ => C.toReal) volume (0 : ℝ) x := intervalIntegrable_const
  have hle : ∀ y ∈ Set.Icc (0 : ℝ) x, extendToReal g y ≤ C.toReal := fun y _ => extendToReal_le hC y
  have h := intervalIntegral.integral_mono_on hx h1 h2 hle
  have hconst : ∫ y in (0 : ℝ)..x, C.toReal = C.toReal * x := by
    simp [mul_comm]
  simpa [primitive, hconst] using h

private lemma integral_extendToReal_mul_exp_of_sign {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g)
    {C : ℝ≥0} (hC : ∀ t, g t ≤ C) (u : ℝ≥0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∫ x in (0 : ℝ)..(u : ℝ), extendToReal g x * Real.exp (s * primitive g x) ∂volume
      = (Real.exp (s * primitive g u) - 1) / s := by
  have h0mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) (u : ℝ) := by
    rw [Set.uIcc_of_le u.coe_nonneg]
    exact mem_Icc.mpr ⟨le_rfl, u.coe_nonneg⟩
  have hF_ac : AbsolutelyContinuousOnInterval (primitive g) (0 : ℝ) (u : ℝ) :=
    (intervalIntegrable_extendToReal hg hC (0 : ℝ) (u : ℝ)).absolutelyContinuousOnInterval_intervalIntegral
      (c := (0 : ℝ)) h0mem
  have h_ac : AbsolutelyContinuousOnInterval (fun x => Real.exp (s * primitive g x))
      (0 : ℝ) (u : ℝ) := by
    rcases hs with rfl | rfl
    · let K : ℝ≥0 := ⟨Real.exp (C.toReal * u), Real.exp_nonneg _⟩
      have hLip : LipschitzOnWith K (Real.exp : ℝ → ℝ) (Set.Icc 0 (C.toReal * u)) := by
        refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
          (fun x _ => Real.differentiableAt_exp) (fun x hx => ?_) (convex_Icc _ _)
        rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.mpr hx.2
      have hmaps : MapsTo (primitive g) (Set.uIcc (0 : ℝ) (u : ℝ)) (Set.Icc 0 (C.toReal * u)) := by
        intro x hx
        rw [Set.uIcc_of_le u.coe_nonneg] at hx
        refine ⟨primitive_nonneg hx.1, ?_⟩
        exact (primitive_le hg hC hx.1).trans (mul_le_mul_of_nonneg_left hx.2 C.coe_nonneg)
      simpa only [Function.comp_def, one_mul] using
        hLip.comp_absolutelyContinuousOnInterval hmaps hF_ac
    · have hLip : LipschitzOnWith 1 (fun y : ℝ => Real.exp (-y)) (Set.Ici 0) := by
        refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
          (fun y _ => Real.differentiableAt_exp.comp y (hasDerivAt_neg y).differentiableAt)
          (fun y hy => ?_) (convex_Ici 0)
        have hderiv_at : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
          have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
          convert h using 1
          · ext z
            rfl
          · ring
        rw [hderiv_at.deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_neg,
          Real.abs_exp]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ici.mp hy))
      have hmaps : MapsTo (primitive g) (Set.uIcc (0 : ℝ) (u : ℝ)) (Set.Ici 0) := by
        intro x hx
        rw [Set.uIcc_of_le u.coe_nonneg] at hx
        exact primitive_nonneg hx.1
      simpa only [Function.comp_def, neg_one_mul] using
        hLip.comp_absolutelyContinuousOnInterval hmaps hF_ac
  have hF_deriv : ∀ᵐ x, x ∈ Set.uIcc (0 : ℝ) (u : ℝ) →
      HasDerivAt (primitive g) (extendToReal g x) x := by
    filter_upwards [(intervalIntegrable_extendToReal hg hC (0 : ℝ) (u : ℝ)).ae_hasDerivAt_integral]
      with x hx hmem
    exact hx hmem 0 h0mem
  have hderiv : ∀ᵐ x, x ∈ Set.uIcc (0 : ℝ) (u : ℝ) →
      deriv (fun x => Real.exp (s * primitive g x)) x =
        s * (extendToReal g x * Real.exp (s * primitive g x)) := by
    filter_upwards [hF_deriv] with x hx hmem
    have h := (Real.hasDerivAt_exp (s * primitive g x)).comp x
      (HasDerivAt.const_mul s (hx hmem))
    have h' : deriv (fun y => Real.exp (s * primitive g y)) x =
        Real.exp (s * primitive g x) * (s * extendToReal g x) := h.deriv
    rw [h']
    ring
  have hcongr : ∫ x in (0 : ℝ)..(u : ℝ), deriv (fun x => Real.exp (s * primitive g x)) x
      = s * ∫ x in (0 : ℝ)..(u : ℝ), extendToReal g x * Real.exp (s * primitive g x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with x hx hmem
    exact hx (Set.uIoc_subset_uIcc hmem)
  have hftc : ∫ x in (0 : ℝ)..(u : ℝ), deriv (fun x => Real.exp (s * primitive g x)) x
      = Real.exp (s * primitive g u) - 1 := by
    rw [h_ac.integral_deriv_eq_sub, primitive_zero]
    simp
  have hmul : s * ∫ x in (0 : ℝ)..(u : ℝ), extendToReal g x * Real.exp (s * primitive g x) ∂volume
      = Real.exp (s * primitive g u) - 1 := by
    rw [← hcongr, hftc]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [eq_div_iff hs0, mul_comm]
  exact hmul

/-! ### From the real primitive back to `ℝ≥0∞` -/

private lemma ofReal_extendToReal {g : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0} (hC : ∀ t, g t ≤ C)
    {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (extendToReal g x) = g x.toNNReal := by
  rw [extendToReal_of_nonneg hx, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x.toNNReal)

private lemma expNeg_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    EReal.exp (-((ENNReal.ofReal r : ℝ≥0∞) : EReal)) = ENNReal.ofReal (Real.exp (-r)) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr, ← EReal.coe_neg, EReal.exp_coe]

private lemma exp_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    EReal.exp ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp r) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr, EReal.exp_coe]

private lemma setLIntegral_Iic_eq_ofReal_primitive {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g)
    {C : ℝ≥0} (hC : ∀ t, g t ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ s in Set.Iic x.toNNReal, g s ∂lebesgueNNReal = ENNReal.ofReal (primitive g x) := by
  rw [setLIntegral_congr (Iic_ae_eq_Ioc_zero x.toNNReal),
    Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq, Real.coe_toNNReal x hx]
  simp only [NNReal.coe_zero]
  have hEqOn : Set.EqOn (fun y : ℝ => g y.toNNReal) (fun y : ℝ => ENNReal.ofReal (extendToReal g y))
      (Set.Ioc 0 x) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy.1
    exact (ofReal_extendToReal hC hy0).symm
  have hint : Integrable (extendToReal g) (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1
      (intervalIntegrable_extendToReal hg hC 0 x)
  have hprim : ∫ y in Set.Ioc (0 : ℝ) x, extendToReal g y ∂volume = primitive g x := by
    rw [primitive, intervalIntegral.integral_of_le hx]
  rw [← hprim, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (extendToReal_nonneg g))]
  rw [setLIntegral_congr_fun measurableSet_Ioc hEqOn]

/-- Step for [kallenberg2021], Lemma 26.13, the pathwise identity for the decreasing exponential:
for a bounded measurable `g : ℝ≥0 → ℝ≥0∞`, `∫⁻ t ∈ [0, u], g t exp(-∫_0^t g) = 1 - exp(-∫_0^u g)`.
-/
theorem setLIntegral_mul_exp_neg {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ t, g t ≤ C) (u : ℝ≥0) :
    ∫⁻ t in Set.Iic u, g t * EReal.exp (-((∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal
      = 1 - EReal.exp (-((∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
  rw [setLIntegral_congr (Iic_ae_eq_Ioc_zero u),
    Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq]
  simp only [NNReal.coe_zero]
  have hEqOn : Set.EqOn
      (fun x : ℝ => g x.toNNReal *
        EReal.exp (-((∫⁻ s in Set.Iic x.toNNReal, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal)))
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x) * ENNReal.ofReal (Real.exp (-(primitive g x))))
      (Set.Ioc 0 u) := by
    intro x hx
    dsimp only
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hD : ∫⁻ s in Set.Iic x.toNNReal, g s ∂lebesgueNNReal = ENNReal.ofReal (primitive g x) :=
      setLIntegral_Iic_eq_ofReal_primitive hg hC hx0
    rw [hD, expNeg_ofReal_eq (primitive_nonneg hx0), ← ofReal_extendToReal hC hx0]
  rw [setLIntegral_congr_fun measurableSet_Ioc hEqOn]
  have hEqOn2 : Set.EqOn
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x) * ENNReal.ofReal (Real.exp (-(primitive g x))))
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x * Real.exp (-(primitive g x))))
      (Set.Ioc 0 u) := by
    intro x _
    exact (ENNReal.ofReal_mul (extendToReal_nonneg g x)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc hEqOn2]
  have hint : Integrable (fun x : ℝ => extendToReal g x * Real.exp (-(primitive g x)))
      (volume.restrict (Set.Ioc (0 : ℝ) u)) := by
    have hprim_meas : Measurable (primitive g) := (continuous_primitive hg hC).measurable
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => extendToReal g x * Real.exp (-(primitive g x)))
        (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      ((measurable_extendToReal hg).mul
        (Real.continuous_exp.measurable.comp hprim_meas.neg)).aestronglyMeasurable
    refine IntegrableOn.of_bound ?_ hmeas C.toReal ?_
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hF0 : 0 ≤ primitive g x := primitive_nonneg hx0
      have hexp_le : Real.exp (-(primitive g x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hF0)
      have hexp_nonneg : 0 ≤ Real.exp (-(primitive g x)) := Real.exp_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (extendToReal_nonneg g x) hexp_nonneg)]
      calc
        extendToReal g x * Real.exp (-(primitive g x)) ≤ C.toReal * 1 :=
          mul_le_mul (extendToReal_le hC x) hexp_le hexp_nonneg C.coe_nonneg
        _ = C.toReal := mul_one _
  have hnn : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) u),
      0 ≤ extendToReal g x * Real.exp (-(primitive g x)) := by
    filter_upwards with x
    exact mul_nonneg (extendToReal_nonneg g x) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hreal : ∫ x in Set.Ioc (0 : ℝ) (u : ℝ),
      extendToReal g x * Real.exp (-(primitive g x)) ∂volume
      = 1 - Real.exp (-(primitive g u)) := by
    rw [← intervalIntegral.integral_of_le u.coe_nonneg]
    have hsign : ∫ x in (0 : ℝ)..(u : ℝ),
        extendToReal g x * Real.exp (-(primitive g x)) ∂volume
        = (Real.exp (-(primitive g u)) - 1) / (-1) := by
      simpa only [neg_one_mul] using
        integral_extendToReal_mul_exp_of_sign hg hC u (s := -1) (Or.inr rfl)
    rw [hsign]
    simp only [div_neg, div_one, neg_sub]
  have hDu : ∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal = ENNReal.ofReal (primitive g u) := by
    simpa using setLIntegral_Iic_eq_ofReal_primitive hg hC (x := (u : ℝ)) u.coe_nonneg
  rw [hreal, hDu, expNeg_ofReal_eq (primitive_nonneg u.coe_nonneg),
    ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]

/-- Step for [kallenberg2021], Lemma 26.13, the pathwise identity for the increasing exponential:
for a bounded measurable `g : ℝ≥0 → ℝ≥0∞`, `1 + ∫⁻ t ∈ [0, u], g t exp(∫_0^t g) = exp(∫_0^u g)`. -/
theorem setLIntegral_mul_exp {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ t, g t ≤ C) (u : ℝ≥0) :
    (∫⁻ t in Set.Iic u, g t * EReal.exp ((∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal)
        ∂lebesgueNNReal) + 1
      = EReal.exp ((∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal) := by
  rw [setLIntegral_congr (Iic_ae_eq_Ioc_zero u),
    Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq]
  simp only [NNReal.coe_zero]
  have hEqOn : Set.EqOn
      (fun x : ℝ => g x.toNNReal *
        EReal.exp ((∫⁻ s in Set.Iic x.toNNReal, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x) * ENNReal.ofReal (Real.exp (primitive g x)))
      (Set.Ioc 0 u) := by
    intro x hx
    dsimp only
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hD : ∫⁻ s in Set.Iic x.toNNReal, g s ∂lebesgueNNReal = ENNReal.ofReal (primitive g x) :=
      setLIntegral_Iic_eq_ofReal_primitive hg hC hx0
    rw [hD, exp_ofReal_eq (primitive_nonneg hx0), ← ofReal_extendToReal hC hx0]
  rw [setLIntegral_congr_fun measurableSet_Ioc hEqOn]
  have hEqOn2 : Set.EqOn
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x) * ENNReal.ofReal (Real.exp (primitive g x)))
      (fun x : ℝ => ENNReal.ofReal (extendToReal g x * Real.exp (primitive g x)))
      (Set.Ioc 0 u) := by
    intro x _
    exact (ENNReal.ofReal_mul (extendToReal_nonneg g x)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc hEqOn2]
  have hint : Integrable (fun x : ℝ => extendToReal g x * Real.exp (primitive g x))
      (volume.restrict (Set.Ioc (0 : ℝ) u)) := by
    have hprim_meas : Measurable (primitive g) := (continuous_primitive hg hC).measurable
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => extendToReal g x * Real.exp (primitive g x))
        (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      ((measurable_extendToReal hg).mul
        (Real.continuous_exp.measurable.comp hprim_meas)).aestronglyMeasurable
    refine IntegrableOn.of_bound ?_ hmeas (C.toReal * Real.exp (C.toReal * u)) ?_
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hF_le : primitive g x ≤ C.toReal * u :=
        (primitive_le hg hC hx0).trans (mul_le_mul_of_nonneg_left hx.2 C.coe_nonneg)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (extendToReal_nonneg g x) (Real.exp_nonneg _))]
      exact mul_le_mul (extendToReal_le hC x) (Real.exp_le_exp.mpr hF_le) (Real.exp_nonneg _)
        C.coe_nonneg
  have hnn : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) u),
      0 ≤ extendToReal g x * Real.exp (primitive g x) := by
    filter_upwards with x
    exact mul_nonneg (extendToReal_nonneg g x) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hreal : ∫ x in Set.Ioc (0 : ℝ) (u : ℝ),
      extendToReal g x * Real.exp (primitive g x) ∂volume
      = Real.exp (primitive g u) - 1 := by
    rw [← intervalIntegral.integral_of_le u.coe_nonneg]
    have hsign : ∫ x in (0 : ℝ)..(u : ℝ),
        extendToReal g x * Real.exp (primitive g x) ∂volume
        = (Real.exp (primitive g u) - 1) / 1 := by
      simpa only [one_mul] using
        integral_extendToReal_mul_exp_of_sign hg hC u (s := 1) (Or.inl rfl)
    simpa only [div_one] using hsign
  have hDu : ∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal = ENNReal.ofReal (primitive g u) := by
    simpa using setLIntegral_Iic_eq_ofReal_primitive hg hC (x := (u : ℝ)) u.coe_nonneg
  rw [hreal, hDu, exp_ofReal_eq (primitive_nonneg u.coe_nonneg)]
  have hmono : 1 ≤ Real.exp (primitive g u) := Real.one_le_exp (primitive_nonneg u.coe_nonneg)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hmono) zero_le_one]
  congr 1
  ring

/-- Step for [kallenberg2021], Lemma 26.13: along a path,
`∫_0^∞ g t exp(-∫_0^t g) = 1 - exp(-∫_0^∞ g)` for a bounded measurable `g : ℝ≥0 → ℝ≥0∞`. -/
theorem lintegral_mul_exp_neg {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ t, g t ≤ C) :
    ∫⁻ t, g t * EReal.exp (-((∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal
      = 1 - EReal.exp (-((∫⁻ t, g t ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
  let D : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal
  let Dtop : ℝ≥0∞ := ∫⁻ t, g t ∂lebesgueNNReal
  let F : ℝ≥0 → ℝ≥0∞ := fun t => g t * EReal.exp (-(D t : EReal))
  change ∫⁻ t, F t ∂lebesgueNNReal = 1 - EReal.exp (-(Dtop : EReal))
  have hD_mono : Monotone D := by
    intro s t hst
    exact lintegral_mono_set (Set.Iic_subset_Iic.mpr hst)
  have hD_meas : Measurable D := hD_mono.measurable
  have hF_meas : Measurable F :=
    hg.mul (Kallenberg.Internal.PointProcesses.expNegENN_antitone.measurable.comp hD_meas)
  let f : ℕ → ℝ≥0 → ℝ≥0∞ := fun n => (Set.Iic (n : ℝ≥0)).indicator F
  have hf_meas : ∀ n : ℕ, Measurable (f n) :=
    fun n => hF_meas.indicator measurableSet_Iic
  have hf_mono : Monotone f := by
    refine monotone_nat_of_le_succ fun n t => ?_
    unfold f
    by_cases h : t ∈ Set.Iic (n : ℝ≥0)
    · have h' : t ∈ Set.Iic (((n + 1 : ℕ) : ℝ≥0)) := by
        rw [Set.mem_Iic] at h ⊢
        exact h.trans (Nat.cast_le.mpr (Nat.le_succ n))
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  have hf_iSup : ∀ t : ℝ≥0, (⨆ n : ℕ, f n t) = F t := by
    intro t
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases h : t ∈ Set.Iic (n : ℝ≥0)
      · simp [f, Set.indicator_of_mem h]
      · simp [f, Set.indicator_of_notMem h]
    · obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
      have htn : t ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simpa using hn
      have htn_mem : t ∈ Set.Iic (n : ℝ≥0) := Set.mem_Iic.mpr htn
      have hfn : f n t = F t := by
        simp [f, Set.indicator_of_mem htn_mem]
      rw [← hfn]
      exact le_iSup_of_le n le_rfl
  have hG_meas : ∀ n : ℕ, Measurable (fun t : ℝ≥0 => (Set.Iic (n : ℝ≥0)).indicator g t) :=
    fun n => hg.indicator measurableSet_Iic
  have hG_mono : Monotone (fun n : ℕ => fun t : ℝ≥0 => (Set.Iic (n : ℝ≥0)).indicator g t) := by
    refine monotone_nat_of_le_succ fun n t => ?_
    by_cases h : t ∈ Set.Iic (n : ℝ≥0)
    · have h' : t ∈ Set.Iic (((n + 1 : ℕ) : ℝ≥0)) := by
        rw [Set.mem_Iic] at h ⊢
        exact h.trans (Nat.cast_le.mpr (Nat.le_succ n))
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  have hG_iSup : ∀ t : ℝ≥0, (⨆ n : ℕ, (Set.Iic (n : ℝ≥0)).indicator g t) = g t := by
    intro t
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases h : t ∈ Set.Iic (n : ℝ≥0)
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
      have htn : t ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simpa using hn
      have htn_mem : t ∈ Set.Iic (n : ℝ≥0) := Set.mem_Iic.mpr htn
      have hgn : (Set.Iic (n : ℝ≥0)).indicator g t = g t := by
        simp [Set.indicator_of_mem htn_mem]
      rw [← hgn]
      exact le_iSup_of_le n le_rfl
  have hD_sup : (⨆ n : ℕ, D (n : ℝ≥0)) = Dtop := by
    calc
      (⨆ n : ℕ, D (n : ℝ≥0))
          = ⨆ n : ℕ, ∫⁻ t, (Set.Iic (n : ℝ≥0)).indicator g t ∂lebesgueNNReal := by
            congr 1
            ext n
            dsimp [D]
            rw [lintegral_indicator measurableSet_Iic]
      _ = ∫⁻ t, (⨆ n : ℕ, (Set.Iic (n : ℝ≥0)).indicator g t) ∂lebesgueNNReal :=
            (lintegral_iSup hG_meas hG_mono).symm
      _ = Dtop := by
            rw [funext hG_iSup]
  have hE_iInf : (⨅ n : ℕ, EReal.exp (-(D (n : ℝ≥0) : EReal))) =
      EReal.exp (-(((⨆ n : ℕ, D (n : ℝ≥0)) : ℝ≥0∞) : EReal)) :=
    (Kallenberg.Internal.PointProcesses.expNegENN_iSup (a := fun n : ℕ => D n)
      fun m n hmn => hD_mono (Nat.cast_le.mpr hmn)).symm
  calc
    ∫⁻ t, F t ∂lebesgueNNReal
        = ∫⁻ t, (⨆ n : ℕ, f n t) ∂lebesgueNNReal := by rw [funext hf_iSup]
    _ = ⨆ n : ℕ, ∫⁻ t, f n t ∂lebesgueNNReal := lintegral_iSup hf_meas hf_mono
    _ = ⨆ n : ℕ, ∫⁻ t in Set.Iic (n : ℝ≥0), F t ∂lebesgueNNReal := by
          congr 1
          ext n
          dsimp [f]
          rw [lintegral_indicator measurableSet_Iic]
    _ = ⨆ n : ℕ, (1 - EReal.exp (-(D (n : ℝ≥0) : EReal))) := by
          congr 1
          ext n
          simpa [F, D] using setLIntegral_mul_exp_neg hg hC (n : ℝ≥0)
    _ = 1 - ⨅ n : ℕ, EReal.exp (-(D (n : ℝ≥0) : EReal)) := ENNReal.sub_iInf.symm
    _ = 1 - EReal.exp (-(Dtop : EReal)) := by rw [hE_iInf, hD_sup]

private lemma iSup_nat_min_eq (a : ℝ≥0∞) :
    (⨆ n : ℕ, min a ((n : ℝ≥0) : ℝ≥0∞)) = a := by
  apply le_antisymm
  · exact iSup_le fun n => min_le_left _ _
  · by_cases ha : a = ∞
    · subst ha
      have h1 : (⨆ n : ℕ, min (∞ : ℝ≥0∞) ((n : ℝ≥0) : ℝ≥0∞)) =
          ⨆ n : ℕ, (n : ℝ≥0∞) := by
        congr 1
      rw [h1, ENNReal.iSup_natCast]
    · obtain ⟨n, hn⟩ := exists_nat_ge a.toReal
      have han : a ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal ha, ENNReal.coe_natCast]
        exact ENNReal.ofReal_le_natCast.mpr hn
      calc
        a = min a ((n : ℝ≥0) : ℝ≥0∞) := (min_eq_left han).symm
        _ ≤ ⨆ k : ℕ, min a ((k : ℝ≥0) : ℝ≥0∞) :=
          le_iSup (fun k : ℕ => min a ((k : ℝ≥0) : ℝ≥0∞)) n

private lemma measurable_setLIntegral_Iic (g : ℝ≥0 → ℝ≥0∞) :
    Measurable fun t : ℝ≥0 => ∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal := by
  refine Monotone.measurable fun s t hst => ?_
  exact lintegral_mono_set (Set.Iic_subset_Iic.mpr hst)

private lemma measurable_expNeg_setLIntegral_Iic (g : ℝ≥0 → ℝ≥0∞) :
    Measurable fun t : ℝ≥0 =>
      EReal.exp (-((∫⁻ s in Set.Iic t, g s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) :=
  Kallenberg.Internal.PointProcesses.expNegENN_antitone.measurable.comp (measurable_setLIntegral_Iic g)

/-- Step for [kallenberg2021], Lemma 26.13: for a measurable `f` bounded by `C`, the rate potential
`U_f f` is the expectation of `1 - exp(-∫_0^∞ f(X_t) dt)`. -/
theorem ratePotential_self_eq_lintegral {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → S} {P : Kernel S Ω} {f : S → ℝ≥0∞}
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hf : Measurable f) {C : ℝ≥0}
    (hfC : ∀ y, f y ≤ C) (x : S) :
    ratePotential X P f f x =
      ∫⁻ ω, (1 - EReal.exp (-((∫⁻ t, f (X t ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))) ∂P x := by
  refine lintegral_congr fun ω => ?_
  have hsec : Measurable fun t : ℝ≥0 => X t ω :=
    hX.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable fun t : ℝ≥0 => f (X t ω) := hf.comp hsec
  have hbdd : ∀ t : ℝ≥0, f (X t ω) ≤ C := fun t => hfC (X t ω)
  have h := lintegral_mul_exp_neg hg hbdd
  have hcomm : (∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, f (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X t ω) ∂lebesgueNNReal) =
      ∫⁻ t, f (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, f (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal :=
    lintegral_congr fun t => mul_comm _ _
  rw [hcomm]
  exact h

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S}
  {P : Kernel S Ω} {h : S → ℝ≥0∞}

/-- [kallenberg2021], Lemma 26.13, the bound: `U_h h ≤ 1` for every measurable `h ≥ 0`. The book
assumes that `h` is bounded, which is not needed here. The Markov property is not needed either. -/
theorem ratePotential_self_le_one [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2)
    (hh : Measurable h) (x : S) :
    ratePotential X P h h x ≤ 1 := by
  let hseq : ℕ → S → ℝ≥0∞ := fun n y => min (h y) ((n : ℝ≥0) : ℝ≥0∞)
  have hsec : ∀ ω : Ω, Measurable fun t : ℝ≥0 => X t ω := fun ω =>
    hX.comp (measurable_id.prodMk measurable_const)
  have hle1 : ∀ (ω : Ω) (n : ℕ),
      ∫⁻ t, hseq n (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal ≤ 1 := by
    intro ω n
    have hmono : ∀ t : ℝ≥0,
        hseq n (X t ω) *
          EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) ≤
        hseq n (X t ω) *
          EReal.exp (-((∫⁻ s in Set.Iic t, hseq n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
      intro t
      gcongr
      have hle : (∫⁻ s in Set.Iic t, hseq n (X s ω) ∂lebesgueNNReal) ≤
          ∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal := by
        refine setLIntegral_mono' measurableSet_Iic ?_
        intro s _
        exact min_le_left _ _
      exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle)
    have hmeas_n : Measurable fun t : ℝ≥0 => hseq n (X t ω) :=
      (hh.min measurable_const).comp (hsec ω)
    have hbdd_n : ∀ t : ℝ≥0, hseq n (X t ω) ≤ (n : ℝ≥0) := fun t => min_le_right _ _
    calc
      _ ≤ ∫⁻ t, hseq n (X t ω) *
            EReal.exp (-((∫⁻ s in Set.Iic t, hseq n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
            ∂lebesgueNNReal := lintegral_mono hmono
      _ = 1 - EReal.exp (-((∫⁻ t, hseq n (X t ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) :=
            lintegral_mul_exp_neg hmeas_n hbdd_n
      _ ≤ 1 := tsub_le_self
  have hω_bound : ∀ ω : Ω,
      ∫⁻ t, h (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal ≤ 1 := by
    intro ω
    let F : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t =>
      hseq n (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
    have hF_meas : ∀ n : ℕ, Measurable (F n) := by
      intro n
      have h1 : Measurable fun t : ℝ≥0 => hseq n (X t ω) :=
        (hh.min measurable_const).comp (hsec ω)
      exact h1.mul (measurable_expNeg_setLIntegral_Iic (g := fun t : ℝ≥0 => h (X t ω)))
    have hF_mono : Monotone F := by
      refine monotone_nat_of_le_succ fun n t => ?_
      dsimp only [F]
      gcongr
      exact min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)
    have hF_iSup : ∀ t : ℝ≥0, (⨆ n : ℕ, F n t) =
        h (X t ω) *
          EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
      intro t
      dsimp only [F]
      rw [← ENNReal.iSup_mul]
      congr 1
      exact iSup_nat_min_eq (h (X t ω))
    have hcongr : (fun t : ℝ≥0 => h (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))) =
        fun t : ℝ≥0 => ⨆ n : ℕ, F n t := funext fun t => (hF_iSup t).symm
    rw [hcongr, lintegral_iSup hF_meas hF_mono]
    exact iSup_le fun n => hle1 ω n
  have hrate_eq : ratePotential X P h h x =
      ∫⁻ ω, ∫⁻ t, h (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal ∂P x := by
    unfold ratePotential
    refine lintegral_congr fun ω => ?_
    refine lintegral_congr fun t => ?_
    exact mul_comm _ _
  rw [hrate_eq]
  calc
    ∫⁻ ω, ∫⁻ t, h (X t ω) *
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal ∂P x
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P x := lintegral_mono hω_bound
    _ = 1 := by
      rw [lintegral_one, measure_univ]

private lemma exp_neg_add (a b : ℝ≥0∞) :
    EReal.exp (-((a + b : ℝ≥0∞) : EReal)) =
      EReal.exp (-(a : EReal)) * EReal.exp (-(b : EReal)) :=
  Kallenberg.Internal.PointProcesses.expNegENN_add a b

private lemma expNeg_mul_exp_pos {a : ℝ≥0∞} (ha : a ≠ ∞) :
    EReal.exp (-(a : EReal)) * EReal.exp (a : EReal) = 1 := by
  rw [← EReal.exp_add]
  have h : -(a : EReal) + (a : EReal) = 0 := by
    rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel,
      EReal.coe_zero]
  rw [h, EReal.exp_zero]

private lemma exp_neg_add_mul_exp_pos {a b : ℝ≥0∞} (hb : b ≠ ∞) :
    EReal.exp (-((a + b : ℝ≥0∞) : EReal)) * EReal.exp (b : EReal) =
      EReal.exp (-(a : EReal)) := by
  rw [exp_neg_add, mul_assoc, expNeg_mul_exp_pos hb, mul_one]

private lemma setLIntegral_Iic_lt_top {g : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0} (hC : ∀ t, g t ≤ C)
    (u : ℝ≥0) :
    ∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal < ∞ := by
  calc
    ∫⁻ s in Set.Iic u, g s ∂lebesgueNNReal ≤
        ∫⁻ _ in Set.Iic u, (C : ℝ≥0∞) ∂lebesgueNNReal :=
      setLIntegral_mono' measurableSet_Iic (fun s _ => hC s)
    _ = (C : ℝ≥0∞) * lebesgueNNReal (Set.Iic u) := setLIntegral_const _ _
    _ = (C : ℝ≥0∞) * (u : ℝ≥0∞) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top

private lemma setLIntegral_Iic_sub_eq {h k : ℝ≥0 → ℝ≥0∞} (hk : Measurable k) {C : ℝ≥0}
    (hhC : ∀ t, h t ≤ C) (hkh : ∀ t, k t ≤ h t) (t : ℝ≥0) :
    ∫⁻ s in Set.Iic t, (h s - k s) ∂lebesgueNNReal =
      (∫⁻ s in Set.Iic t, h s ∂lebesgueNNReal) - (∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal) := by
  have hkC : ∀ s, k s ≤ C := fun s => (hkh s).trans (hhC s)
  have hfin : ∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal ≠ ∞ :=
    ne_of_lt (setLIntegral_Iic_lt_top hkC t)
  exact lintegral_sub (μ := lebesgueNNReal.restrict (Set.Iic t)) hk hfin
    (Eventually.of_forall hkh)

/-- Step for [kallenberg2021], Lemma 26.13: for bounded measurable `k ≤ h`, the
decreasing-exponential identity along a path:
`exp(-K u) = exp(-H u) + ∫_0^u exp(-H t) (h - k)(t) exp(-(K u - K t))`. -/
theorem expNeg_add_setLIntegral_mul_expNeg {h k : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) (hk : Measurable k)
    {C : ℝ≥0} (hhC : ∀ t, h t ≤ C) (hkh : ∀ t, k t ≤ h t) (u : ℝ≥0) :
    EReal.exp (-((∫⁻ s in Set.Iic u, k s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) =
      EReal.exp (-((∫⁻ s in Set.Iic u, h s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) +
        ∫⁻ t in Set.Iic u,
          EReal.exp (-((∫⁻ s in Set.Iic t, h s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
            (h t - k t) *
            EReal.exp (-(((∫⁻ s in Set.Iic u, k s ∂lebesgueNNReal : ℝ≥0∞) -
              (∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal : ℝ≥0∞) : ℝ≥0∞) : EReal)) ∂lebesgueNNReal := by
  let H : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ s in Set.Iic t, h s ∂lebesgueNNReal
  let K : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal
  let d : ℝ≥0 → ℝ≥0∞ := fun t => h t - k t
  change EReal.exp (-(K u : EReal)) = EReal.exp (-(H u : EReal)) +
    ∫⁻ t in Set.Iic u, EReal.exp (-(H t : EReal)) * d t *
      EReal.exp (-((K u - K t : ℝ≥0∞) : EReal)) ∂lebesgueNNReal
  have hd : Measurable d := hh.sub hk
  have hdC : ∀ t, d t ≤ C := fun t => tsub_le_self.trans (hhC t)
  have hD_eq : ∀ t, (∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal) = H t - K t := fun t =>
    setLIntegral_Iic_sub_eq hk hhC hkh t
  have hK_le_H : ∀ t, K t ≤ H t := fun t =>
    setLIntegral_mono' measurableSet_Iic (fun s _ => hkh s)
  have hK_mono : Monotone K := fun s t hst =>
    lintegral_mono_set (Set.Iic_subset_Iic.mpr hst)
  have ha := setLIntegral_mul_exp_neg hd hdC u
  have hpoint : ∀ t ∈ Set.Iic u,
      EReal.exp (-(H t : EReal)) * d t * EReal.exp (-((K u - K t : ℝ≥0∞) : EReal)) =
        EReal.exp (-(K u : EReal)) *
          (d t * EReal.exp (-((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal))) := by
    intro t ht
    have htu : t ≤ u := Set.mem_Iic.mp ht
    have hH_decomp : H t = K t + (H t - K t) :=
      (add_tsub_cancel_of_le (hK_le_H t)).symm
    have hK_decomp : K u = K t + (K u - K t) :=
      (add_tsub_cancel_of_le (hK_mono htu)).symm
    have hD_t : (∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal) = H t - K t := hD_eq t
    have hHt : EReal.exp (-(H t : EReal)) =
        EReal.exp (-(K t : EReal)) * EReal.exp (-((H t - K t : ℝ≥0∞) : EReal)) := by
      calc
        EReal.exp (-(H t : EReal)) = EReal.exp (-((K t + (H t - K t) : ℝ≥0∞) : EReal)) :=
          congrArg (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) hH_decomp
        _ = EReal.exp (-(K t : EReal)) * EReal.exp (-((H t - K t : ℝ≥0∞) : EReal)) :=
          exp_neg_add (K t) (H t - K t)
    have hKt : EReal.exp (-(K u : EReal)) =
        EReal.exp (-(K t : EReal)) * EReal.exp (-((K u - K t : ℝ≥0∞) : EReal)) := by
      calc
        EReal.exp (-(K u : EReal)) = EReal.exp (-((K t + (K u - K t) : ℝ≥0∞) : EReal)) :=
          congrArg (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) hK_decomp
        _ = EReal.exp (-(K t : EReal)) * EReal.exp (-((K u - K t : ℝ≥0∞) : EReal)) :=
          exp_neg_add (K t) (K u - K t)
    rw [hD_t, hHt, hKt]
    ac_rfl
  have hI : (∫⁻ t in Set.Iic u,
      EReal.exp (-(H t : EReal)) * d t * EReal.exp (-((K u - K t : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal)
      = EReal.exp (-(K u : EReal)) *
        (∫⁻ t in Set.Iic u, d t *
          EReal.exp (-((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
          ∂lebesgueNNReal) := by
    calc
      _ = ∫⁻ t in Set.Iic u, EReal.exp (-(K u : EReal)) *
            (d t * EReal.exp (-((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)))
            ∂lebesgueNNReal := setLIntegral_congr_fun measurableSet_Iic hpoint
      _ = EReal.exp (-(K u : EReal)) *
            ∫⁻ t in Set.Iic u, d t *
              EReal.exp (-((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
              ∂lebesgueNNReal := by
          rw [lintegral_const_mul' (EReal.exp (-(K u : EReal)))
            (fun t : ℝ≥0 => d t *
              EReal.exp (-((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one (K u)))]
  have hIEq : (∫⁻ t in Set.Iic u,
      EReal.exp (-(H t : EReal)) * d t * EReal.exp (-((K u - K t : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal)
      = EReal.exp (-(K u : EReal)) - EReal.exp (-(H u : EReal)) := by
    rw [hI, ha]
    have hDu : (∫⁻ s in Set.Iic u, d s ∂lebesgueNNReal) = H u - K u := hD_eq u
    rw [hDu]
    have hmul : EReal.exp (-(H u : EReal)) =
        EReal.exp (-(K u : EReal)) * EReal.exp (-((H u - K u : ℝ≥0∞) : EReal)) := by
      rw [← exp_neg_add, add_tsub_cancel_of_le (hK_le_H u)]
    rw [ENNReal.mul_sub (by
      intro _ _
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one (K u))), mul_one, hmul]
  rw [hIEq]
  exact (add_tsub_cancel_of_le (Kallenberg.Internal.PointProcesses.expNegENN_antitone (hK_le_H u))).symm

/-- Step for [kallenberg2021], Lemma 26.13: for bounded measurable `k ≤ h`, the
increasing-exponential identity along a path:
`exp(-K u) = exp(-H u) + ∫_0^u exp(-K t) (h - k)(t) exp(-(H u - H t))`. -/
theorem expNeg_add_setLIntegral_mul_exp {h k : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) (hk : Measurable k)
    {C : ℝ≥0} (hhC : ∀ t, h t ≤ C) (hkh : ∀ t, k t ≤ h t) (u : ℝ≥0) :
    EReal.exp (-((∫⁻ s in Set.Iic u, k s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) =
      EReal.exp (-((∫⁻ s in Set.Iic u, h s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) +
        ∫⁻ t in Set.Iic u,
          EReal.exp (-((∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
            (h t - k t) *
            EReal.exp (-(((∫⁻ s in Set.Iic u, h s ∂lebesgueNNReal : ℝ≥0∞) -
              (∫⁻ s in Set.Iic t, h s ∂lebesgueNNReal : ℝ≥0∞) : ℝ≥0∞) : EReal)) ∂lebesgueNNReal := by
  let H : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ s in Set.Iic t, h s ∂lebesgueNNReal
  let K : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ s in Set.Iic t, k s ∂lebesgueNNReal
  let d : ℝ≥0 → ℝ≥0∞ := fun t => h t - k t
  change EReal.exp (-(K u : EReal)) = EReal.exp (-(H u : EReal)) +
    ∫⁻ t in Set.Iic u, EReal.exp (-(K t : EReal)) * d t *
      EReal.exp (-((H u - H t : ℝ≥0∞) : EReal)) ∂lebesgueNNReal
  have hd : Measurable d := hh.sub hk
  have hdC : ∀ t, d t ≤ C := fun t => tsub_le_self.trans (hhC t)
  have hD_eq : ∀ t, (∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal) = H t - K t := fun t =>
    setLIntegral_Iic_sub_eq hk hhC hkh t
  have hK_le_H : ∀ t, K t ≤ H t := fun t =>
    setLIntegral_mono' measurableSet_Iic (fun s _ => hkh s)
  have hH_mono : Monotone H := fun s t hst =>
    lintegral_mono_set (Set.Iic_subset_Iic.mpr hst)
  have hb := setLIntegral_mul_exp hd hdC u
  have hb_sub : (∫⁻ t in Set.Iic u, d t *
      EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)
        ∂lebesgueNNReal)
      = EReal.exp ((∫⁻ s in Set.Iic u, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal) - 1 :=
    ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hb
  have hpoint : ∀ t ∈ Set.Iic u,
      EReal.exp (-(K t : EReal)) * d t * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal)) =
        EReal.exp (-(H u : EReal)) *
          (d t * EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
    intro t ht
    have htu : t ≤ u := Set.mem_Iic.mp ht
    have hD_t : (∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal) = H t - K t := hD_eq t
    have hHt_decomp : H t = K t + (H t - K t) :=
      (add_tsub_cancel_of_le (hK_le_H t)).symm
    have hHu_decomp : H u = (K t + (H u - H t)) + (H t - K t) := by
      calc
        H u = H t + (H u - H t) := (add_tsub_cancel_of_le (hH_mono htu)).symm
        _ = (K t + (H t - K t)) + (H u - H t) :=
              congrArg (fun x : ℝ≥0∞ => x + (H u - H t)) hHt_decomp
        _ = (K t + (H u - H t)) + (H t - K t) := by ac_rfl
    have hZ : H t - K t ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt tsub_le_self (setLIntegral_Iic_lt_top hhC t))
    have hHu_aux : EReal.exp (-(H u : EReal)) =
        EReal.exp (-(((K t + (H u - H t)) + (H t - K t) : ℝ≥0∞) : EReal)) :=
      congrArg (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) hHu_decomp
    have hmain : EReal.exp (-(H u : EReal)) *
        EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal) =
        EReal.exp (-(K t : EReal)) * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal)) := by
      rw [hD_t]
      calc
        EReal.exp (-(H u : EReal)) * EReal.exp ((H t - K t : ℝ≥0∞) : EReal)
            = EReal.exp (-(((K t + (H u - H t)) + (H t - K t) : ℝ≥0∞) : EReal)) *
                EReal.exp ((H t - K t : ℝ≥0∞) : EReal) := by
              rw [hHu_aux]
        _ = EReal.exp (-((K t + (H u - H t) : ℝ≥0∞) : EReal)) :=
              exp_neg_add_mul_exp_pos (a := K t + (H u - H t)) (b := H t - K t) hZ
        _ = EReal.exp (-(K t : EReal)) * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal)) :=
              exp_neg_add (K t) (H u - H t)
    calc
      EReal.exp (-(K t : EReal)) * d t * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal))
          = d t * (EReal.exp (-(K t : EReal)) *
              EReal.exp (-((H u - H t : ℝ≥0∞) : EReal))) := by ac_rfl
      _ = d t * (EReal.exp (-(H u : EReal)) *
            EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
            rw [← hmain]
      _ = EReal.exp (-(H u : EReal)) *
            (d t * EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)) := by
            ac_rfl
  have hI : (∫⁻ t in Set.Iic u,
      EReal.exp (-(K t : EReal)) * d t * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal)
      = EReal.exp (-(H u : EReal)) *
        (∫⁻ t in Set.Iic u, d t *
          EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)
          ∂lebesgueNNReal) := by
    calc
      _ = ∫⁻ t in Set.Iic u, EReal.exp (-(H u : EReal)) *
            (d t * EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
            ∂lebesgueNNReal := setLIntegral_congr_fun measurableSet_Iic hpoint
      _ = EReal.exp (-(H u : EReal)) *
            ∫⁻ t in Set.Iic u, d t *
              EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal)
              ∂lebesgueNNReal := by
          rw [lintegral_const_mul' (EReal.exp (-(H u : EReal)))
            (fun t : ℝ≥0 => d t *
              EReal.exp ((∫⁻ s in Set.Iic t, d s ∂lebesgueNNReal : ℝ≥0∞) : EReal))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one (H u)))]
  have hIEq : (∫⁻ t in Set.Iic u,
      EReal.exp (-(K t : EReal)) * d t * EReal.exp (-((H u - H t : ℝ≥0∞) : EReal))
        ∂lebesgueNNReal)
      = EReal.exp (-(K u : EReal)) - EReal.exp (-(H u : EReal)) := by
    rw [hI, hb_sub]
    have hDu : (∫⁻ s in Set.Iic u, d s ∂lebesgueNNReal) = H u - K u := hD_eq u
    rw [hDu]
    have hHu_split : H u = K u + (H u - K u) := by
      rw [add_comm]
      exact (tsub_add_cancel_of_le (hK_le_H u)).symm
    have hEHu_exp : EReal.exp (-(H u : EReal)) *
        EReal.exp ((H u - K u : ℝ≥0∞) : EReal) = EReal.exp (-(K u : EReal)) := by
      calc
        EReal.exp (-(H u : EReal)) * EReal.exp ((H u - K u : ℝ≥0∞) : EReal)
            = EReal.exp (-((K u + (H u - K u) : ℝ≥0∞) : EReal)) *
                EReal.exp ((H u - K u : ℝ≥0∞) : EReal) := by
              rw [congrArg (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) hHu_split]
        _ = EReal.exp (-(K u : EReal)) :=
              exp_neg_add_mul_exp_pos
                (ne_of_lt (lt_of_le_of_lt tsub_le_self (setLIntegral_Iic_lt_top hhC u)))
    rw [ENNReal.mul_sub (by
      intro _ _
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one (H u))), mul_one, hEHu_exp]
  rw [hIEq]
  exact (add_tsub_cancel_of_le (Kallenberg.Internal.PointProcesses.expNegENN_antitone (hK_le_H u))).symm

end Kallenberg.Internal.ErgodicTheory
