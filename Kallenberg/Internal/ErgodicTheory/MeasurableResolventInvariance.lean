/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
public import Kallenberg.Internal.ErgodicTheory.InvariantKernelLpContractions
public import Kallenberg.Internal.LimitTheorems.Tightness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results: invariance for the semigroup and for the resolvent, on a measurable space

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {S : Type*} [MeasurableSpace S]

/-- Joint measurability of the transition operator in time and state, from measurability of the
kernel in the pair. -/
private theorem measurable_transitionOpENNReal_of_measurable {κ : ℝ≥0 → Kernel S S}
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : ℝ≥0 × S ↦ (κ p.1).transitionOpENNReal f p.2 := by
  let K : Kernel (ℝ≥0 × S) S :=
    { toFun := fun p ↦ κ p.1 p.2
      measurable' := Measure.measurable_of_measurable_coe _ (fun B hB ↦ hmeas B hB) }
  have h : Measurable fun p : ℝ≥0 × S ↦ ∫⁻ y, f y ∂K p :=
    Measurable.lintegral_kernel (κ := K) hf
  change Measurable fun p : ℝ≥0 × S ↦ ∫⁻ y, f y ∂K p
  exact h

/-- The transition operators of a semigroup compose in the expected order. -/
private theorem transitionOpENNReal_comp {κ : ℝ≥0 → Kernel S S}
    (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s) {f : S → ℝ≥0∞} (hf : Measurable f) (s t : ℝ≥0) :
    (κ s).transitionOpENNReal ((κ t).transitionOpENNReal f) = (κ (s + t)).transitionOpENNReal f := by
  funext x
  have h := Kernel.lintegral_comp (κ t) (κ s) x hf
  rw [← hadd s t] at h
  exact h.symm

/-- Tonelli rewriting of the `a`-weighted resolvent integral. -/
private theorem lintegral_const_mul_semigroupResolvent {κ : ℝ≥0 → Kernel S S}
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B)
    (lam : Measure S) [SigmaFinite lam] (a : ℝ≥0) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, a * semigroupResolvent κ a g x ∂lam
      = a * ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) *
          (∫⁻ x, (κ t).transitionOpENNReal g x ∂lam) ∂lebesgueNNReal := by
  rw [lintegral_const_mul' (a : ℝ≥0∞) _ (by simp)]
  congr 1
  have hT : Measurable fun p : ℝ≥0 × S ↦ (κ p.1).transitionOpENNReal g p.2 :=
    measurable_transitionOpENNReal_of_measurable hmeas hg
  have hswap : Measurable fun q : S × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * q.2))) *
      (κ q.2).transitionOpENNReal g q.1 := by
    have h1 : Measurable fun q : S × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * q.2))) := by fun_prop
    exact h1.mul (hT.comp measurable_swap)
  rw [show ∫⁻ x, semigroupResolvent κ a g x ∂lam
      = ∫⁻ x, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) *
          (κ t).transitionOpENNReal g x ∂lebesgueNNReal ∂lam from rfl]
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  apply lintegral_congr
  intro t
  change ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * t))) * (∫⁻ y, g y ∂κ t x) ∂lam =
    ENNReal.ofReal (Real.exp (-(a * t))) * ∫⁻ x, (∫⁻ y, g y ∂κ t x) ∂lam
  rw [lintegral_const_mul _ (Measurable.lintegral_kernel (κ := κ t) hg)]

/-- Translation by a fixed nonnegative time preserves almost everywhere equality for
`lebesgueNNReal`. -/
private theorem ae_shift_of_ae_eq {C : ℝ≥0∞} {φ : ℝ≥0 → ℝ≥0∞}
    (hφ : ∀ᵐ t ∂lebesgueNNReal, φ t = C) (t0 : ℝ≥0) :
    ∀ᵐ s ∂lebesgueNNReal, φ (s + t0) = C := by
  rw [ae_iff] at hφ ⊢
  have hset : {s : ℝ≥0 | ¬ φ (s + t0) = C} =
      {s : ℝ≥0 | s + t0 ∈ {u : ℝ≥0 | ¬ φ u = C}} := rfl
  rw [hset, lebesgueNNReal_preimage_add t0 {u : ℝ≥0 | ¬ φ u = C}]
  exact measure_mono_null Set.inter_subset_left hφ

/-- Laplace uniqueness after exponential damping: if a measurable nonnegative function `φ` on
`ℝ≥0` has, for every `a ≥ c > 0`, the same exponentially weighted integral as a finite constant
`C`, then `φ = C` almost everywhere. -/
theorem ae_eq_const_of_laplace {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ a : ℝ≥0, c ≤ a →
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) * φ t ∂lebesgueNNReal
        = C * (a : ℝ≥0∞)⁻¹) :
    ∀ᵐ t ∂lebesgueNNReal, φ t = C := by
  have hc_zero : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hCinv_lt : C * (c : ℝ≥0∞)⁻¹ < ∞ :=
    ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc_zero))
  have hfin_c : ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(c * t))) * φ t ∂lebesgueNNReal < ∞ := by
    rw [h c le_rfl]
    exact hCinv_lt
  have hd_meas_c : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(c * t))) := by
    fun_prop
  have hφ_lt_top : ∀ᵐ t ∂lebesgueNNReal, φ t < ∞ := by
    have hae_prod := ae_lt_top (hd_meas_c.mul hφ) (ne_of_lt hfin_c)
    filter_upwards [hae_prod] with t ht
    change ENNReal.ofReal (Real.exp (-(c * t))) * φ t < ∞ at ht
    by_cases htop : φ t = ∞
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))] at ht
      exact absurd ht (lt_irrefl ∞)
    · exact lt_top_iff_ne_top.mpr htop
  let dμ : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(c * t))) * φ t
  let dν : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(c * t))) * C
  have hdμ_meas : Measurable dμ := hd_meas_c.mul hφ
  have hdν_meas : Measurable dν := hd_meas_c.mul measurable_const
  have hdμ_lt_top : ∀ᵐ t ∂lebesgueNNReal, dμ t < ∞ := by
    filter_upwards [hφ_lt_top] with t ht
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht
  have hdν_lt_top : ∀ᵐ t ∂lebesgueNNReal, dν t < ∞ := by
    filter_upwards with t
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hC)
  let μ : Measure ℝ≥0 := lebesgueNNReal.withDensity dμ
  let ν : Measure ℝ≥0 := lebesgueNNReal.withDensity dν
  have hμ_univ_lt : μ Set.univ < ∞ := by
    rw [withDensity_apply dμ MeasurableSet.univ, Measure.restrict_univ]
    simpa [μ, dμ] using hfin_c
  have hν_univ_lt : ν Set.univ < ∞ := by
    rw [withDensity_apply dν MeasurableSet.univ, Measure.restrict_univ]
    have hνint : ∫⁻ t : ℝ≥0, dν t ∂lebesgueNNReal = (c : ℝ≥0∞)⁻¹ * C := by
      simp only [dν]
      rw [lintegral_mul_const C hd_meas_c, lintegral_ofReal_exp_neg_mul_lebesgueNNReal hc]
    rw [hνint]
    exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc_zero))
      (lt_top_iff_ne_top.mpr hC)
  have : IsFiniteMeasure μ := ⟨hμ_univ_lt⟩
  have : IsFiniteMeasure ν := ⟨hν_univ_lt⟩
  let e : (Fin 1 → ℝ≥0) ≃ᵐ ℝ≥0 := MeasurableEquiv.funUnique (Fin 1) ℝ≥0
  let μ' : Measure (Fin 1 → ℝ≥0) := Measure.map e.symm μ
  let ν' : Measure (Fin 1 → ℝ≥0) := Measure.map e.symm ν
  have hμ'_univ_lt : μ' Set.univ < ∞ := by
    rw [Measure.map_apply e.symm.measurable MeasurableSet.univ]
    simp
  have hν'_univ_lt : ν' Set.univ < ∞ := by
    rw [Measure.map_apply e.symm.measurable MeasurableSet.univ]
    simp
  have : IsFiniteMeasure μ' := ⟨hμ'_univ_lt⟩
  have : IsFiniteMeasure ν' := ⟨hν'_univ_lt⟩
  have hnn_eval : ∀ (u : Fin 1 → ℝ≥0) (t : ℝ≥0),
      (Kallenberg.Internal.LimitTheorems.nnLaplace u (e.symm t) : ℝ) =
        Real.exp (-(u 0 : ℝ) * (t : ℝ)) := by
    intro u t
    simp [Kallenberg.Internal.LimitTheorems.nnLaplace, e, MeasurableEquiv.funUnique]
  have hlaplace_eq : ∀ u : Fin 1 → ℝ≥0,
      ∫ x, Kallenberg.Internal.LimitTheorems.nnLaplace u x ∂μ' =
        ∫ x, Kallenberg.Internal.LimitTheorems.nnLaplace u x ∂ν' := by
    intro u
    let a : ℝ≥0 := c + u 0
    have ha : c ≤ a := le_self_add
    have ha_pos : 0 < a := lt_of_lt_of_le hc ha
    have ha_zero : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have hCinv_lt : C * (a : ℝ≥0∞)⁻¹ < ∞ :=
      ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC)
        (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr ha_zero))
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have ha_coe : (a : ℝ) = (c : ℝ) + (u 0 : ℝ) := by
      simp [a, NNReal.coe_add]
    have hμ_eq : ∫ t : ℝ≥0, Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂μ
        = (C * (a : ℝ≥0∞)⁻¹).toReal := by
      have h_int : ∫ t : ℝ≥0, Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂μ
          = ∫ t : ℝ≥0, (dμ t).toReal * Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂lebesgueNNReal := by
        rw [integral_withDensity_eq_integral_toReal_smul hdμ_meas hdμ_lt_top]
        apply integral_congr_ae
        filter_upwards with t
        simp [smul_eq_mul]
      rw [h_int]
      have h_toReal : (fun t : ℝ≥0 ↦ (dμ t).toReal * Real.exp (-(u 0 : ℝ) * (t : ℝ))) =ᵐ[lebesgueNNReal]
          fun t : ℝ≥0 ↦ Real.exp (-((a : ℝ) * (t : ℝ))) * (φ t).toReal := by
        filter_upwards [hφ_lt_top] with t ht
        have hdc : (ENNReal.ofReal (Real.exp (-(c * t)))).toReal = Real.exp (-((c : ℝ) * (t : ℝ))) := by
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
        change (ENNReal.ofReal (Real.exp (-(c * t))) * φ t).toReal *
            Real.exp (-(u 0 : ℝ) * (t : ℝ)) = _
        rw [ENNReal.toReal_mul, hdc]
        calc
          (Real.exp (-((c : ℝ) * (t : ℝ))) * (φ t).toReal) * Real.exp (-(u 0 : ℝ) * (t : ℝ))
              = (Real.exp (-((c : ℝ) * (t : ℝ))) * Real.exp (-(u 0 : ℝ) * (t : ℝ))) *
                  (φ t).toReal := by ring
          _ = Real.exp (-((a : ℝ) * (t : ℝ))) * (φ t).toReal := by
              congr 1
              rw [← Real.exp_add]
              congr 1
              rw [ha_coe]
              ring
      rw [integral_congr_ae h_toReal]
      let g : ℝ≥0 → ℝ := fun t ↦ Real.exp (-((a : ℝ) * (t : ℝ))) * (φ t).toReal
      change ∫ t : ℝ≥0, g t ∂lebesgueNNReal = (C * (a : ℝ≥0∞)⁻¹).toReal
      have hg_nonneg : 0 ≤ᵐ[lebesgueNNReal] g :=
        ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      have hg_meas : Measurable g := by
        have h1 : Measurable fun t : ℝ≥0 ↦ Real.exp (-((a : ℝ) * (t : ℝ))) := by fun_prop
        exact h1.mul hφ.ennreal_toReal
      have h_ae_ofReal : (fun t : ℝ≥0 ↦ ENNReal.ofReal (g t)) =ᵐ[lebesgueNNReal]
          fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * t))) * φ t := by
        filter_upwards [hφ_lt_top] with t ht
        change ENNReal.ofReal (Real.exp (-((a : ℝ) * (t : ℝ))) * (φ t).toReal) =
          ENNReal.ofReal (Real.exp (-(a * t))) * φ t
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        have h2 : ENNReal.ofReal (φ t).toReal = φ t := ENNReal.ofReal_toReal ht.ne
        rw [h2]
      have hlin : ∫⁻ t : ℝ≥0, ENNReal.ofReal (g t) ∂lebesgueNNReal = C * (a : ℝ≥0∞)⁻¹ := by
        rw [lintegral_congr_ae h_ae_ofReal]
        exact h a ha
      have hlin_lt : ∫⁻ t : ℝ≥0, ENNReal.ofReal (g t) ∂lebesgueNNReal < ∞ := by
        rw [hlin]
        exact hCinv_lt
      have hg_int : Integrable g lebesgueNNReal :=
        ⟨hg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hg_nonneg).mpr hlin_lt⟩
      have hof := ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg
      rw [hlin] at hof
      have hnonneg_int : 0 ≤ ∫ t : ℝ≥0, g t ∂lebesgueNNReal :=
        integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      have := congrArg ENNReal.toReal hof
      rwa [ENNReal.toReal_ofReal hnonneg_int] at this
    have hν_eq : ∫ t : ℝ≥0, Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂ν
        = (C * (a : ℝ≥0∞)⁻¹).toReal := by
      have h_int : ∫ t : ℝ≥0, Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂ν
          = ∫ t : ℝ≥0, (dν t).toReal * Real.exp (-(u 0 : ℝ) * (t : ℝ)) ∂lebesgueNNReal := by
        rw [integral_withDensity_eq_integral_toReal_smul hdν_meas hdν_lt_top]
        apply integral_congr_ae
        filter_upwards with t
        simp [smul_eq_mul]
      rw [h_int]
      have h_toReal : (fun t : ℝ≥0 ↦ (dν t).toReal * Real.exp (-(u 0 : ℝ) * (t : ℝ))) =
          fun t : ℝ≥0 ↦ Real.exp (-((a : ℝ) * (t : ℝ))) * C.toReal := by
        funext t
        have hdc : (ENNReal.ofReal (Real.exp (-(c * t)))).toReal = Real.exp (-((c : ℝ) * (t : ℝ))) := by
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
        change (ENNReal.ofReal (Real.exp (-(c * t))) * C).toReal *
            Real.exp (-(u 0 : ℝ) * (t : ℝ)) = _
        rw [ENNReal.toReal_mul, hdc]
        calc
          (Real.exp (-((c : ℝ) * (t : ℝ))) * C.toReal) * Real.exp (-(u 0 : ℝ) * (t : ℝ))
              = (Real.exp (-((c : ℝ) * (t : ℝ))) * Real.exp (-(u 0 : ℝ) * (t : ℝ))) * C.toReal := by
                ring
          _ = Real.exp (-((a : ℝ) * (t : ℝ))) * C.toReal := by
              congr 1
              rw [← Real.exp_add]
              congr 1
              rw [ha_coe]
              ring
      rw [h_toReal]
      have hexp_eq : (fun t : ℝ≥0 ↦ Real.exp (-((a : ℝ) * (t : ℝ)))) =
          fun t : ℝ≥0 ↦ Real.exp (-(a : ℝ) * (t : ℝ)) := by
        funext t
        congr 1
        rw [neg_mul]
      rw [integral_mul_const, hexp_eq, Kallenberg.Internal.Feller.integral_exp_weight haR]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp [mul_comm]
    dsimp only [μ', ν']
    rw [integral_map_equiv e.symm, integral_map_equiv e.symm]
    simp only [hnn_eval u]
    rw [hμ_eq, hν_eq]
  have hmap_eq : μ' = ν' := Kallenberg.Internal.LimitTheorems.measure_eq_of_nnLaplace hlaplace_eq
  have h_back : ∀ (m : Measure ℝ≥0), Measure.map e (Measure.map e.symm m) = m := by
    intro m
    rw [Measure.map_map e.measurable e.symm.measurable]
    have hcomp : (e ∘ e.symm : ℝ≥0 → ℝ≥0) = id := funext fun x ↦ e.apply_symm_apply x
    rw [hcomp, Measure.map_id]
  have hμν : μ = ν := by
    have h := congrArg (Measure.map e) hmap_eq
    rwa [h_back μ, h_back ν] at h
  have hae : dμ =ᵐ[lebesgueNNReal] dν := by
    rw [← withDensity_eq_iff hdμ_meas.aemeasurable hdν_meas.aemeasurable (ne_of_lt hfin_c)]
    exact hμν
  filter_upwards [hae] with t ht
  have hd0 : ENNReal.ofReal (Real.exp (-(c * t))) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hdtop : ENNReal.ofReal (Real.exp (-(c * t))) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  exact (ENNReal.mul_right_inj hd0 hdtop).mp ht

/-- For a set `B` of finite measure, the resolvent identity
forces `λ T_t 1_B = λ B` at every positive time `t`. -/
private theorem lintegral_transitionOpENNReal_indicator_eq_of_finite {κ : ℝ≥0 → Kernel S S}
    (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B)
    (lam : Measure S) [SigmaFinite lam] {c : ℝ≥0} (hc : 0 < c)
    (H : ∀ a, c ≤ a → ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ x, a * semigroupResolvent κ a f x ∂lam = ∫⁻ x, f x ∂lam)
    {B : Set S} (hB : MeasurableSet B) (hBfin : lam B < ∞) :
    ∀ t, 0 < t → ∫⁻ x, (κ t).transitionOpENNReal (B.indicator 1) x ∂lam = lam B := by
  intro t0 _
  let f : S → ℝ≥0∞ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  let φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ x, (κ t).transitionOpENNReal f x ∂lam
  have hjoint : Measurable fun p : ℝ≥0 × S ↦ (κ p.1).transitionOpENNReal f p.2 :=
    measurable_transitionOpENNReal_of_measurable hmeas hf
  have hφ_meas : Measurable φ := by
    have h := Measurable.lintegral_prod_right' (ν := lam) hjoint
    simpa [φ] using h
  have hlaplace : ∀ a : ℝ≥0, c ≤ a →
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) * φ t ∂lebesgueNNReal
        = lam B * (a : ℝ≥0∞)⁻¹ := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hc ha
    have ha_zero : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have hH := H a ha f hf
    have hleft := lintegral_const_mul_semigroupResolvent hmeas lam a hf
    rw [hleft] at hH
    have hright : ∫⁻ x, f x ∂lam = lam B := by
      simpa [f] using lintegral_indicator_one (μ := lam) hB
    rw [hright] at hH
    calc
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) * φ t ∂lebesgueNNReal
          = (a : ℝ≥0∞)⁻¹ * (a * ∫⁻ t : ℝ≥0,
              ENNReal.ofReal (Real.exp (-(a * t))) * φ t ∂lebesgueNNReal) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha_zero (by simp), one_mul]
      _ = (a : ℝ≥0∞)⁻¹ * lam B := by rw [hH]
      _ = lam B * (a : ℝ≥0∞)⁻¹ := mul_comm _ _
  have hφ_ae : ∀ᵐ t ∂lebesgueNNReal, φ t = lam B :=
    ae_eq_const_of_laplace hφ_meas (ne_of_lt hBfin) hc hlaplace
  have h_ae_shift : ∀ᵐ s ∂lebesgueNNReal, φ (s + t0) = lam B :=
    ae_shift_of_ae_eq hφ_ae t0
  have hg_meas : Measurable ((κ t0).transitionOpENNReal f) :=
    Measurable.lintegral_kernel (κ := κ t0) hf
  have hHc := H c le_rfl ((κ t0).transitionOpENNReal f) hg_meas
  have hleft := lintegral_const_mul_semigroupResolvent hmeas lam c hg_meas
  rw [hleft] at hHc
  have hinner : ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(c * s))) *
      (∫⁻ x : S, (κ s).transitionOpENNReal ((κ t0).transitionOpENNReal f) x ∂lam) ∂lebesgueNNReal
      = ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(c * s))) * φ (s + t0) ∂lebesgueNNReal := by
    apply lintegral_congr
    intro s
    rw [transitionOpENNReal_comp hadd hf s t0]
  rw [hinner] at hHc
  have h_shift_int : ∫⁻ s : ℝ≥0,
      ENNReal.ofReal (Real.exp (-(c * s))) * φ (s + t0) ∂lebesgueNNReal
      = ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(c * s))) * lam B ∂lebesgueNNReal := by
    apply lintegral_congr_ae
    filter_upwards [h_ae_shift] with s hs
    rw [hs]
  rw [h_shift_int] at hHc
  have hconst : ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(c * s))) * lam B ∂lebesgueNNReal
      = (c : ℝ≥0∞)⁻¹ * lam B := by
    have hd_meas : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(c * s))) := by fun_prop
    rw [lintegral_mul_const (lam B) hd_meas, lintegral_ofReal_exp_neg_mul_lebesgueNNReal hc]
  rw [hconst] at hHc
  have hc_zero : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hc_top : (c : ℝ≥0∞) ≠ ∞ := by simp
  have hc_mul : (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * lam B) = lam B := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc_zero hc_top, one_mul]
  rw [hc_mul] at hHc
  exact hHc.symm

/-- Used for [kallenberg2021], Lemma 26.19, on any measurable space: let `κ` be a family of kernels
with `κ (s + t) = κ t ∘ κ s`, jointly measurable in the time and the state. A σ-finite measure is
invariant for `κ t`, for every `t > 0`, if and only if it is invariant for the normalized resolvent
`a U_a`, for every `a ≥ c`. No bound on the masses of the kernels is needed. -/
theorem forall_invariant_iff_forall_semigroupResolvent_of_add {κ : ℝ≥0 → Kernel S S}
    (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B)
    (lam : Measure S) [SigmaFinite lam] {c : ℝ≥0} (hc : 0 < c) :
    (∀ t, 0 < t → (κ t).Invariant lam) ↔
      ∀ a, c ≤ a → ∀ f : S → ℝ≥0∞, Measurable f →
        ∫⁻ x, a * semigroupResolvent κ a f x ∂lam = ∫⁻ x, f x ∂lam := by
  constructor
  · intro hInv a ha f hf
    have ha_pos : 0 < a := lt_of_lt_of_le hc ha
    have ha_zero : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
    have ha_top : (a : ℝ≥0∞) ≠ ∞ := by simp
    rw [lintegral_const_mul_semigroupResolvent hmeas lam a hf]
    have h_ae : ∀ᵐ t ∂lebesgueNNReal,
        ∫⁻ x, (κ t).transitionOpENNReal f x ∂lam = ∫⁻ x, f x ∂lam := by
      filter_upwards [ae_pos_lebesgueNNReal] with t ht
      exact (invariant_iff_lintegral_transitionOpENNReal.mp (hInv t ht)) f hf
    have hcongr : ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) *
        (∫⁻ x, (κ t).transitionOpENNReal f x ∂lam) ∂lebesgueNNReal
        = ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) *
          (∫⁻ x, f x ∂lam) ∂lebesgueNNReal := by
      apply lintegral_congr_ae
      filter_upwards [h_ae] with t ht
      rw [ht]
    rw [hcongr]
    have hd_meas : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * t))) := by fun_prop
    rw [lintegral_mul_const (∫⁻ x, f x ∂lam) hd_meas, lintegral_ofReal_exp_neg_mul_lebesgueNNReal ha_pos]
    rw [← mul_assoc, ENNReal.mul_inv_cancel ha_zero ha_top, one_mul]
  · intro H t ht
    change lam.bind (κ t) = lam
    apply Measure.ext
    intro B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable (κ t))]
    have hbind_eq : ∫⁻ x, (κ t x) B ∂lam =
        ∫⁻ x, (κ t).transitionOpENNReal (B.indicator 1) x ∂lam := by
      apply lintegral_congr
      intro x
      rw [Kernel.transitionOpENNReal, lintegral_indicator_one hB]
    rw [hbind_eq]
    let Bn : ℕ → Set S := fun n ↦ B ∩ spanningSets lam n
    have hBn_meas : ∀ n, MeasurableSet (Bn n) := fun n ↦ hB.inter (measurableSet_spanningSets lam n)
    have hBn_fin : ∀ n, lam (Bn n) < ∞ := by
      intro n
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top lam n)
    have hBn_eq : ∀ n, ∫⁻ x, (κ t).transitionOpENNReal ((Bn n).indicator 1) x ∂lam = lam (Bn n) :=
      fun n ↦ lintegral_transitionOpENNReal_indicator_eq_of_finite hadd hmeas lam hc H
        (hBn_meas n) (hBn_fin n) t ht
    have hmono : Monotone Bn := fun m n hmn ↦
      Set.inter_subset_inter_right B (monotone_spanningSets lam hmn)
    have hunion : ⋃ n, Bn n = B := by
      simp only [Bn]
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hf_mono : Monotone fun n ↦ (Bn n).indicator (1 : S → ℝ≥0∞) := by
      intro m n hmn x
      by_cases hx : x ∈ Bn m
      · have hx' : x ∈ Bn n := hmono hmn hx
        simp [Set.indicator, hx, hx']
      · by_cases hx' : x ∈ Bn n <;> simp [Set.indicator, hx, hx']
    have hf_sup : (⨆ n, (Bn n).indicator (1 : S → ℝ≥0∞)) = B.indicator 1 := by
      funext x
      simp only [iSup_apply]
      by_cases hxB : x ∈ B
      · have hmem : ∃ n, x ∈ Bn n := by
          have : x ∈ ⋃ n, Bn n := by rw [hunion]; exact hxB
          simpa using this
        obtain ⟨n0, hn0⟩ := hmem
        apply le_antisymm
        · refine iSup_le fun n ↦ ?_
          by_cases hx : x ∈ Bn n <;> simp [Set.indicator, hx, hxB]
        · exact le_iSup_of_le n0 (by simp [Set.indicator, hxB, hn0])
      · apply le_antisymm
        · refine iSup_le fun n ↦ ?_
          have hx : x ∉ Bn n := fun h ↦ hxB (Set.inter_subset_left h)
          simp [Set.indicator, hx, hxB]
        · simp [Set.indicator, hxB]
    have hT_sup : ∀ x, (κ t).transitionOpENNReal (B.indicator 1) x =
        ⨆ n, (κ t).transitionOpENNReal ((Bn n).indicator 1) x := by
      intro x
      rw [← hf_sup]
      simp only [Kernel.transitionOpENNReal, iSup_apply]
      have hmeas_fn : ∀ n, Measurable fun y : S ↦ (Bn n).indicator (1 : S → ℝ≥0∞) y :=
        fun n ↦ measurable_const.indicator (hBn_meas n)
      rw [lintegral_iSup hmeas_fn hf_mono]
    calc
      ∫⁻ x, (κ t).transitionOpENNReal (B.indicator 1) x ∂lam
          = ∫⁻ x, ⨆ n, (κ t).transitionOpENNReal ((Bn n).indicator 1) x ∂lam := by
              apply lintegral_congr
              intro x
              exact hT_sup x
      _ = ⨆ n, ∫⁻ x, (κ t).transitionOpENNReal ((Bn n).indicator 1) x ∂lam := by
              apply lintegral_iSup
              · intro n
                exact Measurable.lintegral_kernel (κ := κ t)
                  (measurable_const.indicator (hBn_meas n))
              · intro m n hmn x
                apply lintegral_mono
                intro y
                by_cases hy : y ∈ Bn m
                · have hy' : y ∈ Bn n := hmono hmn hy
                  simp [Set.indicator, hy, hy']
                · by_cases hy' : y ∈ Bn n <;> simp [Set.indicator, hy, hy']
      _ = ⨆ n, lam (Bn n) := iSup_congr hBn_eq
      _ = lam (⋃ n, Bn n) := by
              apply iSup_eq_of_forall_le_of_tendsto (F := atTop)
              · intro n
                exact measure_mono (Set.subset_iUnion Bn n)
              · exact tendsto_measure_iUnion_atTop hmono
      _ = lam B := by rw [hunion]

/-- [kallenberg2021], Lemma 26.19, for semigroups which are not Feller: the same equivalence
holds on any measurable space, for a σ-finite measure `λ` and a transition semigroup which is
measurable in the pair of the time and the state. -/
theorem forall_invariant_iff_forall_semigroupResolvent_of_measurable {S' : Type*}
    [MeasurableSpace S'] {κ : ℝ≥0 → Kernel S' S'}
    (hκ : Kernel.IsTransitionSemigroup κ)
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S' ↦ κ p.1 p.2 B)
    (lam : Measure S') [SigmaFinite lam] {c : ℝ≥0} (hc : 0 < c) :
    (∀ t, 0 < t → (κ t).Invariant lam) ↔
      ∀ a, c ≤ a → ∀ f : S' → ℝ≥0∞, Measurable f →
        ∫⁻ x, a * semigroupResolvent κ a f x ∂lam = ∫⁻ x, f x ∂lam := by
  exact forall_invariant_iff_forall_semigroupResolvent_of_add hκ.add hmeas lam hc

end Kallenberg.Internal.ErgodicTheory
