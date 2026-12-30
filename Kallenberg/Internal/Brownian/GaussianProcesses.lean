/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results ([kallenberg2021], 14.1, 14.2)

Results of Chapter 14 that proofs of Chapters 11 to 13 use. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.Brownian

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A continuous linear form on `ι → ℝ` is a linear combination of the coordinates. -/
private lemma exists_coeff {ι : Type*} [Fintype ι] (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ c : ι → ℝ, ∀ x, L x = ∑ i, c i * x i := by
  classical
  refine ⟨fun i ↦ L fun j ↦ if i = j then 1 else 0, fun x ↦ ?_⟩
  have h := LinearMap.pi_apply_eq_sum_univ L.toLinearMap x
  simpa [mul_comm] using h

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], start of Chapter 14: a real process is Gaussian iff every finite linear
combination of its values is Gaussian. -/
theorem isGaussianProcess_iff_linearCombination {T : Type*} {X : T → Ω → ℝ} :
    IsGaussianProcess X P ↔
      ∀ (n : ℕ) (t : Fin n → T) (c : Fin n → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i * X (t i) ω) P := by
  constructor
  · intro h n t c
    classical
    let L : (↥(Finset.univ.image t) → ℝ) →L[ℝ] ℝ :=
      ∑ i, c i • ContinuousLinearMap.proj
        ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have e : (fun ω ↦ ∑ i, c i * X (t i) ω) =
        fun ω ↦ L ((Finset.univ.image t).restrict (X · ω)) := by
      ext ω
      simp [L]
    rw [e]
    exact (h.hasGaussianLaw _).map_fun L
  · intro h
    have hX : ∀ t, AEMeasurable (X t) P := fun t ↦ by
      simpa using (h 1 (fun _ ↦ t) (fun _ ↦ 1)).aemeasurable
    refine ⟨fun I ↦ ⟨AEMeasurable.of_eval fun i ↦ hX i, ?_⟩⟩
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    obtain ⟨c, hc⟩ := exists_coeff L
    have hg := (h (Fintype.card I) (fun i ↦ ((Fintype.equivFin I).symm i : T))
      (fun i ↦ c ((Fintype.equivFin I).symm i))).map_eq_gaussianReal
    have e : (fun ω ↦ ∑ i, c ((Fintype.equivFin I).symm i) *
        X ((Fintype.equivFin I).symm i : T) ω) = L ∘ fun ω ↦ I.restrict (X · ω) := by
      ext ω
      rw [Function.comp_apply, hc]
      exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i ↦ c i * X i ω)
    have hr : AEMeasurable (fun ω ↦ I.restrict (X · ω)) P := .of_eval fun i ↦ hX i
    rw [e, ← AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hr] at hg
    exact ⟨_, _, hg⟩

/-- Check of `IsSphericallySymmetric`: the standard Gaussian law is spherically symmetric, and a
point mass is so only at the origin. -/
theorem isSphericallySymmetric_stdGaussian_and_dirac_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsSphericallySymmetric ∧
      ∀ x : E, (Measure.dirac x).IsSphericallySymmetric ↔ x = 0 := by
  refine ⟨fun f ↦ stdGaussian_map f, fun x ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := h (LinearIsometryEquiv.neg ℝ)
    rw [Measure.map_dirac' (LinearIsometryEquiv.neg ℝ).continuous.measurable,
      dirac_eq_dirac_iff] at h1
    have h2 : -x = x := by simpa using h1
    have h3 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.1 h2
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  · rintro rfl f
    rw [Measure.map_dirac' f.continuous.measurable, map_zero]

end Checks

/-! ### 14.1: covariance and independence -/

section Covariance

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Two Gaussian processes with the same mean and covariance functions have the same finite
dimensional laws. -/
private lemma map_restrict_eq_of_covariance_eq {T : Type*} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P')
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) (I : Finset T) :
    P.map (fun ω ↦ I.restrict (X · ω)) = P'.map (fun ω ↦ I.restrict (Y · ω)) := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  obtain ⟨c, hc⟩ := exists_coeff L
  have hXL (i : I) : MemLp (fun ω ↦ c i * X i ω) 2 P :=
    (hX.hasGaussianLaw_eval (i : T)).memLp_two.const_mul _
  have hYL (i : I) : MemLp (fun ω ↦ c i * Y i ω) 2 P' :=
    (hY.hasGaussianLaw_eval (i : T)).memLp_two.const_mul _
  have eX : L ∘ (fun ω ↦ I.restrict (X · ω)) = fun ω ↦ ∑ i : I, c i * X i ω :=
    funext fun ω ↦ hc _
  have eY : L ∘ (fun ω ↦ I.restrict (Y · ω)) = fun ω ↦ ∑ i : I, c i * Y i ω :=
    funext fun ω ↦ hc _
  rw [(hX.hasGaussianLaw I).charFunDual_map_eq, (hY.hasGaussianLaw I).charFunDual_map_eq, eX, eY,
    variance_fun_sum hXL, variance_fun_sum hYL,
    integral_finsetSum _ (fun i _ ↦ (hXL i).integrable one_le_two),
    integral_finsetSum _ (fun i _ ↦ (hYL i).integrable one_le_two)]
  simp_rw [integral_const_mul, covariance_const_mul_left, covariance_const_mul_right, hmean, hcov]

/-- [kallenberg2021], Lemma 14.1 (i): two Gaussian processes with the same mean and covariance
functions have the same law. -/
theorem identDistrib_of_covariance_eq {T : Type*} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P') (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P')
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' := by
  have hX' : AEMeasurable (fun ω t ↦ X t ω) P := (Measurable.of_eval hXm).aemeasurable
  have hY' : AEMeasurable (fun ω t ↦ Y t ω) P' := (Measurable.of_eval hYm).aemeasurable
  have h2 : IsProjectiveLimit (P'.map fun ω t ↦ Y t ω)
      (fun I : Finset T ↦ P.map (fun ω ↦ I.restrict (X · ω))) := fun I ↦
    (isProjectiveLimit_map hY' I).trans
      (map_restrict_eq_of_covariance_eq hX hY hmean hcov I).symm
  exact ⟨hX', hY', (isProjectiveLimit_map hX').unique h2⟩

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Lemma 14.1 (ii): jointly Gaussian processes are independent iff any two values
of two different processes are uncorrelated. -/
theorem iIndepFun_iff_covariance_eq_zero {κ : Type*} {T : κ → Type*} {X : (k : κ) → T k → Ω → ℝ}
    (hX : IsGaussianProcess (fun (p : (k : κ) × T k) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun k ω (t : T k) ↦ X k t ω) P ↔
      ∀ j k, j ≠ k → ∀ (s : T j) (t : T k), cov[X j s, X k t; P] = 0 :=
  ⟨fun h _ _ hjk s t ↦
    ((h.indepFun hjk).comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero
      (hX.hasGaussianLaw_eval ⟨_, s⟩).memLp_two (hX.hasGaussianLaw_eval ⟨_, t⟩).memLp_two,
    fun h ↦ hX.iIndepFun_of_covariance_eq_zero (fun k t ↦ hX.aemeasurable ⟨k, t⟩) h⟩

end Covariance

/-! ### 14.2: spherical symmetry -/

/-- A continuous `φ ≤ 1` on the line with `φ 0 = 1` and `φ s * φ t = φ √(s² + t²)` is of the form
`exp (-c t²)` with `c ≥ 0`. -/
private lemma exists_eq_exp_neg_mul_sq {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : φ 0 = 1)
    (hle : ∀ t, φ t ≤ 1) (hmul : ∀ s t, φ s * φ t = φ √(s ^ 2 + t ^ 2)) :
    ∃ c, 0 ≤ c ∧ ∀ t, φ t = Real.exp (-c * t ^ 2) := by
  have habs (t : ℝ) : φ t = φ √(t ^ 2) := by simpa [h0] using hmul t 0
  have hsq (t : ℝ) : φ t = φ (t / √2) ^ 2 := by
    rw [sq (φ _), hmul, div_pow, Real.sq_sqrt zero_le_two, add_halves, ← habs]
  have hpos (t : ℝ) : 0 < φ t := by
    refine lt_of_le_of_ne (by rw [hsq]; positivity) fun h ↦ ?_
    have hz (n : ℕ) : φ (t / √2 ^ n) = 0 := by
      induction n with
      | zero => simpa using h.symm
      | succ n ih =>
        rw [hsq] at ih
        rw [pow_succ, ← div_div]
        exact (pow_eq_zero_iff two_ne_zero).1 ih
    have hlim : Tendsto (fun n : ℕ ↦ φ (t / √2 ^ n)) atTop (𝓝 (φ 0)) :=
      (hφ.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_sqrt_two))
    simp only [hz, h0] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  let L : ℝ → ℝ := fun x ↦ Real.log (φ √x)
  have hadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : L (x + y) = L x + L y := by
    simp only [L]
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne', hmul, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hnat (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : L (n * x) = n * L x := by
    induction n with
    | zero => simp [L, h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) hx, ih]
      ring
  have hrat (q : ℚ) : L |(q : ℝ)| = |(q : ℝ)| * L 1 := by
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hq : (q.den : ℝ) * |(q : ℝ)| = q.num.natAbs := by
      have : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
      rw [Nat.cast_natAbs, Int.cast_abs, ← this, abs_mul, Nat.abs_cast, mul_comm]
    have h1 := hnat q.den |(q : ℝ)| (abs_nonneg _)
    have h2 := hnat q.num.natAbs 1 zero_le_one
    rw [mul_one, ← hq, h1] at h2
    exact mul_left_cancel₀ hd.ne' (by rw [h2]; ring)
  have hLc : Continuous fun x ↦ L |x| :=
    Continuous.log (hφ.comp (Real.continuous_sqrt.comp continuous_abs)) fun x ↦ (hpos _).ne'
  have hall : (fun x ↦ L |x|) = fun x ↦ |x| * L 1 :=
    Rat.denseRange_cast.equalizer hLc (continuous_abs.mul continuous_const) (funext hrat)
  refine ⟨-L 1, neg_nonneg.2 (Real.log_nonpos (hpos _).le (hle _)), fun t ↦ ?_⟩
  have ht := congrFun hall (t ^ 2)
  simp only [abs_of_nonneg (sq_nonneg t)] at ht
  rw [neg_neg, mul_comm, ← ht, Real.exp_log (hpos _), ← habs]

/-- The characteristic function of the image of a measure under a linear isometry. -/
private lemma charFun_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (f : E ≃ₗᵢ[ℝ] E) (t : E) :
    charFun (μ.map f) t = charFun μ (f.symm t) := by
  rw [charFun_apply, charFun_apply, integral_map f.continuous.aemeasurable (by fun_prop)]
  simp_rw [LinearIsometryEquiv.inner_map_eq_flip]

/-- The characteristic function of a spherically symmetric measure only depends on the norm. -/
private lemma charFun_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    (hμ : μ.IsSphericallySymmetric) {s t : E} (hst : ‖s‖ = ‖t‖) : charFun μ s = charFun μ t := by
  have h := charFun_map_linearIsometryEquiv μ (Submodule.reflection (ℝ ∙ (s - t))ᗮ) t
  rw [hμ, (LinearIsometryEquiv.symm_apply_eq _).2 (Submodule.reflection_sub hst).symm] at h
  exact h.symm

/-- [kallenberg2021], Proposition 14.2 (Maxwell): the joint law of `d ≥ 2` independent random
variables is spherically symmetric iff they are centered Gaussian with a common variance. -/
theorem isSphericallySymmetric_iff_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) {ξ : Fin d → Ω → ℝ}
    (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P) :
    (P.map fun ω ↦ WithLp.toLp 2 fun k ↦ ξ k ω :
        Measure (EuclideanSpace ℝ (Fin d))).IsSphericallySymmetric ↔
      ∃ v : ℝ≥0, ∀ k, HasLaw (ξ k) (gaussianReal 0 v) P := by
  have hfac (t : EuclideanSpace ℝ (Fin d)) :
      charFun (P.map fun ω ↦ (WithLp.toLp 2 fun k ↦ ξ k ω : EuclideanSpace ℝ (Fin d))) t =
        ∏ k, charFun (P.map (ξ k)) (t k) :=
    (iIndepFun_iff_charFun_pi hξ).1 hind t
  have : IsProbabilityMeasure (P.map fun ω ↦
      (WithLp.toLp 2 fun k ↦ ξ k ω : EuclideanSpace ℝ (Fin d))) := inferInstance
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := P.map fun ω ↦ WithLp.toLp 2 fun k ↦ ξ k ω
  constructor
  · intro h
    let i₀ : Fin d := ⟨0, by lia⟩
    let i₁ : Fin d := ⟨1, by lia⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
    let φ : ℝ → ℝ := fun r ↦ (charFun μ (EuclideanSpace.single i₀ r)).re
    have hφ (r : ℝ) : (φ r : ℂ) = charFun μ (EuclideanSpace.single i₀ r) := by
      rw [← Complex.conj_eq_iff_re, ← charFun_neg]
      exact charFun_eq_of_norm_eq h (norm_neg _)
    have hnorm (t : EuclideanSpace ℝ (Fin d)) : charFun μ t = φ ‖t‖ := by
      rw [hφ]
      exact charFun_eq_of_norm_eq h (by simp)
    have habs (r : ℝ) : φ |r| = φ r := by
      have := hnorm (EuclideanSpace.single i₀ r)
      rw [← hφ, PiLp.norm_single, Real.norm_eq_abs] at this
      exact_mod_cast this.symm
    have hmarg (k : Fin d) (r : ℝ) : charFun (P.map (ξ k)) r = φ r := by
      have h1 := hfac (EuclideanSpace.single k r)
      rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp), hnorm,
        PiLp.norm_single, Real.norm_eq_abs, habs] at h1
      simpa using h1.symm
    have hmul (s t : ℝ) : φ s * φ t = φ √(s ^ 2 + t ^ 2) := by
      have hn : ‖(EuclideanSpace.single i₀ s + EuclideanSpace.single i₁ t :
          EuclideanSpace ℝ (Fin d))‖ = √(s ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real]
        simp [EuclideanSpace.inner_single_left, hi]
      have h1 := hfac (EuclideanSpace.single i₀ s + EuclideanSpace.single i₁ t)
      rw [Finset.prod_eq_mul i₀ i₁ hi (fun j _ hj ↦ by simp [hj.1, hj.2]) (by simp) (by simp),
        hnorm, hn, hmarg, hmarg] at h1
      simp only [PiLp.add_apply, PiLp.single_apply, hi, hi.symm, ite_true, ite_false, add_zero,
        zero_add] at h1
      exact_mod_cast h1.symm
    have hcont : Continuous φ := by
      have : φ = fun r ↦ (charFun (P.map (ξ i₀)) r).re := by
        ext r
        rw [hmarg, Complex.ofReal_re]
      rw [this]
      exact Complex.continuous_re.comp continuous_charFun
    have h0 : φ 0 = 1 := by
      have := hmarg i₀ 0
      rw [charFun_zero, probReal_univ] at this
      exact_mod_cast this.symm
    have hle (t : ℝ) : φ t ≤ 1 := (Complex.re_le_norm _).trans (norm_charFun_le_one _)
    obtain ⟨c, hc, hexp⟩ := exists_eq_exp_neg_mul_sq hcont h0 hle hmul
    refine ⟨(2 * c).toNNReal, fun k ↦ ⟨hξ k, Measure.ext_of_charFun (funext fun r ↦ ?_)⟩⟩
    rw [hmarg, hexp, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity), Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · rintro ⟨v, hv⟩ f
    have hE (t : EuclideanSpace ℝ (Fin d)) :
        charFun μ t = Complex.exp ((-(v * ‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by
      rw [hfac, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_neg_distrib, Complex.ofReal_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [(hv k).map_eq, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_map_linearIsometryEquiv, hE, hE, LinearIsometryEquiv.norm_map]

end Kallenberg.Internal.Brownian
