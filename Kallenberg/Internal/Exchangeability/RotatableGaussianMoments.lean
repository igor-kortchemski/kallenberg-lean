/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-! # Moments of standard Gaussian families

Integrability, moments and variances of the coordinates of a standard Gaussian family and of their
products, and the stability of standard Gaussian families under the restriction to a set of indices.
Used for the Gaussian representations of rotatable arrays ([kallenberg2021], Chapter 28). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A coordinate of a standard Gaussian family is integrable in every finite `Lᵖ`. -/
lemma memLp_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (ξ t) p P :=
  (hξ.hasLaw t).memLp (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp)

/-- A coordinate of a standard Gaussian family is square-integrable. -/
lemma memLp_two_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    MemLp (ξ t) 2 P :=
  memLp_of_isStandardGaussianFamily hξ t (by norm_num)

/-- A coordinate of a standard Gaussian family is integrable. -/
lemma integrable_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    Integrable (ξ t) P := by
  have : IsProbabilityMeasure P := (hξ.hasLaw t).isProbabilityMeasure
  exact (memLp_two_of_isStandardGaussianFamily hξ t).integrable one_le_two

/-- A coordinate of a standard Gaussian family has mean zero. -/
lemma integral_eq_zero_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    ∫ ω, ξ t ω ∂P = 0 := by
  rw [(hξ.hasLaw t).integral_eq, integral_id_gaussianReal]

/-- A coordinate of a standard Gaussian family has second moment one. -/
lemma integral_sq_eq_one_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    ∫ ω, ξ t ω ^ 2 ∂P = 1 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw t).isProbabilityMeasure
  have hmem : MemLp (ξ t) 2 P := memLp_two_of_isStandardGaussianFamily hξ t
  have hvar : variance (ξ t) P = 1 := by
    rw [(hξ.hasLaw t).variance_eq, variance_id_gaussianReal]
    norm_num
  have hmean := integral_eq_zero_of_isStandardGaussianFamily hξ t
  have hsub := variance_eq_sub (μ := P) hmem
  rw [hvar, hmean] at hsub
  norm_num at hsub
  linarith

/-- A coordinate of a standard Gaussian family has variance one. -/
lemma variance_coord_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    variance (ξ t) P = 1 := by
  rw [(hξ.hasLaw t).variance_eq, variance_id_gaussianReal]
  norm_num

/-- A coordinate of a standard Gaussian family is in `L⁴`. -/
lemma memLp_four_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    MemLp (ξ t) 4 P :=
  memLp_of_isStandardGaussianFamily hξ t (by norm_num)

private lemma ennreal_four_div_two : (4 : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) = 2 := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show ((2 : ℕ) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_div]
  · norm_num
  · norm_num

private lemma ennreal_four_div_four : (4 : ℝ≥0∞) / ((4 : ℕ) : ℝ≥0∞) = 1 := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show ((4 : ℕ) : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_div]
  · norm_num
  · norm_num

private lemma memLp_pow_of_memLp {X : Ω → ℝ} {p : ℝ≥0∞} (hX : MemLp X p P) (k : ℕ) :
    MemLp (fun ω => X ω ^ k) (p / k) P := by
  have h1 := hX.norm_rpow_div (k : ℝ≥0∞)
  simp only [ENNReal.toReal_natCast] at h1
  refine h1.congr_norm (hX.aestronglyMeasurable.pow k) (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

private lemma memLp_sq_of_memLp_four {X : Ω → ℝ} (hX : MemLp X 4 P) :
    MemLp (fun ω => X ω ^ 2) 2 P := by
  have h := memLp_pow_of_memLp hX 2
  rwa [ennreal_four_div_two] at h

/-- The square of a standard Gaussian variable is in `L²`. -/
lemma memLp_sq_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    MemLp (fun ω => ξ t ω ^ 2) 2 P :=
  memLp_sq_of_memLp_four (memLp_four_of_isStandardGaussianFamily hξ t)

/-- The square of a standard Gaussian variable is integrable. -/
lemma integrable_sq_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    Integrable (fun ω => ξ t ω ^ 2) P := by
  have : IsProbabilityMeasure P := (hξ.hasLaw t).isProbabilityMeasure
  exact (memLp_sq_of_isStandardGaussianFamily hξ t).integrable one_le_two

/-- The fourth moment of a standard Gaussian variable is finite. -/
lemma integrable_pow_four_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    Integrable (fun ω => ξ t ω ^ 4) P := by
  have h4 : MemLp (fun ω => ξ t ω ^ 4) 1 P := by
    have h := memLp_pow_of_memLp (memLp_four_of_isStandardGaussianFamily hξ t) 4
    rwa [ennreal_four_div_four] at h
  exact memLp_one_iff_integrable.mp h4

/-- A product of two independent centered integrable variables has integral zero. -/
lemma integral_mul_eq_zero_of_indepFun_of_integral_eq_zero {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hXm : AEStronglyMeasurable X P) (hYm : AEStronglyMeasurable Y P)
    (hX : ∫ ω, X ω ∂P = 0) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [hXY.integral_fun_mul_eq_mul_integral hXm hYm, hX, zero_mul]

/-- A product of two independent square-integrable centered real variables has variance
equal to the product of their variances. -/
lemma variance_mul_eq_mul_of_indepFun {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    variance (fun ω => X ω * Y ω) P = variance X P * variance Y P := by
  have hX2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := hY.integrable_sq
  have hsq : (fun ω => X ω ^ 2) ⟂ᵢ[P] (fun ω => Y ω ^ 2) :=
    hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hprod : ∫ ω, (X ω * Y ω) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) := by
    have h := hsq.integral_fun_mul_eq_mul_integral hX2.aestronglyMeasurable hY2.aestronglyMeasurable
    calc ∫ ω, (X ω * Y ω) ^ 2 ∂P
        = ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) := h
  have hX0' : ∫ ω, X ω * Y ω ∂P = 0 := by
    rw [hXY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable,
      hX0, zero_mul]
  have hvar1 : variance (fun ω => X ω * Y ω) P = ∫ ω, (X ω * Y ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero (hX.aemeasurable.mul hY.aemeasurable) hX0'
  have hvar2 : variance X P = ∫ ω, X ω ^ 2 ∂P :=
    variance_of_integral_eq_zero hX.aemeasurable hX0
  have hvar3 : variance Y P = ∫ ω, Y ω ^ 2 ∂P :=
    variance_of_integral_eq_zero hY.aemeasurable hY0
  rw [hvar1, hvar2, hvar3, hprod]

/-- The product of two independent standard Gaussian variables is in `L²`. -/
lemma memLp_mul_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) {s t : ι} (hst : s ≠ t) :
    MemLp (fun ω => ξ s ω * ξ t ω) 2 P := by
  have : IsProbabilityMeasure P := (hξ.hasLaw s).isProbabilityMeasure
  have h_ind : ξ s ⟂ᵢ[P] ξ t := hξ.iIndepFun.indepFun hst
  have hsq_ind : (fun ω => ξ s ω ^ 2) ⟂ᵢ[P] (fun ω => ξ t ω ^ 2) :=
    h_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have h_int : Integrable (fun ω => ξ s ω ^ 2 * ξ t ω ^ 2) P :=
    hsq_ind.integrable_mul (integrable_sq_of_isStandardGaussianFamily hξ s)
      (integrable_sq_of_isStandardGaussianFamily hξ t)
  have h_sq : Integrable (fun ω => (ξ s ω * ξ t ω) ^ 2) P := by
    refine h_int.congr (Eventually.of_forall fun ω => by ring)
  exact (memLp_two_iff_integrable_sq
    ((hξ.measurable s).mul (hξ.measurable t)).aestronglyMeasurable).2 h_sq

/-- The product of two independent standard Gaussian variables has variance one. -/
lemma variance_mul_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) {s t : ι} (hst : s ≠ t) :
    variance (fun ω => ξ s ω * ξ t ω) P = 1 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw s).isProbabilityMeasure
  have h_ind : ξ s ⟂ᵢ[P] ξ t := hξ.iIndepFun.indepFun hst
  have hmem := memLp_two_of_isStandardGaussianFamily hξ
  have hX0 := integral_eq_zero_of_isStandardGaussianFamily hξ s
  have hY0 := integral_eq_zero_of_isStandardGaussianFamily hξ t
  have h := variance_mul_eq_mul_of_indepFun h_ind (hmem s) (hmem t) hX0 hY0
  simpa [variance_coord_of_isStandardGaussianFamily hξ] using h

private lemma iteratedDeriv_three_and_four_exp_quad (v : ℝ) :
    iteratedDeriv 3 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 0 ∧
      iteratedDeriv 4 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  have hf : ∀ t : ℝ, HasDerivAt f (v * t * f t) t := by
    intro t
    have hpoly : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun t : ℝ => v * t ^ 2) (v * (2 * t)) t := h1.const_mul v
      have h3 : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * (2 * t) / 2) t := h2.div_const 2
      convert h3 using 1
      ring
    have he := (Real.hasDerivAt_exp (v * t ^ 2 / 2)).comp t hpoly
    simpa [f, Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v * t * f t) ((v + v ^ 2 * t ^ 2) * f t) t := by
    intro t
    have ht := hf t
    have h : HasDerivAt (fun t : ℝ => v * t) v t := by
      simpa using (hasDerivAt_id t).const_mul v
    have hm := h.mul ht
    convert hm using 1
    ring
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v + v ^ 2 * t ^ 2) * f t)
      ((3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t) t := by
    intro t
    have ht := hf t
    have hpoly : HasDerivAt (fun t : ℝ => v + v ^ 2 * t ^ 2) (v ^ 2 * (2 * t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun t : ℝ => v ^ 2 * t ^ 2) (v ^ 2 * (2 * t)) t := h1.const_mul (v^2)
      exact h2.const_add v
    have hm := hpoly.mul ht
    convert hm using 1
    ring
  have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t)
      ((3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * f t) t := by
    intro t
    have ht := hf t
    have hpoly : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
        (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t := by
      have h1 : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t) (3 * v ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (3 * v ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have h3 : HasDerivAt (fun t : ℝ => v ^ 3 * t ^ 3) (v ^ 3 * (3 * t ^ 2)) t := h2.const_mul (v^3)
      have h4 : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
          (3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) t := h1.add h3
      convert h4 using 1
      ring
    have hm := hpoly.mul ht
    convert hm using 1
    ring
  have heq1 : deriv f = fun t => v * t * f t := funext fun t => (hf t).deriv
  have heq2 : deriv (fun t => v * t * f t) = fun t => (v + v ^ 2 * t ^ 2) * f t :=
    funext fun t => (h2 t).deriv
  have heq3 : deriv (fun t => (v + v ^ 2 * t ^ 2) * f t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t :=
    funext fun t => (h3 t).deriv
  have heq4 : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t) =
      fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * f t :=
    funext fun t => (h4 t).deriv
  constructor
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    simp only [iteratedDeriv_zero]
    rw [heq1, heq2, heq3]
    simp [f]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    simp only [iteratedDeriv_zero]
    rw [heq1, heq2, heq3, heq4]
    simp [f]

/-- The fourth moment of a centered Gaussian law of variance `v` is `3 v²`. -/
lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  rw [mgf_id_gaussianReal] at h
  have hval : iteratedDeriv 4 (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) 0 =
      3 * (v : ℝ) ^ 2 := by
    simpa using (iteratedDeriv_three_and_four_exp_quad (v : ℝ)).2
  rw [hval] at h
  simpa using h.symm

/-- The square of a standard Gaussian variable, minus one, has variance 2. -/
lemma variance_sq_sub_one_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    variance (fun ω => ξ t ω ^ 2 - 1) P = 2 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw t).isProbabilityMeasure
  have hmem2 : MemLp (fun ω => ξ t ω ^ 2) 2 P := memLp_sq_of_isStandardGaussianFamily hξ t
  have hmem : MemLp (fun ω => ξ t ω ^ 2 - 1) 2 P := hmem2.sub (memLp_const 1)
  have hmean_sq : ∫ ω, ξ t ω ^ 2 ∂P = 1 := integral_sq_eq_one_of_isStandardGaussianFamily hξ t
  have hmean : ∫ ω, (ξ t ω ^ 2 - 1) ∂P = 0 := by
    rw [integral_sub (integrable_sq_of_isStandardGaussianFamily hξ t) (integrable_const 1)]
    simp [hmean_sq]
  have hfour : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using integral_pow_four_gaussianReal 1
  have hcomp := (hξ.hasLaw t).integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  have hξ4 : ∫ ω, ξ t ω ^ 4 ∂P = 3 := by
    rw [← show ∫ ω, (fun x : ℝ => x ^ 4) (ξ t ω) ∂P = ∫ ω, ξ t ω ^ 4 ∂P from rfl]
    exact hcomp.trans hfour
  have hvar := variance_of_integral_eq_zero (μ := P) hmem.aemeasurable hmean
  rw [hvar]
  have h4 := integrable_pow_four_of_isStandardGaussianFamily hξ t
  have h2 := integrable_sq_of_isStandardGaussianFamily hξ t
  have hlin : Integrable (fun ω => 2 * ξ t ω ^ 2) P := h2.const_mul 2
  calc ∫ ω, (ξ t ω ^ 2 - 1) ^ 2 ∂P
      = ∫ ω, ((ξ t ω ^ 4 - 2 * ξ t ω ^ 2) + 1) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    _ = ∫ ω, (ξ t ω ^ 4 - 2 * ξ t ω ^ 2) ∂P + ∫ ω, (1 : ℝ) ∂P := by
          exact integral_add (h4.sub hlin) (integrable_const 1)
    _ = (∫ ω, ξ t ω ^ 4 ∂P - ∫ ω, 2 * ξ t ω ^ 2 ∂P) + ∫ ω, (1 : ℝ) ∂P := by
          rw [integral_sub h4 hlin]
    _ = (∫ ω, ξ t ω ^ 4 ∂P - 2 * ∫ ω, ξ t ω ^ 2 ∂P) + ∫ ω, (1 : ℝ) ∂P := by
          rw [integral_const_mul]
    _ = 2 := by
          simp [hξ4, hmean_sq]
          norm_num

/-- The product of two coordinates of a standard Gaussian family is square-integrable. -/
lemma memLp_mul_coord_of_isStandardGaussianFamily {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P) (h h' i j : ℕ) :
    MemLp (fun ω => ξ h i ω * ξ h' j ω) 2 P := by
  by_cases hh : h = h' ∧ i = j
  · obtain ⟨rfl, rfl⟩ := hh
    have hm := memLp_sq_of_isStandardGaussianFamily hξ (h, i)
    simpa [sq] using hm
  · have hdist : (h, i) ≠ (h', j) := by
      intro heq
      exact hh ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simpa using memLp_mul_of_isStandardGaussianFamily hξ (s := (h, i)) (t := (h', j)) hdist

/-- The integral of a product of two coordinates in the same row is `1` on the diagonal and
`0` off the diagonal. -/
lemma integral_mul_coord_eq_ite {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P) (h i j : ℕ) :
    ∫ ω, ξ h i ω * ξ h j ω ∂P = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have h := integral_sq_eq_one_of_isStandardGaussianFamily hξ (h, i)
    simpa [sq] using h
  · have hind : ξ h i ⟂ᵢ[P] ξ h j :=
      hξ.iIndepFun.indepFun (i := (h, i)) (j := (h, j)) (by simp [hij])
    have hif : (if i = j then (1 : ℝ) else 0) = 0 := by simp [hij]
    rw [hif]
    exact integral_mul_eq_zero_of_indepFun_of_integral_eq_zero hind
      (hξ.measurable (h, i)).aestronglyMeasurable
      (hξ.measurable (h, j)).aestronglyMeasurable
      (integral_eq_zero_of_isStandardGaussianFamily hξ (h, i))

/-- The centered square of a standard Gaussian variable has integral `2`. -/
lemma integral_sq_sub_one_sq_of_isStandardGaussianFamily {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (t : ι) :
    ∫ ω, (ξ t ω ^ 2 - 1) ^ 2 ∂P = 2 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw t).isProbabilityMeasure
  have hmem : MemLp (fun ω => ξ t ω ^ 2 - 1) 2 P :=
    (memLp_sq_of_isStandardGaussianFamily hξ t).sub (memLp_const 1)
  have hsq_int := integrable_sq_of_isStandardGaussianFamily hξ t
  have hmean : ∫ ω, (ξ t ω ^ 2 - 1) ∂P = 0 := by
    rw [integral_sub hsq_int (integrable_const 1),
      integral_sq_eq_one_of_isStandardGaussianFamily hξ t]
    simp
  rw [← variance_of_integral_eq_zero (μ := P) hmem.aemeasurable hmean]
  exact variance_sq_sub_one_of_isStandardGaussianFamily hξ t

/-- The square of `ξ_{hi} ξ_{hj} - δ_{ij}` has integral at most `2`. -/
lemma integral_mul_coord_sub_ite_sq_le_two {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P) (h i j : ℕ) :
    ∫ ω, (ξ h i ω * ξ h j ω - if i = j then 1 else 0) ^ 2 ∂P ≤ 2 := by
  by_cases hij : i = j
  · subst hij
    have hif : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hif]
    have hval := integral_sq_sub_one_sq_of_isStandardGaussianFamily hξ (h, i)
    have hsq : ∫ ω, (ξ h i ω * ξ h i ω - 1) ^ 2 ∂P =
        ∫ ω, (ξ h i ω ^ 2 - 1) ^ 2 ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      ring
    rw [hsq, hval]
  · have hind : ξ h i ⟂ᵢ[P] ξ h j :=
      hξ.iIndepFun.indepFun (i := (h, i)) (j := (h, j)) (by simp [hij])
    have hsq : (fun ω => ξ h i ω ^ 2) ⟂ᵢ[P] (fun ω => ξ h j ω ^ 2) :=
      hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h_int : ∫ ω, (ξ h i ω * ξ h j ω - if i = j then 1 else 0) ^ 2 ∂P =
        (∫ ω, ξ h i ω ^ 2 ∂P) * (∫ ω, ξ h j ω ^ 2 ∂P) := by
      have hif : (if i = j then (1 : ℝ) else 0) = 0 := by simp [hij]
      have hmain := hsq.integral_fun_mul_eq_mul_integral
        (integrable_sq_of_isStandardGaussianFamily hξ (h, i)).aestronglyMeasurable
        (integrable_sq_of_isStandardGaussianFamily hξ (h, j)).aestronglyMeasurable
      calc ∫ ω, (ξ h i ω * ξ h j ω - if i = j then 1 else 0) ^ 2 ∂P
          = ∫ ω, ξ h i ω ^ 2 * ξ h j ω ^ 2 ∂P := by
              refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
              rw [hif]
              ring
        _ = _ := hmain
    rw [h_int, integral_sq_eq_one_of_isStandardGaussianFamily hξ (h, i),
      integral_sq_eq_one_of_isStandardGaussianFamily hξ (h, j)]
    norm_num

/-- If the `lintegral` of `ofReal (X²)` is finite, then `X` is in `L²`. -/
lemma memLp_two_of_lintegral_ofReal_sq_lt_top {X : Ω → ℝ} (hXm : Measurable X)
    (hfin : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P < ∞) : MemLp X 2 P := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    hXm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have h_eq : (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [h_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

/-- Pushing a standard Gaussian family forward to the function space of its coordinates gives
the standard Gaussian family of coordinates under the image measure. -/
lemma isStandardGaussianFamily_map_pi {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) :
    IsStandardGaussianFamily (fun i (u : ι → ℝ) => u i)
      (P.map (fun ω i => ξ i ω)) := by
  let π : Ω → (ι → ℝ) := fun ω i => ξ i ω
  have hπ : Measurable π := measurable_pi_iff.mpr hξ.measurable
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_⟩
  · intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) hπ]
    simpa [Function.comp_def, π] using (hξ.hasLaw i).map_eq
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hG_meas : MeasurableSet (⋂ i ∈ S, (fun u : ι → ℝ => u i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi =>
        (hsets i hi).preimage (measurable_pi_apply i)
    rw [Measure.map_apply hπ hG_meas]
    have hpre : π ⁻¹' (⋂ i ∈ S, (fun u : ι → ℝ => u i) ⁻¹' sets i)
        = ⋂ i ∈ S, ξ i ⁻¹' sets i := by
      ext ω
      simp [π, Set.mem_iInter]
    rw [hpre, hξ.iIndepFun.measure_inter_preimage_eq_mul S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hset_i : MeasurableSet ((fun u : ι → ℝ => u i) ⁻¹' sets i) :=
      (hsets i hi).preimage (measurable_pi_apply i)
    rw [Measure.map_apply hπ hset_i]
    rfl

/-- A standard Gaussian family restricted along an injective map of indices is standard. -/
lemma isStandardGaussianFamily_of_injective {ι ι' : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) {f : ι' → ι} (hf : Function.Injective f) :
    IsStandardGaussianFamily (fun t => ξ (f t)) P where
  measurable t := hξ.measurable (f t)
  hasLaw t := hξ.hasLaw (f t)
  iIndepFun := hξ.iIndepFun.precomp hf

end Kallenberg.Internal.Exchangeability
