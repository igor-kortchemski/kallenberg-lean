/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration

/-! # Large deviations helpers: exponential moments and Chernoff's bound

* `cumulantFunctional_eq_log_integral_exp`: the cumulant functional of a bounded measurable
  function, as the logarithm of a real integral.
* `lintegral_exp_sum_eq_pow`: the exponential moment of a sum of functions of independent variables
  with the same law.
* `measure_le_sum_le_pow`, `measure_le_sum_le_exp`: Chernoff's bound for such a sum.
* `one_le_lintegral_exp_mul_sub`, `lintegral_exp_neg_mul_eq_top`: exponential moments with a
  nonpositive factor, for a variable whose mean is finite or `-∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-! ### Bounded functions -/

section Bounded

variable {S : Type*} [MeasurableSpace S]

/-- The exponential of a bounded measurable function is integrable for a finite measure. -/
theorem integrable_exp_of_abs_le {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ s, |f s| ≤ C) :
    Integrable (fun s ↦ Real.exp (f s)) μ := by
  refine Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC s))

/-- For a bounded measurable function `f` and a probability measure `μ`, the cumulant functional
`log μ(exp f)`, which is defined with a Lebesgue integral, is the logarithm of the real integral of
`exp f`. -/
theorem cumulantFunctional_eq_log_integral_exp (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ} (hf : Measurable f)
    (hC : ∃ C, ∀ s, |f s| ≤ C) : cumulantFunctional μ f = ((Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) := by
  obtain ⟨C, hC⟩ := hC
  have hint : Integrable (fun s ↦ Real.exp (f s)) μ := integrable_exp_of_abs_le hf hC
  rw [cumulantFunctional, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hint)]

end Bounded

/-! ### Independent variables with the same law -/

section Independent

variable {Ω S : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure S} {ξ : ℕ → Ω → S}

/-- For independent variables with law `μ`, the exponential moment of the sum of the first `N`
values of a measurable function `f` is the `N`-th power of the exponential moment of `f` under `μ`.
-/
theorem lintegral_exp_sum_eq_pow (hξ : iIndepFun ξ P) (hμ : ∀ k, HasLaw (ξ k) μ P) {f : S → ℝ} (hf : Measurable f) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, f (ξ k ω))) ∂P =
      (∫⁻ s, ENNReal.ofReal (Real.exp (f s)) ∂μ) ^ N := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let g : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (f s))
  have hg : Measurable g := hf.exp.ennreal_ofReal
  have hX (k : ℕ) : AEMeasurable (fun ω ↦ g (ξ k ω)) P := hg.comp_aemeasurable (hμ k).aemeasurable
  have hind : iIndepFun (fun k ω ↦ g (ξ k ω)) P := hξ.comp (fun _ ↦ g) fun _ ↦ hg
  have hprod (s : Finset ℕ) : ∫⁻ ω, ∏ k ∈ s, g (ξ k ω) ∂P = ∏ k ∈ s, ∫⁻ ω, g (ξ k ω) ∂P := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h : (fun ω ↦ g (ξ j ω)) ⟂ᵢ[P] fun ω ↦ ∏ k ∈ s, g (ξ k ω) := by
        simpa only [Finset.prod_fn] using (hind.indepFun_finsetProd_of_notMem₀ hX hj).symm
      simp only [Finset.prod_insert hj]
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hX j) (s.aemeasurable_fun_prod fun k _ ↦ hX k) h, ih]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, f (ξ k ω))) ∂P = ∫⁻ ω, ∏ k ∈ Finset.range N, g (ξ k ω) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.exp_sum]
        exact ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le
    _ = (∫⁻ s, ENNReal.ofReal (Real.exp (f s)) ∂μ) ^ N := by
        rw [hprod, Finset.prod_congr rfl fun k _ ↦ (hμ k).lintegral_comp hg.aemeasurable, Finset.prod_const, Finset.card_range]

/-- Chernoff's bound: for independent variables with law `μ`, the probability that the sum of the
first `N` values of a measurable function `f` is at least `N x` is at most the `N`-th power of
`∫ exp (f - x) dμ`. -/
theorem measure_le_sum_le_pow (hξ : iIndepFun ξ P) (hμ : ∀ k, HasLaw (ξ k) μ P) {f : S → ℝ} (hf : Measurable f) (x : ℝ) (N : ℕ) :
    P {ω | N * x ≤ ∑ k ∈ Finset.range N, f (ξ k ω)} ≤ (∫⁻ s, ENNReal.ofReal (Real.exp (f s - x)) ∂μ) ^ N := by
  have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (f (ξ k ω) - x)))) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hf.sub_const x).comp_aemeasurable (hμ k).aemeasurable).exp.ennreal_ofReal
  calc P {ω | N * x ≤ ∑ k ∈ Finset.range N, f (ξ k ω)}
      ≤ P {ω | 1 ≤ ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (f (ξ k ω) - x)))} := by
        refine measure_mono fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq, ENNReal.one_le_ofReal, Real.one_le_exp_iff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, sub_nonneg]
        exact hω
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (f (ξ k ω) - x))) ∂P := by
        simpa only [one_mul] using mul_meas_ge_le_lintegral₀ hmeas 1
    _ = (∫⁻ s, ENNReal.ofReal (Real.exp (f s - x)) ∂μ) ^ N := lintegral_exp_sum_eq_pow hξ hμ (hf.sub_const x) N

/-- Chernoff's bound with a real bound `L` of the cumulant functional: for independent variables
with law `μ`, if `log μ(exp f) ≤ L`, then the probability that the sum of the first `N` values of
`f` is at least `N x` is at most `exp (N (L - x))`. -/
theorem measure_le_sum_le_exp (hξ : iIndepFun ξ P) (hμ : ∀ k, HasLaw (ξ k) μ P) {f : S → ℝ} (hf : Measurable f) {L : ℝ}
    (hL : cumulantFunctional μ f ≤ (L : EReal)) (x : ℝ) (N : ℕ) :
    P {ω | N * x ≤ ∑ k ∈ Finset.range N, f (ξ k ω)} ≤ ENNReal.ofReal (Real.exp (N * (L - x))) := by
  have h1 : ∫⁻ s, ENNReal.ofReal (Real.exp (f s)) ∂μ ≤ ENNReal.ofReal (Real.exp L) := by
    rwa [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos L), Real.log_exp]
  have h2 : ∫⁻ s, ENNReal.ofReal (Real.exp (f s - x)) ∂μ ≤ ENNReal.ofReal (Real.exp (L - x)) := by
    simp only [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const _ hf.exp.ennreal_ofReal]
    gcongr
  refine (measure_le_sum_le_pow hξ hμ hf x N).trans ((pow_le_pow_left' h2 N).trans_eq ?_)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

end Independent

/-! ### Real variables -/

section Real

/-- For a measure on `ℝ`, the cumulant function at `u` is `log ∫ exp (u t) dμ(t)`. -/
theorem cumulantFunction_eq_log_lintegral_exp_mul (μ : Measure ℝ) (u : ℝ) :
    cumulantFunction μ u = ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * t)) ∂μ) := by
  have h : ∀ x : ℝ, ⟪u, x⟫ = u * x := fun x ↦ by simp [mul_comm]
  simp only [cumulantFunction, cumulantFunctional, h]

/-- For a measure on `ℝ`, `∫ exp (u (t - x)) dμ(t) = exp (-u x) ∫ exp (u t) dμ(t)`. -/
theorem lintegral_exp_mul_sub (μ : Measure ℝ) (u x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ =
      ENNReal.ofReal (Real.exp (-(u * x))) * ∫⁻ t, ENNReal.ofReal (Real.exp (u * t)) ∂μ := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun t ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If the variable `ξ` is integrable with mean at most `x`, then `E exp (u (ξ - x)) ≥ 1` for every
`u ≤ 0`, by Jensen's inequality. -/
theorem one_le_lintegral_exp_mul_sub [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Integrable ξ P) {x : ℝ} (hmean : ∫ ω, ξ ω ∂P ≤ x) {u : ℝ}
    (hu : u ≤ 0) : 1 ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂(P.map ξ) := by
  rw [lintegral_map' (by fun_prop) hξ.aemeasurable]
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (Real.exp (u * (ξ ω - x))) ∂P = ⊤
  · rw [htop]
    exact le_top
  have hint : Integrable (fun ω ↦ u * (ξ ω - x)) P := (hξ.sub (integrable_const x)).const_mul u
  have hexp : Integrable (fun ω ↦ Real.exp (u * (ξ ω - x))) P :=
    (lintegral_ofReal_ne_top_iff_integrable (Real.continuous_exp.comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).1 htop
  have hjensen : Real.exp (∫ ω, u * (ξ ω - x) ∂P) ≤ ∫ ω, Real.exp (u * (ξ ω - x)) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp) hint hexp
  have hnonneg : 0 ≤ ∫ ω, u * (ξ ω - x) ∂P := by
    rw [integral_const_mul, integral_sub hξ (integrable_const x), integral_const, probReal_univ, one_smul]
    exact mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.2 hmean)
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), ENNReal.one_le_ofReal]
  exact (Real.one_le_exp hnonneg).trans hjensen

/-- If the negative part of the variable `ξ` has an infinite mean, then `E exp (-a ξ) = ∞` for every
`a > 0`. -/
theorem lintegral_exp_neg_mul_eq_top {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hneg : ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P = ⊤) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-a * t)) ∂(P.map ξ) = ⊤ := by
  have hlin : ENNReal.ofReal a * ∫⁻ t, ENNReal.ofReal (-t) ∂(P.map ξ) ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-a * t)) ∂(P.map ξ) := by
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (-t))]
    refine lintegral_mono fun t ↦ ?_
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-a * t)])
  rw [lintegral_map' (by fun_prop) hξ, hneg, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne'] at hlin
  exact top_le_iff.1 hlin

end Real

end Kallenberg.Internal.LargeDeviations
