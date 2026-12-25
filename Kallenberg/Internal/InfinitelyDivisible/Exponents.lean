/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.Definitions
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Auxiliary results: shared interface

The characteristic exponents of the formulas of [kallenberg2021], Corollary 7.6, as functions of the
triple or pair, and the first properties of compound Poisson laws. The other auxiliary modules of
this part use them. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace Nat

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- The Lévy–Khinchin exponent of a characteristic triple, the exponent in [kallenberg2021],
Corollary 7.6(i). -/
noncomputable def levyExponent (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ⟪u, T.drift⟫ * I - (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
    ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
      {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂T.levy

/-- The Laplace exponent of a characteristic pair on the orthant, the exponent in [kallenberg2021],
Corollary 7.6(ii), without its sign. -/
noncomputable def orthantExponent (T : OrthantPair d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, T.drift⟫ + ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy

section CompoundPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] in
/-- Convolution powers of a finite measure are finite, with total mass the power of the mass. -/
theorem convPower_univ (ν : Measure E) [IsFiniteMeasure ν] (n : ℕ) :
    ν.convPower n Set.univ = ν Set.univ ^ n := by
  have key : ∀ n : ℕ, IsFiniteMeasure (ν.convPower n) ∧
      ν.convPower n Set.univ = ν Set.univ ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [Measure.convPower]; infer_instance, by simp [Measure.convPower]⟩
    | succ n ih =>
      have := ih.1
      refine ⟨by rw [Measure.convPower]; infer_instance, ?_⟩
      rw [Measure.convPower, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ,
        Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih.2, pow_succ]
  exact (key n).2

omit [InnerProductSpace ℝ E] in
/-- Convolution powers of a finite measure are finite. -/
theorem isFiniteMeasure_convPower (ν : Measure E) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (ν.convPower n) :=
  ⟨by rw [convPower_univ]; exact ENNReal.pow_lt_top (measure_lt_top ν _)⟩

/-- The characteristic function of a convolution power. -/
theorem charFun_convPower (ν : Measure E) [IsFiniteMeasure ν] (n : ℕ) (u : E) :
    charFun (ν.convPower n) u = charFun ν u ^ n := by
  induction n with
  | zero => simp [Measure.convPower]
  | succ n ih =>
    have := isFiniteMeasure_convPower ν n
    rw [Measure.convPower, charFun_conv, ih, pow_succ]

omit [InnerProductSpace ℝ E] in
/-- A compound Poisson law is a probability measure. -/
theorem isProbabilityMeasure_compoundPoisson (ν : Measure E) [IsFiniteMeasure ν] :
    IsProbabilityMeasure ν.compoundPoisson := by
  constructor
  have hν : ν Set.univ = ENNReal.ofReal (ν.real Set.univ) := by simp [measureReal_def]
  have hsum : ∑' n : ℕ, ((n ! : ℝ≥0∞)⁻¹) * ν Set.univ ^ n =
      ENNReal.ofReal (Real.exp (ν.real Set.univ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        (Real.summable_pow_div_factorial _)]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ← hν,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [Measure.compoundPoisson, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, convPower_univ]
  rw [hsum, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  simp

/-- The characteristic function of a compound Poisson law: the exponential formula of
[kallenberg2021], Lemma 7.1, for any finite `ν`, mass at `0` allowed. -/
theorem charFun_compoundPoisson (ν : Measure E) [IsFiniteMeasure ν] (u : E) :
    charFun ν.compoundPoisson u = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) := by
  have hprob := isProbabilityMeasure_compoundPoisson ν
  have hc : ENNReal.ofReal (Real.exp (-ν.real Set.univ)) ≠ 0 := by simp [Real.exp_pos]
  have hfin : IsFiniteMeasure
      (Measure.sum fun n : ℕ ↦ ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n) := by
    constructor
    have h := hprob.measure_univ
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc] at h
    exact ENNReal.top_ne_one h
  have hmeas : Continuous fun x : E ↦ cexp (⟪x, u⟫ * I) := by fun_prop
  have hint : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], Integrable (fun x : E ↦ cexp (⟪x, u⟫ * I)) ρ :=
    fun ρ _ ↦ Integrable.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [Complex.norm_exp_ofReal_mul_I])
  have hexp : ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν = charFun ν u - ν.real Set.univ := by
    rw [charFun_apply, integral_sub]
    · simp [real_inner_comm]
    · simpa [real_inner_comm] using hint ν
    · exact integrable_const _
  rw [hexp, sub_eq_add_neg, add_comm, Complex.exp_add]
  conv_lhs => rw [charFun_apply, Measure.compoundPoisson, integral_smul_measure,
    integral_sum_measure (hint _)]
  have hterm : ∀ n : ℕ, ∫ x, cexp (⟪x, u⟫ * I) ∂(((n ! : ℝ≥0∞)⁻¹) • ν.convPower n) =
      charFun ν u ^ n / n ! := by
    intro n
    rw [integral_smul_measure, ← charFun_apply, charFun_convPower]
    simp [div_eq_inv_mul, ENNReal.toReal_inv]
  have hser : ∑' n : ℕ, charFun ν u ^ n / n ! = cexp (charFun ν u) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_congr hterm, hser, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul]
  simp

end CompoundPoisson

end Kallenberg.Internal.InfinitelyDivisible
