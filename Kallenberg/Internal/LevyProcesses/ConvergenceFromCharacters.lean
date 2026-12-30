/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Convergence of a sequence from that of the complex exponentials

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

variable {d : ℕ}

/-- [kallenberg2021], Lemma 16.7: a sequence `x_n` in `ℝᵈ` converges iff, for Lebesgue-almost every
`u ∈ ℝᵈ`, the sequence `exp (i ⟨u, x_n⟩)` converges in `ℂ`. The limits are not named: the limit in
`ℂ` may depend on `u`. -/
theorem exists_tendsto_iff_ae_exists_tendsto_cexp (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∃ l, Tendsto x atTop (𝓝 l)) ↔ ∀ᵐ u : EuclideanSpace ℝ (Fin d), ∃ z : ℂ,
      Tendsto (fun n ↦ Complex.exp (Complex.I * (inner ℝ u (x n) : ℝ))) atTop (𝓝 z) := by
  constructor
  · rintro ⟨l, hl⟩
    filter_upwards [] with u
    refine ⟨Complex.exp (Complex.I * (inner ℝ u l : ℝ)), ?_⟩
    exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ u y : ℝ))).continuousAt.tendsto.comp hl
  · intro h
    have hdiff : ∀ᵐ u : EuclideanSpace ℝ (Fin d),
        Tendsto (fun p : ℕ × ℕ ↦ Complex.exp (Complex.I * (inner ℝ u (x p.1 - x p.2) : ℝ)))
          atTop (𝓝 1) := by
      rw [← prod_atTop_atTop_eq]
      filter_upwards [h] with u hu
      obtain ⟨z, hz⟩ := hu
      have hz_norm : ‖z‖ = 1 := by
        apply tendsto_nhds_unique (l := atTop) (f := fun n ↦
          ‖Complex.exp (Complex.I * (inner ℝ u (x n) : ℝ))‖)
        · simpa [Complex.norm_exp] using hz.norm
        · simp [Complex.norm_exp]
      have hz0 : z ≠ 0 := by
        intro hz0
        simp [hz0] at hz_norm
      have hprod := (hz.comp tendsto_fst).div (hz.comp tendsto_snd) hz0
      convert hprod using 1
      · ext p
        change _ = Complex.exp (Complex.I * (inner ℝ u (x p.1) : ℝ)) /
          Complex.exp (Complex.I * (inner ℝ u (x p.2) : ℝ))
        rw [← Complex.exp_sub]
        congr 1
        simp only [inner_sub_right, Complex.ofReal_sub]
        ring
      · simp [hz0]
    let b : ℂ := ((1 / 2 : ℝ) : ℂ)
    let E := EuclideanSpace ℝ (Fin d)
    let K : ℂ := (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℂ)
    let G : E → ℂ := fun u ↦ Complex.exp (-b * ‖u‖ ^ 2)
    let g : E → ℝ := fun u ↦ Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2)
    let F : (ℕ × ℕ) → E → ℂ := fun p u ↦
      Complex.exp (-b * ‖u‖ ^ 2 + Complex.I * (inner ℝ (x p.1 - x p.2) u : ℝ))
    have hb : 0 < b.re := by simp [b]
    have hg : Integrable g := by
      have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
      refine Integrable.of_integral_ne_zero ?_
      change ∫ u, Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2) ≠ 0
      rw [hi]
      positivity
    have hK : K ≠ 0 := by
      dsimp [K]
      apply Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
      apply div_ne_zero
      · exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      · dsimp [b]
        norm_num
    have hGK : ∫ u, G u = K := by
      simpa [G, K] using GaussianFourier.integral_cexp_neg_mul_sq_norm (V := E) hb
    have hInt : Tendsto (fun p ↦ ∫ u, F p u) atTop (𝓝 (∫ u, G u)) := by
      apply tendsto_integral_filter_of_dominated_convergence g
      · filter_upwards [] with p
        exact (by fun_prop : Continuous (F p)).aestronglyMeasurable
      · filter_upwards [] with p
        filter_upwards [] with u
        have hre : (-b * (‖u‖ : ℂ) ^ 2 + Complex.I * (inner ℝ (x p.1 - x p.2) u : ℝ)).re =
            -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by
          simp [b, ← Complex.ofReal_pow]
        dsimp [F, g]
        rw [Complex.norm_exp, hre]
      · exact hg
      · filter_upwards [hdiff] with u hu
        have hu' := hu.mul_const (G u)
        convert hu' using 1
        · ext p
          dsimp [F, G]
          rw [← Complex.exp_add]
          congr 1
          rw [real_inner_comm]
          ring
        · simp
    rw [hGK] at hInt
    have hInt' : Tendsto (fun p : ℕ × ℕ ↦
        K * Complex.exp (-((‖x p.1 - x p.2‖ : ℂ) ^ 2 / 2))) atTop (𝓝 K) := by
      apply hInt.congr'
      filter_upwards [] with p
      have hf := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb Complex.I
        (x p.1 - x p.2)
      dsimp [F, K]
      rw [hf]
      congr 2
      simp [b]
      ring
    have hExp : Tendsto (fun p : ℕ × ℕ ↦
        Complex.exp (-((‖x p.1 - x p.2‖ : ℂ) ^ 2 / 2))) atTop (𝓝 1) := by
      convert hInt'.const_mul K⁻¹ using 1 <;> simp [hK]
    have hExpR : Tendsto (fun p : ℕ × ℕ ↦
        Real.exp (-(‖x p.1 - x p.2‖ ^ 2 / 2))) atTop (𝓝 1) := by
      rw [← Filter.tendsto_ofReal_iff]
      simpa using hExp
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hExpR
    have hsq : Tendsto (fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖ ^ 2) atTop (𝓝 0) := by
      convert hlog.const_mul (-2) using 1
      · ext p
        simp only [Function.comp_apply, Real.log_exp]
        ring
      · simp
    have hnorm : Tendsto (fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    apply cauchySeq_tendsto_of_complete
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa [dist_eq_norm] using hnorm

end Kallenberg.Internal.LevyProcesses
