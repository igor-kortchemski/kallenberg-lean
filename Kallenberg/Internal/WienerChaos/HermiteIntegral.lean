/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.HermitePowers
public import Kallenberg.Internal.WienerChaos.WickMoments
import Kallenberg.Brownian.GaussianProcesses
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Auxiliary results: Gaussian Hermite orthogonality

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Kallenberg.Internal.WienerChaos

/-- The standard Gaussian coordinate as a process on the one-dimensional Hilbert space. -/
private def realGaussianProcess : ℝ → ℝ → ℝ := fun h x ↦ h * x

/-- The process `h ↦ h * x` under the standard normal law is isonormal on `ℝ`. -/
private theorem isIsonormal_realGaussianProcess :
    IsIsonormal realGaussianProcess (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Kallenberg.isGaussianProcess_iff_linearCombination]
    intro n t c
    let s : ℝ := ∑ i, c i * t i
    have hfun : (fun x : ℝ ↦ ∑ i, c i * realGaussianProcess (t i) x) =
        fun x : ℝ ↦ s * x := by
      funext x
      simp only [realGaussianProcess, s]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfun]
    simpa [smul_eq_mul] using
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).fun_smul s
  · intro h
    simp only [realGaussianProcess]
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro h k
    change cov[fun x : ℝ ↦ h * x, fun x : ℝ ↦ k * x; gaussianReal 0 1] = inner ℝ h k
    rw [covariance_const_mul_left (X := fun x : ℝ ↦ x) (Y := fun x : ℝ ↦ k * x) h]
    rw [covariance_const_mul_right (X := fun x : ℝ ↦ x) (Y := fun x : ℝ ↦ x) k]
    rw [covariance_self (X := fun x : ℝ ↦ x) measurable_id.aemeasurable,
        variance_fun_id_gaussianReal, Real.inner_apply]
    simp

/-- Check of `hermiteReal`: the polynomials are orthogonal for the standard normal law, with squared
norm `n!`. -/
theorem integral_hermiteReal_mul_hermiteReal (m n : ℕ) :
    ∫ x, (Polynomial.hermiteReal m).eval x * (Polynomial.hermiteReal n).eval x ∂(gaussianReal 0 1) =
      if m = n then (n.factorial : ℝ) else 0 := by
  have hζ : IsIsonormal realGaussianProcess (gaussianReal 0 1) :=
    isIsonormal_realGaussianProcess
  have hwick : ∀ (k : ℕ) (x : ℝ),
      wickProduct realGaussianProcess (fun _ : Fin k ↦ (1 : ℝ)) x =
        (Polynomial.hermiteReal k).eval x := by
    intro k x
    have h := HermitePowers.unit_wick realGaussianProcess k (h := (1 : ℝ)) (by simp) x
    simpa [realGaussianProcess] using h
  have hint :
      ∫ x, (Polynomial.hermiteReal m).eval x * (Polynomial.hermiteReal n).eval x
          ∂(gaussianReal 0 1) =
        ∫ x, wickProduct realGaussianProcess (fun _ : Fin m ↦ (1 : ℝ)) x *
          wickProduct realGaussianProcess (fun _ : Fin n ↦ (1 : ℝ)) x
          ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hwick m x, hwick n x]
  rw [hint]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    rw [WickMoments.integral_mul_eq_sum_perm hζ (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))]
    simp [Fintype.card_perm]
  · rw [ite_eq_right hmn]
    exact WickMoments.integral_mul_eq_zero_of_order_ne hζ (fun _ : Fin m ↦ (1 : ℝ))
      (fun _ : Fin n ↦ (1 : ℝ)) hmn

end Kallenberg.Internal.WienerChaos
