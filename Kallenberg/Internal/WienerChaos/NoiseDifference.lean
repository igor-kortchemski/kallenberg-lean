/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Kallenberg.Brownian.GaussianProcesses
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-! # Auxiliary results: Independent isonormal processes on a Hilbert sum

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

universe u v w

namespace Kallenberg.Internal.WienerChaos.NoiseDifference

/-- If `A` and `B` are independent isonormal Gaussian processes on real Hilbert spaces `H` and `K`,
then `(z, ω) ↦ A z.fst ω - B z.snd ω` is an isonormal Gaussian process on the Hilbert sum
`WithLp 2 (H × K)`. -/
theorem pair
    {Ω : Type u} {H : Type v} {K : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {A : H → Ω → ℝ} {B : K → Ω → ℝ}
    (hA : IsIsonormal A P) (hB : IsIsonormal B P)
    (hi : IndepFun (fun ω h ↦ A h ω) (fun ω k ↦ B k ω) P) :
    IsIsonormal (fun (z : WithLp 2 (H × K)) ω ↦ A z.fst ω - B z.snd ω) P := by
  classical
  have : IsProbabilityMeasure P := hA.isGaussianProcess.isProbabilityMeasure
  have hmemA (h : H) : MemLp (A h) 2 P :=
    (hA.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hmemB (k : K) : MemLp (B k) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval k).memLp_two
  refine ⟨?_, ?_, ?_⟩
  · rw [Kallenberg.isGaussianProcess_iff_linearCombination]
    intro n z c
    have h1 : HasGaussianLaw (fun ω ↦ ∑ i, c i * A (z i).fst ω) P :=
      (Kallenberg.isGaussianProcess_iff_linearCombination.mp hA.isGaussianProcess)
        n (fun i ↦ (z i).fst) c
    have h2 : HasGaussianLaw (fun ω ↦ ∑ i, c i * B (z i).snd ω) P :=
      (Kallenberg.isGaussianProcess_iff_linearCombination.mp hB.isGaussianProcess)
        n (fun i ↦ (z i).snd) c
    let φ : (H → ℝ) → ℝ := fun p ↦ ∑ i, c i * p (z i).fst
    let ψ : (K → ℝ) → ℝ := fun q ↦ ∑ i, c i * q (z i).snd
    have hφ : Measurable φ := by
      refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (measurable_pi_apply (X := fun _ : H ↦ ℝ) (z i).fst).const_mul (c i)
    have hψ : Measurable ψ := by
      refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (measurable_pi_apply (X := fun _ : K ↦ ℝ) (z i).snd).const_mul (c i)
    have hi' : IndepFun (fun ω ↦ ∑ i, c i * A (z i).fst ω)
        (fun ω ↦ ∑ i, c i * B (z i).snd ω) P := by
      have h := hi.comp hφ hψ
      simpa only [φ, ψ, Function.comp_def] using h
    have hsub : HasGaussianLaw
        (fun ω ↦ (∑ i, c i * A (z i).fst ω) - ∑ i, c i * B (z i).snd ω) P :=
      (IndepFun.hasGaussianLaw h1 h2 hi').fun_sub
    refine hsub.congr ?_
    filter_upwards with ω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub]
  · intro z
    have hIntA : Integrable (fun ω ↦ A z.fst ω) P :=
      (hA.isGaussianProcess.hasGaussianLaw_eval z.fst).integrable
    have hIntB : Integrable (fun ω ↦ B z.snd ω) P :=
      (hB.isGaussianProcess.hasGaussianLaw_eval z.snd).integrable
    change ∫ ω, (A z.fst ω - B z.snd ω) ∂P = 0
    rw [integral_sub hIntA hIntB, hA.integral_eval, hB.integral_eval, sub_zero]
  · intro z w
    have hzA : MemLp (A z.fst) 2 P := hmemA z.fst
    have hzB : MemLp (B z.snd) 2 P := hmemB z.snd
    have hwA : MemLp (A w.fst) 2 P := hmemA w.fst
    have hwB : MemLp (B w.snd) 2 P := hmemB w.snd
    have hcross₁ : cov[A z.fst, B w.snd; P] = 0 := by
      have h : IndepFun (fun ω ↦ A z.fst ω) (fun ω ↦ B w.snd ω) P := by
        have := hi.comp (measurable_pi_apply (X := fun _ : H ↦ ℝ) z.fst)
          (measurable_pi_apply (X := fun _ : K ↦ ℝ) w.snd)
        simpa only [Function.comp_def] using this
      exact h.covariance_eq_zero hzA hwB
    have hcross₂ : cov[B z.snd, A w.fst; P] = 0 := by
      have h : IndepFun (fun ω ↦ A w.fst ω) (fun ω ↦ B z.snd ω) P := by
        have := hi.comp (measurable_pi_apply (X := fun _ : H ↦ ℝ) w.fst)
          (measurable_pi_apply (X := fun _ : K ↦ ℝ) z.snd)
        simpa only [Function.comp_def] using this
      rw [covariance_comm]
      exact h.covariance_eq_zero hwA hzB
    change cov[fun ω ↦ A z.fst ω - B z.snd ω, fun ω ↦ A w.fst ω - B w.snd ω; P] =
      inner ℝ z w
    rw [covariance_fun_sub_fun_sub hzA hzB hwA hwB, hA.covariance_eval z.fst w.fst,
      hB.covariance_eval z.snd w.snd, hcross₁, hcross₂]
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.fst, WithLp.snd]
    ring

end Kallenberg.Internal.WienerChaos.NoiseDifference
