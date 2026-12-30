/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Auxiliary results: Differentiating a weighted Gaussian exponential

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.WienerChaos.GaussianTilt

variable {Ω : Type w} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

private lemma hasLaw_eval (hζ : IsIsonormal ζ P) (t : H) :
    HasLaw (ζ t) (gaussianReal 0 (inner ℝ t t).toNNReal) P := by
  have hG := hζ.isGaussianProcess.hasGaussianLaw_eval t
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hζ.integral_eval, ← covariance_self hG.aemeasurable,
    hζ.covariance_eval]

/-- Every coordinate exponential of an isonormal Gaussian process is square-integrable. -/
theorem exp_two (hζ : IsIsonormal ζ P) (t : H) : MemLp (fun ω ↦ Real.exp (ζ t ω)) 2 P := by
  have hlaw := hasLaw_eval hζ t
  have hInt : Integrable (fun ω ↦ Real.exp (ζ t ω) ^ 2) P := by
    have h := hlaw.integrable_comp (integrable_exp_mul_gaussianReal
      (μ := (0 : ℝ)) (v := (inner ℝ t t).toNNReal) 2)
    apply h.congr
    filter_upwards with ω
    change Real.exp (2 * ζ t ω) = Real.exp (ζ t ω) ^ 2
    rw [show 2 * ζ t ω = ζ t ω + ζ t ω by ring, Real.exp_add, pow_two]
  exact (memLp_two_iff_integrable_sq hlaw.aemeasurable.exp.aestronglyMeasurable).2 hInt

/-- The moment-generating function at one of an isonormal Gaussian coordinate. -/
theorem mgf (hζ : IsIsonormal ζ P) (t : H) :
    (∫ ω, Real.exp (ζ t ω) ∂P) = Real.exp (inner ℝ t t / 2) := by
  simpa [ProbabilityTheory.mgf, Real.coe_toNNReal _ real_inner_self_nonneg] using
    (mgf_gaussianReal (hasLaw_eval hζ t) 1)

set_option linter.style.haveILetI false in
/-- Differentiation under the integral of a weighted Gaussian exponential along a line. -/
theorem deriv (hζ : IsIsonormal ζ P) (t a : H) (X : Ω → ℝ) (hx : MemLp X 2 P)
    (ha : MemLp (fun ω ↦ X ω * ζ a ω) 2 P) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, X ω * Real.exp (ζ (t + s • a) ω) ∂P)
      (∫ ω, X ω * ζ a ω * Real.exp (ζ t ω) ∂P) 0 := by
  letI gaussianTiltProbability : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let F : ℝ → Ω → ℝ := fun s ω ↦ X ω * Real.exp (ζ t ω + s * ζ a ω)
  let F' : ℝ → Ω → ℝ := fun s ω ↦ X ω * ζ a ω * Real.exp (ζ t ω + s * ζ a ω)
  let bound : Ω → ℝ := fun ω ↦ |X ω * ζ a ω| *
    (Real.exp (ζ t ω + ζ a ω) + Real.exp (ζ t ω - ζ a ω))
  have hζmeas (b : H) : AEMeasurable (ζ b) P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval b).aemeasurable
  have hF_meas (s : ℝ) : AEStronglyMeasurable (F s) P := by
    exact hx.aestronglyMeasurable.mul
      (((hζmeas t).add ((hζmeas a).const_mul s)).exp.aestronglyMeasurable)
  have hF_int : Integrable (F 0) P := by
    apply (hx.integrable_mul (exp_two hζ t)).congr
    filter_upwards with ω
    simp only [Pi.mul_apply, F, zero_mul, add_zero]
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    exact ha.aestronglyMeasurable.mul
      (((hζmeas t).add ((hζmeas a).const_mul 0)).exp.aestronglyMeasurable)
  have hplus : Integrable (fun ω ↦ |X ω * ζ a ω| * Real.exp (ζ t ω + ζ a ω)) P := by
    have hprod := ha.norm.integrable_mul (exp_two hζ (t + a))
    apply hprod.congr
    filter_upwards [(Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 1 1 t a).1]
      with ω hω
    change ζ (1 • t + 1 • a) ω = 1 * ζ t ω + 1 * ζ a ω at hω
    have hω' : ζ (t + a) ω = ζ t ω + ζ a ω := by simpa using hω
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    rw [hω']
  have hminus : Integrable (fun ω ↦ |X ω * ζ a ω| * Real.exp (ζ t ω - ζ a ω)) P := by
    have hprod := ha.norm.integrable_mul (exp_two hζ (t - a))
    apply hprod.congr
    filter_upwards [(Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 1 (-1) t a).1]
      with ω hω
    change ζ (1 • t + (-1) • a) ω = 1 * ζ t ω + (-1) * ζ a ω at hω
    have hω' : ζ (t - a) ω = ζ t ω - ζ a ω := by
      simpa [sub_eq_add_neg] using hω
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    rw [hω']
  have hbound_int : Integrable bound P := by
    apply (hplus.add hminus).congr
    filter_upwards with ω
    simp only [Pi.add_apply, bound, mul_add]
  have hbound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ‖F' s ω‖ ≤ bound ω := by
    filter_upwards with ω
    intro s hs
    have hexp : Real.exp (ζ t ω + s * ζ a ω) ≤
        Real.exp (ζ t ω + ζ a ω) + Real.exp (ζ t ω - ζ a ω) := by
      by_cases ha0 : 0 ≤ ζ a ω
      · have hsa : s * ζ a ω ≤ ζ a ω := by
          simpa using mul_le_mul_of_nonneg_right hs.2.le ha0
        exact (Real.exp_le_exp.mpr (by linarith :
          ζ t ω + s * ζ a ω ≤ ζ t ω + ζ a ω)).trans
          (le_add_of_nonneg_right (Real.exp_nonneg _))
      · have ha0' : ζ a ω ≤ 0 := le_of_not_ge ha0
        have hsa : s * ζ a ω ≤ -ζ a ω := by
          have := mul_le_mul_of_nonpos_right hs.1.le ha0'
          linarith
        exact (Real.exp_le_exp.mpr (by linarith :
          ζ t ω + s * ζ a ω ≤ ζ t ω - ζ a ω)).trans
          (le_add_of_nonneg_left (Real.exp_nonneg _))
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hdiff : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun r ↦ F r ω) (F' s ω) s := by
    filter_upwards with ω
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ ζ t ω + r * ζ a ω) (ζ a ω) s := by
      simpa using ((hasDerivAt_id s).mul_const (ζ a ω)).const_add (ζ t ω)
    have hd := hlin.exp.const_mul (X ω)
    simpa only [F, F', mul_assoc, mul_comm, mul_left_comm] using hd
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (s := Set.Ioo (-1 : ℝ) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff
  have hfun : (fun s : ℝ ↦ ∫ ω, X ω * Real.exp (ζ (t + s • a) ω) ∂P) =
      (fun s : ℝ ↦ ∫ ω, F s ω ∂P) := by
    funext s
    apply integral_congr_ae
    filter_upwards [(Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 1 s t a).1]
      with ω hω
    change ζ (1 • t + s • a) ω = 1 * ζ t ω + s * ζ a ω at hω
    have hω' : ζ (t + s • a) ω = ζ t ω + s * ζ a ω := by simpa using hω
    simp [F, hω']
  rw [hfun]
  simpa [F'] using hmain.2

end Kallenberg.Internal.WienerChaos.GaussianTilt
