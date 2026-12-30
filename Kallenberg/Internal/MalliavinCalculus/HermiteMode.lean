/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.Internal.MalliavinCalculus.GeneratorGraph
public import Kallenberg.Internal.MalliavinCalculus.SpectralPieces
public import Kallenberg.MalliavinCalculus.IntegralGradients

/-! # Auxiliary results: Eigenvectors and scalar slopes

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The slope of the real exponential at zero in direction `-n` converges to `-n`. -/
theorem HermiteMode.slope (n : ℕ) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) (𝓝[>] 0) (𝓝 (-(n : ℝ))) := by
  have hder : HasDerivAt (fun x : ℝ ↦ Real.exp (-(n : ℝ) * x)) (-(n : ℝ)) 0 := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul, mul_one] using
      (Real.hasDerivAt_exp (-(n : ℝ) * (0 : ℝ))).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ)))
  have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx
  have hd := hder.tendsto_slope_zero_right.comp hcoe
  simpa only [Function.comp_def, zero_add, mul_zero, Real.exp_zero, one_mul, smul_eq_mul,
    neg_mul] using hd

/-- On the homogeneous chaos of order `n`, the generator maps `x` to `-n • x`. -/
theorem HermiteMode.mode {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) (x : IsonormalL2 ζ P)
    (hx : x ∈ isonormalHomogeneousChaos hζ n) :
    (x, (-(n : ℝ)) • x) ∈ (ornsteinUhlenbeckGenerator hζ).graph := by
  rw [GeneratorGraph.limit hζ x ((-(n : ℝ)) • x)]
  have hsem : ∀ t : ℝ≥0, (t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) =
      ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) • x := by
    intro t
    rw [SpectralPieces.mode hζ t n x hx]
    rw [show Real.exp (-(n * t : ℝ)) • x - x =
      (Real.exp (-(n * t : ℝ)) - 1) • x from by
        simpa using (sub_smul (Real.exp (-(n * t : ℝ))) 1 x).symm]
    rw [smul_smul]
  have hlim : Tendsto (fun t : ℝ≥0 ↦
      ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) • x) (𝓝[>] 0) (𝓝 ((-(n : ℝ)) • x)) :=
    (HermiteMode.slope n).smul_const x
  exact hlim.congr' (Eventually.of_forall fun t ↦ (hsem t).symm)

/-- Check of `HasOrnsteinUhlenbeckGenerator`: the Hermite polynomial of order `n` of a unit
coordinate is an eigenvector, with eigenvalue `-n`. For `n = 0` it is the constant `1`, and for
`n = 1` the coordinate `ζ h`. -/
theorem hasOrnsteinUhlenbeckGenerator_hermiteReal {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H}
    (hh : ‖h‖ = 1) (n : ℕ) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ (Polynomial.hermiteReal n).eval (ζ h ω))
      (fun ω ↦ -(n : ℝ) * (Polynomial.hermiteReal n).eval (ζ h ω)) := by
  have hh_ne : h ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hh
    exact zero_ne_one hh
  let J : Lp ℝ 2 P := hζ.multipleWienerItoIntegral n (constantTensor h n)
  have hJmem : J ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P :=
    hζ.multipleWienerItoIntegral_mem_lpMeas n (constantTensor h n)
  let x : IsonormalL2 ζ P := ⟨J, hJmem⟩
  have hx : x ∈ isonormalHomogeneousChaos hζ n := by
    rw [Kallenberg.mem_isonormalHomogeneousChaos_iff hζ n x]
    exact ⟨constantTensor h n, rfl⟩
  have hxe : (x : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ (Polynomial.hermiteReal n).eval (ζ h ω) := by
    have h1 := Kallenberg.multipleWienerItoIntegral_constantTensor_hermiteReal hζ n hh_ne
    simp only [hh, inv_one, one_pow, one_smul, one_mul] at h1
    exact h1
  refine ⟨x, (-(n : ℝ)) • x, hxe, ?_, HermiteMode.mode hζ n x hx⟩
  have hsmul : (((-(n : ℝ)) • x : IsonormalL2 ζ P) : Lp ℝ 2 P) =
      (-(n : ℝ)) • (x : Lp ℝ 2 P) := rfl
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul (-(n : ℝ)) (x : Lp ℝ 2 P), hxe] with ω hω hxω
  rw [hω, Pi.smul_apply, hxω, smul_eq_mul]

end

end Kallenberg.Internal.MalliavinCalculus
