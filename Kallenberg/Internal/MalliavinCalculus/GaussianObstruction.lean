/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.HilbertCompletion
public import Kallenberg.Internal.MalliavinCalculus.NullLevels
import all Kallenberg.Internal.MalliavinCalculus.NullLevels -- private composition of a cylinder with a real function
public import Kallenberg.Internal.MalliavinCalculus.NumberOperator
public import Kallenberg.Internal.MalliavinCalculus.Oscillation
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.WienerChaos.GaussianTilt
import all Kallenberg.Internal.WienerChaos.GaussianTilt -- private law of a coordinate
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results: Localized adjoint contradiction on a unit direction

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

The primitive of `x ↦ sin (e^{x²})` is smooth with bounded derivative, but its second derivative is
not square integrable for the standard normal law. Compactly supported tests in one unit direction
show that its value at a coordinate of an isonormal process is not in the domain of the
Ornstein--Uhlenbeck generator. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace UniformSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

/-! ### The primitive -/

/-- The derivative at `x` of the primitive of `y ↦ sin (e^{y²})` which vanishes at `0` is
`sin (e^{x²})`. -/
theorem GaussianObstruction.hasDerivAt_primitive (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))) (Real.sin (Real.exp (x ^ 2))) x := by
  have hc : Continuous fun y : ℝ ↦ Real.sin (Real.exp (y ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The derivative of the primitive of `y ↦ sin (e^{y²})` which vanishes at `0` is this function. -/
theorem GaussianObstruction.deriv_primitive :
    deriv (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))) = fun x ↦ Real.sin (Real.exp (x ^ 2)) :=
  funext fun x ↦ (hasDerivAt_primitive x).deriv

/-- The primitive of `y ↦ sin (e^{y²})` which vanishes at `0` is infinitely differentiable. -/
theorem GaussianObstruction.contDiff_primitive :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))) := by
  rw [contDiff_infty_iff_deriv, deriv_primitive]
  exact ⟨fun x ↦ (hasDerivAt_primitive x).differentiableAt, by fun_prop⟩

/-- The derivative of the primitive of `y ↦ sin (e^{y²})` which vanishes at `0` is bounded by `1`.
-/
theorem GaussianObstruction.norm_deriv_primitive_le (x : ℝ) :
    ‖deriv (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))) x‖ ≤ 1 := by
  rw [deriv_primitive]
  exact Real.abs_sin_le_one _

/-! ### Tests on the normal line -/

private theorem GaussianObstruction.hasDerivAt_sin_exp_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (Real.exp (x ^ 2)))
      (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) x := by
  have h := ((hasDerivAt_pow 2 x).exp).sin
  convert h using 1
  simp
  ring

/-- A compactly supported `C¹` cutoff of the second derivative of the primitive, which is unchanged
on `(1, R]`. -/
private theorem GaussianObstruction.exists_test {R : ℝ} (hR : 1 ≤ R) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ^ 2 ≤ ψ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)))) ∧
      ∀ x ∈ Set.Ioc 1 R, ψ x = 2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨fun x ↦ χ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))),
    χ.contDiff.mul (by fun_prop), χ.hasCompactSupport.mul_right, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 : 0 ≤ χ x := χ.nonneg
    have h1 : χ x ≤ 1 := χ.le_one
    have h2 : 0 ≤ (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2 := sq_nonneg _
    have h3 : χ x * χ x ≤ χ x := mul_le_of_le_one_right h0 h1
    calc
      _ = (χ x * χ x) * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2 := by ring
      _ ≤ χ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2 := mul_le_mul_of_nonneg_right h3 h2
      _ = _ := by ring
  · have h1 : χ x = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
      change x ≤ R + 1
      linarith [hx.2]
    simp only [h1, one_mul]

/-- Integration by parts on the normal line for a compactly supported test. -/
private theorem GaussianObstruction.stein_test {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, ψ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ∂gaussianReal 0 1) =
      (∫ x, ψ x * (Real.sin (Real.exp (x ^ 2)) * x) ∂gaussianReal 0 1) -
        ∫ x, deriv ψ x * Real.sin (Real.exp (x ^ 2)) ∂gaussianReal 0 1 := by
  have hc := hψ.continuous
  have hc' : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have h1 : Integrable (fun x ↦ deriv ψ x * Real.sin (Real.exp (x ^ 2))) (gaussianReal 0 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.deriv.mul_right
  have h2 : Integrable (fun x ↦ ψ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)))) (gaussianReal 0 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right
  have h3 : Integrable (fun x ↦ ψ x * Real.sin (Real.exp (x ^ 2))) (gaussianReal 0 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right
  have h4 : Integrable (fun x ↦ ψ x * Real.sin (Real.exp (x ^ 2)) * x) (gaussianReal 0 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right.mul_right
  have h := GaussianStein.stein (fun x ↦ (hψ.differentiable_one x).hasDerivAt.mul (hasDerivAt_sin_exp_sq x)) h3
    (h1.add h2) h4
  rw [integral_add h1 h2] at h
  simp only [Pi.mul_apply, mul_assoc] at h ⊢
  linarith

/-! ### The obstruction -/

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real function with a bounded continuous derivative, composed with a coordinate. -/
private theorem GaussianObstruction.isSmoothCylinderDerivative_comp (ζ : H → Ω → ℝ) (h : H) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {C : ℝ} (hC : ∀ x, |deriv G x| ≤ C) :
    IsSmoothCylinderDerivative ζ (fun ω ↦ G (ζ h ω)) (fun ω ↦ deriv G (ζ h ω) • h) :=
  smoothCylinderDerivative_comp_real hG hC (isSmoothCylinderDerivative_coordinate ζ h)

/-- The gradient of the primitive at a coordinate in a unit direction has no divergence. -/
private theorem GaussianObstruction.not_hasDivergence {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H} (hh : ‖h‖ = 1)
    {η : Ω → ℝ} (hd : HasDivergence ζ P (fun ω ↦ Real.sin (Real.exp (ζ h ω ^ 2)) • h) (fun ω ↦ -η ω)) : False := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hlaw : HasLaw (ζ h) (gaussianReal 0 1) P := by
    have h1 := Kallenberg.Internal.WienerChaos.GaussianTilt.hasLaw_eval hζ h
    rwa [real_inner_self_eq_norm_sq, hh, one_pow, Real.toNNReal_one] at h1
  have hη : MemLp η 2 P := by
    have h1 : MemLp (-fun ω ↦ -η ω) 2 P := hd.2.1.1.neg
    rwa [show (-fun ω ↦ -η ω) = η from funext fun ω ↦ neg_neg (η ω)] at h1
  have hZ : MemLp (ζ h) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hW : MemLp (fun ω ↦ Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω) 2 P := by
    refine MemLp.add (hZ.of_le ?_ (.of_forall fun ω ↦ ?_)) hη
    · exact (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.sin (Real.exp (x ^ 2)) * x) (by fun_prop)
        hZ.aestronglyMeasurable)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  obtain ⟨R, hR, hlarge⟩ := Oscillation.large (∫ ω, (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω) ^ 2 ∂P)
  obtain ⟨ψ, hψ, hs, hle, heq⟩ := exists_test hR
  have hc := hψ.continuous
  have hc' : Continuous (deriv ψ) := hψ.continuous_deriv_one
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous hc'
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  -- the divergence pairing with the test
  have htest := hd.2.2 _ _ (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num)
    (isSmoothCylinderDerivative_comp ζ h hψ hC))
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hh, one_pow, mul_one, mul_neg,
    integral_neg] at htest
  simp only [mul_comm (Real.sin _) (deriv ψ _)] at htest
  have hψm : AEStronglyMeasurable (fun ω ↦ ψ (ζ h ω)) P := hc.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have hi1 : Integrable (fun ω ↦ ψ (ζ h ω) * η ω) P :=
    (hη.integrable one_le_two).bdd_mul hψm (.of_forall fun ω ↦ hB _)
  have hi2 : Integrable (fun ω ↦ ψ (ζ h ω) * (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω)) P :=
    (hW.integrable one_le_two).bdd_mul hψm (.of_forall fun ω ↦ hB _)
  have hi3 : Integrable (fun x ↦ ψ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)))) (gaussianReal 0 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right
  have hi4 : Integrable (fun ω ↦ ψ (ζ h ω) * (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω)) P :=
    (hi2.sub hi1).congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
  -- transfer of the integrals to the normal line
  have ht (f : ℝ → ℝ) (hf : Continuous f) : ∫ ω, f (ζ h ω) ∂P = ∫ x, f x ∂gaussianReal 0 1 :=
    hlaw.integral_comp hf.aestronglyMeasurable
  have h1 := stein_test hψ hs
  rw [← ht _ (by fun_prop), ← ht (fun x ↦ ψ x * (Real.sin (Real.exp (x ^ 2)) * x)) (by fun_prop),
    ← ht (fun x ↦ deriv ψ x * Real.sin (Real.exp (x ^ 2))) (by fun_prop), htest, sub_neg_eq_add,
    ← integral_add hi4 hi1] at h1
  have hi5 : Integrable (fun ω ↦ ψ (ζ h ω) *
      (2 * ζ h ω * Real.exp (ζ h ω ^ 2) * Real.cos (Real.exp (ζ h ω ^ 2)))) P := hlaw.integrable_comp hi3
  -- the bound by the square, uniform in the cutoff
  have h2 : ∫ ω, ψ (ζ h ω) * (2 * ζ h ω * Real.exp (ζ h ω ^ 2) * Real.cos (Real.exp (ζ h ω ^ 2))) ∂P ≤
      ∫ ω, (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω) ^ 2 ∂P := by
    have h3 : ∫ ω, (ψ (ζ h ω) * (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω) + ψ (ζ h ω) * η ω) ∂P ≤
        ∫ ω, (ψ (ζ h ω) * (2 * ζ h ω * Real.exp (ζ h ω ^ 2) * Real.cos (Real.exp (ζ h ω ^ 2))) / 2 +
          (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω) ^ 2 / 2) ∂P := by
      refine integral_mono (hi4.add hi1) ((hi5.div_const 2).add (hW.integrable_sq.div_const 2)) fun ω ↦ ?_
      have h4 := hle (ζ h ω)
      have h5 := two_mul_le_add_sq (ψ (ζ h ω)) (Real.sin (Real.exp (ζ h ω ^ 2)) * ζ h ω + η ω)
      dsimp only
      linarith
    rw [integral_add (hi5.div_const 2) (hW.integrable_sq.div_const 2), integral_div, integral_div, ← h1] at h3
    linarith
  -- the restriction to the interval
  have h6 : ∫ x in Set.Ioc 1 R, (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ ω, ψ (ζ h ω) * (2 * ζ h ω * Real.exp (ζ h ω ^ 2) * Real.cos (Real.exp (ζ h ω ^ 2))) ∂P := by
    rw [ht (fun x ↦ ψ x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)))) (by fun_prop)]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_)
      (setIntegral_le_integral (s := Set.Ioc 1 R) hi3 (.of_forall fun x ↦ (sq_nonneg (ψ x)).trans (hle x)))
    simp only [heq x hx, sq]
  linarith

/-- For an isonormal process and a unit vector `h`, the primitive of `y ↦ sin (e^{y²})` at the
coordinate `ζ h` is a smooth cylinder variable which is not in the domain of the Ornstein--Uhlenbeck
generator. -/
theorem GaussianObstruction.unit {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H} (hh : ‖h‖ = 1) :
    let ξ : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..ζ h ω, Real.sin (Real.exp (y ^ 2))
    IsSmoothCylinder ζ ξ ∧ ¬ ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  intro ξ
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hF : ContDiff ℝ 1 (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))) :=
    contDiff_primitive.of_le (by exact_mod_cast le_top)
  constructor
  · obtain ⟨n, a, f, hf, hb, h1, -⟩ := isSmoothCylinderDerivative_comp ζ h hF norm_deriv_primitive_le
    exact ⟨n, a, f, hf, hb, h1⟩
  · rintro ⟨η, hη⟩
    obtain ⟨Z, hz, hZm, hZ, hgen, -⟩ := HilbertCompletion.extend hζ
    obtain ⟨U, hU, hd⟩ := (hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hz).1 ((hgen ξ η).1 hη)
    have hV := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (p := 2) (by norm_num)
      (isSmoothCylinderDerivative_comp Z (h : Completion H) hF norm_deriv_primitive_le)
    have hUV := SupportTest.unique hz hZm hU hV (by
      filter_upwards [hZ h] with ω hω
      simp only [ξ, hω])
    refine not_hasDivergence hz (h := (h : Completion H)) (by rw [Completion.norm_coe, hh]) (η := η)
      (hd.congr ?_ (ae_eq_refl _))
    filter_upwards [hUV] with ω hω
    rw [hω, deriv_primitive]

/-- For any isonormal process `ζ` on a space `H` with a unit vector `h`, the variable `F (ζ h)` is a
smooth cylinder variable outside the domain of `L`. The function `F(x) = ∫_0^x sin (e^{y²}) dy` is
infinitely differentiable with derivative bounded by `1`. This gives a counterexample for
[kallenberg2021], Theorem 21.26, without square integrability of the second derivatives, including
when `ζ` is the initial value of an Ornstein--Uhlenbeck field. -/
theorem isSmoothCylinder_and_not_exists_hasOrnsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {h : H} (hh : ‖h‖ = 1) :
    let ξ : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..ζ h ω, Real.sin (Real.exp (y ^ 2))
    IsSmoothCylinder ζ ξ ∧ ¬ ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η :=
  GaussianObstruction.unit hζ hh

end Kallenberg.Internal.MalliavinCalculus
