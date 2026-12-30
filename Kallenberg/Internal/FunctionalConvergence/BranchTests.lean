/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.FunctionalConvergence.BranchGenerator
public import Kallenberg.Internal.FunctionalConvergence.SquareRootTransform
public import Kallenberg.Internal.FunctionalConvergence.SquareRootLaw
import Kallenberg.Internal.JumpProcess.PseudoPoisson
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Order.ProjIcc

/-! # Auxiliary results: Uniform conditional tests on the compact interval

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.BranchTests

/-- The embedding of `ℝ` into the unit interval given by `x ↦ exp (-(max x 0))`; on `x ≥ 0` this
is `x ↦ exp (-x)`. -/
noncomputable def encode (x : ℝ) : unitInterval :=
  ⟨Real.exp (-(max x 0)), by
    constructor
    · exact (Real.exp_pos _).le
    · rw [Real.exp_le_one_iff]
      exact neg_nonpos.2 (le_max_right x 0)⟩

private theorem encode_coe (x : ℝ) : (encode x : ℝ) = Real.exp (-(max x 0)) := rfl

private theorem encode_coe_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (encode x : ℝ) = Real.exp (-x) := by
  rw [encode_coe, max_eq_left hx]

private theorem continuous_encode : Continuous encode :=
  Continuous.subtype_mk (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.max continuous_const))) _

private noncomputable def shiftPoly (h : ℝ) (p : Polynomial ℝ) : C(unitInterval, ℝ) :=
  ⟨fun y => ∑ m ∈ p.support, p.coeff m * (y : ℝ) ^ ((m : ℝ) / (1 + (m : ℝ) * (max h 0) / 2)),
    by
      refine continuous_finsetSum _ (fun m _ => ?_)
      refine Continuous.mul continuous_const ?_
      refine (Real.continuous_rpow_const (q := (m : ℝ) / (1 + (m : ℝ) * (max h 0) / 2)) ?_).comp
        continuous_subtype_val
      have hden : 0 < 1 + (m : ℝ) * (max h 0) / 2 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hmax : (0 : ℝ) ≤ max h 0 := le_max_right h 0
        nlinarith [mul_nonneg hm0 hmax]
      exact div_nonneg (Nat.cast_nonneg m) hden.le⟩

private theorem shiftPoly_apply (h : ℝ) (p : Polynomial ℝ) (y : unitInterval) :
    shiftPoly h p y =
      ∑ m ∈ p.support, p.coeff m * (y : ℝ) ^ ((m : ℝ) / (1 + (m : ℝ) * (max h 0) / 2)) := rfl

private theorem shiftPoly_zero_apply (p : Polynomial ℝ) (y : unitInterval) :
    shiftPoly 0 p y = p.eval (y : ℝ) := by
  rw [shiftPoly_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hq : (m : ℝ) / (1 + (m : ℝ) * (max (0 : ℝ) 0) / 2) = (m : ℝ) := by
    rw [max_self]
    ring
  rw [hq, Real.rpow_natCast]

private theorem shiftPoly_apply_encode_of_nonneg (h : ℝ) (hh : 0 ≤ h) (p : Polynomial ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    shiftPoly h p (encode x) =
      ∑ m ∈ p.support, p.coeff m * Real.exp (-((m : ℝ) / (1 + (m : ℝ) * h / 2)) * x) := by
  rw [shiftPoly_apply, max_eq_left hh]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [encode_coe_of_nonneg hx]
  congr 1
  rw [← Real.exp_mul]
  congr 1
  ring_nf

private theorem shiftPoly_apply_encode_at_div (h : ℝ) (hh : 0 ≤ h) (p : Polynomial ℝ) (j n : ℕ) :
    shiftPoly h p (encode ((j : ℝ) / n)) =
      ∑ m ∈ p.support, p.coeff m *
        Real.exp (-((m : ℝ) / (1 + (m : ℝ) * h / 2)) * ((j : ℝ) / n)) :=
  shiftPoly_apply_encode_of_nonneg h hh p
    (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg n))

private theorem abs_eval_le_sum_coeff (p : Polynomial ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |p.eval y| ≤ ∑ m ∈ p.support, |p.coeff m| := by
  calc |p.eval y| = |∑ m ∈ p.support, p.coeff m * y ^ m| := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ ≤ ∑ m ∈ p.support, |p.coeff m * y ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ p.support, |p.coeff m| * y ^ m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg hy0]
    _ ≤ ∑ m ∈ p.support, |p.coeff m| := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy0 hy1)

private theorem encode_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (encode x : ℝ) ^ m = Real.exp (-(m : ℝ) * x) := by
  rw [encode_coe_of_nonneg hx, ← Real.exp_nat_mul]
  congr 1
  ring_nf

private theorem measurable_eval_solution
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hz : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) F P B Z) (u : ℝ≥0) :
    Measurable (fun ω ↦ Z ω u 0) :=
  (measurable_pi_apply (0 : Fin 1)).comp (hz.adapted.measurable (i := u))

private instance bienaymeKernel_pow_isMarkovKernel (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsMarkovKernel (bienaymeKernel ν ^ n) :=
  Kallenberg.Internal.JumpProcess.isMarkovKernel_pow (bienaymeKernel ν) n

private theorem abs_condExp_sub_ae_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (G : MeasurableSpace Ω) {f h : Ω → ℝ}
    (hf : Integrable f P) (hh : Integrable h P) {c : ℝ}
    (hfh : ∀ᵐ ω ∂P, |f ω - h ω| ≤ c) :
    ∀ᵐ ω ∂P, |P[f | G] ω - P[h | G] ω| ≤ c := by
  have hsub : P[f - h | G] =ᵐ[P] P[f | G] - P[h | G] := condExp_sub hf hh G
  filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := G) hfh, hsub] with ω hω hsub
  have h' : P[f | G] ω - P[h | G] ω = P[f - h | G] ω := by
    rw [← Pi.sub_apply]
    exact hsub.symm
  rwa [h']

private theorem abs_transitionOp_sub_le {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {f h : ℕ → ℝ} {c C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (hfh : ∀ y, |f y - h y| ≤ c) (x : ℕ) :
    |κ.transitionOp f x - κ.transitionOp h x| ≤ c := by
  have hh_int : Integrable h (κ x) :=
    Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable C
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  have hf_int : Integrable f (κ x) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable (C + c)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        calc |f y| = |(f y - h y) + h y| := by rw [sub_add_cancel]
          _ ≤ |f y - h y| + |h y| := abs_add_le _ _
          _ ≤ c + C := add_le_add (hfh y) (hC y)
          _ = C + c := add_comm c C)
  have hdiff_int : Integrable (fun y => f y - h y) (κ x) := hf_int.sub hh_int
  have hle1 : ∫ y, (f y - h y) ∂κ x ≤ c := by
    calc ∫ y, (f y - h y) ∂κ x ≤ ∫ _, (c : ℝ) ∂κ x :=
          integral_mono_ae hdiff_int (integrable_const c)
            (Eventually.of_forall fun y => (abs_le.1 (hfh y)).2)
      _ = c := by simp
  have hle2 : -c ≤ ∫ y, (f y - h y) ∂κ x := by
    calc (-c : ℝ) = ∫ _, (-c : ℝ) ∂κ x := by simp
      _ ≤ ∫ y, (f y - h y) ∂κ x :=
          integral_mono_ae (integrable_const (-c)) hdiff_int
            (Eventually.of_forall fun y => (abs_le.1 (hfh y)).1)
  have hsub : ∫ y, (f y - h y) ∂κ x = κ.transitionOp f x - κ.transitionOp h x := by
    rw [integral_sub hf_int hh_int]
    rfl
  rw [← hsub]
  exact abs_le.2 ⟨hle2, hle1⟩

private theorem abs_encode_pow_le_one (x : ℝ) (m : ℕ) :
    |(encode x : ℝ) ^ m| ≤ 1 := by
  rw [abs_pow, abs_of_nonneg (encode x).2.1]
  exact pow_le_one₀ (encode x).2.1 (encode x).2.2

private theorem transitionOp_eval_encode {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (p : Polynomial ℝ) (n j : ℕ) :
    κ.transitionOp (fun l => p.eval (encode ((l : ℝ) / n) : ℝ)) j =
      ∑ m ∈ p.support, p.coeff m * κ.transitionOp (fun l => (encode ((l : ℝ) / n) : ℝ) ^ m) j := by
  have heval : (fun l : ℕ => p.eval (encode ((l : ℝ) / n) : ℝ)) =
      fun l : ℕ => ∑ m ∈ p.support, p.coeff m * (encode ((l : ℝ) / n) : ℝ) ^ m := by
    funext l
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [Kernel.transitionOp]
  rw [heval, integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
  · intro m _
    refine Integrable.of_bound ?_ (|p.coeff m|) (Eventually.of_forall fun l => ?_)
    · exact (measurable_of_countable
        (fun l : ℕ => p.coeff m * (encode ((l : ℝ) / n) : ℝ) ^ m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_encode_pow_le_one _ m)

private theorem condExp_indicator_exp
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hz : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) F P B Z)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    P[(fun ω ↦ if 0 ≤ Z ω t 0 then Real.exp (-(k : ℝ) * Z ω t 0) else 1) | F s] =ᵐ[P]
      fun ω ↦ Real.exp (-((k : ℝ) / (1 + (k : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) * Z ω s 0) := by
  have hpos := Kallenberg.Internal.FunctionalConvergence.ae_forall_nonneg_of_isSDESolution_sqrt hz h0
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst k
    have hone : (fun ω ↦ if 0 ≤ Z ω t 0 then Real.exp ((-(((0 : ℕ) : ℝ)) * Z ω t 0)) else 1) =
        fun _ : Ω => (1 : ℝ) := by
      funext ω
      by_cases hω : 0 ≤ Z ω t 0 <;> simp [hω]
    rw [hone, condExp_const (F.le s) 1]
    filter_upwards with ω
    simp
  · have hreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hae : (fun ω ↦ if 0 ≤ Z ω t 0 then Real.exp (-(k : ℝ) * Z ω t 0) else 1) =ᵐ[P]
        fun ω ↦ Real.exp (-(k : ℝ) * Z ω t 0) := by
      filter_upwards [hpos] with ω hω
      have hωt : 0 ≤ Z ω t 0 := hω t
      simp [hωt]
    exact (condExp_congr_ae hae).trans (SquareRootTransform.condExp_laplace_eq hz h0 hst hreal)

private theorem condExp_eval_encode
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hz : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) F P B Z)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) {s t : ℝ≥0} (hst : s ≤ t) (p : Polynomial ℝ) :
    P[fun ω ↦ p.eval (encode (Z ω t 0) : ℝ) | F s] =ᵐ[P]
      fun ω ↦ shiftPoly ((t : ℝ) - (s : ℝ)) p (encode (Z ω s 0)) := by
  have hh : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
  have hpos := Kallenberg.Internal.FunctionalConvergence.ae_forall_nonneg_of_isSDESolution_sqrt hz h0
  have hZmeasT : Measurable (fun ω ↦ Z ω t 0) := measurable_eval_solution hz t
  let e : ℕ → Ω → ℝ := fun k ω ↦
    if 0 ≤ Z ω t 0 then Real.exp (-(k : ℝ) * Z ω t 0) else 1
  have he_ae : (fun ω ↦ p.eval (encode (Z ω t 0) : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ p.support, p.coeff k * e k ω := by
    filter_upwards [hpos] with ω hω
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [e]
    rw [ite_eq_left (hω t), encode_coe_of_nonneg (hω t), ← Real.exp_nat_mul]
    congr 1
    ring_nf
  have he_bound (k : ℕ) (ω : Ω) : |e k ω| ≤ 1 := by
    dsimp only [e]
    by_cases hk : 0 ≤ Z ω t 0
    · rw [ite_eq_left hk, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [hk]
    · rw [ite_eq_right hk]
      simp
  have he_meas (k : ℕ) : Measurable (e k) := by
    dsimp only [e]
    refine Measurable.ite (measurableSet_le measurable_const hZmeasT) ?_ measurable_const
    exact (measurable_const.mul hZmeasT).exp
  have he_int (k : ℕ) : Integrable (fun ω ↦ p.coeff k * e k ω) P := by
    refine Integrable.of_bound ((measurable_const.mul (he_meas k)).aestronglyMeasurable)
      (|p.coeff k|) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he_bound k ω)
  have hstep1 : P[fun ω ↦ p.eval (encode (Z ω t 0) : ℝ) | F s] =ᵐ[P]
      P[fun ω ↦ ∑ k ∈ p.support, p.coeff k * e k ω | F s] :=
    condExp_congr_ae he_ae
  have hsum : P[fun ω ↦ ∑ k ∈ p.support, p.coeff k * e k ω | F s] =ᵐ[P]
      ∑ k ∈ p.support, P[(fun ω ↦ p.coeff k * e k ω) | F s] := by
    simpa only [Finset.sum_fn] using
      condExp_finsetSum (s := p.support) (f := fun k ω ↦ p.coeff k * e k ω)
        (fun k _ => he_int k) (F s)
  have hcond_e (k : ℕ) :
      P[e k | F s] =ᵐ[P]
        fun ω ↦ Real.exp (-((k : ℝ) / (1 + (k : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) * Z ω s 0) :=
    condExp_indicator_exp hz h0 hst k
  have hsmul (k : ℕ) :
      P[(fun ω ↦ p.coeff k * e k ω) | F s] =ᵐ[P]
        fun ω ↦ p.coeff k *
          Real.exp (-((k : ℝ) / (1 + (k : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) * Z ω s 0) := by
    have h1 := condExp_smul (μ := P) (p.coeff k) (e k) (F s)
    have hfun : (p.coeff k • e k) = fun ω ↦ p.coeff k * e k ω := by
      funext ω; simp [smul_eq_mul]
    have hsm : (p.coeff k • P[e k | F s]) = fun ω ↦ p.coeff k * P[e k | F s] ω := by
      funext ω; simp [smul_eq_mul]
    rw [hfun, hsm] at h1
    filter_upwards [h1, hcond_e k] with ω h1 h2
    rw [h1, h2]
  have hsum_eq : P[fun ω ↦ ∑ k ∈ p.support, p.coeff k * e k ω | F s] =ᵐ[P]
      fun ω ↦ ∑ k ∈ p.support, p.coeff k *
        Real.exp (-((k : ℝ) / (1 + (k : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) * Z ω s 0) := by
    refine hsum.trans ?_
    filter_upwards [(Finset.eventually_all p.support).2 (fun k _ => hsmul k)] with ω hω
    simpa only [Finset.sum_apply] using Finset.sum_congr rfl fun k hk => hω k hk
  have hshift : (fun ω ↦ shiftPoly ((t : ℝ) - (s : ℝ)) p (encode (Z ω s 0))) =ᵐ[P]
      fun ω ↦ ∑ k ∈ p.support, p.coeff k *
        Real.exp (-((k : ℝ) / (1 + (k : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) * Z ω s 0) := by
    filter_upwards [hpos] with ω hω
    exact shiftPoly_apply_encode_of_nonneg ((t : ℝ) - (s : ℝ)) hh p (hω s)
  exact hstep1.trans (hsum_eq.trans hshift.symm)

/-- Uniform conditional tests on the compact interval: for a nonnegative solution of
`dZ = √Z dB`, a continuous test `g` on the unit interval and `ε > 0`, there is a continuous
function `b` on the unit interval which is within `ε` of `g` when `s = t`, approximates the
conditional expectation against the diffusion, and approximates the action of powers of the
Bienaymé kernel uniformly at the grid points `j / n`. -/
theorem exists_continuous_approx_condExp {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hz : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) F P B Z)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) {s t : ℝ≥0} (hst : s ≤ t)
    (g : C(unitInterval, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ b : C(unitInterval, ℝ),
      (s = t → ∀ x, |b x - g x| ≤ ε) ∧
      (∀ᵐ w ∂P, |P[fun ω ↦ g (encode (Z ω t 0)) | F s] w - b (encode (Z w s 0))| ≤ ε) ∧
      ∀ k : ℕ → ℕ, Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 ((t : ℝ) - s)) →
        ∀ᶠ n in atTop, ∀ j : ℕ,
          |(bienaymeKernel ν ^ k n).transitionOp (fun l ↦ g (encode ((l : ℝ) / n))) j -
            b (encode ((j : ℝ) / n))| ≤ ε := by
  have hP : IsProbabilityMeasure P :=
    Kallenberg.Internal.LargeDeviations.isProbabilityMeasure_of_isBrownianVec hz.isFiltrationBrownianVec.isBrownianVec
  let F0 : ℝ → ℝ := fun x ↦ g (Set.projIcc 0 1 zero_le_one x)
  have hF0_cont : ContinuousOn F0 (Set.Icc (0 : ℝ) 1) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 F0 hF0_cont (ε / 3) (by linarith)
  have hp_approx : ∀ y : unitInterval, |p.eval (y : ℝ) - g y| < ε / 3 := by
    intro y
    have hF0y : F0 (y : ℝ) = g y := by
      simp [F0, Set.projIcc_val]
    rw [← hF0y]
    exact hp (y : ℝ) y.2
  let b : C(unitInterval, ℝ) := shiftPoly ((t : ℝ) - (s : ℝ)) p
  have hts_nonneg : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hst_eq x
    have hzero : (t : ℝ) - (s : ℝ) = 0 := by
      have : (s : ℝ) = (t : ℝ) := by exact_mod_cast hst_eq
      linarith
    have hbx : b x = p.eval (x : ℝ) := by
      dsimp only [b]
      rw [hzero]
      exact shiftPoly_zero_apply p x
    rw [hbx]
    exact le_trans (le_of_lt (hp_approx x)) (by linarith)
  · have hpos := Kallenberg.Internal.FunctionalConvergence.ae_forall_nonneg_of_isSDESolution_sqrt hz h0
    have hg_meas : AEStronglyMeasurable (fun ω ↦ g (encode (Z ω t 0))) P :=
      (g.continuous.measurable.comp
        (continuous_encode.measurable.comp (measurable_eval_solution hz t))).aestronglyMeasurable
    have hp_eval_cont : Continuous (fun y : unitInterval ↦ p.eval (y : ℝ)) :=
      p.continuous.comp continuous_subtype_val
    have hp_meas : AEStronglyMeasurable (fun ω ↦ p.eval (encode (Z ω t 0) : ℝ)) P :=
      (hp_eval_cont.measurable.comp
        (continuous_encode.measurable.comp (measurable_eval_solution hz t))).aestronglyMeasurable
    have hg_int : Integrable (fun ω ↦ g (encode (Z ω t 0))) P := by
      refine Integrable.of_bound hg_meas ‖g‖ (Eventually.of_forall fun ω ↦ ?_)
      have := g.norm_coe_le_norm (encode (Z ω t 0))
      simpa [Real.norm_eq_abs] using this
    have hp_int : Integrable (fun ω ↦ p.eval (encode (Z ω t 0) : ℝ)) P := by
      refine Integrable.of_bound hp_meas (∑ d ∈ p.support, |p.coeff d|) (Eventually.of_forall fun ω ↦ ?_)
      have := abs_eval_le_sum_coeff p (encode (Z ω t 0)).2.1 (encode (Z ω t 0)).2.2
      simpa [Real.norm_eq_abs] using this
    have hcond_approx : ∀ᵐ ω ∂P,
        |P[fun ω ↦ g (encode (Z ω t 0)) | F s] ω -
          P[fun ω ↦ p.eval (encode (Z ω t 0) : ℝ) | F s] ω| ≤ ε / 3 := by
      refine abs_condExp_sub_ae_le (F s) hg_int hp_int (Eventually.of_forall fun ω ↦ ?_)
      have := hp_approx (encode (Z ω t 0))
      rw [abs_sub_comm] at this
      exact le_of_lt this
    have hp_cond : P[fun ω ↦ p.eval (encode (Z ω t 0) : ℝ) | F s] =ᵐ[P]
        fun ω ↦ b (encode (Z ω s 0)) := by
      have := condExp_eval_encode hz h0 hst p
      simpa only [b] using this
    filter_upwards [hcond_approx, hp_cond] with w h1 h2
    rw [h2] at h1
    exact le_trans h1 (by linarith)
  · intro k hk
    let C : ℝ := ∑ d ∈ p.support, |p.coeff d|
    let Q : ℝ := C + 1
    have hQ_pos : 0 < Q := by
      have hC : 0 ≤ C := Finset.sum_nonneg fun d _ => abs_nonneg _
      dsimp only [Q]
      linarith
    let δ : ℝ := (2 * ε / 3) / Q
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      positivity
    have h_each (d : ℕ) (hd : 0 < d) :
        ∀ᶠ n in atTop, ∀ j : ℕ,
          |(bienaymeKernel ν ^ k n).transitionOp
              (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
            Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
              ((j : ℝ) / n))| ≤ δ := by
      have hpow := BranchGenerator.powers hm hv (a := (d : ℝ)) (by exact_mod_cast hd) hts_nonneg hk
      have hconv := Metric.tendstoUniformly_iff.mp hpow δ hδ_pos
      filter_upwards [hconv] with n hn j
      have hfun : (fun l : ℕ ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) =
          fun l : ℕ ↦ Real.exp (-(d : ℝ) * ((l : ℝ) / n)) := by
        funext l
        exact encode_pow_of_nonneg (div_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg n)) d
      rw [hfun]
      simpa [Real.dist_eq, abs_sub_comm] using le_of_lt (hn j)
    have h_zero (n j : ℕ) :
        |(bienaymeKernel ν ^ k n).transitionOp
            (fun l : ℕ ↦ (encode ((l : ℝ) / n) : ℝ) ^ 0) j -
          Real.exp ((-(((0 : ℕ) : ℝ) / (1 + ((0 : ℕ) : ℝ) * ((t : ℝ) - (s : ℝ)) / 2))) *
            ((j : ℝ) / n))| ≤ δ := by
      have hones : (fun l : ℕ ↦ (encode ((l : ℝ) / n) : ℝ) ^ 0) = fun _ ↦ (1 : ℝ) := by
        funext l; simp
      rw [hones, Kernel.transitionOp]
      simp [probReal_univ, hδ_pos.le]
    have h_poly_expand (n j : ℕ) :
        (bienaymeKernel ν ^ k n).transitionOp
            (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j -
          b (encode ((j : ℝ) / n)) =
        ∑ d ∈ p.support, p.coeff d *
          ((bienaymeKernel ν ^ k n).transitionOp
              (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
            Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
              ((j : ℝ) / n))) := by
      dsimp only [b]
      rw [transitionOp_eval_encode (κ := bienaymeKernel ν ^ k n) p n j,
        shiftPoly_apply_encode_at_div ((t : ℝ) - (s : ℝ)) hts_nonneg p j n,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have h_poly_bound (n j : ℕ)
        (hn : ∀ d ∈ p.support,
          |(bienaymeKernel ν ^ k n).transitionOp
              (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
            Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
              ((j : ℝ) / n))| ≤ δ) :
        |(bienaymeKernel ν ^ k n).transitionOp
            (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j -
          b (encode ((j : ℝ) / n))| ≤ C * δ := by
      rw [h_poly_expand n j]
      calc |∑ d ∈ p.support, p.coeff d *
              ((bienaymeKernel ν ^ k n).transitionOp
                  (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
                Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
                  ((j : ℝ) / n)))|
            ≤ ∑ d ∈ p.support, |p.coeff d *
                ((bienaymeKernel ν ^ k n).transitionOp
                    (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
                  Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
                    ((j : ℝ) / n)))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d ∈ p.support, |p.coeff d| *
                |(bienaymeKernel ν ^ k n).transitionOp
                    (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
                  Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
                    ((j : ℝ) / n))| := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [abs_mul]
        _ ≤ ∑ d ∈ p.support, |p.coeff d| * δ := by
              refine Finset.sum_le_sum fun d hd => ?_
              exact mul_le_mul_of_nonneg_left (hn d hd) (abs_nonneg _)
        _ = C * δ := by
              dsimp only [C]
              rw [Finset.sum_mul]
    have hCδ : C * δ < 2 * ε / 3 := by
      have hC_lt_Q : C < Q := by
        dsimp only [Q]
        linarith
      have := mul_lt_mul_of_pos_right hC_lt_Q hδ_pos
      have hQδ : Q * δ = 2 * ε / 3 := by
        dsimp only [δ]
        field_simp [hQ_pos.ne']
      rwa [hQδ] at this
    have h_support_event :
        ∀ᶠ n in atTop, ∀ d ∈ p.support, ∀ j : ℕ,
          |(bienaymeKernel ν ^ k n).transitionOp
              (fun l ↦ (encode ((l : ℝ) / n) : ℝ) ^ d) j -
            Real.exp (-((d : ℝ) / (1 + (d : ℝ) * ((t : ℝ) - (s : ℝ)) / 2)) *
              ((j : ℝ) / n))| ≤ δ := by
      rw [Finset.eventually_all p.support]
      intro d hd
      by_cases hd0 : d = 0
      · subst d
        filter_upwards with n j
        exact h_zero n j
      · exact h_each d (Nat.pos_of_ne_zero hd0)
    have h_kernel_contraction (n j : ℕ) :
        |(bienaymeKernel ν ^ k n).transitionOp (fun l ↦ g (encode ((l : ℝ) / n))) j -
          (bienaymeKernel ν ^ k n).transitionOp
            (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j| ≤ ε / 3 := by
      refine abs_transitionOp_sub_le
        (κ := bienaymeKernel ν ^ k n) (f := fun l ↦ g (encode ((l : ℝ) / n)))
        (h := fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ))
        (c := ε / 3) (C := C) ?_ ?_ j
      · intro l
        dsimp only [C]
        exact abs_eval_le_sum_coeff p (encode ((l : ℝ) / n)).2.1 (encode ((l : ℝ) / n)).2.2
      · intro l
        have := hp_approx (encode ((l : ℝ) / n))
        rw [abs_sub_comm] at this
        exact le_of_lt this
    filter_upwards [h_support_event] with n hn j
    have hpoly : |(bienaymeKernel ν ^ k n).transitionOp
          (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j -
        b (encode ((j : ℝ) / n))| ≤ 2 * ε / 3 :=
      le_trans (h_poly_bound n j (fun d hd => hn d hd j)) hCδ.le
    have hcont := h_kernel_contraction n j
    have hsplit : (bienaymeKernel ν ^ k n).transitionOp (fun l ↦ g (encode ((l : ℝ) / n))) j -
        b (encode ((j : ℝ) / n)) =
        ((bienaymeKernel ν ^ k n).transitionOp (fun l ↦ g (encode ((l : ℝ) / n))) j -
         (bienaymeKernel ν ^ k n).transitionOp
            (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j) +
        ((bienaymeKernel ν ^ k n).transitionOp
            (fun l ↦ p.eval (encode ((l : ℝ) / n) : ℝ)) j -
         b (encode ((j : ℝ) / n))) := by ring
    rw [hsplit]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ ε / 3 + 2 * ε / 3 := add_le_add hcont hpoly
      _ = ε := by ring

end Kallenberg.Internal.FunctionalConvergence.BranchTests
