/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.ChaosTests
import all Kallenberg.Internal.MalliavinCalculus.ChaosTests -- private pairings with the derivatives of integrals
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
import all Kallenberg.Internal.MalliavinCalculus.TensorGradient -- private `derivative_linear`, `derivative_closed`
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Auxiliary results: The energy criterion and gradient sum

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. A
variable of `L²(ζ)` has a derivative if and only if its energy series converges, and the derivative
is then the sum of the derivatives of the chaos projections. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

section Pairings

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ}

/-- The derivative of a variable, paired with the derivative of a chaos projection of another one.
-/
private theorem GradientSeries.inner_derivative (hζ : IsIsonormal ζ P) {x y : Lp ℝ 2 P} {U W : Lp H 2 P} {n : ℕ}
    (hU : HasMalliavinDerivative ζ P 2 x U) (hW : HasMalliavinDerivative ζ P 2 (chaosProjection hζ n y) W) :
    inner ℝ U W = (n : ℝ) * inner ℝ x (chaosProjection hζ n y) := by
  obtain ⟨f, hf⟩ := ChaosTests.exists_kernel hζ n y
  rw [hf] at hW ⊢
  exact (ChaosTests.tests_of_derivative hζ hU).gradient f hW

/-- The energy of the derivative of a chaos projection. -/
private theorem GradientSeries.norm_sq (hζ : IsIsonormal ζ P) {x : Lp ℝ 2 P} {W : Lp H 2 P} {n : ℕ}
    (hW : HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) W) :
    ‖W‖ ^ 2 = (n : ℝ) * ‖chaosProjection hζ n x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_derivative hζ hW hW, real_inner_self_eq_norm_sq]

/-- The derivatives of two chaos projections of different orders are orthogonal. -/
private theorem GradientSeries.inner_eq_zero (hζ : IsIsonormal ζ P) {x y : Lp ℝ 2 P} {V W : Lp H 2 P} {j k : ℕ}
    (hV : HasMalliavinDerivative ζ P 2 (chaosProjection hζ j x) V)
    (hW : HasMalliavinDerivative ζ P 2 (chaosProjection hζ k y) W) (hjk : j ≠ k) : inner ℝ V W = 0 := by
  obtain ⟨f, hf⟩ := ChaosTests.exists_kernel hζ j x
  obtain ⟨g, hg⟩ := ChaosTests.exists_kernel hζ k y
  rw [inner_derivative hζ hV hW, hf, hg, multipleWienerItoIntegral_orthogonal hζ f g hjk, mul_zero]

/-- If the energy series converges, the variable has a derivative. -/
private theorem GradientSeries.exists_of_summable (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) {V : ℕ → Lp H 2 P}
    (hV : ∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n (ξ : Lp ℝ 2 P)) (V n))
    (hs : Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) :
    ∃ W : Lp H 2 P, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) W := by
  have hfam : OrthogonalFamily ℝ (fun n ↦ Submodule.span ℝ {V n}) fun n ↦ (Submodule.span ℝ {V n}).subtypeₗᵢ := by
    rw [orthogonalFamily_iff_pairwise]
    intro j k hjk
    refine Submodule.isOrtho_span.2 ?_
    rintro _ rfl _ rfl
    exact inner_eq_zero hζ (hV j) (hV k) hjk
  obtain ⟨W, hW⟩ : Summable V :=
    (hfam.summable_iff_norm_sq_summable fun n ↦ ⟨V n, Submodule.mem_span_singleton_self _⟩).2
      (hs.congr fun n ↦ (norm_sq hζ (hV n)).symm)
  have hpartial (N : ℕ) : HasMalliavinDerivative ζ P 2
      (∑ n ∈ Finset.range N, chaosProjection hζ n (ξ : Lp ℝ 2 P) : Lp ℝ 2 P)
      (∑ n ∈ Finset.range N, V n : Lp H 2 P) := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      simpa only [zero_smul, add_zero] using TensorGradient.derivative_linear hζ 0 0 (hV 0) (hV 0)
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simpa only [one_smul] using TensorGradient.derivative_linear hζ 1 1 ih (hV N)
  exact ⟨W, TensorGradient.derivative_closed hζ hpartial (AmbientProjection.series hζ ξ).tendsto_sum_nat
    hW.tendsto_sum_nat⟩

end Pairings

/-- A variable of `L²(ζ)` has a derivative in `L²` if and only if the series `∑ₙ n ‖Jₙ ξ‖²`
converges. Every chaos projection has a derivative, of energy `n ‖Jₙ ξ‖²`. The derivative of the
variable is the sum in `L²(P; H)` of these derivatives, and its energy is the sum of the series. -/
theorem GradientSeries.criterion {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ((∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U) ↔
        Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
      ∃ V : ℕ → Lp H 2 P,
        (∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n (ξ : Lp ℝ 2 P)) (V n)) ∧
        (∀ n, ‖V n‖ ^ 2 = (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
        ∀ U : Lp H 2 P, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U →
          HasSum V U ∧ HasSum (fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) (‖U‖ ^ 2) := by
  choose V hV using fun n ↦ ChaosTests.exists_derivative hζ n (ξ : Lp ℝ 2 P)
  have hsum (U : Lp H 2 P) (hU : HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U) :
      HasSum V U ∧ HasSum (fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) (‖U‖ ^ 2) := by
    have h := ChaosTests.sum hζ ξ U V hU hV
    refine ⟨h, ?_⟩
    have h2 := h.mapL (innerSL ℝ U)
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
    convert h2 using 2 with n
    rw [inner_derivative hζ hU (hV n), ChaosTests.inner_chaosProjection]
  refine ⟨⟨fun ⟨U, hU⟩ ↦ ?_, fun hs ↦ ?_⟩, V, hV, fun n ↦ norm_sq hζ (hV n), hsum⟩
  · exact (hsum _ (hU.congr (ae_eq_refl _) hU.2.1.1.coeFn_toLp.symm)).2.summable
  · obtain ⟨W, hW⟩ := exists_of_summable hζ ξ hV hs
    exact ⟨W, hW⟩

/-- In [kallenberg2021], Corollary 21.8 (i), a variable `ξ` of `L²(ζ)` has an `L²` Malliavin
derivative if and only if `∑ₙ n ‖Jₙ ξ‖²` converges. Every `Jₙ ξ` has a derivative `V n`, with
`E ‖V n‖² = n ‖Jₙ ξ‖²`. For (ii) and (iii), if `U` is the derivative of `ξ`, then `U = ∑ₙ V n` in
`L²(P; H)` and `E ‖U‖² = ∑ₙ n ‖Jₙ ξ‖²`. The term at `n = 0` is zero. Derivatives are taken as
classes in `L²(P; H)`. -/
theorem exists_hasMalliavinDerivative_iff_summable_chaosProjection {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ((∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U) ↔
        Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
      ∃ V : ℕ → Lp H 2 P,
        (∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n (ξ : Lp ℝ 2 P)) (V n)) ∧
        (∀ n, ‖V n‖ ^ 2 = (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) ∧
        ∀ U : Lp H 2 P, HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U →
          HasSum V U ∧ HasSum (fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (ξ : Lp ℝ 2 P)‖ ^ 2) (‖U‖ ^ 2) :=
  GradientSeries.criterion hζ ξ

end Kallenberg.Internal.MalliavinCalculus
