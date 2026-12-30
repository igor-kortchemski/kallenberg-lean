/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
import all Kallenberg.Internal.WienerChaos.RawIntegrals
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Auxiliary results: Polynomial generators and coordinate powers

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluation of a one-variable polynomial of degree at most `n` lies in the order-`n`
polynomial chaos. -/
private lemma mem_polynomialChaos_eval {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    (h : H) (q : Polynomial ℝ) (hq : q.natDegree ≤ n) :
    ∃ X ∈ polynomialChaos ζ P n, X =ᵐ[P] fun ω ↦ q.eval (ζ h ω) := by
  let hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let p : MvPolynomial (Fin 1) ℝ :=
    ∑ i ∈ Finset.range (n + 1), MvPolynomial.C (q.coeff i) * MvPolynomial.X (0 : Fin 1) ^ i
  have hp : p.totalDegree ≤ n := by
    dsimp [p]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    calc
      (MvPolynomial.C (q.coeff i) * MvPolynomial.X (0 : Fin 1) ^ i).totalDegree
          ≤ (MvPolynomial.C (q.coeff i) : MvPolynomial (Fin 1) ℝ).totalDegree +
            (MvPolynomial.X (0 : Fin 1) ^ i : MvPolynomial (Fin 1) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = i := by simp
      _ ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hPow (i : ℕ) : MemLp (fun ω ↦ ζ h ω ^ i) 2 P := by
    have hG : HasGaussianLaw (ζ h) P := hζ.isGaussianProcess.hasGaussianLaw_eval h
    have hmoment : MemLp (ζ h) (i * 2 : ℕ) P := hG.memLp (p := (i * 2 : ℕ)) (by finiteness)
    have hint : Integrable (fun ω ↦ ‖ζ h ω‖ ^ (i * 2)) P := hmoment.integrable_norm_pow'
    rw [memLp_two_iff_integrable_sq_norm (hG.aemeasurable.pow_const i).aestronglyMeasurable]
    simpa only [norm_pow, ← pow_mul] using hint
  have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range (n + 1), q.coeff i * ζ h ω ^ i) 2 P := by
    apply memLp_finsetSum
    intro i hi
    exact (hPow i).const_mul (q.coeff i)
  let X : Lp ℝ 2 P := hsum.toLp _
  have hX : X =ᵐ[P] fun ω ↦ p.eval (fun i ↦ ζ ((fun _ : Fin 1 ↦ h) i) ω) := by
    apply hsum.coeFn_toLp.trans
    filter_upwards [] with ω
    simp [p]
  refine ⟨X, ?_, ?_⟩
  · apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, fun _ ↦ h, p, hp, hX⟩
  · apply hsum.coeFn_toLp.trans
    filter_upwards [] with ω
    exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) (ζ h ω)).symm

/-- Check of `polynomialChaos`: a one-variable Hermite polynomial of any coordinate lies in the
polynomial chaos of the same order. -/
theorem mem_polynomialChaos_hermiteReal {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} (h : H) :
    ∃ X ∈ polynomialChaos ζ P n, X =ᵐ[P] fun ω ↦ (Polynomial.hermiteReal n).eval (ζ h ω) := by
  apply mem_polynomialChaos_eval hζ h (Polynomial.hermiteReal n)
  calc
    (Polynomial.hermiteReal n).natDegree ≤ (Polynomial.hermite n).natDegree :=
      Polynomial.natDegree_map_le
    _ = n := Polynomial.natDegree_hermite

namespace HermiteMember

/-- Every coordinate power has a representative in the corresponding isonormal polynomial chaos. -/
theorem power {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (h : H) (n : ℕ) :
    ∃ X : IsonormalL2 ζ P, X ∈ isonormalPolynomialChaos ζ P n ∧
      (X : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ ζ h ω ^ n := by
  obtain ⟨X, hXmem, hX⟩ := mem_polynomialChaos_eval hζ h (n := n) (Polynomial.X ^ n) (by simp)
  have hraw : Measurable[processMeasurableSpace ζ] (ζ h) :=
    measurable_coordinate (ξ := ζ) h
  have hXlp : X ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact AEStronglyMeasurable.congr
      (hraw.pow_const n).stronglyMeasurable.aestronglyMeasurable
      (by simpa using hX.symm)
  refine ⟨⟨X, hXlp⟩, hXmem, ?_⟩
  simpa using hX

end HermiteMember
end Kallenberg.Internal.WienerChaos
