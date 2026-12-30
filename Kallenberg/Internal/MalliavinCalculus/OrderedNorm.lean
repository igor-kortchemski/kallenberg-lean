/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.MalliavinCalculus.OrderChambers
public import Kallenberg.Internal.MalliavinCalculus.ProcessSeries
-- `import all` for the private `tensorOfKernel_congr_ae`
import all Kallenberg.Internal.MalliavinCalculus.ProcessSeries
import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
import Kallenberg.Internal.MalliavinCalculus.KernelNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Auxiliary results: Order two and the factorial norm

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

/-- Check of `orderedKernel`: in order two, `f̂(s, t) = f(s, t) + f(t, s)` if `s < t`, and `0`
otherwise. -/
theorem orderedKernel_two {T : Type*} [Preorder T] [DecidableLT T] (f : (Fin 2 → T) → ℝ) (s t : T) :
    orderedKernel f ![s, t] = if s < t then f ![s, t] + f ![t, s] else 0 := by
  by_cases hst : s < t
  · rw [orderedKernel, Set.indicator_of_mem (by simpa using hst), ite_eq_left hst]
    unfold symmetrizedKernel
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    have h1 : (![s, t] : Fin 2 → T) ∘ (1 : Equiv.Perm (Fin 2)) = ![s, t] := rfl
    have h2 : (![s, t] : Fin 2 → T) ∘ Equiv.swap 0 1 = ![t, s] := by
      funext i
      fin_cases i <;> simp
    rw [h1, h2]
    ring_nf
  · rw [orderedKernel, Set.indicator_of_notMem (by
      intro hmem
      exact hst (by simpa using hmem)), ite_eq_right hst]

/-- The symmetrization of a kernel is invariant under permuting the variables. -/
private lemma symmetrizedKernel_comp {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ} (p : Equiv.Perm (Fin n))
    (x : Fin n → ℝ≥0) :
    symmetrizedKernel f (x ∘ p) = symmetrizedKernel f x := by
  unfold symmetrizedKernel
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft p) (fun q : Equiv.Perm (Fin n) ↦ f (x ∘ q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1

/-- The symmetrization of the ordered kernel equals the symmetrization of the original kernel
almost everywhere. -/
private lemma symmetrizedKernel_orderedKernel_ae_eq {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ} :
    symmetrizedKernel (orderedKernel f) =ᵐ[Measure.pi fun _ : Fin n ↦ lebesgueNNReal]
      symmetrizedKernel f := by
  filter_upwards [OrderChambers.partition (n := n)] with x hx
  obtain ⟨p₀, hp₀, huniq⟩ := hx
  have hsum : ∑ p : Equiv.Perm (Fin n), orderedKernel f (x ∘ p) =
      (n.factorial : ℝ) * symmetrizedKernel f x := by
    rw [Finset.sum_eq_single p₀]
    · unfold orderedKernel
      rw [Set.indicator_of_mem hp₀, symmetrizedKernel_comp p₀ x]
    · intro p _ hp
      have hnot : x ∘ p ∉ {x : Fin n → ℝ≥0 | StrictMono x} := by
        intro hmem
        exact hp (huniq p hmem)
      unfold orderedKernel
      rw [Set.indicator_of_notMem hnot]
    · intro h
      exact absurd (Finset.mem_univ p₀) h
  change (n.factorial : ℝ)⁻¹ * (∑ p : Equiv.Perm (Fin n), orderedKernel f (x ∘ p)) =
    symmetrizedKernel f x
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- Almost everywhere, the sum of the squared ordered kernel over all permutations of the
variables is `n!²` times the square of the symmetrized kernel. -/
private lemma sum_sq_orderedKernel_ae_eq {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ} :
    (fun x : Fin n → ℝ≥0 => ∑ p : Equiv.Perm (Fin n), orderedKernel f (x ∘ p) ^ 2)
      =ᵐ[Measure.pi fun _ : Fin n ↦ lebesgueNNReal]
    fun x : Fin n → ℝ≥0 => (n.factorial : ℝ) ^ 2 * symmetrizedKernel f x ^ 2 := by
  filter_upwards [OrderChambers.partition (n := n)] with x hx
  obtain ⟨p₀, hp₀, huniq⟩ := hx
  rw [Finset.sum_eq_single p₀]
  · unfold orderedKernel
    rw [Set.indicator_of_mem hp₀, symmetrizedKernel_comp p₀ x]
    ring
  · intro p _ hp
    have hnot : x ∘ p ∉ {x : Fin n → ℝ≥0 | StrictMono x} := by
      intro hmem
      exact hp (huniq p hmem)
    unfold orderedKernel
    rw [Set.indicator_of_notMem hnot]
    simp
  · intro h
    exact absurd (Finset.mem_univ p₀) h

/-- Check of `orderedKernel`, and [kallenberg2021], end of the proof of Theorem 19.16: for `f` in
`L²(λⁿ)`, the kernel `f̂` is in `L²(λⁿ)`, it has the same symmetrization as `f` almost everywhere,
hence the same multiple integral, and `‖f̂‖² = n! ‖f̃‖²`. -/
theorem memLp_orderedKernel_and_symmetrizedKernel_ae_eq {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal)) :
    MemLp (orderedKernel f) 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal) ∧
      symmetrizedKernel (orderedKernel f) =ᵐ[Measure.pi fun _ : Fin n ↦ lebesgueNNReal] symmetrizedKernel f ∧
      ∫ x, orderedKernel f x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ lebesgueNNReal) =
        n.factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ lebesgueNNReal) := by
  let μ : Measure (Fin n → ℝ≥0) := Measure.pi fun _ : Fin n ↦ lebesgueNNReal
  have hG : MemLp (symmetrizedKernel f) 2 μ := KernelPermutation.average_mem hf
  have hH : MemLp (orderedKernel f) 2 μ := by
    have hm : NullMeasurableSet {x : Fin n → ℝ≥0 | StrictMono x} μ :=
      (OrderChambers.open_simplex n).measurableSet.nullMeasurableSet
    unfold orderedKernel
    exact MemLp.indicator hm (hG.const_mul (n.factorial : ℝ))
  refine ⟨hH, ?_, ?_⟩
  · exact symmetrizedKernel_orderedKernel_ae_eq
  · have hint_p (p : Equiv.Perm (Fin n)) :
        ∫ x, orderedKernel f (x ∘ p) ^ 2 ∂μ = ∫ x, orderedKernel f x ^ 2 ∂μ := by
      rw [← KernelNorm.lp_norm_sq (KernelPermutation.perm hH p).1,
        ← KernelNorm.lp_norm_sq hH, Lp.norm_toLp, Lp.norm_toLp,
        (KernelPermutation.perm hH p).2]
    have hEq1 : (n.factorial : ℝ) * ∫ x, orderedKernel f x ^ 2 ∂μ =
        (n.factorial : ℝ) ^ 2 * ∫ x, symmetrizedKernel f x ^ 2 ∂μ := by
      calc
        (n.factorial : ℝ) * ∫ x, orderedKernel f x ^ 2 ∂μ
            = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∫ x, orderedKernel f x ^ 2 ∂μ := by
              rw [Fintype.card_perm, Fintype.card_fin]
        _ = ∑ p : Equiv.Perm (Fin n), ∫ x, orderedKernel f x ^ 2 ∂μ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ p : Equiv.Perm (Fin n), ∫ x, orderedKernel f (x ∘ p) ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun p _ => (hint_p p).symm
        _ = ∫ x, ∑ p : Equiv.Perm (Fin n), orderedKernel f (x ∘ p) ^ 2 ∂μ := by
              rw [integral_finsetSum]
              exact fun p _ => MemLp.integrable_sq (KernelPermutation.perm hH p).1
        _ = ∫ x, (n.factorial : ℝ) ^ 2 * symmetrizedKernel f x ^ 2 ∂μ :=
              integral_congr_ae sum_sq_orderedKernel_ae_eq
        _ = (n.factorial : ℝ) ^ 2 * ∫ x, symmetrizedKernel f x ^ 2 ∂μ :=
              integral_const_mul _ _
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    refine mul_left_cancel₀ hfac ?_
    rw [hEq1, pow_two, mul_assoc]

namespace OrderedNorm

/-- The multiple Wiener–Itô integral of the ordered kernel `f̂` equals that of `f` for `f` in
`L²(λⁿ)`. -/
theorem integral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ}
    (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal)) :
    hζ.kernelIntegral (orderedKernel f) = hζ.kernelIntegral f := by
  let μ : Measure (Fin n → ℝ≥0) := Measure.pi fun _ : Fin n ↦ lebesgueNNReal
  have hH : MemLp (orderedKernel f) 2 μ :=
    (memLp_orderedKernel_and_symmetrizedKernel_ae_eq hf).1
  have hGs : MemLp (symmetrizedKernel (orderedKernel f)) 2 μ :=
    KernelPermutation.average_mem hH
  have hG : MemLp (symmetrizedKernel f) 2 μ :=
    KernelPermutation.average_mem hf
  have hae : symmetrizedKernel (orderedKernel f) =ᵐ[μ] symmetrizedKernel f :=
    (memLp_orderedKernel_and_symmetrizedKernel_ae_eq hf).2.1
  have hten : tensorOfKernel lebesgueNNReal (symmetrizedKernel (orderedKernel f)) =
      tensorOfKernel lebesgueNNReal (symmetrizedKernel f) :=
    tensorOfKernel_congr_ae hGs hG hae
  calc
    hζ.kernelIntegral (orderedKernel f)
        = hζ.kernelIntegral (symmetrizedKernel (orderedKernel f)) :=
          (Kallenberg.Internal.MalliavinCalculus.kernelIntegral_symmetrizedKernel hζ hH).1.symm
    _ = hζ.kernelIntegral (symmetrizedKernel f) := by
          unfold IsIsonormal.kernelIntegral
          rw [hten]
    _ = hζ.kernelIntegral f :=
          (Kallenberg.Internal.MalliavinCalculus.kernelIntegral_symmetrizedKernel hζ hf).1

end OrderedNorm

end Kallenberg.Internal.MalliavinCalculus
