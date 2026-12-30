/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.MalliavinCalculus.LastSlot
-- `import all` for the private `measure_tie_eq_zero`
import all Kallenberg.Internal.MalliavinCalculus.LastSlot
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Basic
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Unique ordering away from ties

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

/-- The strictly increasing tuples in `ℝ≥0^n` form an open set of the product topology. -/
theorem OrderChambers.open_simplex (n : ℕ) : IsOpen {x : Fin n → ℝ≥0 | StrictMono x} := by
  let ι := {p : Fin n × Fin n // p.1 < p.2}
  have h : {x : Fin n → ℝ≥0 | StrictMono x} =
      ⋂ p : ι, {x : Fin n → ℝ≥0 | x p.1.1 < x p.1.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx p
      exact hx p.2
    · intro hx i j hij
      exact hx ⟨(i, j), hij⟩
  rw [h]
  refine isOpen_iInter_of_finite fun p => ?_
  exact isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- Every injective tuple of nonnegative reals admits a unique permutation making it strictly
increasing. -/
theorem OrderChambers.chambers {n : ℕ} (x : Fin n → ℝ≥0) (hx : Function.Injective x) :
    ∃! p : Equiv.Perm (Fin n), StrictMono (x ∘ p) := by
  refine ⟨Tuple.sort x, ?_, ?_⟩
  · exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  · intro p hp
    have heq : x ∘ p = x ∘ Tuple.sort x :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hp.monotone
    refine Equiv.ext fun i => ?_
    exact hx (congrFun heq i)

/-- Almost every tuple for product Lebesgue measure on `ℝ≥0^n` is injective. -/
private theorem OrderChambers.ae_injective (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ lebesgueNNReal), Function.Injective x := by
  cases n with
  | zero =>
      filter_upwards with x i j _
      exact Fin.elim0 i
  | succ m =>
      classical
      have : SigmaFinite (lebesgueNNReal : Measure ℝ≥0) :=
        Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
      have hμ_sing : ∀ s : ℝ≥0, lebesgueNNReal {s} = 0 :=
        fun s => Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s
      have hties : ∀ᵐ x ∂Measure.pi (fun _ : Fin (m + 1) ↦ lebesgueNNReal),
          ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, x p.1.1 ≠ x p.1.2 := by
        rw [MeasureTheory.ae_all_iff]
        intro p
        have hzero : Measure.pi (fun _ : Fin (m + 1) ↦ lebesgueNNReal)
            {x | x p.1.1 = x p.1.2} = 0 :=
          measure_tie_eq_zero hμ_sing p.2
        rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at hzero
        filter_upwards [hzero] with x hx
        exact hx
      filter_upwards [hties] with x hx i j hij
      by_contra hne
      exact hx ⟨(i, j), hne⟩ hij

/-- Almost every tuple for product Lebesgue measure on `ℝ≥0^n` admits a unique permutation
making it strictly increasing. -/
theorem OrderChambers.partition (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ lebesgueNNReal),
      ∃! p : Equiv.Perm (Fin n), StrictMono (x ∘ p) := by
  filter_upwards [OrderChambers.ae_injective n] with x hx
  exact OrderChambers.chambers x hx

end Kallenberg.Internal.MalliavinCalculus
