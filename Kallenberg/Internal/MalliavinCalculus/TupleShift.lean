/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.MalliavinCalculus.KernelSections
import all Kallenberg.Internal.MalliavinCalculus.KernelSections -- private `KernelSections.measurePreserving_unsnoc`
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Moving a time between two tuples

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegralChecks`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

local notation "L" => lebesgueNNReal
local notation "πₗ" => (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ lebesgueNNReal)

namespace TupleShift

/-- Inserting a coordinate at the left of a finite tuple preserves the product measures. -/
theorem join (r : ℕ) :
    MeasurePreserving
      (fun p : (Fin r → ℝ≥0) × ℝ≥0 ↦
        (Fin.cons (α := fun _ : Fin (r + 1) ↦ ℝ≥0) p.2 p.1))
      ((πₗ r).prod L) (πₗ (r + 1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ lebesgueNNReal) 0).symm
  have hcomp := h.comp (Measure.measurePreserving_swap (μ := πₗ r) (ν := L))
  convert hcomp using 1
  funext p
  change Fin.cons (α := fun _ : Fin (r + 1) ↦ ℝ≥0) p.2 p.1 =
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ≥0) 0).symm (p.2, p.1)
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact (Fin.insertNth_zero' p.2 p.1).symm

/-- Removing the first coordinate of a finite tuple preserves the product measures. -/
theorem split (r : ℕ) :
    MeasurePreserving
      (fun z : Fin (r + 1) → ℝ≥0 ↦ (Fin.tail z, z 0))
      (πₗ (r + 1)) ((πₗ r).prod L) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ lebesgueNNReal) 0
  have hcomp := (Measure.measurePreserving_swap (μ := L) (ν := πₗ r)).comp h
  convert hcomp using 1
  funext z
  change (Fin.tail z, z 0) =
    Prod.swap ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ≥0) 0) z)
  rw [MeasurableEquiv.piFinSuccAbove_apply]
  refine Prod.ext ?_ rfl
  exact (Fin.removeNth_zero (α := fun _ : Fin (r + 1) ↦ ℝ≥0) z).symm

/-- Inserting the last coordinate of the second tuple at the left of the first tuple, and
removing it from the second tuple, preserves the product measures of tuples of times. -/
theorem move (r k : ℕ) :
    MeasurePreserving
      (fun p : (Fin r → ℝ≥0) × (Fin (k + 1) → ℝ≥0) ↦
        ((Fin.cons (α := fun _ : Fin (r + 1) ↦ ℝ≥0) (p.2 (Fin.last k)) p.1),
          (Fin.init (α := fun _ : Fin (k + 1) ↦ ℝ≥0) p.2)))
      ((πₗ r).prod (πₗ (k + 1)))
      ((πₗ (r + 1)).prod (πₗ k)) := by
  have h₁ := (MeasurePreserving.id (πₗ r)).prod (KernelSections.measurePreserving_unsnoc L k)
  have h₂ := (measurePreserving_prodAssoc (πₗ r) L (πₗ k)).symm
  have h₃ := (join r).prod (MeasurePreserving.id (πₗ k))
  have h := h₃.comp (h₂.comp h₁)
  convert h using 1
  funext p
  rfl

end TupleShift

end Kallenberg.Internal.MalliavinCalculus
