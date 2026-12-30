/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions

/-! # Definitions: finite point measures and factorial measures

[kallenberg2021], 2.20. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-! ### Definitions -/

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 2.20: the class of the bounded point measures, as finite sums of
Dirac masses `∑ i, δ_{σ i}`. The points `σ i` can be repeated, and the sum can be empty. If `S` is a
Borel space, these are the measures whose values are nonnegative integers, see
`Kallenberg.isFinitePointMeasure_iff_isFiniteIntegerValued`. -/
def IsFinitePointMeasure (μ : Measure S) : Prop :=
  ∃ (k : ℕ) (σ : Fin k → S), μ = ∑ i, dirac (σ i)

open Classical in
/-- [kallenberg2021], Lemma 2.20: the factorial measure `μ^(n)` on `S^n` of a point measure `μ`,
computed with some enumeration of the points of `μ`, counted with their multiplicity. It does not
depend on the enumeration, see `Kallenberg.factorialMeasure_sum_dirac`. The measure `μ` need not be
bounded. If `μ` is not a countable sum of Dirac masses, the value is `0`. -/
noncomputable def factorialMeasure (μ : Measure S) (n : ℕ) : Measure (Fin n → S) :=
  if h : ∃ (N : Set ℕ) (σ : N → S), μ = Measure.sum fun i ↦ dirac (σ i) then factorialOfAtoms h.choose_spec.choose n else 0

end MeasureTheory.Measure
