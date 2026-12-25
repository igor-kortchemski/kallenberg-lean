/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Kallenberg.Internal.Process.KolmogorovChentsov

/-! # Auxiliary results: transfer of regularity (4.24)

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4. -/

@[expose] public section

namespace MeasureTheory

/-- A nonempty subset whose trace measurable space is standard Borel admits a measurable
retraction from the ambient measurable space. -/
theorem exists_measurable_retraction {α : Type*} [MeasurableSpace α]
    (s : Set α) [Nonempty s] [StandardBorelSpace s] :
    ∃ r : α → s, Measurable r ∧ ∀ x : s, r x = x := by
  obtain ⟨r, hr, h⟩ :=
    (measurable_id : Measurable[(inferInstance : MeasurableSpace α).comap
      (Subtype.val : s → α)] (id : s → s)).exists_eq_measurable_comp
  exact ⟨r, hr, fun x ↦ (congrFun h x).symm⟩

end MeasureTheory
