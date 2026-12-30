/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonBoundedness
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonCounterexample
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.FixedSiteLaw
public import Kallenberg.Internal.PointProcesses.FixedSitesCountable
public import Kallenberg.Internal.PointProcesses.IdentDistribExtendedPoisson

/-! # Auxiliary results

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.MarkedPoisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PointProcesses

/-- [kallenberg2021], before Theorem 15.10: a measure on `S × T` is the intensity of an extended
Poisson process if and only if it is finite on bounded sets and has mass at most one on every
fibre. -/
theorem exists_isExtendedPoissonProcess_iff {S : Type u} {T : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {μ : Measure (S × T)} :
    (∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure (S × T)),
      IsProbabilityMeasure P ∧ IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ) ↔
      μ.IsBoundedlyFinite ∧ ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1 := by
  constructor
  · rintro ⟨Ω, m, P, ξ, hprob, hExt, hbind⟩
    let _ : MeasurableSpace Ω := m
    let _ : IsProbabilityMeasure P := hprob
    have h := isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hExt
    exact ⟨by rw [← hbind]; exact h.1, fun s => by rw [← hbind]; exact h.2 s⟩
  · rintro ⟨hμbf, hμfib⟩
    exact exists_isExtendedPoissonProcess_of_isBoundedlyFinite_and_fibre_le_one hμbf hμfib

end Kallenberg.Internal.PointProcesses
