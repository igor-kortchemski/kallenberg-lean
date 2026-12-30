/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: checks of the versions of a random measure and of the dissecting classes

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueTopology`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*}

/-! ### Checks of the versions of a measure -/

/-- Check of `Measure.boundedlyFiniteVersion`: it is measurable, and it does not change a measure
that is finite on bounded sets. -/
theorem measurable_boundedlyFiniteVersion_and_coe_eq [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (Measure.boundedlyFiniteVersion : Measure S → BoundedlyFiniteMeasure S) ∧
      ∀ μ : Measure S, μ.IsBoundedlyFinite → (μ.boundedlyFiniteVersion : Measure S) = μ :=
  ⟨measurable_boundedlyFiniteVersion, fun _ hμ ↦ coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ⟩

/-- Check of `Measure.finiteVersion`: it is measurable, and it does not change a finite measure. -/
theorem measurable_finiteVersion_and_coe_eq [MeasurableSpace S] :
    Measurable (Measure.finiteVersion : Measure S → FiniteMeasure S) ∧
      ∀ μ : Measure S, IsFiniteMeasure μ → (μ.finiteVersion : Measure S) = μ :=
  ⟨measurable_finiteVersion, fun _ hμ ↦ coe_finiteVersion_of_isFiniteMeasure hμ⟩

/-! ### Checks of the dissecting classes -/

/-- Check of `IsTopologicallyDissecting`: a semiring of this kind is dissecting in the sense of
Chapter 15. -/
theorem isDissectingSemiring_of_isTopologicallyDissecting [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [Bornology S]
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) : IsDissectingSemiring C := by
  apply isDissectingSemiring_of_topological hC hdis.measurableSet_and_isBounded
  · intro G hG
    obtain ⟨A, hAC, hAc, hGA⟩ := hdis.exists_countable_eq_sUnion G hG
    rw [hGA]
    by_cases hA : A.Nonempty
    · obtain ⟨f, rfl⟩ := hAc.exists_eq_range hA
      refine ⟨f, fun n => hAC (Set.mem_range_self n), ?_⟩
      simp
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact ⟨fun _ => ∅, fun _ => hC.empty_mem, by simp⟩
  · exact hdis.exists_finset_subset_sUnion

/-- Check of `IsTopologicallyDissecting`: the intervals `(a, b]` form a dissecting semiring of the
line. -/
theorem isSetSemiring_and_isTopologicallyDissecting_range_Ioc :
    IsSetSemiring (Set.range fun p : ℝ × ℝ ↦ Set.Ioc p.1 p.2) ∧
      IsTopologicallyDissecting (Set.range fun p : ℝ × ℝ ↦ Set.Ioc p.1 p.2) := by
  have hrange : Set.range (fun p : ℝ × ℝ => Set.Ioc p.1 p.2) =
      {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Set.Ioc u v} := by
    ext s
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      dsimp only
      by_cases huv : u ≤ v
      · exact ⟨u, v, huv, rfl⟩
      · refine ⟨0, 0, le_rfl, ?_⟩
        have hnil : Set.Ioc u v = ∅ := by
          ext x
          simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hx
          exact lt_trans (lt_of_not_ge huv) hx
        rw [hnil]
        ext x
        simp
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨(u, v), rfl⟩
  constructor
  · rw [hrange]
    exact IsSetSemiring.Ioc
  · refine ⟨?_, ?_, ?_⟩
    · rintro B ⟨⟨u, v⟩, rfl⟩
      exact ⟨measurableSet_Ioc, Metric.isBounded_Ioc u v⟩
    · intro G hG
      let A : Set (Set ℝ) :=
        {B | (∃ p : ℚ × ℚ, B = Set.Ioc (p.1 : ℝ) (p.2 : ℝ)) ∧ B ⊆ G}
      refine ⟨A, ?_, ?_, ?_⟩
      · rintro B ⟨⟨p, rfl⟩, hBG⟩
        exact ⟨(p.1, p.2), rfl⟩
      · refine (Set.countable_range
          (fun p : ℚ × ℚ => (Set.Ioc (p.1 : ℝ) (p.2 : ℝ) : Set ℝ))).mono ?_
        rintro B ⟨⟨p, rfl⟩, hBG⟩
        exact ⟨p, rfl⟩
      · apply Set.Subset.antisymm
        · intro x hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hx
          obtain ⟨a, haε, hax⟩ := exists_rat_btwn (show x - ε < x by linarith)
          obtain ⟨b, hxb, hbε⟩ := exists_rat_btwn (show x < x + ε by linarith)
          have hmem : x ∈ Set.Ioc (a : ℝ) (b : ℝ) := ⟨hax, le_of_lt hxb⟩
          have hsub : Set.Ioc (a : ℝ) (b : ℝ) ⊆ G := by
            intro y hy
            apply hball
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hy.1, hy.2]
          exact ⟨Set.Ioc (a : ℝ) (b : ℝ), ⟨⟨(a, b), rfl⟩, hsub⟩, hmem⟩
        · rintro x ⟨B, ⟨⟨p, rfl⟩, hBG⟩, hxB⟩
          exact hBG hxB
    · intro B _ hB
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hB
      refine ⟨{Set.Ioc (-(R + 1)) (R + 1)}, ?_, ?_⟩
      · intro B' hB'
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hB'
        rw [hB']
        exact ⟨(-(R + 1), R + 1), rfl⟩
      · intro x hx
        have hxR : |x| ≤ R := by
          have := hR hx
          simpa [Real.dist_eq] using this
        refine ⟨Set.Ioc (-(R + 1)) (R + 1), ?_, ?_⟩
        · simp
        · exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

end Kallenberg.Internal.VagueConvergence
