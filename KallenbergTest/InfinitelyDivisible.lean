/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import Kallenberg.InfinitelyDivisible

/-! # Short uses of the chapter on infinitely divisible laws

These examples only need the theme `Kallenberg.InfinitelyDivisible`, a part of `import Kallenberg`. -/

open MeasureTheory ProbabilityTheory

/-- The zero measure is a Lévy measure. -/
example {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] :
    (0 : Measure E).IsLevyMeasure := ⟨by simp, by simp⟩

/-- An infinitely divisible law on `ℝ^d` has a unique characteristic triple. -/
example {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h : μ.IsInfinitelyDivisible) : ∃! T : LevyTriple d, HasCharacteristics μ T := by
  obtain ⟨T, hT⟩ := (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics μ).1 h
  exact ⟨T, hT, fun T' hT' ↦ ProbabilityTheory.HasCharacteristics.unique hT' hT⟩
