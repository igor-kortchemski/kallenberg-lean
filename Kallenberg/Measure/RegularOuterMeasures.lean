/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsRegularOuterMeasure
public import Kallenberg.Internal.MeasuresAndKernels.RegularityChecks
public import Kallenberg.Internal.MeasuresAndKernels.InnerContentExtension
public import Kallenberg.Internal.MeasuresAndKernels.BorelMeasurability

/-! # Regular outer measures and extension of inner contents

[kallenberg2021], 2.28, 2.29.

An inner content extends uniquely by taking the infimum over open supersets. Borel sets are
measurable for a regular outer measure on a Hausdorff space. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-! ### Definition -/

namespace Kallenberg

variable {S : Type*} [TopologicalSpace S]

/-! ### Checks of the definition -/

/-- Check of `OuterMeasure.IsRegular`: for the outer measure of a Borel measure `μ`, it is the
conjunction of the outer regularity and of the inner regularity on open sets of Mathlib. These are
the conditions of `Measure.Regular`, except the finiteness on compact sets. -/
theorem isRegular_toOuterMeasure_iff [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) :
    μ.toOuterMeasure.IsRegular ↔ μ.OuterRegular ∧ μ.InnerRegularWRT IsCompact IsOpen := by
  exact Kallenberg.Internal.MeasuresAndKernels.isRegular_toOuterMeasure_iff μ

/-- Check of `OuterMeasure.IsRegular`: the outer measure with value `∞` on every nonempty set is
regular. So a regular outer measure need not be finite on compact sets. -/
theorem isRegular_outerMeasure_top : (⊤ : OuterMeasure S).IsRegular := by
  exact Kallenberg.Internal.MeasuresAndKernels.isRegular_outerMeasure_top

/-- Check of `OuterMeasure.IsRegular` against `IsInnerContent`: a regular outer measure restricts to
an inner content on the open sets if and only if it is finite on the compact sets. The space is
locally compact and `R1Space`, for example locally compact and Hausdorff. With
`existsUnique_isRegular_outerMeasure_eq`, the inner contents on such a space are exactly the
restrictions of the regular outer measures that are finite on the compact sets. -/
theorem isInnerContent_outerMeasure_iff [R1Space S] [WeaklyLocallyCompactSpace S] {μ : OuterMeasure S} (hμ : μ.IsRegular) :
    IsInnerContent (fun G : Opens S ↦ μ G) ↔ ∀ K : Set S, IsCompact K → μ K < ∞ := by
  exact Kallenberg.Internal.MeasuresAndKernels.isInnerContent_outerMeasure_iff hμ

/-! ### The extension and the Borel sets -/

/-- [kallenberg2021], Lemma 2.28: an inner content `μ` on `S` extends to a regular outer measure
`ν`, that is, `ν G = μ G` for every open set `G`. The extension is unique, because (8) gives
`ν A = inf {μ G ; G open, G ⊇ A}` for every `A ⊆ S`. The book only states the existence, for a
locally compact, second countable, Hausdorff space. No assumption on the topology is needed. -/
theorem existsUnique_isRegular_outerMeasure_eq {μ : Opens S → ℝ≥0∞} (hμ : IsInnerContent μ) :
    ∃! ν : OuterMeasure S, ν.IsRegular ∧ ∀ G : Opens S, ν G = μ G := by
  exact Kallenberg.Internal.MeasuresAndKernels.existsUnique_isRegular_outerMeasure_eq hμ

/-- [kallenberg2021], Lemma 2.29: if `μ` is a regular outer measure on `S`, then every Borel set `B`
is `μ`-measurable in the sense of Carathéodory: `μ A = μ (A ∩ B) + μ (A \ B)` for every `A ⊆ S`. The
order on σ-fields is the inclusion. The book assumes that the space is locally compact, second
countable and Hausdorff; `R1Space` is enough, and it holds in every Hausdorff space. -/
theorem borel_le_caratheodory_of_isRegular [R1Space S] {μ : OuterMeasure S} (hμ : μ.IsRegular) :
    borel S ≤ μ.caratheodory := by
  exact Kallenberg.Internal.MeasuresAndKernels.borel_le_caratheodory_of_isRegular hμ

end Kallenberg

