/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Supplements
public import Kallenberg.Internal.MeasuresAndKernels.ProjectionSelection

/-! # Measurable selections and maximal elements

[kallenberg2021], A1.2, A6.6. -/

@[expose] public section

open MeasureTheory

namespace Kallenberg

/-! ### A1.2: measurable selections -/

/-- For [kallenberg2021], Theorem A1.2 (ii) (Lusin, Choquet, Meyer), let `S` be a standard Borel
space, possibly empty, let `A` be a measurable subset of `Ω × S`, and let `P` be a probability
measure on `Ω`. There is a measurable set `B` contained in the projection of `A` such that the part
of the projection outside `B` has `P`-outer measure zero. There is a measurable `ξ : B → S` such
that `(ω, ξ ω) ∈ A` for every `ω ∈ B`. If `S` is nonempty, `ξ` extends to `Ω` by a constant off `B`.
-/
theorem exists_measurableSet_subset_fst_image_and_measurable_selection {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ B : Set Ω, MeasurableSet B ∧ B ⊆ Prod.fst '' A ∧ P (Prod.fst '' A \ B) = 0 ∧
      ∃ ξ : B → S, Measurable ξ ∧ ∀ ω : B, ((ω : Ω), ξ ω) ∈ A := by
  exact Kallenberg.Internal.MeasuresAndKernels.exists_measurableSet_subset_fst_image_and_measurable_selection hA P

/-- [kallenberg2021], Theorem A1.2 (ii), with a random element `ξ` defined on the whole of `Ω`: let
`A` be a measurable subset of `Ω × S`, with `S` a Borel space, and `P` a probability measure on `Ω`.
There is a measurable `ξ : Ω → S` with `(ω, ξ ω) ∈ A` for `P`-almost every `ω` in the projection of
`A`, iff `S` is nonempty. For a nonempty `S` this is `exists_measurable_selection_ae`, here for `Ω`
and `S` in any two universes. -/
theorem exists_measurable_selection_ae_iff_nonempty {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    (∃ ξ : Ω → S, Measurable ξ ∧ ∀ᵐ ω ∂P, ω ∈ Prod.fst '' A → (ω, ξ ω) ∈ A) ↔ Nonempty S := by
  exact Kallenberg.Internal.MeasuresAndKernels.exists_measurable_selection_ae_iff_nonempty hA P

/-! ### A6.6: Zorn's lemma -/

/-- [kallenberg2021], Lemma A6.6 (Zorn, Kuratowski): if every linearly ordered subset `A` of a
partially ordered set `S` has an upper bound in `S`, then `S` has a maximal element, that is, some
`m` such that `m ≤ s` implies `s = m`. The empty subset is linearly ordered, so the hypothesis
implies that `S` is nonempty. -/
theorem exists_maximal_of_forall_isChain_exists_upper_bound {S : Type*} [PartialOrder S]
    (h : ∀ A : Set S, IsChain (· ≤ ·) A → ∃ b : S, ∀ s ∈ A, s ≤ b) : ∃ m : S, ∀ s : S, m ≤ s → s = m := by
  exact Kallenberg.Internal.MeasuresAndKernels.exists_maximal_of_forall_isChain_exists_upper_bound h

end Kallenberg
