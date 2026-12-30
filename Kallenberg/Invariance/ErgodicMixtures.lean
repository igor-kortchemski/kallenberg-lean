/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.OrbitMeasures
public import Kallenberg.Internal.MeasuresAndKernels.ErgodicMixtures

/-! # Ergodic and extreme mixtures of orbit measures

[kallenberg2021], 3.12. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Kallenberg

section OrbitMixtures

variable {G S : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace S]
  [MeasurableSpace.CountablyGenerated S] [MulAction G S] [MeasurableSMul₂ G S] {lam : Measure G} [SigmaFinite lam]
  [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0}

/-- For [kallenberg2021], Theorem 3.12 (iv), suppose `g` is normalizing for `lam` and `S` has a
countably generated σ-field, as in a Borel space. For every mixing measure `μ` on the range of orbit
measures, the mixture is ergodic on invariant sets if and only if `μ` is zero or a positive multiple
of a Dirac measure, with the multiplier allowed to be infinite. For a counterexample on a target
without countable generation, see
`Kallenberg.exists_mix_isErgodicOnInvariantSets_isExtremeInvariantRay_not_finiteDegenerate`. -/
theorem isErgodicOnInvariantSets_mix_iff (hg : lam.IsNormalizing g) (μ : Measure (OrbitMeasureRange lam g)) :
    (mix lam g μ).IsErgodicOnInvariantSets G ↔
      μ = 0 ∨ FiniteDegenerate μ ∨ ∃ m : OrbitMeasureRange lam g, μ = (∞ : ℝ≥0∞) • dirac m := by
  exact Kallenberg.Internal.MeasuresAndKernels.isErgodicOnInvariantSets_mix_iff hg μ

/-- [kallenberg2021], Theorem 3.12 (iv), for extreme measures, a countably generated σ-field on `S`
and every mixing measure `μ`: the mixture of the orbit measures by `μ` is extreme iff `μ` is a
positive finite multiple of a Dirac measure. An infinite multiple of an orbit measure is ergodic but
not extreme, since it is the sum of itself and the orbit measure, which is not a finite multiple of
it. -/
theorem isExtremeInvariantRay_mix_iff (hg : lam.IsNormalizing g) (μ : Measure (OrbitMeasureRange lam g)) :
    IsExtremeInvariantRay G (mix lam g μ) ↔ FiniteDegenerate μ := by
  exact Kallenberg.Internal.MeasuresAndKernels.isExtremeInvariantRay_mix_iff hg μ

end OrbitMixtures

end Kallenberg
