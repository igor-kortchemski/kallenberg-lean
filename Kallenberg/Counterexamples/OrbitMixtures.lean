/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.OrbitMeasures
public import Kallenberg.Internal.MeasuresAndKernels.DiffuseMixture

/-! # An ergodic mixture of orbit measures with a diffuse mixing measure

[kallenberg2021], 3.12. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal NNReal

namespace Kallenberg

/-! ### 3.12 (iv): ergodic and extreme mixtures of orbit measures -/

section OrbitMixtures

/-- A counterexample for the reading of [kallenberg2021], Theorem 3.12 (iv), that allows general
measurable state spaces and takes degeneracy to mean a finite positive multiple of a Dirac measure.
There is a probability mixing measure `μ` that is not such a multiple, but whose mixture is an
invariant probability measure that is both ergodic on invariant sets and on an extreme ray of the
invariant measures. Every point of the orbit-measure range has `μ`-measure `0`, yet every measurable
subset of the range has measure `0` or `1`. Thus the range is a measure-theoretic atom. Here `lam`
is a nonzero σ-finite left-invariant measure on the measurable group `G`, acting measurably on `S`
with normalizing function `g`. Take the trivial group with its unit mass, `g = 1`, and an
uncountable `S` with the σ-field of the countable sets and their complements. The orbit measures are
the `δ_s`, and the mixture is `0` on countable sets and `1` on their complements. For the
equivalences on a space `S` with a countably generated σ-field, for every mixing measure, see
`Kallenberg.isErgodicOnInvariantSets_mix_iff` and `Kallenberg.isExtremeInvariantRay_mix_iff`. -/
theorem exists_mix_isErgodicOnInvariantSets_isExtremeInvariantRay_not_finiteDegenerate :
    ∃ (G S : Type) (_ : Group G) (_ : MeasurableSpace G) (_ : MeasurableMul₂ G) (_ : MeasurableInv G)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S) (_ : MulAction G S) (_ : MeasurableSMul₂ G S)
      (lam : Measure G) (_ : SigmaFinite lam) (_ : lam.IsMulLeftInvariant) (_ : NeZero lam)
      (g : S → ℝ≥0) (μ : Measure (OrbitMeasureRange lam g)),
      lam.IsNormalizing g ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure (mix lam g μ) ∧
      SMulInvariantMeasure G S (mix lam g μ) ∧
      (mix lam g μ).IsErgodicOnInvariantSets G ∧ IsExtremeInvariantRay G (mix lam g μ) ∧
      (∀ m, μ {m} = 0) ∧ ¬ FiniteDegenerate μ := by
  exact Kallenberg.Internal.MeasuresAndKernels.exists_mix_isErgodicOnInvariantSets_isExtremeInvariantRay_not_finiteDegenerate

end OrbitMixtures

end Kallenberg
