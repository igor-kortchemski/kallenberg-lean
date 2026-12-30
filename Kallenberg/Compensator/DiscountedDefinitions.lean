/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Kallenberg.Compensator.RandomMeasureDefinitions

/-! # Discounted compensators: definitions

[kallenberg2021], 10.24 to 10.27.

An adapted pair `(τ, χ)` in `(0, ∞] × S` with compensator `η` is given by
`IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η`. This contains `τ > 0` for every `ω`, and that
`(τ, χ)` is adapted, see `exists_isCompensatorMeasure_singlePointMeasure_iff`. The mark has no role
where `τ = ⊤`. The process `Z_t = 1 - ζ ((0, t] × S)` is real, and `Z_{t-}`, `Z_{τ-}`, `Z_∞` have
their own names. The inverse of a real number has the convention `0⁻¹ = 0`, so that `0 / 0 = 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section Discounted

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The value `Y_{τ, χ}` of a process on `ℝ₊ × S` at a random time with a mark. It is meant only
where `τ < ∞`: where `τ = ⊤`, the value is the one at time `0`, which has no meaning. -/
def valueAtPair {E : Type*} (Y : ℝ≥0 → Ω → S → E) (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) (ω : Ω) : E :=
  Y ((τ ω).untopD 0) ω (χ ω)

/-- [kallenberg2021], Theorem 10.24: the process `Z_t = 1 - ζ ((0, t] × S)`. It is meant for a
random measure `ζ` of total mass at most `1`. -/
noncomputable def survivalProcess (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  1 - markProcess ζ Set.univ t ω

/-- [kallenberg2021], Theorem 10.24: the left limit `Z_{t-} = 1 - ζ ((0, t) × S)`, for a measure `ζ`
without mass at time `0`. -/
noncomputable def leftSurvival (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  1 - (ζ ω (Set.Iio t ×ˢ Set.univ)).toReal

/-- [kallenberg2021], Theorem 10.24 (iv): the left limit `Z_{τ-} = 1 - ζ ((0, τ) × S)` at a random
time. Where `τ = ⊤`, it is the limit `Z_∞` of `Z` at infinity. -/
noncomputable def survivalBefore (ζ : Ω → Measure (ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  1 - (ζ ω {p | (p.1 : WithTop ℝ≥0) < τ ω}).toReal

/-- [kallenberg2021], Theorem 10.24 and Proposition 10.25: the terminal value
`Z_∞ = 1 - ζ ((0, ∞) × S)`. If `ζ` is carried by `(0, τ] × S`, it is also the value `Z_τ`. -/
noncomputable def terminalSurvival (ζ : Ω → Measure (ℝ≥0 × S)) (ω : Ω) : ℝ :=
  1 - (ζ ω Set.univ).toReal

/-- [kallenberg2021], Theorem 10.24: `ζ` is a discounted compensator of a pair with time `τ` and
compensator `η`. It is a predictable random measure, almost surely of total mass at most `1` and
carried by `(0, τ] × S`, and almost surely `η (dr × dx) = ζ (dr × dx) / Z_{r-}`, where
`Z_{r-} = 1 - ζ ((0, r) × S)`. This is formula (5) with `μ` replaced by `ζ` and with the denominator
`1 - ζ ((0, r) × S)`, not `ζ ([r, ∞) × S)`: the missing mass of `ζ` counts as mass at infinity. The
weight is infinite where `Z_{r-} = 0`; those times have `ζ`-mass `0`. -/
structure IsDiscountedCompensator [Bornology S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (η ζ : Ω → Measure (ℝ≥0 × S)) : Prop where
  isMarkedRandomMeasure : IsMarkedRandomMeasure ζ
  isPredictableMeasure : IsPredictableMeasure 𝓕 ζ
  measure_univ_le_one : ∀ᵐ ω ∂P, ζ ω Set.univ ≤ 1
  measure_gt_eq_zero : ∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0
  ae_eq : ∀ᵐ ω ∂P, η ω = weightedMeasure (fun t ω _ ↦ (ENNReal.ofReal (leftSurvival ζ t ω))⁻¹) ζ ω

/-- [kallenberg2021], before Proposition 10.25: the integral `∫_{(0, t] × S} V dζ` of a real
process, for each `ω`. It is `0` if `V` is not integrable. -/
noncomputable def markedIntegral (V : ℝ≥0 → Ω → S → ℝ) (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ p in Set.Ioc 0 t ×ˢ Set.univ, V p.1 ω p.2 ∂ζ ω

/-- [kallenberg2021], equation (6): the process `U_{t, x} = V_{t, x} + Z_t⁻¹ ∫_{(0, t] × S} V dζ`.
The expression exists if `V` is integrable over `(0, t] × S` and if this integral is `0` when
`Z_t = 0`; then the second term is `0`. -/
noncomputable def discountedIntegrand (V : ℝ≥0 → Ω → S → ℝ) (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) (x : S) : ℝ :=
  V t ω x + (survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω

/-- [kallenberg2021], equation (7): the process `M_t = U_{τ, χ} 1 {τ ≤ t} - ∫_{(0, t] × S} U dη`.
The expression exists if `U` is integrable over `(0, t] × S` with respect to `η`. -/
noncomputable def fundamentalProcess (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) (η : Ω → Measure (ℝ≥0 × S))
    (U : ℝ≥0 → Ω → S → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  {ω | τ ω ≤ t}.indicator (valueAtPair U τ χ) ω - markedIntegral U η t ω

/-- [kallenberg2021], Proposition 10.25 (i): the terminal value
`V_{τ, χ} 1 {τ < ∞} - Z_∞⁻¹ (ζ V) 1 {τ = ∞}` of the process (7). The second term gives a value where
`τ = ∞`; where `τ < ∞` it is `V_{τ, χ}`. -/
noncomputable def fundamentalTerminalValue (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) (ζ : Ω → Measure (ℝ≥0 × S))
    (V : ℝ≥0 → Ω → S → ℝ) (ω : Ω) : ℝ :=
  {ω | τ ω < ⊤}.indicator (valueAtPair V τ χ) ω -
    {ω | τ ω = ⊤}.indicator (fun ω ↦ (terminalSurvival ζ ω)⁻¹ * ∫ p, V p.1 ω p.2 ∂ζ ω) ω

end Discounted

/-- [kallenberg2021], before Corollary 10.26: the random times `τ j`, with compensators `η j`
(random measures on `(0, ∞)`), are orthogonal if they are almost surely distinct where they are
finite, and if almost surely no `t` is an atom of two of the compensators. The book asks for almost
surely distinct times: here two times may both be `⊤`. For almost surely finite times, as in 10.26
and 10.27, this is the same. -/
structure IsOrthogonalTimes {Ω J : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (τ : J → Ω → WithTop ℝ≥0)
    (η : J → Ω → Measure ℝ≥0) : Prop where
  ae_ne : Pairwise fun i j ↦ ∀ᵐ ω ∂P, τ i ω < ⊤ → τ i ω ≠ τ j ω
  ae_disjoint_atoms : Pairwise fun i j ↦ ∀ᵐ ω ∂P, Disjoint (Measure.atoms (η i ω)) (Measure.atoms (η j ω))

end MeasureTheory
