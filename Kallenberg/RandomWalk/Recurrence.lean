/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.Internal.RandomWalk.Walks
public import Kallenberg.Internal.RandomWalk.Occupation

/-! # Recurrence and transience of random walks

[kallenberg2021], 12.1 and 12.3.

The module begins with checks of the definitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section WalkChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [AddCommGroup E] [MeasurableSpace E] {X : ℕ → Ω → E}

/-- [kallenberg2021], start of Chapter 12, as a check of `IsRandomWalk`: `X` is a random walk iff
almost surely `X n = ξ 0 + ⋯ + ξ (n - 1)` for all `n`, for some i.i.d. sequence `ξ`. The book's
`ξ n` is `ξ (n - 1)` here. -/
theorem isRandomWalk_iff_exists_iid_sum :
    IsRandomWalk X P ↔ ∃ ξ : ℕ → Ω → E, iIndepFun ξ P ∧ (∀ n, IdentDistrib (ξ n) (ξ 0) P P) ∧
      ∀ᵐ ω ∂P, ∀ n, X n ω = ∑ k ∈ Finset.range n, ξ k ω := by
  exact Kallenberg.Internal.RandomWalk.isRandomWalk_iff_exists_iid_sum

/-- Check of `IsRandomWalkFor`: the joint independence of the steps follows from the other
conditions. -/
theorem isRandomWalkFor_iff [MeasurableSub₂ E] {𝓕 : Filtration ℕ m} :
    IsRandomWalkFor X 𝓕 P ↔ Adapted 𝓕 X ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧
      (∀ n, IdentDistrib (fun ω ↦ X (n + 1) ω - X n ω) (fun ω ↦ X 1 ω - X 0 ω) P P) ∧
      ∀ n, Indep (𝓕 n) (MeasurableSpace.comap (fun ω ↦ X (n + 1) ω - X n ω) inferInstance) P := by
  exact Kallenberg.Internal.RandomWalk.isRandomWalkFor_iff

/-- Check of `IsRandomWalkFor`: a random walk with measurable variables is a random walk for its
induced filtration. -/
theorem isRandomWalkFor_induced [MeasurableAdd₂ E] (hXm : ∀ n, Measurable (X n))
    (hX : IsRandomWalk X P) : IsRandomWalkFor X (Filtration.induced X hXm) P := by
  exact Kallenberg.Internal.RandomWalk.isRandomWalkFor_induced hXm hX

/-- Check of `IsRandomWalk`: every probability measure is the step law of a random walk. -/
theorem exists_isRandomWalk_hasLaw {E : Type u} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → E),
      IsProbabilityMeasure P ∧ IsRandomWalk X P ∧ HasLaw (X 1) μ P := by
  exact Kallenberg.Internal.RandomWalk.exists_isRandomWalk_hasLaw μ

end WalkChecks

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

omit [IsProbabilityMeasure P] in
/-- Check of `occupationMeasure`: the measure of `B` is the number of times `n ≥ 0` with `X n ∈ B`.
-/
theorem occupationMeasure_apply (X : ℕ → Ω → E) (ω : Ω) {B : Set E} (hB : MeasurableSet B) :
    occupationMeasure X ω B = ({n : ℕ | X n ω ∈ B}.encard : ℝ≥0∞) := by
  exact Kallenberg.Internal.RandomWalk.occupationMeasure_apply X ω hB

/-- [kallenberg2021], before Theorem 12.1, as a check of `occupationIntensity`: the relation
`(E ξ) f = E (ξ f)`, and the formula `E ξ = ∑_{n ≥ 0} law (X n)`. -/
theorem lintegral_occupationIntensity (hX : ∀ n, AEMeasurable (X n) P) :
    (∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂occupationIntensity X P =
      ∫⁻ ω, ∫⁻ x, f x ∂occupationMeasure X ω ∂P) ∧
    occupationIntensity X P = Measure.sum fun n ↦ P.map (X n) := by
  exact Kallenberg.Internal.RandomWalk.lintegral_occupationIntensity hX

/-- [kallenberg2021], before Theorem 12.1: `X` is transient iff its occupation measure is almost
surely locally finite. This holds for any process. -/
theorem isTransientWalk_iff_ae_isBoundedlyFinite :
    IsTransientWalk X P ↔ ∀ᵐ ω ∂P, (occupationMeasure X ω).IsBoundedlyFinite := by
  exact Kallenberg.Internal.RandomWalk.isTransientWalk_iff_ae_isBoundedlyFinite

/-- [kallenberg2021], before Theorem 12.1: `X` is recurrent iff, for every `ε > 0`, the open ball of
radius `ε` around `0` has almost surely infinite occupation measure. This holds for any process. The
right side says that `0` belongs to the recurrence set. -/
theorem isRecurrentWalk_iff_ae_occupationMeasure_ball_eq_top :
    IsRecurrentWalk X P ↔ ∀ ε > 0, ∀ᵐ ω ∂P, occupationMeasure X ω (Metric.ball 0 ε) = ∞ := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_iff_ae_occupationMeasure_ball_eq_top

/-- Recurrence and transience only depend on the law of the process. -/
theorem isRecurrentWalk_and_isTransientWalk_congr {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω' → E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P P') :
    (IsRecurrentWalk X P ↔ IsRecurrentWalk Y P') ∧ (IsTransientWalk X P ↔ IsTransientWalk Y P') := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentWalk_and_isTransientWalk_congr h

end Checks

/-! ### 12.1 to 12.8 -/

section Items

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

/-- [kallenberg2021], Theorem 12.1: for a random walk, exactly one of two cases occurs. (i) `X` is
recurrent, its recurrence set is the support of `E ξ`, and this set is a closed additive subgroup.
(ii) `X` is transient and `E ξ` is locally finite. -/
theorem recurrence_dichotomy (hX : IsRandomWalk X P) :
    Xor (IsRecurrentWalk X P ∧ recurrenceSet X P = (occupationIntensity X P).support ∧
        ∃ G : AddSubgroup E, (G : Set E) = recurrenceSet X P ∧ IsClosed (G : Set E))
      (IsTransientWalk X P ∧ (occupationIntensity X P).IsBoundedlyFinite) := by
  exact Kallenberg.Internal.RandomWalk.recurrence_dichotomy hX

/-- [kallenberg2021], Theorem 12.1, in the form used later: a random walk is transient iff it is not
recurrent, and iff `E ξ` is locally finite. -/
theorem isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite (hX : IsRandomWalk X P) :
    (IsTransientWalk X P ↔ ¬ IsRecurrentWalk X P) ∧
      (IsTransientWalk X P ↔ (occupationIntensity X P).IsBoundedlyFinite) := by
  exact Kallenberg.Internal.RandomWalk.isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX

/-- [kallenberg2021], Lemma 12.3: for `r ≥ 1` and `ε > 0`, the expected number of visits to the
closed ball of radius `r ε` is at most `c r ^ d` times the one for the radius `ε`. The constant
`c = 5 ^ d` only depends on the dimension `d` of the space. Both sums may be infinite. -/
theorem tsum_measure_norm_le_mul_le {r ε : ℝ} (hX : IsRandomWalk X P) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∑' n, P {ω | ‖X n ω‖ ≤ r * ε} ≤
      5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) * ∑' n, P {ω | ‖X n ω‖ ≤ ε} := by
  exact Kallenberg.Internal.RandomWalk.tsum_measure_norm_le_mul_le hX hr hε

/-- [kallenberg2021], before Corollary 12.6: if `X'` is an independent copy of the random walk `X`,
then the symmetrization `X - X'` is a random walk. -/
theorem isRandomWalk_sub_of_indepFun {X' : ℕ → Ω → E} (hX : IsRandomWalk X P)
    (hcopy : IdentDistrib (fun ω n ↦ X' n ω) (fun ω n ↦ X n ω) P P)
    (hindep : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P) :
    IsRandomWalk (fun n ω ↦ X n ω - X' n ω) P := by
  exact Kallenberg.Internal.RandomWalk.isRandomWalk_sub_of_indepFun hX hcopy hindep

end Items

end Kallenberg

