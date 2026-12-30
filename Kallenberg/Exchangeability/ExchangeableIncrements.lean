/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.IncrementExchangeability
public import Kallenberg.Internal.Exchangeability.BridgeExchangeability

/-! # Symmetries of process increments

[kallenberg2021], Chapter 27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Checks of the definitions -/

section IncrementChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- Check of `HasExchangeableIncrements`: on `ℝ≥0` the increments over an infinite sequence of
disjoint intervals of equal length are exchangeable too. -/
theorem isExchangeable_increments_nat [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} (hXm : ∀ s t, Measurable fun ω ↦ X t ω - X s ω) (hX : HasExchangeableIncrements X P) {s t : ℕ → ℝ≥0} {h : ℝ}
    (hst : ∀ i, s i ≤ t i ∧ dist (s i) (t i) = h) (hd : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))) :
    IsExchangeable (fun i ω ↦ X (t i) ω - X (s i) ω) P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_increments_nat hXm hX hst hd

/-- Check of `HasContractableIncrements`, for a process on `[0, 1]` that is continuous in
probability: if the intervals can be numbered in any order, and not only in the order of time, then
contractable increments are exchangeable increments. -/
theorem hasExchangeableIncrements_iff_forall_isContractable [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hX : IsContinuousInProbability X P) :
    HasExchangeableIncrements X P ↔ ∀ (n : ℕ) (s t : Fin n → I) (h : ℝ), IsDisjointEqualLength s t h →
      IsContractable (fun i ω ↦ X (t i) ω - X (s i) ω) P := by
  exact Kallenberg.Internal.Exchangeability.hasExchangeableIncrements_iff_forall_isContractable hXm hX

variable {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- An exchangeable process is contractable. -/
theorem isContractableProcess_of_isExchangeableProcess {X : T → Ω → E} (hX : IsExchangeableProcess X P) :
    IsContractableProcess X P := by
  exact Kallenberg.Internal.Exchangeability.isContractableProcess_of_isExchangeableProcess hX

/-- A rotatable process is exchangeable. -/
theorem isExchangeableProcess_of_isRotatableProcess [NormedSpace ℝ E] {X : T → Ω → E} (hX : IsRotatableProcess X P) :
    IsExchangeableProcess X P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_of_isRotatableProcess hX

/-- The restriction to `[0, 1]` of an exchangeable process on `ℝ≥0` is an exchangeable process on
`[0, 1]`. -/
theorem isExchangeableProcess_restrict_unitInterval {X : ℝ≥0 → Ω → E} (hX : IsExchangeableProcess X P) :
    IsExchangeableProcess (fun t : I ↦ X (unitInterval.toNNReal t)) P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_restrict_unitInterval hX

/-- Check of the difference between exchangeable and rotatable processes: a Brownian bridge on
`[0, 1]` is exchangeable, and not rotatable. -/
theorem isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) :
    IsExchangeableProcess B P ∧ ¬ IsRotatableProcess B P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal hB

end IncrementChecks

end Kallenberg

