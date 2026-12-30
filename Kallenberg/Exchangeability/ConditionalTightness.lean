/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.SecondMomentTightness

/-! # Hyper-contraction and tightness

[kallenberg2021], 27.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.13: hyper-contraction and tightness -/

section HyperContraction

/-- [kallenberg2021], Lemma 27.13: let `ξ_i ≥ 0` be random variables and `𝓕_i` σ-fields such that
almost surely `E (ξ_i² | 𝓕_i) ≤ c η_i² < ∞`, where `η_i = E (ξ_i | 𝓕_i)`. If the family `(ξ_i)` is
tight, then so is `(η_i)`. The conditional expectations are in `[0, ∞]`, since `ξ_i` need not be
integrable; the hypothesis `hη` says that `η_i` is a finite version. The index set is arbitrary, and
each `ξ_i` has its own probability space. The book assumes `c > 0`; the case `c = 0` is trivial. -/
theorem isTightMeasureSet_condLExp_of_sq_le {ι : Type*} {Ω : ι → Type*} {𝓕 m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure[m i] (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] (h𝓕 : ∀ i, 𝓕 i ≤ m i) {ξ η : ∀ i, Ω i → ℝ≥0}
    (hξ : ∀ i, Measurable[m i] (ξ i)) (hη : ∀ i, (fun ω ↦ (η i ω : ℝ≥0∞)) =ᵐ[P i] (P i)⁻[fun ω ↦ (ξ i ω : ℝ≥0∞) | 𝓕 i]) {c : ℝ≥0}
    (hc : ∀ i, (P i)⁻[fun ω ↦ (ξ i ω : ℝ≥0∞) ^ 2 | 𝓕 i] ≤ᵐ[P i] fun ω ↦ (c : ℝ≥0∞) * (η i ω : ℝ≥0∞) ^ 2)
    (hT : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) : IsTightMeasureSet (Set.range fun i ↦ (P i).map (η i)) := by
  exact Kallenberg.Internal.Exchangeability.isTightMeasureSet_condLExp_of_sq_le h𝓕 hξ hη hc hT

end HyperContraction

end Kallenberg

