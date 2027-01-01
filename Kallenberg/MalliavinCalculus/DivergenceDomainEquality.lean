/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.DivergenceDomain
public import Kallenberg.Internal.MalliavinCalculus.OneDimensionalDomain

/-! # The divergence domain and the Sobolev domain in dimension one

[kallenberg2021], 21.16. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg

/-- [kallenberg2021], Corollary 21.16: the inclusion is an equality when `L²(μ)` has dimension at
most one, that is, for a σ-finite `μ`, when no two disjoint measurable sets have positive measure.
Then every process version in the divergence domain belongs to the process Sobolev domain. See
`exists_hasDivergence_not_memMalliavinSobolevProcess_of_disjoint` for the strictness in the other
cases, for measurable `ζ h`. -/
theorem exists_memMalliavinSobolevProcess_of_hasDivergence_of_forall_disjoint {Ω T : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P)
    (hμ : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → μ A = 0 ∨ μ B = 0)
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {γ : Ω → ℝ} (hX : IsLpProcessVersion ζ P X Y) (hY : HasDivergence ζ P Y γ) :
    ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  exact Internal.MalliavinCalculus.OneDimensionalDomain.exists_memMalliavinSobolevProcess hζ hμ hX hY

end Kallenberg
