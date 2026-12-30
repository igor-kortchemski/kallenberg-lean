/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.RegenerativeEntryTimes
public import Kallenberg.Internal.LocalTime.RegenerativeVisitSets

/-! # Regenerative sets and entry times

[kallenberg2021], 29.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: regenerative sets -/

section Regenerative

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], before Theorem 29.7: if `C` contains its limits from the right, then the entry
times that are finite are in `C`. In particular `r ∈ C` iff the entry time after `r` is `r`, so that
the entry times determine `C`. -/
theorem entryTime_mem_and_eq_self_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (r : ℝ≥0) :
    (∀ t : ℝ≥0, entryTime C r = t → t ∈ C) ∧ (entryTime C r = r ↔ r ∈ C) := by
  exact Kallenberg.Internal.LocalTime.entryTime_mem_and_eq_self_iff hC r

omit [IsProbabilityMeasure P] in
/-- Check of `HasExponentialIntervals`, with one interval: `Ξ = [0, γ)` for an exponential variable
`γ`. This is the set of times spent at the initial state by a process that jumps at the time `γ` to
an absorbing state. -/
theorem hasExponentialIntervals_Iio {c : ℝ≥0} (hc : 0 < c) {γ : Ω → ℝ≥0} (hγ : Measurable γ)
    (hlaw : HasLaw (fun ω ↦ (γ ω : ℝ)) (expMeasure c) P) : HasExponentialIntervals (fun ω ↦ Set.Iio (γ ω)) P := by
  exact Kallenberg.Internal.LocalTime.hasExponentialIntervals_Iio hc hγ hlaw

section Process

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 29.7: a process with the strong Markov property at all optional
times is regenerative at every state `a`, with law `P_a`. -/
theorem isRegenerativeAt_of_hasStrongMarkovAt {Q : Kernel S (ℝ≥0 → S)} [IsMarkovKernel Q] (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hM : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ), HasStrongMarkovAt X Q τ hτ.ambientSpace P) (a : S) :
    IsRegenerativeAt X 𝓕 a (Q a) P := by
  exact Kallenberg.Internal.LocalTime.isRegenerativeAt_of_hasStrongMarkovAt hX hc hM a

/-- [kallenberg2021], before Theorem 29.7: if `X` starts at `a` and is regenerative at `a`, then the
random set `{t ≥ 0 ; X_t = a}` is regenerative. Its law is that of its entry times under the law of
`X`. -/
theorem isRegenerativeSet_of_isRegenerativeAt [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {a : S} {R : Measure (ℝ≥0 → S)}
    (hX : IsRegenerativeAt X 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, X 0 ω = a) :
    IsRegenerativeSet (fun ω ↦ {t | X t ω = a}) 𝓕 (P.map fun ω ↦ entryTime {t | X t ω = a}) P := by
  exact Kallenberg.Internal.LocalTime.isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0

end Process

end Regenerative

end Kallenberg

