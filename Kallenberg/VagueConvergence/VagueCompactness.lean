/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.FiniteMeasureCompactness
public import Kallenberg.Internal.VagueConvergence.VagueRelativeCompactness
public import Kallenberg.Internal.VagueConvergence.VagueTightness
public import Kallenberg.Internal.VagueConvergence.WeakTightness

/-! # Compactness and tightness of measures

[kallenberg2021], 23.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### A5.6: relatively compact sets of measures -/

section Compactness

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Theorem A5.6 (Prohorov), first part: on a separable, complete metric space, a
set `A` of measures that are finite on bounded sets is vaguely relatively compact, that is, its
closure in `𝓜_S` is compact, iff for every bounded measurable set `B` one has `sup_{μ ∈ A} μ B < ∞`
and `inf_K sup_{μ ∈ A} μ (B \ K) = 0`, where `K` runs through the compact sets. The set `A` is
arbitrary. -/
theorem isCompact_closure_boundedlyFiniteMeasure_iff {A : Set (BoundedlyFiniteMeasure S)} :
    IsCompact (closure A) ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B → (⨆ μ ∈ A, (μ : Measure S) B) < ∞) ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) (B \ K) = 0 := by
  exact Kallenberg.Internal.VagueConvergence.isCompact_closure_boundedlyFiniteMeasure_iff

/-- [kallenberg2021], Theorem A5.6 (Prohorov), second part: a set `A` of finite measures is weakly
relatively compact iff the two conditions of the first part hold with `B = S`. Mathlib has this for
sets of probability measures, where the first condition is void
(`isCompact_closure_of_isTightMeasureSet` and `isTightMeasureSet_of_isCompact_closure`). -/
theorem isCompact_closure_finiteMeasure_iff {A : Set (FiniteMeasure S)} :
    IsCompact (closure A) ↔
      (⨆ μ ∈ A, (μ : Measure S) Set.univ) < ∞ ∧
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ = 0 := by
  exact Kallenberg.Internal.VagueConvergence.isCompact_closure_finiteMeasure_iff

end Compactness

/-! ### 23.15: tightness of random measures -/

section Tightness

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {A : Type*}
  {Ω : A → Type*} {m : ∀ a, MeasurableSpace (Ω a)} {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
  {ξ : ∀ a, Ω a → Measure S}

/-- [kallenberg2021], Theorem 23.15, first part: a family of random measures `ξ_a` on a separable,
complete metric space is vaguely tight iff, for every bounded measurable set `B`,
`sup_a P {ξ_a B > r} → 0` as `r → ∞`, and `inf_K sup_a E (ξ_a (B \ K) ∧ 1) = 0`, where `K` runs
through the compact sets. The family is arbitrary, and each `ξ_a` may have its own probability
space. -/
theorem isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral (hξ : ∀ a, IsRandomMeasure (ξ a) (P a)) :
    IsVaguelyTight ξ P ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun r : ℝ≥0 ↦ ⨆ a, P a {ω | (r : ℝ≥0∞) < ξ a ω B}) atTop (𝓝 0)) ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ a, ∫⁻ ω, min (ξ a ω (B \ K)) 1 ∂P a = 0 := by
  exact Kallenberg.Internal.VagueConvergence.isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ

/-- [kallenberg2021], Theorem 23.15, second part: if the `ξ_a` are almost surely bounded, the family
is weakly tight iff the two conditions of the first part hold with `B = S`. -/
theorem isWeaklyTight_iff_tendsto_measure_univ_and_iInf_lintegral (hξ : ∀ a, IsRandomMeasure (ξ a) (P a))
    (hξb : ∀ a, ∀ᵐ ω ∂P a, IsFiniteMeasure (ξ a ω)) :
    IsWeaklyTight ξ P ↔
      Tendsto (fun r : ℝ≥0 ↦ ⨆ a, P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ}) atTop (𝓝 0) ∧
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a = 0 := by
  exact Kallenberg.Internal.VagueConvergence.isWeaklyTight_iff_tendsto_measure_univ_and_iInf_lintegral hξ hξb

end Tightness

end Kallenberg

