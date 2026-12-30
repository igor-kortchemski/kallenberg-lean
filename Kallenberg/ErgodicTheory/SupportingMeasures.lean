/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.HarrisSupportChecks
public import Kallenberg.Internal.ErgodicTheory.EscapeToInfinityModes
public import Kallenberg.Internal.ErgodicTheory.RecurrenceClassification

/-! # Supporting measures and recurrence of Feller processes

[kallenberg2021], 26.20, 26.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: conservative Feller processes, densities, recurrence -/

section ChecksFeller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Check of `HasContinuousPositiveDensity`: the semigroup of Brownian motion in `ℝ` has Lebesgue
measure as a supporting measure. The semigroup of the process which never moves has none, if there
are two points or more. -/
theorem hasContinuousPositiveDensity_gaussian_and_not_id :
    (∀ κ : ℝ≥0 → Kernel ℝ ℝ, (∀ t x, κ t x = gaussianReal x t) → HasContinuousPositiveDensity κ volume) ∧
      (Nontrivial S → ¬ HasContinuousPositiveDensity (fun _ ↦ (Kernel.id : Kernel S S)) ρ) := by
  exact Kallenberg.Internal.ErgodicTheory.hasContinuousPositiveDensity_gaussian_and_not_id

/-- [kallenberg2021], before Theorem 26.12: the supporting measure is unique up to equivalence. -/
theorem absolutelyContinuous_of_hasContinuousPositiveDensity {ρ' : Measure S} (hρ : HasContinuousPositiveDensity κ ρ)
    (hρ' : HasContinuousPositiveDensity κ ρ') : ρ ≪ ρ' ∧ ρ' ≪ ρ := by
  exact Kallenberg.Internal.ErgodicTheory.absolutelyContinuous_of_hasContinuousPositiveDensity hρ hρ'

/-- [kallenberg2021], before Theorem 26.12: for a Feller process, the support of the supporting
measure is `S`: every nonempty open set has positive measure. -/
theorem isOpenPosMeasure_of_hasContinuousPositiveDensity (hκ : IsFellerTransitionSemigroup κ) (hρ : HasContinuousPositiveDensity κ ρ) :
    ρ.IsOpenPosMeasure := by
  exact Kallenberg.Internal.ErgodicTheory.isOpenPosMeasure_of_hasContinuousPositiveDensity hκ hρ

/-- Check of `IsHarrisRecurrent`: the property does not depend on the choice of the supporting
measure. -/
theorem isHarrisRecurrent_of_hasContinuousPositiveDensity {ρ' : Measure S} (h : IsHarrisRecurrent κ P ρ)
    (hρ' : HasContinuousPositiveDensity κ ρ') : IsHarrisRecurrent κ P ρ' := by
  exact Kallenberg.Internal.ErgodicTheory.isHarrisRecurrent_of_hasContinuousPositiveDensity h hρ'

/-- Check of `IsUniformlyTransient`: the process `X_t = X_0 + t` in `ℝ` is uniformly transient,
since the time spent in `K` is at most the Lebesgue measure of `K`. It has no supporting measure, so
that it is not regular in the sense of the book. -/
theorem isUniformlyTransient_translation {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)} (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t x, κ t x = Measure.dirac (x + t)) : IsUniformlyTransient P ∧ ∀ ρ : Measure ℝ, ¬ HasContinuousPositiveDensity κ ρ := by
  exact Kallenberg.Internal.ErgodicTheory.isUniformlyTransient_translation hP hκ

/-- Check of `IsPositiveRecurrent`: on a compact space, every regular Feller process is
positive-recurrent. -/
theorem isPositiveRecurrent_of_compactSpace [CompactSpace S] (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) :
    IsPositiveRecurrent κ P ρ := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveRecurrent_of_compactSpace hP hρ

/-- Check of `IsPositiveRecurrent`: if `S` is not empty, a Harris recurrent process is
positive-recurrent iff it has an invariant distribution. -/
theorem isPositiveRecurrent_iff [Nonempty S] (h : IsHarrisRecurrent κ P ρ) :
    IsPositiveRecurrent κ P ρ ↔ ∃ lam : Measure S, IsInvariantLaw κ lam := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveRecurrent_iff h

/-- Check of `IsPositiveRecurrent` and `IsNullRecurrent`: for a Harris recurrent process and any
locally finite, invariant measure `λ ≠ 0`, the process is positive-recurrent if `λ` is finite, and
null-recurrent if `λ` is infinite. -/
theorem isNullRecurrent_iff (h : IsHarrisRecurrent κ P ρ) {lam : Measure S} [IsLocallyFiniteMeasure lam] (h0 : lam ≠ 0)
    (hlam : ∀ t, (κ t).Invariant lam) :
    (IsPositiveRecurrent κ P ρ ↔ lam Set.univ < ∞) ∧ (IsNullRecurrent κ P ρ ↔ lam Set.univ = ∞) := by
  exact Kallenberg.Internal.ErgodicTheory.isNullRecurrent_iff h h0 hlam

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ≥0 → Ω → S}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 26.20: `X_t → ∞` in probability means that `1_K(X_t) → 0` in
probability for every compact set `K`. -/
theorem tendstoInfinityInProbability_iff :
    TendstoInfinityInProbability X μ ↔ ∀ K : Set S, IsCompact K →
      TendstoInMeasure μ (fun t ω ↦ K.indicator (fun _ ↦ (1 : ℝ)) (X t ω)) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInfinityInProbability_iff

omit [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 26.20: `X_t → ∞` almost surely means that `1_K(X_t) → 0` almost
surely for every compact set `K`. One null set serves all the compact sets. The book also assumes
that `S` is Hausdorff; it is not needed. -/
theorem ae_tendsto_cocompact_iff :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop (cocompact S)) ↔ ∀ K : Set S, IsCompact K →
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (X t ω)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_cocompact_iff

end ChecksFeller

end Kallenberg

