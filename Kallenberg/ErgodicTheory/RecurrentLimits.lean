/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.ConditionalTotalVariationLimits
public import Kallenberg.Internal.ErgodicTheory.EscapeToInfinity
public import Kallenberg.Internal.ErgodicTheory.PositiveRecurrentPathAverages
public import Kallenberg.Internal.ErgodicTheory.NullRecurrentOccupationAverages
public import Kallenberg.Internal.ErgodicTheory.TransientAlmostSureEscape

/-! # Limits for recurrent and transient processes

[kallenberg2021], 26.20, 26.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Limits in law and along the paths, 26.20 and 26.21 -/

section Limits

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ lam : Measure S}

/-- [kallenberg2021], Theorem 26.20 (i): let the process be positive-recurrent with invariant
distribution `λ`, that is, Harris recurrent with the invariant distribution `λ`, see
`isPositiveRecurrent_iff`. For every initial distribution `μ` and every event `A` with `P_μ A > 0`,
the law of `θ_t X` under `P_μ(· | A)` tends to `P_λ` in total variation as `t → ∞`. -/
theorem tendsto_etvDist_cond_map_shift (h : IsHarrisRecurrent κ P ρ) (hlam : IsInvariantLaw κ lam) (μ : Measure S) [IsProbabilityMeasure μ]
    {A : Set (CadlagPath S)} (hA : MeasurableSet A) (hA0 : (μ.bind P) A ≠ 0) :
    Tendsto (fun t ↦ etvDist ((μ.bind P)[|A].map (CadlagPath.shift t)) (lam.bind P)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_etvDist_cond_map_shift h hlam μ hA hA0

/-- [kallenberg2021], Theorem 26.20 (ii): if the regular Feller process is null-recurrent or
transient, then `X_t → ∞` in probability under `P_μ`, for every initial distribution `μ`.
"Transient" means uniformly transient, the only other case by Theorem 26.17. -/
theorem tendstoInfinityInProbability_of_isNullRecurrent_or_isUniformlyTransient (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (h : IsNullRecurrent κ P ρ ∨ IsUniformlyTransient P) (μ : Measure S) [IsProbabilityMeasure μ] :
    TendstoInfinityInProbability (fun t (ω : CadlagPath S) ↦ ω.1 t) (μ.bind P) := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInfinityInProbability_of_isNullRecurrent_or_isUniformlyTransient hP hρ h μ

/-- [kallenberg2021], Theorem 26.21 (i): let the process be positive-recurrent with invariant
distribution `λ`. For every bounded, measurable function `f` on the space of paths and every initial
distribution `μ`, `t⁻¹ ∫_0^t f(θ_s X) ds → E_λ f(X)` as `t → ∞`, almost surely for `P_μ`. The null
set can depend on `f` and `μ`. -/
theorem ae_tendsto_average_comp_shift (h : IsHarrisRecurrent κ P ρ) (hlam : IsInvariantLaw κ lam) {f : CadlagPath S → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ ω, |f ω| ≤ C) (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ.bind P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Iic t, f (ω.shift s) ∂lebesgueNNReal) atTop (𝓝 (∫ ω, f ω ∂lam.bind P)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_average_comp_shift h hlam hf hb μ

/-- [kallenberg2021], Theorem 26.21 (ii): if the process is null-recurrent, then for every initial
distribution `μ`, almost surely for `P_μ`, the proportion `t⁻¹ ∫_0^t 1_K(X_s) ds` of the time spent
in `K` tends to `0` as `t → ∞`, for every compact set `K`. One null set serves all the compact sets.
-/
theorem ae_tendsto_average_indicator_of_isNullRecurrent (h : IsNullRecurrent κ P ρ) (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ.bind P, ∀ K : Set S, IsCompact K →
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Iic t, K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_average_indicator_of_isNullRecurrent h μ

/-- [kallenberg2021], Theorem 26.21 (iii): if the regular Feller process is transient, that is
uniformly transient, then `X_t → ∞` as `t → ∞`, almost surely for `P_μ`, for every initial
distribution `μ`. -/
theorem ae_tendsto_cocompact_of_isUniformlyTransient (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (h : IsUniformlyTransient P) (μ : Measure S) [IsProbabilityMeasure μ] : ∀ᵐ ω ∂μ.bind P, Tendsto ω.1 atTop (cocompact S) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_cocompact_of_isUniformlyTransient hP hρ h μ

end Limits

end Kallenberg

