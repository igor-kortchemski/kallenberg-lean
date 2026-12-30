/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.PathScaling
public import Kallenberg.Internal.LocalTime.BrownianVisits
public import Kallenberg.Internal.LocalTime.BrownianSupport
public import Kallenberg.Internal.LocalTime.BrownianLengths
public import Kallenberg.Internal.LocalTime.BrownianIntensity
public import Kallenberg.Internal.LocalTime.UniversalLaw
public import Kallenberg.Internal.LocalTime.BrownianSymmetry

/-! # Scaling and normalization of Brownian excursions

[kallenberg2021], 29.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### Checks of the definitions: scaling -/

section Scaling

/-- Check of `CadlagPath.brownianScale`: for `r > 0` it preserves the excursions from `0`, and
multiplies their lengths by `r`. So it maps the excursions of length one onto those of length `r`.
-/
theorem excursionLength_brownianScale {r : ℝ≥0} (hr : 0 < r) (u : CadlagPath ℝ) :
    (u.brownianScale r ∈ excursionPaths 0 ↔ u ∈ excursionPaths 0) ∧
      (u.brownianScale r).excursionLength 0 = r * u.excursionLength 0 ∧ (u.brownianScale r).brownianScale r⁻¹ = u := by
  exact Kallenberg.Internal.LocalTime.excursionLength_brownianScale hr u

/-- [kallenberg2021], Theorem 29.15, the measurability implicit in formula (7): for every s-finite
measure `ρ` on the path space, the family `r ↦ ρ ∘ S_r⁻¹` is a measurable function with values in
the space of measures. So the integral of this family exists. -/
theorem measurable_map_brownianScale (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] :
    Measurable fun r : ℝ≥0 ↦ ρ.map (CadlagPath.brownianScale r) := by
  exact Kallenberg.Internal.LocalTime.measurable_map_brownianScale ρ

/-- Check of `brownianScaleMixture`: its value on a measurable set `A` is
`(2 π)^{-1/2} ∫_0^∞ ρ (S_r⁻¹ A) r^{-3/2} dr`. -/
theorem brownianScaleMixture_apply (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
    brownianScaleMixture ρ A =
      ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ∫⁻ r, ρ (CadlagPath.brownianScale r ⁻¹' A) * ENNReal.ofReal ((r : ℝ) ^ (-(3 / 2) : ℝ)) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.LocalTime.brownianScaleMixture_apply ρ hA

end Scaling

/-! ### Checks of the definitions: the normalized excursion law of Brownian motion -/

section BrownianNormalization

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ} {ν : Measure (CadlagPath ℝ)}

/-- [kallenberg2021], before Theorem 29.15: Brownian motion satisfies the hypotheses of the
excursion theory at `0`: it starts at `0`, it is regenerative at `0`, and the closure of the set of
its zeros is almost surely perfect. -/
theorem isRegenerativeAt_zero_of_isFiltrationBrownianReal (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t) :
    (∀ᵐ ω ∂P, (X ω).1 0 = 0) ∧ IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 0 (P.map fun ω t ↦ (X ω).1 t) P ∧
      ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt 0)) := by
  exact Kallenberg.Internal.LocalTime.isRegenerativeAt_zero_of_isFiltrationBrownianReal h𝓕 hX

/-- [kallenberg2021], before Theorem 29.15: there is exactly one normalized excursion law of
Brownian motion. -/
theorem existsUnique_isBrownianExcursionLaw : ∃! ν, IsBrownianExcursionLaw ν := by
  exact Kallenberg.Internal.LocalTime.existsUnique_isBrownianExcursionLaw

/-- Check of `IsBrownianExcursionLaw`: the law can be read on any `X` that is a Brownian motion for
a complete right-continuous filtration. The local time `L` of `X` at `0`, given by Tanaka's formula,
is the excursion local time normalized by `ν` iff `ν` is the normalized excursion law of Brownian
motion. The constant `c` is `0`, since `X` spends no time at `0`. -/
theorem isExcursionLocalTime_iff_isBrownianExcursionLaw (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) :
    IsExcursionLocalTime 𝓕 P 0 X ν 0 L ↔ IsBrownianExcursionLaw ν := by
  exact Kallenberg.Internal.LocalTime.isExcursionLocalTime_iff_isBrownianExcursionLaw h𝓕 hX hL

/-- Check of `IsBrownianExcursionLaw`: almost every excursion is a continuous path that starts at
`0`. -/
theorem ae_continuous_of_isBrownianExcursionLaw (hν : IsBrownianExcursionLaw ν) : ∀ᵐ u ∂ν, Continuous u.1 ∧ u.1 0 = 0 := by
  exact Kallenberg.Internal.LocalTime.ae_continuous_of_isBrownianExcursionLaw hν

/-- [kallenberg2021], proof of Theorem 29.15, check of the constant `(2 π)^{-1/2}`: the law of the
length under the normalized excursion law `ν` has the density `(2 π)^{-1/2} r^{-3/2}` on `(0, ∞)`.
This is the Lévy measure of Theorem 16.12. -/
theorem map_excursionLength_of_isBrownianExcursionLaw (hν : IsBrownianExcursionLaw ν) :
    ν.map (CadlagPath.excursionLength 0) =
      (lebesgueNNReal.withDensity fun r ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))).map ((↑) : ℝ≥0 → ℝ≥0∞) := by
  exact Kallenberg.Internal.LocalTime.map_excursionLength_of_isBrownianExcursionLaw hν

/-- [kallenberg2021], proof of Theorem 29.15, formula (9): `ν ∘ S_r⁻¹ = r^{1/2} ν` for `r > 0`. -/
theorem map_brownianScale_of_isBrownianExcursionLaw (hν : IsBrownianExcursionLaw ν) {r : ℝ≥0} (hr : 0 < r) :
    ν.map (CadlagPath.brownianScale r) = NNReal.sqrt r • ν := by
  exact Kallenberg.Internal.LocalTime.map_brownianScale_of_isBrownianExcursionLaw hν hr

end BrownianNormalization

end Kallenberg

