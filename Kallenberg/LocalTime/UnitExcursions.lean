/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.UnitMixture
public import Kallenberg.Internal.LocalTime.UnitLaw
public import Kallenberg.Internal.LocalTime.UnitPaths
public import Kallenberg.Internal.LocalTime.ExcursionSigns
public import Kallenberg.Internal.LocalTime.TanakaTransform
public import Kallenberg.Internal.LocalTime.PositiveHeight
public import Kallenberg.Internal.LocalTime.AbsoluteHeight

/-! # Excursions of unit length, signs and heights

[kallenberg2021], 29.15, 29.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 29.15: the Brownian excursion -/

section BrownianExcursion

/-- [kallenberg2021], Theorem 29.15: let `ν` be the normalized excursion law of Brownian motion.
Then there is a unique probability measure `ν̂` on the set of the excursions of length one such that
`ν = (2 π)^{-1/2} ∫_0^∞ (ν̂ ∘ S_r⁻¹) r^{-3/2} dr`. -/
theorem existsUnique_eq_brownianScaleMixture {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) :
    ∃! ρ : Measure (CadlagPath ℝ), IsProbabilityMeasure ρ ∧ ρ (excursionPathsOfLength 0 1)ᶜ = 0 ∧ ν = brownianScaleMixture ρ := by
  exact Kallenberg.Internal.LocalTime.existsUnique_eq_brownianScaleMixture hν

/-- [kallenberg2021], Theorem 29.15, without naming `ν`: the law `ν̂` of the Brownian excursions of
length one exists and is unique. -/
theorem existsUnique_isUnitBrownianExcursionLaw : ∃! ρ, IsUnitBrownianExcursionLaw ρ := by
  exact Kallenberg.Internal.LocalTime.existsUnique_isUnitBrownianExcursionLaw

/-- [kallenberg2021], after Theorem 29.15: an excursion of length one is almost surely positive or
negative, with probability `1/2` each, and `ν̂ = (ν̂₊ + ν̂₋) / 2`. By symmetry, `ν̂₋` is the image
of `ν̂₊` by `u ↦ -u`. -/
theorem eq_half_smul_positiveExcursionPart_add_negativeExcursionPart {ρ : Measure (CadlagPath ℝ)} (hρ : IsUnitBrownianExcursionLaw ρ) :
    ρ {u | ∀ t, 0 ≤ u.1 t} = 1 / 2 ∧ ρ {u | ∀ t, u.1 t ≤ 0} = 1 / 2 ∧
      ρ = (1 / 2 : ℝ≥0∞) • (positiveExcursionPart ρ + negativeExcursionPart ρ) ∧
      negativeExcursionPart ρ = (positiveExcursionPart ρ).map CadlagPath.reflect := by
  exact Kallenberg.Internal.LocalTime.eq_half_smul_positiveExcursionPart_add_negativeExcursionPart hρ

/-- Check of `IsNormalizedBrownianExcursion`: a normalized Brownian excursion is almost surely a
continuous path, positive on `(0, 1)`, and `0` at the time `0` and from the time `1` on. -/
theorem ae_pos_iff_of_isNormalizedBrownianExcursion {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → CadlagPath ℝ}
    (hY : IsNormalizedBrownianExcursion Y P) :
    ∀ᵐ ω ∂P, Continuous (Y ω).1 ∧ ∀ t : ℝ≥0, 0 ≤ (Y ω).1 t ∧ (0 < (Y ω).1 t ↔ 0 < t ∧ t < 1) := by
  exact Kallenberg.Internal.LocalTime.ae_pos_iff_of_isNormalizedBrownianExcursion hY

end BrownianExcursion

/-! ### 29.16: the height of a Brownian excursion -/

section Height

/-- [kallenberg2021], Lemma 29.16: under the normalized excursion law `ν` of Brownian motion, the
set of the excursions `u` with `sup_t u_t > h` has the measure `(2 h)⁻¹`, for every `h > 0`. The
normalization by Tanaka's formula is the one of Theorem 29.15. -/
theorem measure_exists_lt_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) {h : ℝ≥0} (hh : 0 < h) :
    ν {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < u.1 t} = (2 * h : ℝ≥0∞)⁻¹ := by
  exact Kallenberg.Internal.LocalTime.measure_exists_lt_of_isBrownianExcursionLaw hν hh

/-- Check of the constant in Lemma 29.16: the set of the excursions `u` with `sup_t |u_t| > h` has
the measure `h⁻¹`. This agrees with Tanaka's formula: `|B| - L` is a martingale, so that the mean of
`L` is `h` at the first time where `|B| = h`. -/
theorem measure_exists_lt_abs_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) {h : ℝ≥0} (hh : 0 < h) :
    ν {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < |u.1 t|} = (h : ℝ≥0∞)⁻¹ := by
  exact Kallenberg.Internal.LocalTime.measure_exists_lt_abs_of_isBrownianExcursionLaw hν hh

end Height

end Kallenberg

