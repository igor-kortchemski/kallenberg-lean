/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.KilledLaplace
public import Kallenberg.Internal.LocalTime.ClockRange
public import Kallenberg.Internal.LocalTime.LengthMeasurable
public import Kallenberg.Internal.LocalTime.PoissonLengths
public import Kallenberg.Internal.LocalTime.GapOccupation
public import Kallenberg.Internal.LocalTime.InverseLaplace
public import Kallenberg.Internal.LocalTime.ExcursionKilling

/-! # The inverse local time and its killing

[kallenberg2021], 29.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 29.13: the inverse local time -/

/-- Check of `HasExtendedSubordinatorCharacteristics`: such a process is an extended subordinator,
and its Laplace transform is `E e^{-u T_s} = exp (-s (c u + ∫ (1 - e^{-u x}) ρ(dx)))` for `u > 0`,
where `e^{-∞} = 0`. The mass of `ρ` at `∞` is the killing rate. -/
theorem isExtendedSubordinator_and_integral_expNeg_of_hasExtendedSubordinatorCharacteristics {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0 → Ω → ℝ≥0∞} {c : ℝ≥0} {ρ : Measure ℝ≥0∞} (hT : HasExtendedSubordinatorCharacteristics T c ρ P) :
    IsExtendedSubordinator T P ∧ ∀ u : ℝ≥0, 0 < u → ∀ s : ℝ≥0,
      ∫ ω, ENNReal.expNeg (u * T s ω) ∂P = ENNReal.expNeg (s * (c * u + ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg (u * x)) ∂ρ)) := by
  exact Kallenberg.Internal.LocalTime.isExtendedSubordinator_and_integral_expNeg_of_hasExtendedSubordinatorCharacteristics hT

section InverseLocalTime

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

omit m in
/-- Check of `inverseRate`: for every path, `T_s < ∞` iff `s < L_∞`. -/
theorem inverseRate_ne_top_iff_lt_terminalValue (L : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    inverseRate L (s : ℝ) ω ≠ ⊤ ↔ (s : ℝ≥0∞) < terminalValue L ω := by
  exact Kallenberg.Internal.LocalTime.inverseRate_ne_top_iff_lt_terminalValue L s ω

omit [IsProbabilityMeasure P] in
/-- Check for Theorems 29.13 and 29.15: the length of an excursion is measurable for the completion
of every s-finite measure on the path space. So the image of `ν` by the length, and the integrals of
the length, have their usual meaning. -/
theorem aemeasurable_excursionLength (μ : Measure (CadlagPath S)) [SFinite μ] : AEMeasurable (CadlagPath.excursionLength a) μ := by
  exact Kallenberg.Internal.LocalTime.aemeasurable_excursionLength μ

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 29.13 (i), first part: let `X` start at `a`, with excursion local time
`L`, excursion law `ν` and constant `c`, and let `ξ` be an excursion point process, on an extension
of the probability space. Then `T = L⁻¹` is a generalized subordinator, on this extension, with
drift `c` and Lévy measure the image of `ν` by the length, on `(0, ∞]`. In particular it is killed
at the rate `ν {l = ∞}`. The regenerative property enters only through the existence of `ξ`. If `a`
is absorbing, then `ν = 0` and `T_s = c s`. -/
theorem hasExtendedSubordinatorCharacteristics_inverseRate (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    HasExtendedSubordinatorCharacteristics (fun s ω ↦ timeToENNReal (inverseRate L (s : ℝ) (π ω))) c (ν.map (CadlagPath.excursionLength a)) P' := by
  exact Kallenberg.Internal.LocalTime.hasExtendedSubordinatorCharacteristics_inverseRate h0 hL hξ

/-- Check of `hasExtendedSubordinatorCharacteristics_inverseRate`, without any extension: the
Laplace transform `E e^{-u T_s} = exp (-s (c u + ∫ (1 - e^{-u l}) dν))` for `u > 0`, where
`e^{-∞} = 0`. An excursion of infinite length contributes `1` to the integrand. -/
theorem integral_expNeg_inverseRate (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L) {u : ℝ≥0} (hu : 0 < u)
    (s : ℝ≥0) :
    ∫ ω, ENNReal.expNeg (u * timeToENNReal (inverseRate L (s : ℝ) ω)) ∂P =
      ENNReal.expNeg (s * (c * u + ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg (u * w.excursionLength a)) ∂ν)) := by
  exact Kallenberg.Internal.LocalTime.integral_expNeg_inverseRate h0 hL hu s

omit [IsProbabilityMeasure P] [BorelSpace S] in
/-- [kallenberg2021], Theorem 29.13 (i), last part: almost surely the finite values of `T = L⁻¹` are
the points of `Ξ'`, the set of the points of `Ξ` that are not isolated from the right. The points of
the closure of `Ξ` that are isolated from the right are the left ends of the gaps. -/
theorem ae_range_inverseRate_eq (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    ∀ᵐ ω ∂P, {t : ℝ≥0 | ∃ s : ℝ≥0, inverseRate L (s : ℝ) ω = t} = (X ω).timesAt a \ gapStarts ((X ω).timesAt a) := by
  exact Kallenberg.Internal.LocalTime.ae_range_inverseRate_eq hL

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 29.13 (ii): almost surely `T_s = c s + ∫_0^s ∫ l(u) ξ(dr du)` for all
`s ≥ 0` together, in `[0, ∞]`. The levels are in `[0, s]`. For `s ≥ L_∞` both sides are `∞`: the
integral contains the infinite excursion, at the level `L_∞`. So the points of `ξ` above `L_∞`,
which do not come from `X`, have no influence. The process `ξ` is on an extension of the probability
space. -/
theorem ae_inverseRate_eq_add_lintegral (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    ∀ᵐ ω ∂P', ∀ s : ℝ≥0, timeToENNReal (inverseRate L (s : ℝ) (π ω)) =
      c * s + ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω := by
  exact Kallenberg.Internal.LocalTime.ae_inverseRate_eq_add_lintegral h0 hL hξ

end InverseLocalTime

end Kallenberg

