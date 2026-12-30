/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.LocalTime.DefinitionsExcursion

/-! # Definitions: excursions of Brownian motion

[kallenberg2021], Theorem 29.13 to Corollary 29.18.

Conventions, in addition to those of `Kallenberg.LocalTime.DefinitionsExcursion`:
* **Inverse local time.** `T_s = inf {t ≥ 0 ; L_t > s}` is the existing `inverseRate L s`, for a
  level `s : ℝ≥0`. Its value is `∞` from the level `L_∞` on. It is read in `[0, ∞]` through
  `timeToENNReal`.
* **Brownian motion in excursion theory** is a random path `X : Ω → CadlagPath ℝ` such that
  `t ↦ X_t` is an `𝓕`-Brownian motion. All its paths are right-continuous with left limits, and
  almost all are continuous. The statements on local times alone are for a process `ℝ≥0 → Ω → ℝ`, as
  in the library; they apply to such an `X`.
* **Normalization.** The excursion law of Brownian motion is the one for which the excursion local
  time is that of Tanaka's formula, with `|B|` and not `B ∨ 0`; see `IsBrownianExcursionLaw`. It is
  a measure on the space of paths, not attached to one Brownian motion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

/-! ### Definitions: scaling and reflection of paths, excursions of a given length -/

namespace MeasureTheory

/-- The path `t ↦ √r f(t / r)` is right-continuous with left limits if `f` is. For `r = 0` it is the
path `0`. -/
theorem isCadlag_sqrt_mul_comp_div {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (r : ℝ≥0) : IsCadlag fun t : ℝ≥0 ↦ √(r : ℝ) * f (t / r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr' : 0 < r := pos_iff_ne_zero.2 hr
    have hc : Continuous fun t : ℝ≥0 ↦ t / r := by fun_prop
    have h : IsCadlag fun t : ℝ≥0 ↦ f (t / r) := by
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · exact (hf.isRightContinuous (a / r)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s hs ↦ div_lt_div_of_pos_right (Set.mem_Ioi.1 hs) hr'⟩)
      · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (a / r)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s hs ↦ div_lt_div_of_pos_right (Set.mem_Iio.1 hs) hr'⟩)⟩
    exact h.continuous_comp (continuous_const.mul continuous_id)

/-- [kallenberg2021], before Theorem 29.15: the scaling operator `(S_r f)_t = r^{1/2} f_{t / r}` on
the space of paths, for `r > 0`. For `r = 0` the value is the path `0`. -/
noncomputable def CadlagPath.brownianScale (r : ℝ≥0) (f : CadlagPath ℝ) : CadlagPath ℝ :=
  ⟨fun t ↦ √(r : ℝ) * f.1 (t / r), isCadlag_sqrt_mul_comp_div f.2 r⟩

/-- The path `-f`. -/
def CadlagPath.reflect (f : CadlagPath ℝ) : CadlagPath ℝ := ⟨fun t ↦ -f.1 t, f.2.continuous_comp continuous_neg⟩

/-- [kallenberg2021], Theorem 29.15: the set of the excursion paths from `a` of length `l`. It is
meant for `l > 0`; for `l = 0` it is empty. -/
def excursionPathsOfLength {S : Type*} [TopologicalSpace S] (a : S) (l : ℝ≥0∞) : Set (CadlagPath S) :=
  {u ∈ excursionPaths a | u.excursionLength a = l}

end MeasureTheory

namespace ProbabilityTheory

/-! ### Definitions: characteristics of a generalized subordinator -/

section Subordinators

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 29.13: `T` is a generalized subordinator, that is, a
non-decreasing Lévy process with possibly infinite jumps, with characteristics `(c, ρ)`. Here
`c ≥ 0` is the drift and the Lévy measure `ρ` is a measure on `(0, ∞]`. This means that `T` is a
subordinator `Y` with characteristics `(c, ρ)` on `(0, ∞)`, killed at an independent exponential
time of rate `ρ {∞}`, which is finite and can be `0`. As for `IsExtendedSubordinator`, `Y` and the
killing time are on the given probability space, which can need an extension. -/
def HasExtendedSubordinatorCharacteristics (T : ℝ≥0 → Ω → ℝ≥0∞) (c : ℝ≥0) (ρ : Measure ℝ≥0∞) (P : Measure Ω) : Prop :=
  ρ {0} = 0 ∧ ∃ (Y : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (q : ℝ≥0), ρ {∞} = q ∧ IsKilledSubordinator T Y ζ q P ∧
    HasNonnegCharacteristics (P.map (Y 1)) c ((ρ.restrict {∞}ᶜ).map ENNReal.toReal)

end Subordinators

/-! ### Definitions: the Brownian excursion law -/

section BrownianExcursions

/-- [kallenberg2021], before Theorem 29.15: `ν` is the normalized excursion law of Brownian motion,
on the space of paths. For a Brownian motion `X`, the excursion local time at `0` normalized by `ν`
is the local time `L` of Tanaka's formula. The law does not depend on the choice of `X`, see
`existsUnique_isBrownianExcursionLaw` and `isExcursionLocalTime_iff_isBrownianExcursionLaw`. -/
def IsBrownianExcursionLaw (ν : Measure (CadlagPath ℝ)) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : Ω → CadlagPath ℝ) (L : ℝ≥0 → Ω → ℝ) (c : ℝ≥0),
    IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianReal 𝓕 P (fun t ω ↦ (X ω).1 t) ∧
      IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L ∧ IsExcursionLocalTime 𝓕 P 0 X ν c L

/-- [kallenberg2021], formula (7) of Chapter 29: the measure
`(2 π)^{-1/2} ∫_0^∞ (ρ ∘ S_r⁻¹) r^{-3/2} dr`, for a law `ρ` on the space of paths. It is meant for
an s-finite `ρ`: then the family `r ↦ ρ ∘ S_r⁻¹` is measurable, see `measurable_map_brownianScale`,
and the values are in `brownianScaleMixture_apply`. -/
noncomputable def brownianScaleMixture (ρ : Measure (CadlagPath ℝ)) : Measure (CadlagPath ℝ) :=
  (lebesgueNNReal.withDensity fun r ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))).bind fun r ↦
    ρ.map (CadlagPath.brownianScale r)

/-- [kallenberg2021], Theorem 29.15: `ρ` is the law `ν̂` of the Brownian excursions of length one,
positive or negative: a probability measure on the excursions of length one whose scale mixture is
the normalized excursion law of Brownian motion. -/
structure IsUnitBrownianExcursionLaw (ρ : Measure (CadlagPath ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ρ
  measure_compl : ρ (excursionPathsOfLength 0 1)ᶜ = 0
  isBrownianExcursionLaw : IsBrownianExcursionLaw (brownianScaleMixture ρ)

/-- [kallenberg2021], after Theorem 29.15: the law `ν̂₊`, for `ρ = ν̂`: the law `ρ` conditioned on
the set of the nonnegative paths. A nonnegative excursion from `0` is positive on the open interval
between the time `0` and its end. -/
noncomputable def positiveExcursionPart (ρ : Measure (CadlagPath ℝ)) : Measure (CadlagPath ℝ) := cond ρ {u | ∀ t, 0 ≤ u.1 t}

/-- [kallenberg2021], after Theorem 29.15: the law `ν̂₋`, for `ρ = ν̂`: the law `ρ` conditioned on
the set of the nonpositive paths. -/
noncomputable def negativeExcursionPart (ρ : Measure (CadlagPath ℝ)) : Measure (CadlagPath ℝ) := cond ρ {u | ∀ t, u.1 t ≤ 0}

/-- [kallenberg2021], after Theorem 29.15: `Y` is a normalized Brownian excursion: a random path,
measurable as a map into the space of paths, with law `ν̂₊`. -/
def IsNormalizedBrownianExcursion {Ω : Type*} {m : MeasurableSpace Ω} (Y : Ω → CadlagPath ℝ) (P : Measure Ω) : Prop :=
  Measurable Y ∧ ∃ ρ, IsUnitBrownianExcursionLaw ρ ∧ HasLaw Y (positiveExcursionPart ρ) P

end BrownianExcursions

/-! ### Definitions: squared Bessel processes -/

/-- [kallenberg2021], before Corollary 14.12 and Theorem 29.17: `X` is, on the time interval
`[0, 1]`, a squared Bessel process of integer order `d` started at `0`: it has almost surely
continuous paths, and the law of `|W|²`, for a Brownian motion `W` in `ℝᵈ`, as a random element of
the space of all functions on `[0, 1]`. -/
structure IsSquaredBesselOnUnitInterval {Ω : Type*} {m : MeasurableSpace Ω} (d : ℕ) (X : I → Ω → ℝ) (P : Measure Ω) : Prop where
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  exists_identDistrib : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure P' ∧ IsBrownianVec W P' ∧
      IdentDistrib (fun ω t ↦ X t ω) (fun ω (t : I) ↦ ‖W (unitInterval.toNNReal t) ω‖ ^ 2) P P'

end ProbabilityTheory
