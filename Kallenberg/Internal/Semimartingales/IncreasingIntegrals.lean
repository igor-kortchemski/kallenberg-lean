/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability

/-! # Integrals for increasing processes

Stopping and measurability of the integral `increasingIntegral f A` of a nonnegative process for an
increasing process `A`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The integral with respect to a stopped nondecreasing process is the stopped integral. -/
theorem increasingIntegral_stoppedProcess_eq {f : ℝ≥0 → Ω → ℝ≥0∞} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (τ : Ω → WithTop ℝ≥0)
    (hmono : Monotone fun t ↦ A t ω) (hrc : IsRightContinuous fun t ↦ A t ω) (h0 : A 0 ω = 0) (t : ℝ≥0) :
    increasingIntegral f (stoppedProcess A τ) t ω = increasingIntegral f A (min (t : WithTop ℝ≥0) (τ ω)).untopA ω := by
  cases h : τ ω with
  | top =>
    have h1 : (fun s ↦ stoppedProcess A τ s ω) = fun s ↦ A s ω :=
      funext fun s ↦ stoppedProcess_eq_of_le (by rw [h]; exact le_top)
    simp only [increasingIntegral, h1, untopA_min_top]
  | coe c => rw [increasingIntegral_stoppedProcess hmono hrc h0 h, untopA_min_coe]

/-- For a nondecreasing adapted process `R` and a predictable process `V`, the variables
`(|V|^k · R)_t` are almost surely measurable. -/
theorem aemeasurable_increasingIntegral_pow {R V : ℝ≥0 → Ω → ℝ} (hR : Adapted 𝓕 R) (hmono : ∀ ω, Monotone fun t ↦ R t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ R t ω) (hV : IsPredictableProcess 𝓕 P V) (k : ℕ) (t : ℝ≥0) :
    AEMeasurable (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ k) R t) P := by
  obtain ⟨U, hU, hVU⟩ := hV
  have h1 : IsStronglyProgressive 𝓕 fun s ω ↦ ‖U s ω‖ₑ ^ k := fun s ↦
    ((ENNReal.continuous_pow k).comp continuous_enorm).comp_stronglyMeasurable (hU.isStronglyProgressive s)
  have h2 := adapted_increasingIntegral_of_isCadlag hR hmono hrc h1 t
  refine (h2.mono (𝓕.le t) le_rfl).aemeasurable.congr ?_
  filter_upwards [hVU] with ω h
  simp only [increasingIntegral, h]

/-- For an increasing process `Q` and a predictable process `V`, the variables `(V² · Q)_t` are
almost surely measurable. -/
theorem aemeasurable_increasingIntegral_sq {Q V : ℝ≥0 → Ω → ℝ} (hQ : IsIncreasingProcess 𝓕 Q)
    (hV : IsPredictableProcess 𝓕 P V) (t : ℝ≥0) :
    AEMeasurable (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t) P := by
  obtain ⟨U, hU, hVU⟩ := hV
  have h1 : IsStronglyProgressive 𝓕 fun s ω ↦ ‖U s ω‖ₑ ^ 2 := fun s ↦
    ((ENNReal.continuous_pow 2).comp continuous_enorm).comp_stronglyMeasurable (hU.isStronglyProgressive s)
  have h2 := adapted_increasingIntegral_of_isCadlag hQ.adapted hQ.mono hQ.isRightContinuous h1 t
  refine (h2.mono (𝓕.le t) le_rfl).aemeasurable.congr ?_
  filter_upwards [hVU] with ω h
  simp only [increasingIntegral, h]

end Kallenberg.Internal.Semimartingales
