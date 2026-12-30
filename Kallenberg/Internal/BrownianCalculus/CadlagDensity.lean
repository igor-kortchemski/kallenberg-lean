/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results

Regular version of the density process; absolute continuity from completeness.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DensityChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section DensityCadlag

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], before Lemma 19.18, by Theorem 9.28: if `𝓕` is right-continuous and complete
for `P`, the density process has a version with right-continuous paths with left limits, for every
`ω`. -/
theorem exists_isLocalDensity_isCadlag [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) :
    ∃ Z : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z ∧ ∀ ω, IsCadlag fun t ↦ Z t ω := by
  obtain ⟨Z₀, hZ₀⟩ := (exists_isLocalDensity_iff_and_unique (𝓕 := 𝓕) (P := P) (Q := Q)).1.mpr hQP
  have hmart : Martingale Z₀ 𝓕 P := martingale_of_isLocalDensity hZ₀
  obtain ⟨Z, _, hZcad, hZver, -⟩ := Kallenberg.martingale_exists_isCadlag_version hmart
  refine ⟨Z, ⟨?_, ?_, ?_⟩, hZcad⟩
  · intro t
    exact Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq h𝓕 (hZ₀.stronglyAdapted t) (hZver t)
  · intro t
    filter_upwards [hZ₀.nonneg t, hZver t] with ω hω hEq
    exact hEq ▸ hω
  · intro t A hA
    rw [hZ₀.measure_eq t A hA]
    exact setLIntegral_congr_fun_ae ((𝓕.le t) A hA) ((hZver t).mono fun ω hEq _ ↦ by rw [hEq])

/-- A consequence of completeness, for the null sets of the whole space: if `𝓕` is complete for `P`
and `Q = Z_t · P` on `𝓕 t` for every `t`, then `Q ≪ P` on the whole σ-field, and `Z` is uniformly
integrable. So both sides of Lemma 19.18 (ii) are then true. Without completeness this fails, see
`exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate`. -/
theorem absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) :
    Q ≪ P ∧ UniformIntegrable Z 1 P := by
  have hAC : Q ≪ P := fun A hPA =>
    hZ.absolutelyContinuous_on (h𝓕.measurableSet_of_null 0 A hPA) hPA
  refine ⟨hAC, ?_⟩
  let ζ : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal
  have hζ_int : Integrable ζ P := Measure.integrable_toReal_rnDeriv
  have hZcond : ∀ t : ℝ≥0, Z t =ᵐ[P] P[ζ | 𝓕 t] := by
    intro t
    refine ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 t) (m₀ := m) (𝓕.le t)
      hζ_int ?_ ?_ (hZ.stronglyAdapted t).aestronglyMeasurable
    · intro s _ _
      exact (hZ.integrable t).1.integrableOn
    · intro s hA _
      calc
        ∫ ω in s, Z t ω ∂P = Q.real s := by
          have h := (hZ.setIntegral_eq t (X := fun _ : Ω ↦ (1 : ℝ)) measurable_const).2 hA
          rw [setIntegral_const, smul_eq_mul, mul_one] at h
          simpa using h.symm
        _ = ∫ ω in s, ζ ω ∂P := (Measure.setIntegral_toReal_rnDeriv hAC s).symm
  have hUIcond : UniformIntegrable (fun t : ℝ≥0 ↦ P[ζ | 𝓕 t]) 1 P :=
    hζ_int.uniformIntegrable_condExp (ℱ := fun t : ℝ≥0 ↦ 𝓕 t) (fun t ↦ 𝓕.le t)
  exact hUIcond.ae_eq fun t ↦ (hZcond t).symm

end DensityCadlag

end Kallenberg.Internal.BrownianCalculus
