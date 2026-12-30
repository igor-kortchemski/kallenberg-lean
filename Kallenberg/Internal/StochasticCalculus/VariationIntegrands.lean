/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Integrands for a process of locally finite variation

Bounded progressive processes are integrands for a continuous process of locally finite variation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A progressive process that is almost surely bounded on each `[0, t]` belongs to `L(A)`, for a
continuous process `A` of locally finite variation. -/
theorem isVariationIntegrand_of_bounded {A V : ℝ≥0 → Ω → ℝ} (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A) (hV : IsStronglyProgressive 𝓕 V)
    (hb : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V s ω| ≤ C) : IsVariationIntegrand 𝓕 P A V := by
  refine ⟨hV, ?_⟩
  filter_upwards [hAcont, hAvar, hb] with ω hAc hAv hbω t
  obtain ⟨C, hC⟩ := hbω t
  have hbound : ∀ s ∈ Set.Ioc 0 t, ‖V s ω‖ₑ ≤ ENNReal.ofReal C := fun s hs ↦ by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC s hs.2)
  refine (setLIntegral_mono measurable_const hbound).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (pathVariationMeasure_Ioc_lt_top hAv hAc.isRightContinuous t)

end Kallenberg.Internal.StochasticCalculus
