/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.PotentialZeroExtension
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes

/-! # Auxiliary results: Measurable restriction and self minorant

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section Killed

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `valueInDomain`: for a function which is measurable on `D`, the process is adapted; for
a path started in `D`, it is `f(X_t)` before `ζ_D`. -/
theorem adapted_valueInDomain_and_eq (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable (D.domRestrict f)) :
    Adapted (Filtration.pathRightCont Continuous) (valueInDomain D f) ∧
      ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), ω.1 0 ∈ D → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω →
        valueInDomain D f t ω = (f (ω.1 t)).toReal := by
  have h_ind : Measurable (D.indicator f) :=
    measurable_indicator_of_measurable_domRestrict hD.measurableSet hf
  refine ⟨?_, ?_⟩
  · intro t
    exact (h_ind.comp (Kallenberg.Internal.LocalTime.adapted_pathRightCont
      (E := EuclideanSpace ℝ (Fin d)) t)).ennreal_toReal
  · intro ω hω0 t ht
    have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0 t).1 ht t le_rfl
    dsimp [valueInDomain]
    rw [Set.indicator_of_mem hmem]

/-- Check of `IsGreatestHarmonicMinorant`: a harmonic function `h ≥ 0` is its own greatest harmonic
minorant. -/
theorem isGreatestHarmonicMinorant_self {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h D) (h0 : ∀ x ∈ D, 0 ≤ h x) :
    IsGreatestHarmonicMinorant (fun x ↦ ENNReal.ofReal (h x)) h D := by
  refine ⟨hh, fun x _ ↦ le_rfl, ?_⟩
  intro k _ hle x hx
  have hmono := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := h x)) (hle x hx)
  rw [ENNReal.toReal_ofReal' (r := k x), ENNReal.toReal_ofReal (h0 x hx)] at hmono
  exact (le_max_left (k x) 0).trans hmono

end Killed

end Kallenberg.Internal.PotentialTheory
