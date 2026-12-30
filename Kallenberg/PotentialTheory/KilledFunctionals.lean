/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.DomainValues
public import Kallenberg.Internal.PotentialTheory.ExitAnnouncement
public import Kallenberg.Internal.PotentialTheory.OccupationClock
public import Kallenberg.Internal.PotentialTheory.StoppedClock

/-! # Additive functionals of killed Brownian motion

[kallenberg2021], 34.29 to 34.32. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace Kallenberg

/-! ### Checks of the definitions: the killed motion -/

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The exit time `ζ_D` of an open set is announced by the times `approachTime`, for the filtration
which is not completed, and for any law of paths started in `D`. So the notions on `[0, ζ_D)` are
not void. -/
theorem isAnnouncedBy_domainExitTime (hD : IsOpen D) {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (h0 : ∀ᵐ ω ∂P, ω.1 0 ∈ D) :
    IsAnnouncedBy (Filtration.pathRightCont Continuous) P (domainExitTime D)
      (approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D) := by
  exact Kallenberg.Internal.PotentialTheory.isAnnouncedBy_domainExitTime hD h0

/-- Check of `valueInDomain`: for an open set `D` and a function `f` which is measurable on `D`, the
process is adapted; for a path started in `D`, it is `f(X_t)` before `ζ_D`, with the value `0` where
`f(X_t) = ∞`. -/
theorem adapted_valueInDomain_and_eq (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable (D.domRestrict f)) :
    Adapted (Filtration.pathRightCont Continuous) (valueInDomain D f) ∧
      ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), ω.1 0 ∈ D → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω →
        valueInDomain D f t ω = (f (ω.1 t)).toReal := by
  exact Kallenberg.Internal.PotentialTheory.adapted_valueInDomain_and_eq hD hf

/-- Check of `IsKilledAdditiveFunctional` and of the potential `U_A`: for a bounded, measurable
`f ≥ 0`, the process `A_t = ∫_0^{t ∧ ζ_D} f(X_s) ds` is a continuous additive functional of the
killed motion, and `U_A = G^D f` on `D`. -/
theorem isKilledAdditiveFunctional_integral_and_additivePotential_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) :
    IsKilledAdditiveFunctional Q D
        (fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      ∀ x ∈ D, additivePotential Q
        (fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) 0 x =
          greenPotential Q D (volume.withDensity fun y ↦ (f y : ℝ≥0∞)) x := by
  exact Kallenberg.Internal.PotentialTheory.isKilledAdditiveFunctional_integral_and_additivePotential_eq hQ hD hf hb

/-- Check of `IsGreatestHarmonicMinorant`: a harmonic function `h ≥ 0` is its own greatest harmonic
minorant. -/
theorem isGreatestHarmonicMinorant_self {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h D) (h0 : ∀ x ∈ D, 0 ≤ h x) :
    IsGreatestHarmonicMinorant (fun x ↦ ENNReal.ofReal (h x)) h D := by
  exact Kallenberg.Internal.PotentialTheory.isGreatestHarmonicMinorant_self hh h0

end Killed

end Kallenberg
