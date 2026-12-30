/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.OccupationClock
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.LocalTime.RevuzMeasures

/-! # Auxiliary results: Induction by a bounded density

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Check of `IsInducedAdditiveFunctional`: for a bounded, measurable `f ≥ 0`, the functional
`A_t = ∫_0^t f(X_s) ds` is induced by the measure with density `f`. -/
theorem isInducedAdditiveFunctional_integral {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f)
    (hb : ∃ C, ∀ x, f x ≤ C) :
    IsInducedAdditiveFunctional Q (volume.withDensity fun x ↦ (f x : ℝ≥0∞))
      fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal := by
  let F : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal
  have hF : IsContinuousPathAdditiveFunctional Q F :=
    (Kallenberg.revuzMeasure_integral_eq_withDensity hQ hf hb).1
  refine ⟨hF, fun D hD _ x hx => ?_⟩
  let G : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω},
      (f (ω.1 s) : ℝ) ∂lebesgueNNReal
  have hkilled : IsKilledAdditiveFunctional Q D G :=
    (isKilledAdditiveFunctional_integral_and_additivePotential_eq hQ hD hf hb).1
  have hstopped : stoppedProcess (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) (domainExitTime D) = G :=
    OccupationClock.stopped_integral (f := f) D
  have htotal := StoppedClock.total hQ hD hkilled hx
  have hpot : additivePotential Q G 0 x =
      greenPotential Q D (volume.withDensity fun y ↦ (f y : ℝ≥0∞)) x :=
    (isKilledAdditiveFunctional_integral_and_additivePotential_eq hQ hD hf hb).2 x hx
  rw [hstopped]
  exact htotal.symm.trans hpot

end Kallenberg.Internal.PotentialTheory
