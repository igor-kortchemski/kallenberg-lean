/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.BrownianDensities

/-! # Brownian Markov families and potential densities

[kallenberg2021], Chapter 29. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: Brownian motion -/

section Brownian

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- The laws of Brownian motion in `ℝ^d` form exactly one family, and it is a Markov family for the
right-continuous filtration. The same holds in `ℝ`. -/
theorem existsUnique_isBrownianFamily_and_isMarkovFamily (d : ℕ) :
    (∃! Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))), IsBrownianFamily Q) ∧
      (∀ Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))), IsBrownianFamily Q →
        IsMarkovFamily (fun t ω ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q) ∧
      (∃! Q : Kernel ℝ (ContinuousPath ℝ), IsRealBrownianFamily Q) ∧
      ∀ Q : Kernel ℝ (ContinuousPath ℝ), IsRealBrownianFamily Q →
        IsMarkovFamily (fun t ω ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q := by
  exact Kallenberg.Internal.LocalTime.existsUnique_isBrownianFamily_and_isMarkovFamily d

/-- Check of `brownianDensity`: it is the density of the law of `B_t`, for `t > 0`. -/
theorem map_eq_withDensity_brownianDensity_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {t : ℝ≥0} (ht : 0 < t) :
    P.map (B t) = volume.withDensity (brownianDensity d t) := by
  exact Kallenberg.Internal.LocalTime.map_eq_withDensity_brownianDensity_of_isBrownianVec hB ht

/-- Check of `brownianPotential`: for a measure with density `f`, it is
`U^α f(x) = ∫_0^∞ e^{-α t} E f(x + B_t) dt`, in `[0, ∞]`. -/
theorem brownianPotential_withDensity_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (α : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotential α (volume.withDensity f) x =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (x + B t ω) ∂P ∂lebesgueNNReal := by
  exact Kallenberg.Internal.LocalTime.brownianPotential_withDensity_of_isBrownianVec hB α hf x

end Brownian

end Kallenberg

