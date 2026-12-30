/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.HarmonicPaths
public import Kallenberg.Internal.PotentialTheory.HarmonicRemainder
public import Kallenberg.Internal.PotentialTheory.LiveSampling
public import Kallenberg.Internal.PotentialTheory.RepresentedDrift
public import Kallenberg.Internal.PotentialTheory.SignedMinorant
public import Kallenberg.Internal.PotentialTheory.SplitUniqueness
public import Kallenberg.Internal.PotentialTheory.TerminalMartingale

/-! # Riesz decomposition and greatest harmonic minorants

[kallenberg2021], 34.31. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace Kallenberg

/-! ### Checks of the definitions: the killed motion -/

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.31: the Riesz decomposition -/

/-- [kallenberg2021], Theorem 34.31, (i) ⇔ (ii): let `f ≥ 0` be locally bounded on an open set `D`.
Then `f` is excessive on `D` iff `f = U_A + h` on `D` for a continuous additive functional `A` of
Brownian motion killed at the exit from `D` and a harmonic function `h ≥ 0`. -/
theorem isExcessiveOn_iff_exists_additivePotential_add_harmonic (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hb : ∀ x ∈ D, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x, f y ≤ C) :
    IsExcessiveOn Q f D ↔ ∃ (A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      IsKilledAdditiveFunctional Q D A ∧ InnerProductSpace.HarmonicOnNhd h D ∧ (∀ x ∈ D, 0 ≤ h x) ∧
        ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x) := by
  exact Kallenberg.Internal.PotentialTheory.isExcessiveOn_iff_exists_additivePotential_add_harmonic hQ hD hb

/-- [kallenberg2021], Theorem 34.31 (iii). Let `P_x` be the Brownian laws, let `D` be open, and let
`f` be finite on `D`. In every decomposition `f = U_A + h` on `D` with `A` a killed additive
functional and `h` nonnegative and harmonic on `D`, `A` is a compensator of `-f(X)` on `[0, ζ_D)`
under `P_x` for every `x ∈ D`, for the right-continuous path filtration. If `-f(X)` is extended by
`0` from `ζ_D` on, it can jump at `ζ_D`, for instance when `f = h = 1` and `A = 0`. A compensator on
`[0, ∞)` would have to account for that jump. -/
theorem isCompensatorBefore_of_eq_additivePotential_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfin : ∀ x ∈ D, f x ≠ ∞) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hh : InnerProductSpace.HarmonicOnNhd h D) (h0 : ∀ x ∈ D, 0 ≤ h x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) :
    ∀ x ∈ D, IsCompensatorBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A := by
  exact Kallenberg.Internal.PotentialTheory.isCompensatorBefore_of_eq_additivePotential_add hQ hD hfin hA hh h0 hf

/-- [kallenberg2021], Theorem 34.31 (iv): in every decomposition `f = U_A + h` as in (ii), `h` is
the greatest harmonic minorant of `f` on `D`. It dominates also the harmonic minorants that change
sign. It is enough that `f` be finite on `D`. -/
theorem isGreatestHarmonicMinorant_of_eq_additivePotential_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfin : ∀ x ∈ D, f x ≠ ∞) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hh : InnerProductSpace.HarmonicOnNhd h D) (h0 : ∀ x ∈ D, 0 ≤ h x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) : IsGreatestHarmonicMinorant f h D := by
  exact Kallenberg.Internal.PotentialTheory.isGreatestHarmonicMinorant_of_eq_additivePotential_add hQ hD hfin hA hh h0 hf

/-- [kallenberg2021], Theorem 34.31, uniqueness, from its proof: in the decomposition `f = U_A + h`,
the functional `A` is unique up to indistinguishability under `P_x` for every `x ∈ D`, and `h` is
unique on `D`. -/
theorem indistinguishable_and_eqOn_of_additivePotential_add_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfin : ∀ x ∈ D, f x ≠ ∞) {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hB : IsKilledAdditiveFunctional Q D B) (hh : InnerProductSpace.HarmonicOnNhd h D)
    (hk : InnerProductSpace.HarmonicOnNhd k D) (h0 : ∀ x ∈ D, 0 ≤ h x) (k0 : ∀ x ∈ D, 0 ≤ k x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) (hf' : ∀ x ∈ D, f x = additivePotential Q B 0 x + ENNReal.ofReal (k x)) :
    (∀ x ∈ D, Indistinguishable (Q x) A B) ∧ Set.EqOn h k D := by
  exact Kallenberg.Internal.PotentialTheory.indistinguishable_and_eqOn_of_additivePotential_add_eq hQ hD hfin hA hB hh hk h0 k0 hf hf'

end Killed

end Kallenberg
