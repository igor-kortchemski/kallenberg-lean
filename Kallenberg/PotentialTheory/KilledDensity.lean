/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
public import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
public import Kallenberg.Internal.PotentialTheory.KilledDensityDecay
public import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials

/-! # Killed Brownian densities and Green potentials

[kallenberg2021], 34.7, 34.9, 34.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: killed Brownian motion -/

section Brownian

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], before Theorem 34.7: for `t > 0` and `x ∈ D`, the function `p_t^D(x, ·)` is
nonnegative and it is the transition density of Brownian motion killed at the exit from `D`. -/
theorem killedDensity_nonneg_and_killedTransitionENNReal_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) :
    (∀ x y, 0 ≤ killedDensity Q D t x y) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f → ∀ x ∈ D,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x = ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y := by
  exact Kallenberg.Internal.PotentialTheory.killedDensity_nonneg_and_killedTransitionENNReal_eq hQ hD ht

/-- [kallenberg2021], before Theorem 34.8: the Green function is the occupation density of the
killed process: `E_x ∫_0^ζ f(X_t) dt = ∫ g^D(x, y) f(y) dy = G^D f(x)` for every measurable `f ≥ 0`
and `x ∈ D`. Both sides may be infinite, and `D` need not be Greenian. -/
theorem lintegral_lintegral_lt_domainExitTime_eq_greenPotential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 t) ∂lebesgueNNReal ∂Q x = ∫⁻ y, greenFunction Q D x y * f y ∧
      greenPotential Q D (volume.withDensity f) x = ∫⁻ y, greenFunction Q D x y * f y := by
  exact Kallenberg.Internal.PotentialTheory.lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD hf hx

/-! ### 34.7, 34.9, 34.10: killed density and Green potentials -/

/-- [kallenberg2021], Theorem 34.7 (i) (Hunt): for an open set `D` and `t > 0`, the density `p_t^D`
is symmetric, and continuous on `D × D`. -/
theorem killedDensity_comm_and_continuousOn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) :
    (∀ x y, killedDensity Q D t x y = killedDensity Q D t y x) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ killedDensity Q D t p.1 p.2) (D ×ˢ D) := by
  exact Kallenberg.Internal.PotentialTheory.killedDensity_comm_and_continuousOn hQ hD ht

/-- [kallenberg2021], Theorem 34.7 (ii): for `t > 0`, a regular boundary point `a` of an open set
`D`, and `y ∈ D`, `p_t^D(x, y) → 0` as `x → a` in `D`. The book also assumes `y ∈ D`; it is not
needed. -/
theorem tendsto_killedDensity_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {a : EuclideanSpace ℝ (Fin d)} (ha : IsRegularBoundaryPoint Q D a) {y : EuclideanSpace ℝ (Fin d)} :
    Tendsto (fun x ↦ killedDensity Q D t x y) (𝓝[D] a) (𝓝 0) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_killedDensity_of_isRegularBoundaryPoint hQ hD ht ha

/-- [kallenberg2021], Lemma 34.9: for an open set `D` of `ℝ^d`, `d ≥ 1`, bounded if `d ≤ 2`, the
integrals `∫_t^∞ p_s^D(x, y) ds` tend to `0` as `t → ∞`, uniformly for `x` and `y` in `D`. -/
theorem tendsto_iSup_lintegral_killedDensity_atTop [NeZero d] (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hb : d ≤ 2 → Bornology.IsBounded D) :
    Tendsto (fun t : ℝ≥0 ↦ ⨆ x ∈ D, ⨆ y ∈ D, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal) atTop (𝓝 0) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_iSup_lintegral_killedDensity_atTop hQ hD hb

/-- [kallenberg2021], Lemma 34.10: for a Greenian open set `D` and a bounded set `B`, the Green
potential `G^D 1_B` is bounded. The book takes `B` measurable and contained in `D`; neither is
needed, and `G^D 1_B` is written as the potential of Lebesgue measure restricted to `B`. -/
theorem exists_greenPotential_restrict_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) : ∃ C : ℝ≥0, ∀ x, greenPotential Q D (volume.restrict B) x ≤ C := by
  exact Kallenberg.Internal.PotentialTheory.exists_greenPotential_restrict_le hQ hD hG hB

end Brownian

end Kallenberg

