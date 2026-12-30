/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BallGreen
public import Kallenberg.Internal.PotentialTheory.BoundaryDecay
public import Kallenberg.Internal.PotentialTheory.ComponentHeat
public import Kallenberg.Internal.PotentialTheory.DiagonalHeat
public import Kallenberg.Internal.PotentialTheory.GreenHarmony
public import Kallenberg.Internal.PotentialTheory.GreenSymmetry
public import Kallenberg.Internal.PotentialTheory.LocalHeat
public import Kallenberg.Internal.PotentialTheory.SphericalGreen

/-! # Symmetry and boundary values of Green functions

[kallenberg2021], 34.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### The setting: Brownian motion and an open set `D` -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.8: the Green function -/

/-- [kallenberg2021], Theorem 34.8 (i). For a Brownian family and any open set `D`, the Green
function is symmetric for all `x` and `y`. Both sides are `0` outside `D × D`. It is not needed that
`D` be Greenian. -/
theorem greenFunction_comm (hQ : IsBrownianFamily Q) (hD : IsOpen D) (x y : EuclideanSpace ℝ (Fin d)) :
    greenFunction Q D x y = greenFunction Q D y x := by
  exact Kallenberg.Internal.PotentialTheory.greenFunction_comm hQ hD x y

/-- [kallenberg2021], Theorem 34.8 (ii). For a Brownian family, a Greenian open set `D`, and every
`y`, the function `g^D(·, y)` is finite off `y`, and its real-valued version is harmonic on
`D \ {y}`. If `y ∉ D`, the function is identically `0`. -/
theorem greenFunction_lt_top_and_harmonicOnNhd (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∀ x, x ≠ y → greenFunction Q D x y < ⊤) ∧
      InnerProductSpace.HarmonicOnNhd (fun x ↦ (greenFunction Q D x y).toReal) (D \ {y}) := by
  exact Kallenberg.Internal.PotentialTheory.greenFunction_lt_top_and_harmonicOnNhd hQ hD hG y

/-- [kallenberg2021], Theorem 34.8 (iii). For a Brownian family, a Greenian open set `D`, and a
regular boundary point `b`, one has `g^D(x, y) → 0` as `x → b` within `D`, for every `y`. The limit
is taken in `[0, ∞]`. If `y ∉ D`, the function is identically `0`. -/
theorem tendsto_greenFunction_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {b : EuclideanSpace ℝ (Fin d)} (hb : IsRegularBoundaryPoint Q D b) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x ↦ greenFunction Q D x y) (𝓝[D] b) (𝓝 0) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_greenFunction_of_isRegularBoundaryPoint hQ hD hG hb y

/-- Check of `greenFunction` on the diagonal, which is used in the proof of [kallenberg2021],
Theorem 34.14: for a Greenian open set `D` and `x ∈ D`, the value `g^D(x, x)` is infinite iff
`d ≥ 2`. -/
theorem greenFunction_self_eq_top_iff (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) : greenFunction Q D x x = ⊤ ↔ 2 ≤ d := by
  exact Kallenberg.Internal.PotentialTheory.greenFunction_self_eq_top_iff hQ hD hG hx

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
