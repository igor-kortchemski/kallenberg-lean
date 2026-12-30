/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundaryLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.EndpointMeans
public import Kallenberg.Internal.OneDimensionalDiffusions.IntegratedExit
public import Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
public import Kallenberg.Internal.OneDimensionalDiffusions.MatchedSpeed
public import Kallenberg.Internal.OneDimensionalDiffusions.MeanComparison
public import Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
public import Kallenberg.Internal.OneDimensionalDiffusions.ReflectingMass
public import Kallenberg.Internal.OneDimensionalDiffusions.RowComparison
public import Kallenberg.Internal.OneDimensionalDiffusions.SpaceMaximum
public import Kallenberg.Internal.OneDimensionalDiffusions.SpeedLaw
public import Kallenberg.Internal.OneDimensionalDiffusions.VisibleSpeed

/-! # Existence and uniqueness of the speed measure

[kallenberg2021], 33.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### 33.9: speed measures -/

section Speed

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Theorem 33.9 (i) (Feller, Volkonsky, Itô and McKean): a regular diffusion on a
natural scale in `I` has exactly one speed measure `ν`: it is a time-changed Brownian motion based
on `ν`. The uniqueness uses the convention `ν {e} = ∞` at the finite, absorbing endpoints; see
`measure_eq_of_isTimeChangeMeasure` for what holds without it. -/
theorem existsUnique_isSpeedMeasure (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) : ∃! ν : Measure ℝ, IsSpeedMeasure I P ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.existsUnique_isSpeedMeasure hP hs

/-- [kallenberg2021], Theorem 33.9 (i), the uniqueness without a convention at the absorbing
endpoints: two measures on which the time change of the same diffusion can be based agree on every
set that contains no absorbing endpoint, that is, on the interior of `I` and at the reflecting
endpoints. -/
theorem measure_eq_of_isTimeChangeMeasure (hP : IsRegularDiffusion I P) {ν ν' : Measure ℝ} (hν : IsTimeChangeMeasure I P ν)
    (hν' : IsTimeChangeMeasure I P ν') {B : Set ℝ} (hB : ∀ e ∈ B, e ∈ closure I → e ∈ interior I ∨ IsReflectingPoint P (e : EReal)) :
    ν B = ν' B := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.measure_eq_of_isTimeChangeMeasure hP hν hν' hB

end Speed

end Kallenberg
