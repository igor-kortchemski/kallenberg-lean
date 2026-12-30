/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundaryCapture
public import Kallenberg.Internal.OneDimensionalDiffusions.ClosedLimits
public import Kallenberg.Internal.OneDimensionalDiffusions.EndLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.LineLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.OneMirror
public import Kallenberg.Internal.OneDimensionalDiffusions.SplitLimit

/-! # The long-time behavior of a diffusion on natural scale

[kallenberg2021], 33.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### 33.14, 33.15: ratio ergodic theorem, long-time behavior -/

section Ergodic

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Theorem 33.15, case `(-∞, ∞)`: the diffusion is `ν`-ergodic if `ν` is bounded,
and otherwise null-recurrent. -/
theorem isErgodicDiffusion_or_isNullRecurrentDiffusion_line (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    (hI : interior I = Set.univ) : (ν I < ∞ → IsErgodicDiffusion I P ν) ∧ (ν I = ∞ → IsNullRecurrentDiffusion I P) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isErgodicDiffusion_or_isNullRecurrentDiffusion_line hP hν hI

/-- [kallenberg2021], Theorem 33.15, case `(0, ∞)`, for a half-line `(l, ∞)`: if `l` is
inaccessible, then `X_t → l` almost surely. -/
theorem ae_tendsto_of_not_isAccessiblePoint_halfLine (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : ¬ IsAccessiblePoint I P l) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto ω.1 atTop (𝓝 (l : EReal)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_tendsto_of_not_isAccessiblePoint_halfLine hP hs hI hl hx

/-- [kallenberg2021], Theorem 33.15, case `[0, ∞)`, for a half-line with endpoint `l`: if `l` is
accessible and absorbing, then almost surely `X_t = l` for all large `t`. -/
theorem ae_eventually_eq_of_isAbsorbingPoint_halfLine (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), ∀ᶠ t in atTop, ω.1 t = (l : EReal) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_eventually_eq_of_isAbsorbingPoint_halfLine hP hs hI hl hl' hx

/-- [kallenberg2021], Theorem 33.15, case `[[0, ∞)`, for a half-line with endpoint `l`: if `l` is
reflecting, then the diffusion is `ν`-ergodic if `ν` is bounded, and otherwise null-recurrent. -/
theorem isErgodicDiffusion_or_isNullRecurrentDiffusion_halfLine (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : IsReflectingPoint P l) :
    (ν I < ∞ → IsErgodicDiffusion I P ν) ∧ (ν I = ∞ → IsNullRecurrentDiffusion I P) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isErgodicDiffusion_or_isNullRecurrentDiffusion_halfLine hP hν hI hl

/-- [kallenberg2021], Theorem 33.15, case `(0, 1)`, for a bounded interval with endpoints `l < r`:
if both are inaccessible, then `X_t → l` or `X_t → r`, with the probabilities `(r - x) / (r - l)`
and `(x - l) / (r - l)`. -/
theorem measure_tendsto_of_not_isAccessiblePoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : ¬ IsAccessiblePoint I P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ} (hx : x ∈ closure I) :
    P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (l : EReal))} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (r : EReal))} = ENNReal.ofReal ((x - l) / (r - l)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.measure_tendsto_of_not_isAccessiblePoint hP hs hI hl hr hx

/-- [kallenberg2021], Theorem 33.15, case `[0, 1)`, for a bounded interval with endpoints `l < r`:
if `l` is accessible and absorbing and `r` is inaccessible, then `X_t = l` for all large `t`, or
`X_t → r`, with the probabilities `(r - x) / (r - l)` and `(x - l) / (r - l)`. The case `(0, 1]` is
the image under `x ↦ -x`. -/
theorem measure_eventually_eq_and_tendsto_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ}
    (hx : x ∈ closure I) :
    P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (r : EReal))} = ENNReal.ofReal ((x - l) / (r - l)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.measure_eventually_eq_and_tendsto_of_isAbsorbingPoint hP hs hI hl hl' hr hx

/-- [kallenberg2021], Theorem 33.15, case `[0, 1]`, for a bounded interval with endpoints `l < r`:
if both are accessible and absorbing, then `X_t = l` for all large `t`, or `X_t = r` for all large
`t`, with the probabilities `(r - x) / (r - l)` and `(x - l) / (r - l)`. -/
theorem measure_eventually_eq_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) (hr : IsAccessiblePoint I P r)
    (hr' : IsAbsorbingPoint P r) {x : ℝ} (hx : x ∈ closure I) :
    P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (r : EReal)} = ENNReal.ofReal ((x - l) / (r - l)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.measure_eventually_eq_of_isAbsorbingPoint hP hs hI hl hl' hr hr' hx

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1)`, for a bounded interval with endpoints `l < r`:
if `l` is reflecting and `r` is inaccessible, then `X_t → r` almost surely. -/
theorem ae_tendsto_of_isReflectingPoint_of_not_isAccessiblePoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto ω.1 atTop (𝓝 (r : EReal)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_tendsto_of_isReflectingPoint_of_not_isAccessiblePoint hP hs hI hl hr hx

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1]`, for a bounded interval with endpoints `l < r`:
if `l` is reflecting and `r` is accessible and absorbing, then almost surely `X_t = r` for all large
`t`. -/
theorem ae_eventually_eq_of_isReflectingPoint_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : IsAccessiblePoint I P r) (hr' : IsAbsorbingPoint P r) {x : ℝ}
    (hx : x ∈ closure I) : ∀ᵐ ω ∂P (x : EReal), ∀ᶠ t in atTop, ω.1 t = (r : EReal) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_eventually_eq_of_isReflectingPoint_of_isAbsorbingPoint hP hs hI hl hr hr' hx

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1]]`, for a bounded interval with endpoints `l < r`:
if both are reflecting, then the diffusion is `ν`-ergodic. The measure `ν` is then bounded. -/
theorem isErgodicDiffusion_of_isReflectingPoint (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : IsReflectingPoint P r) : IsErgodicDiffusion I P ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isErgodicDiffusion_of_isReflectingPoint hP hν hI hl hr

end Ergodic

end Kallenberg
