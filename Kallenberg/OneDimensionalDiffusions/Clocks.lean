/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockVersion
public import Kallenberg.Internal.OneDimensionalDiffusions.DensityChecks
public import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut

/-! # Occupation densities and the time at which a Brownian clock becomes infinite

[kallenberg2021], 33.1, 33.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- Check of `Measure.singularitySet`: on `ℝ` it is defined by the intervals `(x - ε, x + ε)`, and
it is closed. -/
theorem mem_singularitySet_iff_and_isClosed (ν : Measure ℝ) :
    (∀ x, x ∈ ν.singularitySet ↔ ∀ ε : ℝ, 0 < ε → ν (Set.Ioo (x - ε) (x + ε)) = ∞) ∧ IsClosed ν.singularitySet := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.mem_singularitySet_iff_and_isClosed ν

/-- Check of `reciprocalSquareMeasure`: for `σ = 0` every point is singular, and for `σ = 1` none
is. -/
theorem singularitySet_reciprocalSquareMeasure_const :
    (reciprocalSquareMeasure fun _ ↦ 0).singularitySet = Set.univ ∧ (reciprocalSquareMeasure fun _ ↦ 1).singularitySet = ∅ := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.singularitySet_reciprocalSquareMeasure_const

/-- Check of `IsContinuousOccupationDensity`: for all starting points together, it is the notion of
Chapter 29. -/
theorem isOccupationDensityField_iff_forall {W : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} :
    IsOccupationDensityField W L ↔ ∀ x, IsContinuousOccupationDensity (W x) (fun t ω ↦ ω.1 t) L := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isOccupationDensityField_iff_forall

/-- If `X` has almost surely continuous paths and `L` is a continuous occupation density for `X`,
then `levelClock` for Lebesgue measure satisfies `A_s = s` and `clockChangedProcess` agrees with
`X`, almost surely at all times. -/
theorem levelClock_volume {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hL : IsContinuousOccupationDensity P X L) :
    ∀ᵐ ω ∂P, ∀ s, levelClock volume L s ω = s ∧ clockChangedProcess (levelClock volume L) X s ω = X s ω := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.levelClock_volume hX hL

/-- Check of `IsTimeChangeMeasure`: the Brownian motion and its local time can be taken on any
probability space. -/
theorem map_eq_of_isTimeChangeMeasure {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ} (hν : IsTimeChangeMeasure I P ν)
    {Ω : Type*} {m : MeasurableSpace Ω} {P' : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {x : ℝ} (hx : x ∈ closure I)
    (hB : IsBrownianReal (fun t ω ↦ B t ω - x) P') {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsContinuousOccupationDensity P' B L) :
    (P (x : EReal)).map Subtype.val = P'.map fun ω t ↦ (clockChangedProcess (levelClock ν L) B t ω : EReal) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.map_eq_of_isTimeChangeMeasure hν hx hB hL

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

end Checks

/-! ### 33.1, 33.2: equations without drift, singular sets -/

section Driftless

/-- [kallenberg2021], Lemma 33.2: let `B` be a Brownian motion with any initial law, with local time
`L`, and let `A_s = ∫ L_s^x ν(dx)` for any measure `ν` on `ℝ`. Then almost surely the first time
when `A = ∞` is the first time when `B` is in the singular set `S_ν`. Both are infima, in `[0, ∞]`;
the second is attained if it is finite, since `S_ν` is closed, the first need not be. -/
theorem ae_debut_levelClock_eq_top_eq_debut_singularitySet {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB₀ : Measurable (B 0)) (hB : IsBrownianReal (fun t ω ↦ B t ω - B 0 ω) P) (hind : IndepFun (B 0) (fun ω t ↦ B t ω - B 0 ω) P)
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsContinuousOccupationDensity P B L) (ν : Measure ℝ) :
    ∀ᵐ ω ∂P, debut {q : ℝ≥0 × Ω | levelClock ν L q.1 q.2 = ∞} ω = debut {q : ℝ≥0 × Ω | B q.1 q.2 ∈ ν.singularitySet} ω := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_debut_levelClock_eq_top_eq_debut_singularitySet hB₀ hB hind hL ν

end Driftless

end Kallenberg
