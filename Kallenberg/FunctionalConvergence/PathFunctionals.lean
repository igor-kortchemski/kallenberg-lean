/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.PathFunctionalMeasurability
public import Kallenberg.Internal.FunctionalConvergence.OccupationMaximumContinuity
public import Kallenberg.Internal.FunctionalConvergence.LastOppositeTimeContinuity

/-! # Continuity of functionals on càdlàg paths

[kallenberg2021], 22.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-- The càdlàg paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [MeasurableSpace E] : CadlagMap ℝ≥0 E ≃ᵐ CadlagPath E :=
  CadlagMap.measurableEquivSubtype ℝ≥0 E

/-- The continuous paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] :
    C(ℝ≥0, E) ≃ᵐ ContinuousPath E := MeasurableEquiv.continuousMapToFun ℝ≥0 E

/-- Continuity at a point for a named topology `t` on the source. -/
local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

namespace Kallenberg

/-! ### 22.12: continuity of three functionals -/

section Functionals

/-- Check of `CadlagMap.lastOppositeTime`: it can be computed from the values at rational times, as
`inf_{j ≥ 1} sup {q ∈ [0, 1] ∩ ℚ ; x q · x 1 < 1 / j}`. For a continuous path the left limits can be
omitted, which gives the functional of the book. -/
theorem lastOppositeTime_eq_iInf_sSup_and_eq_of_continuous (x : CadlagMap I ℝ) :
    x.lastOppositeTime = ⨅ j : ℕ, sSup ((↑) '' {t : I | (∃ q : ℚ, (q : ℝ) = t) ∧ x t * x 1 < 1 / ((j : ℝ) + 1)}) ∧
      (Continuous x → x.lastOppositeTime = sSup ((↑) '' {t : I | x t * x 1 ≤ 0})) := by
  exact Kallenberg.Internal.FunctionalConvergence.lastOppositeTime_eq_iInf_sSup_and_eq_of_continuous x

/-- [kallenberg2021], Lemma 22.12, measurability: the functionals `f₁`, `f₂` and `f₃` are measurable
for the σ-field of the evaluations. -/
theorem measurable_positiveTime_and_firstMaximumTime_and_lastOppositeTime :
    Measurable CadlagMap.positiveTime ∧ Measurable CadlagMap.firstMaximumTime ∧ Measurable CadlagMap.lastOppositeTime := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_positiveTime_and_firstMaximumTime_and_lastOppositeTime

/-- [kallenberg2021], Lemma 22.12, first functional: the time spent in `(0, ∞)` is continuous at
`x`, for the uniform norm, iff the set of the zeros of `x` has Lebesgue measure `0`. -/
theorem continuousAt_positiveTime_iff (x : CadlagMap I ℝ) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.positiveTime x ↔ volume {t : I | x t = 0} = 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.continuousAt_positiveTime_iff x

/-- [kallenberg2021], Lemma 22.12, second functional: the first time of the maximum is continuous at
`x`, for the uniform norm, iff the function `x t ∨ x (t-)` attains its maximum at only one time. -/
theorem continuousAt_firstMaximumTime_iff (x : CadlagMap I ℝ) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.firstMaximumTime x ↔
      ∃! t : I, ∀ s : I, max (x s) (Function.leftLim x s) ≤ max (x t) (Function.leftLim x t) := by
  exact Kallenberg.Internal.FunctionalConvergence.continuousAt_firstMaximumTime_iff x

/-- [kallenberg2021], Lemma 22.12, third functional: suppose that at the times `t ∈ (0, 1]` where
`x`, or the function `x (t-)`, has a local maximum or minimum, its value is not `0`. Then the last
opposite time is continuous at `x` for the uniform norm, and so is the functional of the book,
without left limits. Local extremes are in the wide sense, for the topology of `[0, 1]`, so that
they may occur at the time `1`. -/
theorem continuousAt_lastOppositeTime {x : CadlagMap I ℝ} (hx : ∀ t : I, 0 < t → IsLocalExtr x t → x t ≠ 0)
    (hx' : ∀ t : I, 0 < t → IsLocalExtr (Function.leftLim x) t → Function.leftLim x t ≠ 0) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.lastOppositeTime x ∧
      ContinuousAt[CadlagMap.locallyUniformTopology I ℝ]
        (fun y : CadlagMap I ℝ ↦ sSup ((↑) '' {t : I | y t * y 1 ≤ 0} : Set ℝ)) x := by
  exact Kallenberg.Internal.FunctionalConvergence.continuousAt_lastOppositeTime hx hx'

end Functionals

end Kallenberg

