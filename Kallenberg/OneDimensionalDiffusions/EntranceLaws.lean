/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.DescentChain
public import Kallenberg.Internal.OneDimensionalDiffusions.DescentPath
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceOperators
public import Kallenberg.Internal.OneDimensionalDiffusions.ExtendedFamily
public import Kallenberg.Internal.OneDimensionalDiffusions.RemoteEnd
public import Kallenberg.Internal.OneDimensionalDiffusions.StateContinuity

/-! # The Feller extension to entrance boundaries

[kallenberg2021], 33.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### 33.12, 33.13: boundary behavior, Feller property -/

section Boundary

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- In [kallenberg2021], Theorem 33.13, let `X` be a regular diffusion in `I` and let `Ī` be `I`
with the entrance boundaries attached. The extension has a Feller semigroup `T` on `C₀(Ī)` and a
Markov family `Q_x` on continuous paths in the extended line, with `Q_x = P_x` away from the
entrance boundaries. For `x ∈ Ī`, `T_t f(x) = E_x (f(X_t) ; X_t ∈ Ī)` under `Q_x`, with `f` extended
by zero outside `Ī`. Under `Q_e` for an entrance boundary `e`, almost surely the path lies in the
extended-line closure of `I` and is different from `e` at every positive time. -/
theorem exists_isFellerSemigroup_withEntranceBoundaries (hP : IsRegularDiffusion I P) :
    ∃ (T : ℝ≥0 → C₀(withEntranceBoundaries I P, ℝ) →L[ℝ] C₀(withEntranceBoundaries I P, ℝ)) (Q : Kernel EReal (ContinuousPath EReal)),
      IsFellerSemigroup T ∧ (∀ x, ¬ IsEntranceBoundary I P x → Q x = P x) ∧
        IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q ∧
        (∀ t (f : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P),
          T t f x = ∫ ω, Function.extend Subtype.val f 0 (ω.1 t) ∂Q (x : EReal)) ∧
        ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t → ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isFellerSemigroup_withEntranceBoundaries hP

end Boundary

end Kallenberg
