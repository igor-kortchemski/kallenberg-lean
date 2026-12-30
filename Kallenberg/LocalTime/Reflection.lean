/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.SkorohodReflection

/-! # Skorohod's reflection problem

[kallenberg2021], 29.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Reflection

/-- [kallenberg2021], Lemma 29.2 (Skorohod): for a continuous `f` with `f 0 ≥ 0`, the function
`g_t = sup_{s ≤ t} (-f_s) ∨ 0` is the unique nondecreasing continuous function with `g 0 = 0`,
`f + g ≥ 0` and `∫ 1 {f + g > 0} dg = 0`. The equivalence contains both the existence and the
uniqueness. The suprema are over nonempty bounded sets. -/
theorem isSkorohodReflectionTerm_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : 0 ≤ f 0) (g : ℝ≥0 → ℝ) :
    IsSkorohodReflectionTerm f g ↔ ∀ t, g t = ⨆ s : Set.Iic t, max (-f s) 0 := by
  exact Kallenberg.Internal.LocalTime.isSkorohodReflectionTerm_iff hf h0 g

/-- [kallenberg2021], Lemma 29.2, the two formulas for `g`:
`-inf_{s ≤ t} (f_s ∧ 0) = sup_{s ≤ t} ((-f_s) ∨ 0)`, and the minimum and the maximum with `0` may
also be taken outside. -/
theorem neg_iInf_min_eq_iSup_max {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    -(⨅ s : Set.Iic t, min (f s) 0) = ⨆ s : Set.Iic t, max (-f s) 0 ∧
      -min (⨅ s : Set.Iic t, f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 ∧
        max (⨆ s : Set.Iic t, -f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 := by
  exact Kallenberg.Internal.LocalTime.neg_iInf_min_eq_iSup_max hf t

end Reflection

end Kallenberg

