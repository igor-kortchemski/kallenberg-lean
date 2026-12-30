/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.ElementaryNormAndPasting
public import Kallenberg.Internal.StochasticIntegrators.SemimartingaleCriterion

/-! # Semimartingale criterion from elementary integrals

[kallenberg2021], 20.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 20.22: stochastic integrators -/

section StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of the norm in Theorem 20.22: for a process `V` of the class `𝓔`, the essential supremum
of `V* = sup_t |V_t|` is the supremum over `t` of the essential suprema of the `|V_t|`. So it does
not matter whether one null set serves for all times. -/
theorem essSup_totalSup_toProcess_eq_iSup_eLpNorm {V : StepProcess 𝓕} (hV : V.IsElementary) :
    essSup (totalSup V.toProcess) P = ⨆ t, eLpNorm (V.toProcess t) ∞ P := by
  exact Kallenberg.Internal.StochasticIntegrators.essSup_totalSup_toProcess_eq_iSup_eLpNorm hV

/-- [kallenberg2021], Theorem 20.22 (Bichteler, Dellacherie): an adapted process `X` with almost
surely right-continuous paths is a semi-martingale iff, for all processes `V 0, V 1, …` of the class
`𝓔`, the bounded predictable step processes with jumps at finitely many fixed times, `‖V_n*‖_∞ → 0`
implies `(V_n · X)_t → 0` in probability for every `t > 0`. Here `V* = sup_t |V_t|`, over all times,
and `V · X` is the elementary integral, a finite sum. No left limits are assumed. -/
theorem isSemimartingale_iff_forall_isElementary_tendstoInMeasure_integral [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    IsSemimartingale 𝓕 P X ↔ ∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) →
      Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
        ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n ↦ (V n).integral X t) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.StochasticIntegrators.isSemimartingale_iff_forall_isElementary_tendstoInMeasure_integral h𝓕 hX hrc

/-- The condition of Theorem 20.22 does not imply that `sup_t |X_t| < ∞`, over all `t ≥ 0`: the
process `X_t = t` satisfies the condition, and its supremum is infinite. For the theorem, the
suprema on bounded intervals are enough. -/
theorem not_forall_totalSup_lt_top_of_tendstoInMeasure_integral :
    (∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) → Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
      ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n ↦ (V n).integral (fun s _ ↦ (s : ℝ)) t) atTop fun _ ↦ 0) ∧
      ∀ ω : Ω, totalSup (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) ω = ∞ := by
  exact Kallenberg.Internal.StochasticIntegrators.not_forall_totalSup_lt_top_of_tendstoInMeasure_integral

end StochasticIntegrators

end Kallenberg

