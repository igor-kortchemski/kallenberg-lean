/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.SelfSimilarityScaling
public import Kallenberg.Internal.LevyProcesses.StableProcessCharacteristics
public import Kallenberg.Internal.LevyProcesses.StableSubordinatorDrift
public import Kallenberg.Internal.LevyProcesses.BrownianPassageTimes
public import Kallenberg.Internal.LevyProcesses.KilledSubordinatorIncrements
public import Kallenberg.Internal.LevyProcesses.ExtendedSubordinatorCharacterization

/-! # Stable Lévy processes and first passage times

[kallenberg2021], 16.11 to 16.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.11: stable Lévy processes -/

section Stable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], before Corollary 16.11: let `X` be a self-similar process with almost surely
right-continuous paths, and not almost surely `0` at every time. Then the scaling constant is a
power: for some `α ∈ ℝ`, the processes `X_{r t}` and `r^α X_t` have the same law, for every `r > 0`.
-/
theorem exists_rpow_of_isSelfSimilar (hXm : ∀ t, Measurable (X t)) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (h : IsSelfSimilar X P) (hX0 : ¬ ∀ t, ∀ᵐ ω ∂P, X t ω = 0) :
    ∃ α : ℝ, ∀ r : ℝ≥0, 0 < r → IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ (r : ℝ) ^ α * X t ω) P P := by
  exact Kallenberg.Internal.LevyProcesses.exists_rpow_of_isSelfSimilar hXm hright h hX0

/-- [kallenberg2021], before Corollary 16.11: a Lévy process, not almost surely `0`, is self-similar
iff it is strictly `p`-stable for some `p > 0`. -/
theorem isSelfSimilar_iff_exists_isStrictlyStable (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hX0 : ¬ ∀ᵐ ω ∂P, X 1 ω = 0) : IsSelfSimilar X P ↔ ∃ p : ℝ, 0 < p ∧ IsStrictlyStable X p P := by
  exact Kallenberg.Internal.LevyProcesses.isSelfSimilar_iff_exists_isStrictlyStable hXm hX hX0

/-- [kallenberg2021], before Corollary 16.11: let `X` be a Lévy process such that `X_1` is not
almost surely constant. If for every `r > 0` there are `s > 0` and `b` such that `X_{r t}` and
`s X_t + b t` have the same law, then `X` is weakly `p`-stable for some `p > 0`. -/
theorem exists_isWeaklyStable_of_isLevyProcess (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c)
    (h : ∀ r : ℝ≥0, 0 < r → ∃ s b : ℝ, 0 < s ∧ IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ s * X t ω + b * t) P P) :
    ∃ p : ℝ, 0 < p ∧ IsWeaklyStable X p P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isWeaklyStable_of_isLevyProcess hXm hX hnd h

/-- [kallenberg2021], Corollary 16.11 (i) and (ii): let `X` be a real Lévy process with
characteristics `(a, b, ν)`, where `a` is the variance of the Gaussian part, such that `X_1` is not
almost surely constant, and let `p > 0`. Then `X` is weakly `p`-stable iff either `p = 2` and
`ν = 0`, or `p < 2`, `a = 0` and `ν` has the density `c₊ x^{-p-1}` on `(0, ∞)` and `c₋ |x|^{-p-1}`
on `(-∞, 0)`, for some `c₊, c₋ ≥ 0`. -/
theorem isWeaklyStable_iff_of_isLevyProcess (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) {a : ℝ≥0} {b : ℝ} {ν : Measure ℝ} (hchar : HasRealCharacteristics (P.map (X 1)) a b ν)
    {p : ℝ} (hp : 0 < p) :
    IsWeaklyStable X p P ↔
      p = 2 ∧ ν = 0 ∨ p < 2 ∧ a = 0 ∧ ∃ cpos cneg : ℝ≥0, ν = stableLevyMeasure p cpos cneg := by
  exact Kallenberg.Internal.LevyProcesses.isWeaklyStable_iff_of_isLevyProcess hXm hX hnd hchar hp

/-- [kallenberg2021], Corollary 16.11 (iii): let `X` be a subordinator with characteristics
`(a, ν)`, where `a` is the drift, such that `X_1` is not almost surely constant, and let `p > 0`.
Then `X` is weakly `p`-stable iff `p < 1` and `ν` has the density `c x^{-p-1}` on `(0, ∞)`, for some
`c > 0`. -/
theorem isWeaklyStable_iff_of_isSubordinator (hXm : ∀ t, Measurable (X t)) (hX : IsSubordinator X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) {a : ℝ≥0} {ν : Measure ℝ} (hchar : HasNonnegCharacteristics (P.map (X 1)) a ν) {p : ℝ}
    (hp : 0 < p) :
    IsWeaklyStable X p P ↔ p < 1 ∧ ∃ c : ℝ≥0, 0 < c ∧ ν = stableLevyMeasure p c 0 := by
  exact Kallenberg.Internal.LevyProcesses.isWeaklyStable_iff_of_isSubordinator hXm hX hnd hchar hp

/-- [kallenberg2021], after Corollary 16.11: a weakly `p`-stable Lévy process with `p ≠ 1` becomes
strictly `p`-stable after subtraction of a suitable drift `c t`. -/
theorem exists_isStrictlyStable_sub_of_isWeaklyStable (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≠ 1) (h : IsWeaklyStable X p P) : ∃ c : ℝ, IsStrictlyStable (fun t ω ↦ X t ω - c * t) p P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isStrictlyStable_sub_of_isWeaklyStable hXm hX hp hp1 h

/-- [kallenberg2021], after Corollary 16.11: let `X` be a weakly `p`-stable subordinator such that
`X_1` is not almost surely constant. Then `X` is strictly `p`-stable iff its drift `a` is `0`. -/
theorem isStrictlyStable_iff_eq_zero_of_isSubordinator (hXm : ∀ t, Measurable (X t)) (hX : IsSubordinator X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) {a : ℝ≥0} {ν : Measure ℝ} (hchar : HasNonnegCharacteristics (P.map (X 1)) a ν) {p : ℝ}
    (hp : 0 < p) (h : IsWeaklyStable X p P) : IsStrictlyStable X p P ↔ a = 0 := by
  exact Kallenberg.Internal.LevyProcesses.isStrictlyStable_iff_eq_zero_of_isSubordinator hXm hX hnd hchar hp h

end Stable

/-! ### 16.12 and 16.13: first passage times, extended subordinators -/

section FirstPassage

/-- [kallenberg2021], Theorem 16.12 (Lévy): for a real Brownian motion `B`, let
`T_r = inf {t ≥ 0 ; B_t > r}`, the first exit time of `B` from `(-∞, r]`. Almost surely all the
`T_r`, `r ≥ 0`, are finite, and `r ↦ T_r` is non-decreasing and right-continuous with left limits.
The process `T` is a strictly `1/2`-stable subordinator with drift `0` and with the Lévy measure
`(2 π)^{-1/2} x^{-3/2} dx` on `(0, ∞)`. -/
theorem isSubordinator_firstExitTime_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0 → Ω → WithTop ℝ≥0}
    (hT : ∀ r : ℝ≥0, T r = firstExitTime B (Set.Iic (r : ℝ))) :
    (∀ᵐ ω ∂P, (∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧ IsCadlag fun r ↦ (T r ω).untopD 0) ∧
      IsSubordinator (fun r ω ↦ (((T r ω).untopD 0 : ℝ≥0) : ℝ)) P ∧
        IsStrictlyStable (fun r ω ↦ (((T r ω).untopD 0 : ℝ≥0) : ℝ)) (1 / 2) P ∧
          HasNonnegCharacteristics (P.map fun ω ↦ (((T 1 ω).untopD 0 : ℝ≥0) : ℝ)) 0
            (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0) := by
  exact Kallenberg.Internal.LevyProcesses.isSubordinator_firstExitTime_of_isBrownianReal hB hT

/-- [kallenberg2021], before Theorem 16.12: almost surely, for all `r ≥ 0`, the first time when the
maximum process `M_t = sup_{s ≤ t} B_s` of a Brownian motion exceeds `r` is the first time when `B`
exceeds `r`. -/
theorem ae_firstExitTime_maxProcess_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, firstExitTime (maxProcess B) (Set.Iic (r : ℝ)) ω = firstExitTime B (Set.Iic (r : ℝ)) ω := by
  exact Kallenberg.Internal.LevyProcesses.ae_firstExitTime_maxProcess_eq hB

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- [kallenberg2021], Lemma 16.13: let `X` be a process in `[0, ∞]`, almost surely non-decreasing
and right-continuous, with `X_0 = 0`, and let `𝓕` be its induced filtration, not completed. The
conditional law of `X_{s + t} - X_s` given `𝓕 s` is the law of `X_t`, almost surely on `{X_s < ∞}`,
for all `s, t > 0`, iff `X` is an extended subordinator. The subordinator and the killing time are
on an extension of the probability space, and the killing rate can be `0`. The difference `∞ - x` is
`∞` for finite `x`. -/
theorem condExp_indicator_sub_eq_iff_exists_isExtendedSubordinator (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsExtendedSubordinator (fun t ω ↦ X t (π ω)) P' := by
  exact Kallenberg.Internal.LevyProcesses.condExp_indicator_sub_eq_iff_exists_isExtendedSubordinator hXm hmono hright hzero

/-- [kallenberg2021], Lemma 16.13, the direct implication on the given space: an extended
subordinator satisfies the condition (5) on the conditional laws of its increments. -/
theorem condExp_indicator_sub_eq_of_isExtendedSubordinator (hXm : ∀ t, Measurable (X t)) (hX : IsExtendedSubordinator X P) {s t : ℝ≥0}
    {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, X s ω < ∞ →
      (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B} := by
  exact Kallenberg.Internal.LevyProcesses.condExp_indicator_sub_eq_of_isExtendedSubordinator hXm hX hB

end FirstPassage

end Kallenberg

