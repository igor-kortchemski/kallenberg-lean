/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.LevelRegularLocalTimes
public import Kallenberg.Internal.LocalTime.LocalTimeLevelJumps
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels

/-! # Regularity of local time in the level

[kallenberg2021], 29.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### 29.4: regularity in the level -/

/-- [kallenberg2021], Theorem 29.4 (Trotter, Yor), first part: the local times of a continuous
semi-martingale have a version that is right-continuous with left limits in the level, uniformly on
bounded time intervals. -/
theorem exists_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    ∃ L : ℝ → ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTimeField 𝓕 P X L := by
  exact Kallenberg.Internal.LocalTime.exists_isSemimartingaleLocalTimeField h𝓕 hX

/-- [kallenberg2021], Theorem 29.4 (Trotter, Yor), second part: if `X = M + A` is the canonical
decomposition, then `L_t^a - L_t^{a-} = 2 ∫_0^t 1 {X_s = a} dA_s`, almost surely for all levels `a`
and all times `t` together. The left limit in the level exists by the definition of the field. -/
theorem ae_sub_leftLim_eq_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (t : ℝ≥0), L a t ω - Function.leftLim (fun b ↦ L b t ω) a =
      2 * finiteVariationIntegral (fun s ω' ↦ {ω'' | X s ω'' = a}.indicator 1 ω') A t ω := by
  exact Kallenberg.Internal.LocalTime.ae_sub_leftLim_eq_of_isSemimartingaleLocalTimeField h𝓕 hX hL

/-- [kallenberg2021], before Theorem 29.4: for a continuous local martingale the regular version of
the local times is almost surely continuous in the level and the time together. -/
theorem ae_continuous_uncurry_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTimeField 𝓕 P M L) :
    ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 ω := by
  exact Kallenberg.Internal.LocalTime.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓕 hM hL

/-- Check of `IsSemimartingaleLocalTimeField`: the regular version is unique, up to one null set for
all levels and times. -/
theorem ae_forall_eq_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L L' : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hL' : IsSemimartingaleLocalTimeField 𝓕 P X L') :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (t : ℝ≥0), L a t ω = L' a t ω := by
  exact Kallenberg.Internal.LocalTime.ae_forall_eq_of_isSemimartingaleLocalTimeField h𝓕 hL hL'

/-- Check of `IsSemimartingaleLocalTimeField`: a family of local times that is almost surely
right-continuous in the level, at each time separately, is a regular version. So the
"right-continuous local time" of Theorem 29.5 is a field in the sense used here. -/
theorem isSemimartingaleLocalTimeField_of_isRightContinuous (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : ∀ a, IsSemimartingaleLocalTime 𝓕 P X a (L a)) (hr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsRightContinuous fun a ↦ L a t ω) :
    IsSemimartingaleLocalTimeField 𝓕 P X L := by
  exact Kallenberg.Internal.LocalTime.isSemimartingaleLocalTimeField_of_isRightContinuous h𝓕 hL hr

/-- Check of `IsSemimartingaleLocalTimeField`: the properties of Theorem 29.1 (i) hold outside one
null set for all levels together. Moreover, for every `t`, the function `a ↦ L_t^a` vanishes outside
a bounded set. In particular `L_t^a ≥ 0`. -/
theorem ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, (∀ a : ℝ, L a 0 ω = 0 ∧ Monotone (fun t ↦ L a t ω) ∧ Continuous (fun t ↦ L a t ω) ∧
      pathMeasure (fun t ↦ L a t ω) {t | X t ω = a}ᶜ = 0) ∧
        ∀ t : ℝ≥0, HasCompactSupport fun a ↦ L a t ω := by
  exact Kallenberg.Internal.LocalTime.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL

end Stochastic

end Kallenberg

