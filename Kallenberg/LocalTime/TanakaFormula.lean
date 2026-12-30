/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.TanakaLocalTimeProperties
public import Kallenberg.Internal.LocalTime.LocalTimeRunningMinimum
public import Kallenberg.Internal.LocalTime.BrownianLocalTimeMean
public import Kallenberg.Internal.LocalTime.AbsoluteValueLocalTime

/-! # Local time at a fixed level and Tanaka's formula

[kallenberg2021], 29.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### 29.1: the local time at a fixed level -/

/-- [kallenberg2021], before Theorem 29.1: for a Borel function `h` that is bounded on bounded sets
and a continuous semi-martingale `X`, the integral `h (X) · X` exists. So the hypotheses
`IsSemimartingaleIntegral` below, for the left-continuous sign and for one-sided derivatives of
differences of convex functions, can be satisfied. -/
theorem exists_isSemimartingaleIntegral_comp (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |h x| ≤ C) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ h (X t ω)) I := by
  exact Kallenberg.Internal.LocalTime.exists_isSemimartingaleIntegral_comp h𝓕 hX hh hb

/-- [kallenberg2021], before Theorem 29.1: a continuous semi-martingale has a local time at every
level. It is almost surely unique, adapted, continuous, and `0` at time `0`. -/
theorem exists_isSemimartingaleLocalTime_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (a : ℝ) :
    (∃ L : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L) ∧
      (∀ L L' : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L → IsSemimartingaleLocalTime 𝓕 P X a L' →
        Indistinguishable P L L') ∧
      ∀ L : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L →
        Adapted 𝓕 L ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ L 0 ω = 0 := by
  exact Kallenberg.Internal.LocalTime.exists_isSemimartingaleLocalTime_and_unique h𝓕 hX a

/-- [kallenberg2021], before Theorem 29.1: the local time of `X` at `a` is the local time of `X - a`
at `0`. -/
theorem isSemimartingaleLocalTime_sub_iff (h𝓕 : 𝓕.IsCompleteFor P) (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (L : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ X t ω - a) 0 L ↔ IsSemimartingaleLocalTime 𝓕 P X a L := by
  exact Kallenberg.Internal.LocalTime.isSemimartingaleLocalTime_sub_iff h𝓕 X a L

/-- [kallenberg2021], Theorem 29.1 (i): almost surely, the local time at `a` is nondecreasing,
continuous, and carried by the set `{t ≥ 0 ; X_t = a}`: its measure gives no mass to the complement.
The book takes `a = 0`. -/
theorem ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) {X L : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P X a L) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ L t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      pathMeasure (fun t ↦ L t ω) {t | X t ω = a}ᶜ = 0 := by
  exact Kallenberg.Internal.LocalTime.ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hL

/-- [kallenberg2021], Theorem 29.1 (ii): almost surely, at all times together,
`L_t = (-|X_0 - a| - inf_{s ≤ t} ∫_0^s sgn ((X - a)-) dX) ∨ 0`, for any version `I` of the integral.
The book takes `a = 0`. The infimum is almost surely that of a continuous path on `[0, t]`. -/
theorem ae_eq_max_neg_iInf_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) {X L I : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P X a L)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ Real.leftSign (X t ω - a)) I) :
    ∀ᵐ ω ∂P, ∀ t, L t ω = max (-|X 0 ω - a| - ⨅ s : Set.Iic t, I s ω) 0 := by
  exact Kallenberg.Internal.LocalTime.ae_eq_max_neg_iInf_of_isSemimartingaleLocalTime h𝓕 hL hI

/-- Check of `IsSemimartingaleLocalTime`, for the value of the sign at `0`: for a continuous local
martingale `M` with local time `L` at `0`, the local time of `|M|` at `0` is `2 L`. -/
theorem isSemimartingaleLocalTime_abs (h𝓕 : 𝓕.IsCompleteFor P) {M L : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hL : IsSemimartingaleLocalTime 𝓕 P M 0 L) :
    IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ |M t ω|) 0 fun t ω ↦ 2 * L t ω := by
  exact Kallenberg.Internal.LocalTime.isSemimartingaleLocalTime_abs h𝓕 hM hL

/-- Check of `IsSemimartingaleLocalTime`: for an `𝓕`-Brownian motion `B`, the local time at `0` has
mean `E L_t = E |B_t| = (2 t / π)^{1/2}`. So it is not `0`. -/
theorem integrable_and_integral_isSemimartingaleLocalTime_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) (t : ℝ≥0) :
    Integrable (L t) P ∧ ∫ ω, L t ω ∂P = √(2 * t / Real.pi) := by
  exact Kallenberg.Internal.LocalTime.integrable_and_integral_isSemimartingaleLocalTime_of_isBrownianReal h𝓕 hB hB𝓕 hL t

end Stochastic

end Kallenberg

