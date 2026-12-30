/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Internal.Brownian.Suprema
public import Kallenberg.Internal.Brownian.ArcsineLaw
public import Kallenberg.Internal.Brownian.OccupationTime
public import Kallenberg.Internal.Brownian.LawOfIteratedLogarithm

/-! # Brownian extremes, arcsine laws and iterated logarithms

[kallenberg2021], 14.15, 14.16, 14.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], before Theorem 14.16: the arcsine law is a probability measure with
distribution function `(2/π) arcsin √t` on `[0, 1]`. In Lean the formula holds for every real `t`,
since `√t = 0` for `t < 0` and `arcsin √t = π/2` for `t > 1`. -/
theorem cdf_arcsineLaw :
    IsProbabilityMeasure arcsineLaw ∧
      ∀ t : ℝ, cdf arcsineLaw t = 2 / Real.pi * Real.arcsin (√t) := by
  exact Kallenberg.Internal.Brownian.cdf_arcsineLaw

/-- [kallenberg2021], before Theorem 14.16: the arcsine law is symmetric about `1/2`. -/
theorem map_one_sub_arcsineLaw : arcsineLaw.map (fun x ↦ 1 - x) = arcsineLaw := by
  exact Kallenberg.Internal.Brownian.map_one_sub_arcsineLaw

/-- [kallenberg2021], footnote before Theorem 14.16: the angle may also be taken uniform on `(0, π)`
or on `(0, π/2)`. -/
theorem arcsineLaw_eq_map_cond_Ioo :
    (ProbabilityTheory.cond volume (Set.Ioo 0 Real.pi)).map (fun α ↦ Real.sin α ^ 2) = arcsineLaw ∧
      (ProbabilityTheory.cond volume (Set.Ioo 0 (Real.pi / 2))).map (fun α ↦ Real.sin α ^ 2) =
        arcsineLaw := by
  exact Kallenberg.Internal.Brownian.arcsineLaw_eq_map_cond_Ioo

end Checks

/-! ### 14.15: local extremes -/

section LocalExtremes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 14.15, for a Brownian motion: almost surely, the values of the path at
any two distinct times of local maximum or minimum are distinct. Two maxima, two minima, and one of
each are all covered, with one null set for all pairs of times. The extremes are in the wide sense,
for the topology of `[0, ∞)`. The case of the Brownian bridge is not stated here. -/
theorem ae_forall_isLocalExtr_ne {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≠ t → IsLocalExtr (fun u ↦ B u ω) s → IsLocalExtr (fun u ↦ B u ω) t →
      B s ω ≠ B t ω := by
  exact Kallenberg.Internal.Brownian.ae_forall_isLocalExtr_ne hB

end LocalExtremes

/-! ### 14.16: arcsine laws -/

section Arcsine

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₁`: the Lebesgue measure of the set of times
`t ∈ [0, 1]` with `B t > 0` has the arcsine law. -/
theorem hasLaw_volume_pos_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ volume.real {t : unitInterval | 0 <B (unitInterval.toNNReal t) ω}) arcsineLaw P := by
  exact Kallenberg.Internal.Brownian.hasLaw_volume_pos_arcsineLaw hB

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₂`: the first time in `[0, 1]` at which `B`
takes its maximum `M 1` over `[0, 1]` has the arcsine law. Almost surely the set of such times is
nonempty. -/
theorem hasLaw_sInf_eq_maxProcess_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ B t ω = maxProcess B 1 ω} : ℝ≥0) : ℝ)) arcsineLaw P := by
  exact Kallenberg.Internal.Brownian.hasLaw_sInf_eq_maxProcess_arcsineLaw hB

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₃`: the last zero of `B` in `[0, 1]` has the
arcsine law. Almost surely the set of zeros contains `0`. -/
theorem hasLaw_sSup_eq_zero_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ ((sSup {t : ℝ≥0 | t ≤ 1 ∧ B t ω = 0} : ℝ≥0) : ℝ)) arcsineLaw P := by
  exact Kallenberg.Internal.Brownian.hasLaw_sSup_eq_zero_arcsineLaw hB

end Arcsine

/-! ### 14.18: laws of the iterated logarithm -/

/-- [kallenberg2021], Theorem 14.18 (Khinchin): almost surely, the upper limits of
`B t / √(2 t log log (1/t))` as `t → 0`, `t > 0`, and of `B t / √(2 t log log t)` as `t → ∞` are
both equal to `1`. The upper limits are taken in `[-∞, ∞]`, so no boundedness is presupposed. -/
theorem ae_limsup_div_sqrt_log_log_eq_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ≥0 ↦
        ((B t ω / √(2 * t * Real.log (Real.log (1 / t))) : ℝ) : EReal)) (𝓝[>] 0) = 1 ∧
      limsup (fun t : ℝ≥0 ↦
        ((B t ω / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = 1 := by
  exact Kallenberg.Internal.Brownian.ae_limsup_div_sqrt_log_log_eq_one hB

end Kallenberg

