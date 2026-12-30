/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
public import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceTail
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitChord
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
public import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
public import Kallenberg.Internal.OneDimensionalDiffusions.PatchScale
public import Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleExtension
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleTransfer
public import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
public import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials

/-! # Passage times, scale functions and mean exit times

[kallenberg2021], 33.7, 33.8, 33.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- For a continuous path in a `T₁` space, `firstHitTime` of `y` is `t` if and only if the path is
at `y` at time `t` and at no earlier time. -/
theorem firstHitTime_eq_coe_iff {S : Type*} [TopologicalSpace S] [T1Space S] {x : ℝ≥0 → S} (hx : Continuous x) (y : S) (t : ℝ≥0) :
    firstHitTime y x = t ↔ x t = y ∧ ∀ s < t, x s ≠ y := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.firstHitTime_eq_coe_iff hx y t

/-- Check of `intervalEndpoints`: the endpoints of a bounded interval, of a half-line and of `ℝ`. -/
theorem intervalEndpoints_eq :
    (∀ l r : ℝ, l < r →
        intervalEndpoints (Set.Ioo l r) = {(l : EReal), (r : EReal)} ∧ intervalEndpoints (Set.Icc l r) = {(l : EReal), (r : EReal)}) ∧
      (∀ l : ℝ, intervalEndpoints (Set.Ioi l) = {(l : EReal), ⊤}) ∧ intervalEndpoints Set.univ = {⊥, ⊤} := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.intervalEndpoints_eq

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- Check of `IsAbsorbingPoint` and `IsReflectingPoint`: for a regular diffusion, a state is either
absorbing or reflecting, and not both; a reflecting state belongs to `I`. The book says it for the
endpoints, and deduces it from Theorem 29.7. Interior points are reflecting in this sense. -/
theorem isReflectingPoint_iff_not_isAbsorbingPoint (hP : IsRegularDiffusion I P) (e : EReal) :
    (IsReflectingPoint P e ↔ ¬ IsAbsorbingPoint P e) ∧ (IsReflectingPoint P e → e ∈ ((↑) '' I : Set EReal)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isReflectingPoint_iff_not_isAbsorbingPoint hP e

/-- Check of `IsEntranceBoundary`, and [kallenberg2021], after formula (20) of Chapter 33: from
every interior point between `x` and an entrance boundary `e`, the state `x` is reached almost
surely, and the limit in (20) is `1`. -/
theorem ae_firstHitTime_lt_top_of_isEntranceBoundary (hP : IsRegularDiffusion I P) {e : EReal} (he : IsEntranceBoundary I P e) {x : ℝ}
    (hx : x ∈ interior I) :
    (∀ y ∈ interior I, (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e) → ∀ᵐ ω ∂P (y : EReal), firstHitTime (x : EReal) ω.1 < ⊤) ∧
      Tendsto (fun r : ℝ≥0 ↦ ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
        P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}) atTop (𝓝 1) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_firstHitTime_lt_top_of_isEntranceBoundary hP he hx

end Checks

/-! ### 33.7, 33.8: hitting times, scale functions -/

section Scale

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Lemma 33.8 (i). For a regular diffusion and `a, b ∈ I`, the function
`x ↦ P_x {τ_b < τ_a}` is continuous and strictly increasing on `[a, b]`. It is not needed that
`a < b`, since `[a, b]` is empty when `b < a` and a singleton when `a = b`. -/
theorem continuousOn_and_strictMonoOn_measure_firstHitTime_lt (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn (fun x : ℝ ↦ (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) (Set.Icc a b) ∧
      StrictMonoOn (fun x : ℝ ↦ (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) (Set.Icc a b) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.continuousOn_and_strictMonoOn_measure_firstHitTime_lt hP ha hb

/-- [kallenberg2021], Lemma 33.8 (ii) and the remark after the lemma: for a regular diffusion and
`a, b ∈ I`, the function `x ↦ E_x τ_{a,b}` is bounded on `[a, b]`. In particular `τ_{a,b} < ∞`
almost surely under `P_x` for every `x ∈ [a, b]`. -/
theorem exists_meanExitTime_le (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (∃ C : ℝ≥0, ∀ x ∈ Set.Icc a b, meanExitTime P a b x ≤ C) ∧
      ∀ x ∈ Set.Icc a b, ∀ᵐ ω ∂P (x : EReal), firstHitTimePair (a : EReal) b ω.1 < ⊤ := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_meanExitTime_le hP ha hb

/-- [kallenberg2021], Theorem 33.7 (i) (Feller, Dynkin): a regular diffusion has a scale function.
-/
theorem exists_isScaleFunction (hP : IsRegularDiffusion I P) : ∃ p : ℝ → ℝ, IsScaleFunction I P p := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isScaleFunction hP

/-- [kallenberg2021], Theorem 33.7 (ii): a nondecreasing function `p` on `I` is a scale function of
a regular diffusion iff `P_x {τ_b < τ_a} = (p(x) - p(a)) / (p(b) - p(a))` for all `a < b` in `I` and
all `x ∈ [a, b]`. For `x = b` the formula forces `p(a) ≠ p(b)`, since in Lean a quotient by `0` is
`0`; so `p` is strictly increasing in both conditions. -/
theorem isScaleFunction_iff_forall_measure_firstHitTime_lt (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hp : MonotoneOn p I) :
    IsScaleFunction I P p ↔ ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ x ∈ Set.Icc a b,
      (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} = (p x - p a) / (p b - p a) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isScaleFunction_iff_forall_measure_firstHitTime_lt hP hp

/-- [kallenberg2021], after Theorem 33.7: if `p` is a scale function of a regular diffusion `X`,
then `p(X)` is a regular diffusion in `p(I)` on a natural scale. The function `p` is extended by
continuity to the closure of `I` in the extended line, as a function `q`. -/
theorem exists_isRegularDiffusion_map_of_isScaleFunction (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hp : IsScaleFunction I P p) :
    ∃ (q : EReal → EReal) (Q : Kernel EReal (ContinuousPath EReal)), Continuous q ∧ (∀ x ∈ I, q x = p x) ∧ IsRegularDiffusion (p '' I) Q ∧
      IsOnNaturalScale (p '' I) Q ∧ ∀ x ∈ I, (Q (p x : EReal)).map Subtype.val = (P (x : EReal)).map fun ω t ↦ q (ω.1 t) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isRegularDiffusion_map_of_isScaleFunction hP hp

end Scale

/-! ### 33.10, 33.11: the Green function, consistency of the mean exit times -/

section Green

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Lemma 33.11. For a regular diffusion on a natural scale in `I`, there is a
function `h`, strictly concave on `I`, such that
`E_x τ_{a,b} = h(x) - (x - a) / (b - a) h(b) - (b - x) / (b - a) h(a)` for all `a < b` in `I` and
`x ∈ [a, b]`. Endpoints that belong to `I` can be used in the formula. The left-hand side is finite
by `exists_meanExitTime_le`. -/
theorem exists_strictConcaveOn_meanExitTime_eq (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    ∃ h : ℝ → ℝ, StrictConcaveOn ℝ I h ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ x ∈ Set.Icc a b,
      (meanExitTime P a b x).toReal = h x - (x - a) / (b - a) * h b - (b - x) / (b - a) * h a := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_strictConcaveOn_meanExitTime_eq hP hs

end Green

end Kallenberg
