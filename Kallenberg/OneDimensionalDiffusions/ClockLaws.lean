/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianGreen
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockIntegral
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockPullback
public import Kallenberg.Internal.OneDimensionalDiffusions.EquationSpeed
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
public import Kallenberg.Internal.OneDimensionalDiffusions.FiniteGreen
public import Kallenberg.Internal.OneDimensionalDiffusions.FreeAtom
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
public import Kallenberg.Internal.OneDimensionalDiffusions.OrdinaryMotion
public import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceDiffusion
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceMarkov

/-! # Diffusions as time-changed Brownian motions, and Green functions of intervals

[kallenberg2021], 33.9 to 33.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- Check of the definitions, and [kallenberg2021], after Theorem 33.9: Brownian motion in `ℝ` is a
regular, recurrent diffusion on a natural scale, and its speed measure is Lebesgue measure. -/
theorem exists_isRegularDiffusion_brownian {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) :
    ∃ P : Kernel EReal (ContinuousPath EReal), (∀ x : ℝ, (P (x : EReal)).map Subtype.val = (W x).map fun ω t ↦ (ω.1 t : EReal)) ∧
      IsRegularDiffusion Set.univ P ∧ IsOnNaturalScale Set.univ P ∧ IsRecurrentDiffusion Set.univ P ∧ IsSpeedMeasure Set.univ P volume := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isRegularDiffusion_brownian hW

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- Check of `IsTimeChangeMeasure`: a regular diffusion which is a time-changed Brownian motion is
on a natural scale. So the statements below that assume `IsTimeChangeMeasure I P ν` do not assume
`IsOnNaturalScale I P`. -/
theorem isOnNaturalScale_of_isTimeChangeMeasure (hP : IsRegularDiffusion I P) {ν : Measure ℝ} (hν : IsTimeChangeMeasure I P ν) :
    IsOnNaturalScale I P := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isOnNaturalScale_of_isTimeChangeMeasure hP hν

end Checks

/-! ### 33.10, 33.11: the Green function, consistency of the mean exit times -/

section Green

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Lemma 33.10, formula (13). For Brownian motion with occupation-density local
time `L` and `x ∈ [a, b]`, `E_x L^y_σ = g_{a,b}(x, y)`, where `σ` is the first time when `B` is not
in `(a, b)`. Either or both endpoints can be infinite. At time `∞`, `L^y_∞` is `sup_s L^y_s`. The
equality holds for every real `y`, and both sides are zero for `y ∉ [a, b]`. -/
theorem lintegral_localTime_exit_eq_intervalGreenFunction {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} (hL : IsOccupationDensityField W L) {a b : EReal} {x : ℝ} (hax : a ≤ x) (hxb : (x : EReal) ≤ b) (y : ℝ) :
    ∫⁻ ω, ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo a b} ω),
      ENNReal.ofReal (L y s ω) ∂W x = intervalGreenFunction a b x y := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.lintegral_localTime_exit_eq_intervalGreenFunction hW hL hax hxb y

/-- For formula (12) in [kallenberg2021], Lemma 33.10, let `X` be a regular diffusion in `I` that is
a time-changed Brownian motion based on `ν`. For every measurable `f ≥ 0` and every real `x` in the
closure of `I` with `a ≤ x ≤ b`, the identity
`E_x ∫_0^{τ_{a,b}} f(X_t) dt = ∫ g_{a,b}(x, y) f(y) ν(dy)` holds when both barriers belong to the
closure of `I` in the extended line. For a recurrent diffusion, one can also take `a = -∞` or
`b = +∞`, independently. The function `g_{a,b}` is `0` outside `[a, b]` and at `a` and `b`, where
`ν` can have infinite mass and `0 · ∞ = 0`. In the first case a barrier can be infinite if `I` is
unbounded, without recurrence. -/
theorem lintegral_lintegral_firstHitTimePair_eq (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) {a b : EReal}
    (h : (a ∈ closure ((↑) '' I : Set EReal) ∧ b ∈ closure ((↑) '' I : Set EReal)) ∨
      IsRecurrentDiffusion I P ∧ (a = ⊥ ∨ a ∈ closure ((↑) '' I : Set EReal)) ∧ (b = ⊤ ∨ b ∈ closure ((↑) '' I : Set EReal)))
    {x : ℝ} (hx : x ∈ closure I) (hax : a ≤ x) (hxb : (x : EReal) ≤ b) :
    ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1}, f (ω.1 t).toReal ∂lebesgueNNReal ∂P (x : EReal) =
      ∫⁻ y, intervalGreenFunction a b x y * f y ∂ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.lintegral_lintegral_firstHitTimePair_eq hP hν hf h hx hax hxb

/-- Formula (14) of [kallenberg2021], Chapter 33, gives `E_x τ_{a,b} = ∫ g_{a,b}(x, y) ν(dy)` under
the conditions of Lemma 33.10. Here `x` is real, lies in the closure of `I`, and satisfies
`a ≤ x ≤ b`. Both barriers may lie in the extended-line closure of `I`, and for a recurrent
diffusion one can also take `a = -∞` or `b = +∞`, independently. -/
theorem meanExitTime_eq_lintegral_intervalGreenFunction (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {a b : EReal}
    (h : (a ∈ closure ((↑) '' I : Set EReal) ∧ b ∈ closure ((↑) '' I : Set EReal)) ∨
      IsRecurrentDiffusion I P ∧ (a = ⊥ ∨ a ∈ closure ((↑) '' I : Set EReal)) ∧ (b = ⊤ ∨ b ∈ closure ((↑) '' I : Set EReal)))
    {x : ℝ} (hx : x ∈ closure I) (hax : a ≤ x) (hxb : (x : EReal) ≤ b) :
    meanExitTime P a b x = ∫⁻ y, intervalGreenFunction a b x y ∂ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.meanExitTime_eq_lintegral_intervalGreenFunction hP hν h hx hax hxb

end Green

/-! ### 33.9: speed measures -/

section Speed

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- A counterexample to uniqueness in [kallenberg2021], Theorem 33.9 (i), without a convention for
the mass at absorbing endpoints. On `I = [0, 1]`, let `ν` be Lebesgue measure on `[0, 1]` plus a
unit mass at each `2⁻ⁿ⁻¹` for `n ≥ 0`. The endpoint `0` is accessible and absorbing. The measures
`ν` and `ν + δ₀` give the same regular diffusion on a natural scale, although their masses at `0`
are `0` and `1`, respectively. -/
theorem exists_isTimeChangeMeasure_ne :
    ∃ P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Icc 0 1) P ∧ IsOnNaturalScale (Set.Icc 0 1) P ∧
      ∃ ν ν' : Measure ℝ, IsTimeChangeMeasure (Set.Icc 0 1) P ν ∧ IsTimeChangeMeasure (Set.Icc 0 1) P ν' ∧ ν {0} ≠ ν' {0} := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isTimeChangeMeasure_ne

/-- In [kallenberg2021], Theorem 33.9 (ii), let `I` be an interval with nonempty interior and `ν` a
measure on `ℝ` that is zero outside the closure of `I`, with `ν [a, b] ∈ (0, ∞)` for `a < b` in the
interior of `I`. The interval must fit the measure. An endpoint `e ∈ I` must satisfy
`∫ |y - e| ν(dy) < ∞` on some neighborhood of `e`, and every neighborhood of a finite endpoint
`e ∉ I` must have infinite mass. The Brownian motions with the time change based on `ν` then form a
unique regular diffusion in `I` on a natural scale. The laws `P_x` are also determined for `x ∉ I`,
where they are carried by constant paths. -/
theorem existsUnique_isRegularDiffusion_of_measure (hI : I.OrdConnected) (hI₀ : (interior I).Nonempty) {ν : Measure ℝ} (hν₀ : ν (closure I)ᶜ = 0)
    (hν : ∀ a ∈ interior I, ∀ b ∈ interior I, a < b → 0 < ν (Set.Icc a b) ∧ ν (Set.Icc a b) < ∞)
    (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞) (hnot : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet) :
    ∃! P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion I P ∧ IsOnNaturalScale I P ∧ IsTimeChangeMeasure I P ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.existsUnique_isRegularDiffusion_of_measure hI hI₀ hν₀ hν hmem hnot

/-- [kallenberg2021], after Theorem 33.9. Let a regular diffusion in `I` be a Brownian time change
based on `ν`. Suppose `σ` is nonzero throughout the interior of `I` and that the diffusion law from
every interior starting point is a weak solution law for `dX = σ(X) dB`. Then `ν` has density `σ⁻²`
on the interior of `I`. -/
theorem restrict_interior_eq_reciprocalSquareMeasure_of_isWeakSolutionLaw (hP : IsRegularDiffusion I P) {ν : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) {σ : ℝ → ℝ} (hσ : ∀ x ∈ interior I, σ x ≠ 0)
    (hX : ∀ x ∈ interior I, IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0)
      ((P (x : EReal)).map fun ω ↦ ContinuousMap.ofPath fun t (_ : Fin 1) ↦ (ω.1 t).toReal)) :
    ν.restrict (interior I) = (reciprocalSquareMeasure σ).restrict (interior I) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.restrict_interior_eq_reciprocalSquareMeasure_of_isWeakSolutionLaw hP hν hσ hX

end Speed

end Kallenberg
