/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Kallenberg.Measure.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Local time and occupation measures

[kallenberg2021], Chapter 29.

The sign is left-continuous and equals `-1` at zero. The level comes first in the local time field.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

/-- [kallenberg2021], start of Chapter 29: the left-continuous sign
`sgn (x-) = 1_{(0, ∞)} x - 1_{(-∞, 0]} x`. Its value at `0` is `-1`. It is the left derivative of
`|x|`. -/
noncomputable def Real.leftSign (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- The left derivative of a convex function on `ℝ` is nondecreasing. -/
theorem ConvexOn.monotone_leftDeriv_of_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Monotone fun x ↦ derivWithin f (Set.Iio x) x :=
  fun _ _ hxy ↦ hf.monotoneOn_leftDeriv (by simp) (by simp) hxy

/-- [kallenberg2021], before Theorem 29.5: the measure `μ_f` of a convex function `f` on `ℝ`, with
`μ_f [x, y) = f'(y-) - f'(x-)` for `x ≤ y`. It is the second derivative of `f` in the sense of
distributions. It is built as the Stieltjes measure of the right-continuous version of the left
derivative; see `secondDerivMeasure_Ico`. -/
noncomputable def ConvexOn.secondDerivMeasure {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) : Measure ℝ :=
  hf.monotone_leftDeriv_of_univ.stieltjesFunction.measure

namespace MeasureTheory

/-- [kallenberg2021], Lemma 29.2: `g` solves the reflection problem of Skorohod for the path `f`: it
is nondecreasing and continuous, with `g 0 = 0`, the path `f + g` is nonnegative, and `g` increases
only when `f + g = 0`, that is `∫ 1 {f + g > 0} dg = 0`. -/
structure IsSkorohodReflectionTerm (f g : ℝ≥0 → ℝ) : Prop where
  mono : Monotone g
  continuous : Continuous g
  zero : g 0 = 0
  nonneg : ∀ t, 0 ≤ f t + g t
  pathMeasure_eq_zero : pathMeasure g {t | 0 < f t + g t} = 0

section LocalTime

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], formula (1) of Chapter 29 (Tanaka): `L` is a version of the local time at the
level `a` of the continuous semi-martingale `X`:
`L_t = |X_t - a| - |X_0 - a| - ∫_0^t sgn ((X_s - a)-) dX_s`, almost surely at all times together,
with the left-continuous sign. That `X` is a continuous semi-martingale is contained in the
existence of the integral. The book defines the local time at `a` as that of `X - a` at `0`; see
`isSemimartingaleLocalTime_sub_iff`. -/
def IsSemimartingaleLocalTime (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (L : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ I : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ Real.leftSign (X t ω - a)) I ∧
    Indistinguishable P L fun t ω ↦ |X t ω - a| - |X 0 ω - a| - I t ω

/-- [kallenberg2021], Theorem 29.4: `L` is a regular version of the family of all local times of
`X`. For every level `a`, the process `L a` is a version of the local time at `a`. Almost surely,
for all levels together, `b ↦ L b` is right-continuous at `a` and has a left limit at `a`, uniformly
on every time interval `[0, T]`. That the paths `t ↦ L a t ω` are almost surely continuous and
nondecreasing, for all `a` together, is a consequence; see
`ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField`. -/
structure IsSemimartingaleLocalTimeField (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (L : ℝ → ℝ≥0 → Ω → ℝ) :
    Prop where
  isSemimartingaleLocalTime : ∀ a, IsSemimartingaleLocalTime 𝓕 P X a (L a)
  tendstoUniformlyOn_right : ∀ᵐ ω ∂P, ∀ (a : ℝ) (T : ℝ≥0),
    TendstoUniformlyOn (fun b t ↦ L b t ω) (fun t ↦ L a t ω) (𝓝[>] a) (Set.Iic T)
  exists_tendstoUniformlyOn_left : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ l : ℝ≥0 → ℝ, ∀ T : ℝ≥0,
    TendstoUniformlyOn (fun b t ↦ L b t ω) l (𝓝[<] a) (Set.Iic T)

/-- [kallenberg2021], formula (2) of Chapter 29: the occupation measure
`η_t B = ∫_0^t 1_B (X_s) dQ_s` of a process `X` for a nondecreasing clock `Q`, for each `ω`. The
book takes the clock `Q = [X]`. It is the image of the measure `dQ` on `(0, t]` by the path of `X`.
It is meant for a measurable path of `X`, and it is `0` if the path of `Q` is not nondecreasing. For
`Q` nondecreasing it is finite. -/
noncomputable def clockOccupationMeasure {E : Type*} [MeasurableSpace E] (X : ℝ≥0 → Ω → E) (Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Measure E :=
  ((pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 t)).map fun s ↦ X s ω

end LocalTime

end MeasureTheory
