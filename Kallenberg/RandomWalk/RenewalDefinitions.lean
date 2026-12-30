/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Kallenberg.LimitTheorems.Attraction
public import Kallenberg.Markov.Definitions
public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.WienerHopfDefinitions

/-! # Renewal measures, stationary renewal processes and direct Riemann integrability: definitions

[kallenberg2021], 12.19 to 12.24.

Laws of steps and delays are measures on `ℝ`; a law on `[0, ∞)` is a law `μ` on `ℝ` with
`μ (-∞, 0) = 0`. Occupation measures live on `ℝ`. Statements on the half-line concern measures on
`ℝ≥0`, obtained by `Measure.futureFrom`, which looks at the future from a time `t`. A mean that may
be infinite is a lower Lebesgue integral in `[0, ∞]`, or an element of `EReal` when it has a sign.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: measures on the line and the half-line -/

namespace MeasureTheory

namespace Measure

/-- [kallenberg2021], before Theorem 12.19: the measure `ξ` seen from time `t`, as a measure on
`[0, ∞)`. The mass of `B ⊆ [0, ∞)` is `ξ (B + t)`. For `t = 0` it is the restriction of `ξ` to
`[0, ∞)`. -/
noncomputable def futureFrom (ξ : Measure ℝ) (t : ℝ) : Measure ℝ≥0 := ξ.comap fun x : ℝ≥0 ↦ (x : ℝ) + t

/-- [kallenberg2021], after Theorem 12.21: the renewal measure `∑_{n ≥ 0} μ^{*n}` of a law `μ`. The
term `n = 0` is the Dirac mass at `0`. -/
noncomputable def renewalMeasure {E : Type*} [AddMonoid E] [MeasurableSpace E] (μ : Measure E) : Measure E :=
  Measure.sum fun n ↦ μ.convPower n

/-- [kallenberg2021], Theorem 12.19 (ii): the delay law of the stationary renewal process with
spacing law `μ` on `[0, ∞)`, with density `m⁻¹ μ (s, ∞)` on `[0, ∞)`, where `m` is the mean of `μ`.
It is a probability measure when `0 < m < ∞`, and it is `0` when `m = ∞`. -/
noncomputable def equilibriumDelay (μ : Measure ℝ) : Measure ℝ :=
  (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • (volume.restrict (Set.Ici 0)).withDensity fun s ↦ μ (Set.Ioi s)

/-- [kallenberg2021], Corollary 12.20: the law of the first strict ascending ladder height of a
random walk started at `0` with step law `μ`. It is built from the sums `w 0 + ⋯ + w (n - 1)` of
independent variables `w k` of law `μ`, on the product space. Only the event where the ladder time
is finite counts, so that the total mass is the probability of this event. -/
noncomputable def ladderHeightLaw (μ : Measure ℝ) : Measure ℝ :=
  ((Measure.infinitePi fun _ : ℕ ↦ μ).restrict
    {w | strictAscTime (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k) 1 w < ⊤}).map
      (stoppedValue (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k)
        (strictAscTime (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k) 1))

/-- [kallenberg2021], before Theorem 12.21: `μ` is non-arithmetic if the additive subgroup generated
by its support is dense in `ℝ`. This is not the notion `IsNonLattice` of Chapter 6, which also
excludes shifted subgroups. -/
def IsNonArithmetic (μ : Measure ℝ) : Prop := Dense (AddSubgroup.closure μ.support : Set ℝ)

/-- [kallenberg2021], before Proposition 12.15 and Theorem 12.21: the mean of a law on `ℝ`, as the
difference in `[-∞, ∞]` of the means of the positive and negative parts. Meant for laws where one of
these two is finite; if both are infinite, the value is `-∞` and has no meaning. -/
noncomputable def extMean (μ : Measure ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal x ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, ENNReal.ofReal (-x) ∂μ : ℝ≥0∞) : EReal)

/-- [kallenberg2021], before Theorem 12.21: vague convergence, tested on the continuous functions
`f ≥ 0` with compact support. The integrals are in `[0, ∞]`, so that nothing is hidden when a
measure is not locally finite. -/
def TendstoVaguely {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] (μ : ι → Measure S) (l : Filter ι)
    (ν : Measure S) : Prop :=
  ∀ f : S → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μ i) l (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν))

end Measure

/-! ### Definitions: the renewal equation -/

/-- A function on `[0, ∞)` is locally bounded if it is bounded on every `[0, t]`. -/
def IsLocallyBoundedFun (f : ℝ≥0 → ℝ) : Prop := ∀ t, ∃ C, ∀ s ≤ t, |f s| ≤ C

/-- [kallenberg2021], before Theorem 12.24: the convolution
`(F ∗ μ)_t = ∫_{[0, t]} F (t - s) μ(ds)`. Both endpoints count. Meant for a measure `μ` that is
finite on bounded sets and a measurable, locally bounded `F`, where the integrals exist. -/
noncomputable def halfLineConv (F : ℝ≥0 → ℝ) (μ : Measure ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Set.Icc 0 (t : ℝ), F (t - s.toNNReal) ∂μ

/-- [kallenberg2021], formula (13): the step function equal to `a j` on `[j h, (j + 1) h)`, for
`j ≥ 0`. The book's `a_j` is `a (j - 1)`. Meant for `h > 0`. -/
noncomputable def regularStep (h : ℝ≥0) (a : ℕ → ℝ) (t : ℝ≥0) : ℝ := a ⌊t / h⌋₊

/-- [kallenberg2021], formula (13): a regular step function, with some mesh `h > 0`. -/
def IsRegularStep (f : ℝ≥0 → ℝ) : Prop := ∃ h > 0, ∃ a : ℕ → ℝ, f = regularStep h a

/-- [kallenberg2021], before Theorem 12.24: a measurable `f` on `[0, ∞)` is directly Riemann
integrable if `λ|f| < ∞` and there are regular step functions `f_n⁻ ≤ f ≤ f_n⁺` with
`λ(f_n⁺ - f_n⁻) → 0`. The bounds hold at every point, and the meshes of `f_n⁻` and `f_n⁺` may
differ. -/
structure IsDirectlyRiemannIntegrable (f : ℝ≥0 → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f lebesgueNNReal
  exists_step : ∃ lo up : ℕ → ℝ≥0 → ℝ, (∀ n, IsRegularStep (lo n)) ∧ (∀ n, IsRegularStep (up n)) ∧
    (∀ n t, lo n t ≤ f t ∧ f t ≤ up n t) ∧
    Tendsto (fun n ↦ ∫⁻ t, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal) atTop (𝓝 0)

/-- [kallenberg2021], Lemma 12.22: for a sequence `x` that reaches `[t, ∞)`, the value `x n - t` at
the first `n ≥ 0` with `x n ≥ t`. -/
noncomputable def overshoot (x : ℕ → ℝ) (t : ℝ) : ℝ := x (sInf {n | t ≤ x n}) - t

end MeasureTheory

/-! ### Definitions: walks with an initial law, stationarity, convergence of random measures -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 12.19: `X` is a random walk based on the step law `μ` and the
initial law `ν`. The variable `X 0` has law `ν`, the process `X - X 0` is a random walk started at
`0` with step law `μ`, and the two are independent. When both laws are carried by `[0, ∞)`, the
occupation measure of `X` is a renewal process based on `μ`, `ν`. -/
structure IsRandomWalkFrom {Ω E : Type*} {m : MeasurableSpace Ω} [AddCommGroup E] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ ν : Measure E) (P : Measure Ω) : Prop where
  hasLaw_zero : HasLaw (X 0) ν P
  isRandomWalk_sub : IsRandomWalk (fun n ω ↦ X n ω - X 0 ω) P
  hasLaw_step : HasLaw (fun ω ↦ X 1 ω - X 0 ω) μ P
  indepFun : IndepFun (X 0) (fun ω n ↦ X n ω - X 0 ω) P

/-- [kallenberg2021], before Theorem 12.19: a random measure `ξ` on `ℝ` is stationary on `[0, ∞)`
if, for every `t ≥ 0`, the measure seen from `t` has the same law, on the space of measures on
`[0, ∞)`, as the measure seen from `0`. -/
def IsStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω} (ξ : Ω → Measure ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, IdentDistrib (fun ω ↦ (ξ ω).futureFrom t) (fun ω ↦ (ξ ω).futureFrom 0) P P

/-- [kallenberg2021], before Theorem 12.21: convergence in distribution of random measures for the
vague topology, defined by the convergence in distribution of `ξ_i f` to `ζ f` for every continuous
`f ≥ 0` with compact support. Meant for random measures that are almost surely locally finite, where
these integrals are finite. -/
def TendstoVaguelyInDistribution {ι S Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    [TopologicalSpace S] [MeasurableSpace S] (ξ : ι → Ω → Measure S) (l : Filter ι) (ζ : Ω' → Measure S)
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] : Prop :=
  ∀ f : S → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    TendstoInDistribution (fun i ω ↦ ∫ x, f x ∂ξ i ω) l (fun ω ↦ ∫ x, f x ∂ζ ω) (fun _ ↦ P) P'

end ProbabilityTheory
