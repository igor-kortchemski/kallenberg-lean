/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Sampling and convergence for stationary processes

[kallenberg2021], 26.11, 27.1, 30.10 to 30.12.

In continuous time, the shifts are jointly measurable in time and path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: weak mixing and weak ergodicity -/

namespace ProbabilityTheory

section WeakErgodicity

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 26.11: the law `P` is weakly mixing for the shifts `θ`: for
every event `B` with `P B > 0`, the distance in total variation between the averaged laws
`∫_0^1 P ∘ θ_{st}⁻¹ ds` and `∫_0^1 P(· | B) ∘ θ_{st}⁻¹ ds` tends to `0` as `t → ∞`. The norm is
outside the integral. Meant for shifts that are jointly measurable. In discrete time, use
`fun s ↦ θ ⌊s⌋₊` for `θ`. -/
def IsWeaklyShiftMixing (θ : ℝ≥0 → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ⦃B : Set Ω⦄, MeasurableSet B → P B ≠ 0 →
    Tendsto (fun t : ℝ≥0 ↦ etvDist (P.timeAveragedMap θ t) (P[|B].timeAveragedMap θ t)) atTop (𝓝 0)

/-- [kallenberg2021], Theorem 26.11 (iv): the family `P` of laws, with the shifts `θ`, is weakly
ergodic: for any two initial distributions `μ` and `ν`, the distance in total variation between the
averaged laws `∫_0^1 P_μ ∘ θ_{st}⁻¹ ds` and `∫_0^1 P_ν ∘ θ_{st}⁻¹ ds` tends to `0` as `t → ∞`. Meant
for shifts that are jointly measurable. In discrete time, use `fun s ↦ θ ⌊s⌋₊` for `θ`. -/
def IsWeaklyErgodic (θ : ℝ≥0 → Ω → Ω) (P : Kernel S Ω) : Prop :=
  ∀ (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Tendsto (fun t : ℝ≥0 ↦ etvDist ((μ.bind P).timeAveragedMap θ t) ((ν.bind P).timeAveragedMap θ t)) atTop (𝓝 0)

end WeakErgodicity

/-! ### Definitions: sampling from a process -/

/-- [kallenberg2021], before Lemma 27.1: the law of a `μ`-sample `(X_{τ_1}, X_{τ_2}, …)` from the
process `X`, where the sequence `τ` of times has the law `μ` and is independent of `X`. It is the
image of `P ⊗ μ` under `(ω, t) ↦ (X_{t_i}(ω))_i`. Meant for `X` measurable in the pair of the time
and `ω`. On a given space, `X ∘ τ` has this law if `τ` is independent of a σ-field that makes `X`
jointly measurable, see `Kallenberg.hasLaw_sample_of_indep`. -/
noncomputable def sampleLaw {T Ω S ι : Type*} [MeasurableSpace T] [MeasurableSpace S] {m : MeasurableSpace Ω} (X : T → Ω → S) (P : Measure Ω)
    (μ : Measure (ι → T)) : Measure (ι → S) :=
  (P.prod μ).map fun p i ↦ X (p.2 i) p.1

end ProbabilityTheory

namespace MeasureTheory

/-- [kallenberg2021], before Lemma 27.1: laws `μ i` on the space `T^∞` of sequences are
asymptotically invariant if, for every `k`, their projections on the first `k` coordinates are
asymptotically invariant on the group `T^k`. -/
def Measure.IsAsymptoticallyInvariantOnSequences {T ι : Type*} [AddGroup T] [MeasurableSpace T] [MeasurableAdd₂ T] (μ : ι → Measure (ℕ → T))
    (l : Filter ι) : Prop :=
  ∀ k : ℕ, Measure.IsAsymptoticallyInvariant (fun i ↦ (μ i).map fun (t : ℕ → T) (j : Fin k) ↦ t j) l

/-! ### Definitions: convergence of variables with values in `[0, ∞]`, weight functions, vague convergence in probability
-/

section Convergence

variable {ι Ω : Type*} {m : MeasurableSpace Ω}

/-- Convergence in probability of random variables with values in `[0, ∞]`, whose limit can be
infinite, used in [kallenberg2021], Theorem 30.11 (i): it is the convergence in probability of
`exp(-X_i)` to `exp(-Z)`, with `exp(-∞) = 0`. Mathlib's `TendstoInMeasure` for the distance of
`[0, ∞]` is stronger, since every finite number is at distance `∞` from `∞`. Meant for a finite
measure `P`. -/
def TendstoInMeasureENNReal (X : ι → Ω → ℝ≥0∞) (l : Filter ι) (Z : Ω → ℝ≥0∞) (P : Measure Ω) : Prop :=
  TendstoInMeasure P (fun i ω ↦ ENNReal.expNeg (X i ω)) l fun ω ↦ ENNReal.expNeg (Z ω)

/-- Convergence in `L^p` of random variables with values in `[0, ∞]`, used in [kallenberg2021],
Theorems 30.10 and 30.11: the variables and the limit are in `L^p`, so that they are almost surely
finite, and the norm of the difference tends to `0`. The distance `|a - b|` is written
`(a - b) + (b - a)`, with subtractions truncated at `0`. That the variables are in `L^p` must be
asked: without it, two equal variables of infinite mean would be at distance `0`. The exponent `0`
is excluded, since `eLpNorm` at that exponent vanishes on every almost everywhere strongly
measurable function. -/
structure TendstoInLpENNReal (X : ι → Ω → ℝ≥0∞) (l : Filter ι) (Z : Ω → ℝ≥0∞) (p : ℝ≥0∞) (P : Measure Ω) : Prop where
  p_ne_zero : p ≠ 0
  memLp : ∀ i, MemLp (X i) p P
  memLp_limit : MemLp Z p P
  tendsto : Tendsto (fun i ↦ eLpNorm (fun ω ↦ (X i ω - Z ω) + (Z ω - X i ω)) p P) l (𝓝 0)

/-- [kallenberg2021], Theorem 30.12 (i): the vague convergence in probability `η_i → θ` of random
measures (`vP` in the book): `η_i f → θ f` in probability for every bounded, continuous function
`f ≥ 0` with bounded support. All the random measures are defined on the same probability space. -/
def TendstoInMeasureVague {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] (η : ι → Ω → Measure S) (l : Filter ι)
    (θ : Ω → Measure S) (P : Measure Ω) : Prop :=
  ∀ f : S → ℝ≥0, IsVagueTestFunction f → TendstoInMeasureENNReal (fun i ω ↦ ∫⁻ s, f s ∂η i ω) l (fun ω ↦ ∫⁻ s, f s ∂θ ω) P

end Convergence

/-- [kallenberg2021], before Theorem 30.11: a weight function is a probability density `f ≥ 0` with
respect to Lebesgue measure. -/
structure IsWeightFunction {E : Type*} [MeasureSpace E] (f : E → ℝ≥0) : Prop where
  measurable : Measurable f
  lintegral_eq_one : ∫⁻ x, f x = 1

end MeasureTheory
