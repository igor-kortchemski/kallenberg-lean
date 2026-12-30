/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Perfect
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.LocalTime.Definitions

/-! # Regenerative sets and Markov families

[kallenberg2021], Chapter 29.

The Markov property is at fixed times. Potentials take values in `[0, ∞]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: regenerative processes and sets -/

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 29.7: the first entry time `inf {t ≥ r ; t ∈ C}` of a set of
times after the time `r`, equal to `⊤` if there is no such time. If `C` contains its limits from the
right, the infimum is attained, and `C` is determined by its entry times. -/
noncomputable def entryTime (C : Set ℝ≥0) (r : ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | r ≤ t ∧ t ∈ C})

end MeasureTheory

namespace ProbabilityTheory

section Regenerative

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 29.7: the process `X`, with right-continuous paths with left
limits, is regenerative at the state `a`, with law `R` on the path space (the book's `P_a`): for
every optional time `τ`, the conditional law of `θ_τ X` given `𝓕_τ` is `R`, almost surely on
`{τ < ∞, X_τ = a}`. The function `σ` only names the finite values of `τ`. The initial state is not
prescribed. -/
structure IsRegenerativeAt {S : Type*} [TopologicalSpace S] [MeasurableSpace S] (X : ℝ≥0 → Ω → S) (𝓕 : Filtration ℝ≥0 m) (a : S)
    (R : Measure (ℝ≥0 → S)) (P : Measure Ω) : Prop where
  adapted : Adapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag fun t ↦ X t ω
  isProbabilityMeasure : IsProbabilityMeasure R
  condProb_shift : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (σ : Ω → ℝ≥0) ⦃B : Set (ℝ≥0 → S)⦄, MeasurableSet B →
    (∀ ω, τ ω ≠ ⊤ → τ ω = σ ω) → ∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (σ ω) ω = a →
      (P⟦{ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ B ∧ τ ω ≠ ⊤} | hτ.ambientSpace⟧) ω = R.real B

/-- [kallenberg2021], before Theorem 29.7: the random set `Ξ` of times is regenerative, without an
underlying process. It is progressive, contains `0` and its limits from the right almost surely, and
for every optional time `τ` the conditional law of the shifted set `{s ; τ + s ∈ Ξ}` given `𝓕_τ` is
fixed, almost surely on `{τ < ∞, τ ∈ Ξ}`. The law of a set is the law `R` of the process
`r ↦ entryTime Ξ r`; the process of the indicators of `t ∈ Ξ`, at fixed times, would say almost
nothing of a set of Lebesgue measure `0`. -/
structure IsRegenerativeSet (Ξ : Ω → Set ℝ≥0) (𝓕 : Filtration ℝ≥0 m) (R : Measure (ℝ≥0 → WithTop ℝ≥0)) (P : Measure Ω) : Prop where
  isProgressive : IsProgressive 𝓕 fun t ω ↦ (Ξ ω).indicator (fun _ ↦ (1 : ℝ)) t
  isProbabilityMeasure : IsProbabilityMeasure R
  zero_mem : ∀ᵐ ω ∂P, 0 ∈ Ξ ω
  mem_of_frequently : ∀ᵐ ω ∂P, ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ Ξ ω) → t ∈ Ξ ω
  condProb_shift : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (σ : Ω → ℝ≥0) ⦃B : Set (ℝ≥0 → WithTop ℝ≥0)⦄, MeasurableSet B →
    (∀ ω, τ ω ≠ ⊤ → τ ω = σ ω) → ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω →
      (P⟦{ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤} | hτ.ambientSpace⟧) ω = R.real B

/-- [kallenberg2021], Theorem 29.7 (iii): the random set `Ξ` is a locally finite union of disjoint
intervals `[σ_n, σ_n + γ_n)`, whose lengths `γ_n` are i.i.d., exponential with rate `c > 0`. The
intervals are separated by gaps of positive length, so that they are the maximal intervals of `Ξ`.
Their number may be finite: `σ_n = ⊤` if there are at most `n` of them. The lengths of the missing
intervals have no meaning, so "i.i.d." is said of the first `n` lengths, on the event that there are
at least `n` intervals. -/
def HasExponentialIntervals (Ξ : Ω → Set ℝ≥0) (P : Measure Ω) : Prop :=
  ∃ (c : ℝ≥0) (σ : ℕ → Ω → WithTop ℝ≥0) (γ : ℕ → Ω → ℝ≥0), 0 < c ∧ (∀ n, Measurable (σ n)) ∧ (∀ n, Measurable (γ n)) ∧
    (∀ᵐ ω ∂P, σ 0 ω = 0 ∧ (∀ n, σ (n + 1) ω = ⊤ ∨ σ n ω + γ n ω < σ (n + 1) ω) ∧ Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) ∧
      Ξ ω = {t : ℝ≥0 | ∃ n, σ n ω ≤ t ∧ (t : WithTop ℝ≥0) < σ n ω + γ n ω}) ∧
    ∀ (n : ℕ) (u : Fin n → ℝ≥0), P {ω | ∀ i : Fin n, σ i ω ≠ ⊤ ∧ u i < γ i ω} =
      P {ω | ∀ i : Fin n, σ i ω ≠ ⊤} * ∏ i, ENNReal.ofReal (Real.exp (-(c * u i)))

/-- [kallenberg2021], Theorem 29.7: the five cases for a random set `Ξ` of times. The case `i` here
is the case `i + 1` of the book: (i) almost surely `Ξ` is locally finite; (ii) almost surely
`Ξ = ℝ₊`; (iii) `Ξ` is made of disjoint intervals, finitely many in each bounded set, whose lengths
are i.i.d. and exponential, see `HasExponentialIntervals`; (iv) almost surely `Ξ` is nowhere dense
without isolated points, and its closure is the support of Lebesgue measure on `Ξ`; (v) almost
surely `Ξ` is nowhere dense without isolated points, and has Lebesgue measure `0`. -/
def RegenerativeSetCase (Ξ : Ω → Set ℝ≥0) (P : Measure Ω) : Fin 5 → Prop
  | 0 => ∀ᵐ ω ∂P, ∀ t, (Ξ ω ∩ Set.Iic t).Finite
  | 1 => ∀ᵐ ω ∂P, Ξ ω = Set.univ
  | 2 => HasExponentialIntervals Ξ P
  | 3 => ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω) ∧ Preperfect (Ξ ω) ∧ closure (Ξ ω) = (lebesgueNNReal.restrict (Ξ ω)).support
  | 4 => ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω) ∧ Preperfect (Ξ ω) ∧ lebesgueNNReal (Ξ ω) = 0

end Regenerative

/-! ### Definitions: Markov families, lifetimes -/

section Families

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 29.19, first layer: `P`, `x ↦ P_x`, is a Markov family for the
process `X`, the filtration `𝓕` and the shifts `θ`, on a sample space `Ω`. Under `P_x` the process
starts at `x`, and for every `t` the conditional law of `θ_t` given `𝓕_t` is `P_{X_t}`. The Markov
property is at fixed times only. The filtration is any one for which it holds, for example a
right-continuous one. -/
structure IsMarkovFamily (X : ℝ≥0 → Ω → E) (𝓕 : Filtration ℝ≥0 m) (θ : ℝ≥0 → Ω → Ω) (P : Kernel E Ω) : Prop where
  isMarkovKernel : IsMarkovKernel P
  adapted : Adapted 𝓕 X
  measurable_shift : ∀ t, Measurable (θ t)
  shift_shift : ∀ s t ω, θ s (θ t ω) = θ (s + t) ω
  eval_shift : ∀ s t ω, X s (θ t ω) = X (s + t) ω
  ae_eval_zero : ∀ x, ∀ᵐ ω ∂P x, X 0 ω = x
  condProb_shift : ∀ x t ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B

/-- [kallenberg2021], before Lemma 29.19, second layer: `ζ` is a terminal time, or lifetime, for the
filtration `𝓕` and the shifts `θ`: an optional time with `ζ = t + ζ ∘ θ_t` on `{t < ζ}`. Examples
are the terminal time of a Feller process, the constant `⊤`, and the first exit time of a set. -/
structure IsTerminalTime (𝓕 : Filtration ℝ≥0 m) (θ : ℝ≥0 → Ω → Ω) (ζ : Ω → WithTop ℝ≥0) : Prop where
  isStoppingTime : IsStoppingTime 𝓕 ζ
  eq_add_shift : ∀ (t : ℝ≥0) ω, (t : WithTop ℝ≥0) < ζ ω → ζ ω = t + ζ (θ t ω)

/-! ### Definitions: excessive functions, supports, local times at a point -/

/-- [kallenberg2021], before Theorem 29.23: the transition operator
`T_t f(x) = E_x (f(X_t) ; t < ζ)` of the family `P` with lifetime `ζ`. Meant for bounded, measurable
`f`. -/
noncomputable def killedTransition (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (ζ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  ∫ ω in {ω | (t : WithTop ℝ≥0) < ζ ω}, f (X t ω) ∂P x

/-- [kallenberg2021], before Theorem 29.23: `f` is uniformly `α`-excessive: bounded, measurable,
with `0 ≤ e^{-α t} T_t f ≤ f` for all `t`, and `T_t f → f` uniformly as `t → 0`. For a Feller
process the states are those of `S ∪ {∞}`, and the uniform convergence forces `f(∞) = 0`, which is
the usual convention for a function on `S`. -/
structure IsUniformlyExcessive (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (ζ : Ω → WithTop ℝ≥0) (α : ℝ≥0) (f : E → ℝ) : Prop where
  measurable : Measurable f
  exists_le : ∃ C, ∀ x, |f x| ≤ C
  nonneg : ∀ (t : ℝ≥0) x, 0 ≤ Real.exp (-(α * t)) * killedTransition P X ζ t f x
  le : ∀ (t : ℝ≥0) x, Real.exp (-(α * t)) * killedTransition P X ζ t f x ≤ f x
  tendstoUniformly : TendstoUniformly (fun t ↦ killedTransition P X ζ t f) f (𝓝[>] 0)

/-- [kallenberg2021], before Theorem 29.24: the state `a` is regular for itself:
`τ_a = inf {t > 0 ; X_t = a}` is `0` almost surely under `P_a`. -/
def IsRegularForItself (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (a : E) : Prop := ∀ᵐ ω ∂P a, hittingPos X {a} ω = 0

end Families

/-! ### Definitions: the Feller and Brownian instances -/

/-- `Q` is the family of the laws `P_x` of Brownian motion in a Euclidean space: under `P_x`, the
path minus `x` is a standard Brownian motion. -/
def IsBrownianFamily {ι : Type*} (Q : Kernel (EuclideanSpace ℝ ι) (ContinuousPath (EuclideanSpace ℝ ι))) : Prop :=
  ∀ x, IsBrownianVec (fun t ω ↦ ω.1 t - x) (Q x)

/-- `Q` is the family of the laws `P_x` of Brownian motion in `ℝ`: under `P_x`, the path minus `x`
is a standard Brownian motion. -/
def IsRealBrownianFamily (Q : Kernel ℝ (ContinuousPath ℝ)) : Prop := ∀ x, IsBrownianReal (fun t ω ↦ ω.1 t - x) (Q x)

/-- [kallenberg2021], before Theorem 29.21: the density `p_t(x) = (2 π t)^{-d/2} e^{-|x|² / 2t}` of
Brownian motion in `ℝ^d` at the time `t`. Meant for `t > 0`. -/
noncomputable def brownianDensity (d : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t)))

/-- [kallenberg2021], before Theorem 29.21: `u^α(x) = ∫_0^∞ e^{-α t} p_t(x) dt`, in `[0, ∞]`. -/
noncomputable def brownianPotentialDensity (d : ℕ) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t x ∂lebesgueNNReal

/-- [kallenberg2021], before Theorem 29.21: the `α`-potential `U^α μ(x) = ∫ u^α(x - y) μ(dy)` of a
measure `μ` on `ℝ^d`, in `[0, ∞]`. -/
noncomputable def brownianPotential {d : ℕ} (α : ℝ≥0) (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y, brownianPotentialDensity d α (x - y) ∂μ

/-- [kallenberg2021], Theorem 29.25: `L` is the local time of Brownian motion in `ℝ`, for all
starting points together: almost surely `L` is nonnegative, continuous in the level and the time
together, and it is the density of the occupation measure, `∫_0^t 1_B (X_s) ds = ∫_B L_t^y dy`. The
level comes first in `L y t ω`. These properties determine `L` almost surely; they are those of
Theorems 29.4 and 29.5 for `[X]_t = t`. For the comparison with the local times defined by Tanaka's
formula, see `ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField`. -/
structure IsOccupationDensityField (Q : Kernel ℝ (ContinuousPath ℝ)) (L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ) : Prop where
  ae_nonneg : ∀ x, ∀ᵐ ω ∂Q x, ∀ y t, 0 ≤ L y t ω
  ae_continuous : ∀ x, ∀ᵐ ω ∂Q x, Continuous fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 ω
  ae_map_eq_withDensity : ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
    (lebesgueNNReal.restrict (Set.Iic t)).map ω.1 = volume.withDensity fun y ↦ ENNReal.ofReal (L y t ω)

end ProbabilityTheory
