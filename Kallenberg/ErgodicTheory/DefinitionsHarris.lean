/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional

/-! # Potentials and recurrence of Feller processes

[kallenberg2021], 26.10, 26.12 to 26.20.

The Feller processes here are conservative and have paths in `S`, without an added point at
infinity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: tail σ-field, mixing, strong ergodicity, space-time invariant functions -/

/-- [kallenberg2021], before Theorem 26.10: the tail σ-field `𝓣 = ⋂_t σ(θ_t)` of a family `θ` of
shifts on `Ω`. -/
@[instance_reducible]
def MeasurableSpace.shiftTail {ι Ω : Type*} [m : MeasurableSpace Ω] (θ : ι → Ω → Ω) : MeasurableSpace Ω := ⨅ t, m.comap (θ t)

namespace ProbabilityTheory

section Ergodicity

variable {ι S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 26.10: the law `P` is mixing for the shifts `θ`: for every
event `B` with `P B > 0`, the distance in total variation between the images under `θ_t` of `P` and
of the conditional law `P(· | B)` tends to `0` as `t → ∞`. -/
def IsShiftMixing [Preorder ι] (θ : ι → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ⦃B : Set Ω⦄, MeasurableSet B → P B ≠ 0 → Tendsto (fun t ↦ etvDist (P.map (θ t)) (P[|B].map (θ t))) atTop (𝓝 0)

/-- [kallenberg2021], Theorem 26.10 (iv): the family `P` of laws, with the shifts `θ`, is strongly
ergodic: for any two initial distributions `μ` and `ν`, the distance in total variation between the
images under `θ_t` of `P_μ` and `P_ν` tends to `0` as `t → ∞`. The book defines strong ergodicity by
any of the four equivalent conditions of Theorem 26.10. -/
def IsStronglyErgodic [Preorder ι] (θ : ι → Ω → Ω) (P : Kernel S Ω) : Prop :=
  ∀ (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Tendsto (fun t ↦ etvDist ((μ.bind P).map (θ t)) ((ν.bind P).map (θ t))) atTop (𝓝 0)

/-- [kallenberg2021], formula (5) of Chapter 26: the function `f` on `S × ℝ₊`, or `S × ℤ₊`, is
bounded and space-time invariant for the transition kernels `κ t`: it is bounded and measurable in
the pair, and `f(x, s) = E_x f(X_t, s + t)` for all `x`, `s` and `t`. -/
structure IsSpaceTimeInvariant [Add ι] [MeasurableSpace ι] (κ : ι → Kernel S S) (f : S × ι → ℝ) : Prop where
  measurable : Measurable f
  exists_le : ∃ C, ∀ p, |f p| ≤ C
  eq_integral : ∀ x s t, f (x, s) = ∫ y, f (y, s + t) ∂κ t x

end Ergodicity

/-! ### Definitions: potentials -/

section Potentials

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 26.13: the `h`-potential
`U_h f(x) = E_x ∫_0^∞ exp(-A_t) f(X_t) dt`, where `A_t = ∫_0^t h(X_s) ds`, for functions `f, h ≥ 0`.
All values are in `[0, ∞]`, and `exp(-∞) = 0`. Meant for measurable `f` and `h`, and for a process
`X` which is measurable in the pair of the time and the path. -/
noncomputable def ratePotential (X : ℝ≥0 → Ω → S) (P : Kernel S Ω) (h f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal ∂P x

/-- [kallenberg2021], formula (15) of Chapter 26: `Q` is the kernel `Q_x B = U_h (h 1_B)(x)`. The
function `h 1_B` is `B.indicator h`. There is exactly one such kernel, see
`Kallenberg.existsUnique_isRatePotentialKernel`. -/
def IsRatePotentialKernel (X : ℝ≥0 → Ω → S) (P : Kernel S Ω) (h : S → ℝ≥0∞) (Q : Kernel S S) : Prop :=
  ∀ x ⦃B : Set S⦄, MeasurableSet B → Q x B = ratePotential X P h (B.indicator h) x

/-- [kallenberg2021], before Lemma 26.13: the resolvent `U_a f(x) = ∫_0^∞ e^{-a t} T_t f(x) dt` of a
transition semigroup, on measurable functions `f ≥ 0`, with values in `[0, ∞]`. -/
noncomputable def semigroupResolvent (κ : ℝ≥0 → Kernel S S) (a : ℝ≥0) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t))) * (κ t).transitionOpENNReal f x ∂lebesgueNNReal

end Potentials

/-! ### Definitions: conservative Feller processes, densities, recurrence -/

section Feller

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The kernels `κ t` form a transition semigroup of probability kernels on `S`, and the operators
`T_t` that they define form a Feller semigroup on `C₀(S)`. This is a conservative Feller semigroup,
given by its kernels, see `Kallenberg.isConservativeSemigroup_iff_exists_kernel`. -/
structure IsFellerTransitionSemigroup (κ : ℝ≥0 → Kernel S S) : Prop where
  isTransitionSemigroup : Kernel.IsTransitionSemigroup κ
  exists_isFellerSemigroup : ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ ∀ t f x, T t f x = (κ t).transitionOp f x

/-- [kallenberg2021], before Theorem 26.12: `P` is the family `x ↦ P_x`, `x ∈ S`, of the laws of a
conservative Feller process with transition kernels `κ t`. The paths are right-continuous with left
limits, both in `S`. There is no added point `∞`: it would be absorbing and never reached from `S`,
so that the process on `S ∪ {∞}` would not be strongly ergodic. For the relation with
`IsFellerFamily`, see `Kallenberg.map_eq_of_isFellerFamily`. -/
structure IsConservativeFellerFamily (κ : ℝ≥0 → Kernel S S) (P : Kernel S (CadlagPath S)) : Prop where
  isFellerTransitionSemigroup : IsFellerTransitionSemigroup κ
  isPathLaw : ∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) ((P x).map Subtype.val)

/-- [kallenberg2021], before Theorem 26.12: `ρ` is a supporting measure of the semigroup `κ`: it is
locally finite, and there is a continuous function `(x, y, t) ↦ p_t(x, y) > 0` on `S² × (0, ∞)` such
that `κ_t(x, ·)` has the density `p_t(x, ·)` for `ρ`, for all `x` and `t > 0`. A conservative Feller
process with such a measure is called regular in the book. The values of `p` at `t = 0` play no
role. -/
structure HasContinuousPositiveDensity (κ : ℝ≥0 → Kernel S S) (ρ : Measure S) : Prop where
  isLocallyFiniteMeasure : IsLocallyFiniteMeasure ρ
  exists_density : ∃ p : ℝ≥0 → S → S → ℝ≥0, ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2} ∧
    (∀ t x y, 0 < t → 0 < p t x y) ∧ ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞)

/-- [kallenberg2021], before Theorem 26.12: the Feller process with laws `P` is Harris recurrent,
with supporting measure `ρ`: it is regular, and for every `x` and every measurable set `B` with
`ρ B > 0`, the time spent in `B` is infinite, almost surely for `P_x`. The property does not depend
on the supporting measure, see `Kallenberg.isHarrisRecurrent_of_hasContinuousPositiveDensity`. -/
structure IsHarrisRecurrent (κ : ℝ≥0 → Kernel S S) (P : Kernel S (CadlagPath S)) (ρ : Measure S) : Prop where
  isConservativeFellerFamily : IsConservativeFellerFamily κ P
  hasContinuousPositiveDensity : HasContinuousPositiveDensity κ ρ
  ae_lintegral_eq_top : ∀ x ⦃B : Set S⦄, MeasurableSet B → ρ B ≠ 0 →
    ∀ᵐ ω ∂P x, ∫⁻ t, B.indicator (fun _ ↦ 1) (ω.1 t) ∂lebesgueNNReal = ∞

/-- [kallenberg2021], before Theorem 26.17: the process is uniformly transient: for every compact
set `K`, the mean time `E_x ∫_0^∞ 1_K(X_t) dt` spent in `K` is bounded in `x`. In Theorems 26.20 and
26.21, "transient" has this meaning. -/
def IsUniformlyTransient (P : Kernel S (CadlagPath S)) : Prop :=
  ∀ ⦃K : Set S⦄, IsCompact K → ⨆ x, ∫⁻ ω, ∫⁻ t, K.indicator (fun _ ↦ 1) (ω.1 t) ∂lebesgueNNReal ∂P x < ∞

/-- [kallenberg2021], before Theorem 26.20: a Harris recurrent process is positive-recurrent if its
invariant measure `λ ~ ρ` of Theorem 26.18 is bounded. If `S` is not empty, this means that there is
an invariant distribution, see `Kallenberg.isPositiveRecurrent_iff`. -/
structure IsPositiveRecurrent (κ : ℝ≥0 → Kernel S S) (P : Kernel S (CadlagPath S)) (ρ : Measure S) : Prop where
  isHarrisRecurrent : IsHarrisRecurrent κ P ρ
  exists_invariant : ∃ lam : Measure S, IsFiniteMeasure lam ∧ lam ≪ ρ ∧ ρ ≪ lam ∧ ∀ t, (κ t).Invariant lam

/-- [kallenberg2021], before Theorem 26.20: a Harris recurrent process is null-recurrent if it is
not positive-recurrent: its invariant measure is infinite, see `Kallenberg.isNullRecurrent_iff`. -/
structure IsNullRecurrent (κ : ℝ≥0 → Kernel S S) (P : Kernel S (CadlagPath S)) (ρ : Measure S) : Prop where
  isHarrisRecurrent : IsHarrisRecurrent κ P ρ
  not_isPositiveRecurrent : ¬ IsPositiveRecurrent κ P ρ

/-- [kallenberg2021], Lemma 26.15: the functions `h` and `k` are continuous, with values in
`(0, 1]`, and give the two lower bounds (i) `U_2 f(x) ≥ ρ(k f) h(x)` and (ii)
`U_h f(x) ≥ ρ(k f) U_h h(x)`, for all measurable `f ≥ 0` and all `x`. -/
structure IsPotentialMinorant (P : Kernel S (CadlagPath S)) (ρ : Measure S) (h k : S → ℝ≥0) : Prop where
  continuous_left : Continuous h
  continuous_right : Continuous k
  left_mem : ∀ x, 0 < h x ∧ h x ≤ 1
  right_mem : ∀ x, 0 < k x ∧ k x ≤ 1
  le_ratePotential_two : ∀ f : S → ℝ≥0∞, Measurable f → ∀ x,
    (∫⁻ y, k y * f y ∂ρ) * h x ≤ ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ 2) f x
  le_ratePotential : ∀ f : S → ℝ≥0∞, Measurable f → ∀ x,
    (∫⁻ y, k y * f y ∂ρ) * ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) (fun y ↦ h y) x ≤
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) f x

/-- [kallenberg2021], before Theorem 26.20: the process `X` tends to infinity in probability under
`P`: `P(X_t ∈ K) → 0` for every compact set `K`. For the almost sure version, the book's condition
is convergence along the filter `cocompact S`; see `Kallenberg.ae_tendsto_cocompact_iff`. -/
def TendstoInfinityInProbability {Ω : Type*} {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → S) (P : Measure Ω) : Prop :=
  ∀ ⦃K : Set S⦄, IsCompact K → Tendsto (fun t ↦ P {ω | X t ω ∈ K}) atTop (𝓝 0)

end Feller

end ProbabilityTheory
