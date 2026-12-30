/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.KernelSemigroupEquivalence
public import Kallenberg.Internal.Feller.BoundedRateJumpProcesses
public import Kallenberg.Internal.Feller.PseudoPoissonSemigroup

/-! # Semigroups and pseudo-Poisson processes

[kallenberg2021], 17.1, 17.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### 17.1: the semigroup property -/

section Semigroup

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 17.1: let `T_t` be the transition operator of the probability kernel
`μ_t` on a measurable space. For all `s` and `t`, the relation `μ_{s+t} = μ_s μ_t`, at every
starting point, is equivalent to `T_{s+t} = T_s T_t`. The operators act on bounded, measurable
functions, or on finite measurable functions `f ≥ 0`, or on measurable functions with values in
`[0, ∞]`: the three versions are equivalent. The book's product `μ_s μ_t` is `μ t ∘ₖ μ s`. The
book's times are `ℝ≥0`; only an addition is used. -/
theorem kernel_add_eq_comp_tfae {ι : Type*} [Add ι] (μ : ι → Kernel S S) [∀ t, IsMarkovKernel (μ t)] (s t : ι) :
    [μ (s + t) = μ t ∘ₖ μ s,
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        (μ (s + t)).transitionOp f = (μ s).transitionOp ((μ t).transitionOp f),
      ∀ f : S → ℝ≥0, Measurable f → (μ (s + t)).transitionOpENNReal (fun y ↦ (f y : ℝ≥0∞)) =
        (μ s).transitionOpENNReal ((μ t).transitionOpENNReal fun y ↦ (f y : ℝ≥0∞)),
      ∀ f : S → ℝ≥0∞, Measurable f → (μ (s + t)).transitionOpENNReal f =
        (μ s).transitionOpENNReal ((μ t).transitionOpENNReal f)].TFAE := by
  exact Kallenberg.Internal.Feller.kernel_add_eq_comp_tfae μ s t

end Semigroup

/-! ### 17.2: pseudo-Poisson processes -/

section PseudoPoisson

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- [kallenberg2021], Proposition 17.2: let `μ` be the transition semigroup of the pure jump-type
Markov processes with rate kernel `α`, bounded by `c`. On the Banach space of bounded, measurable
functions, the formula `A f (x) = ∫ (f(y) - f(x)) α(x, dy)` defines a bounded operator `A`, and
`T_t = e^{t A}` for all `t ≥ 0`, where `T_t` is the transition operator of `μ_t` and the exponential
series converges in the operator norm. The bound `c = 0` is allowed: then `A = 0`. -/
theorem transitionOp_eq_exp_of_hasRateKernel {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasRateKernel μ α) {c : ℝ≥0}
    (hc : ∀ x, α x Set.univ ≤ c) :
    ∃ A : boundedMeasurable S →L[ℝ] boundedMeasurable S, (∀ f x, (A f).1 x = α.jumpGenerator (fun y ↦ f.1 y) x) ∧
      ∀ (t : ℝ≥0) (f : boundedMeasurable S) (x : S),
        (expSemigroup A t f).1 x = (μ t).transitionOp (fun y ↦ f.1 y) x := by
  exact Kallenberg.Internal.Feller.transitionOp_eq_exp_of_hasRateKernel hα hc

/-- [kallenberg2021], Proposition 17.2, with an explicit series: for a bounded, measurable function
`f`, `T_t f = ∑_n (t^n / n!) A^n f`, uniformly on `S`, where `A f (x) = ∫ (f(y) - f(x)) α(x, dy)`.
-/
theorem tendstoUniformly_sum_jumpGenerator {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasRateKernel μ α) {c : ℝ≥0}
    (hc : ∀ x, α x Set.univ ≤ c) {f : S → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) :
    TendstoUniformly (fun (N : ℕ) x ↦ ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x)
      ((μ t).transitionOp f) atTop := by
  exact Kallenberg.Internal.Feller.tendstoUniformly_sum_jumpGenerator hα hc hf hfb t

/-- [kallenberg2021], proof of Proposition 17.2: let `X = Y ∘ N` be a pseudo-Poisson process, for a
chain `Y` with transition kernel `κ` and a Poisson process `N` of rate `c > 0`. Then `X` has a
transition semigroup `μ`, with `T_t f (x) = ∑_n e^{-c t} (c t)^n / n! K^n f (x)`, where `K^n` is the
transition operator of `κ^n`. -/
theorem exists_semigroup_of_isPseudoPoisson {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} {κ : Kernel S S} {c : ℝ≥0}
    (h : IsPseudoPoisson X Y N κ c P) :
    ∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
      ∀ (t : ℝ≥0) (f : S → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) → ∀ x,
        HasSum (fun n : ℕ ↦ Real.exp (-(c * t)) * (c * t : ℝ) ^ n / n.factorial * (κ ^ n).transitionOp f x)
          ((μ t).transitionOp f x) := by
  exact Kallenberg.Internal.Feller.exists_semigroup_of_isPseudoPoisson hXm h

end PseudoPoisson

end Kallenberg

