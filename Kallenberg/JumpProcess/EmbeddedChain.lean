/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Explosion
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.Synthesis

/-! # Embedded chains, synthesis and explosion

[kallenberg2021], 13.3 to 13.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace Kallenberg

/-! ### 13.3: the embedded Markov chain -/

section EmbeddedChain

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
  {μ μ' : ℝ≥0 → Kernel S S} {α : Kernel S S}

/-- [kallenberg2021], Theorem 13.3: let `X` be a pure jump-type Markov process with rate kernel
`α = c μ`. On an extension of the probability space, which carries the randomization variables,
there are a Markov chain `Y` with transition kernel `μ` and i.i.d. exponential variables `γ_n` with
mean `1`, independent of `Y`, such that almost surely, for all `n`, (i) `X_t = Y_n` for
`t ∈ [τ_n, τ_{n+1})`, and (ii) `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`. The initial distribution is
arbitrary, and absorbing states are allowed. -/
theorem exists_isEmbeddedChain (hα : HasRateKernel μ α)
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
      (γ : ℕ → Ω' → ℝ), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsEmbeddedChain (fun t ↦ X t ∘ π) α Y γ P' := by
  exact Kallenberg.Internal.JumpProcess.exists_isEmbeddedChain hα hX hj

/-- [kallenberg2021], before Theorem 13.3: the laws `P_x` are determined by the rate kernel. Two
semigroups with the same rate kernel are equal; the laws `P_x` are then equal by
`ProbabilityTheory.IsPureJumpFamily.unique`. -/
theorem _root_.ProbabilityTheory.HasRateKernel.semigroup_unique (hα : HasRateKernel μ α) (hα' : HasRateKernel μ' α) : μ = μ' := by
  exact Kallenberg.Internal.JumpProcess.HasRateKernel_semigroup_unique hα hα'

end EmbeddedChain

/-! ### 13.4: synthesis -/

section Synthesis

variable {S : Type*} [MeasurableSpace S] {α : Kernel S S}

/-- Check of `chainClockLaw`: it is the joint law of `(Y, γ)` for any chain and clocks, on any
probability space. So a statement for this law and every initial distribution is a statement for all
such pairs. -/
theorem map_chain_clocks_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (h : IsChainWithClocks α.jumpKernel Y γ P) :
    P.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) = chainClockLaw α (P.map (Y 0)) := by
  exact Kallenberg.Internal.JumpProcess.map_chain_clocks_eq h

variable [StandardBorelSpace S]

/-- [kallenberg2021], Theorem 13.4: let `α = c μ` be a kernel on `S`, finite at each state, with
`α(x, {x}) = 0`. For `Y` a Markov chain with transition kernel `μ`, and `γ_n` independent of `Y`,
i.i.d. and exponential with mean `1`, the following are equivalent: (i) `∑ γ_n / c(Y_{n-1}) = ∞`
almost surely, for every initial distribution of `Y`; (ii) `α` is the rate kernel of a pure
jump-type Markov process on `ℝ≥0`, which exists from every state. -/
theorem tsum_eq_top_iff_exists_hasRateKernel (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0) :
    (∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
      ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α := by
  exact Kallenberg.Internal.JumpProcess.tsum_eq_top_iff_exists_hasRateKernel hfin hself

/-- [kallenberg2021], Theorem 13.4, the construction: under (i), for any chain `Y` and clocks `γ`,
the process `X` equal to `Y_n` on `[τ_n, τ_{n+1})`, with `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`, is a
pure jump-type Markov process with rate kernel `α`, for its induced filtration, and it starts from
`Y 0`. -/
theorem hasTransitionKernels_clockPath (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → S}
    {γ : ℕ → Ω → ℝ} (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∃ (μ : ℝ≥0 → Kernel S S)
      (hm : ∀ t, Measurable fun ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t),
      HasRateKernel μ α ∧
        HasTransitionKernels (fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
          (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P ∧
        (∀ᵐ ω ∂P, IsPureJumpPath (clockPath α (fun n ↦ Y n ω) fun n ↦ γ n ω)) ∧
        ∀ᵐ ω ∂P, clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 0 = Y 0 ω := by
  exact Kallenberg.Internal.JumpProcess.hasTransitionKernels_clockPath hfin hself h hY

end Synthesis

/-! ### 13.5: explosion -/

section Explosion

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {α : Kernel S S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}

/-- [kallenberg2021], Proposition 13.5: for a rate kernel `α`, possibly explosive, a chain `Y` with
its jump kernel and clocks `γ`, let `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`. Then almost surely `τ_n → ∞`
iff `∑ 1 / c(Y_n) = ∞`. The initial distribution is arbitrary, and the terms with rate `0` are
infinite. -/
theorem tendsto_holdingSum_iff (hfin : α.IsPointwiseFinite)
    (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∀ᵐ ω ∂P, Tendsto (holdingSum α (fun k ↦ Y k ω) fun k ↦ γ k ω) atTop (𝓝 ∞) ↔
      ∑' n, (α (Y n ω) Set.univ)⁻¹ = ∞ := by
  exact Kallenberg.Internal.JumpProcess.tendsto_holdingSum_iff hfin hY

/-- [kallenberg2021], Proposition 13.5, last assertion: if the initial state `x` is recurrent for
the chain `Y`, then `τ_n → ∞` almost surely. Only `{x}` is assumed measurable, so that the visits to
`x` are events. -/
theorem tendsto_holdingSum_of_isRecurrentState (hfin : α.IsPointwiseFinite)
    (hY : IsChainWithClocks α.jumpKernel Y γ P) {x : S} (hxm : MeasurableSet {x}) (h0 : P.map (Y 0) = Measure.dirac x)
    (hx : α.jumpKernel.IsRecurrentState x) :
    ∀ᵐ ω ∂P, Tendsto (holdingSum α (fun k ↦ Y k ω) fun k ↦ γ k ω) atTop (𝓝 ∞) := by
  exact Kallenberg.Internal.JumpProcess.tendsto_holdingSum_of_isRecurrentState hfin hY hxm h0 hx

end Explosion

end Kallenberg

