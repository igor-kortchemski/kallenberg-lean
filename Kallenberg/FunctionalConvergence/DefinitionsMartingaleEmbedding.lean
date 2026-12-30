/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.Centering
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Definitions for martingale embeddings and time changes

[kallenberg2021], 22.16, 22.17.

Discrete time is indexed by `ℕ`, with `M 0` as the initial value. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace MeasureTheory

section DiscreteTime

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 22.17: the quadratic variation `[M]_n = ∑_{1 ≤ k ≤ n} (ΔM_k)²`
of a process in discrete time, with values in `[0, ∞]`. It is finite; the values are in `[0, ∞]`
because it is used as a clock, whose limit `[M]_∞ = ⨆ n, [M]_n` can be infinite. The initial value
`M 0` does not count. -/
noncomputable def discreteQuadraticVariation (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ₑ ^ 2

/-- [kallenberg2021], before Theorem 22.17: the predictable variation
`⟨M⟩_n = ∑_{1 ≤ k ≤ n} E((ΔM_k)² | 𝓕_{k-1})` of a process in discrete time, for the filtration `𝓕`.
The conditional expectations are in `[0, ∞]`, so no moment is assumed. The process depends on `𝓕`,
and is defined up to a null set. -/
noncomputable def discretePredictableVariation (𝓕 : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k] ω

/-- [kallenberg2021], Theorem 22.17: the process `X_t = ∑_{k ≥ 1} ΔM_k 1 {C_k ≤ t}`, which has the
increments of `M`, the `k`-th one at the time `C_k`. Here `C` is a clock, a nondecreasing process in
discrete time, such as `[M]` or `⟨M⟩`. The sum is the limit of its partial sums in the order of the
indices, not an unconditional sum: if `C_k ≤ t` for every `k`, it is `lim_k M_k - M_0`, and the
series need not converge absolutely. Meant for `t` and `ω` for which the limit exists; otherwise the
value has no meaning. -/
noncomputable def clockTimeChange (C : ℕ → Ω → ℝ≥0∞) (M : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop fun n : ℕ ↦ ∑ k ∈ Finset.range n, {ω | C (k + 1) ω ≤ t}.indicator (fun ω ↦ M (k + 1) ω - M k ω) ω

end DiscreteTime

end MeasureTheory

namespace ProbabilityTheory

/-- [kallenberg2021], Theorem 22.16: the sequence `M` is embedded in the Brownian motion `B` at the
optional times `0 = τ 0 ≤ τ 1 ≤ ⋯`, with the moment conditions of the theorem. There is one
filtration `𝓑` for which `B` is a Brownian motion and all the `τ n` are optional; it may be larger
than the filtration induced by `B`. Almost surely, for every `n`, (i) `M n = B (τ n)`, (ii)
`E(Δτ_{n+1} | σ((M_k, τ_k), k ≤ n)) = E((ΔM_{n+1})² | σ(M_k, k ≤ n))`, (iii)
`E((Δτ_{n+1})² | σ((M_k, τ_k), k ≤ n)) ≤ 4 E((ΔM_{n+1})⁴ | σ(M_k, k ≤ n))`. On the left the past is
that of the pairs, on the right that of `M` alone. The conditional moments are in `[0, ∞]`. -/
structure IsSkorohodEmbedding {Ω : Type*} {m : MeasurableSpace Ω} (𝓑 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) : Prop extends IsBrownianWithOptionalTimes 𝓑 P B τ where
  measurable : ∀ n, Measurable (M n)
  ae_eq : ∀ᵐ ω ∂P, ∀ n, M n ω = B (τ n ω) ω
  condLExp_eq : ∀ n, P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) |
      ⨆ k ≤ n, MeasurableSpace.comap (fun ω ↦ (M k ω, τ k ω)) inferInstance] =ᵐ[P]
    P⁻[fun ω ↦ ‖M (n + 1) ω - M n ω‖ₑ ^ 2 | ⨆ k ≤ n, MeasurableSpace.comap (M k) inferInstance]
  condLExp_sq_le : ∀ n, P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 |
      ⨆ k ≤ n, MeasurableSpace.comap (fun ω ↦ (M k ω, τ k ω)) inferInstance] ≤ᵐ[P]
    fun ω ↦ 4 * P⁻[fun ω ↦ ‖M (n + 1) ω - M n ω‖ₑ ^ 4 | ⨆ k ≤ n, MeasurableSpace.comap (M k) inferInstance] ω

end ProbabilityTheory
