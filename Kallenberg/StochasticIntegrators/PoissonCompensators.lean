/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.RawFiltrationCompensator
public import Kallenberg.Internal.StochasticIntegrators.BrownPoissonConvergence

/-! # Poisson convergence from compensators

[kallenberg2021], 15.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 15.19: Poisson convergence -/

section PoissonConvergence

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Corollary 15.19 (Brown): if the compensators `ξh n` of simple point processes
`ξ n` on `(0, ∞)` satisfy `ξh n (0, t] → t` in probability for every `t > 0`, then `ξ n` converges
in distribution, for the vague topology, to a Poisson process `ζ` on `ℝ₊` with rate `1`. Each `ξ n`
has its own probability space and its own filtration, on which no condition is needed, and it may
have finitely many points. The convergence is that of random measures on `ℝ≥0`, where the bounded
sets are those of `[0, ∞)`: the points near `0` count. -/
theorem tendstoInLawVague_isPoissonProcess_of_tendsto_compensator {𝓕 : ∀ n, Filtration ℝ≥0 (m n)} {ξ ξh : ∀ n, Ω n → Measure ℝ≥0}
    (hξ : ∀ n, IsTimeCompensator (𝓕 n) (P n) (ξ n) (ξh n)) (hsimple : ∀ n, ∀ᵐ ω ∂P n, (ξ n ω).IsSimplePointMeasure)
    {ζ : Ω' → Measure ℝ≥0} (hζ : IsPoissonProcess ζ lebesgueNNReal P')
    (h : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ |massProcess (ξh n) t ω - t|}) atTop (𝓝 0)) :
    TendstoInLawVague ξ atTop ζ P P' := by
  exact Kallenberg.Internal.StochasticIntegrators.tendstoInLawVague_isPoissonProcess_of_tendsto_compensator hξ hsimple hζ h

end PoissonConvergence

end Kallenberg

