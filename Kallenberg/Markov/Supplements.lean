/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.Internal.Supplements.VectorReflection
public import Kallenberg.Internal.Supplements.InvariantDistribution

/-! # Invariant distributions of any countable chain, and reflection in several dimensions

[kallenberg2021], 11.25 and 14.14.

For 11.25, the chain need be neither irreducible nor aperiodic. The second result is the reflection
principle for a Brownian motion in `ℝᵈ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### 14.14 in `ℝᵈ` -/

section Reflection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Check of the formula used in `identDistrib_reflected_vec`: the coordinates of the reflected
process in `ℝᵈ` are the reflections, by `reflectedProcess`, of the coordinates of the process. -/
theorem reflectedProcess_coord (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (ω : Ω) (i : Fin d) :
    reflectedProcess (fun s ω ↦ B s ω i) τ t ω =
      (stoppedProcess B τ t ω - (B t ω - stoppedProcess B τ t ω)) i := by
  exact Kallenberg.Internal.Supplements.reflectedProcess_coord B τ t ω i

/-- [kallenberg2021], Lemma 14.14 (reflection principle), in `ℝᵈ`: let `B` be an `𝓕`-Brownian motion
in `ℝᵈ` and `τ` an `𝓕⁺`-optional time, possibly infinite. Then the process
`B_{t ∧ τ} - (B t - B_{t ∧ τ})`, in which the increments after `τ` have changed sign, has the law of
`B` on the path space. Where `τ = ∞`, it is `B`. The optional times of `𝓕` are covered. -/
theorem identDistrib_reflected_vec {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω)
      (fun ω (t : ℝ≥0) ↦ stoppedProcess B τ t ω - (B t ω - stoppedProcess B τ t ω)) P P := by
  exact Kallenberg.Internal.Supplements.identDistrib_reflected_vec hB hB𝓕 hτ

end Reflection

/-! ### 11.25 for an arbitrary countable chain -/

/-- [kallenberg2021], Lemma 11.25, for any Markov chain in a countable space: if the convergence
`p^n_{ij} → 0` fails for some `i`, `j`, then an invariant distribution exists. The chain need be
neither irreducible nor aperiodic. `Kallenberg.exists_isInvariantDistribution` is the case of a
chain that is both. -/
theorem exists_isInvariantDistribution_of_not_tendsto {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    (h : ¬ ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  exact Kallenberg.Internal.Supplements.exists_isInvariantDistribution_of_not_tendsto h

end Kallenberg

