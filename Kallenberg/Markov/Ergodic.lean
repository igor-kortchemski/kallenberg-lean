/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.Coupling
public import Kallenberg.Internal.Markov.Ergodic

/-! # Convergence of Markov chains

[kallenberg2021], 11.22 to 11.26. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u

/-! ### Definitions: path laws, recurrence, period, irreducibility, invariant distributions -/

namespace Kallenberg

/-! ### 11.20 to 11.22, 11.24 to 11.26 -/

section Countable

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

/-- [kallenberg2021], Theorem 11.22 (Markov, Kolmogorov, Orey): for an irreducible and aperiodic
chain, exactly one of two cases occurs. (i) There is a unique invariant distribution `ν`; it
satisfies `ν {i} > 0` for every `i`, and for every initial distribution `μ` the law `P_μ ∘ θ_n⁻¹` of
the shifted path converges to `P_ν` in total variation, on the path space. (ii) There is no
invariant distribution, and `p^n_{ij} → 0` for all `i`, `j`. -/
theorem convergence_dichotomy (hκ : κ.IsIrreducibleChain) (haper : ∀ i, κ.IsAperiodicState i) :
    Xor
      (∃ ν : Measure S, κ.IsInvariantDistribution ν ∧
        (∀ ν', κ.IsInvariantDistribution ν' → ν' = ν) ∧ (∀ i, 0 < ν {i}) ∧
        ∀ μ : Measure S, IsProbabilityMeasure μ →
          Tendsto (fun n ↦ etvDist ((μ.bind κ.pathKernel).map (shiftPath n)) (ν.bind κ.pathKernel))
            atTop (𝓝 0))
      ((∀ ν : Measure S, ¬ κ.IsInvariantDistribution ν) ∧
        ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) := by
  exact Kallenberg.Internal.Markov.convergence_dichotomy hκ haper

/-- [kallenberg2021], Lemma 11.24: let `κ` have transition matrix `p_{ii'}`, and suppose that the
chain in `S × S` with transition matrix `p_{ii'} p_{jj'}` is irreducible and recurrent. Then the
laws of the shifted paths of the chain in `S`, for any two initial distributions `μ` and `ν`, become
close in total variation on the path space: `‖P_μ ∘ θ_n⁻¹ - P_ν ∘ θ_n⁻¹‖ → 0`. -/
theorem tendsto_etvDist_shift_of_recurrent_prod (hκ : (κ ∥ₖ κ).IsIrreducibleChain)
    (hrec : ∀ p, (κ ∥ₖ κ).IsRecurrentState p) (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    Tendsto (fun n ↦ etvDist ((μ.bind κ.pathKernel).map (shiftPath n))
      ((ν.bind κ.pathKernel).map (shiftPath n))) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Markov.tendsto_etvDist_shift_of_recurrent_prod hκ hrec μ ν

/-- [kallenberg2021], Lemma 11.25: for an irreducible and aperiodic chain, if the convergence
`p^n_{ij} → 0` fails for some `i`, `j`, then an invariant distribution exists. -/
theorem exists_isInvariantDistribution (hκ : κ.IsIrreducibleChain)
    (haper : ∀ i, κ.IsAperiodicState i)
    (h : ¬ ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  exact Kallenberg.Internal.Markov.exists_isInvariantDistribution hκ haper h

/-- [kallenberg2021], Theorem 11.26 (Kolmogorov): for states `i`, `j` with `j` aperiodic,
`p^n_{ij} → P_i(τ_j < ∞) / E_j τ_j`. The chain need not be irreducible. The quotient is taken in
`[0, ∞]`, where `E_j τ_j ≥ 1`; if `E_j τ_j = ∞`, the limit is `0`. -/
theorem tendsto_pow_apply_singleton (i : S) {j : S} (hj : κ.IsAperiodicState j) :
    Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 (κ.hitProb i j / κ.meanReturnTime j)) := by
  exact Kallenberg.Internal.Markov.tendsto_pow_apply_singleton i hj

end Countable

/-! ### 11.23 -/

section Coupling

variable {S T : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T] {κ : Kernel S S} [IsMarkovKernel κ]
  {η : Kernel T T} [IsMarkovKernel η]

/-- [kallenberg2021], Lemma 11.23 (i): let `X` and `Y` be independent chains in `S` and `T`, with
transition matrices `p` and `q`. Then `(X, Y)` is a chain in `S × T`, for its induced filtration,
with the transition matrix `p_{ii'} q_{jj'}`. The initial distributions are arbitrary. -/
theorem hasTransitionKernels_prodMk {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} {Y : ℕ → Ω → T} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n))
    (hXκ : HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ κ ^ (t - s)) P)
    (hYη : HasTransitionKernels Y (Filtration.induced Y hY) (fun s t ↦ η ^ (t - s)) P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P) :
    HasTransitionKernels (fun n ω ↦ (X n ω, Y n ω))
        (Filtration.induced (fun n ω ↦ (X n ω, Y n ω)) fun n ↦ (hX n).prodMk (hY n))
        (fun s t ↦ (κ ∥ₖ η) ^ (t - s)) P ∧
      ∀ i j i' j', (κ ∥ₖ η) (i, j) {(i', j')} = κ i {i'} * η j {j'} := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_prodMk hX hY hXκ hYη hXY

/-- [kallenberg2021], Lemma 11.23 (ii): if the chains with transition matrices `p` and `q` are
irreducible and aperiodic, then so is the chain in `S × T` with transition matrix `p_{ii'} q_{jj'}`.
-/
theorem isIrreducibleChain_parallelComp (hκ : κ.IsIrreducibleChain)
    (hκa : ∀ i, κ.IsAperiodicState i) (hη : η.IsIrreducibleChain) (hηa : ∀ j, η.IsAperiodicState j) :
    (κ ∥ₖ η).IsIrreducibleChain ∧ ∀ p, (κ ∥ₖ η).IsAperiodicState p := by
  exact Kallenberg.Internal.Markov.isIrreducibleChain_parallelComp hκ hκa hη hηa

/-- [kallenberg2021], Lemma 11.23 (iii): if moreover the two chains have invariant distributions `μ`
and `ν`, then all states of the chain in `S × T` are recurrent. -/
theorem isRecurrentState_parallelComp (hκ : κ.IsIrreducibleChain)
    (hκa : ∀ i, κ.IsAperiodicState i) (hη : η.IsIrreducibleChain) (hηa : ∀ j, η.IsAperiodicState j)
    {μ : Measure S} {ν : Measure T} (hμ : κ.IsInvariantDistribution μ)
    (hν : η.IsInvariantDistribution ν) (p : S × T) : (κ ∥ₖ η).IsRecurrentState p := by
  exact Kallenberg.Internal.Markov.isRecurrentState_parallelComp hκ hκa hη hηa hμ hν p

end Coupling

end Kallenberg

