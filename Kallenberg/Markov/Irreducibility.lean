/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.Markov.Excursions

/-! # Periods, excursions and irreducible chains

[kallenberg2021], 11.18 to 11.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u

/-! ### Definitions: path laws, recurrence, period, irreducibility, invariant distributions -/

namespace ProbabilityTheory.Kernel

section Chain

variable {S : Type*} [MeasurableSpace S]

variable (κ : Kernel S S) [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
/-- The period is the natural number `d` iff `x` can be revisited and the common divisors of the
return times are the divisors of `d`. Then `d ≥ 1`. It is `∞` iff `x` cannot be revisited. -/
theorem period_eq_iff (x : S) :
    (∀ d : ℕ, κ.period x = d ↔ (∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x}) ∧
      ∀ m : ℕ, m ∣ d ↔ ∀ n, 1 ≤ n → 0 < (κ ^ n) x {x} → m ∣ n) ∧
    (κ.period x = ⊤ ↔ ∀ n, 1 ≤ n → (κ ^ n) x {x} = 0) ∧ 1 ≤ κ.period x := by
  exact Kallenberg.Internal.Markov.period_eq_iff κ x

/-- On a countable space, the chain is irreducible iff its kernel is irreducible in Mathlib's sense
for the counting measure. -/
theorem isIrreducibleChain_iff_isIrreducible_count [Countable S] [MeasurableSingletonClass S] :
    κ.IsIrreducibleChain ↔ Kernel.IsIrreducible Measure.count κ := by
  exact Kallenberg.Internal.Markov.isIrreducibleChain_iff_isIrreducible_count κ

/-- The excursion law is a probability measure. Its paths start from `x`, and they stay at `x` after
their return. -/
theorem isProbabilityMeasure_excursionLaw {x : S} (hx : MeasurableSet {x}) :
    IsProbabilityMeasure (κ.excursionLaw x) ∧
      ∀ᵐ w ∂κ.excursionLaw x, w 0 = x ∧ firstExcursion x w = w := by
  exact Kallenberg.Internal.Markov.isProbabilityMeasure_excursionLaw κ hx

end Chain

end ProbabilityTheory.Kernel

namespace Kallenberg

/-! ### 11.16 to 11.18 -/

section States

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]

/-- [kallenberg2021], Lemma 11.18: if the state `x` has a finite period `d`, then `p^{nd}_{xx} > 0`
for all but finitely many `n`. A state that cannot be revisited has period `∞` and is excluded. -/
theorem eventually_pow_mul_period_pos {x : S} (hx : MeasurableSet {x}) {d : ℕ}
    (hd : κ.period x = d) : ∀ᶠ n in atTop, 0 < (κ ^ (n * d)) x {x} := by
  exact Kallenberg.Internal.Markov.eventually_pow_mul_period_pos hx hd

end States

/-! ### 11.19 -/

/-- [kallenberg2021], Lemma 11.19: let `X` be a time-homogeneous Markov process on `ℕ` in a Borel
space, with one-step kernel `κ`, and fix a state `x`. On an extension of the probability space there
are independent random paths `Y 0, Y 1, …` in `S`, with the excursion law `ν_x` for all but `Y 0`,
such that almost surely `X` is given by (16) and (17): with
`τ_n = ∑_{k < n} inf {t > 0 ; Y k t = x}`, one has `X t = Y n (t - τ_n)` for `τ_n ≤ t < τ_{n+1}`.
Moreover `Y 0` can be taken to be `X` stopped at its first visit to `x` after time `0`. -/
theorem exists_indep_excursions {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] {κ : Kernel S S}
    [IsMarkovKernel κ] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P) (x : S) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℕ → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧ (∀ n, 1 ≤ n → P'.map (Y n) = κ.excursionLaw x) ∧
        (∀ᵐ ω ∂P', ∀ n s t : ℕ, excursionStart x (fun k ↦ Y k ω) n = s → s ≤ t →
          (t : ℕ∞) < excursionStart x (fun k ↦ Y k ω) (n + 1) → X t (π ω) = Y n ω (t - s)) ∧
        ∀ᵐ ω ∂P', Y 0 ω = firstExcursion x fun t ↦ X t (π ω) := by
  exact Kallenberg.Internal.Markov.exists_indep_excursions hX x

/-! ### 11.20 to 11.22, 11.24 to 11.26 -/

section Countable

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

/-- [kallenberg2021], Proposition 11.20 (i): for an irreducible chain, either all states are
recurrent or all are transient. -/
theorem forall_isRecurrentState_or_forall_isTransientState (hκ : κ.IsIrreducibleChain) :
    (∀ i, κ.IsRecurrentState i) ∨ ∀ i, κ.IsTransientState i := by
  exact Kallenberg.Internal.Markov.forall_isRecurrentState_or_forall_isTransientState hκ

/-- [kallenberg2021], Proposition 11.20 (ii): for an irreducible chain, all states have the same
period, which is finite. -/
theorem period_eq_period (hκ : κ.IsIrreducibleChain) :
    (∀ i j, κ.period i = κ.period j) ∧ ∀ i, κ.period i ≠ ⊤ := by
  exact Kallenberg.Internal.Markov.period_eq_period hκ

/-- [kallenberg2021], Proposition 11.20 (iii): for an irreducible chain, an invariant measure `ν`
satisfies `ν {i} > 0` for every `i`. Here `ν` is any nonzero measure; the book's case is an
invariant distribution. -/
theorem invariant_singleton_pos (hκ : κ.IsIrreducibleChain) {ν : Measure S} [NeZero ν]
    (hν : κ.Invariant ν) (i : S) : 0 < ν {i} := by
  exact Kallenberg.Internal.Markov.invariant_singleton_pos hκ hν i

/-- [kallenberg2021], Lemma 11.21 (i): if `i` is recurrent and `S_i = {j ; r_{ij} > 0}`, then
`r_{jk} = 1` for all `j`, `k` in `S_i`. -/
theorem hitProb_eq_one_of_isRecurrentState {i : S} (hi : κ.IsRecurrentState i) {j k : S}
    (hj : 0 < κ.hitProb i j) (hk : 0 < κ.hitProb i k) : κ.hitProb j k = 1 := by
  exact Kallenberg.Internal.Markov.hitProb_eq_one_of_isRecurrentState hi hj hk

/-- [kallenberg2021], Lemma 11.21 (ii): if `i` is recurrent, then all states of
`S_i = {j ; r_{ij} > 0}` are recurrent. -/
theorem isRecurrentState_of_hitProb_pos {i : S} (hi : κ.IsRecurrentState i) {j : S}
    (hj : 0 < κ.hitProb i j) : κ.IsRecurrentState j := by
  exact Kallenberg.Internal.Markov.isRecurrentState_of_hitProb_pos hi hj

end Countable

end Kallenberg

