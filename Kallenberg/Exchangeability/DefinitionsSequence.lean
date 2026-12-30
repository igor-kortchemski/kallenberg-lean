/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Kallenberg.Markov.Definitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Exchangeability.Definitions

/-! # Symmetries relative to a filtration

[kallenberg2021], 27.2, 27.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

/-! ### Definitions -/

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace S]

section Given

variable {ι : Type*}

/-- [kallenberg2021], before Corollary 27.6: the family `X` is conditionally exchangeable given `𝓖`:
it is exchangeable on every event of `𝓖`. No regular conditional law is needed, so `S` is any
measurable space. For the conditional probabilities, see `isExchangeableGiven_iff_condExp`. Meant
for `𝓖` contained in the ambient σ-field. -/
def IsExchangeableGiven (𝓖 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (X : ι → Ω → S) (P : Measure Ω) : Prop :=
  ∀ A, MeasurableSet[𝓖] A → IsExchangeable X (P.restrict A)

/-- [kallenberg2021], before Corollary 27.6: the family `X` is conditionally contractable given `𝓖`:
it is contractable on every event of `𝓖`. -/
def IsContractableGiven [Preorder ι] (𝓖 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (X : ι → Ω → S) (P : Measure Ω) : Prop :=
  ∀ A, MeasurableSet[𝓖] A → IsContractable X (P.restrict A)

end Given

section Filtration

variable {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 27.6: the infinite sequence `ξ` is `𝓕`-exchangeable: it is
adapted, and for every `n ≥ 0` the shifted sequence `θ_n ξ` is conditionally exchangeable given
`𝓕 n`. -/
structure IsFiltrationExchangeable (𝓕 : Filtration ℕ m) (ξ : ℕ → Ω → S) (P : Measure Ω) : Prop where
  measurable : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)
  isExchangeableGiven : ∀ n, IsExchangeableGiven (𝓕 n) (fun i ↦ ξ (i + n)) P

/-- [kallenberg2021], before Corollary 27.6: the infinite sequence `ξ` is `𝓕`-contractable: it is
adapted, and for every `n ≥ 0` the shifted sequence `θ_n ξ` is conditionally contractable given
`𝓕 n`. -/
structure IsFiltrationContractable (𝓕 : Filtration ℕ m) (ξ : ℕ → Ω → S) (P : Measure Ω) : Prop where
  measurable : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)
  isContractableGiven : ∀ n, IsContractableGiven (𝓕 n) (fun i ↦ ξ (i + n)) P

/-- [kallenberg2021], before Corollary 27.6: the finite sequence `ξ_1, …, ξ_N` is `𝓕`-exchangeable:
it is adapted, and for every `n ≥ 0` the remaining terms `ξ_{n+1}, …, ξ_N` are conditionally
exchangeable given `𝓕 n`. -/
structure IsFiltrationExchangeableFin (𝓕 : Filtration ℕ m) {N : ℕ} (ξ : Fin N → Ω → S) (P : Measure Ω) : Prop where
  measurable : ∀ k : Fin N, Measurable[𝓕 (k + 1)] (ξ k)
  isExchangeableGiven : ∀ n : ℕ, IsExchangeableGiven (𝓕 n) (fun i : {i : Fin N // n ≤ (i : ℕ)} ↦ ξ i) P

/-- [kallenberg2021], before Corollary 27.6: the infinite sequence `ξ` is strongly stationary, or
`𝓕`-stationary: it is adapted, and `θ_τ ξ` has the law of `ξ` for every finite optional time `τ`.
For times that are finite almost surely, see `identDistrib_shift_of_isStronglyStationary`. -/
structure IsStronglyStationary (𝓕 : Filtration ℕ m) (ξ : ℕ → Ω → S) (P : Measure Ω) : Prop where
  measurable : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)
  identDistrib : ∀ τ : Ω → ℕ, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℕ)) →
    IdentDistrib (fun ω i ↦ ξ (i + τ ω) ω) (fun ω i ↦ ξ i ω) P P

/-- [kallenberg2021], footnote to Corollary 27.6: the shift of a finite sequence,
`(x_{k+1}, …, x_N, x_k, …, x_1)`: the first `k` terms are put at the end, in the opposite order. For
`k ≥ N` it is the reversed sequence. -/
def foldedShift {N : ℕ} (k : ℕ) (x : Fin N → S) (i : Fin N) : S :=
  if h : k + i < N then x ⟨k + i, h⟩ else x i.rev

/-- [kallenberg2021], footnote to Corollary 27.6: a finite sequence is strongly stationary if it is
adapted and its shift at every optional time, in the sense of `foldedShift`, has the law of the
sequence. -/
structure IsStronglyStationaryFin (𝓕 : Filtration ℕ m) {N : ℕ} (ξ : Fin N → Ω → S) (P : Measure Ω) : Prop where
  measurable : ∀ k : Fin N, Measurable[𝓕 (k + 1)] (ξ k)
  identDistrib : ∀ τ : Ω → ℕ, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℕ)) →
    IdentDistrib (fun ω ↦ foldedShift (τ ω) fun i ↦ ξ i ω) (fun ω i ↦ ξ i ω) P P

/-- [kallenberg2021], formula (4) of Chapter 27: `π` is a prediction sequence of `ξ`: `π n` is an
`𝓕 n`-measurable version of the conditional law of the whole future `θ_n ξ` given `𝓕 n`. It is a
random measure on the space of sequences, almost surely a probability measure. -/
structure IsPredictionSequence (𝓕 : Filtration ℕ m) (ξ : ℕ → Ω → S) (π : ℕ → Ω → Measure (ℕ → S)) (P : Measure Ω) : Prop where
  measurable : ∀ n, Measurable[𝓕 n] (π n)
  hasConditionalLaw : ∀ n, HasConditionalLaw (𝓕 n) (fun ω i ↦ ξ (i + n) ω) (π n) P

/-- [kallenberg2021], before Theorem 27.2: the invariant σ-field `𝓘_ξ` of a sequence, generated by
the events `{ξ ∈ B}` for the measurable sets `B` of sequences with `θ⁻¹ B = B`, where `θ` is the
shift. -/
@[instance_reducible]
def shiftInvariantField (ξ : ℕ → Ω → S) : MeasurableSpace Ω :=
  (MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)).comap fun ω k ↦ ξ k ω

end Filtration

end ProbabilityTheory
