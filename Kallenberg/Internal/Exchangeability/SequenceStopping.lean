/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Process.Stopping

/-! # Optional times with values in the integers, sequences shifted at a random time

* `isStoppingTime_of_measurableSet_nat`: a time with values in `ℕ` is optional if its level sets are
  measurable at their level.
* `isStoppingTime_ite_const`: the time equal to `n` on an event of `𝓕 n`, and to `j ≥ n` outside, is
  optional.
* `measurable_of_isStoppingTime_nat`: an optional time with values in `ℕ` is measurable.
* `measurable_shift_of_measurable`: a sequence shifted at a measurable random time is measurable. -/

@[expose] public section

open MeasureTheory

namespace Kallenberg.Internal.Exchangeability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℕ m}

/-- A time with values in `ℕ` is optional if its level sets are measurable at their level. -/
theorem isStoppingTime_of_measurableSet_nat {τ : Ω → ℕ} (h : ∀ i, MeasurableSet[𝓕 i] {ω | τ ω = i}) :
    IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ) := by
  refine isStoppingTime_of_measurableSet_eq fun i ↦ ?_
  have : {ω | (τ ω : WithTop ℕ) = ((i : ℕ) : WithTop ℕ)} = {ω | τ ω = i} := Set.ext fun ω ↦ Nat.cast_inj
  exact this.symm ▸ h i

open Classical in
/-- The time equal to `n` on an event `A` of `𝓕 n` and to `j` outside `A`, where `n ≤ j`, is
optional. -/
theorem isStoppingTime_ite_const {n j : ℕ} (hnj : n ≤ j) {A : Set Ω} (hA : MeasurableSet[𝓕 n] A) :
    IsStoppingTime 𝓕 fun ω ↦ ((if ω ∈ A then n else j : ℕ) : WithTop ℕ) := by
  refine isStoppingTime_of_measurableSet_nat fun i ↦ ?_
  have hset : {ω | (if ω ∈ A then n else j) = i} = {ω | ω ∈ A ∧ n = i} ∪ {ω | ω ∉ A ∧ j = i} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · by_cases h : n = i
    · subst h
      simpa using hA
    · simp [h]
  · by_cases h : j = i
    · subst h
      simp only [and_true]
      exact (𝓕.mono hnj A hA).compl
    · simp [h]

/-- An optional time with values in `ℕ` is measurable. -/
theorem measurable_of_isStoppingTime_nat {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ)) : Measurable τ :=
  (WithTop.measurable_untopD 0).comp hτ.measurable'

/-- A sequence shifted at a measurable random time is a measurable random sequence. -/
theorem measurable_shift_of_measurable [MeasurableSpace S] {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) {τ : Ω → ℕ}
    (hτ : Measurable τ) : Measurable fun ω i ↦ ξ (i + τ ω) ω := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have h : Measurable fun p : Ω × ℕ ↦ ξ (i + p.2) p.1 := measurable_from_prod_countable_left fun n ↦ hξ (i + n)
  exact h.comp (measurable_id.prodMk hτ)

end Kallenberg.Internal.Exchangeability
