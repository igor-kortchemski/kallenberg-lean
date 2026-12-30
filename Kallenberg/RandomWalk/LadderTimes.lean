/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Internal.RandomWalk.LadderTimes
public import Kallenberg.Internal.RandomWalk.SimpleWalk

/-! # Ladder times and duality

[kallenberg2021], 12.13.

The last results treat the simple, symmetric random walk: visits before the first return, and null
recurrence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `ladderTime`: the time `T (n + 1)` is the integer `k` iff `T n` is an integer `j < k`,
the relation holds between `x j` and `x k`, and it fails between `x j` and every term strictly
between them. So the finite ladder times are strictly increasing, and `T n = ⊤` implies
`T (n + 1) = ⊤`. -/
theorem ladderTime_succ_eq_coe_iff {S : Type*} (r : S → S → Prop) (x : ℕ → S) (n k : ℕ) :
    ladderTime r x (n + 1) = k ↔ ∃ j : ℕ, ladderTime r x n = j ∧ j < k ∧ r (x j) (x k) ∧
      ∀ i, j < i → i < k → ¬ r (x j) (x i) := by
  exact Kallenberg.Internal.RandomWalk.ladderTime_succ_eq_coe_iff r x n k

/-- Check of `ladderTime`: the finite strict ascending ladder times are the indices of the terms
larger than all terms before them, and the finite weak ones are the indices of the terms at least as
large as all terms before them. The index `0` is the ladder time of order `0`. -/
theorem exists_ladderTime_eq_iff (x : ℕ → ℝ) (k : ℕ) :
    ((∃ n, ladderTime (· < ·) x n = k) ↔ ∀ j < k, x j < x k) ∧
      ((∃ n, ladderTime (· ≤ ·) x n = k) ↔ ∀ j < k, x j ≤ x k) := by
  exact Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_iff x k

/-- Check of the descending ladder times: they are the ascending ladder times of `-X`. -/
theorem descTime_eq_ascTime_neg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strictDescTime X n ω = strictAscTime (fun k ω ↦ -X k ω) n ω ∧
      weakDescTime X n ω = weakAscTime (fun k ω ↦ -X k ω) n ω := by
  exact Kallenberg.Internal.RandomWalk.descTime_eq_ascTime_neg X n ω

/-- Check of `ladderOccupation` and `occupationBefore`: the mass of `B` is the number of indices
whose term is in `B`, finite or infinite. -/
theorem occupation_apply {S : Type*} [MeasurableSpace S] (r : S → S → Prop) (x : ℕ → S) (T : ℕ∞) {B : Set S}
    (hB : MeasurableSet B) :
    ladderOccupation r x B =
        ({n : ℕ | ladderTime r x n < ⊤ ∧ x (ladderTime r x n).toNat ∈ B}.encard : ℝ≥0∞) ∧
      occupationBefore x T B = ({n : ℕ | (n : ℕ∞) < T ∧ x n ∈ B}.encard : ℝ≥0∞) := by
  exact Kallenberg.Internal.RandomWalk.occupation_apply r x T hB

end Checks

/-! ### Ladder times -/

section LadderTimes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], before Lemma 12.13: the ladder times of an adapted process are optional, for
any measurable relation. -/
theorem isStoppingTime_ladderTime {S : Type*} [MeasurableSpace S] {Y : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    (hY : Adapted 𝓕 Y) {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ ladderTime r (fun k ↦ Y k ω) n := by
  exact Kallenberg.Internal.RandomWalk.isStoppingTime_ladderTime hY hr n

/-- [kallenberg2021], before Lemma 12.13: the four sequences of ladder times of an adapted real
process are optional. -/
theorem isStoppingTime_ladderTimes {𝓕 : Filtration ℕ m} (hX : Adapted 𝓕 X) (n : ℕ) :
    IsStoppingTime 𝓕 (strictAscTime X n) ∧ IsStoppingTime 𝓕 (weakAscTime X n) ∧
      IsStoppingTime 𝓕 (strictDescTime X n) ∧ IsStoppingTime 𝓕 (weakDescTime X n) := by
  exact Kallenberg.Internal.RandomWalk.isStoppingTime_ladderTimes hX n

/-- [kallenberg2021], before Lemma 12.13: the pairs (ladder time, ladder height) form a random walk
that may terminate. Let `T n` be the ladder times of an `𝓕`-random walk for a measurable relation
invariant under translations, such as `<`, `≤`, `>`, `≥`. On the event `T n < ⊤`, the pair of
`T (n + 1) - T n` and `X (T (n + 1)) - X (T n)` is independent of the σ-field at time `T n`, and it
has the law of the first pair `(T 1, X (T 1))`. This law has total mass `P(T 1 < ⊤)`, which can be
less than `1`. All pairs are looked at only where the times are finite. -/
theorem measure_inter_ladder_step_mem {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b) (n : ℕ)
    {T : ℕ → Ω → ℕ∞} (hT : ∀ n ω, T n ω = ladderTime r (fun k ↦ X k ω) n)
    (hTn : IsStoppingTime 𝓕 (T n)) {G : Set Ω} (hG : MeasurableSet[hTn.ambientSpace] G)
    {A : Set (ℕ × ℝ)} (hA : MeasurableSet A) :
    P (G ∩ {ω | T (n + 1) ω < ⊤ ∧
        ((T (n + 1) ω).toNat - (T n ω).toNat, X (T (n + 1) ω).toNat ω - X (T n ω).toNat ω) ∈ A}) =
      P (G ∩ {ω | T n ω < ⊤}) * P {ω | T 1 ω < ⊤ ∧ ((T 1 ω).toNat, X (T 1 ω).toNat ω) ∈ A} := by
  exact Kallenberg.Internal.RandomWalk.measure_inter_ladder_step_mem hX hr hr_add n hT hTn hG hA

end LadderTimes

/-! ### 12.13: duality -/

section Duality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Lemma 12.13 (duality): let `η`, `η'` be the occupation measures of the strict
and of the weak ascending ladder heights of a real random walk, and `ζ`, `ζ'` those of the walk
before its first strict and before its first weak descending ladder time. Then `E η = E ζ'` and
`E η' = E ζ`, as measures on `ℝ`: the two sides agree on every Borel set `B`, and both may be
infinite. All four sequences include the index `0`. -/
theorem lintegral_ladderOccupation_eq (hX : IsRandomWalk X P) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, ladderOccupation (· < ·) (fun k ↦ X k ω) B ∂P =
        ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (weakDescTime X 1 ω) B ∂P ∧
      ∫⁻ ω, ladderOccupation (· ≤ ·) (fun k ↦ X k ω) B ∂P =
        ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (strictDescTime X 1 ω) B ∂P := by
  exact Kallenberg.Internal.RandomWalk.lintegral_ladderOccupation_eq hX hB

/-- [kallenberg2021], formula (8), with its analogue for the second identity of Lemma 12.13: for
each time `n`, the probability that `n` is an ascending ladder time with `X n ∈ B` is the
probability that `n` comes before the first descending ladder time, with `X n ∈ B`. One of the two
kinds of ladder times is strict and the other is weak. The sum over `n ≥ 0` is Lemma 12.13. The sum
over `n ≥ 1` is the version of the lemma without the index `0` in any of the four sequences. -/
theorem tsum_measure_ladderTime_eq (hX : IsRandomWalk X P) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∑' k, P {ω | strictAscTime X k ω = n ∧ X n ω ∈ B} = P {ω | n < weakDescTime X 1 ω ∧ X n ω ∈ B} ∧
      ∑' k, P {ω | weakAscTime X k ω = n ∧ X n ω ∈ B} =
        P {ω | n < strictDescTime X 1 ω ∧ X n ω ∈ B} := by
  exact Kallenberg.Internal.RandomWalk.tsum_measure_ladderTime_eq hX n hB

/-- [kallenberg2021], after Lemma 12.13: for a simple, symmetric random walk and an integer `k ≠ 0`,
the expected number of visits to `k` before the first return to `0` is `1`. The first return is at a
time `n ≥ 1`. -/
theorem lintegral_occupationBefore_return_eq_one (hX : IsSimpleSymmetricWalk X P) {k : ℤ} (hk : k ≠ 0) :
    ∫⁻ ω, occupationBefore (fun n ↦ X n ω) (hitTime 0 fun n ↦ X n ω) {(k : ℝ)} ∂P = 1 := by
  exact Kallenberg.Internal.RandomWalk.lintegral_occupationBefore_return_eq_one hX hk

/-- [kallenberg2021], after Lemma 12.13: a simple, symmetric random walk almost surely returns to
`0`, and the mean of the time of its first return is infinite. -/
theorem ae_hitTime_lt_top_and_lintegral_eq_top (hX : IsSimpleSymmetricWalk X P) :
    (∀ᵐ ω ∂P, hitTime 0 (fun n ↦ X n ω) < ⊤) ∧
      ∫⁻ ω, (hitTime 0 (fun n ↦ X n ω) : ℝ≥0∞) ∂P = ∞ := by
  exact Kallenberg.Internal.RandomWalk.ae_hitTime_lt_top_and_lintegral_eq_top hX

/-- [kallenberg2021], after Lemma 12.13: as a Markov chain on `ℤ`, a simple, symmetric random walk
is null-recurrent. Its transition kernel `κ` sends `i` to the law of `i + Y 1`. Every state is
recurrent, in the sense of Chapter 11, and has an infinite mean recurrence time. -/
theorem isRecurrentState_and_meanReturnTime_eq_top {Y : ℕ → Ω → ℤ}
    (hY : IsSimpleSymmetricWalk (fun n ω ↦ (Y n ω : ℝ)) P) (κ : Kernel ℤ ℤ) [IsMarkovKernel κ]
    (hκ : ∀ i, κ i = P.map fun ω ↦ i + Y 1 ω) (i : ℤ) :
    κ.IsRecurrentState i ∧ κ.meanReturnTime i = ∞ := by
  exact Kallenberg.Internal.RandomWalk.isRecurrentState_and_meanReturnTime_eq_top hY κ hκ i

end Duality

end Kallenberg

