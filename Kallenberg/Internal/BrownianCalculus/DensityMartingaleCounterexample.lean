/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.LocalMartingaleCounterexample
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: the converse for local martingales can fail

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Counterexample

/-- The discrete σ-field on the state space of the counterexample: every subset is measurable. -/
local instance denCexMeasurableSpace : MeasurableSpace CounterexampleSpace := ⊤

local instance denCexProbabilityQ : IsProbabilityMeasure counterexampleQ := ⟨counterexampleQ_univ⟩

local instance denCexProbabilityP : IsProbabilityMeasure counterexampleP := ⟨counterexampleP_univ⟩

private def counterexampleTailSet (j : ℕ) : Set CounterexampleSpace :=
  {ω | ∃ k b, ω = some (k, b) ∧ j ≤ k}

private lemma tsum_nat_tail {f : ℕ → ℝ≥0∞} (j : ℕ) :
    (∑' k : ℕ, if j ≤ k then f k else 0) = ∑' n : ℕ, f (j + n) := by
  have hind : (fun k : ℕ => if j ≤ k then f k else 0)
      = Set.indicator {k : ℕ | j ≤ k} f := by
    funext k
    by_cases hk : j ≤ k
    · rw [ite_eq_left hk]
      simp [Set.indicator, hk]
    · rw [ite_eq_right hk]
      simp [Set.indicator, hk]
  rw [hind, ← tsum_subtype]
  let s : Set ℕ := {k : ℕ | j ≤ k}
  let e : ℕ ≃ s := {
    toFun := fun n => ⟨j + n, by simp [s]⟩
    invFun := fun k => k.1 - j
    left_inv := by intro n; dsimp; omega
    right_inv := by rintro ⟨k, hk⟩; apply Subtype.ext; dsimp [s] at hk ⊢; omega
  }
  simpa [e, s] using (e.tsum_eq (fun x : s => f x.1)).symm

private lemma real_q_tail_summable (j : ℕ) :
    Summable fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 2)) := by
  have h : (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 2)))
      = fun n => ((1 / 2 : ℝ) ^ j) * (2 * ((1 / 2 : ℝ) ^ (n + 2))) := by
    funext n
    rw [show j + n + 2 = j + (n + 2) by omega, pow_add]
    ring
  rw [h]
  exact real_q_summable.mul_left _

private lemma real_p_tail_summable (j : ℕ) :
    Summable fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 3)) := by
  have h : (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 3)))
      = fun n => ((1 / 2 : ℝ) ^ (j + 1)) * (2 * ((1 / 2 : ℝ) ^ (n + 2))) := by
    funext n
    rw [show j + n + 3 = (j + 1) + (n + 2) by omega, pow_add]
    ring
  rw [h]
  exact real_q_summable.mul_left _

private lemma real_q_tail_sum (j : ℕ) :
    ∑' n : ℕ, 2 * ((1 / 2 : ℝ) ^ (j + n + 2)) = (1 / 2 : ℝ) ^ j := by
  have h : (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 2)))
      = fun n => ((1 / 2 : ℝ) ^ j) * (2 * ((1 / 2 : ℝ) ^ (n + 2))) := by
    funext n
    rw [show j + n + 2 = j + (n + 2) by omega, pow_add]
    ring
  rw [h, tsum_mul_left, real_q_sum, mul_one]

private lemma real_p_tail_sum (j : ℕ) :
    ∑' n : ℕ, 2 * ((1 / 2 : ℝ) ^ (j + n + 3)) = (1 / 2 : ℝ) ^ (j + 1) := by
  have h : (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (j + n + 3)))
      = fun n => ((1 / 2 : ℝ) ^ (j + 1)) * (2 * ((1 / 2 : ℝ) ^ (n + 2))) := by
    funext n
    rw [show j + n + 3 = (j + 1) + (n + 2) by omega, pow_add]
    ring
  rw [h, tsum_mul_left, real_q_sum, mul_one]

private lemma counterexampleQ_tailSet_apply (j : ℕ) :
    counterexampleQ (counterexampleTailSet j) = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
  rw [counterexampleQ, Measure.sum_apply_of_countable]
  have h1 : ∀ ω : CounterexampleSpace, (counterexampleQWeight ω • Measure.dirac ω) (counterexampleTailSet j)
      = Set.indicator (counterexampleTailSet j) counterexampleQWeight ω := by
    intro ω
    by_cases hω : ω ∈ counterexampleTailSet j <;> simp [hω]
  simp_rw [h1]
  rw [tsum_option_ennreal]
  have hnone : Set.indicator (counterexampleTailSet j) counterexampleQWeight none = 0 := by
    rw [Set.indicator_of_notMem]
    rintro ⟨k, b, hEq, _⟩
    simp at hEq
  rw [hnone, zero_add]
  have hpair : (∑' p : ℕ × Bool, Set.indicator (counterexampleTailSet j) counterexampleQWeight (some p))
      = ∑' k : ℕ, ∑' b : Bool,
          (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) else 0) := by
    calc
      ∑' p : ℕ × Bool, Set.indicator (counterexampleTailSet j) counterexampleQWeight (some p)
          = ∑' k : ℕ, ∑' b : Bool,
              Set.indicator (counterexampleTailSet j) counterexampleQWeight (some (k, b)) := by
              simpa using (ENNReal.tsum_prod (f := fun k b =>
                Set.indicator (counterexampleTailSet j) counterexampleQWeight (some (k, b))))
      _ = ∑' k : ℕ, ∑' b : Bool,
          (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) else 0) := by
              apply tsum_congr
              intro k
              apply tsum_congr
              intro b
              by_cases hk : j ≤ k
              · have hmem : some (k, b) ∈ counterexampleTailSet j := ⟨k, b, rfl, hk⟩
                rw [Set.indicator_of_mem hmem, ite_eq_left hk]
                simp [counterexampleQWeight, counterexampleQReal]
              · have hnot : some (k, b) ∉ counterexampleTailSet j := by
                  intro h
                  rcases h with ⟨k', b', hEq, hle⟩
                  injection hEq with hpair
                  have hkk : k = k' := congrArg Prod.fst hpair
                  omega
                rw [Set.indicator_of_notMem hnot, ite_eq_right hk]
  rw [hpair]
  have hinner : ∀ k : ℕ, (∑' b : Bool,
        (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) else 0))
      = if j ≤ k then ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 2))) else 0 := by
    intro k
    rw [tsum_bool]
    by_cases hk : j ≤ k
    · simp only [hk, ite_true]
      rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))
            + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))
          = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 2))) by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring]
    · simp [hk]
  simp_rw [hinner]
  rw [tsum_nat_tail]
  calc
    ∑' n : ℕ, ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (j + n + 2)))
        = ENNReal.ofReal (∑' n : ℕ, 2 * ((1 / 2 : ℝ) ^ (j + n + 2))) := by
          exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (real_q_tail_summable j)).symm
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by rw [real_q_tail_sum]

private lemma counterexampleP_tailSet_apply (j : ℕ) :
    counterexampleP (counterexampleTailSet j) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
  rw [counterexampleP, Measure.sum_apply_of_countable]
  have h1 : ∀ ω : CounterexampleSpace, (counterexamplePWeight ω • Measure.dirac ω) (counterexampleTailSet j)
      = Set.indicator (counterexampleTailSet j) counterexamplePWeight ω := by
    intro ω
    by_cases hω : ω ∈ counterexampleTailSet j <;> simp [hω]
  simp_rw [h1]
  rw [tsum_option_ennreal]
  have hnone : Set.indicator (counterexampleTailSet j) counterexamplePWeight none = 0 := by
    rw [Set.indicator_of_notMem]
    rintro ⟨k, b, hEq, _⟩
    simp at hEq
  rw [hnone, zero_add]
  have hpair : (∑' p : ℕ × Bool, Set.indicator (counterexampleTailSet j) counterexamplePWeight (some p))
      = ∑' k : ℕ, ∑' b : Bool,
          (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) else 0) := by
    calc
      ∑' p : ℕ × Bool, Set.indicator (counterexampleTailSet j) counterexamplePWeight (some p)
          = ∑' k : ℕ, ∑' b : Bool,
              Set.indicator (counterexampleTailSet j) counterexamplePWeight (some (k, b)) := by
              simpa using (ENNReal.tsum_prod (f := fun k b =>
                Set.indicator (counterexampleTailSet j) counterexamplePWeight (some (k, b))))
      _ = ∑' k : ℕ, ∑' b : Bool,
          (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) else 0) := by
              apply tsum_congr
              intro k
              apply tsum_congr
              intro b
              by_cases hk : j ≤ k
              · have hmem : some (k, b) ∈ counterexampleTailSet j := ⟨k, b, rfl, hk⟩
                rw [Set.indicator_of_mem hmem, ite_eq_left hk]
                simp [counterexamplePWeight, counterexamplePReal]
              · have hnot : some (k, b) ∉ counterexampleTailSet j := by
                  intro h
                  rcases h with ⟨k', b', hEq, hle⟩
                  injection hEq with hpair
                  have hkk : k = k' := congrArg Prod.fst hpair
                  omega
                rw [Set.indicator_of_notMem hnot, ite_eq_right hk]
  rw [hpair]
  have hinner : ∀ k : ℕ, (∑' b : Bool,
        (if j ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) else 0))
      = if j ≤ k then ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 3))) else 0 := by
    intro k
    rw [tsum_bool]
    by_cases hk : j ≤ k
    · simp only [hk, ite_true]
      rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3))
            + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3))
          = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 3))) by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring]
    · simp [hk]
  simp_rw [hinner]
  rw [tsum_nat_tail]
  calc
    ∑' n : ℕ, ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (j + n + 3)))
        = ENNReal.ofReal (∑' n : ℕ, 2 * ((1 / 2 : ℝ) ^ (j + n + 3))) := by
          exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (real_p_tail_summable j)).symm
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by rw [real_p_tail_sum]

private lemma counterexampleUnrevealed_eq_none_union_tail {t : ℝ≥0} (ht : t < 1) :
    counterexampleUnrevealed t = {none} ∪ counterexampleTailSet (counterexampleCount t) := by
  rw [counterexampleUnrevealed_eq_of_lt_one ht]
  rfl

private lemma counterexampleQ_unrevealed_of_lt_one {t : ℝ≥0} (ht : t < 1) :
    counterexampleQ (counterexampleUnrevealed t) = ENNReal.ofReal ((1 / 2 : ℝ) ^ counterexampleCount t) := by
  let j := counterexampleCount t
  have hset : counterexampleUnrevealed t = {none} ∪ counterexampleTailSet j := counterexampleUnrevealed_eq_none_union_tail ht
  have hdisj : Disjoint ({none} : Set CounterexampleSpace) (counterexampleTailSet j) := by
    rw [Set.disjoint_left]
    intro ω hω htail
    rcases htail with ⟨k, b, hEq, _⟩
    simp [hEq] at hω
  rw [hset, measure_union hdisj (counterexample_measurableSet_all _), counterexampleQ_singleton_none, zero_add,
    counterexampleQ_tailSet_apply]

private lemma counterexampleQ_unrevealed_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    counterexampleQ (counterexampleUnrevealed t) = 0 := by
  rw [counterexampleUnrevealed_eq_of_one_le ht, counterexampleQ_singleton_none]

private lemma counterexampleP_unrevealed_of_lt_one {t : ℝ≥0} (ht : t < 1) :
    counterexampleP (counterexampleUnrevealed t) = ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ counterexampleCount t) / 2) := by
  let j := counterexampleCount t
  have hset : counterexampleUnrevealed t = {none} ∪ counterexampleTailSet j := counterexampleUnrevealed_eq_none_union_tail ht
  have hdisj : Disjoint ({none} : Set CounterexampleSpace) (counterexampleTailSet j) := by
    rw [Set.disjoint_left]
    intro ω hω htail
    rcases htail with ⟨k, b, hEq, _⟩
    simp [hEq] at hω
  rw [hset, measure_union hdisj (counterexample_measurableSet_all _), counterexampleP_singleton_none,
    counterexampleP_tailSet_apply]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)]
  congr 1
  rw [pow_succ]
  ring

private lemma counterexampleP_unrevealed_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    counterexampleP (counterexampleUnrevealed t) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [counterexampleUnrevealed_eq_of_one_le ht, counterexampleP_singleton_none]

private lemma counterexampleQ_unrevealed_eq_density_mul_counterexampleP (t : ℝ≥0) :
    counterexampleQ (counterexampleUnrevealed t) = ENNReal.ofReal (counterexampleDensityValue t) * counterexampleP (counterexampleUnrevealed t) := by
  by_cases ht : t < 1
  · rw [counterexampleQ_unrevealed_of_lt_one ht, counterexampleP_unrevealed_of_lt_one ht]
    unfold counterexampleDensityValue
    rw [ite_eq_left ht]
    have hden : 0 < 1 + (1 / 2 : ℝ) ^ counterexampleCount t := by positivity
    have hdnonneg : 0 ≤ counterexampleDensityAtCount (counterexampleCount t) := counterexampleDensityAtCount_nonneg _
    rw [← ENNReal.ofReal_mul hdnonneg]
    congr 1
    unfold counterexampleDensityAtCount
    field_simp [ne_of_gt hden]
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    rw [counterexampleQ_unrevealed_of_one_le ht1, counterexampleP_unrevealed_of_one_le ht1]
    unfold counterexampleDensityValue
    rw [ite_eq_right ht]
    simp

private lemma setLIntegral_counterexampleZ_eq_two_mul_of_subset_revealed {t : ℝ≥0}
    {B : Set CounterexampleSpace} (hB : B ⊆ counterexampleRevealed t) :
    ∫⁻ ω in B, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP = 2 * counterexampleP B := by
  have hcongr : ∀ ω ∈ B, ENNReal.ofReal (counterexampleZ t ω) = ENNReal.ofReal (2 : ℝ) := by
    intro ω hω
    have hz : counterexampleZ t ω = 2 := by
      rw [counterexampleZ, ite_eq_left (hB hω)]
    rw [hz]
  calc
    ∫⁻ ω in B, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
        = ∫⁻ ω in B, ENNReal.ofReal (2 : ℝ) ∂counterexampleP :=
          setLIntegral_congr_fun (counterexample_measurableSet_all B) hcongr
    _ = ENNReal.ofReal (2 : ℝ) * counterexampleP B := by rw [setLIntegral_const]
    _ = 2 * counterexampleP B := by norm_num

private lemma counterexampleZ_adapted : Adapted counterexampleFiltration counterexampleZ := by
  intro t
  exact measurable_counterexampleMeasurable_of_eq_on_unrevealed (c := counterexampleDensityValue t) (by
    intro ω hω
    have hnr : ω ∉ counterexampleRevealed t := by simpa [counterexampleRevealed] using hω
    rw [counterexampleZ, ite_eq_right hnr])

private lemma counterexampleZ_stronglyAdapted : StronglyAdapted counterexampleFiltration counterexampleZ := by
  intro t
  exact (counterexampleZ_adapted t).stronglyMeasurable

private lemma counterexampleZ_nonneg (t : ℝ≥0) (ω : CounterexampleSpace) : 0 ≤ counterexampleZ t ω := by
  by_cases h : ω ∈ counterexampleRevealed t
  · have hz : counterexampleZ t ω = 2 := by
      rw [counterexampleZ, ite_eq_left h]
    rw [hz]
    norm_num
  · have hz : counterexampleZ t ω = counterexampleDensityValue t := by
      rw [counterexampleZ, ite_eq_right h]
    rw [hz]
    exact counterexampleDensityValue_nonneg t

private lemma counterexample_isLocalDensity : IsLocalDensity counterexampleFiltration counterexampleP counterexampleQ counterexampleZ := by
  refine ⟨counterexampleZ_stronglyAdapted, fun t => ae_of_all counterexampleP (fun ω => counterexampleZ_nonneg t ω), ?_⟩
  intro t A hA
  change A ⊆ counterexampleRevealed t ∨ counterexampleUnrevealed t ⊆ A at hA
  rcases hA with hA | hA
  · exact (counterexampleQ_apply_eq_two_mul_counterexampleP hA).trans
      (setLIntegral_counterexampleZ_eq_two_mul_of_subset_revealed hA).symm
  · let B := A ∩ counterexampleRevealed t
    have hAeq : A = B ∪ counterexampleUnrevealed t := by
      ext ω
      constructor
      · intro hω
        by_cases hr : ω ∈ counterexampleRevealed t
        · exact Or.inl ⟨hω, hr⟩
        · exact Or.inr (by simpa [counterexampleRevealed] using hr)
      · rintro (⟨hω, _⟩ | hω)
        · exact hω
        · exact hA hω
    have hdisj : Disjoint B (counterexampleUnrevealed t) := by
      rw [Set.disjoint_left]
      intro ω hωB hωU
      exact hωB.2 hωU
    have hBsub : B ⊆ counterexampleRevealed t := Set.inter_subset_right
    have hQsplit : counterexampleQ A = counterexampleQ B + counterexampleQ (counterexampleUnrevealed t) := by
      rw [hAeq, measure_union hdisj (counterexample_measurableSet_all _)]
    have hIsplit : ∫⁻ ω in A, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
        = ∫⁻ ω in B, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
          + ∫⁻ ω in counterexampleUnrevealed t, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP := by
      rw [hAeq, Measure.restrict_union hdisj (counterexample_measurableSet_all _), lintegral_add_measure]
    have hIunrevealed : ∫⁻ ω in counterexampleUnrevealed t, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
        = ENNReal.ofReal (counterexampleDensityValue t) * counterexampleP (counterexampleUnrevealed t) := by
      have hcongr : ∀ ω ∈ counterexampleUnrevealed t, ENNReal.ofReal (counterexampleZ t ω)
          = ENNReal.ofReal (counterexampleDensityValue t) := by
        intro ω hω
        have hnr : ω ∉ counterexampleRevealed t := by simpa [counterexampleRevealed] using hω
        have hz : counterexampleZ t ω = counterexampleDensityValue t := by
          rw [counterexampleZ, ite_eq_right hnr]
        rw [hz]
      calc
        ∫⁻ ω in counterexampleUnrevealed t, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
            = ∫⁻ ω in counterexampleUnrevealed t, ENNReal.ofReal (counterexampleDensityValue t) ∂counterexampleP :=
              setLIntegral_congr_fun (counterexample_measurableSet_all _) hcongr
        _ = ENNReal.ofReal (counterexampleDensityValue t) * counterexampleP (counterexampleUnrevealed t) := by
              rw [setLIntegral_const]
    calc
      counterexampleQ A = counterexampleQ B + counterexampleQ (counterexampleUnrevealed t) := hQsplit
      _ = 2 * counterexampleP B + counterexampleQ (counterexampleUnrevealed t) := by
            rw [counterexampleQ_apply_eq_two_mul_counterexampleP hBsub]
      _ = 2 * counterexampleP B + ENNReal.ofReal (counterexampleDensityValue t) * counterexampleP (counterexampleUnrevealed t) := by
            rw [counterexampleQ_unrevealed_eq_density_mul_counterexampleP t]
      _ = ∫⁻ ω in B, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP
            + ∫⁻ ω in counterexampleUnrevealed t, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP := by
            rw [setLIntegral_counterexampleZ_eq_two_mul_of_subset_revealed hBsub, hIunrevealed]
      _ = ∫⁻ ω in A, ENNReal.ofReal (counterexampleZ t ω) ∂counterexampleP := hIsplit.symm

private def counterexampleBoolSwap : CounterexampleSpace → CounterexampleSpace
  | none => none
  | some (k, b) => some (k, !b)

private def counterexampleSwapEquiv : CounterexampleSpace ≃ CounterexampleSpace where
  toFun := counterexampleBoolSwap
  invFun := counterexampleBoolSwap
  left_inv := by
    intro ω
    cases ω with
    | none => rfl
    | some p =>
      rcases p with ⟨k, b⟩
      cases b <;> rfl
  right_inv := by
    intro ω
    cases ω with
    | none => rfl
    | some p =>
      rcases p with ⟨k, b⟩
      cases b <;> rfl

private noncomputable def counterexampleSwapMeas : CounterexampleSpace ≃ᵐ CounterexampleSpace where
  toEquiv := counterexampleSwapEquiv
  measurable_toFun := fun s _ => counterexample_measurableSet_all s
  measurable_invFun := fun s _ => counterexample_measurableSet_all s

private lemma counterexampleQWeight_swap (ω : CounterexampleSpace) :
    counterexampleQWeight (counterexampleSwapEquiv ω) = counterexampleQWeight ω := by
  cases ω with
  | none => rfl
  | some p =>
    rcases p with ⟨k, b⟩
    cases b <;> simp [counterexampleSwapEquiv, counterexampleBoolSwap, counterexampleQWeight, counterexampleQReal]

private lemma counterexampleQ_map_swap : counterexampleQ.map counterexampleSwapMeas = counterexampleQ := by
  rw [Measure.ext_iff_singleton]
  intro ω
  change (Measure.map (counterexampleSwapMeas.toEquiv : CounterexampleSpace → CounterexampleSpace) counterexampleQ) {ω} = counterexampleQ {ω}
  rw [Measure.map_apply counterexampleSwapMeas.measurable_toFun (counterexample_measurableSet_all _)]
  have hpre : (counterexampleSwapMeas.toEquiv : CounterexampleSpace → CounterexampleSpace) ⁻¹' {ω} = {counterexampleSwapEquiv.symm ω} := by
    ext x
    constructor
    · intro hx
      have hx' : counterexampleSwapEquiv x = ω := by simpa [counterexampleSwapMeas] using hx
      calc
        x = counterexampleSwapEquiv.symm (counterexampleSwapEquiv x) := (counterexampleSwapEquiv.symm_apply_apply x).symm
        _ = counterexampleSwapEquiv.symm ω := by rw [hx']
    · intro hx
      have hx' : x = counterexampleSwapEquiv.symm ω := Set.mem_singleton_iff.mp hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hx']
      exact counterexampleSwapEquiv.apply_symm_apply ω
  rw [hpre, counterexampleQ_singleton, counterexampleQ_singleton]
  have hsymm : counterexampleSwapEquiv.symm ω = counterexampleSwapEquiv ω := rfl
  rw [hsymm, counterexampleQWeight_swap]

private lemma mem_counterexampleUnrevealed_swap {s : ℝ≥0} {ω : CounterexampleSpace} :
    counterexampleSwapEquiv ω ∈ counterexampleUnrevealed s ↔ ω ∈ counterexampleUnrevealed s := by
  cases ω with
  | none => simp [counterexampleSwapEquiv, counterexampleBoolSwap, counterexampleUnrevealed]
  | some p =>
    rcases p with ⟨k, b⟩
    cases b <;> simp [counterexampleSwapEquiv, counterexampleBoolSwap, counterexampleUnrevealed]

private noncomputable def counterexampleStopping (n : ℕ) (ω : CounterexampleSpace) : WithTop ℝ≥0 := by
  classical
  exact if ω ∈ counterexampleUnrevealed (counterexampleTime n) then (counterexampleTime n : WithTop ℝ≥0) else ⊤

private lemma counterexampleStopping_swap (n : ℕ) (ω : CounterexampleSpace) :
    counterexampleStopping n (counterexampleSwapEquiv ω) = counterexampleStopping n ω := by
  unfold counterexampleStopping
  have hmem := mem_counterexampleUnrevealed_swap (s := counterexampleTime n) (ω := ω)
  by_cases h : counterexampleSwapEquiv ω ∈ counterexampleUnrevealed (counterexampleTime n)
  · have h' : ω ∈ counterexampleUnrevealed (counterexampleTime n) := (hmem).1 h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ω ∉ counterexampleUnrevealed (counterexampleTime n) := fun hh => h ((hmem).2 hh)
    rw [ite_eq_right h, ite_eq_right h']

private lemma counterexampleX_swap (t : ℝ≥0) (ω : CounterexampleSpace) :
    counterexampleX t (counterexampleSwapEquiv ω) = - counterexampleX t ω := by
  cases ω with
  | none => simp [counterexampleSwapEquiv, counterexampleBoolSwap, counterexampleX]
  | some p =>
    rcases p with ⟨k, b⟩
    have hfun : ∀ b' : Bool, counterexampleX t (some (k, b')) =
        if counterexampleTime k ≤ t then (if b' then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)) else 0 := by
      intro b'
      rfl
    cases b with
    | false =>
      simp only [counterexampleSwapEquiv, counterexampleBoolSwap, Equiv.coe_fn_mk, hfun, Bool.not_false]
      by_cases h : counterexampleTime k ≤ t <;> simp [h]
    | true =>
      simp only [counterexampleSwapEquiv, counterexampleBoolSwap, Equiv.coe_fn_mk, hfun, Bool.not_true]
      by_cases h : counterexampleTime k ≤ t <;> simp [h]

private lemma stoppedProcess_counterexampleX_swap (n : ℕ) (t : ℝ≥0) (ω : CounterexampleSpace) :
    stoppedProcess counterexampleX (counterexampleStopping n) t (counterexampleSwapEquiv ω) =
      - stoppedProcess counterexampleX (counterexampleStopping n) t ω := by
  simp only [stoppedProcess]
  have hmin : min (t : WithTop ℝ≥0) (counterexampleStopping n (counterexampleSwapEquiv ω)) =
      min (t : WithTop ℝ≥0) (counterexampleStopping n ω) := by
    rw [counterexampleStopping_swap]
  rw [hmin, counterexampleX_swap]

private lemma counterexampleStopping_some (n k : ℕ) (b : Bool) :
    counterexampleStopping n (some (k, b)) =
      if n < k then (counterexampleTime n : WithTop ℝ≥0) else ⊤ := by
  rw [counterexampleStopping]
  have hmem : some (k, b) ∈ counterexampleUnrevealed (counterexampleTime n) ↔ n < k := by
    simp only [counterexampleUnrevealed, Set.mem_ofPred_eq]
    exact counterexampleTime_strictMono.lt_iff_lt
  by_cases hnk : n < k
  · rw [ite_eq_left ((hmem).2 hnk), ite_eq_left hnk]
  · have hnot : some (k, b) ∉ counterexampleUnrevealed (counterexampleTime n) := fun hh => hnk ((hmem).1 hh)
    rw [ite_eq_right hnot, ite_eq_right hnk]

private lemma counterexampleStopping_isStoppingTime (n : ℕ) :
    IsStoppingTime counterexampleFiltration (counterexampleStopping n) := by
  intro i
  change MeasurableSet[counterexampleMeasurable i] {ω | counterexampleStopping n ω ≤ i}
  change {ω | counterexampleStopping n ω ≤ i} ⊆ counterexampleRevealed i ∨
      counterexampleUnrevealed i ⊆ {ω | counterexampleStopping n ω ≤ i}
  by_cases h : i < counterexampleTime n
  · left
    have hempty : {ω | counterexampleStopping n ω ≤ i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [counterexampleStopping]
      split_ifs with hmem
      · exact WithTop.coe_lt_coe.mpr h
      · exact WithTop.coe_lt_top i
    rw [hempty]
    exact Set.empty_subset _
  · right
    have hle : counterexampleTime n ≤ i := le_of_not_gt h
    intro ω hω
    have hmem : ω ∈ counterexampleUnrevealed (counterexampleTime n) := counterexampleUnrevealed_anti hle hω
    change counterexampleStopping n ω ≤ i
    rw [counterexampleStopping, ite_eq_left hmem]
    exact WithTop.coe_le_coe.mpr hle

private lemma counterexampleStopping_some_mono (k : ℕ) (b : Bool) :
    Monotone fun n => counterexampleStopping n (some (k, b)) := by
  intro m n hmn
  change counterexampleStopping m (some (k, b)) ≤ counterexampleStopping n (some (k, b))
  rw [counterexampleStopping_some m k b, counterexampleStopping_some n k b]
  by_cases hnk : n < k
  · have hmk : m < k := lt_of_le_of_lt hmn hnk
    rw [ite_eq_left hmk, ite_eq_left hnk]
    exact WithTop.coe_le_coe.mpr (counterexampleTime_mono hmn)
  · rw [ite_eq_right hnk]
    exact le_top

private lemma counterexampleQ_ae_iff_forall_some (p : CounterexampleSpace → Prop) :
    (∀ᵐ ω ∂counterexampleQ, p ω) ↔ ∀ k b, p (some (k, b)) := by
  rw [ae_iff]
  constructor
  · intro hbad k b
    by_contra hpb
    have hzero : counterexampleQ {ω | ¬ p ω} = 0 := hbad
    rw [counterexampleQ_apply] at hzero
    have hterm := (ENNReal.tsum_eq_zero.mp hzero) ⟨some (k, b), hpb⟩
    have hpos : 0 < counterexampleQWeight (some (k, b)) := by
      simp only [counterexampleQWeight, counterexampleQReal, ENNReal.ofReal_pos]
      positivity
    exact (ne_of_gt hpos) hterm
  · intro h
    have hsub : {ω | ¬ p ω} ⊆ {none} := by
      intro ω hω
      cases ω with
      | none => rfl
      | some p =>
        rcases p with ⟨k, b⟩
        exact absurd (h k b) hω
    exact measure_mono_null hsub counterexampleQ_singleton_none

private lemma counterexampleP_ae_iff_forall (p : CounterexampleSpace → Prop) :
    (∀ᵐ ω ∂counterexampleP, p ω) ↔ ∀ ω, p ω := by
  rw [ae_iff]
  constructor
  · intro hbad ω
    by_contra hp
    have hzero : counterexampleP {ω | ¬ p ω} = 0 := hbad
    rw [counterexampleP_apply] at hzero
    have hterm := (ENNReal.tsum_eq_zero.mp hzero) ⟨ω, hp⟩
    exact (ne_of_gt (counterexamplePWeight_pos ω)) hterm
  · intro h
    have hempty : {ω | ¬ p ω} = ∅ := by
      ext ω
      simp [h ω]
    rw [hempty, measure_empty]

private lemma counterexampleStopping_mono_ae :
    ∀ᵐ ω ∂counterexampleQ, Monotone fun n => counterexampleStopping n ω := by
  rw [counterexampleQ_ae_iff_forall_some]
  intro k b
  exact counterexampleStopping_some_mono k b

private lemma counterexampleStopping_tendsto_top_ae :
    ∀ᵐ ω ∂counterexampleQ, Tendsto (fun n => counterexampleStopping n ω) atTop (𝓝 ⊤) := by
  rw [counterexampleQ_ae_iff_forall_some]
  intro k b
  have hev : (fun _ : ℕ => (⊤ : WithTop ℝ≥0)) =ᶠ[atTop]
      fun n => counterexampleStopping n (some (k, b)) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [counterexampleStopping_some n k b, ite_eq_right (not_lt.mpr hn)]
  exact tendsto_const_nhds.congr' hev

private lemma stoppedProcess_counterexampleX_some (n : ℕ) (t : ℝ≥0) (k : ℕ) (b : Bool) :
    stoppedProcess counterexampleX (counterexampleStopping n) t (some (k, b)) =
      if k ≤ n then
        (if counterexampleTime k ≤ t then (if b then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)) else 0)
      else 0 := by
  simp only [stoppedProcess]
  by_cases hnk : n < k
  · have hnot : ¬ k ≤ n := not_le.mpr hnk
    rw [ite_eq_right hnot]
    rw [counterexampleStopping_some n k b, ite_eq_left hnk]
    have hle : (min (t : WithTop ℝ≥0) (counterexampleTime n : WithTop ℝ≥0)).untopA ≤ counterexampleTime n :=
      WithTop.untopA_le (min_le_right _ _)
    have hlt : (min (t : WithTop ℝ≥0) (counterexampleTime n : WithTop ℝ≥0)).untopA < counterexampleTime k :=
      lt_of_le_of_lt hle (counterexampleTime_strictMono hnk)
    simp only [counterexampleX]
    rw [ite_eq_right (not_le.mpr hlt)]
  · have hle : k ≤ n := le_of_not_gt hnk
    rw [ite_eq_left hle]
    rw [counterexampleStopping_some n k b, ite_eq_right hnk]
    have hmin : min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_left le_top
    rw [hmin, show (t : WithTop ℝ≥0).untopA = t from rfl]
    simp [counterexampleX]

private lemma stoppedProcess_counterexampleX_eq_zero_of_unrevealed (n : ℕ) (t : ℝ≥0) {ω : CounterexampleSpace}
    (hω : ω ∈ counterexampleUnrevealed t) : stoppedProcess counterexampleX (counterexampleStopping n) t ω = 0 := by
  cases ω with
  | none => simp [stoppedProcess, counterexampleX]
  | some p =>
    rcases p with ⟨k, b⟩
    rw [stoppedProcess_counterexampleX_some n t k b]
    have htk : ¬ counterexampleTime k ≤ t := not_le.mpr (by simpa [counterexampleUnrevealed] using hω)
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, ite_eq_right htk]
    · rw [ite_eq_right hkn]

private lemma counterexampleX_stopped_abs_le (n : ℕ) (t : ℝ≥0) (ω : CounterexampleSpace) :
    |stoppedProcess counterexampleX (counterexampleStopping n) t ω| ≤ (2 : ℝ) ^ n := by
  cases ω with
  | none => simp [stoppedProcess, counterexampleX]
  | some p =>
    rcases p with ⟨k, b⟩
    rw [stoppedProcess_counterexampleX_some n t k b]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn]
      by_cases htk : counterexampleTime k ≤ t
      · rw [ite_eq_left htk]
        split_ifs with hb
        · rw [abs_of_pos (by positivity)]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
        · rw [abs_neg, abs_of_pos (by positivity)]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
      · rw [ite_eq_right htk, abs_zero]
        exact pow_nonneg (by norm_num) n
    · rw [ite_eq_right hkn, abs_zero]
      exact pow_nonneg (by norm_num) n

private lemma stoppedProcess_counterexampleX_adapted (n : ℕ) :
    Adapted counterexampleFiltration (stoppedProcess counterexampleX (counterexampleStopping n)) := by
  intro t
  exact measurable_counterexampleMeasurable_of_eq_on_unrevealed (c := 0)
    (fun ω hω => stoppedProcess_counterexampleX_eq_zero_of_unrevealed n t hω)

private lemma stoppedProcess_counterexampleX_stronglyAdapted (n : ℕ) :
    StronglyAdapted counterexampleFiltration (stoppedProcess counterexampleX (counterexampleStopping n)) :=
  (stoppedProcess_counterexampleX_adapted n).stronglyAdapted

private lemma stoppedProcess_counterexampleX_integrable (n : ℕ) (t : ℝ≥0) :
    Integrable (stoppedProcess counterexampleX (counterexampleStopping n) t) counterexampleQ :=
  Integrable.of_bound (stoppedProcess_counterexampleX_stronglyAdapted n).stronglyMeasurable.aestronglyMeasurable
    ((2 : ℝ) ^ n) (ae_of_all counterexampleQ (fun ω => by
      simpa [Real.norm_eq_abs] using counterexampleX_stopped_abs_le n t ω))

private lemma setIntegral_stoppedProcess_counterexampleX_unrevealed (n : ℕ) (s t : ℝ≥0) :
    ∫ ω in counterexampleUnrevealed s, stoppedProcess counterexampleX (counterexampleStopping n) t ω ∂counterexampleQ = 0 := by
  let R := counterexampleUnrevealed s
  let f := stoppedProcess counterexampleX (counterexampleStopping n) t
  have hRmeas : MeasurableSet R := counterexample_measurableSet_all R
  have hind_eq : ∫ x, Set.indicator R f x ∂counterexampleQ =
      ∫ x, Set.indicator R f (counterexampleSwapMeas x) ∂counterexampleQ := by
    have h := integral_map_equiv (μ := counterexampleQ) counterexampleSwapMeas (Set.indicator R f)
    rw [counterexampleQ_map_swap] at h
    exact h
  have hpoint : (fun x => Set.indicator R f (counterexampleSwapMeas x)) =
      fun x => - Set.indicator R f x := by
    funext x
    change Set.indicator R f (counterexampleSwapEquiv x) = - Set.indicator R f x
    have hmem : counterexampleSwapEquiv x ∈ R ↔ x ∈ R := mem_counterexampleUnrevealed_swap (s := s) (ω := x)
    have hf : f (counterexampleSwapEquiv x) = - f x := stoppedProcess_counterexampleX_swap n t x
    by_cases hx : x ∈ R
    · have hx' : counterexampleSwapEquiv x ∈ R := (hmem).2 hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hf]
    · have hx' : counterexampleSwapEquiv x ∉ R := fun hh => hx ((hmem).1 hh)
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, neg_zero]
  rw [hpoint, integral_neg] at hind_eq
  have hzero_int : ∫ x, Set.indicator R f x ∂counterexampleQ = 0 := by linarith
  calc
    ∫ ω in counterexampleUnrevealed s, f ω ∂counterexampleQ = ∫ x, Set.indicator R f x ∂counterexampleQ :=
      (integral_indicator hRmeas).symm
    _ = 0 := hzero_int

private lemma stoppedProcess_counterexampleX_setIntegral_eq (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set CounterexampleSpace} (hA : MeasurableSet[counterexampleFiltration s] A) :
    ∫ ω in A, stoppedProcess counterexampleX (counterexampleStopping n) s ω ∂counterexampleQ =
      ∫ ω in A, stoppedProcess counterexampleX (counterexampleStopping n) t ω ∂counterexampleQ := by
  let fs := stoppedProcess counterexampleX (counterexampleStopping n) s
  let ft := stoppedProcess counterexampleX (counterexampleStopping n) t
  change A ⊆ counterexampleRevealed s ∨ counterexampleUnrevealed s ⊆ A at hA
  rcases hA with hA | hA
  · apply setIntegral_congr_fun (counterexample_measurableSet_all A)
    intro ω hω
    rcases (mem_counterexampleRevealed_iff).1 (hA hω) with ⟨k, b, hEq, hk⟩
    rw [hEq]
    simp only [stoppedProcess_counterexampleX_some]
    by_cases hkn : k ≤ n
    · have htk : counterexampleTime k ≤ t := le_trans hk hst
      simp [hkn, hk, htk]
    · simp [hkn]
  · let B := A ∩ counterexampleRevealed s
    have hAeq : A = B ∪ counterexampleUnrevealed s := by
      ext ω
      constructor
      · intro hω
        by_cases hr : ω ∈ counterexampleRevealed s
        · exact Or.inl ⟨hω, hr⟩
        · exact Or.inr (by simpa [counterexampleRevealed] using hr)
      · rintro (⟨hω, _⟩ | hω)
        · exact hω
        · exact hA hω
    have hdisj : Disjoint B (counterexampleUnrevealed s) := by
      rw [Set.disjoint_left]
      intro ω hωB hωU
      exact hωB.2 hωU
    have hBsub : B ⊆ counterexampleRevealed s := Set.inter_subset_right
    have hfsB : ∫ ω in B, fs ω ∂counterexampleQ = ∫ ω in B, ft ω ∂counterexampleQ := by
      apply setIntegral_congr_fun (counterexample_measurableSet_all B)
      intro ω hω
      rcases (mem_counterexampleRevealed_iff).1 (hBsub hω) with ⟨k, b, hEq, hk⟩
      rw [hEq]
      change stoppedProcess counterexampleX (counterexampleStopping n) s (some (k, b)) =
        stoppedProcess counterexampleX (counterexampleStopping n) t (some (k, b))
      rw [stoppedProcess_counterexampleX_some n s k b, stoppedProcess_counterexampleX_some n t k b]
      by_cases hkn : k ≤ n
      · have htk : counterexampleTime k ≤ t := le_trans hk hst
        simp [hkn, hk, htk]
      · simp [hkn]
    have hfsR : ∫ ω in counterexampleUnrevealed s, fs ω ∂counterexampleQ = 0 := by
      calc
        ∫ ω in counterexampleUnrevealed s, fs ω ∂counterexampleQ
            = ∫ ω in counterexampleUnrevealed s, (0 : ℝ) ∂counterexampleQ :=
              setIntegral_congr_fun (counterexample_measurableSet_all _)
                (fun ω hω => stoppedProcess_counterexampleX_eq_zero_of_unrevealed n s hω)
        _ = 0 := by simp
    have hftR : ∫ ω in counterexampleUnrevealed s, ft ω ∂counterexampleQ = 0 :=
      setIntegral_stoppedProcess_counterexampleX_unrevealed n s t
    have hsplit_fs : ∫ ω in A, fs ω ∂counterexampleQ =
        ∫ ω in B, fs ω ∂counterexampleQ + ∫ ω in counterexampleUnrevealed s, fs ω ∂counterexampleQ := by
      rw [hAeq, setIntegral_union hdisj (counterexample_measurableSet_all _)
        (stoppedProcess_counterexampleX_integrable n s).integrableOn
        (stoppedProcess_counterexampleX_integrable n s).integrableOn]
    have hsplit_ft : ∫ ω in A, ft ω ∂counterexampleQ =
        ∫ ω in B, ft ω ∂counterexampleQ + ∫ ω in counterexampleUnrevealed s, ft ω ∂counterexampleQ := by
      rw [hAeq, setIntegral_union hdisj (counterexample_measurableSet_all _)
        (stoppedProcess_counterexampleX_integrable n t).integrableOn
        (stoppedProcess_counterexampleX_integrable n t).integrableOn]
    calc
      ∫ ω in A, fs ω ∂counterexampleQ =
          ∫ ω in B, fs ω ∂counterexampleQ + ∫ ω in counterexampleUnrevealed s, fs ω ∂counterexampleQ := hsplit_fs
      _ = ∫ ω in B, ft ω ∂counterexampleQ + 0 := by rw [hfsB, hfsR]
      _ = ∫ ω in B, ft ω ∂counterexampleQ + ∫ ω in counterexampleUnrevealed s, ft ω ∂counterexampleQ := by rw [hftR]
      _ = ∫ ω in A, ft ω ∂counterexampleQ := hsplit_ft.symm

private lemma counterexampleStopping_martingale (n : ℕ) :
    Martingale (fun t ω => stoppedProcess counterexampleX (counterexampleStopping n) t ω - counterexampleX 0 ω)
      counterexampleFiltration counterexampleQ := by
  have hfun : (fun t ω => stoppedProcess counterexampleX (counterexampleStopping n) t ω - counterexampleX 0 ω)
      = stoppedProcess counterexampleX (counterexampleStopping n) := by
    funext t ω
    rw [counterexampleX_zero]
    simp
  rw [hfun]
  exact (martingale_iff_setIntegral_eq (stoppedProcess_counterexampleX_stronglyAdapted n)
    (stoppedProcess_counterexampleX_integrable n)).2
    (fun s t hst A hA => stoppedProcess_counterexampleX_setIntegral_eq n hst hA)

private lemma counterexampleStopping_localizing :
    IsLocalizingSequence counterexampleFiltration counterexampleStopping counterexampleQ where
  isStoppingTime := counterexampleStopping_isStoppingTime
  tendsto_top := counterexampleStopping_tendsto_top_ae
  mono := counterexampleStopping_mono_ae

private lemma counterexampleX_isLocalMartingale :
    IsLocalMartingale counterexampleFiltration counterexampleQ counterexampleX where
  stronglyAdapted := counterexampleX_adapted.stronglyAdapted
  exists_localizing := ⟨counterexampleStopping, counterexampleStopping_localizing, counterexampleStopping_martingale⟩

private noncomputable def counterexampleM (t : ℝ≥0) (ω : CounterexampleSpace) : ℝ :=
  counterexampleX t ω * counterexampleZ t ω

private lemma counterexampleM_zero : counterexampleM 0 = fun _ => 0 := by
  funext ω
  simp [counterexampleM, counterexampleX_zero]

private lemma counterexampleM_some_of_le (t : ℝ≥0) (k : ℕ) (b : Bool) (htk : counterexampleTime k ≤ t) :
    counterexampleM t (some (k, b)) =
      if b then (2 : ℝ) ^ (k + 1) else -((2 : ℝ) ^ (k + 1)) := by
  unfold counterexampleM
  simp only [counterexampleX, counterexampleZ_some, ite_eq_left htk]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [pow_succ]
    ring
  | true =>
    simp only [ite_true]
    rw [pow_succ]

private lemma coe_le_of_forall_lt {a : ℝ≥0} {x : WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, t < a → (t : WithTop ℝ≥0) < x) : (a : WithTop ℝ≥0) ≤ x := by
  cases x with
  | top => exact le_top
  | coe r =>
    by_contra hnot
    have hr : r < a := WithTop.coe_lt_coe.mp (lt_of_not_ge hnot)
    let t : ℝ≥0 := (r + a) / 2
    have hrt' : (r : ℝ) < (t : ℝ) := by
      have hrlt : (r : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hr
      dsimp [t]
      linarith
    have hta' : (t : ℝ) < (a : ℝ) := by
      have hrlt : (r : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hr
      dsimp [t]
      linarith
    have hrt : r < t := NNReal.coe_lt_coe.mp hrt'
    have hta : t < a := NNReal.coe_lt_coe.mp hta'
    have h1 : (t : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := h t hta
    have h2 : (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hrt
    exact (lt_asymm h1 h2).elim

private lemma rho_le_of_isStoppingTime {ρ : ℕ → CounterexampleSpace → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime counterexampleFiltration (ρ n)) {n : ℕ}
    (hnone : (1 : ℝ≥0) < ρ n none) (k : ℕ) (b : Bool) :
    (counterexampleTime k : WithTop ℝ≥0) ≤ ρ n (some (k, b)) := by
  apply coe_le_of_forall_lt
  intro t htk
  have ht1 : t < 1 := lt_trans htk (counterexampleTime_lt_one k)
  have hnone_gt : (t : WithTop ℝ≥0) < ρ n none :=
    lt_trans (WithTop.coe_lt_coe.mpr ht1) hnone
  have hnotnone : none ∉ {ω : CounterexampleSpace | ρ n ω ≤ (t : WithTop ℝ≥0)} := by
    simp only [Set.mem_ofPred_eq, not_le]
    exact hnone_gt
  have hmeas : MeasurableSet[counterexampleFiltration t] {ω : CounterexampleSpace | ρ n ω ≤ (t : WithTop ℝ≥0)} :=
    hτ n t
  change {ω : CounterexampleSpace | ρ n ω ≤ (t : WithTop ℝ≥0)} ⊆ counterexampleRevealed t ∨
      counterexampleUnrevealed t ⊆ {ω : CounterexampleSpace | ρ n ω ≤ (t : WithTop ℝ≥0)} at hmeas
  have hsub : {ω : CounterexampleSpace | ρ n ω ≤ (t : WithTop ℝ≥0)} ⊆ counterexampleRevealed t := by
    rcases hmeas with hR | hU
    · exact hR
    · exfalso
      have hnoneU : none ∈ counterexampleUnrevealed t := by simp [counterexampleUnrevealed]
      exact hnotnone (hU hnoneU)
  have hωnotrev : some (k, b) ∉ counterexampleRevealed t := by
    intro h
    rcases (mem_counterexampleRevealed_iff).1 h with ⟨k', b', hEq, hk'⟩
    injection hEq with hp
    have hkk : k = k' := congrArg Prod.fst hp
    rw [← hkk] at hk'
    exact not_le_of_gt htk hk'
  have hnotle : ¬ ρ n (some (k, b)) ≤ (t : WithTop ℝ≥0) :=
    fun hle => hωnotrev (hsub hle)
  exact not_le.mp hnotle

private lemma stoppedProcess_counterexampleM_norm {ρ : ℕ → CounterexampleSpace → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime counterexampleFiltration (ρ n)) {n : ℕ}
    (hnone : (1 : ℝ≥0) < ρ n none) (k : ℕ) (b : Bool) :
    ‖stoppedProcess counterexampleM (ρ n) 1 (some (k, b))‖ = (2 : ℝ) ^ (k + 1) := by
  rw [stoppedProcess]
  have hτk : (counterexampleTime k : WithTop ℝ≥0) ≤ ρ n (some (k, b)) :=
    rho_le_of_isStoppingTime hτ hnone k b
  have hmin_ge : (counterexampleTime k : WithTop ℝ≥0) ≤
      min ((1 : ℝ≥0) : WithTop ℝ≥0) (ρ n (some (k, b))) :=
    le_min (WithTop.coe_le_coe.mpr (counterexampleTime_lt_one k).le) hτk
  have hmin_ne : min ((1 : ℝ≥0) : WithTop ℝ≥0) (ρ n (some (k, b))) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : ((1 : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤) (min_le_left _ _)
  have hle_untop : counterexampleTime k ≤
      (min ((1 : ℝ≥0) : WithTop ℝ≥0) (ρ n (some (k, b)))).untopA :=
    (WithTop.le_untopA_iff hmin_ne).2 hmin_ge
  rw [counterexampleM_some_of_le (t := (min ((1 : ℝ≥0) : WithTop ℝ≥0) (ρ n (some (k, b)))).untopA)
    k b hle_untop, Real.norm_eq_abs]
  cases b <;> simp [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))]

private lemma not_isLocalMartingale_counterexampleM :
    ¬ IsLocalMartingale counterexampleFiltration counterexampleP counterexampleM := by
  intro hM
  rcases hM.exists_localizing with ⟨ρ, hρ, hρmart⟩
  have hρtop : ∀ ω, Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := by
    intro ω
    exact (counterexampleP_ae_iff_forall (fun ω => Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤))).1
      hρ.tendsto_top ω
  have hρnone := hρtop none
  have hevent : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0) < ρ n none :=
    (WithTop.tendsto_nhds_top_iff (fun n => ρ n none)).1 hρnone 1
  rcases hevent.exists with ⟨n, hn⟩
  have hIntCentered : Integrable
      (fun ω => stoppedProcess counterexampleM (ρ n) 1 ω - counterexampleM 0 ω) counterexampleP :=
    (hρmart n).integrable 1
  have hInt : Integrable (stoppedProcess counterexampleM (ρ n) 1) counterexampleP := by
    have hfun : (fun ω => stoppedProcess counterexampleM (ρ n) 1 ω - counterexampleM 0 ω)
        = stoppedProcess counterexampleM (ρ n) 1 := by
      funext ω
      rw [counterexampleM_zero]
      simp
    rwa [hfun] at hIntCentered
  have hsumm : Summable (fun ω : CounterexampleSpace =>
      (counterexamplePWeight ω).toReal * ‖stoppedProcess counterexampleM (ρ n) 1 ω‖) := by
    have h := Integrable.summable_of_dirac (x := fun ω : CounterexampleSpace => ω)
      (c := counterexamplePWeight) (f := stoppedProcess counterexampleM (ρ n) 1) (by
        change Integrable (stoppedProcess counterexampleM (ρ n) 1) (Measure.sum fun ω => counterexamplePWeight ω • Measure.dirac ω)
        rw [← counterexampleP]
        exact hInt)
    exact h
  have hinj : Function.Injective (fun k : ℕ => (some (k, true) : CounterexampleSpace)) := by
    intro k l h
    injection h with hp
    exact congrArg Prod.fst hp
  have hcomp : Summable (fun k : ℕ =>
      (counterexamplePWeight (some (k, true))).toReal *
        ‖stoppedProcess counterexampleM (ρ n) 1 (some (k, true))‖) :=
    hsumm.comp_injective hinj
  have hconst : ∀ k : ℕ,
      (counterexamplePWeight (some (k, true))).toReal *
        ‖stoppedProcess counterexampleM (ρ n) 1 (some (k, true))‖ = (1 / 4 : ℝ) := by
    intro k
    rw [show counterexamplePWeight (some (k, true)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) by simp [counterexamplePWeight, counterexamplePReal]]
    rw [ENNReal.toReal_ofReal (by positivity), stoppedProcess_counterexampleM_norm hρ.isStoppingTime hn]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    field_simp [pow_ne_zero (k + 3) (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero (k + 1) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hsumm_const : Summable (fun _ : ℕ => (1 / 4 : ℝ)) := by
    have hfun : (fun _ : ℕ => (1 / 4 : ℝ)) = fun k : ℕ =>
        (counterexamplePWeight (some (k, true))).toReal *
          ‖stoppedProcess counterexampleM (ρ n) 1 (some (k, true))‖ := by
      funext k
      exact (hconst k).symm
    rw [hfun]
    exact hcomp
  have h14 : (1 / 4 : ℝ) = 0 := (summable_const_iff (1 / 4 : ℝ)).mp hsumm_const
  norm_num at h14

/-- [kallenberg2021], Lemma 19.18 (v): the converse for local martingales can fail. A local
martingale `X` for `Q` need not have `X Z` be a local martingale for `P`, even on a countable space
with a right-continuous and complete filtration, a bounded density process with `Z_0 = 1`, regular
paths, and `Q ≪ P` on the whole σ-field. -/
theorem exists_isLocalMartingale_not_isLocalMartingale_mul :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P Q : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (Z X : ℝ≥0 → Ω → ℝ),
      Countable Ω ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ Q ≪ P ∧
        IsLocalDensity 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ (∃ C : ℝ, ∀ t ω, |Z t ω| ≤ C) ∧ (∀ ω, Z 0 ω = 1) ∧
          Adapted 𝓕 X ∧ (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ ω, X 0 ω = 0) ∧
            IsLocalMartingale 𝓕 Q X ∧ ¬ IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω := by
  refine ⟨CounterexampleSpace, counterexampleTopMeasurableSpace, counterexampleP, counterexampleQ, counterexampleFiltration, counterexampleZ, counterexampleX, ?_⟩
  refine ⟨inferInstance, counterexampleProbabilityP, counterexampleProbabilityQ, counterexampleFiltration_isRightContinuous,
    counterexampleFiltration_isCompleteFor, counterexampleQ_absolutelyContinuous_counterexampleP, counterexample_isLocalDensity, ?_⟩
  refine ⟨fun ω => isCadlag_counterexampleZ ω, ⟨2, fun t ω => counterexampleZ_abs_le_two t ω⟩,
    fun ω => congrFun counterexampleZ_zero ω, counterexampleX_adapted, fun ω => isCadlag_counterexampleX ω,
    fun ω => congrFun counterexampleX_zero ω, counterexampleX_isLocalMartingale, not_isLocalMartingale_counterexampleM⟩

end Counterexample

end Kallenberg.Internal.BrownianCalculus
