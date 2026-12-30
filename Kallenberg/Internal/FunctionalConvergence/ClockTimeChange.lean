/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding

/-! # Auxiliary results: Values of a process changed of time by a clock

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.DiscreteVariations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {M : ℕ → Ω → ℝ}

/-- For a clock `C` with `C 0 ω = 0` and a level `t`, either `t` is crossed at some step `k`, or
`C n ω ≤ t` for every `n`. -/
theorem exists_le_lt_or_forall_le {C : ℕ → Ω → ℝ≥0∞} {ω : Ω} (h0 : C 0 ω = 0) (t : ℝ≥0) :
    (∃ k : ℕ, C k ω ≤ t ∧ t < C (k + 1) ω) ∨ ∀ n : ℕ, C n ω ≤ t := by
  by_cases h : ∃ n, t < C n ω
  · let k := Nat.find h
    have hk_spec : t < C k ω := Nat.find_spec h
    have hk_min : ∀ m < k, ¬ t < C m ω := fun m hm ↦ Nat.find_min h hm
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hpos
      · rw [hk0, h0] at hk_spec
        exact absurd hk_spec (not_lt.mpr (zero_le : (0 : ℝ≥0∞) ≤ t))
      · exact hpos
    have hk_pred : C (k - 1) ω ≤ t := not_lt.mp (hk_min (k - 1) (by omega))
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    refine Or.inl ⟨k - 1, ?_, ?_⟩
    · simpa [hk_eq] using hk_pred
    · simpa [hk_eq] using hk_spec
  · simp only [not_exists, not_lt] at h
    exact Or.inr h

/-- Check of `clockTimeChange`: between the `k`-th and the `(k+1)`-st value of the clock, the
process is equal to `M k - M 0`. -/
theorem clockTimeChange_eq_sub_of_le_of_lt {C : ℕ → Ω → ℝ≥0∞} {ω : Ω} (hC : Monotone fun n ↦ C n ω) {t : ℝ≥0} {k : ℕ} (h1 : C k ω ≤ t)
    (h2 : t < C (k + 1) ω) : clockTimeChange C M t ω = M k ω - M 0 ω := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n,
    {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω
  have hS_const : ∀ n, k ≤ n → S n = M k ω - M 0 ω := by
    intro n hn
    have hsubset : Finset.range k ⊆ Finset.range n := Finset.range_mono hn
    have hzero : ∀ j ∈ Finset.range n, j ∉ Finset.range k →
        {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω = 0 := by
      intro j _ hjnot
      have hjk : k ≤ j := by
        simp only [Finset.mem_range, not_lt] at hjnot
        exact hjnot
      have hnotmem : ω ∉ {ω | C (j + 1) ω ≤ t} := by
        simp only [Set.mem_ofPred_eq, not_le]
        exact lt_of_lt_of_le h2 (hC (by omega))
      exact Set.indicator_of_notMem hnotmem _
    have hsum : ∑ j ∈ Finset.range n,
        {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω =
        ∑ j ∈ Finset.range k,
        {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω :=
      (Finset.sum_subset hsubset hzero).symm
    have hkmem : ∀ j ∈ Finset.range k,
        {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω =
          M (j + 1) ω - M j ω := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hmem : ω ∈ {ω | C (j + 1) ω ≤ t} := by
        simp only [Set.mem_ofPred_eq]
        exact le_trans (hC (by omega)) h1
      exact Set.indicator_of_mem hmem _
    dsimp only [S]
    rw [hsum, Finset.sum_congr rfl hkmem, Finset.sum_range_sub (fun j ↦ M j ω)]
  have hS_tendsto : Tendsto S atTop (𝓝 (M k ω - M 0 ω)) := by
    have hS_eventually : S =ᶠ[atTop] fun _ ↦ M k ω - M 0 ω := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hS_const n hn
    exact (tendsto_congr' hS_eventually).2 tendsto_const_nhds
  exact hS_tendsto.limUnder_eq

/-- Check of `clockTimeChange`: from the limit of the clock on, the process is equal to
`lim_k M k - M 0`, when this limit exists. -/
theorem clockTimeChange_eq_sub_of_tendsto {C : ℕ → Ω → ℝ≥0∞} {ω : Ω} {t : ℝ≥0} (hC : ∀ n, C n ω ≤ t) {x : ℝ}
    (hx : Tendsto (fun n ↦ M n ω) atTop (𝓝 x)) : clockTimeChange C M t ω = x - M 0 ω := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n,
    {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω
  have hS_eq : ∀ n, S n = M n ω - M 0 ω := by
    intro n
    have hterm : ∀ j ∈ Finset.range n,
        {ω | C (j + 1) ω ≤ t}.indicator (fun ω ↦ M (j + 1) ω - M j ω) ω =
          M (j + 1) ω - M j ω := by
      intro j _
      have hmem : ω ∈ {ω | C (j + 1) ω ≤ t} := by
        simp only [Set.mem_ofPred_eq]
        exact hC (j + 1)
      exact Set.indicator_of_mem hmem _
    dsimp only [S]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ M j ω)]
  have hS_tendsto : Tendsto S atTop (𝓝 (x - M 0 ω)) := by
    have hlim : Tendsto (fun n ↦ M n ω - M 0 ω) atTop (𝓝 (x - M 0 ω)) :=
      hx.sub_const (M 0 ω)
    exact Tendsto.congr (fun n ↦ (hS_eq n).symm) hlim
  exact hS_tendsto.limUnder_eq

end Kallenberg.Internal.FunctionalConvergence
