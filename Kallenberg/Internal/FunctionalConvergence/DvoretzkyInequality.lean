/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Auxiliary results: Dvoretzky's inequality for the union of a sequence of events

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.VectorWalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Lemma 22.19 (Dvoretzky): for a filtration `𝓕` on `ℕ` and events `A n ∈ 𝓕 n`,
`n ≥ 1`, `P (⋃_n A n) ≤ P {∑_n P(A n | 𝓕 (n - 1)) > ε} + ε`. The sum is in `[0, ∞]`. The book takes
`ε > 0`; the inequality also holds for `ε = 0`. -/
theorem measure_iUnion_le_measure_tsum_condLExp_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℕ m} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[𝓕 (n + 1)] (A (n + 1))) (ε : ℝ≥0∞) :
    P (⋃ n, A (n + 1)) ≤ P {ω | ε < ∑' n, P⁻[(A (n + 1)).indicator 1 | 𝓕 n] ω} + ε := by
  classical
  let g : ℕ → Ω → ℝ≥0∞ := fun n ↦ P⁻[(A (n + 1)).indicator 1 | 𝓕 n]
  let V : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), g k ω
  let E : ℕ → Set Ω := fun n ↦ {ω | V n ω ≤ ε}
  change P (⋃ n, A (n + 1)) ≤ P {ω | ε < ∑' n, g n ω} + ε
  have hg (k n : ℕ) (hkn : k ≤ n) : Measurable[𝓕 n] (g k) :=
    (measurable_condLExp (𝓕 k) P _).mono (𝓕.mono hkn) le_rfl
  have hV (n : ℕ) : Measurable[𝓕 n] (V n) := by
    apply Finset.measurable_fun_sum
    intro k hk
    exact hg k n (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hE (n : ℕ) : MeasurableSet[𝓕 n] (E n) :=
    measurableSet_le (hV n) measurable_const
  have hE_ambient (n : ℕ) : MeasurableSet (E n) := (𝓕.le n) _ (hE n)
  have hE_antitone : Antitone E := by
    intro k n hkn ω hω
    change V k ω ≤ ε
    change V n ω ≤ ε at hω
    apply le_trans _ hω
    apply Finset.sum_le_sum_of_subset
    exact Finset.range_subset_range.mpr (Nat.add_le_add_right hkn 1)
  have hcover : (⋃ n, A (n + 1)) ⊆
      {ω | ε < ∑' n, g n ω} ∪ ⋃ n, A (n + 1) ∩ E n := by
    intro ω hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    by_cases hcross : ε < ∑' n, g n ω
    · exact Set.mem_union_left _ hcross
    · apply Set.mem_union_right
      apply Set.mem_iUnion.mpr
      refine ⟨n, hn, ?_⟩
      change V n ω ≤ ε
      exact (ENNReal.sum_le_tsum _).trans (le_of_not_gt hcross)
  have hmeasure (n : ℕ) :
      P (A (n + 1) ∩ E n) = ∫⁻ ω, (E n).indicator (g n) ω ∂P := by
    calc
      P (A (n + 1) ∩ E n) = ∫⁻ ω in E n, (A (n + 1)).indicator 1 ω ∂P := by
        rw [lintegral_indicator_one ((𝓕.le (n + 1)) _ (hA n)), Measure.restrict_apply ((𝓕.le (n + 1)) _ (hA n))]
      _ = ∫⁻ ω in E n, g n ω ∂P := (setLIntegral_condLExp (𝓕.le n) P _ (hE n)).symm
      _ = ∫⁻ ω, (E n).indicator (g n) ω ∂P := (lintegral_indicator (hE_ambient n) (g n)).symm
  have hsum (N : ℕ) (ω : Ω) : ∑ n ∈ Finset.range N, (E n).indicator (g n) ω ≤ ε := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hω : ω ∈ E N
      · have hterms : ∑ n ∈ Finset.range N, (E n).indicator (g n) ω = ∑ n ∈ Finset.range N, g n ω := by
          apply Finset.sum_congr rfl
          intro n hn
          exact Set.indicator_of_mem (hE_antitone (Nat.le_of_lt (Finset.mem_range.mp hn)) hω) _
        rw [hterms, Set.indicator_of_mem hω]
        change V N ω ≤ ε at hω
        simpa [V, Finset.sum_range_succ] using hω
      · simp [Set.indicator_of_notMem hω, ih]
  have hsum_measure : ∑' n, P (A (n + 1) ∩ E n) ≤ ε := by
    calc
      ∑' n, P (A (n + 1) ∩ E n) = ∑' n, ∫⁻ ω, (E n).indicator (g n) ω ∂P :=
        tsum_congr hmeasure
      _ = ∫⁻ ω, ∑' n, (E n).indicator (g n) ω ∂P := by
        rw [lintegral_tsum]
        exact fun n ↦ ((measurable_condLExp' (𝓕 n) P _).indicator (hE_ambient n)).aemeasurable
      _ ≤ ∫⁻ _, ε ∂P := lintegral_mono fun ω ↦ ENNReal.tsum_le_of_sum_range_le fun N ↦ hsum N ω
      _ = ε := by simp
  calc
    P (⋃ n, A (n + 1)) ≤ P ({ω | ε < ∑' n, g n ω} ∪ ⋃ n, A (n + 1) ∩ E n) := measure_mono hcover
    _ ≤ P {ω | ε < ∑' n, g n ω} + P (⋃ n, A (n + 1) ∩ E n) := measure_union_le _ _
    _ ≤ P {ω | ε < ∑' n, g n ω} + ∑' n, P (A (n + 1) ∩ E n) :=
      add_le_add le_rfl (measure_iUnion_le _)
    _ ≤ P {ω | ε < ∑' n, g n ω} + ε := add_le_add le_rfl hsum_measure

end Kallenberg.Internal.FunctionalConvergence
