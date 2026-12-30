/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp

/-! # Auxiliary results: checks of the contractions, of the sums S_n f and of the maximal functions

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.Contractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- Check of `IsPositiveLpContraction`: a positive `L^p`-contraction is a positive operator with
operator norm at most `1`. -/
theorem isPositiveLpContraction_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} :
    IsPositiveLpContraction U ↔ (∀ f, 0 ≤ f → 0 ≤ U f) ∧ ‖U‖ ≤ 1 := by
  constructor
  · intro hU
    refine ⟨hU.nonneg, ContinuousLinearMap.opNorm_le_bound U zero_le_one fun f => ?_⟩
    simpa using hU.norm_le f
  · rintro ⟨hnonneg, hnorm⟩
    refine ⟨hnonneg, ?_⟩
    intro f
    calc ‖U f‖ ≤ ‖U‖ * ‖f‖ := ContinuousLinearMap.le_opNorm U f
      _ ≤ 1 * ‖f‖ := by gcongr
      _ = ‖f‖ := one_mul _

/-- Almost everywhere, the `(n+1)`-st Birkhoff average is `(n+1)⁻¹` times the `(n+1)`-st
Birkhoff sum. -/
private lemma ae_birkhoffAverage_eq_inv_mul_birkhoffSum (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffAverage ℝ T id (n + 1) f : Lp ℝ 1 μ) s =
        ((n + 1 : ℕ) : ℝ)⁻¹ * (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ) s := by
  rw [ae_all_iff]
  intro n
  filter_upwards [Lp.coeFn_smul (((n + 1 : ℕ) : ℝ)⁻¹) (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ)] with s hs
  simpa [birkhoffAverage, smul_eq_mul] using hs

/-- Check of `maximalAverage` and `maximalPartialSum`: almost everywhere, the maximal average `M f`
is positive if and only if some Birkhoff sum `S_n f` with `n ≥ 1` is positive, and if and only if
some maximal partial sum `M_n f` is positive. -/
theorem ae_maximalAverage_pos_iff (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, (0 < maximalAverage T f s ↔ ∃ n : ℕ, 1 ≤ n ∧ 0 < (birkhoffSum T id n f : Lp ℝ 1 μ) s) ∧
      (0 < maximalAverage T f s ↔ ∃ n : ℕ, 0 < maximalPartialSum T n f s) := by
  filter_upwards [ae_birkhoffAverage_eq_inv_mul_birkhoffSum (T := T) f] with s hs
  have hAvg : ∀ n : ℕ, 0 < ((birkhoffAverage ℝ T id (n + 1) f : Lp ℝ 1 μ) s : EReal) ↔
      0 < (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ) s := by
    intro n
    rw [EReal.coe_pos, hs n]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact mul_pos_iff_of_pos_left hpos
  have hM : 0 < maximalAverage T f s ↔
      ∃ n : ℕ, 0 < (birkhoffSum T id (n + 1) f : Lp ℝ 1 μ) s := by
    rw [maximalAverage, lt_iSup_iff]
    exact exists_congr fun n => hAvg n
  have hM1 : 0 < maximalAverage T f s ↔
      ∃ n : ℕ, 1 ≤ n ∧ 0 < (birkhoffSum T id n f : Lp ℝ 1 μ) s := by
    refine hM.trans ?_
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, Nat.succ_pos n, hn⟩
    · rintro ⟨n, hn1, hn⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨m, hn⟩
  have hpart : ∀ N : ℕ, 0 < maximalPartialSum T N f s ↔
      ∃ k ∈ Set.Icc 1 N, 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s := by
    intro N
    rw [maximalPartialSum, lt_biSup_iff]
    constructor
    · rintro ⟨k, hk, hkpos⟩
      exact ⟨k, hk, EReal.coe_pos.1 hkpos⟩
    · rintro ⟨k, hk, hkpos⟩
      exact ⟨k, hk, EReal.coe_pos.2 hkpos⟩
  have hM2 : 0 < maximalAverage T f s ↔ ∃ n : ℕ, 0 < maximalPartialSum T n f s := by
    refine hM.trans ?_
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, (hpart (n + 1)).2 ⟨n + 1, ⟨Nat.succ_pos n, le_rfl⟩, hn⟩⟩
    · rintro ⟨N, hN⟩
      obtain ⟨k, hk, hkpos⟩ := (hpart N).1 hN
      have hk1 : 1 ≤ k := hk.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨m, hkpos⟩
  exact ⟨hM1, hM2⟩

end Kallenberg.Internal.ErgodicTheory
