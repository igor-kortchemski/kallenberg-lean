/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.CumulantChangeOfMeasure

/-! # Large deviations helpers: tails of sample means

The probability that the sample mean of independent, identically distributed real variables is at
least `x`, compared with the `n`-th power of the probability that one variable is at least `x`, or
equal to `x`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.LargeDeviations

/-- The terms of an identically distributed sequence have the law of the first one. -/
theorem hasLaw_map_of_identDistrib {Ω S : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (n : ℕ) : HasLaw (ξ n) (P.map (ξ 0)) P :=
  ⟨(hident n).aemeasurable_fst, (hident n).map_eq⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- For independent, identically distributed real variables and `n ≥ 1`, the event that the sample
mean is at least `x` has probability at least `P {ξ 0 ≥ x} ^ n`. -/
theorem pow_le_measure_le_sampleMean (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    P {ω | x ≤ ξ 0 ω} ^ n ≤ P {ω | x ≤ sampleMean ξ n ω} := by
  have h : P (⋂ k ∈ Finset.range n, ξ k ⁻¹' Set.Ici x) = P {ω | x ≤ ξ 0 ω} ^ n := by
    rw [hξ.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ ↦ Set.Ici x) fun _ _ ↦ measurableSet_Ici,
      Finset.prod_congr rfl fun k _ ↦ (hident k).measure_mem_eq measurableSet_Ici, Finset.prod_const, Finset.card_range]
    rfl
  rw [← h]
  refine measure_mono fun ω hω ↦ (le_sampleMean_iff ξ hn x ω).2 ?_
  calc (n : ℝ) * x = ∑ _k ∈ Finset.range n, x := by simp
    _ ≤ ∑ k ∈ Finset.range n, ξ k ω := Finset.sum_le_sum fun k hk ↦ Set.mem_iInter₂.1 hω k hk

/-- For independent, identically distributed real variables which are almost surely at most `x` and
`n ≥ 1`, the event that the sample mean is at least `x` has probability `P {ξ 0 = x} ^ n`. -/
theorem measure_le_sampleMean_eq_pow_of_ae_le (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hle : ∀ᵐ ω ∂P, ξ 0 ω ≤ x) {n : ℕ} (hn : 1 ≤ n) : P {ω | x ≤ sampleMean ξ n ω} = P {ω | ξ 0 ω = x} ^ n := by
  have hae : {ω | x ≤ sampleMean ξ n ω} =ᵐ[P] (⋂ k ∈ Finset.range n, ξ k ⁻¹' {x} : Set Ω) := by
    have hle' : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ξ k ω ≤ x :=
      (eventually_all_finset _).2 fun k _ ↦ (hident k).symm.ae_snd measurableSet_Iic hle
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hle'] with ω hω
    have hsum : ∑ _k ∈ Finset.range n, x = n * x := by simp
    rw [le_sampleMean_iff ξ hn x ω, Set.mem_iInter₂, ← hsum]
    exact ⟨fun h k hk ↦ (Finset.sum_eq_sum_iff_of_le hω).1 ((Finset.sum_le_sum hω).antisymm h) k hk,
      fun h ↦ (Finset.sum_congr rfl fun k hk ↦ (h k hk).symm).le⟩
  rw [measure_congr hae, hξ.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ ↦ {x}) fun _ _ ↦ measurableSet_singleton x,
    Finset.prod_congr rfl fun k _ ↦ (hident k).measure_mem_eq (measurableSet_singleton x), Finset.prod_const, Finset.card_range]
  rfl

end Kallenberg.Internal.LargeDeviations
