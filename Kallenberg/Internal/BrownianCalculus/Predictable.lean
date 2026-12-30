/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Mathlib.Probability.Process.Predictable

/-! # Predictable processes constant in time -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A variable that is measurable for `𝓕 0` is a predictable process, constant in time. -/
theorem measurable_predictable_of_measurable_zero {E : Type*} [MeasurableSpace E] {H : Ω → E} (hH : Measurable[𝓕 0] H) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ H p.2 := by
  intro B hB
  have e : (fun p : ℝ≥0 × Ω ↦ H p.2) ⁻¹' B = {⊥} ×ˢ (H ⁻¹' B) ∪ Set.Ioi 0 ×ˢ (H ⁻¹' B) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi, bot_eq_zero']
    rcases eq_or_ne p.1 0 with h | h
    · simp [h]
    · simp [h, pos_iff_ne_zero.2 h]
  rw [e]
  exact (measurableSet_predictable_singleton_bot_prod (hH hB)).union (measurableSet_predictable_Ioi_prod (hH hB))

/-- The event that a stopping time is finite is measurable for its ambient filtration. -/
theorem measurableSet_lt_top_ambientSpace {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
  have hlt : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, τ ω = r := by
        cases h' : τ ω with
        | top => exact absurd (h' ▸ h) (lt_irrefl _)
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine ⟨n, ?_⟩
      rw [hr]
      exact WithTop.coe_le_coe.2 hn
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
  refine ⟨?_, fun t => ?_⟩
  · rw [hlt]
    exact MeasurableSet.iUnion fun n => (𝓕.le (n : ℝ≥0)) _ (hτ.measurableSet_le (n : ℝ≥0))
  · have hset : {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨lt_of_le_of_lt h (WithTop.coe_lt_top t), h⟩
    rw [hset]
    exact hτ.measurableSet_le t

end Kallenberg.Internal.BrownianCalculus
