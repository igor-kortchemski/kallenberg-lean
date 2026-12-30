/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Rational times

The nonnegative rationals are dense in `ℝ≥0`, and each time is the limit of a decreasing sequence of
larger rational times. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- The rationals in `ℝ≥0` are dense: between two strictly ordered nonnegative reals there is a
`ℚ≥0`. -/
theorem exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- Each time is the limit, from the right, of a nonincreasing sequence of strictly larger rational
times. -/
theorem exists_antitone_nnrat_tendsto_nhdsGT (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, Antitone u ∧ (∀ n, t < (u n : ℝ≥0)) ∧ Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
    exact ⟨_, ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, hu, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, hu.antitone, htu, tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩⟩

end Kallenberg.Internal.Semimartingales
