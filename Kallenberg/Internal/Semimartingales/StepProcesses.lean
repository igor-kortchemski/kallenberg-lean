/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.Partitions

/-! # Partitions of an interval and step processes

The interval of a partition of `(0, t]` that contains a given time, its left end when the mesh tends
to `0`, and the values of a step process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a partition `0 = s 0 ≤ ⋯ ≤ s κ = t`, every time of `(0, t]` is in some interval
`(s k, s (k + 1)]`. -/
theorem exists_mem_Ioc_of_partition {κ : ℕ} {s : ℕ → ℝ≥0} {t r : ℝ≥0}
    (hs0 : s 0 = 0) (hst : s κ = t) (hr : 0 < r) (hrt : r ≤ t) :
    ∃ k < κ, r ∈ Set.Ioc (s k) (s (k + 1)) := by
  classical
  have hex : ∃ k, r ≤ s k := ⟨κ, hst ▸ hrt⟩
  have h0 : Nat.find hex ≠ 0 := fun h ↦ by
    have h1 := Nat.find_spec hex
    rw [h, hs0] at h1
    exact h1.not_gt hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : Nat.find hex ≤ κ := Nat.find_min' hex (hst ▸ hrt)
  refine ⟨k, by omega, not_le.1 (Nat.find_min hex (by omega)), ?_⟩
  have h2 := Nat.find_spec hex
  rwa [hk] at h2

/-- On the interval `(s j, s (j + 1)]`, the step function `∑ h_k 1_{(s k, s (k + 1)]}` is `h_j`. -/
theorem sum_indicator_Ioc_of_mem {κ : ℕ} {s : ℕ → ℝ≥0} (hmono : ∀ k < κ, s k ≤ s (k + 1)) (h : ℕ → ℝ) {j : ℕ} (hj : j < κ) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc (s j) (s (j + 1))) :
    ∑ k ∈ Finset.range κ, (Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ h k) r = h j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun b hb hbj ↦ ?_, Set.indicator_of_mem hr]
  have hb' := Finset.mem_range.1 hb
  refine Set.indicator_of_notMem (fun hrb ↦ ?_) _
  rcases lt_or_gt_of_ne hbj with h1 | h1
  · exact ((hrb.2.trans (monotone_partition hmono (Nat.succ_le_of_lt h1) hj.le)).trans_lt hr.1).false
  · exact ((hr.2.trans (monotone_partition hmono (Nat.succ_le_of_lt h1) hb'.le)).trans_lt hrb.1).false

/-- If `r` is in the interval `(s n (k n), s n (k n + 1)]` of the `n`-th partition, and the mesh
tends to `0`, then `s n (k n)` tends to `r` from the left. -/
theorem tendsto_nhdsLT_of_partition {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0}
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) {r : ℝ≥0} {k : ℕ → ℕ}
    (hk : ∀ n, k n < κ n) (hr : ∀ n, r ∈ Set.Ioc (s n (k n)) (s n (k n + 1))) :
    Tendsto (fun n ↦ s n (k n)) atTop (𝓝[<] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hr n).1⟩
  have h1 : Tendsto (fun n ↦ r - (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 r) := by
    simpa only [tsub_zero] using (tendsto_const_nhds (x := r)).sub hmesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_) fun n ↦ (hr n).1.le
  have h2 : s n (k n + 1) - s n (k n) ≤ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k :=
    Finset.le_sup (f := fun k ↦ s n (k + 1) - s n k) (Finset.mem_range.2 (hk n))
  exact tsub_le_iff_left.2 ((hr n).2.trans (tsub_le_iff_right.1 h2))

/-- On a nonempty interval `(τ_k, τ_{k+1}]`, the coefficient of a step process is one of its values.
-/
theorem exists_toProcess_eq_coeff (V : StepProcess 𝓕) (k : Fin V.length) {ω : Ω}
    (h : V.time k.castSucc ω < V.time k.succ ω) : ∃ t : ℝ≥0, V.toProcess t ω = V.coeff k ω := by
  obtain ⟨t, h1, h2⟩ : ∃ t : ℝ≥0, V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← ha] at h ⊢
    cases hb : V.time k.succ ω with
    | top => exact ⟨a + 1, WithTop.coe_lt_coe.2 (lt_add_one a), le_top⟩
    | coe b =>
      rw [hb] at h
      exact ⟨b, h, le_rfl⟩
  refine ⟨t, ?_⟩
  rw [StepProcess.toProcess, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from ⟨h1, h2⟩) _
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hω ↦ ?_) _
    obtain ⟨h3, h4⟩ : V.time j.castSucc ω < t ∧ t ≤ V.time j.succ ω := hω
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact absurd ((h4.trans (V.mono ω (Fin.succ_le_castSucc_iff.2 hj))).trans_lt h1) (lt_irrefl _)
    · exact absurd (h3.trans_le (h2.trans (V.mono ω (Fin.succ_le_castSucc_iff.2 hj)))) (lt_irrefl _)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

end Kallenberg.Internal.Semimartingales
