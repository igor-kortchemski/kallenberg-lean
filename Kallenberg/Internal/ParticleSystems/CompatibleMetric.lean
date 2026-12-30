/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # Auxiliary results: Complete metric realizing a localization

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Kallenberg.Internal.ParticleSystems.CompatibleMetric

/-- If `min 1 a + b < min δ 1` and `b ≥ 0`, then `a < δ`. -/
private lemma old_dist_lt_of_new_dist_lt {a b δ : ℝ} (hb : 0 ≤ b)
    (h : min 1 a + b < min δ 1) : a < δ := by
  have h1 : min 1 a ≤ min 1 a + b := le_add_of_nonneg_right hb
  have h1' : min 1 a < min δ 1 := h1.trans_lt h
  have hδmin : min δ 1 ≤ δ := min_le_left _ _
  have h1min : min δ 1 ≤ 1 := min_le_right _ _
  have hltδ : min 1 a < δ := h1'.trans_le hδmin
  have hlt1 : min 1 a < 1 := h1'.trans_le h1min
  have ha1 : a < 1 := by
    by_contra hge
    have hge' : 1 ≤ a := not_lt.mp hge
    have : min 1 a = 1 := min_eq_left hge'
    linarith
  rwa [min_eq_right ha1.le] at hltδ

/-- A localized standard Borel space admits a complete, second-countable, compatible metric
whose bornology is the given one. -/
theorem realize (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [b : Bornology S]
    [LocalizedSpace S] : ∃ d : MetricSpace S, d.toBornology = b ∧
      (letI := d; CompleteSpace S ∧ SecondCountableTopology S ∧ BorelSpace S) := by
  classical
  have hex : ∀ x : S, ∃ n, x ∈ LocalizedSpace.seq S n := by
    intro x
    have hx : x ∈ ⋃ n, LocalizedSpace.seq S n := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ x
    exact Set.mem_iUnion.mp hx
  let k : S → ℕ := fun x => Nat.find (hex x)
  have hk_mem : ∀ x : S, x ∈ LocalizedSpace.seq S (k x) := fun x => Nat.find_spec (hex x)
  have hk_le : ∀ {x : S} {n : ℕ}, x ∈ LocalizedSpace.seq S n → k x ≤ n := by
    intro x n hx
    exact Nat.find_min' (hex x) hx
  have hk_meas : Measurable k := by
    exact measurable_find hex (fun n => LocalizedSpace.measurableSet_seq n)
  let hsb := upgradeStandardBorel S
  let : TopologicalSpace S := hsb.toTopologicalSpace
  have hpolish₀ : PolishSpace S := hsb.toPolishSpace
  have hborel₀ : BorelSpace S := hsb.toBorelSpace
  have : Countable (Set.range k) := (Set.to_countable _).to_subtype
  have : SecondCountableTopology (Set.range k) := inferInstance
  obtain ⟨t', hle, hk_cont, hpolish⟩ := hk_meas.exists_continuous
  have hborel_eq : ‹MeasurableSpace S› = @borel S t' := by
    rw [eq_borel_upgradeStandardBorel S]
    exact (MeasureTheory.borel_eq_borel_of_le hpolish hsb.toPolishSpace hle).symm
  let : TopologicalSpace S := t'
  have hpolish' : PolishSpace S := hpolish
  have hborel' : BorelSpace S := ⟨hborel_eq⟩
  have hcm : TopologicalSpace.IsCompletelyMetrizableSpace S :=
    hpolish.toIsCompletelyMetrizableSpace
  let up := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let d₀ : MetricSpace S := up.toMetricSpace
  let : MetricSpace S := d₀
  have hcomplete₀ : CompleteSpace S := up.toCompleteSpace
  let dist₀ : S → S → ℝ := fun x y => dist x y
  have dist₀_self : ∀ x, dist₀ x x = 0 := fun x => dist_self x
  have dist₀_comm : ∀ x y, dist₀ x y = dist₀ y x := fun x y => dist_comm x y
  have dist₀_triangle : ∀ x y z, dist₀ x z ≤ dist₀ x y + dist₀ y z :=
    fun x y z => dist_triangle x y z
  have dist₀_nonneg : ∀ x y, 0 ≤ dist₀ x y := fun x y => dist_nonneg
  let dnew : S → S → ℝ := fun x y =>
    min 1 (dist₀ x y) + |(k x : ℝ) - (k y : ℝ)|
  have dnew_self : ∀ x, dnew x x = 0 := by
    intro x
    simp [dnew, dist₀_self]
  have dnew_comm : ∀ x y, dnew x y = dnew y x := by
    intro x y
    simp [dnew, dist₀_comm, abs_sub_comm]
  have dnew_triangle : ∀ x y z, dnew x z ≤ dnew x y + dnew y z := by
    intro x y z
    have hmin : min 1 (dist₀ x z) ≤ min 1 (dist₀ x y) + min 1 (dist₀ y z) := by
      rcases le_or_gt 1 (dist₀ x y) with ha | ha
      · have ha' : min 1 (dist₀ x y) = 1 := min_eq_left ha
        have hxz : min 1 (dist₀ x z) ≤ 1 := min_le_left _ _
        have hyz : 0 ≤ min 1 (dist₀ y z) := le_min (by norm_num) (dist₀_nonneg y z)
        linarith
      · rcases le_or_gt 1 (dist₀ y z) with hb | hb
        · have hb' : min 1 (dist₀ y z) = 1 := min_eq_left hb
          have hxz : min 1 (dist₀ x z) ≤ 1 := min_le_left _ _
          have hxy : 0 ≤ min 1 (dist₀ x y) := le_min (by norm_num) (dist₀_nonneg x y)
          linarith
        · have ha' : min 1 (dist₀ x y) = dist₀ x y := min_eq_right ha.le
          have hb' : min 1 (dist₀ y z) = dist₀ y z := min_eq_right hb.le
          have hxz : min 1 (dist₀ x z) ≤ dist₀ x z := min_le_right _ _
          have htri := dist₀_triangle x y z
          linarith
    have habs : |(k x : ℝ) - (k z : ℝ)| ≤
        |(k x : ℝ) - (k y : ℝ)| + |(k y : ℝ) - (k z : ℝ)| := abs_sub_le _ _ _
    dsimp [dnew]
    linarith
  have dnew_eq_zero : ∀ x y, dnew x y = 0 → x = y := by
    intro x y hxy
    have hmin0 : min 1 (dist₀ x y) = 0 := by
      have hnonneg_abs : 0 ≤ |(k x : ℝ) - (k y : ℝ)| := abs_nonneg _
      have hnonneg_min : 0 ≤ min 1 (dist₀ x y) := le_min (by norm_num) (dist₀_nonneg x y)
      have hsum : min 1 (dist₀ x y) + |(k x : ℝ) - (k y : ℝ)| = 0 := hxy
      linarith
    have hd₀0 : dist₀ x y = 0 := by
      by_contra hne
      have hpos : 0 < dist₀ x y := lt_of_le_of_ne (dist₀_nonneg x y) (Ne.symm hne)
      have : 0 < min 1 (dist₀ x y) := lt_min (by norm_num) hpos
      linarith
    exact dist_eq_zero.mp hd₀0
  have hH : ∀ s : Set S, IsOpen s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, dnew x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hx
      rw [Metric.isOpen_iff] at hs
      obtain ⟨δ, hδpos, hsub⟩ := hs x hx
      refine ⟨min δ 1, lt_min hδpos one_pos, ?_⟩
      intro y hxy
      apply hsub
      rw [Metric.mem_ball]
      have hdist : dist₀ x y < δ :=
        old_dist_lt_of_new_dist_lt (abs_nonneg ((k x : ℝ) - (k y : ℝ))) hxy
      have hdist' : dist₀ y x < δ := by rwa [dist₀_comm]
      exact hdist'
    · intro hs
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨ε, hεpos, hεs⟩ := hs x hx
      have hopen_pre : IsOpen (k ⁻¹' {k x}) :=
        (isOpen_discrete {k x}).preimage hk_cont
      rw [Metric.isOpen_iff] at hopen_pre
      obtain ⟨δ₁, hδ₁pos, hδ₁sub⟩ := hopen_pre x (Set.mem_preimage.mpr rfl)
      refine ⟨min δ₁ ε, lt_min hδ₁pos hεpos, ?_⟩
      intro y hy
      have hy_lt : dist₀ y x < min δ₁ ε := by
        have h := Metric.mem_ball.mp hy
        simpa [dist₀] using h
      have hball₁ : y ∈ Metric.ball x δ₁ := by
        rw [Metric.mem_ball]
        exact hy_lt.trans_le (min_le_left _ _)
      have hky : k y = k x := by
        have := hδ₁sub hball₁
        simpa using this
      have hdist_lt : dist₀ x y < ε := by
        have h1 : dist₀ x y < min δ₁ ε := by
          rwa [dist₀_comm] at hy_lt
        exact h1.trans_le (min_le_right _ _)
      have hmin_lt : min 1 (dist₀ x y) < ε :=
        (min_le_right 1 (dist₀ x y)).trans_lt hdist_lt
      apply hεs y
      dsimp [dnew]
      rw [hky]
      simp [hmin_lt]
  let d : MetricSpace S :=
    MetricSpace.ofDistTopology dnew dnew_self dnew_comm dnew_triangle hH dnew_eq_zero
  have hborn : ∀ s : Set S, @Bornology.IsBounded S b s ↔
      @Bornology.IsBounded S d.toPseudoMetricSpace.toBornology s := by
    intro s
    let : MetricSpace S := d
    constructor
    · intro hs
      obtain ⟨n, hsub⟩ := LocalizedSpace.exists_subset_seq hs
      rw [Metric.isBounded_iff]
      refine ⟨1 + (n : ℝ), ?_⟩
      intro x hx y hy
      have hkx : (k x : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hk_le (hsub hx)
      have hky : (k y : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hk_le (hsub hy)
      have hkx0 : (0 : ℝ) ≤ (k x : ℝ) := Nat.cast_nonneg _
      have hky0 : (0 : ℝ) ≤ (k y : ℝ) := Nat.cast_nonneg _
      have hmin : min 1 (dist₀ x y) ≤ 1 := min_le_left _ _
      have habs : |(k x : ℝ) - (k y : ℝ)| ≤ (n : ℝ) := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      change dnew x y ≤ 1 + (n : ℝ)
      dsimp [dnew]
      linarith
    · intro hs
      by_cases hne : s.Nonempty
      · rcases hne with ⟨x₀, hx₀⟩
        rw [Metric.isBounded_iff] at hs
        obtain ⟨C, hC⟩ := hs
        let N : ℕ := Nat.ceil ((k x₀ : ℝ) + C)
        have hsub : s ⊆ LocalizedSpace.seq S N := by
          intro x hx
          have hd_le : dnew x x₀ ≤ C := hC hx hx₀
          have hmin0 : 0 ≤ min 1 (dist₀ x x₀) := le_min (by norm_num) (dist₀_nonneg x x₀)
          have habs : |(k x : ℝ) - (k x₀ : ℝ)| ≤ C := by
            dsimp [dnew] at hd_le
            linarith
          have hkx : (k x : ℝ) ≤ (k x₀ : ℝ) + C := by
            have := (abs_le.mp habs).2
            linarith
          have hkxN : (k x : ℝ) ≤ (N : ℝ) := hkx.trans (Nat.le_ceil _)
          have hkNat : k x ≤ N := by exact_mod_cast hkxN
          exact LocalizedSpace.monotone_seq hkNat (hk_mem x)
        exact (LocalizedSpace.isBounded_seq N).subset hsub
      · have hs_empty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        rw [hs_empty]
        exact Bornology.isBounded_empty
  have hcomplete_d : @CompleteSpace S d.toUniformSpace := by
    let : MetricSpace S := d
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    have hu_eps : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        @dist S d.toPseudoMetricSpace.toDist (u m) (u n) < ε := by
      exact Metric.cauchySeq_iff.mp hu
    have hu₀ : @CauchySeq S ℕ d₀.toUniformSpace _ u := by
      let : MetricSpace S := d₀
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu_eps (min ε 1) (lt_min hε one_pos)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hlt : dnew (u m) (u n) < min ε 1 := hN m hm n hn
      exact old_dist_lt_of_new_dist_lt (abs_nonneg _) hlt
    obtain ⟨a, ha⟩ := by
      let : MetricSpace S := d₀
      have : CompleteSpace S := hcomplete₀
      exact cauchySeq_tendsto_of_complete hu₀
    exact ⟨a, ha⟩
  have hsecond_d : @SecondCountableTopology S d.toUniformSpace.toTopologicalSpace := by
    exact hpolish.toSecondCountableTopology
  have hborel_d : @BorelSpace S d.toUniformSpace.toTopologicalSpace ‹MeasurableSpace S› := by
    exact ⟨hborel_eq⟩
  have hrep : MetricSpace.replaceBornology (B := b) d hborn = d :=
    @MetricSpace.replaceBornology_eq S d b hborn
  refine ⟨MetricSpace.replaceBornology (B := b) d hborn, rfl, ?_⟩
  rw [hrep]
  exact ⟨hcomplete_d, hsecond_d, hborel_d⟩

end Kallenberg.Internal.ParticleSystems.CompatibleMetric
