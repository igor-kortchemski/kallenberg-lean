/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks

/-! # Auxiliary results

Convergence in C(T,S) by a dense set of times and the modulus of continuity.

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousPathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Lemma 23.1: let `T` be locally compact and `A` dense in `T`. Then `x_i → y` in
`C(T, S)`, locally uniformly, iff (i) `x_i t → y t` for every `t ∈ A`, and (ii)
`limsup_i w_K (x_i, h) → 0` as `h → 0`, for every compact `K`. The book has sequences, and separable
and complete spaces; neither is needed. -/
theorem tendsto_continuousMap_iff_modulusOfContinuityOn {ι T S : Type*} [PseudoMetricSpace T] [LocallyCompactSpace T]
    [PseudoMetricSpace S] {l : Filter ι} {A : Set T} (hA : Dense A) {x : ι → C(T, S)} {y : C(T, S)} :
    Tendsto x l (𝓝 y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ K : Set T, IsCompact K → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn K (x i) h) l) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro t _
      exact ((continuous_eval_const t).tendsto y).comp hx
    · intro K hK
      have hD : Tendsto (fun i ↦ ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0) :=
        (tendsto_continuousMap_iff_iSup_edist.mp hx) K hK
      have hlimsup_le : ∀ h : ℝ,
          limsup (fun i ↦ modulusOfContinuityOn K (x i) h) l ≤ modulusOfContinuityOn K y h := by
        intro h
        refine ENNReal.le_of_forall_pos_le_add ?_
        intro ε hε _
        have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
        have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos hε0 (by norm_num)
        have hev : ∀ᶠ i in l, (⨆ t ∈ K, edist (x i t) (y t)) < (ε : ℝ≥0∞) / 2 :=
          hD.eventually (Iio_mem_nhds hhalf)
        have hle : ∀ᶠ i in l,
            modulusOfContinuityOn K (x i) h ≤ modulusOfContinuityOn K y h + (ε : ℝ≥0∞) := by
          filter_upwards [hev] with i hi
          have hmul : 2 * (⨆ t ∈ K, edist (x i t) (y t)) ≤ (ε : ℝ≥0∞) := by
            calc
              2 * (⨆ t ∈ K, edist (x i t) (y t))
                  ≤ 2 * ((ε : ℝ≥0∞) / 2) := mul_le_mul_right hi.le 2
              _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
          exact (modulusOfContinuityOn_le_add K (x i) y h).trans
            (add_le_add_right hmul (modulusOfContinuityOn K y h))
        exact limsup_le_of_le (by isBoundedDefault) hle
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_modulusOfContinuityOn hK y.continuous.continuousOn)
        (fun _ => bot_le) hlimsup_le
  · rintro ⟨hA_tendsto, hmod⟩
    rw [tendsto_continuousMap_iff_iSup_edist]
    intro K hK
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · rw [hεtop]
      filter_upwards with i
      exact le_top
    · let δ : ℝ≥0∞ := ε / 4
      have hδpos : 0 < δ := ENNReal.div_pos hε.ne' (by norm_num)
      have h3δ : 3 * δ ≤ ε := by
        calc
          3 * δ ≤ 4 * δ := mul_le_mul_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) δ
        _ = ε := by
             dsimp [δ]
             exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      obtain ⟨K', hK'compact, hKK'⟩ := exists_compact_superset hK
      obtain ⟨ρ, hρpos, hρK'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKK'
      have hev_lim : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          limsup (fun i ↦ modulusOfContinuityOn K' (x i) h) l < δ :=
        (hmod K' hK'compact).eventually (Iio_mem_nhds hδpos)
      have hev_y : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          modulusOfContinuityOn K' y h < δ :=
        (tendsto_modulusOfContinuityOn hK'compact y.continuous.continuousOn).eventually
          (Iio_mem_nhds hδpos)
      have hev_h : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < ρ := Ioo_mem_nhdsGT hρpos
      obtain ⟨h, hmem⟩ := (hev_h.and (hev_lim.and hev_y)).exists
      rcases hmem with ⟨⟨hhpos, hhρ⟩, ⟨hlim_lt, hy_lt⟩⟩
      have hA_near : ∀ t ∈ K, ∃ a ∈ A, dist t a < h := by
        intro t _
        obtain ⟨a, haA, hta⟩ :=
          hA.exists_mem_open isOpen_ball (⟨t, mem_ball_self hhpos⟩ : (ball t h).Nonempty)
        exact ⟨a, haA, by rwa [mem_ball, dist_comm] at hta⟩
      have hKU : K ⊆ ⋃ a : A, ball (a : T) h := by
        intro t ht
        obtain ⟨a, haA, hta⟩ := hA_near t ht
        exact Set.mem_iUnion.mpr ⟨⟨a, haA⟩, mem_ball.mpr hta⟩
      obtain ⟨s, hKs⟩ := hK.elim_finite_subcover (fun a : A ↦ ball (a : T) h)
        (fun _ ↦ isOpen_ball) hKU
      have hev_x : ∀ᶠ i in l, ∀ a ∈ s, edist (x i (a : T)) (y (a : T)) < δ := by
        rw [Filter.eventually_all_finset]
        intro a _
        exact (EMetric.tendsto_nhds.mp (hA_tendsto (a : T) a.2)) δ hδpos
      have hev_mod : ∀ᶠ i in l, modulusOfContinuityOn K' (x i) h < δ :=
        eventually_lt_of_limsup_lt hlim_lt
      filter_upwards [hev_mod, hev_x] with i hmod_i hx_i
      refine iSup₂_le fun t ht => ?_
      have htin : t ∈ ⋃ a ∈ s, ball (a : T) h := hKs ht
      simp only [Set.mem_iUnion] at htin
      obtain ⟨a, has, hta⟩ := htin
      have hdist_ta : dist t (a : T) < h := mem_ball.mp hta
      have hdist_ta_le : dist t (a : T) ≤ h := hdist_ta.le
      have hdist_at_le : dist (a : T) t ≤ h := by rwa [dist_comm]
      have htK' : t ∈ K' := interior_subset (hKK' ht)
      have ha_cthick : (a : T) ∈ cthickening ρ K :=
        thickening_subset_cthickening ρ K (mem_thickening_iff.mpr ⟨t, ht, by
          rw [dist_comm]
          exact lt_trans hdist_ta hhρ⟩)
      have haK' : (a : T) ∈ K' := interior_subset (hρK' ha_cthick)
      have h1 : edist (x i t) (x i (a : T)) ≤ modulusOfContinuityOn K' (x i) h :=
        edist_le_modulusOfContinuityOn htK' haK' hdist_ta_le
      have h2 : edist (x i (a : T)) (y (a : T)) < δ := hx_i a has
      have h3 : edist (y (a : T)) (y t) ≤ modulusOfContinuityOn K' y h :=
        edist_le_modulusOfContinuityOn haK' htK' hdist_at_le
      have hsum : edist (x i t) (y t) < δ + δ + δ := by
        calc
          edist (x i t) (y t)
              ≤ edist (x i t) (x i (a : T)) + edist (x i (a : T)) (y (a : T)) +
                  edist (y (a : T)) (y t) := edist_triangle4 _ _ _ _
          _ < δ + δ + δ := ENNReal.add_lt_add
                (ENNReal.add_lt_add (lt_of_le_of_lt h1 hmod_i) h2)
                (lt_of_le_of_lt h3 hy_lt)
      refine (le_of_lt hsum).trans ?_
      have h3eq : δ + δ + δ = 3 * δ := by
        rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, two_mul, one_mul, add_assoc]
      rw [h3eq]
      exact h3δ

end Kallenberg.Internal.FunctionalConvergence
