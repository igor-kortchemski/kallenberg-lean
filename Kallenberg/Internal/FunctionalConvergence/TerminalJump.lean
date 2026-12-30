/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.CutSets
import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Sharp endpoint counterexample

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The step path with values `0`, `1`, `2` on `[0, 3/4)`, `[3/4, 1)`, `[1, ∞)`. -/
private noncomputable def terminalStep (r : ℝ≥0) : ℝ :=
  if r < (3 / 4 : ℝ≥0) then 0 else if r < 1 then 1 else 2

private lemma terminalStep_zero : terminalStep 0 = 0 := by
  simp [terminalStep]

private lemma terminalStep_eq_zero {r : ℝ≥0} (hr : r < (3 / 4 : ℝ≥0)) : terminalStep r = 0 := by
  simp [terminalStep, hr]

private lemma terminalStep_eq_one {r : ℝ≥0} (hr1 : (3 / 4 : ℝ≥0) ≤ r) (hr2 : r < 1) :
    terminalStep r = 1 := by
  simp [terminalStep, not_lt.mpr hr1, hr2]

private lemma terminalStep_eq_two {r : ℝ≥0} (hr : 1 ≤ r) : terminalStep r = 2 := by
  have h1 : ¬ r < (3 / 4 : ℝ≥0) := by
    intro hlt
    have hlt1 : r < 1 := hlt.trans (by norm_num)
    exact (not_lt.mpr hr) hlt1
  simp [terminalStep, h1, not_lt.mpr hr]

private lemma terminalStep_isRightContinuous : IsRightContinuous terminalStep := by
  intro a
  rcases lt_trichotomy a (3 / 4 : ℝ≥0) with ha | rfl | ha
  · have hev : terminalStep =ᶠ[𝓝[>] a] fun _ => terminalStep a := by
      filter_upwards [Ioo_mem_nhdsGT (a := (3 / 4 : ℝ≥0)) ha] with r hr
      rw [terminalStep_eq_zero hr.2, terminalStep_eq_zero ha]
    exact tendsto_nhds_of_eventually_eq hev
  · have hlt : (3 / 4 : ℝ≥0) < 1 := by norm_num
    have hev : terminalStep =ᶠ[𝓝[>] (3 / 4 : ℝ≥0)] fun _ => terminalStep (3 / 4 : ℝ≥0) := by
      filter_upwards [Ioo_mem_nhdsGT (a := 1) hlt] with r hr
      rw [terminalStep_eq_one hr.1.le hr.2, terminalStep_eq_one le_rfl hlt]
    exact tendsto_nhds_of_eventually_eq hev
  · rcases lt_trichotomy a (1 : ℝ≥0) with ha1 | rfl | ha1
    · have hev : terminalStep =ᶠ[𝓝[>] a] fun _ => terminalStep a := by
        filter_upwards [Ioo_mem_nhdsGT (a := 1) ha1] with r hr
        rw [terminalStep_eq_one (ha.le.trans hr.1.le) hr.2, terminalStep_eq_one ha.le ha1]
      exact tendsto_nhds_of_eventually_eq hev
    · have hlt : (1 : ℝ≥0) < 2 := by norm_num
      have hev : terminalStep =ᶠ[𝓝[>] (1 : ℝ≥0)] fun _ => terminalStep (1 : ℝ≥0) := by
        filter_upwards [Ioo_mem_nhdsGT (a := 2) hlt] with r hr
        rw [terminalStep_eq_two hr.1.le, terminalStep_eq_two le_rfl]
      exact tendsto_nhds_of_eventually_eq hev
    · have hev : terminalStep =ᶠ[𝓝[>] a] fun _ => terminalStep a := by
        filter_upwards [Ioo_mem_nhdsGT (a := a + 1) (lt_add_one a)] with r hr
        rw [terminalStep_eq_two (ha1.le.trans hr.1.le), terminalStep_eq_two ha1.le]
      exact tendsto_nhds_of_eventually_eq hev

private lemma terminalStep_leftLim_exists (a : ℝ≥0) :
    ∃ l, Tendsto terminalStep (𝓝[<] a) (𝓝 l) := by
  by_cases ha0 : a = 0
  · subst a
    refine ⟨0, ?_⟩
    rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ from nhdsLT_eq_bot_iff.mpr (Or.inl (fun _ => zero_le))]
    exact tendsto_bot
  · have hpos : 0 < a := pos_iff_ne_zero.mpr ha0
    rcases le_or_gt a (3 / 4 : ℝ≥0) with ha34 | ha34
    · refine ⟨0, ?_⟩
      have hev : terminalStep =ᶠ[𝓝[<] a] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
        exact terminalStep_eq_zero (hr.2.trans_le ha34)
      exact tendsto_nhds_of_eventually_eq hev
    · rcases le_or_gt a 1 with ha1 | ha1
      · refine ⟨1, ?_⟩
        have hev : terminalStep =ᶠ[𝓝[<] a] fun _ => 1 := by
          filter_upwards [Ioo_mem_nhdsLT ha34] with r hr
          exact terminalStep_eq_one hr.1.le (hr.2.trans_le ha1)
        exact tendsto_nhds_of_eventually_eq hev
      · refine ⟨2, ?_⟩
        have hev : terminalStep =ᶠ[𝓝[<] a] fun _ => 2 := by
          filter_upwards [Ioo_mem_nhdsLT ha1] with r hr
          exact terminalStep_eq_two hr.1.le
        exact tendsto_nhds_of_eventually_eq hev

private lemma terminalStep_isCadlag : IsCadlag terminalStep :=
  ⟨terminalStep_isRightContinuous, terminalStep_leftLim_exists⟩

private lemma leftLim_terminalStep_eq_zero {s : ℝ≥0} (hs : s ≤ (3 / 4 : ℝ≥0)) :
    Function.leftLim terminalStep s = 0 := by
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot (f := terminalStep) (a := 0) (fun _ => bot_le)]
    exact terminalStep_zero
  · have hpos : 0 < s := pos_iff_ne_zero.mpr hs0
    have hne : (𝓝[<] s).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos hpos
    have htend : Tendsto terminalStep (𝓝[<] s) (𝓝 0) := by
      have hev : terminalStep =ᶠ[𝓝[<] s] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact terminalStep_eq_zero (hr.trans_le hs)
      exact tendsto_nhds_of_eventually_eq hev
    exact leftLim_eq_of_tendsto (h := hne) htend

private lemma leftLim_terminalStep_eq_one {s : ℝ≥0} (hs0 : (3 / 4 : ℝ≥0) < s) (hs1 : s ≤ 1) :
    Function.leftLim terminalStep s = 1 := by
  have hpos : 0 < s := (by norm_num : (0 : ℝ≥0) < 3 / 4).trans hs0
  have hne : (𝓝[<] s).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos hpos
  have htend : Tendsto terminalStep (𝓝[<] s) (𝓝 1) := by
    have hev : terminalStep =ᶠ[𝓝[<] s] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhdsLT hs0] with r hr
      exact terminalStep_eq_one hr.1.le (hr.2.trans_le hs1)
    exact tendsto_nhds_of_eventually_eq hev
  exact leftLim_eq_of_tendsto (h := hne) htend

private lemma edist_leftLim_terminalStep_le_one {s : ℝ≥0} (hs : s ≤ 1) :
    edist (Function.leftLim terminalStep s) (terminalStep s) ≤ 1 := by
  rcases le_or_gt s (3 / 4 : ℝ≥0) with hs34 | hs34
  · rw [leftLim_terminalStep_eq_zero hs34]
    rcases lt_or_eq_of_le hs34 with hlt | rfl
    · rw [terminalStep_eq_zero hlt]
      simp
    · have h34 : (3 / 4 : ℝ≥0) < 1 := by norm_num
      rw [terminalStep_eq_one le_rfl h34]
      norm_num [edist_dist, Real.dist_eq]
  · rw [leftLim_terminalStep_eq_one hs34 hs]
    rcases lt_or_eq_of_le hs with hlt | rfl
    · rw [terminalStep_eq_one hs34.le hlt]
      simp
    · rw [terminalStep_eq_two le_rfl]
      norm_num [edist_dist, Real.dist_eq]

private lemma iSup_edist_leftLim_terminalStep_le_one :
    (⨆ s ∈ Set.Iic (1 : ℝ≥0), edist (Function.leftLim terminalStep s) (terminalStep s)) ≤ 1 := by
  refine iSup₂_le fun s hs => ?_
  exact edist_leftLim_terminalStep_le_one hs

private lemma terminalStep_quiet :
    CutSets.Quiet terminalStep (1 : ℝ≥0) {0, (3 / 4 : ℝ≥0)} 0 := by
  intro r s hr hs hsep
  have h3 : (3 / 4 : ℝ≥0) ≤ r ↔ (3 / 4 : ℝ≥0) ≤ s := hsep (3 / 4) (by simp)
  have hlt : r < (3 / 4 : ℝ≥0) ↔ s < (3 / 4 : ℝ≥0) := by
    simp only [← not_le, h3]
  by_cases hr34 : r < (3 / 4 : ℝ≥0)
  · have hs34 : s < (3 / 4 : ℝ≥0) := hlt.mp hr34
    rw [terminalStep_eq_zero hr34, terminalStep_eq_zero hs34]
    simp
  · have hs34 : ¬ s < (3 / 4 : ℝ≥0) := hlt.not.mp hr34
    rw [terminalStep_eq_one (not_lt.mp hr34) hr, terminalStep_eq_one (not_lt.mp hs34) hs]
    simp

private lemma terminalStep_fits :
    CutSets.Fits (1 : ℝ≥0) (1 / 2 : ℝ) {0, (3 / 4 : ℝ≥0)} := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> norm_num
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (lt_irrefl (0 : ℝ≥0) hab).elim
    · norm_num
    · norm_num at hab
    · exact (lt_irrefl ((3 / 4 : ℝ≥0)) hab).elim

private lemma modifiedModulus_terminalStep :
    modifiedModulus terminalStep (1 : ℝ≥0) (1 / 2) = 0 := by
  have h := CutSets.bound (x := terminalStep) (t := (1 : ℝ≥0)) (h := (1 / 2 : ℝ)) (b := 0)
    terminalStep_fits terminalStep_quiet
  exact le_antisymm h bot_le

private lemma two_le_modulusOfContinuityOn_terminalStep :
    (2 : ℝ≥0∞) ≤ modulusOfContinuityOn (Set.Iic (1 : ℝ≥0)) terminalStep (1 / 2) := by
  have h := edist_le_modulusOfContinuityOn (K := Set.Iic (1 : ℝ≥0)) (x := terminalStep)
    (s := (1 / 2 : ℝ≥0)) (t := (1 : ℝ≥0)) (h := (1 / 2 : ℝ))
    (by simp) (by simp) (by rw [NNReal.dist_eq]; norm_num)
  have hval : edist (terminalStep (1 / 2 : ℝ≥0)) (terminalStep (1 : ℝ≥0)) = (2 : ℝ≥0∞) := by
    rw [terminalStep_eq_zero (by norm_num), terminalStep_eq_two le_rfl]
    norm_num [edist_dist, Real.dist_eq]
  rwa [hval] at h

/-- A counterexample for the upper bound `w_t (x, h) ≤ 2 w̃_t (x, h) + J` in the setting of
[kallenberg2021], Chapter 23, formula (12), without a restriction on jumps at the terminal time. The
real càdlàg path with successive values `0, 1, 2` and jumps at `3/4` and `1` has
`2 w̃_t (x, h) + J < w_t (x, h)` for `t = 1` and `h = 1/2`, where `J` is the supremum of the jump
sizes up to and including `t`. -/
theorem exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn :
    ∃ (x : CadlagMap ℝ≥0 ℝ) (t : ℝ≥0) (h : ℝ), 0 < t ∧ 0 < h ∧
      2 * modifiedModulus x t h + ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) < modulusOfContinuityOn (Set.Iic t) x h := by
  refine ⟨⟨terminalStep, terminalStep_isCadlag⟩, 1, 1 / 2, by norm_num, by norm_num, ?_⟩
  have hmm : modifiedModulus terminalStep (1 : ℝ≥0) (1 / 2) = 0 := modifiedModulus_terminalStep
  have hsup : (⨆ s ∈ Set.Iic (1 : ℝ≥0), edist (Function.leftLim terminalStep s) (terminalStep s)) ≤ 1 :=
    iSup_edist_leftLim_terminalStep_le_one
  have hmod : (2 : ℝ≥0∞) ≤ modulusOfContinuityOn (Set.Iic (1 : ℝ≥0)) terminalStep (1 / 2) :=
    two_le_modulusOfContinuityOn_terminalStep
  have hlt : (2 * modifiedModulus terminalStep (1 : ℝ≥0) (1 / 2) +
      ⨆ s ∈ Set.Iic (1 : ℝ≥0), edist (Function.leftLim terminalStep s) (terminalStep s)) ≤ 1 := by
    rw [hmm]
    simpa using hsup
  exact lt_of_le_of_lt hlt (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hmod)

end Kallenberg.Internal.FunctionalConvergence
