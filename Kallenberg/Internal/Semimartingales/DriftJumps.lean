/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.LevyProcesses.JumpSets
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
import Kallenberg.PointProcesses.MarkedDefinitions
import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
import Kallenberg.Internal.Discounted.PointCompensator
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.Semimartingales.JumpWindows
import Kallenberg.Internal.Semimartingales.AtomLevels
import Kallenberg.Internal.Semimartingales.ShellSums
import Kallenberg.Internal.Semimartingales.MartingaleJumpTruncation
import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
import Kallenberg.Internal.BrownianCalculus.MarkedCompensators

/-! # Auxiliary results: Mean at a site and diffuse criterion

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.LevyProcesses

universe u

namespace Kallenberg.Internal.Semimartingales.DriftJumps

noncomputable section

private lemma isCadlag_pi_euclidean {d : ℕ} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, IsCadlag fun t ↦ f t i) : IsCadlag f :=
  (isCadlag_pi hf).continuous_comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

private noncomputable def bandFn (d : ℕ) (r : ℝ) (i : Fin d)
    (z : JumpVector (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1 then z.val i else 0

private lemma measurable_bandFn (d : ℕ) (r : ℝ) (i : Fin d) :
    Measurable (bandFn d r i) := by
  have hcoord : Measurable fun z : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ z.val i :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp JumpVector.measurable_val
  have hset : MeasurableSet {z : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1} := by
    have hnorm : Measurable fun z : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖z.val‖ :=
      measurable_norm.comp JumpVector.measurable_val
    have : {z : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1} =
        (fun z : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖z.val‖) ⁻¹' Set.Ioc r 1 := rfl
    rw [this]
    exact hnorm measurableSet_Ioc
  have hEq : bandFn d r i =
      {z : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1}.indicator
        (fun z ↦ z.val i) := by
    funext z
    by_cases h : r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1
    · simp [bandFn, Set.indicator, h]
    · simp [bandFn, Set.indicator, h]
  rw [hEq]
  exact hcoord.indicator hset

private lemma isBounded_support_bandFn (d : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    Bornology.IsBounded (Function.support (bandFn d r i)) := by
  refine (Kallenberg.Internal.LevyProcesses.isBounded_setOf_lt_norm
    (E := EuclideanSpace ℝ (Fin d)) hr).subset ?_
  intro z hz
  by_contra h
  apply hz
  have hnot : ¬ (r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1) := fun hc => h hc.1
  simp [bandFn, hnot]

private lemma abs_bandFn_le_one (d : ℕ) (r : ℝ) (i : Fin d)
    (z : JumpVector (EuclideanSpace ℝ (Fin d))) :
    |bandFn d r i z| ≤ 1 := by
  unfold bandFn
  split_ifs with h
  · have h1 : |z.val i| ≤ ‖z.val‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z.val : EuclideanSpace ℝ (Fin d)) i
    linarith [h.2]
  · simp

private lemma dirac_prod_mem {E : Type*} [Zero E] [MeasurableSpace E]
    {C : Set (JumpVector E)} (hC : MeasurableSet C) (t : ℝ≥0) (v : JumpVector E) :
    (Measure.dirac ((t, v) : ℝ≥0 × JumpVector E)) ({t} ×ˢ C) =
      C.indicator (fun _ ↦ (1 : ℝ≥0∞)) v := by
  rw [Measure.dirac_apply' _ ((measurableSet_singleton t).prod hC)]
  by_cases hv : v ∈ C
  · rw [Set.indicator_of_mem (show (t, v) ∈ ({t} ×ˢ C) from ⟨rfl, hv⟩),
      Set.indicator_of_mem hv]
    simp
  · rw [Set.indicator_of_notMem (show (t, v) ∉ ({t} ×ˢ C) from fun hp ↦ hv hp.2),
      Set.indicator_of_notMem hv]

private lemma dirac_prod_not_mem {E : Type*} [Zero E] [MeasurableSpace E]
    {C : Set (JumpVector E)} (hC : MeasurableSet C) (t : ℝ≥0) (v : JumpVector E) (s : ℝ≥0)
    (hst : s ≠ t) :
    (Measure.dirac ((s, v) : ℝ≥0 × JumpVector E)) ({t} ×ˢ C) = 0 := by
  rw [Measure.dirac_apply' _ ((measurableSet_singleton t).prod hC)]
  exact Set.indicator_of_notMem (fun hp ↦ hst hp.1) _

private lemma marksOver_jumpPointMeasure {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (t : ℝ≥0) :
    (jumpPointMeasure x).marksOver {t} =
      if h : 0 < t ∧ pathJump x t ≠ 0 then
        (Measure.dirac (⟨pathJump x t, h.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d))) :
          Measure (JumpVector (EuclideanSpace ℝ (Fin d))))
      else 0 := by
  classical
  ext C hC
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC]
  rw [jumpPointMeasure, Measure.sum_apply _ ((measurableSet_singleton t).prod hC)]
  split_ifs with h
  · let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x t, h.2⟩
    change (∑' s : {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0},
      (Measure.dirac ((s : ℝ≥0), (⟨pathJump x s, s.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d)))))
        ({t} ×ˢ C)) = (Measure.dirac v : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))) C
    rw [tsum_eq_single (⟨t, h⟩ : {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0})]
    · have h1 := dirac_prod_mem (E := EuclideanSpace ℝ (Fin d)) hC t v
      change (Measure.dirac ((t, v) : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ({t} ×ˢ C) =
        (Measure.dirac v : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))) C
      rw [h1, Measure.dirac_apply' _ hC]
      rfl
    · intro s hs
      have hne : (s : ℝ≥0) ≠ t := fun hst => hs (Subtype.ext hst)
      exact dirac_prod_not_mem (E := EuclideanSpace ℝ (Fin d)) hC t _ _ hne
  · rw [tsum_congr (g := fun _ ↦ (0 : ℝ≥0∞))]
    · simp
    · intro s
      have hne : (s : ℝ≥0) ≠ t := fun hst ↦ h ⟨hst ▸ s.2.1, hst ▸ s.2.2⟩
      exact dirac_prod_not_mem (E := EuclideanSpace ℝ (Fin d)) hC t _ _ hne

private lemma integral_marksOver_jumpPointMeasure_bandFn {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (i : Fin d) :
    ∫ z, bandFn d r i z ∂(jumpPointMeasure x).marksOver {t} =
      if r < ‖pathJump x t‖ ∧ ‖pathJump x t‖ ≤ 1 then (pathJump x t) i else 0 := by
  rw [marksOver_jumpPointMeasure]
  by_cases h : 0 < t ∧ pathJump x t ≠ 0
  · rw [dite_eq_left h]
    let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x t, h.2⟩
    change (∫ z, bandFn d r i z ∂(Measure.dirac v : Measure (JumpVector (EuclideanSpace ℝ (Fin d))))) =
      if r < ‖pathJump x t‖ ∧ ‖pathJump x t‖ ≤ 1 then (pathJump x t) i else 0
    rw [integral_dirac]
    change (if r < ‖pathJump x t‖ ∧ ‖pathJump x t‖ ≤ 1 then (pathJump x t) i else 0) = _
    rfl
  · rw [dite_eq_right h]
    have hnot : ¬ (r < ‖pathJump x t‖ ∧ ‖pathJump x t‖ ≤ 1) := by
      rintro ⟨hlt, -⟩
      have ht0 : t = 0 := by
        by_contra htne
        exact h ⟨pos_iff_ne_zero.2 htne, norm_pos_iff.1 (hr.trans hlt)⟩
      subst ht0
      rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq] at hlt
      simp only [norm_zero] at hlt
      linarith
    rw [integral_zero_measure, ite_eq_right hnot]

private lemma isCadlag_coord {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (i : Fin d) :
    IsCadlag fun t ↦ x t i :=
  hx.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma band_bound
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    {r : ℝ} (hr : 0 < r) (i : Fin d) :
    ∃ H : ℝ≥0 → Ω → ℝ,
      IsPredictableProcess 𝓕 P H ∧
      (∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω) ∧
      (∀ ω t, pathJump (fun s ↦ H s ω) t =
        ∫ z, bandFn d r i z ∂(ν ω).marksOver {t}) ∧
      ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ A s ω i - H s ω) t| ≤ r := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨Mpart, hMpart, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvs : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω) i :=
    fun i => (hMpart i).isSemimartingale
  obtain ⟨hXad, hXcad, -, hwin⟩ := Kallenberg.Internal.Semimartingales.JumpWindows.windows h𝓕 hXvs
  obtain ⟨-, -, hlarge⟩ := hwin (1 : ℝ) one_pos
  have hlarge' : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ largeJumpSum X t ω) ∧
      ∀ t, pathJump (fun s ↦ largeJumpSum X s ω) t =
        if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then pathJump (fun s ↦ X s ω) t else 0 := by
    filter_upwards [hlarge] with ω hω
    simp [Kallenberg.Internal.Semimartingales.JumpWindows.jumpSum_one X] at hω ⊢
    exact hω
  obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
  let f := bandFn d r i
  have hfm : Measurable f := measurable_bandFn d r i
  have hfb : Bornology.IsBounded (Function.support f) := isBounded_support_bandFn d hr i
  have hfbound : ∀ z, |f z| ≤ 1 := abs_bandFn_le_one d r i
  obtain ⟨hBadapt, hBvar, hBsigned, -, hbandjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band h𝓕 hξcomp hfm hfb hfbound
  let B : ℝ≥0 → Ω → ℝ := markedIntegral (fun _ _ z ↦ f z) ξ
  let H : ℝ≥0 → Ω → ℝ := markedIntegral (fun _ _ z ↦ f z) ν
  refine ⟨H, hBsigned.isPredictableProcess, ?_, ?_, ?_⟩
  · exact hBsigned.isCadlag_compensator
  · intro ω t
    have hb := hbandjump ν (by simp)
    exact hb ω t
  · -- the predictable cadlag version of A^i - H
    obtain ⟨A', hA'strong, hA'ind⟩ := hN.isPredictableProcess
    obtain ⟨H', hH'strong, hH'ind⟩ := hBsigned.isPredictableProcess
    let Pproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ A t ω i - H t ω
    let Pbase : ℝ≥0 → Ω → ℝ := fun t ω ↦ A' t ω - H' t ω
    have hPbase_strong : IsStronglyPredictable 𝓕 Pbase :=
      Kallenberg.Internal.Compensator.isStronglyPredictable_sub hA'strong hH'strong
    have hPbase_ind : Indistinguishable P Pproc Pbase := by
      filter_upwards [hA'ind, hH'ind] with ω hAω hHω t
      dsimp only [Pproc, Pbase, H, f]
      rw [hAω t, hHω t]
    have hBcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := hBsigned.isCadlag
    have hHcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω := hBsigned.isCadlag_compensator
    have hPbase_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Pbase t ω := by
      filter_upwards [hN.isCadlag_variation, hHcad, hA'ind, hH'ind] with ω hAω hHω hAeq hHeq
      have hA'cad : IsCadlag fun t ↦ A' t ω := by
        have hfun : (fun t ↦ A' t ω) = fun t ↦ A t ω i := funext fun t ↦ (hAeq t).symm
        rwa [hfun]
      have hH'cad : IsCadlag fun t ↦ H' t ω := by
        have hfun : (fun t ↦ H' t ω) = fun t ↦ H t ω := funext fun t ↦ (hHeq t).symm
        rwa [hfun]
      exact hA'cad.fun_sub hH'cad
    obtain ⟨B1, hB1ad, hB1cad_all, hB1ind⟩ :=
      Kallenberg.Internal.StochasticCalculus.exists_indistinguishable_of_ae h𝓕 hPbase_strong.stronglyAdapted
        (p := fun x ↦ IsCadlag x) IsCadlag.const hPbase_cad
    have hB1pred : IsStronglyPredictable 𝓕 B1 :=
      Kallenberg.Internal.Compensator.isStronglyPredictable_of_indistinguishable h𝓕 hPbase_strong hB1ind.symm
        fun ω ↦ (hB1cad_all ω).isRightContinuous
    have hB1eq : Indistinguishable P Pproc B1 := hPbase_ind.trans hB1ind
    -- the martingale argument and the predictable argument
    have hBHcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω - H t ω := by
      filter_upwards [hBcad, hHcad] with ω hBω hHω using hBω.fun_sub hHω
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ -(N t ω - B t ω + H t ω)
    have hNsub : IsLocalMartingale 𝓕 P fun t ω ↦ N t ω - (B t ω - H t ω) :=
      IsLocalMartingale.sub h𝓕 hN.isLocalMartingale hBsigned.isLocalMartingale
        (hN.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous)
        (hBHcad.mono fun ω hω ↦ hω.isRightContinuous)
    have hMlm : IsLocalMartingale 𝓕 P M := by
      have h1 := IsLocalMartingale.neg hNsub
      refine IsLocalMartingale.congr_indistinguishable h𝓕 h1 ?_
      exact Filter.Eventually.of_forall fun ω t ↦ by
        dsimp only [M]
        ring
    have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
      filter_upwards [hN.isCadlag_martingale, hBcad, hHcad] with ω hNω hBω hHω
      exact ((hNω.fun_sub hBω).fun_add hHω).fun_continuous_comp continuous_neg
    have hBjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ B s ω) t =
        if r < ‖pathJump (fun s ↦ X s ω) t‖ ∧ ‖pathJump (fun s ↦ X s ω) t‖ ≤ 1
        then (pathJump (fun s ↦ X s ω) t) i else 0 := by
      filter_upwards [hξeq] with ω hω t
      have h1 : pathJump (fun s ↦ B s ω) t = ∫ z, f z ∂(ξ ω).marksOver {t} := by
        have hb := hbandjump ξ (by simp)
        exact hb ω t
      rw [h1, hω, jumpMeasure, integral_marksOver_jumpPointMeasure_bandFn hr t i]
    have hrel : ∀ᵐ ω ∂P, ∀ t,
        pathJump (fun s ↦ B1 s ω) t - pathJump (fun s ↦ M s ω) t =
          pathJump (fun s ↦ (X s ω i - X 0 ω i - largeJumpSum X s ω i) - B s ω) t := by
      filter_upwards [hN.indistinguishable, hXcad, hlarge', hBcad, hHcad,
        hN.isCadlag_martingale, hN.isCadlag_variation, hB1eq]
        with ω hYeq hXcadω hlargeω hBω hHω hNω hAiω hB1ω
      intro t
      have hAicad : IsCadlag fun s ↦ A s ω i := hAiω
      have hXicad : IsCadlag fun s ↦ X s ω i := isCadlag_coord hXcadω i
      have hX0cad : IsCadlag fun s : ℝ≥0 ↦ X 0 ω i := IsCadlag.const
      obtain ⟨hlargecad, -⟩ := hlargeω
      have hlarge_icad : IsCadlag fun s ↦ largeJumpSum X s ω i := isCadlag_coord hlargecad i
      have hYicad : IsCadlag fun s ↦ X s ω i - X 0 ω i - largeJumpSum X s ω i :=
        (hXicad.fun_sub hX0cad).fun_sub hlarge_icad
      have hPcad : IsCadlag fun s ↦ A s ω i - H s ω := hAicad.fun_sub hHω
      have hNsumcad : IsCadlag fun s ↦ N s ω - B s ω + H s ω := (hNω.fun_sub hBω).fun_add hHω
      have hB1fun : (fun s ↦ B1 s ω) = fun s ↦ A s ω i - H s ω := by
        funext s
        rw [← hB1ω s]
      have hMneg : pathJump (fun s ↦ M s ω) t = - pathJump (fun s ↦ N s ω - B s ω + H s ω) t := by
        dsimp only [M]
        exact Kallenberg.Internal.Semimartingales.pathJump_fun_neg_of_isCadlag hNsumcad t
      have hsum : pathJump (fun s ↦ A s ω i - H s ω) t +
          pathJump (fun s ↦ N s ω - B s ω + H s ω) t =
          pathJump (fun s ↦ (X s ω i - X 0 ω i - largeJumpSum X s ω i) - B s ω) t := by
        have hEqfun : (fun s ↦ (A s ω i - H s ω) + (N s ω - B s ω + H s ω)) =
            fun s ↦ (X s ω i - X 0 ω i - largeJumpSum X s ω i) - B s ω := by
          funext s
          rw [hYeq s]
          ring
        rw [← Kallenberg.Internal.LevyProcesses.pathJump_add_of_isCadlag hPcad hNsumcad, hEqfun,
          Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag hYicad hBω]
      rw [hB1fun, hMneg]
      linarith [hsum]
    have hRbound : ∀ᵐ ω ∂P, ∀ t,
        |pathJump (fun s ↦ (X s ω i - X 0 ω i - largeJumpSum X s ω i) - B s ω) t| ≤ r := by
      filter_upwards [hXcad, hlarge', hBcad, hBjump] with ω hXcadω hlargeω hBω hBjumpω
      intro t
      have hXicad : IsCadlag fun s ↦ X s ω i := isCadlag_coord hXcadω i
      have hX0cad : IsCadlag fun s : ℝ≥0 ↦ X 0 ω i := IsCadlag.const
      obtain ⟨hlargecad, hlargejump⟩ := hlargeω
      have hlarge_icad : IsCadlag fun s ↦ largeJumpSum X s ω i := isCadlag_coord hlargecad i
      have hYicad : IsCadlag fun s ↦ X s ω i - X 0 ω i - largeJumpSum X s ω i :=
        (hXicad.fun_sub hX0cad).fun_sub hlarge_icad
      have hlarge_i_jump : pathJump (fun s ↦ largeJumpSum X s ω i) t =
          if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then (pathJump (fun s ↦ X s ω) t) i else 0 := by
        rw [← Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hlargecad t i, hlargejump t]
        by_cases h : 1 < ‖pathJump (fun s ↦ X s ω) t‖
        · simp [h, Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXcadω t i]
        · simp [h]
      have hY_jump : pathJump (fun s ↦ X s ω i - X 0 ω i - largeJumpSum X s ω i) t =
          pathJump (fun s ↦ X s ω i) t -
            (if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then (pathJump (fun s ↦ X s ω) t) i else 0) := by
        rw [Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag (hXicad.fun_sub hX0cad) hlarge_icad,
          Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag hXicad hX0cad,
          Kallenberg.Internal.Semimartingales.pathJump_const (X 0 ω i) t, sub_zero, hlarge_i_jump]
      have hXi_eq : pathJump (fun s ↦ X s ω i) t = (pathJump (fun s ↦ X s ω) t) i :=
        (Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXcadω t i).symm
      rw [Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag hYicad hBω,
        hY_jump, hBjumpω t, hXi_eq]
      let v := pathJump (fun s ↦ X s ω) t
      change |v i - (if 1 < ‖v‖ then v i else 0) - (if r < ‖v‖ ∧ ‖v‖ ≤ 1 then v i else 0)| ≤ r
      by_cases h1 : 1 < ‖v‖
      · have hn1 : ¬ (r < ‖v‖ ∧ ‖v‖ ≤ 1) := by intro hc; linarith [hc.2]
        have hzero : v i - (if 1 < ‖v‖ then v i else 0) - (if r < ‖v‖ ∧ ‖v‖ ≤ 1 then v i else 0) = 0 := by
          rw [ite_eq_left h1, ite_eq_right hn1]; ring
        rw [hzero, abs_zero]; exact hr.le
      · by_cases h2 : r < ‖v‖
        · have hle1 : ‖v‖ ≤ 1 := le_of_not_gt h1
          have hBcond : r < ‖v‖ ∧ ‖v‖ ≤ 1 := ⟨h2, hle1⟩
          have hzero : v i - (if 1 < ‖v‖ then v i else 0) - (if r < ‖v‖ ∧ ‖v‖ ≤ 1 then v i else 0) = 0 := by
            rw [ite_eq_right h1, ite_eq_left hBcond]; ring
          rw [hzero, abs_zero]; exact hr.le
        · have hle_r : ‖v‖ ≤ r := le_of_not_gt h2
          have hnB : ¬ (r < ‖v‖ ∧ ‖v‖ ≤ 1) := by intro hc; exact h2 hc.1
          have hsimp : v i - (if 1 < ‖v‖ then v i else 0) - (if r < ‖v‖ ∧ ‖v‖ ≤ 1 then v i else 0) = v i := by
            rw [ite_eq_right h1, ite_eq_right hnB]; ring
          rw [hsimp]
          have hle_v : |v i| ≤ ‖v‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          exact hle_v.trans hle_r
    have hbound_le : ∀ᵐ ω ∂P, ∀ t,
        pathJump (fun s ↦ B1 s ω) t - r ≤ pathJump (fun s ↦ M s ω) t := by
      filter_upwards [hrel, hRbound] with ω hrelω hRω
      intro t
      have h3 : pathJump (fun s ↦ B1 s ω) t - pathJump (fun s ↦ M s ω) t ≤ r := by
        rw [hrelω t]
        exact (abs_le.1 (hRω t)).2
      linarith
    have hbound_ge : ∀ᵐ ω ∂P, ∀ t,
        pathJump (fun s ↦ -B1 s ω) t - r ≤ pathJump (fun s ↦ -M s ω) t := by
      filter_upwards [hrel, hRbound, hMcad] with ω hrelω hRω hMcC
      intro t
      have h1 : pathJump (fun s ↦ -B1 s ω) t = - pathJump (fun s ↦ B1 s ω) t :=
        Kallenberg.Internal.Semimartingales.pathJump_fun_neg_of_isCadlag (hB1cad_all ω) t
      have h2 : pathJump (fun s ↦ -M s ω) t = - pathJump (fun s ↦ M s ω) t :=
        Kallenberg.Internal.Semimartingales.pathJump_fun_neg_of_isCadlag hMcC t
      have h3 : -r ≤ pathJump (fun s ↦ B1 s ω) t - pathJump (fun s ↦ M s ω) t := by
        rw [hrelω t]
        exact (abs_le.1 (hRω t)).1
      rw [h1, h2]
      linarith
    have hup := Kallenberg.Internal.Semimartingales.ae_forall_pathJump_le_of_isStronglyPredictable
      h𝓕 hB1pred hB1cad_all hMlm hMcad hr hbound_le
    have hdown := Kallenberg.Internal.Semimartingales.ae_forall_pathJump_le_of_isStronglyPredictable
      h𝓕 (B := fun t ω ↦ -B1 t ω) (StronglyMeasurable.neg hB1pred)
      (fun ω ↦ (hB1cad_all ω).fun_continuous_comp continuous_neg)
      (IsLocalMartingale.neg hMlm)
      (hMcad.mono fun ω hω ↦ hω.fun_continuous_comp continuous_neg)
      hr hbound_ge
    filter_upwards [hup, hdown, hB1eq, hN.isCadlag_variation, hHcad]
      with ω hupω hdownω hB1ω hAiω hHω t
    have hfun : (fun s ↦ B1 s ω) = fun s ↦ A s ω i - H s ω := by
      funext s
      rw [← hB1ω s]
    have h1 : pathJump (fun s ↦ A s ω i - H s ω) t ≤ r := by
      rw [← hfun]
      exact hupω t
    have h2 : -r ≤ pathJump (fun s ↦ A s ω i - H s ω) t := by
      have hfunneg : (fun s ↦ -B1 s ω) = fun s ↦ -(A s ω i - H s ω) := by
        funext s
        rw [show B1 s ω = A s ω i - H s ω from congrFun hfun s]
      have h3 := hdownω t
      rw [hfunneg, Kallenberg.Internal.Semimartingales.pathJump_fun_neg_of_isCadlag
        ((hAiω : IsCadlag fun s ↦ A s ω i).fun_sub hHω) t] at h3
      linarith
    exact abs_le.2 ⟨h2, h1⟩

private lemma siteMean_apply {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {t : ℝ≥0}
    (hfin : μ ({t} ×ˢ Set.univ) < ∞) (i : Fin d) :
    (μ.siteMean t) i =
      ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, x.val i
        ∂μ.marksOver {t} := by
  let E := EuclideanSpace ℝ (Fin d)
  let s : Set (JumpVector E) := {x | ‖x.val‖ ≤ 1}
  let κ := μ.marksOver {t}
  have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hs : MeasurableSet s := measurableSet_le hnorm measurable_const
  have hκuniv : κ Set.univ < ∞ := by
    rw [show κ Set.univ = μ ({t} ×ˢ Set.univ) from
      Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ MeasurableSet.univ]
    exact hfin
  have hval_meas : Measurable fun x : JumpVector E ↦ x.val := JumpVector.measurable_val
  have hint_one : Integrable (fun _ : JumpVector E => (1 : ℝ)) κ := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    show ∫⁻ x, ‖(1 : ℝ)‖ₑ ∂κ < ∞
    simpa using hκuniv
  have hint_vec : Integrable (s.indicator fun x : JumpVector E ↦ x.val) κ := by
    refine hint_one.mono' (hval_meas.indicator hs).stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      change ‖x.val‖ ≤ 1
      exact hx
    · simp [Set.indicator_of_notMem hx]
  have hcoord : ∀ j : Fin d, Integrable (fun x ↦ (s.indicator fun x : JumpVector E ↦ x.val) x j) κ :=
    fun j => hint_vec.eval_piLp j
  have hInt : ((∫ x, s.indicator (fun x : JumpVector E ↦ x.val) x ∂κ) i) =
      ∫ x, (s.indicator (fun x : JumpVector E ↦ x.val) x) i ∂κ :=
    eval_integral_piLp hcoord i
  have hind : (∫ x, (s.indicator (fun x : JumpVector E ↦ x.val) x) i ∂κ) =
      ∫ x in s, x.val i ∂κ := by
    have hfun : (fun x ↦ (s.indicator (fun x : JumpVector E ↦ x.val) x) i) =
        s.indicator (fun x : JumpVector E ↦ x.val i) := by
      funext x
      by_cases hx : x ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [hfun, integral_indicator hs]
  change (∫ x in s, x.val ∂κ) i = ∫ x in s, x.val i ∂κ
  rw [← integral_indicator hs]
  exact hInt.trans hind

private lemma drift_eq_of_band_bounds
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hAcad : ∀ i, ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω i)
    (hνle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1)
    (H : ℕ → Fin d → ℝ≥0 → Ω → ℝ)
    (hHcad : ∀ n i, ∀ᵐ ω ∂P, IsCadlag fun t ↦ H n i t ω)
    (hHjump : ∀ n i ω t, pathJump (fun s ↦ H n i s ω) t =
      ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂(ν ω).marksOver {t})
    (hAbound : ∀ n i, ∀ᵐ ω ∂P, ∀ t,
      |pathJump (fun s ↦ A s ω i - H n i s ω) t| ≤ 1 / ((n : ℝ) + 1)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin d,
      pathJump (fun s ↦ A s ω i) t = ((ν ω).siteMean t) i := by
  have hcomb : ∀ p : ℕ × Fin d, ∀ᵐ ω ∂P,
      IsCadlag (fun t ↦ H p.1 p.2 t ω) ∧
      IsCadlag (fun t ↦ A t ω p.2) ∧
      (∀ t, |pathJump (fun s ↦ A s ω p.2 - H p.1 p.2 s ω) t| ≤ 1 / ((p.1 : ℝ) + 1)) ∧
      (∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1) := by
    intro p
    filter_upwards [hHcad p.1 p.2, hAcad p.2, hAbound p.1 p.2, hνle]
      with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  filter_upwards [ae_all_iff.2 hcomb] with ω hω
  intro t i
  let κ := (ν ω).marksOver {t}
  let s : Set (JumpVector (EuclideanSpace ℝ (Fin d))) := {x | ‖x.val‖ ≤ 1}
  let g : JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ := fun z => s.indicator (fun z => z.val i) z
  have hAicad : IsCadlag fun s ↦ A s ω i := (hω (0, i)).2.1
  have hνt : ν ω ({t} ×ˢ Set.univ) ≤ 1 := (hω (0, i)).2.2.2 t
  have hfin : ν ω ({t} ×ˢ Set.univ) < ∞ := lt_of_le_of_lt hνt (by norm_num)
  have hκuniv : κ Set.univ < ∞ := by
    rw [show κ Set.univ = ν ω ({t} ×ˢ Set.univ) from
      Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (ν ω) MeasurableSet.univ]
    exact hfin
  have hstep : ∀ n : ℕ,
      |pathJump (fun s ↦ A s ω i) t - ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ| ≤
        1 / ((n : ℝ) + 1) := by
    intro n
    have hHcad_n : IsCadlag fun s ↦ H n i s ω := (hω (n, i)).1
    have hbd := (hω (n, i)).2.2.1 t
    have hsub := Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag hAicad hHcad_n t
    have hHj := hHjump n i ω t
    change |pathJump (fun s ↦ A s ω i - H n i s ω) t| ≤ 1 / ((n : ℝ) + 1) at hbd
    rw [hsub, hHj] at hbd
    exact hbd
  have hpt : ∀ᵐ z ∂κ,
      Tendsto (fun n : ℕ => bandFn d (1 / ((n : ℝ) + 1)) i z) atTop (𝓝 (g z)) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz1 : ‖z.val‖ ≤ 1
    · have hpos : 0 < ‖z.val‖ := norm_pos_iff.2 z.2
      have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ‖z.val‖ :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hpos)
      have hgz : g z = z.val i := by simp [g, s, hz1]
      rw [hgz]
      refine Tendsto.congr' ?_ (tendsto_const_nhds (x := z.val i))
      filter_upwards [hev] with n hn
      change z.val i = (if 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ 1 then z.val i else 0)
      rw [ite_eq_left ⟨hn, hz1⟩]
    · have hz1' : ¬ ‖z.val‖ ≤ 1 := hz1
      have hconst : ∀ n : ℕ, bandFn d (1 / ((n : ℝ) + 1)) i z = 0 := fun n ↦ by
        change (if 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ 1 then z.val i else 0) = 0
        rw [ite_eq_right (fun hc => hz1' hc.2)]
      have hgz : g z = 0 := by simp [g, s, hz1']
      rw [hgz]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards with n
      exact (hconst n).symm
  have hint_one : Integrable (fun _ : JumpVector (EuclideanSpace ℝ (Fin d)) => (1 : ℝ)) κ := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    show ∫⁻ x, ‖(1 : ℝ)‖ₑ ∂κ < ∞
    simpa using hκuniv
  have hlim_int : Tendsto (fun n : ℕ => ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ)
      atTop (𝓝 (∫ z, g z ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (fun n => (measurable_bandFn d _ i).aestronglyMeasurable)
      hint_one (fun n => ?_) hpt
    filter_upwards with z
    simpa only [Real.norm_eq_abs] using abs_bandFn_le_one d (1 / ((n : ℝ) + 1)) i z
  have hdiff : Tendsto (fun n : ℕ =>
      pathJump (fun s ↦ A s ω i) t - ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ)
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hzero
    simpa only [Real.norm_eq_abs] using hstep n
  have hsum : Tendsto (fun n : ℕ =>
      (pathJump (fun s ↦ A s ω i) t - ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ) +
        ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ) atTop
      (𝓝 (0 + ∫ z, g z ∂κ)) := hdiff.add hlim_int
  have hsum' : Tendsto (fun n : ℕ =>
      (pathJump (fun s ↦ A s ω i) t - ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ) +
        ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂κ) atTop
      (𝓝 (pathJump (fun s ↦ A s ω i) t)) := by
    simpa only [sub_add_cancel] using (tendsto_const_nhds (x := pathJump (fun s ↦ A s ω i) t))
  have heq := tendsto_nhds_unique hsum' hsum
  have hsite : (∫ z, g z ∂κ) = ((ν ω).siteMean t) i := by
    have hs : MeasurableSet s := measurableSet_le
      (measurable_norm.comp JumpVector.measurable_val) measurable_const
    have hg_int : (∫ z, g z ∂κ) = ∫ x in s, x.val i ∂κ := by
      dsimp only [g]
      rw [integral_indicator hs]
    rw [hg_int]
    exact (siteMean_apply hfin i).symm
  rw [← hsite]
  simpa using heq

open Classical in
private lemma markedLIntegral_timeGraph
    {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    {τ : Ω → WithTop ℝ≥0} (μ : Ω → Measure (ℝ≥0 × K)) (ω : Ω) :
    markedLIntegral (fun t ω' _ ↦ if (t, ω') ∈ timeGraph τ then (1 : ℝ≥0∞) else 0) μ ω =
      μ ω {p : ℝ≥0 × K | τ ω = (p.1 : WithTop ℝ≥0)} := by
  classical
  unfold markedLIntegral
  rw [show (fun p : ℝ≥0 × K ↦ (if (p.1, ω) ∈ timeGraph τ then (1 : ℝ≥0∞) else 0)) =
      (fun p : ℝ≥0 × K ↦ if τ ω = (p.1 : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) from by
    funext p
    by_cases h : τ ω = (p.1 : WithTop ℝ≥0)
    · have hmem : (p.1, ω) ∈ timeGraph τ := h
      rw [ite_eq_left hmem, ite_eq_left h]
    · have hmem : (p.1, ω) ∉ timeGraph τ := h
      rw [ite_eq_right hmem, ite_eq_right h]]
  by_cases htop : τ ω = ⊤
  · have hfun : (fun p : ℝ≥0 × K ↦ if τ ω = (p.1 : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) =
        fun _ ↦ 0 := by
      funext p
      rw [htop]
      exact ite_eq_right WithTop.top_ne_coe
    have hset : {p : ℝ≥0 × K | τ ω = (p.1 : WithTop ℝ≥0)} = ∅ := by
      rw [htop]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact WithTop.top_ne_coe
    rw [hfun, lintegral_zero, hset, measure_empty]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
    have hfun : (fun p : ℝ≥0 × K ↦ if τ ω = (p.1 : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) =
        ({t} ×ˢ Set.univ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p.1 = t
      · have hcond : τ ω = (p.1 : WithTop ℝ≥0) := by rw [hp, ← ht]
        rw [ite_eq_left hcond, Set.indicator_of_mem (by simp [hp])]
      · have hcond : ¬ (τ ω = (p.1 : WithTop ℝ≥0)) := by
          intro h
          exact hp (WithTop.coe_eq_coe.1 (ht.trans h)).symm
        rw [ite_eq_right hcond, Set.indicator_of_notMem (by simp [hp])]
    have hset : {p : ℝ≥0 × K | τ ω = (p.1 : WithTop ℝ≥0)} = {t} ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · intro h
        exact (WithTop.coe_eq_coe.1 (ht.trans h)).symm
      · intro hp
        rw [hp, ← ht]
    rw [hfun]
    have hlint : (∫⁻ p : ℝ≥0 × K, ({t} ×ˢ Set.univ).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ ω) =
        μ ω ({t} ×ˢ Set.univ) :=
      lintegral_indicator_one ((measurableSet_singleton t).prod MeasurableSet.univ)
    rw [hlint, hset]

private lemma ae_measure_singleton_eq_zero_of_isQuasiLeftContinuous
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hql : ∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) = 0 := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨Mpart, hMpart, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvs : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω) i :=
    fun i => (hMpart i).isSemimartingale
  obtain ⟨-, hXcad, -, -⟩ := Kallenberg.Internal.Semimartingales.JumpWindows.windows h𝓕 hXvs
  have hql_fst : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst := by
    intro τ hτ
    have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ t : ℝ≥0,
        τ ω = (t : WithTop ℝ≥0) → pathJump (fun s ↦ X s ω i) t = 0 :=
      ae_all_iff.2 fun i => hql i τ hτ
    filter_upwards [hcoord, hξeq, hXcad] with ω hj hξω hXω t ht
    have hvec : pathJump (fun s ↦ X s ω) t = 0 := by
      by_contra hne
      have hex : ∃ i : Fin d, (pathJump (fun s ↦ X s ω) t) i ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (PiLp.ext fun i => h i)
      obtain ⟨i, hi⟩ := hex
      have hzero := hj i t ht
      rw [← Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXω t i] at hzero
      exact hi hzero
    have hξzero : ξ ω ({t} ×ˢ Set.univ) = 0 := by
      rw [hξω, jumpMeasure]
      by_contra hne
      have hS : MeasurableSet ({t} ×ˢ Set.univ :
          Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
        (measurableSet_singleton t).prod MeasurableSet.univ
      obtain ⟨s, v, hs, hv, hmem⟩ := (jumpPointMeasure_ne_zero_iff hXω hS).1 hne
      obtain rfl : s = t := hmem.1
      exact v.2 (hv.symm.trans hvec)
    rw [Measure.fst_apply (measurableSet_singleton t)]
    have hpre : Prod.fst ⁻¹' ({t} : Set ℝ≥0) =
        ({t} ×ˢ Set.univ : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) := by
      ext p; simp
    rw [hpre]
    exact hξzero
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_measure_singleton_prod_eq_zero h𝓕 hξcomp hql_fst

private lemma isQuasiLeftContinuous_of_ae_measure_singleton_eq_zero
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hνzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) = 0) :
    ∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨Mpart, hMpart, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvs : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω) i :=
    fun i => (hMpart i).isSemimartingale
  obtain ⟨-, hXcad, -, -⟩ := Kallenberg.Internal.Semimartingales.JumpWindows.windows h𝓕 hXvs
  intro i τ hτ
  classical
  let V : ℝ≥0 → Ω → JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun t ω _ ↦ if (t, ω) ∈ timeGraph τ then 1 else 0
  have hVpred : IsPredictableOnMarks 𝓕 V := by
    unfold IsPredictableOnMarks
    have hG : MeasurableSet[𝓕.predictable] (timeGraph τ) :=
      Kallenberg.Internal.Semimartingales.measurableSet_predictable_timeGraph h𝓕 hτ
    have hconst : Measurable[𝓕.predictable] (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ≥0∞)) := measurable_const
    have hind : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦
        if p ∈ timeGraph τ then (1 : ℝ≥0∞) else 0 :=
      hconst.indicator hG
    have hfst : Measurable[𝓕.predictable.prod inferInstance, 𝓕.predictable]
        (Prod.fst : (ℝ≥0 × Ω) × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ≥0 × Ω) :=
      measurable_fst
    have hcomp := hind.comp hfst
    simpa [V, Function.comp_def] using hcomp
  have hlin := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure
    h𝓕 hξcomp hVpred
  have hνint : ∫⁻ ω, markedLIntegral V ν ω ∂P = 0 := by
    have hν0 : ∀ᵐ ω ∂P, markedLIntegral V ν ω = 0 := by
      filter_upwards [hνzero] with ω hω
      rw [show markedLIntegral V ν ω = ν ω {p : ℝ≥0 × (JumpVector (EuclideanSpace ℝ (Fin d))) |
          τ ω = (p.1 : WithTop ℝ≥0)} from by
        dsimp only [V]
        exact markedLIntegral_timeGraph (τ := τ) ν ω]
      by_cases htop : τ ω = ⊤
      · rw [show {p : ℝ≥0 × (JumpVector (EuclideanSpace ℝ (Fin d))) |
            τ ω = (p.1 : WithTop ℝ≥0)} = ∅ from by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [htop]
          exact WithTop.top_ne_coe]
        exact measure_empty
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [show {p : ℝ≥0 × (JumpVector (EuclideanSpace ℝ (Fin d))) |
            τ ω = (p.1 : WithTop ℝ≥0)} = {t} ×ˢ Set.univ from by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
          constructor
          · intro h
            exact (WithTop.coe_eq_coe.1 (ht.trans h)).symm
          · intro hp
            rw [hp, ← ht]]
        exact hω t
    calc ∫⁻ ω, markedLIntegral V ν ω ∂P = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hν0
      _ = 0 := lintegral_zero
  have hξint : ∫⁻ ω, markedLIntegral V ξ ω ∂P = 0 := hlin.trans hνint
  have hξzero : ∀ᵐ ω ∂P, markedLIntegral V ξ ω = 0 :=
    (lintegral_eq_zero_iff'
      (Kallenberg.Internal.Discounted.measurable_markedLIntegral hξcomp.source hVpred).aemeasurable).1 hξint
  have hξsing : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) →
      ξ ω ({t} ×ˢ Set.univ) = 0 := by
    filter_upwards [hξzero] with ω hω t ht
    rw [show markedLIntegral V ξ ω = ξ ω {p : ℝ≥0 × (JumpVector (EuclideanSpace ℝ (Fin d))) |
        τ ω = (p.1 : WithTop ℝ≥0)} from by
      dsimp only [V]
      exact markedLIntegral_timeGraph (τ := τ) ξ ω] at hω
    have hsub : ({t} ×ˢ Set.univ : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ⊆
        {p : ℝ≥0 × (JumpVector (EuclideanSpace ℝ (Fin d))) | τ ω = (p.1 : WithTop ℝ≥0)} := by
      intro p hp
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hp
      subst hp
      exact ht
    exact measure_mono_null hsub hω
  filter_upwards [hξsing, hξeq, hXcad] with ω hsing hξω hXω t ht
  by_contra hne
  have hne_vec : pathJump (fun s ↦ X s ω) t ≠ 0 := by
    intro h0
    apply hne
    rw [← Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXω t i, h0]
    rfl
  have htpos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := le_antisymm (not_lt.1 hle) zero_le
    subst ht0
    apply hne
    rw [← Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXω 0 i,
      Kallenberg.Internal.LevyProcesses.pathJump_zero_eq]
    rfl
  let v : JumpVector (EuclideanSpace ℝ (Fin d)) :=
    ⟨pathJump (fun s ↦ X s ω) t, hne_vec⟩
  have hmeasure_ne : jumpMeasure X ω ({t} ×ˢ Set.univ) ≠ 0 := by
    rw [jumpMeasure]
    exact (jumpPointMeasure_ne_zero_iff hXω ((measurableSet_singleton t).prod MeasurableSet.univ)).2
      ⟨t, v, htpos, rfl, ⟨rfl, trivial⟩⟩
  rw [hξω] at hsing
  exact hmeasure_ne (hsing t ht)

private lemma ae_isCadlag_of_isLocalCharacteristics
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := by
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω i := by
    intro i
    obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
    exact hN.isCadlag_variation
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  exact isCadlag_pi_euclidean hω

private lemma continuous_of_isQuasiLeftContinuous
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hdrift : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ A s ω) t = (ν ω).siteMean t)
    (hql : ∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
  have hνzero := ae_measure_singleton_eq_zero_of_isQuasiLeftContinuous h𝓕 hX hql
  have hAcad := ae_isCadlag_of_isLocalCharacteristics hX
  filter_upwards [hdrift, hνzero, hAcad] with ω hdr hνz hcad
  refine Kallenberg.Internal.LevyProcesses.continuous_of_isCadlag_of_pathJump_eq_zero hcad ?_
  intro t
  rw [hdr t]
  have hmarks : (ν ω).marksOver {t} = 0 := by
    ext C hC
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (ν ω) hC]
    exact measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hνz t)
  simp [MeasureTheory.Measure.siteMean, hmarks]

/-- For local characteristics `(ν, C, A)` in a complete right-continuous filtration, almost surely
for all `t` the jump of `A` at `t` is the small-jump first moment `∫_{|x| ≤ 1} x ν({t} × dx)`. The
semi-martingale is quasi-left-continuous in every coordinate if and only if, almost surely for all
`t` together, `ν` has zero mass at time `t`. In this case `A` has almost surely continuous paths. -/
theorem drift
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    (∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ A s ω) t = (ν ω).siteMean t) ∧
      ((∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) ↔ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) = 0) ∧
        ((∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) → ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨Mpart, hMpart, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvs : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω) i :=
    fun i => (hMpart i).isSemimartingale
  have hξpp : IsMarkedPointProcess ξ P :=
    Kallenberg.Internal.Semimartingales.JumpWindows.point hXvs hξcomp.source.measurable hξeq
  have hνle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1 :=
    (Kallenberg.Internal.Semimartingales.AtomLevels.times h𝓕 hξcomp hξpp).2
  have hAcad_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω i := by
    intro i
    obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
    exact hN.isCadlag_variation
  have hH : ∀ n : ℕ, ∀ i : Fin d, ∃ H : ℝ≥0 → Ω → ℝ,
      IsPredictableProcess 𝓕 P H ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω) ∧
      (∀ ω t, pathJump (fun s ↦ H s ω) t =
        ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂(ν ω).marksOver {t}) ∧
      ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ A s ω i - H s ω) t| ≤ 1 / ((n : ℝ) + 1) := by
    intro n i
    have hr : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact band_bound h𝓕 hX hr i
  choose H hHspec using hH
  have hHcad : ∀ n i, ∀ᵐ ω ∂P, IsCadlag fun t ↦ H n i t ω := fun n i => (hHspec n i).2.1
  have hHjump : ∀ n i ω t, pathJump (fun s ↦ H n i s ω) t =
      ∫ z, bandFn d (1 / ((n : ℝ) + 1)) i z ∂(ν ω).marksOver {t} :=
    fun n i => (hHspec n i).2.2.1
  have hHbnd : ∀ n i, ∀ᵐ ω ∂P, ∀ t,
      |pathJump (fun s ↦ A s ω i - H n i s ω) t| ≤ 1 / ((n : ℝ) + 1) :=
    fun n i => (hHspec n i).2.2.2
  have hAcoord := drift_eq_of_band_bounds hAcad_coord hνle H hHcad hHjump hHbnd
  have hAcad := ae_isCadlag_of_isLocalCharacteristics hX
  have hdrift : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ A s ω) t = (ν ω).siteMean t := by
    filter_upwards [hAcoord, hAcad] with ω hcoord hcad
    intro t
    refine PiLp.ext fun i => ?_
    rw [Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hcad t i]
    exact hcoord t i
  have hiff : (∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) ↔
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) = 0 :=
    ⟨fun hql => ae_measure_singleton_eq_zero_of_isQuasiLeftContinuous h𝓕 hX hql,
      fun hν => isQuasiLeftContinuous_of_ae_measure_singleton_eq_zero h𝓕 hX hν⟩
  exact ⟨hdrift, hiff, fun hql => continuous_of_isQuasiLeftContinuous h𝓕 hX hdrift hql⟩

end

end Kallenberg.Internal.Semimartingales.DriftJumps

namespace Kallenberg.Internal.Semimartingales

/-- For local characteristics `(ν, C, A)` in a complete right-continuous filtration, almost surely
for all `t` the jump of `A` at `t` is the small-jump first moment `∫_{|x| ≤ 1} x ν({t} × dx)`. The
semi-martingale is quasi-left-continuous in every coordinate if and only if, almost surely for all
`t` together, `ν` has zero mass at time `t`. In this case `A` has almost surely continuous paths. -/
theorem IsLocalCharacteristics_pathJump_drift_and_isQuasiLeftContinuous_iff
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    (∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ A s ω) t = (ν ω).siteMean t) ∧
      ((∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) ↔ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) = 0) ∧
        ((∀ i, IsQuasiLeftContinuous 𝓕 P fun t ω ↦ X t ω i) → ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) :=
  DriftJumps.drift h𝓕 hX

end Kallenberg.Internal.Semimartingales
