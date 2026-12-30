/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.CutoffPair
public import Kallenberg.Internal.Semimartingales.JumpTail
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.TraceMax
import Kallenberg.Internal.LevyProcesses.EuclideanLine
import Kallenberg.Internal.LevyProcesses.JumpIntegrals
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
import Kallenberg.Internal.Semimartingales.PathJumps
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
import Kallenberg.Internal.Discounted.PointCompensator

/-! # Auxiliary results: Stopped increasing comparison

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

namespace IncreasingTail

open Kallenberg.Internal.LevyProcesses

private lemma norm_toEuclideanOne_eq_abs (x : ℝ) : ‖toEuclideanOne x‖ = |x| := by
  rw [norm_toEuclideanOne, Real.norm_eq_abs]

private lemma integral_jumpPointMeasure_Ioc_eq_sum_exists
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} :
    ∃ F : Finset (Set.Ioc s t),
      (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc s t},
        p.2.val 0 ∂jumpPointMeasure (fun u => toEuclideanOne (x u)))
      = ∑ u ∈ F, pathJump x (u : ℝ≥0) := by
  classical
  let xE : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun u => toEuclideanOne (x u)
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
    jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc s t}
  have hA : MeasurableSet A :=
    (measurableSet_jumpsAbove (EuclideanSpace ℝ (Fin 1)) r).inter
      (measurable_fst measurableSet_Ioc)
  let S : Set ℝ≥0 := {u | u ≤ t ∧ r ≤ |pathJump x u|}
  have hSfin : S.Finite := by
    have h := finite_setOf_le_norm_pathJump hx t hr
    simpa [S, Real.norm_eq_abs] using h
  let q : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0} → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) :=
    fun u => ((u : ℝ≥0), ⟨pathJump xE u, u.2.2⟩)
  let T : Set {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0} :=
    {u | (u : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump xE u‖}
  have hTsub : T ⊆ Subtype.val ⁻¹' S := by
    intro u hu
    refine ⟨hu.1.2, ?_⟩
    have hnorm : ‖pathJump xE (u : ℝ≥0)‖ = |pathJump x (u : ℝ≥0)| := by
      dsimp [xE]
      rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
    rw [← hnorm]
    exact hu.2.le
  have hTfin : T.Finite :=
    (hSfin.preimage_embedding ⟨Subtype.val, Subtype.val_injective⟩).subset hTsub
  let Fset : Set (Set.Ioc s t) := {v | r < |pathJump x (v : ℝ≥0)|}
  have hFfin : Fset.Finite :=
    (hSfin.preimage_embedding ⟨Subtype.val, Subtype.val_injective⟩).subset (by
      intro v hv
      exact ⟨v.2.2, le_of_lt hv⟩)
  let sumF : Finset (Set.Ioc s t) := hFfin.toFinset
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ :=
    A.indicator (fun p => p.2.val 0)
  have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin 1) => v 0) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hf_meas : Measurable f :=
    (hcoord.comp (measurable_jump_val (E := EuclideanSpace ℝ (Fin 1)))).indicator hA
  have hf_nonneg_enorm : Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => ‖f p‖ₑ) :=
    measurable_enorm.comp hf_meas
  have hf_zero : ∀ u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0}, u ∉ T → f (q u) = 0 := by
    intro u hu
    by_cases hmem : q u ∈ A
    · exfalso
      apply hu
      refine ⟨hmem.2, ?_⟩
      exact hmem.1
    · change A.indicator (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val 0) (q u) = 0
      exact Set.indicator_of_notMem hmem _
  have hint : Integrable f (jumpPointMeasure xE) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    change ∫⁻ p, ‖f p‖ₑ ∂jumpPointMeasure xE < ∞
    rw [lintegral_jumpPointMeasure hf_nonneg_enorm]
    rw [tsum_eq_sum (s := hTfin.toFinset) (fun u hu => by
      have h0 : f (q u) = 0 := hf_zero u (by simpa using hu)
      change ‖f (q u)‖ₑ = 0
      rw [h0]
      simp)]
    exact ENNReal.sum_lt_top.mpr fun u _ => enorm_lt_top
  have hintInt : ∫ p, f p ∂jumpPointMeasure xE =
      ∑' u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0}, f (q u) := by
    rw [jumpPointMeasure, integral_sum_measure hint]
    exact tsum_congr fun u => integral_dirac f (q u)
  have hsum_eq : ∑' u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0}, f (q u) = ∑ u ∈ hTfin.toFinset, f (q u) :=
    tsum_eq_sum (s := hTfin.toFinset) (fun u hu => hf_zero u (by simpa using hu))
  have hf_q : ∀ u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0}, u ∈ hTfin.toFinset → f (q u) = pathJump x (u : ℝ≥0) := by
    intro u hu
    have huT : u ∈ T := by simpa using hu
    have hmemA : q u ∈ A := by
      refine ⟨?_, huT.1⟩
      exact huT.2
    have hcoord0 : (q u).2.val 0 = pathJump x (u : ℝ≥0) := by
      change pathJump xE (u : ℝ≥0) 0 = _
      dsimp [xE]
      rw [pathJump_toEuclideanOne hx, toEuclideanOne_apply]
    change A.indicator (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val 0) (q u) = pathJump x (u : ℝ≥0)
    rw [Set.indicator_of_mem hmemA, hcoord0]
  have hcalc : (∫ p in A, p.2.val 0 ∂jumpPointMeasure xE) =
      ∑ u ∈ hTfin.toFinset, pathJump x (u : ℝ≥0) := by
    rw [← integral_indicator hA]
    change ∫ p, f p ∂jumpPointMeasure xE = _
    rw [hintInt, hsum_eq]
    refine Finset.sum_congr rfl fun u hu => hf_q u hu
  have hsum_bij : (∑ u ∈ hTfin.toFinset, pathJump x (u : ℝ≥0)) =
      ∑ v ∈ sumF, pathJump x (v : ℝ≥0) := by
    refine Finset.sum_bij
      (fun u hu => ⟨(u : ℝ≥0), (by simpa using hu : u ∈ T).1⟩)
      ?_ ?_ ?_ ?_
    · intro u hu
      have huT : u ∈ T := by simpa using hu
      dsimp [sumF]
      rw [Set.Finite.mem_toFinset]
      change r < |pathJump x (u : ℝ≥0)|
      have hnorm : ‖pathJump xE (u : ℝ≥0)‖ = |pathJump x (u : ℝ≥0)| := by
        dsimp [xE]
        rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
      rw [← hnorm]
      exact huT.2
    · intro u1 hu1 u2 hu2 heq
      apply Subtype.ext
      exact congrArg (fun v : Set.Ioc s t => (v : ℝ≥0)) heq
    · intro v hv
      dsimp [sumF] at hv
      rw [Set.Finite.mem_toFinset] at hv
      change r < |pathJump x (v : ℝ≥0)| at hv
      have hvIoc : (v : ℝ≥0) ∈ Set.Ioc s t := v.2
      have hpos : 0 < (v : ℝ≥0) := lt_of_le_of_lt (show (0 : ℝ≥0) ≤ s from zero_le) hvIoc.1
      have hnonzero : pathJump xE (v : ℝ≥0) ≠ 0 := by
        intro h0
        have hnorm : ‖pathJump xE (v : ℝ≥0)‖ = |pathJump x (v : ℝ≥0)| := by
          dsimp [xE]
          rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
        rw [h0, norm_zero] at hnorm
        rw [← hnorm] at hv
        linarith
      let u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0} := ⟨(v : ℝ≥0), hpos, hnonzero⟩
      have huT : u ∈ T := by
        refine ⟨hvIoc, ?_⟩
        change r < ‖pathJump xE (v : ℝ≥0)‖
        have hnorm : ‖pathJump xE (v : ℝ≥0)‖ = |pathJump x (v : ℝ≥0)| := by
          dsimp [xE]
          rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
        rw [hnorm]
        exact hv
      refine ⟨u, by simpa [u] using huT, ?_⟩
      exact Subtype.ext rfl
    · intro u hu
      rfl
  refine ⟨sumF, ?_⟩
  change (∫ p in A, p.2.val 0 ∂jumpPointMeasure xE) = _
  rw [hcalc, hsum_bij]

private lemma isCadlag_toEuclideanOne {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    IsCadlag (fun u => toEuclideanOne (x u)) :=
  hx.continuous_comp continuous_toEuclideanOne

private lemma big_sub_eq_sum
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ F : Finset (Set.Ioc s t),
      (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 -
      (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r s ()).ofLp 0
      = ∑ u ∈ F, pathJump x (u : ℝ≥0) := by
  classical
  let E := EuclideanSpace ℝ (Fin 1)
  let xE : ℝ≥0 → E := fun u => toEuclideanOne (x u)
  have hxE : IsCadlag xE := isCadlag_toEuclideanOne hx
  let μ := jumpPointMeasure xE
  let A0 : ℝ≥0 → Set (ℝ≥0 × JumpVector E) :=
    fun u => jumpsAbove E r ∩ {p | p.1 ∈ Set.Ioc 0 u}
  have hA0meas (u : ℝ≥0) : MeasurableSet (A0 u) :=
    (measurableSet_jumpsAbove E r).inter (measurable_fst measurableSet_Ioc)
  have hInt (u : ℝ≥0) : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (A0 u) μ :=
    integrableOn_jumpsAbove_inter_Ioc (isPointMeasure_jumpPointMeasure hxE) hr u
  have hbig_eq (u : ℝ≥0) :
      (JumpWindows.jumpSum (fun v _ => toEuclideanOne (x v)) r u ()).ofLp 0 =
        ∫ p in A0 u, p.2.val 0 ∂μ := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have h1 : JumpWindows.jumpSum (fun v _ => toEuclideanOne (x v)) r u () =
        ∫ p in A0 u, p.2.val ∂μ := by
      simp [JumpWindows.jumpSum, jumpMeasure, A0, xE, μ, E]
    rw [h1]
    exact (ContinuousLinearMap.integral_comp_comm L (hInt u)).symm
  have hsub : A0 s ⊆ A0 t := by
    intro p hp
    exact ⟨hp.1, ⟨hp.2.1, hp.2.2.trans hst⟩⟩
  have hdiff_vec : (∫ p in A0 t, p.2.val ∂μ) - (∫ p in A0 s, p.2.val ∂μ)
      = ∫ p in A0 t \ A0 s, p.2.val ∂μ := by
    exact (setIntegral_sdiff (f := fun p : ℝ≥0 × JumpVector E => p.2.val)
      (hA0meas s) (hInt t) hsub).symm
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hdiff0 : (∫ p in A0 t, p.2.val 0 ∂μ) - (∫ p in A0 s, p.2.val 0 ∂μ)
      = ∫ p in A0 t \ A0 s, p.2.val 0 ∂μ := by
    have h1 : L (∫ p in A0 t, p.2.val ∂μ) = ∫ p in A0 t, p.2.val 0 ∂μ :=
      (ContinuousLinearMap.integral_comp_comm L (hInt t)).symm
    have h2 : L (∫ p in A0 s, p.2.val ∂μ) = ∫ p in A0 s, p.2.val 0 ∂μ :=
      (ContinuousLinearMap.integral_comp_comm L (hInt s)).symm
    have hInt_diff : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (A0 t \ A0 s) μ :=
      (hInt t).mono_set Set.sdiff_subset
    have h3 : L (∫ p in A0 t \ A0 s, p.2.val ∂μ) = ∫ p in A0 t \ A0 s, p.2.val 0 ∂μ :=
      (ContinuousLinearMap.integral_comp_comm L hInt_diff).symm
    have h := congrArg L hdiff_vec
    simpa [map_sub, h1, h2, h3] using h
  have hset : A0 t \ A0 s =
      jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc s t} := by
    ext p
    simp only [A0, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h, h0, ht⟩, hns⟩
      refine ⟨h, ?_, ht⟩
      by_contra hle
      exact hns ⟨h, h0, le_of_not_gt hle⟩
    · rintro ⟨h, hst', ht⟩
      refine ⟨⟨h, lt_of_le_of_lt (show (0 : ℝ≥0) ≤ s from bot_le) hst', ht⟩, ?_⟩
      rintro ⟨-, h0, hs⟩
      exact not_lt_of_ge hs hst'
  have hdiff0' : (∫ p in A0 t, p.2.val 0 ∂μ) - (∫ p in A0 s, p.2.val 0 ∂μ)
      = ∫ p in jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc s t},
          p.2.val 0 ∂μ := by
    rw [hdiff0, hset]
  obtain ⟨F, hF⟩ := integral_jumpPointMeasure_Ioc_eq_sum_exists hx hr
  refine ⟨F, ?_⟩
  rw [hbig_eq t, hbig_eq s, hdiff0']
  exact hF

private lemma big_coord_eq_zero_of_forall_not_gt
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ} {t : ℝ≥0}
    (h : ∀ u ∈ Set.Ioc 0 t, ¬ r < |pathJump x u|) :
    (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 = 0 := by
  classical
  let xE : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun u => toEuclideanOne (x u)
  have hxE : IsCadlag xE := isCadlag_toEuclideanOne hx
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
    jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}
  have hA : MeasurableSet A :=
    (measurableSet_jumpsAbove (EuclideanSpace ℝ (Fin 1)) r).inter
      (measurable_fst measurableSet_Ioc)
  have hzero : jumpPointMeasure xE A = 0 := by
    rw [jumpPointMeasure_apply hxE hA]
    have hempty : {u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0} |
        ((u : ℝ≥0), (⟨pathJump xE u, u.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin 1)))) ∈ A} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨habove, htime⟩
      have hnorm : ‖pathJump xE (u : ℝ≥0)‖ = |pathJump x (u : ℝ≥0)| := by
        dsimp [xE]
        rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
      have hlt : r < |pathJump x (u : ℝ≥0)| := by
        have h1 : r < ‖(⟨pathJump xE (u : ℝ≥0), u.2.2⟩ :
            JumpVector (EuclideanSpace ℝ (Fin 1))).val‖ := habove
        rw [← hnorm]
        simpa using h1
      exact h (u : ℝ≥0) htime hlt
    rw [hempty]
    simp
  have hbig : JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r t () =
      ∫ p in A, p.2.val ∂jumpPointMeasure xE := by
    simp [JumpWindows.jumpSum, jumpMeasure, A, xE]
  have hint0 : ∫ p in A, p.2.val ∂jumpPointMeasure xE = 0 := by
    rw [Measure.restrict_eq_zero.2 hzero]
    simp
  rw [hbig, hint0]
  simp

private lemma big_coord_eq_ite_of_no_jumps_before
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) {s : ℝ≥0} (hs : 0 < s)
    (h : ∀ u ∈ Set.Ioc 0 s, u ≠ s → ¬ r < |pathJump x u|) :
    (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r s ()).ofLp 0 =
      if r < |pathJump x s| then pathJump x s else 0 := by
  classical
  by_cases hsel : r < |pathJump x s|
  · rw [show (if r < |pathJump x s| then pathJump x s else (0 : ℝ)) = pathJump x s from ite_eq_left hsel]
    let xE : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun u => toEuclideanOne (x u)
    have hxE : IsCadlag xE := isCadlag_toEuclideanOne hx
    have hne : pathJump xE s ≠ 0 := by
      intro h0
      have hnorm : ‖pathJump xE s‖ = |pathJump x s| := by
        dsimp [xE]
        rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
      rw [h0, norm_zero] at hnorm
      linarith
    let qs : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) :=
      ((s, ⟨pathJump xE s, hne⟩) : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))
    let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
      jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 s}
    have hqsmem : qs ∈ A := by
      refine ⟨?_, ?_⟩
      · change r < ‖pathJump xE s‖
        have hnorm : ‖pathJump xE s‖ = |pathJump x s| := by
          dsimp [xE]
          rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
        rw [hnorm]
        exact hsel
      · exact ⟨hs, le_rfl⟩
    have hA : MeasurableSet A :=
      (measurableSet_jumpsAbove (EuclideanSpace ℝ (Fin 1)) r).inter
        (measurable_fst measurableSet_Ioc)
    have hae : A =ᵐ[jumpPointMeasure xE] {qs} := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · have hBmeas : MeasurableSet (A \ {qs}) := hA.diff (measurableSet_singleton qs)
        have hBzero : jumpPointMeasure xE (A \ {qs}) = 0 := by
          rw [jumpPointMeasure_apply hxE hBmeas]
          have hempty : {u : {u : ℝ≥0 // 0 < u ∧ pathJump xE u ≠ 0} |
              ((u : ℝ≥0), (⟨pathJump xE u, u.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin 1)))) ∈
                A \ {qs}} = ∅ := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨habove, htime⟩, hnot⟩
            have hnorm : ‖pathJump xE (u : ℝ≥0)‖ = |pathJump x (u : ℝ≥0)| := by
              dsimp [xE]
              rw [pathJump_toEuclideanOne hx, norm_toEuclideanOne_eq_abs]
            have hlt : r < |pathJump x (u : ℝ≥0)| := by
              have h1 : r < ‖(⟨pathJump xE (u : ℝ≥0), u.2.2⟩ :
                  JumpVector (EuclideanSpace ℝ (Fin 1))).val‖ := habove
              rw [← hnorm]
              simpa using h1
            by_cases hus : (u : ℝ≥0) = s
            · apply hnot
              apply Set.mem_singleton_iff.mpr
              have huval : pathJump xE (u : ℝ≥0) = pathJump xE s := by rw [hus]
              apply Prod.ext
              · simpa [qs] using hus
              · exact Subtype.ext huval
            · exact h (u : ℝ≥0) htime hus hlt
          rw [hempty]
          simp
        exact hBzero
      · have hempty : ({qs} : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))) \ A = ∅ := by
          apply Set.eq_empty_of_subset_empty
          intro p hp
          rw [Set.mem_sdiff, Set.mem_singleton_iff] at hp
          exact hp.2 (hp.1 ▸ hqsmem)
        rw [hempty, measure_empty]
    have hbig : JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r s () =
        ∫ p in A, p.2.val ∂jumpPointMeasure xE := by
      simp [JumpWindows.jumpSum, jumpMeasure, A, xE]
    rw [hbig]
    rw [setIntegral_congr_set hae]
    rw [integral_singleton]
    have hval : (pathJump xE s) 0 = pathJump x s := by
      dsimp [xE]
      rw [pathJump_toEuclideanOne hx, toEuclideanOne_apply]
    have hmu : jumpPointMeasure xE {qs} = 1 := by
      rw [jumpPointMeasure_singleton hxE qs]
      have hcond : 0 < qs.1 ∧ pathJump xE qs.1 = qs.2.val := by
        refine ⟨?_, rfl⟩
        simpa [qs] using hs
      rw [ite_eq_left hcond]
    have hreal : (jumpPointMeasure xE).real {qs} = 1 := by
      simp [Measure.real, hmu]
    change (jumpPointMeasure xE).real {qs} * ((pathJump xE s) 0) = pathJump x s
    rw [hreal, hval, one_mul]
  · rw [show (if r < |pathJump x s| then pathJump x s else (0 : ℝ)) = 0 from ite_eq_right hsel]
    exact big_coord_eq_zero_of_forall_not_gt hx (fun u hu hlt => by
      by_cases hus : u = s
      · subst hus; exact hsel hlt
      · exact h u hu hus hlt)

private lemma cut_coord_zero (x : ℝ≥0 → ℝ) (r : ℝ) :
    (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r 0 ()).ofLp 0 = 0 := by
  simp [CutoffPair.cut, JumpWindows.jumpSum, jumpMeasure]

private lemma cut_coord_eq_of_big_zero (x : ℝ≥0 → ℝ) (r : ℝ) (t : ℝ≥0)
    (h : (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 = 0) :
    (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 = x t - x 0 := by
  simp [CutoffPair.cut, h, toEuclideanOne_apply]

private lemma cut_coord_monotone {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hmono : Monotone x)
    {r : ℝ} (hr : 0 < r) :
    Monotone fun t => (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 := by
  intro s t hst
  obtain ⟨F, hF⟩ := big_sub_eq_sum hx hr hst
  have hsum := sum_pathJump_Ioc_le_of_monotone hmono hx.isRightContinuous hst F
  have hcut : (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 -
      (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r s ()).ofLp 0
      = (x t - x s) -
        ((JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0 -
         (JumpWindows.jumpSum (fun u _ => toEuclideanOne (x u)) r s ()).ofLp 0) := by
    simp [CutoffPair.cut, toEuclideanOne_apply]
    ring
  change (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r s ()).ofLp 0 ≤
    (CutoffPair.cut (fun u _ => toEuclideanOne (x u)) r t ()).ofLp 0
  rw [← sub_nonneg]
  rw [hcut, hF]
  linarith

private lemma leftLim_toEuclideanOne {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {s : ℝ≥0} (hs : 0 < s) :
    Function.leftLim (fun u => toEuclideanOne (y u)) s =
      toEuclideanOne (Function.leftLim y s) := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  exact leftLim_eq_of_tendsto (h := hne)
    ((continuous_toEuclideanOne.tendsto _).comp (hy.tendsto_nhdsLT_leftLim s))

private lemma leftLim_nonneg_of_monotone {y : ℝ≥0 → ℝ} (hmono : Monotone y) (hy0 : 0 ≤ y 0)
    {s : ℝ≥0} (hs : 0 < s) : 0 ≤ Function.leftLim y s := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hlim : Tendsto y (𝓝[<] s) (𝓝 (Function.leftLim y s)) := hmono.tendsto_leftLim s
  refine ge_of_tendsto hlim ?_
  filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht
  exact hy0.trans (hmono ht.le)

private lemma nnnorm_toEuclideanOne_le {v : ℝ} {a : ℝ≥0} :
    ‖toEuclideanOne v‖₊ ≤ a ↔ |v| ≤ (a : ℝ) := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_toEuclideanOne_eq_abs]

private lemma abs_pathJump_le_of_monotone_of_abs_le {y : ℝ≥0 → ℝ} (hmono : Monotone y)
    (hy0 : 0 ≤ y 0) {u : ℝ≥0} (hu : 0 < u) {a : ℝ≥0} (hyu : |y u| ≤ (a : ℝ)) :
    |pathJump y u| ≤ (a : ℝ) := by
  have hnn : 0 ≤ pathJump y u := pathJump_nonneg_of_monotone hmono u
  rw [abs_of_nonneg hnn]
  have hleft_nn : 0 ≤ Function.leftLim y u := leftLim_nonneg_of_monotone hmono hy0 hu
  have hyu_le : y u ≤ (a : ℝ) := (le_abs_self (y u)).trans hyu
  unfold pathJump
  linarith

private lemma cut_coord_stopped_bound
    {a : ℝ≥0} (ha : 0 < a) {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hy0 : y 0 = 0)
    (hmono : Monotone y) {τ : WithTop ℝ≥0}
    (hτbound : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → ‖toEuclideanOne (y t)‖₊ ≤ a)
    (hτleft : ∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → a ≤ ‖toEuclideanOne (y t)‖₊ ∧
        (0 < t → ‖Function.leftLim (fun s => toEuclideanOne (y s)) t‖₊ ≤ a))
    (t : ℝ≥0) :
    |(CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ))
        ((min (t : WithTop ℝ≥0) τ).untopA) ()).ofLp 0| ≤ 3 * (a : ℝ) := by
  classical
  have hmono0 : 0 ≤ y 0 := by rw [hy0]
  have hrpos : (0 : ℝ) < 2 * (a : ℝ) := by
    have ha' : (0 : ℝ) < a := ha
    linarith
  have h3 : (a : ℝ) ≤ 3 * (a : ℝ) := by linarith [show (0 : ℝ) ≤ a from a.coe_nonneg]
  by_cases htop : τ = ⊤
  · subst htop
    have hmin : (min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA = t := by
      rw [min_eq_left le_top, WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
      rfl
    rw [hmin]
    have hno : ∀ u ∈ Set.Ioc 0 t, ¬ (2 * (a : ℝ)) < |pathJump y u| := by
      intro u hu hgt
      have hu_bound : ‖toEuclideanOne (y u)‖₊ ≤ a :=
        hτbound u (WithTop.coe_lt_top u)
      have hu_abs : |y u| ≤ (a : ℝ) := (nnnorm_toEuclideanOne_le).1 hu_bound
      have hle := abs_pathJump_le_of_monotone_of_abs_le hmono hmono0 hu.1 hu_abs
      linarith
    have hbig0 := big_coord_eq_zero_of_forall_not_gt hy hno
    have hv := cut_coord_eq_of_big_zero y (2 * (a : ℝ)) t hbig0
    rw [hv, hy0, sub_zero]
    have htb : ‖toEuclideanOne (y t)‖₊ ≤ a := hτbound t (WithTop.coe_lt_top t)
    have ht_abs : |y t| ≤ (a : ℝ) := (nnnorm_toEuclideanOne_le).1 htb
    exact ht_abs.trans h3
  · obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 htop
    have hmin : (min (t : WithTop ℝ≥0) (s : WithTop ℝ≥0)).untopA = min t s := by
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
      rfl
    rw [hmin]
    have hs : 0 < s := by
      by_contra hs0
      have hseq : s = 0 := le_antisymm (not_lt.mp hs0) bot_le
      have hge := (hτleft s rfl).1
      rw [hseq, hy0] at hge
      have hnorm0 : ‖toEuclideanOne (0 : ℝ)‖₊ = 0 := by
        rw [toEuclideanOne_zero]
        simp
      rw [hnorm0] at hge
      exact (not_lt.mpr hge) ha
    have hleft_abs : |Function.leftLim y s| ≤ (a : ℝ) := by
      have hbound := (hτleft s rfl).2 hs
      rw [leftLim_toEuclideanOne hy hs] at hbound
      exact (nnnorm_toEuclideanOne_le).1 hbound
    have hleft_nn : 0 ≤ Function.leftLim y s := leftLim_nonneg_of_monotone hmono hmono0 hs
    have hleft_le : Function.leftLim y s ≤ y s := hmono.leftLim_le le_rfl
    have hno : ∀ u ∈ Set.Ioc 0 s, u ≠ s → ¬ (2 * (a : ℝ)) < |pathJump y u| := by
      intro u hu hus hgt
      have hus_lt : u < s := lt_of_le_of_ne hu.2 hus
      have hu_bound : ‖toEuclideanOne (y u)‖₊ ≤ a :=
        hτbound u (by rw [WithTop.coe_lt_coe]; exact hus_lt)
      have hu_abs : |y u| ≤ (a : ℝ) := (nnnorm_toEuclideanOne_le).1 hu_bound
      have hle := abs_pathJump_le_of_monotone_of_abs_le hmono hmono0 hu.1 hu_abs
      linarith
    have hbigs := big_coord_eq_ite_of_no_jumps_before hy hrpos hs hno
    have hv_coord : (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) s ()).ofLp 0 =
        if 2 * (a : ℝ) < |pathJump y s| then Function.leftLim y s else y s := by
      have hcut : (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) s ()).ofLp 0 =
          y s - y 0 - (JumpWindows.jumpSum (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) s ()).ofLp 0 := by
        simp [CutoffPair.cut, toEuclideanOne_apply]
      rw [hcut, hy0, sub_zero, hbigs]
      by_cases hsel : 2 * (a : ℝ) < |pathJump y s|
      · rw [ite_eq_left hsel, ite_eq_left hsel]
        unfold pathJump
        ring
      · rw [ite_eq_right hsel, ite_eq_right hsel]
        ring
    have hvs_bound : |(CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) s ()).ofLp 0| ≤
        3 * (a : ℝ) := by
      rw [hv_coord]
      by_cases hsel : 2 * (a : ℝ) < |pathJump y s|
      · rw [ite_eq_left hsel]
        exact hleft_abs.trans h3
      · rw [ite_eq_right hsel]
        have hdy : |pathJump y s| ≤ 2 * (a : ℝ) := le_of_not_gt hsel
        have hys_eq : y s = Function.leftLim y s + pathJump y s := by
          unfold pathJump
          ring
        rw [hys_eq]
        calc |Function.leftLim y s + pathJump y s|
            ≤ |Function.leftLim y s| + |pathJump y s| := abs_add_le _ _
          _ ≤ (a : ℝ) + 2 * (a : ℝ) := add_le_add hleft_abs hdy
          _ = 3 * (a : ℝ) := by ring
    have hv_mono : Monotone fun u =>
        (CutoffPair.cut (fun v _ => toEuclideanOne (y v)) (2 * (a : ℝ)) u ()).ofLp 0 :=
      cut_coord_monotone hy hmono hrpos
    have hv0 : (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) 0 ()).ofLp 0 = 0 :=
      cut_coord_zero y (2 * (a : ℝ))
    have hmin_le : min t s ≤ s := min_le_right t s
    have hnonneg : 0 ≤ (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ))
        (min t s) ()).ofLp 0 := by
      rw [← hv0]
      exact hv_mono (show (0 : ℝ≥0) ≤ min t s from bot_le)
    have hle_s : (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ))
        (min t s) ()).ofLp 0 ≤
        (CutoffPair.cut (fun u _ => toEuclideanOne (y u)) (2 * (a : ℝ)) s ()).ofLp 0 :=
      hv_mono hmin_le
    rw [abs_of_nonneg hnonneg]
    exact hle_s.trans ((le_abs_self _).trans hvs_bound)

private lemma vec_bang_two_eq_toEuclideanOne (v : ℝ) :
    (!₂[v] : EuclideanSpace ℝ (Fin 1)) = toEuclideanOne v := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

private lemma totalSup_toEuclideanOne {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    totalSup (fun t ω => toEuclideanOne (X t ω)) ω = totalSup X ω := by
  unfold totalSup
  refine iSup_congr fun t => ?_
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← norm_toNNReal, ← norm_toNNReal]
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (congrArg Real.toNNReal (norm_toEuclideanOne (X t ω)))

private lemma totalSup_pathJump_toEuclideanOne {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) :
    totalSup (fun t ω' => pathJump (fun s => toEuclideanOne (X s ω')) t) ω =
      totalSup (fun t ω' => pathJump (fun s => X s ω') t) ω := by
  unfold totalSup
  refine iSup_congr fun t => ?_
  change ‖pathJump (fun s => toEuclideanOne (X s ω)) t‖ₑ =
    ‖pathJump (fun s => X s ω) t‖ₑ
  rw [pathJump_toEuclideanOne hX t, enorm_eq_nnnorm, enorm_eq_nnnorm, ← norm_toNNReal, ← norm_toNNReal]
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
    (congrArg Real.toNNReal (norm_toEuclideanOne _))

private lemma cut_apply_eq_cut_path {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    (CutoffPair.cut (fun u ω' => toEuclideanOne (X u ω')) r t ω).ofLp 0 =
      (CutoffPair.cut (fun u _ => toEuclideanOne (X u ω)) r t ()).ofLp 0 := by
  simp [CutoffPair.cut, JumpWindows.jumpSum, jumpMeasure]

private lemma enorm_le_nnreal_iff {x : ℝ} {a : ℝ≥0} :
    ‖x‖ₑ ≤ (a : ℝ≥0∞) ↔ |x| ≤ (a : ℝ) := by
  rw [enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]

private lemma enorm_lt_nnreal_iff {x : ℝ} {a : ℝ≥0} :
    (a : ℝ≥0∞) < ‖x‖ₑ ↔ (a : ℝ) < |x| := by
  rw [coe_lt_enorm, ← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]

private lemma measure_le_of_ae_subset {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {A B G : Set Ω} (hgood : ∀ᵐ ω ∂P, ω ∈ G) (hsub : A ∩ G ⊆ B) :
    P A ≤ P B := by
  refine measure_mono_ae (Eventually.mono hgood fun ω hω hA => ?_)
  exact hsub ⟨hA, hω⟩

private lemma measure_iUnion_lt_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Ω → ℝ≥0∞} {t : ℕ → ℝ≥0}
    (ht : Tendsto t atTop (𝓝 0)) (htanti : Antitone t) :
    P {ω | 0 < S ω} = ⨆ n, P {ω | (t n : ℝ≥0∞) < S ω} := by
  let A : ℕ → Set Ω := fun n => {ω | (t n : ℝ≥0∞) < S ω}
  have hmono : Monotone A := by
    intro a b hab ω hω
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (htanti hab)) hω
  have hUnion : {ω | 0 < S ω} = ⋃ n, A n := by
    ext ω
    constructor
    · intro h0
      by_cases htop : S ω = ⊤
      · refine Set.mem_iUnion.2 ⟨0, ?_⟩
        change (t 0 : ℝ≥0∞) < S ω
        rw [htop]
        exact ENNReal.coe_lt_top
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
        have h0' : (0 : ℝ≥0∞) < S ω := h0
        have hlt : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by
          calc (0 : ℝ≥0∞) < S ω := h0'
            _ = (r : ℝ≥0∞) := hr.symm
        have hrpos : 0 < r := by exact_mod_cast hlt
        have hev : ∀ᶠ n in atTop, t n < r := ht.eventually (Iio_mem_nhds hrpos)
        obtain ⟨n, hn⟩ := hev.exists
        refine Set.mem_iUnion.2 ⟨n, ?_⟩
        change (t n : ℝ≥0∞) < S ω
        rw [← hr]
        exact ENNReal.coe_lt_coe.mpr hn
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      change (t n : ℝ≥0∞) < S ω at hn
      exact lt_of_le_of_lt (show (0 : ℝ≥0∞) ≤ (t n : ℝ≥0∞) from zero_le) hn
  rw [hUnion]
  exact hmono.measure_iUnion

private theorem compare_pos
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) fun t ω ↦ !₂[Y t ω])
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω)
    {c x : ℝ≥0} (hc : 0 < c) (hx : 0 < x) :
    P {ω | (x : ℝ≥0∞) < totalSup X ω} ≤
      3 * P {ω | ((c * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} + 4 * (c : ℝ≥0∞) := by
  classical
  let a : ℝ≥0 := c * x
  let r : ℝ := 2 * (a : ℝ)
  have ha : 0 < a := mul_pos hc hx
  have hr : 0 < r := by
    have ha' : (0 : ℝ) < a := ha
    dsimp [r]
    linarith
  let Xv : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (X t ω)
  let Yv : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (Y t ω)
  have hXY_tan : IsTangential 𝓕 P Xv Yv := by
    simpa [Xv, Yv, vec_bang_two_eq_toEuclideanOne] using hXY
  have hXY_copy : IsTangential 𝓕 P Xv Yv := hXY_tan
  obtain ⟨ν, C, A, hXlc, hYlc⟩ := hXY_copy
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i => Xv t ω i := by
    obtain ⟨M, hM, -⟩ := hXlc.exists_isContinuousMartingalePart
    exact fun i => (hM i).isSemimartingale
  have hYvec : IsVectorSemimartingale 𝓕 P fun t ω i => Yv t ω i := by
    obtain ⟨M, hM, -⟩ := hYlc.exists_isContinuousMartingalePart
    exact fun i => (hM i).isSemimartingale
  obtain ⟨hXad, hXcad, -, hXwin⟩ := JumpWindows.windows h𝓕 hXvec
  obtain ⟨hYad, hYcad, -, hYwin⟩ := JumpWindows.windows h𝓕 hYvec
  obtain ⟨hbigXad, -, hbigXcad⟩ := hXwin r hr
  obtain ⟨hbigYad, -, hbigYcad⟩ := hYwin r hr
  let U : ℝ≥0 → Ω → ℝ := fun t ω => (CutoffPair.cut Xv r t ω).ofLp 0
  let V : ℝ≥0 → Ω → ℝ := fun t ω => (CutoffPair.cut Yv r t ω).ofLp 0
  have hcoord_cont : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  have hUad : Adapted 𝓕 U := by
    intro t
    have hcut : Measurable[𝓕 t] fun ω => CutoffPair.cut Xv r t ω := by
      exact ((hXad t).sub ((hXad 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl)).sub (hbigXad t)
    change Measurable[𝓕 t] fun ω => (CutoffPair.cut Xv r t ω).ofLp 0
    exact hcoord_cont.measurable.comp hcut
  have hVad : Adapted 𝓕 V := by
    intro t
    have hcut : Measurable[𝓕 t] fun ω => CutoffPair.cut Yv r t ω := by
      exact ((hYad t).sub ((hYad 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl)).sub (hbigYad t)
    change Measurable[𝓕 t] fun ω => (CutoffPair.cut Yv r t ω).ofLp 0
    exact hcoord_cont.measurable.comp hcut
  have hUcad : ∀ᵐ ω ∂P, IsCadlag fun t => U t ω := by
    filter_upwards [hXcad, hbigXcad] with ω hXc hbig
    have hconst : IsCadlag (fun _ : ℝ≥0 => Xv 0 ω) := IsCadlag.const
    have hcut : IsCadlag (fun t => CutoffPair.cut Xv r t ω) :=
      (hXc.fun_sub hconst).fun_sub hbig.1
    change IsCadlag fun t => (CutoffPair.cut Xv r t ω).ofLp 0
    exact hcut.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) hcoord_cont
  have hVcad : ∀ᵐ ω ∂P, IsCadlag fun t => V t ω := by
    filter_upwards [hYcad, hbigYcad] with ω hYc hbig
    have hconst : IsCadlag (fun _ : ℝ≥0 => Yv 0 ω) := IsCadlag.const
    have hcut : IsCadlag (fun t => CutoffPair.cut Yv r t ω) :=
      (hYc.fun_sub hconst).fun_sub hbig.1
    change IsCadlag fun t => (CutoffPair.cut Yv r t ω).ofLp 0
    exact hcut.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) hcoord_cont
  have hU0 : ∀ ω, U 0 ω = 0 := by
    intro ω
    have hbridge : U 0 ω = (CutoffPair.cut (fun u _ => toEuclideanOne (X u ω)) r 0 ()).ofLp 0 := by
      simpa [U, Xv] using cut_apply_eq_cut_path X r 0 ω
    rw [hbridge]
    exact cut_coord_zero (fun u => X u ω) r
  have hV0 : ∀ ω, V 0 ω = 0 := by
    intro ω
    have hbridge : V 0 ω = (CutoffPair.cut (fun u _ => toEuclideanOne (Y u ω)) r 0 ()).ofLp 0 := by
      simpa [V, Yv] using cut_apply_eq_cut_path Y r 0 ω
    rw [hbridge]
    exact cut_coord_zero (fun u => Y u ω) r
  have hXrealcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [hXcad] with ω hω
    have h' : IsCadlag fun t => (Xv t ω).ofLp 0 :=
      hω.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) hcoord_cont
    simpa [Xv, toEuclideanOne_apply] using h'
  have hYrealcad : ∀ᵐ ω ∂P, IsCadlag fun t => Y t ω := by
    filter_upwards [hYcad] with ω hω
    have h' : IsCadlag fun t => (Yv t ω).ofLp 0 :=
      hω.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) hcoord_cont
    simpa [Yv, toEuclideanOne_apply] using h'
  have hUmono_ae : ∀ᵐ ω ∂P, Monotone fun t => U t ω := by
    filter_upwards [hX, hXrealcad] with ω hmono hcad
    have hpath : Monotone fun t =>
        (CutoffPair.cut (fun u _ => toEuclideanOne (X u ω)) r t ()).ofLp 0 :=
      cut_coord_monotone hcad hmono hr
    simpa [U, Xv, cut_apply_eq_cut_path] using hpath
  have hVmono_ae : ∀ᵐ ω ∂P, Monotone fun t => V t ω := by
    filter_upwards [hY, hYrealcad] with ω hmono hcad
    have hpath : Monotone fun t =>
        (CutoffPair.cut (fun u _ => toEuclideanOne (Y u ω)) r t ()).ofLp 0 :=
      cut_coord_monotone hcad hmono hr
    simpa [V, Yv, cut_apply_eq_cut_path] using hpath
  have hp : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = 0 ∧ IsCadlag (fun t => U t ω) ∧ IsCadlag (fun t => V t ω) := by
    filter_upwards [hUcad, hVcad] with ω hUc hVc
    exact ⟨hU0 ω, hV0 ω, hUc, hVc⟩
  have hUV : IsLocalMartingale 𝓕 P (fun t ω => U t ω - V t ω) := by
    simpa [U, V] using (CutoffPair.pair h𝓕 hXY_tan hr).1 0
  have hUVmono_ae : ∀ᵐ ω ∂P, ∀ t, U t ω - V t ω = ‖U t ω‖ ^ 1 - ‖V t ω‖ ^ 1 := by
    filter_upwards [hUmono_ae, hVmono_ae] with ω hUm hVm
    intro t
    have hUnn : 0 ≤ U t ω := by
      rw [← hU0 ω]
      exact hUm (show (0 : ℝ≥0) ≤ t from bot_le)
    have hVnn : 0 ≤ V t ω := by
      rw [← hV0 ω]
      exact hVm (show (0 : ℝ≥0) ≤ t from bot_le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, pow_one,
      abs_of_nonneg hUnn, abs_of_nonneg hVnn]
  have hm : IsLocalMartingale 𝓕 P (fun t ω => ‖U t ω‖ ^ 1 - ‖V t ω‖ ^ 1) :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕 hUV (by
      filter_upwards [hUVmono_ae] with ω hω
      intro t
      exact hω t)
  obtain ⟨τ, hτ_stop, hτ_ae⟩ := TraceMax.exit h𝓕 hYad hYcad a
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess V τ t ω‖₊ ≤ 3 * a := by
    filter_upwards [hY0, hY, hYrealcad, hτ_ae] with ω hY0ω hYmono hYcadω hτ
    intro t
    have hτbound : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ‖toEuclideanOne (Y s ω)‖₊ ≤ a := hτ.2.1
    have hτleft : ∀ s : ℝ≥0, τ ω = (s : WithTop ℝ≥0) →
        a ≤ ‖toEuclideanOne (Y s ω)‖₊ ∧
          (0 < s → ‖Function.leftLim (fun u => toEuclideanOne (Y u ω)) s‖₊ ≤ a) := hτ.2.2
    have hpath_bound := cut_coord_stopped_bound ha hYcadω hY0ω hYmono hτbound hτleft t
    have h_eq : stoppedProcess V τ t ω =
        (CutoffPair.cut (fun u _ => toEuclideanOne (Y u ω)) r
          ((min (t : WithTop ℝ≥0) (τ ω)).untopA) ()).ofLp 0 := by
      simp [stoppedProcess, V, Yv, cut_apply_eq_cut_path]
    rw [h_eq]
    have hreal' : (‖(CutoffPair.cut (fun u _ => toEuclideanOne (Y u ω)) r
        ((min (t : WithTop ℝ≥0) (τ ω)).untopA) ()).ofLp 0‖₊ : ℝ) ≤ ((3 * a : ℝ≥0) : ℝ) := by
      simpa [Real.norm_eq_abs] using hpath_bound
    exact NNReal.coe_le_coe.mp hreal'
  have hmax := TraceMax.maximal h𝓕 hUad hVad hp (p := 1) one_pos hm hτ_stop
    (b := 3 * a) (x := x) hx hb
  have hstop_le : P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} ≤ 3 * (c : ℝ≥0∞) := by
    have hPle1 : P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} ≤ 1 := by
      calc P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} ≤ P Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hPne : P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hPle1
    have hmax' : (x : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} ≤
        ((3 * a : ℝ≥0) : ℝ≥0∞) := by
      simpa using hmax
    have hnn : (x : ℝ≥0) * (P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal ≤ 3 * a := by
      have hcast : (((x : ℝ≥0) * (P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal : ℝ≥0) : ℝ≥0∞) =
          (x : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω} := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hPne]
      rw [← NNReal.coe_le_coe] at *
      -- easier: convert hmax' to NNReal
      have hle_enn : (((x : ℝ≥0) * (P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
          ((3 * a : ℝ≥0) : ℝ≥0∞) := by
        rw [hcast]; exact hmax'
      exact_mod_cast hle_enn
    have hnn_le : (P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal ≤ 3 * c := by
      apply NNReal.coe_le_coe.mp
      have hreal : (x : ℝ) * ((P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal : ℝ) ≤
          3 * (a : ℝ) := by exact_mod_cast hnn
      have ha_real : (a : ℝ) = (c : ℝ) * (x : ℝ) := by
        simp [a]
      have hxreal : (0 : ℝ) < (x : ℝ) := hx
      have hc_le : ((P {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}).toNNReal : ℝ) ≤ 3 * (c : ℝ) := by
        nlinarith
      simpa using hc_le
    rw [← ENNReal.coe_toNNReal hPne]
    exact_mod_cast hnn_le
  let S_X : Set Ω := {ω | (x : ℝ≥0∞) < totalSup X ω}
  let S_stop : Set Ω := {ω | (x : ℝ≥0∞) < totalSup (stoppedProcess U τ) ω}
  let S_Y : Set Ω := {ω | (a : ℝ≥0∞) < totalSup Y ω}
  let S_dX : Set Ω := {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) <
    totalSup (fun t ω' => pathJump (fun s => X s ω') t) ω}
  let S_dY : Set Ω := {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) <
    totalSup (fun t ω' => pathJump (fun s => Y s ω') t) ω}
  let G : Set Ω := {ω | X 0 ω = 0 ∧ Y 0 ω = 0 ∧ IsCadlag (fun t => X t ω) ∧
    IsCadlag (fun t => Y t ω) ∧
      ((τ ω < ⊤ ↔ (a : ℝ≥0∞) < totalSup Yv ω) ∧
        (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ‖Yv s ω‖₊ ≤ a) ∧
        ∀ s : ℝ≥0, τ ω = (s : WithTop ℝ≥0) → a ≤ ‖Yv s ω‖₊ ∧
          (0 < s → ‖Function.leftLim (fun u => Yv u ω) s‖₊ ≤ a))}
  have hgoodG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hX0, hY0, hXrealcad, hYrealcad, hτ_ae] with ω hX0ω hY0ω hXcadω hYcadω hτ
    exact ⟨hX0ω, hY0ω, hXcadω, hYcadω, hτ⟩
  have hsub_SX : S_X ∩ G ⊆ S_stop ∪ S_Y ∪ S_dX := by
    intro ω hω
    rcases hω with ⟨hSXω, hX0ω, hY0ω, hXcadω, hYcadω, hτ⟩
    by_contra hnot
    have hnot_stop : ω ∉ S_stop := fun h => hnot (Or.inl (Or.inl h))
    have hnot_Y : ω ∉ S_Y := fun h => hnot (Or.inl (Or.inr h))
    have hnot_dX : ω ∉ S_dX := fun h => hnot (Or.inr h)
    have hτ_eq_top : τ ω = ⊤ := by
      by_contra hne
      have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr hne
      have hYv_lt : (a : ℝ≥0∞) < totalSup Yv ω := (hτ.1).mp hlt
      have hY_lt : (a : ℝ≥0∞) < totalSup Y ω := by
        simpa [Yv, totalSup_toEuclideanOne] using hYv_lt
      exact hnot_Y hY_lt
    have hnoX : ∀ s : ℝ≥0, ¬ (2 * (a : ℝ)) < |pathJump (fun u => X u ω) s| := by
      intro s hgt
      have hnot_dX' : ¬ ((2 * a : ℝ≥0) : ℝ≥0∞) <
          totalSup (fun t ω' => pathJump (fun s => X s ω') t) ω := hnot_dX
      have hle := le_of_not_gt hnot_dX'
      have hlt_en : ((2 * a : ℝ≥0) : ℝ≥0∞) <
          ‖pathJump (fun u => X u ω) s‖ₑ :=
        (enorm_lt_nnreal_iff).2 hgt
      have hle_s : ‖pathJump (fun u => X u ω) s‖ₑ ≤
          totalSup (fun t ω' => pathJump (fun s => X s ω') t) ω := by
        change ‖pathJump (fun u => X u ω) s‖ₑ ≤
          ⨆ t, ‖pathJump (fun u => X u ω) t‖ₑ
        exact le_iSup (fun t => ‖pathJump (fun u => X u ω) t‖ₑ) s
      exact (not_lt_of_ge (hle_s.trans hle)) hlt_en
    have hU_eq_X : ∀ t, U t ω = X t ω := by
      intro t
      have hUval : U t ω =
          (CutoffPair.cut (fun u _ => toEuclideanOne (X u ω)) r t ()).ofLp 0 := by
        simpa [U, Xv] using cut_apply_eq_cut_path X r t ω
      rw [hUval, cut_coord_eq_of_big_zero (fun u => X u ω) r t
        (big_coord_eq_zero_of_forall_not_gt hXcadω (fun s _ => hnoX s)), hX0ω, sub_zero]
    have hstop_eq : totalSup (stoppedProcess U τ) ω = totalSup X ω := by
      unfold totalSup
      refine iSup_congr fun t => ?_
      have hst : stoppedProcess U τ t ω = U t ω := by
        change U ((min (t : WithTop ℝ≥0) (τ ω)).untopA) ω = U t ω
        rw [hτ_eq_top, min_eq_left le_top, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
      rw [hst, hU_eq_X t]
    change ((x : ℝ≥0∞) < totalSup X ω) at hSXω
    rw [← hstop_eq] at hSXω
    exact hnot_stop (by simpa [S_stop] using hSXω)
  have hcompare_orig := JumpTail.compare h𝓕 hXY_tan (2 * a)
  have hdX_ae : {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) <
      totalSup (fun t ω' => pathJump (fun s => Xv s ω') t) ω} =ᵐ[P] S_dX := by
    filter_upwards [hXrealcad] with ω hω
    have hEq := totalSup_pathJump_toEuclideanOne (X := X) (ω := ω) hω
    have hEq' : totalSup (fun t ω' => pathJump (fun s => Xv s ω') t) ω =
        totalSup (fun t ω' => pathJump (fun s => X s ω') t) ω := by
      simpa [Xv] using hEq
    rw [hEq']
    simp [S_dX]
  have hdY_ae : {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) <
      totalSup (fun t ω' => pathJump (fun s => Yv s ω') t) ω} =ᵐ[P] S_dY := by
    filter_upwards [hYrealcad] with ω hω
    have hEq := totalSup_pathJump_toEuclideanOne (X := Y) (ω := ω) hω
    have hEq' : totalSup (fun t ω' => pathJump (fun s => Yv s ω') t) ω =
        totalSup (fun t ω' => pathJump (fun s => Y s ω') t) ω := by
      simpa [Yv] using hEq
    rw [hEq']
    simp [S_dY]
  have hcompare : P S_dX ≤ 2 * P S_dY := by
    rw [measure_congr hdX_ae, measure_congr hdY_ae] at hcompare_orig
    exact hcompare_orig
  have hSY_dY : S_dY ∩ G ⊆ S_Y := by
    intro ω hω
    rcases hω with ⟨hdYω, hX0ω, hY0ω, hXcadω, hYcadω, hτ⟩
    by_contra hnotY
    have hYle : totalSup Y ω ≤ (a : ℝ≥0∞) := le_of_not_gt hnotY
    have hYbound : ∀ s : ℝ≥0, |Y s ω| ≤ (a : ℝ) := by
      intro s
      have hle : ‖Y s ω‖ₑ ≤ (a : ℝ≥0∞) :=
        (le_iSup (fun t => ‖Y t ω‖ₑ) s).trans hYle
      exact (enorm_le_nnreal_iff).1 hle
    have hpath_bound : ∀ u : ℝ≥0, |pathJump (fun s => Y s ω) u| ≤ 2 * (a : ℝ) := by
      intro u
      exact abs_pathJump_le_of_isCadlag_of_bound hYcadω (t := u) (C := (a : ℝ))
        (fun r _ => hYbound r) u (le_refl u)
    have htot_le : totalSup (fun t ω' => pathJump (fun s => Y s ω') t) ω ≤
        ((2 * a : ℝ≥0) : ℝ≥0∞) := by
      unfold totalSup
      refine iSup_le fun u => ?_
      exact (enorm_le_nnreal_iff).2 (by simpa [mul_comm] using hpath_bound u)
    exact (not_lt_of_ge htot_le) hdYω
  have hSdY_le : P S_dY ≤ P S_Y :=
    measure_le_of_ae_subset hgoodG hSY_dY
  have hSdX_le : P S_dX ≤ 2 * P S_Y := by
    calc P S_dX ≤ 2 * P S_dY := hcompare
      _ ≤ 2 * P S_Y := by gcongr
  have hSX_le : P S_X ≤ P S_stop + P S_Y + P S_dX := by
    have h1 : P S_X ≤ P (S_stop ∪ S_Y ∪ S_dX) :=
      measure_le_of_ae_subset hgoodG hsub_SX
    have h2 : P (S_stop ∪ S_Y ∪ S_dX) ≤ P S_stop + P S_Y + P S_dX := by
      calc P (S_stop ∪ S_Y ∪ S_dX)
          ≤ P (S_stop ∪ S_Y) + P S_dX := measure_union_le _ _
        _ ≤ (P S_stop + P S_Y) + P S_dX := by
            gcongr
            exact measure_union_le _ _
        _ = P S_stop + P S_Y + P S_dX := by rw [add_assoc]
    exact h1.trans h2
  calc P S_X ≤ P S_stop + P S_Y + P S_dX := hSX_le
    _ ≤ 3 * (c : ℝ≥0∞) + P S_Y + 2 * P S_Y := by gcongr
    _ = 3 * (c : ℝ≥0∞) + (P S_Y + 2 * P S_Y) := by rw [add_assoc]
    _ = 3 * (c : ℝ≥0∞) + 3 * P S_Y := by
        congr 1
        ring
    _ = 3 * P S_Y + 3 * (c : ℝ≥0∞) := by ring
    _ ≤ 3 * P S_Y + 4 * (c : ℝ≥0∞) := by
        gcongr
        norm_num

private theorem compare_pos_x
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) fun t ω ↦ !₂[Y t ω])
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω)
    {c : ℝ≥0} (hc : 0 < c) (x : ℝ≥0) :
    P {ω | (x : ℝ≥0∞) < totalSup X ω} ≤
      3 * P {ω | ((c * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} + 4 * (c : ℝ≥0∞) := by
  by_cases hx : x = 0
  · subst hx
    let tn : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
    have htn_pos : ∀ n, 0 < tn n := fun n => by
      dsimp [tn]
      positivity
    have htn_tend : Tendsto tn atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    have htn_anti : Antitone tn := Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one
    have hX_union := measure_iUnion_lt_eq_zero (P := P) (S := fun ω => totalSup X ω)
      htn_tend htn_anti
    have hbound : ∀ n, P {ω | (tn n : ℝ≥0∞) < totalSup X ω} ≤
        3 * P {ω | 0 < totalSup Y ω} + 4 * (c : ℝ≥0∞) := by
      intro n
      have hpos : 0 < tn n := htn_pos n
      have hstep := compare_pos h𝓕 hXY hX0 hY0 hX hY hc hpos
      have hle : P {ω | ((c * tn n : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} ≤
          P {ω | 0 < totalSup Y ω} := by
        apply measure_mono
        intro ω hω
        exact lt_of_le_of_lt (show (0 : ℝ≥0∞) ≤ ((c * tn n : ℝ≥0) : ℝ≥0∞) from zero_le) hω
      calc P {ω | (tn n : ℝ≥0∞) < totalSup X ω}
          ≤ 3 * P {ω | ((c * tn n : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} + 4 * (c : ℝ≥0∞) := hstep
        _ ≤ 3 * P {ω | 0 < totalSup Y ω} + 4 * (c : ℝ≥0∞) := by gcongr
    have hmain : P {ω | (0 : ℝ≥0∞) < totalSup X ω} ≤
        3 * P {ω | 0 < totalSup Y ω} + 4 * (c : ℝ≥0∞) := by
      calc P {ω | (0 : ℝ≥0∞) < totalSup X ω}
          = ⨆ n, P {ω | (tn n : ℝ≥0∞) < totalSup X ω} := hX_union
        _ ≤ 3 * P {ω | 0 < totalSup Y ω} + 4 * (c : ℝ≥0∞) := iSup_le hbound
    simpa using hmain
  · have hxpos : 0 < x := pos_iff_ne_zero.2 hx
    exact compare_pos h𝓕 hXY hX0 hY0 hX hY hc hxpos

/-- For increasing processes in the setting of [kallenberg2021], Lemma 16.23 (ii), let the real
processes `X` and `Y` be tangential for a complete right-continuous filtration, with almost surely
nondecreasing paths and almost surely zero initial values. Then `P {X* > x} ≤ 3 P {Y* > c x} + 4 c`
for every `c, x ≥ 0`. For a counterexample without the initial-value condition, see
`isTangential_const_one_zero`. -/
theorem compare
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) fun t ω ↦ !₂[Y t ω])
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω)
    (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with hc0 | hcpos
  · subst hc0
    let cn : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
    have hcn_pos : ∀ n, 0 < cn n := fun n => by
      dsimp [cn]
      positivity
    have hcn_tend : Tendsto cn atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    have h4_tend : Tendsto (fun n => (4 : ℝ≥0) * cn n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ≥0))).mul hcn_tend
    have hle0 : P {ω | (x : ℝ≥0∞) < totalSup X ω} ≤ 3 * P {ω | 0 < totalSup Y ω} := by
      refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε _
      obtain ⟨n, hn⟩ := (h4_tend.eventually (Iio_mem_nhds hε)).exists
      have hstep := compare_pos_x h𝓕 hXY hX0 hY0 hX hY (hcn_pos n) x
      have hsub : P {ω | ((cn n * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} ≤
          P {ω | 0 < totalSup Y ω} := by
        apply measure_mono
        intro ω hω
        exact lt_of_le_of_lt (show (0 : ℝ≥0∞) ≤ ((cn n * x : ℝ≥0) : ℝ≥0∞) from zero_le) hω
      have h4eq : (4 : ℝ≥0∞) * (cn n : ℝ≥0∞) = ((4 * cn n : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul]
        norm_num
      have h4le : 4 * (cn n : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
        rw [h4eq]
        exact_mod_cast hn.le
      calc P {ω | (x : ℝ≥0∞) < totalSup X ω}
          ≤ 3 * P {ω | ((cn n * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} + 4 * (cn n : ℝ≥0∞) := hstep
        _ ≤ 3 * P {ω | 0 < totalSup Y ω} + 4 * (cn n : ℝ≥0∞) := by gcongr
        _ ≤ 3 * P {ω | 0 < totalSup Y ω} + (ε : ℝ≥0∞) := by gcongr
    simpa using hle0
  · exact compare_pos_x h𝓕 hXY hX0 hY0 hX hY hcpos x

end IncreasingTail

/-- In the increasing-process case of [kallenberg2021], Lemma 16.23 (ii), let `X` and `Y` be
tangential real processes with almost surely non-decreasing paths and `X_0 = Y_0 = 0` almost surely.
Then `P {X* > x} ≤ 3 P {Y* > c x} + 4 c` for `c, x ≥ 0`. For a counterexample without the
initial-value condition, see `isTangential_const_one_zero`. -/
theorem measure_lt_totalSup_le_of_isTangential_of_monotone
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) fun t ω ↦ !₂[Y t ω]) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c :=
  IncreasingTail.compare h𝓕 hXY hX0 hY0 hX hY c x

end Kallenberg.Internal.Semimartingales
