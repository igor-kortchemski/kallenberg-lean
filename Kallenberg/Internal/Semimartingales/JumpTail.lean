/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.JumpWindows
import Kallenberg.LevyProcesses.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.Discounted.PointCompensator

/-! # Auxiliary results: First large jump and compensation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

namespace JumpTail

open Kallenberg.Internal.LevyProcesses

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The set of jump vectors whose norm is larger than a positive threshold. -/
private def jumpSet (x : ℝ≥0) : Set (JumpVector 𝐄) := {z | (x : ℝ) < ‖z.val‖}

private lemma measurableSet_jumpSet (x : ℝ≥0) : MeasurableSet (jumpSet (d := d) x) := by
  exact measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_subtype_coe)

private lemma isBounded_jumpSet {x : ℝ≥0} (hx : 0 < x) : Bornology.IsBounded (jumpSet (d := d) x) := by
  rw [JumpVector.isBounded_iff]
  exact ⟨(x : ℝ), hx, fun z hz => le_of_lt hz⟩

private lemma nnreal_lt_enorm_iff {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0} {v : E} :
    (x : ℝ≥0∞) < ‖v‖ₑ ↔ (x : ℝ) < ‖v‖ := by
  rw [coe_lt_enorm]
  exact NNReal.coe_lt_coe.symm

private lemma lintegral_indicator_le_time_prod_eq_measure {S : Type*} [MeasurableSpace S]
    {μ : Measure (ℝ≥0 × S)} {B : Set S} (hB : MeasurableSet B) {τ : WithTop ℝ≥0} :
    (∫⁻ p : ℝ≥0 × S,
      (if (p.1 : WithTop ℝ≥0) ≤ τ then (1 : ℝ≥0∞) else 0) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) p.2 ∂μ) =
      μ ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)) := by
  classical
  have h1 : MeasurableSet {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} := by
    cases τ with
    | top =>
      have hEq : {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ ⊤} = Set.univ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hEq]
      exact MeasurableSet.univ
    | coe r =>
      have hEq : {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = {p | p.1 ≤ r} := by
        ext p
        simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      rw [hEq]
      exact measurable_fst measurableSet_Iic
  have hS : MeasurableSet ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)) :=
    h1.inter (MeasurableSet.univ.prod hB)
  have hind : (fun p : ℝ≥0 × S =>
      (if (p.1 : WithTop ℝ≥0) ≤ τ then (1 : ℝ≥0∞) else 0) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) p.2) =
      ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)).indicator
        (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    simp only [Set.indicator_apply]
    by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ
    · by_cases hb : p.2 ∈ B
      · have hp : p ∈ ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)) :=
          ⟨hle, trivial, hb⟩
        rw [ite_eq_left hle, ite_eq_left hp, ite_eq_left hb]
        simp
      · have hp : p ∉ ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)) :=
          fun h => hb h.2.2
        rw [ite_eq_left hle, ite_eq_right hp, ite_eq_right hb]
        simp
    · have hp : p ∉ ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ} ∩ (Set.univ ×ˢ B)) :=
        fun h => hle h.1
      rw [ite_eq_right hle, ite_eq_right hp]
      simp
  rw [hind]
  exact lintegral_indicator_one hS

private lemma markedLIntegral_le_debut_eq_measure {Ω : Type*} {S : Type*} [MeasurableSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} {τ : Ω → WithTop ℝ≥0} {B : Set S} (hB : MeasurableSet B) (ω : Ω) :
    markedLIntegral (fun t ω z =>
        (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0) *
          B.indicator (fun _ => (1 : ℝ≥0∞)) z) ξ ω =
      ξ ω ({p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ ω} ∩ (Set.univ ×ˢ B)) := by
  rw [markedLIntegral]
  exact lintegral_indicator_le_time_prod_eq_measure hB

private lemma jumpPointMeasure_univ_prod_eq_zero
    {y : ℝ≥0 → 𝐄} (hy : IsCadlag y) {x : ℝ≥0} (hx : 0 < x)
    {τ : WithTop ℝ≥0} (hτtop : τ = ⊤)
    (hτle : ∀ t : ℝ≥0, τ ≤ t ↔
      (1 : ℝ) ≤ (jumpPointMeasure y (Set.Ioc 0 t ×ˢ jumpSet (d := d) x)).toReal) :
    jumpPointMeasure y (Set.univ ×ˢ jumpSet (d := d) x) = 0 := by
  let μ := jumpPointMeasure y
  let B := jumpSet (d := d) x
  have hBmeas : MeasurableSet B := measurableSet_jumpSet x
  have hBb : Bornology.IsBounded B := isBounded_jumpSet hx
  have hzero : ∀ n : ℕ, μ (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) = 0 := by
    intro n
    have hnot : ¬ τ ≤ (n : ℝ≥0) := by
      rw [hτtop]
      exact not_le_of_gt (WithTop.coe_lt_top (n : ℝ≥0))
    have hlt : ¬ (1 : ℝ) ≤ (μ (Set.Ioc 0 (n : ℝ≥0) ×ˢ B)).toReal := fun h => hnot ((hτle n).2 h)
    have hfin : μ (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) ≠ ∞ :=
      (isBoundedlyFinite_jumpPointMeasure hy).measure_lt_top_of_isBounded
        ((Metric.isBounded_Ioc (0 : ℝ≥0) (n : ℝ≥0)).prod hBb) |>.ne
    by_contra hne
    have hmeas : MeasurableSet (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) := measurableSet_Ioc.prod hBmeas
    obtain ⟨m, hm⟩ := isPointMeasure_jumpPointMeasure hy (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) hmeas
      ((Metric.isBounded_Ioc (0 : ℝ≥0) (n : ℝ≥0)).prod hBb)
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := Nat.eq_zero_of_not_pos h0
      exact hne (by rw [hm, this]; simp)
    have hge : (1 : ℝ) ≤ (μ (Set.Ioc 0 (n : ℝ≥0) ×ˢ B)).toReal := by
      rw [hm, ENNReal.toReal_natCast]
      exact_mod_cast hm0
    exact hlt hge
  have hsub : (Set.univ ×ˢ B : Set 𝐉) ⊆
      ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) ∪
        ⋃ n : ℕ, (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) := by
    rintro ⟨t, z⟩ ⟨-, hz⟩
    by_cases ht : t = 0
    · subst ht
      exact Or.inl ⟨rfl, trivial⟩
    · right
      have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact Set.mem_iUnion.2 ⟨n, ⟨htpos, hn⟩, hz⟩
  have h0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0 := jumpPointMeasure_zero_prod hy
  have hu : μ (({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) ∪
      ⋃ n : ℕ, (Set.Ioc 0 (n : ℝ≥0) ×ˢ B)) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨h0, measure_iUnion_null fun n => hzero n⟩
  exact measure_mono_null hsub hu

private lemma jumpPointMeasure_Iio_prod_eq_zero
    {y : ℝ≥0 → 𝐄} (hy : IsCadlag y) {x : ℝ≥0} (hx : 0 < x)
    {τ : WithTop ℝ≥0} {t0 : ℝ≥0} (hτt : τ = (t0 : WithTop ℝ≥0))
    (hτle : ∀ t : ℝ≥0, τ ≤ t ↔
      (1 : ℝ) ≤ (jumpPointMeasure y (Set.Ioc 0 t ×ˢ jumpSet (d := d) x)).toReal) :
    jumpPointMeasure y (Set.Iio t0 ×ˢ jumpSet (d := d) x) = 0 := by
  let μ := jumpPointMeasure y
  let B := jumpSet (d := d) x
  have hBmeas : MeasurableSet B := measurableSet_jumpSet x
  have hBb : Bornology.IsBounded B := isBounded_jumpSet hx
  have hmeas : MeasurableSet (Set.Iio t0 ×ˢ B) := measurableSet_Iio.prod hBmeas
  by_contra hne
  obtain ⟨s, v, hs, hsv, hmem⟩ := (jumpPointMeasure_ne_zero_iff hy hmeas).1 hne
  have hst : s < t0 := hmem.1
  have hnot : ¬ τ ≤ s := by
    rw [hτt]
    exact not_le_of_gt (WithTop.coe_lt_coe.2 hst)
  have hlt : ¬ (1 : ℝ) ≤ (μ (Set.Ioc 0 s ×ˢ B)).toReal := fun h => hnot ((hτle s).2 h)
  have hsing : μ {(s, v)} = 1 := by
    rw [jumpPointMeasure_singleton hy (s, v)]
    simp [hs, hsv]
  have hsub : ({(s, v)} : Set 𝐉) ⊆ Set.Ioc 0 s ×ˢ B := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨⟨hs, le_rfl⟩, hmem.2⟩
  have hge : (1 : ℝ≥0∞) ≤ μ (Set.Ioc 0 s ×ˢ B) := by
    rw [← hsing]
    exact measure_mono hsub
  have hfin : μ (Set.Ioc 0 s ×ˢ B) ≠ ∞ :=
    (isBoundedlyFinite_jumpPointMeasure hy).measure_lt_top_of_isBounded
      ((Metric.isBounded_Ioc (0 : ℝ≥0) s).prod hBb) |>.ne
  have hge_real : (1 : ℝ) ≤ (μ (Set.Ioc 0 s ×ˢ B)).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfin hge
  exact hlt hge_real

private lemma jumpPointMeasure_Iic_prod_eq_one
    {y : ℝ≥0 → 𝐄} (hy : IsCadlag y) {x : ℝ≥0} (hx : 0 < x)
    {τ : WithTop ℝ≥0} {t0 : ℝ≥0} (hτt : τ = (t0 : WithTop ℝ≥0))
    (hτle : ∀ t : ℝ≥0, τ ≤ t ↔
      (1 : ℝ) ≤ (jumpPointMeasure y (Set.Ioc 0 t ×ˢ jumpSet (d := d) x)).toReal) :
    jumpPointMeasure y (Set.Iic t0 ×ˢ jumpSet (d := d) x) = 1 := by
  let μ := jumpPointMeasure y
  let B := jumpSet (d := d) x
  have hBmeas : MeasurableSet B := measurableSet_jumpSet x
  have hBb : Bornology.IsBounded B := isBounded_jumpSet hx
  have hIio : μ (Set.Iio t0 ×ˢ B) = 0 :=
    jumpPointMeasure_Iio_prod_eq_zero hy hx hτt hτle
  have hge_real : (1 : ℝ) ≤ (μ (Set.Ioc 0 t0 ×ˢ B)).toReal :=
    (hτle t0).1 hτt.le
  have hfin : μ (Set.Ioc 0 t0 ×ˢ B) ≠ ∞ :=
    (isBoundedlyFinite_jumpPointMeasure hy).measure_lt_top_of_isBounded
      ((Metric.isBounded_Ioc (0 : ℝ≥0) t0).prod hBb) |>.ne
  have hge : (1 : ℝ≥0∞) ≤ μ (Set.Ioc 0 t0 ×ˢ B) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by simp,
      ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hge_real
  have hle : μ (Set.Ioc 0 t0 ×ˢ B) ≤ 1 := by
    have hsub : (Set.Ioc 0 t0 ×ˢ B : Set 𝐉) ⊆
        (Set.Iio t0 ×ˢ B) ∪ ({t0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) := by
      rintro ⟨s, z⟩ ⟨⟨hs0, hst⟩, hz⟩
      rcases lt_or_eq_of_le hst with hlt | rfl
      · exact Or.inl ⟨hlt, hz⟩
      · exact Or.inr ⟨rfl, trivial⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hIio, zero_add]
    exact jumpPointMeasure_singleton_prod_le_one hy t0
  have hIoc : μ (Set.Ioc 0 t0 ×ˢ B) = 1 := le_antisymm hle hge
  have hIic_ge : (1 : ℝ≥0∞) ≤ μ (Set.Iic t0 ×ˢ B) := by
    rw [← hIoc]
    exact measure_mono (Set.prod_mono Set.Ioc_subset_Iic_self subset_rfl)
  have hIic_le : μ (Set.Iic t0 ×ˢ B) ≤ 1 := by
    have hsub : (Set.Iic t0 ×ˢ B : Set 𝐉) ⊆
        ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) ∪ (Set.Ioc 0 t0 ×ˢ B) := by
      rintro ⟨s, z⟩ ⟨hst, hz⟩
      simp only [Set.mem_Iic] at hst
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h0 | hpos
      · exact Or.inl ⟨h0.symm, trivial⟩
      · exact Or.inr ⟨⟨hpos, hst⟩, hz⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [jumpPointMeasure_zero_prod hy, zero_add, hIoc]
  exact le_antisymm hIic_le hIic_ge

/-- The positive thresholds `1/(n+1)` used to exhaust the event of a positive jump. -/
private noncomputable def jumpThreshold (n : ℕ) : ℝ≥0 := (1 : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma exists_pos_jumpThreshold_lt {S : ℝ≥0∞} (hS : 0 < S) :
    ∃ n : ℕ, (jumpThreshold n : ℝ≥0∞) < S := by
  by_cases htop : S = ⊤
  · refine ⟨0, ?_⟩
    rw [htop]
    norm_num [jumpThreshold]
  · have hSreal : 0 < S.toReal := ENNReal.toReal_pos hS.ne' htop
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hSreal
    refine ⟨n, ?_⟩
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_toReal htop]
    have hcoe : ((jumpThreshold n : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by
      simp only [jumpThreshold, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff hSreal).2 hn

private lemma measure_lt_totalSup_pathJump_le_of_isTangential_pos
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) {x : ℝ≥0} (hx : 0 < x) :
    P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} ≤
      2 * P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} := by
  classical
  obtain ⟨ν, C, A, hXlc, hYlc⟩ := hXY
  obtain ⟨ξ, hξ_eq, hξ_comp⟩ := hXlc.exists_isCompensatorMeasure
  obtain ⟨ξ', hξ'_eq, hξ'_comp⟩ := hYlc.exists_isCompensatorMeasure
  have hξ_src : IsMarkedRandomMeasure ξ := hξ_comp.source
  have hξ'_src : IsMarkedRandomMeasure ξ' := hξ'_comp.source
  have hξ_adapt : IsAdaptedMeasure 𝓕 ξ :=
    Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hξ_comp
  have hξ'_adapt : IsAdaptedMeasure 𝓕 ξ' :=
    Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hξ'_comp
  have hXsm : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ X t ω i) := by
    obtain ⟨M, hM, -⟩ := hXlc.exists_isContinuousMartingalePart
    exact fun i => (hM i).isSemimartingale
  have hYsm : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ Y t ω i) := by
    obtain ⟨M, hM, -⟩ := hYlc.exists_isContinuousMartingalePart
    exact fun i => (hM i).isSemimartingale
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := (JumpWindows.windows h𝓕 hXsm).2.1
  have hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω := (JumpWindows.windows h𝓕 hYsm).2.1
  let B : Set (JumpVector 𝐄) := jumpSet (d := d) x
  have hBmeas : MeasurableSet B := measurableSet_jumpSet x
  have hBb : Bornology.IsBounded B := isBounded_jumpSet hx
  let N : ℝ≥0 → Ω → ℝ := markProcess ξ' B
  have hNinc : IsIncreasingProcess 𝓕 N :=
    Kallenberg.isIncreasingProcess_markProcess hξ'_src hξ'_adapt hBmeas hBb
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (1 : ℝ) ≤ N p.1 p.2}
  have hτle : ∀ (ω : Ω) (t : ℝ≥0), τ ω ≤ t ↔ (1 : ℝ) ≤ N t ω := fun ω t =>
    debut_level_le_iff (hNinc.mono ω) (hNinc.isRightContinuous ω) 1 t
  have hτ : IsStoppingTime 𝓕 τ := fun t => by
    have hset : {ω : Ω | τ ω ≤ t} = {ω : Ω | (1 : ℝ) ≤ N t ω} := by
      ext ω
      exact hτle ω t
    rw [hset]
    exact hNinc.adapted t measurableSet_Ici
  let w : ℝ≥0 → Ω → ℝ := fun t ω => if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0
  have hwad : Adapted 𝓕 w := fun t => by
    have hsetmeas : MeasurableSet[𝓕 t] {ω : Ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
      simpa using hτ.measurableSet_ge t
    have hEq : w t = {ω : Ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | (t : WithTop ℝ≥0) ≤ τ ω} from h)]
        dsimp only [w]
        exact ite_eq_left h
      · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | (t : WithTop ℝ≥0) ≤ τ ω} from h)]
        dsimp only [w]
        exact ite_eq_right h
    rw [hEq]
    exact Measurable.indicator measurable_const hsetmeas
  have hwstrong : StronglyAdapted 𝓕 w := hwad.stronglyAdapted
  have hwlc : ∀ ω, IsLeftContinuous fun t => w t ω := by
    intro ω a
    change Tendsto (fun t : ℝ≥0 => w t ω) (𝓝[Set.Iio a] a) (𝓝 (w a ω))
    rcases eq_or_ne (τ ω) ⊤ with htop | hne
    · have hfun : (fun t : ℝ≥0 => w t ω) = fun _ => (1 : ℝ) := by
        funext t
        dsimp only [w]
        rw [htop]
        exact ite_eq_left le_top
      have ha1 : w a ω = 1 := congrFun hfun a
      rw [hfun, ha1]
      exact tendsto_const_nhds
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hτr : τ ω = (r : WithTop ℝ≥0) := hr.symm
      by_cases har : a ≤ r
      · have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, w t ω = (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hta : t < a := ht
          have hle : t ≤ r := hta.le.trans har
          dsimp only [w]
          exact ite_eq_left (by rw [hτr]; exact WithTop.coe_le_coe.2 hle)
        have ha1 : w a ω = 1 := by
          dsimp only [w]
          exact ite_eq_left (by rw [hτr]; exact WithTop.coe_le_coe.2 har)
        rw [ha1]
        exact tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
      · have hra : r < a := lt_of_not_ge har
        have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, w t ω = (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hra), self_mem_nhdsWithin] with t hrt _
          dsimp only [w]
          exact ite_eq_right (by rw [hτr]; exact not_le_of_gt (WithTop.coe_lt_coe.2 hrt))
        have ha0 : w a ω = 0 := by
          dsimp only [w]
          exact ite_eq_right (by rw [hτr]; exact not_le_of_gt (WithTop.coe_lt_coe.2 hra))
        rw [ha0]
        exact tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  have hwpred : IsStronglyPredictable 𝓕 w :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hwstrong hwlc
  let v : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ≥0∞) else 0
  have hvmeas : Measurable[𝓕.predictable] (Function.uncurry v) := by
    have hwmeas : Measurable[𝓕.predictable] (Function.uncurry w) := hwpred.measurable
    have hEq : Function.uncurry v = fun p : ℝ≥0 × Ω => ENNReal.ofReal (Function.uncurry w p) := by
      funext p
      rcases p with ⟨t, ω⟩
      by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
      · have hv : v t ω = (1 : ℝ≥0∞) := by
          dsimp only [v]
          exact ite_eq_left h
        have hw : w t ω = (1 : ℝ) := by
          dsimp only [w]
          exact ite_eq_left h
        change v t ω = ENNReal.ofReal (w t ω)
        rw [hv, hw]
        simp
      · have hv : v t ω = (0 : ℝ≥0∞) := by
          dsimp only [v]
          exact ite_eq_right h
        have hw : w t ω = (0 : ℝ) := by
          dsimp only [w]
          exact ite_eq_right h
        change v t ω = ENNReal.ofReal (w t ω)
        rw [hv, hw]
        simp
    rw [hEq]
    exact hwmeas.ennreal_ofReal
  let V : ℝ≥0 → Ω → JumpVector 𝐄 → ℝ≥0∞ :=
    fun t ω z => v t ω * B.indicator (fun _ => (1 : ℝ≥0∞)) z
  have hVpred : IsPredictableOnMarks 𝓕 V :=
    Kallenberg.isPredictableOnMarks_mul hvmeas (Measurable.indicator measurable_const hBmeas)
  let C_X : Ω → ℝ≥0∞ := fun ω => markedLIntegral V ξ ω
  let C_Y : Ω → ℝ≥0∞ := fun ω => markedLIntegral V ξ' ω
  have hCX_meas : Measurable C_X :=
    Kallenberg.Internal.Discounted.measurable_markedLIntegral (𝓕 := 𝓕) (S := JumpVector 𝐄) hξ_src hVpred
  have hCY_meas : Measurable C_Y :=
    Kallenberg.Internal.Discounted.measurable_markedLIntegral (𝓕 := 𝓕) (S := JumpVector 𝐄) hξ'_src hVpred
  have hcomp_eq : ∫⁻ ω, C_X ω ∂P = ∫⁻ ω, C_Y ω ∂P := by
    have h1 := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure
      (𝓕 := 𝓕) (P := P) (ξ := ξ) (ξ' := ν) h𝓕 hξ_comp hVpred
    have h2 := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure
      (𝓕 := 𝓕) (P := P) (ξ := ξ') (ξ' := ν) h𝓕 hξ'_comp hVpred
    exact h1.trans h2.symm
  have hCY_ae : ∀ᵐ ω ∂P, C_Y ω = (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [hξ'_eq, hYcad] with ω hξ'ω hYcadω
    have hτle' : ∀ t : ℝ≥0, τ ω ≤ t ↔
        (1 : ℝ) ≤ (jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 t ×ˢ B)).toReal := by
      intro t
      rw [hτle ω t]
      simp only [N, markProcess, hξ'ω, jumpMeasure]
    have hCY_eq : C_Y ω = jumpPointMeasure (fun s => Y s ω)
        ({p : ℝ≥0 × JumpVector 𝐄 | (p.1 : WithTop ℝ≥0) ≤ τ ω} ∩ (Set.univ ×ˢ B)) := by
      dsimp only [C_Y]
      rw [markedLIntegral_le_debut_eq_measure hBmeas]
      simp only [hξ'ω, jumpMeasure]
    rcases eq_or_ne (τ ω) ⊤ with htop | hne
    · have hset : ({p : ℝ≥0 × JumpVector 𝐄 | (p.1 : WithTop ℝ≥0) ≤ τ ω} ∩
          (Set.univ ×ˢ B)) = Set.univ ×ˢ B := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [htop]
        exact ⟨fun h => h.2, fun h => ⟨le_top, h⟩⟩
      have hzero := jumpPointMeasure_univ_prod_eq_zero (d := d) hYcadω hx htop hτle'
      have hnotlt : ¬ τ ω < ⊤ := by rw [htop]; exact not_lt_of_ge le_top
      rw [hCY_eq, hset, hzero, ite_eq_right hnotlt]
    · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp hne
      have hτt : τ ω = (t0 : WithTop ℝ≥0) := ht0.symm
      have hset : ({p : ℝ≥0 × JumpVector 𝐄 | (p.1 : WithTop ℝ≥0) ≤ τ ω} ∩
          (Set.univ ×ˢ B)) = Set.Iic t0 ×ˢ B := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq,
          Set.mem_Iic]
        rw [hτt, WithTop.coe_le_coe]
      have hone := jumpPointMeasure_Iic_prod_eq_one (d := d) hYcadω hx hτt hτle'
      have hlt : τ ω < ⊤ := by rw [hτt]; exact WithTop.coe_lt_top t0
      rw [hCY_eq, hset, hone, ite_eq_left hlt]
  have hAY_ae : ∀ᵐ ω ∂P,
      ω ∈ {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} ↔ τ ω < ⊤ := by
    filter_upwards [hξ'_eq, hYcad] with ω hξ'ω hYcadω
    have hτle' : ∀ t : ℝ≥0, τ ω ≤ t ↔
        (1 : ℝ) ≤ (jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 t ×ˢ B)).toReal := by
      intro t
      rw [hτle ω t]
      simp only [N, markProcess, hξ'ω, jumpMeasure]
    constructor
    · intro hA
      change (x : ℝ≥0∞) < ⨆ t : ℝ≥0, ‖pathJump (fun s => Y s ω) t‖ₑ at hA
      obtain ⟨t, ht⟩ := lt_iSup_iff.mp hA
      rw [nnreal_lt_enorm_iff] at ht
      have htpos : 0 < t := by
        rcases eq_or_ne t 0 with rfl | hne0
        · rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq, norm_zero] at ht
          exact absurd ht (not_lt_of_ge (NNReal.coe_nonneg x))
        · exact pos_iff_ne_zero.mpr hne0
      have hne_jump : pathJump (fun s => Y s ω) t ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ht
        exact not_lt_of_ge (NNReal.coe_nonneg x) ht
      let v : JumpVector 𝐄 := ⟨pathJump (fun s => Y s ω) t, hne_jump⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have hmem : (t, v) ∈ Set.Ioc 0 (n : ℝ≥0) ×ˢ B := ⟨⟨htpos, hn⟩, ht⟩
      have hsing : jumpPointMeasure (fun s => Y s ω) {(t, v)} = 1 := by
        rw [jumpPointMeasure_singleton hYcadω (t, v)]
        exact ite_eq_left ⟨htpos, rfl⟩
      have hge : (1 : ℝ≥0∞) ≤
          jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) := by
        rw [← hsing]
        exact measure_mono (Set.singleton_subset_iff.mpr hmem)
      have hfin : jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) ≠ ∞ :=
        (isBoundedlyFinite_jumpPointMeasure hYcadω).measure_lt_top_of_isBounded
          ((Metric.isBounded_Ioc (0 : ℝ≥0) (n : ℝ≥0)).prod hBb) |>.ne
      have hge_real : (1 : ℝ) ≤
          (jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 (n : ℝ≥0) ×ˢ B)).toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono hfin hge
      have hle_n : τ ω ≤ (n : ℝ≥0) :=
        (hτle' (n : ℝ≥0)).2 (by simpa [jumpMeasure] using hge_real)
      exact lt_of_le_of_lt hle_n (WithTop.coe_lt_top (n : ℝ≥0))
    · intro hlt
      obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
      have hge_real : (1 : ℝ) ≤
          (jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 t0 ×ˢ B)).toReal :=
        (hτle' t0).1 ht0.ge
      have hpos : 0 < jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 t0 ×ˢ B) := by
        by_contra h0
        have h0' : jumpPointMeasure (fun s => Y s ω) (Set.Ioc 0 t0 ×ˢ B) = 0 :=
          nonpos_iff_eq_zero.mp (not_lt.mp h0)
        rw [h0', ENNReal.toReal_zero] at hge_real
        linarith
      have hmeas : MeasurableSet (Set.Ioc 0 t0 ×ˢ B) := measurableSet_Ioc.prod hBmeas
      obtain ⟨s, v, hs, hsv, hmem⟩ :=
        (jumpPointMeasure_ne_zero_iff hYcadω hmeas).1 (ne_of_gt hpos)
      have hvB : v ∈ B := hmem.2
      have hnorm : (x : ℝ) < ‖pathJump (fun s => Y s ω) s‖ := by
        change (x : ℝ) < ‖v.val‖ at hvB
        rw [← hsv] at hvB
        exact hvB
      change (x : ℝ≥0∞) < ⨆ t : ℝ≥0, ‖pathJump (fun s => Y s ω) t‖ₑ
      exact lt_of_lt_of_le (nnreal_lt_enorm_iff.mpr hnorm)
        (le_iSup (fun t => ‖pathJump (fun s => Y s ω) t‖ₑ) s)
  have hAX_ae : ∀ᵐ ω ∂P, ω ∈ {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} →
      (1 : ℝ≥0∞) ≤ C_X ω + (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [hξ_eq, hXcad] with ω hξω hXcadω hA
    by_cases hτtop : τ ω = ⊤
    · have hCX_univ : C_X ω =
          jumpPointMeasure (fun s => X s ω) (Set.univ ×ˢ B) := by
        dsimp only [C_X]
        rw [markedLIntegral_le_debut_eq_measure hBmeas]
        have hset : ({p : ℝ≥0 × JumpVector 𝐄 | (p.1 : WithTop ℝ≥0) ≤ τ ω} ∩
            (Set.univ ×ˢ B)) = Set.univ ×ˢ B := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
          rw [hτtop]
          exact ⟨fun h => h.2, fun h => ⟨le_top, h⟩⟩
        rw [hset]
        simp only [hξω, jumpMeasure]
      have hge : (1 : ℝ≥0∞) ≤
          jumpPointMeasure (fun s => X s ω) (Set.univ ×ˢ B) := by
        have hA' := hA
        change (x : ℝ≥0∞) < ⨆ t : ℝ≥0, ‖pathJump (fun s => X s ω) t‖ₑ at hA'
        obtain ⟨t, ht⟩ := lt_iSup_iff.mp hA'
        rw [nnreal_lt_enorm_iff] at ht
        have htpos : 0 < t := by
          rcases eq_or_ne t 0 with rfl | hne0
          · rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq, norm_zero] at ht
            exact absurd ht (not_lt_of_ge (NNReal.coe_nonneg x))
          · exact pos_iff_ne_zero.mpr hne0
        have hne_jump : pathJump (fun s => X s ω) t ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at ht
          exact not_lt_of_ge (NNReal.coe_nonneg x) ht
        let v : JumpVector 𝐄 := ⟨pathJump (fun s => X s ω) t, hne_jump⟩
        have hmem : (t, v) ∈ Set.univ ×ˢ B := ⟨trivial, ht⟩
        have hsing : jumpPointMeasure (fun s => X s ω) {(t, v)} = 1 := by
          rw [jumpPointMeasure_singleton hXcadω (t, v)]
          exact ite_eq_left ⟨htpos, rfl⟩
        rw [← hsing]
        exact measure_mono (Set.singleton_subset_iff.mpr hmem)
      have hnotlt : ¬ τ ω < ⊤ := by rw [hτtop]; exact not_lt_of_ge le_top
      rw [ite_eq_right hnotlt, add_zero, hCX_univ]
      exact hge
    · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr hτtop
      rw [ite_eq_left hlt]
      have hnonneg : (0 : ℝ≥0∞) ≤ C_X ω := zero_le
      calc (1 : ℝ≥0∞) = 0 + 1 := by simp
        _ ≤ C_X ω + 1 := add_le_add hnonneg (le_refl 1)
  have hτlt_meas : MeasurableSet {ω : Ω | τ ω < ⊤} := by
    have heq : {ω : Ω | τ ω < ⊤} = ⋃ n : ℕ, {ω : Ω | τ ω ≤ (n : ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
        obtain ⟨n, hn⟩ := exists_nat_ge r
        refine ⟨n, ?_⟩
        rw [← hr]
        exact WithTop.coe_le_coe.2 hn
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      𝓕.le (n : ℝ≥0) _ (hτ.measurableSet_le (n : ℝ≥0))
  let S : Set Ω := {ω : Ω | (1 : ℝ≥0∞) ≤ C_X ω + (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0)}
  have hS_meas : MeasurableSet S := by
    have hind_meas : Measurable fun ω : Ω => (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0) := by
      have hEq : (fun ω : Ω => (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0)) =
          {ω : Ω | τ ω < ⊤}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        by_cases h : τ ω < ⊤
        · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | τ ω < ⊤} from h)]
          exact ite_eq_left h
        · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | τ ω < ⊤} from h)]
          exact ite_eq_right h
      rw [hEq]
      exact Measurable.indicator measurable_const hτlt_meas
    exact measurableSet_le measurable_const (hCX_meas.add hind_meas)
  have hAX_le : ({ω : Ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} : Set Ω) ≤ᵐ[P] S := by
    filter_upwards [hAX_ae] with ω hω hmem
    exact hω hmem
  have hPX_le : P {ω : Ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} ≤ P S :=
    measure_mono_ae hAX_le
  have hPS_le : P S ≤ ∫⁻ ω, C_X ω ∂P + P {ω : Ω | τ ω < ⊤} := by
    calc P S = ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
          (lintegral_indicator_one hS_meas).symm
      _ ≤ ∫⁻ ω, (C_X ω + (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0)) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ S
          · rw [Set.indicator_of_mem hω]
            exact hω
          · rw [Set.indicator_of_notMem hω]
            exact zero_le
      _ = ∫⁻ ω, C_X ω ∂P + ∫⁻ ω, (if τ ω < ⊤ then (1 : ℝ≥0∞) else 0) ∂P := by
          rw [lintegral_add_left hCX_meas]
      _ = ∫⁻ ω, C_X ω ∂P + P {ω : Ω | τ ω < ⊤} := by
          congr 1
          rw [← lintegral_indicator_one hτlt_meas]
          refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp [Set.indicator_apply]
  have hCY_int : ∫⁻ ω, C_Y ω ∂P = P {ω : Ω | τ ω < ⊤} := by
    rw [← lintegral_indicator_one hτlt_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hCY_ae] with ω hω
    rw [hω]
    simp [Set.indicator_apply]
  have hPY_eq : P {ω : Ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} =
      P {ω : Ω | τ ω < ⊤} := by
    refine measure_congr ?_
    filter_upwards [hAY_ae] with ω hω
    exact propext hω
  calc P {ω : Ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω}
      ≤ P S := hPX_le
    _ ≤ ∫⁻ ω, C_X ω ∂P + P {ω : Ω | τ ω < ⊤} := hPS_le
    _ = P {ω : Ω | τ ω < ⊤} + P {ω : Ω | τ ω < ⊤} := by
        rw [hcomp_eq, hCY_int]
    _ = 2 * P {ω : Ω | τ ω < ⊤} := by rw [two_mul]
    _ = 2 * P {ω : Ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} := by
        rw [hPY_eq]

end JumpTail

section TailComparison

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- In [kallenberg2021], Lemma 16.23 (i), if `X` and `Y` are tangential, then
`P {(ΔX)* > x} ≤ 2 P {(ΔY)* > x}` for `x ≥ 0`, where `(ΔX)* = sup_t ‖ΔX_t‖` and similarly for `Y`.
It is not needed that the processes be increasing or locally symmetric. -/
theorem measure_lt_totalSup_pathJump_le_of_isTangential (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (x : ℝ≥0) :
    P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} ≤ 2 * P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with hx0 | hxpos
  · rw [← hx0]
    let E : ℕ → Set Ω := fun n => {ω : Ω | (JumpTail.jumpThreshold n : ℝ≥0∞) <
      totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω}
    let F : ℕ → Set Ω := fun n => {ω : Ω | (JumpTail.jumpThreshold n : ℝ≥0∞) <
      totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω}
    have hthresh_pos : ∀ n : ℕ, (0 : ℝ≥0) < JumpTail.jumpThreshold n := by
      intro n
      unfold JumpTail.jumpThreshold
      positivity
    have hthresh_anti : Antitone JumpTail.jumpThreshold := by
      intro a b hab
      unfold JumpTail.jumpThreshold
      have hba : ((a : ℝ≥0) + 1) ≤ ((b : ℝ≥0) + 1) := by
        exact add_le_add (Nat.cast_le.mpr hab) le_rfl
      exact one_div_le_one_div_of_le (by positivity) hba
    have hEX : {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} =
        ⋃ n : ℕ, E n := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
      constructor
      · intro h0
        obtain ⟨n, hn⟩ := JumpTail.exists_pos_jumpThreshold_lt h0
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ (JumpTail.jumpThreshold n : ℝ≥0∞)) hn
    have hEY : {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} =
        ⋃ n : ℕ, F n := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F]
      constructor
      · intro h0
        obtain ⟨n, hn⟩ := JumpTail.exists_pos_jumpThreshold_lt h0
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ (JumpTail.jumpThreshold n : ℝ≥0∞)) hn
    have hmonoE : Monotone E := by
      intro a b hab ω hω
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hthresh_anti hab)) hω
    have hmonoF : Monotone F := by
      intro a b hab ω hω
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hthresh_anti hab)) hω
    have hPX_eq : P {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} =
        ⨆ n : ℕ, P (E n) := by
      rw [hEX]
      exact hmonoE.measure_iUnion
    have hPY_eq : P {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} =
        ⨆ n : ℕ, P (F n) := by
      rw [hEY]
      exact hmonoF.measure_iUnion
    have hle (n : ℕ) : P (E n) ≤ 2 * P (F n) :=
      JumpTail.measure_lt_totalSup_pathJump_le_of_isTangential_pos h𝓕 hXY (hthresh_pos n)
    calc P {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω}
        = ⨆ n : ℕ, P (E n) := hPX_eq
      _ ≤ ⨆ n : ℕ, 2 * P (F n) :=
          iSup_le fun n => (hle n).trans (le_iSup (fun k => 2 * P (F k)) n)
      _ = 2 * ⨆ n : ℕ, P (F n) := (ENNReal.mul_iSup 2 (fun n => P (F n))).symm
      _ = 2 * P {ω : Ω | (0 : ℝ≥0) < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} := by
          rw [hPY_eq]
  · exact JumpTail.measure_lt_totalSup_pathJump_le_of_isTangential_pos h𝓕 hXY hxpos

namespace JumpTail

/-- In [kallenberg2021], Lemma 16.23 (i), if `X` and `Y` are tangential, then
`P {(ΔX)* > x} ≤ 2 P {(ΔY)* > x}` for `x ≥ 0`, where `(ΔX)* = sup_t ‖ΔX_t‖` and similarly for `Y`.
It is not needed that the processes be increasing or locally symmetric. -/
theorem compare (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (x : ℝ≥0) :
    P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} ≤
      2 * P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} :=
  measure_lt_totalSup_pathJump_le_of_isTangential h𝓕 hXY x

end JumpTail

end TailComparison

end Kallenberg.Internal.Semimartingales
