/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.ExcursionOrder
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `sInf_image_add_withTop`
import all Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Markov.StrongMarkov

/-! # Auxiliary results: Censoring after the smaller exit

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Excursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Translating the infimum of a set of nonnegative times by a finite time commutes with testing it
strictly below a bound. -/
private lemma add_sInf_lt_iff {s : ℝ≥0} {U : Set ℝ≥0} {c : WithTop ℝ≥0} :
    ((s : WithTop ℝ≥0) + sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) '' U)) < c ↔
      ∃ u ∈ U, ((s : WithTop ℝ≥0) + (u : WithTop ℝ≥0)) < c := by
  rw [← sInf_image_add_withTop s U, sInf_lt_iff]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, hvc⟩
    refine ⟨u, hu, ?_⟩
    change ((s + u : ℝ≥0) : WithTop ℝ≥0) < c at hvc
    rwa [WithTop.coe_add] at hvc
  · rintro ⟨u, hu, huc⟩
    refine ⟨((s + u : ℝ≥0) : WithTop ℝ≥0), ⟨u, hu, rfl⟩, ?_⟩
    change ((s + u : ℝ≥0) : WithTop ℝ≥0) < c
    rwa [WithTop.coe_add]

/-- Censoring a stopping time by another stopping time preserves the stopping-time property. -/
private lemma isStoppingTime_censor {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {a ζ : ContinuousPath E → WithTop ℝ≥0}
    (hζ : IsStoppingTime (Filtration.pathRightCont (S := E) Continuous) ζ)
    (ha : IsStoppingTime (Filtration.pathRightCont (S := E) Continuous) a) :
    IsStoppingTime (Filtration.pathRightCont (S := E) Continuous)
      (fun ω => if a ω < ζ ω then a ω else ⊤) := by
  intro t
  have hle : MeasurableSet[ha.ambientSpace] {ω | a ω < ζ ω} := by
    have h1 : MeasurableSet[ha.ambientSpace] {ω | ζ ω ≤ a ω} :=
      (Kallenberg.measurableSet_ambientSpace_inter_le hζ ha).2.1
    have h2 : MeasurableSet[ha.ambientSpace] {ω | ζ ω ≤ a ω}ᶜ := h1.compl
    convert h2 using 1
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hset : {ω | (if a ω < ζ ω then a ω else ⊤) ≤ t} =
      {ω | a ω < ζ ω} ∩ {ω | a ω ≤ t} := by
    ext ω
    by_cases h : a ω < ζ ω
    · simp [h]
    · simp only [h, ite_false, Set.mem_inter_iff, Set.mem_ofPred_eq, false_and, iff_false]
      exact WithTop.not_top_le_coe t
  rw [hset]
  exact hle.2 t

open Classical in
/-- Rewrite the next hitting time as the first visit to `K` after the first exit from `D`
following the preceding hitting time, censored against the original exit from `D'`. -/
theorem ExcursionStops.restart {E : Type*} [TopologicalSpace E] {D D' K : Set E}
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hK : IsClosed K) (hKD : K ⊆ D)
    (j : ℕ) (ω : ContinuousPath E) :
    let σ := iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D)
    let a := iteratedTime ContinuousPath.shift σ
      (hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K) ω
    excursionHittingTime D D' K (j + 1) ω = if a < domainExitTime D' ω then a else ⊤ := by
  have _ : IsOpen D' := hD'
  dsimp only
  set σ : ContinuousPath E → WithTop ℝ≥0 :=
    iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D)
  set H : ContinuousPath E → WithTop ℝ≥0 :=
    hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K
  set a : WithTop ℝ≥0 := iteratedTime ContinuousPath.shift σ H ω
  have hblock := (ExcursionOrder.block hD hDD' hK hKD ω j).2.2.2
  change ∀ b : WithTop ℝ≥0, excursionHittingTime D D' K (j + 1) ω < b ↔
    ∃ t : ℝ≥0, σ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) < domainExitTime D' ω ∧
      (t : WithTop ℝ≥0) < b ∧ ω.1 t ∈ K at hblock
  rcases hσ : σ ω with _ | s
  · have ha : a = ⊤ := by
      change iteratedTime ContinuousPath.shift σ H ω = ⊤
      rw [iteratedTime_of_eq_top ContinuousPath.shift H hσ]
    have hR : (if a < domainExitTime D' ω then a else ⊤) = ⊤ := by
      rw [ha]
      exact ite_eq_right not_top_lt
    rw [hR]
    have hτ : ¬ excursionHittingTime D D' K (j + 1) ω < (⊤ : WithTop ℝ≥0) := by
      intro hlt
      obtain ⟨t, hσt, -⟩ := (hblock ⊤).1 hlt
      rw [hσ] at hσt
      exact not_top_lt hσt
    by_contra hne
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hr] at hτ
    exact hτ (WithTop.coe_lt_top r)
  · have ha : a = (s : WithTop ℝ≥0) + H (ω.shift s) := by
      change iteratedTime ContinuousPath.shift σ H ω = _
      rw [iteratedTime_of_eq_coe ContinuousPath.shift H hσ]
    have hstep : ∀ b : WithTop ℝ≥0,
        excursionHittingTime D D' K (j + 1) ω < b ↔
          ∃ u : ℝ≥0, 0 < u ∧ (ω.shift s).1 u ∈ K ∧
            ((s : WithTop ℝ≥0) + (u : WithTop ℝ≥0)) < min (domainExitTime D' ω) b := by
      intro b
      rw [hblock b, hσ]
      constructor
      · rintro ⟨t, hst, hζ, hb, htK⟩
        have hst' : s < t := WithTop.coe_lt_coe.1 hst
        obtain ⟨u, rfl⟩ := exists_add_of_le hst'.le
        refine ⟨u, pos_of_lt_add_right hst', ?_, ?_⟩
        · change ω.1 (u + s) ∈ K
          rwa [add_comm u s]
        · rw [WithTop.coe_add] at hζ hb
          exact lt_min hζ hb
      · rintro ⟨u, hu0, huK, hmin⟩
        obtain ⟨hζ, hb⟩ := lt_min_iff.1 hmin
        refine ⟨s + u, ?_, ?_, ?_, ?_⟩
        · exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right s hu0)
        · rwa [WithTop.coe_add]
        · rwa [WithTop.coe_add]
        · rw [add_comm s u]
          exact huK
    have hcuts : ∀ b : WithTop ℝ≥0,
        excursionHittingTime D D' K (j + 1) ω < b ↔
          (if a < domainExitTime D' ω then a else ⊤) < b := by
      intro b
      have hHval : H (ω.shift s) =
          sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) '' {u : ℝ≥0 | 0 < u ∧ (ω.shift s).1 u ∈ K}) :=
        rfl
      have h1 : (∃ u : ℝ≥0, 0 < u ∧ (ω.shift s).1 u ∈ K ∧
            ((s : WithTop ℝ≥0) + (u : WithTop ℝ≥0)) < min (domainExitTime D' ω) b) ↔
          ((s : WithTop ℝ≥0) + H (ω.shift s)) < min (domainExitTime D' ω) b := by
        rw [hHval]
        simpa only [Set.mem_ofPred_eq, and_assoc] using
          (add_sInf_lt_iff (s := s)
            (U := {u : ℝ≥0 | 0 < u ∧ (ω.shift s).1 u ∈ K})
            (c := min (domainExitTime D' ω) b)).symm
      rw [hstep b, h1, ha, lt_min_iff]
      by_cases hlt : ((s : WithTop ℝ≥0) + H (ω.shift s)) < domainExitTime D' ω
      · rw [ite_eq_left hlt]
        exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
      · rw [ite_eq_right hlt]
        exact ⟨fun h => absurd h.1 hlt, fun h => absurd h not_top_lt⟩
    let y : WithTop ℝ≥0 := if a < domainExitTime D' ω then a else ⊤
    have heq : excursionHittingTime D D' K (j + 1) ω = y := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd ((hcuts y).1 hlt) (lt_irrefl y)
      · exact absurd ((hcuts _).2 hgt) (lt_irrefl _)
    exact heq

section Green

variable {d : ℕ} {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], before Theorem 34.19: for open sets `D ⊆ D'` and a closed set `K ⊆ D`, the
hitting times `τ_j` are stopping times for the right-continuous filtration, although the quitting
times `γ_j` in their definition are not: `τ_{j+1}` is the first visit to `K` after the first exit
from `D` after `τ_j`, if this is before `ζ_{D'}`. -/
theorem isStoppingTime_excursionHittingTime (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (hKD : K ⊆ D) (j : ℕ) :
    IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (excursionHittingTime D D' K j) := by
  classical
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let H : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K
  have hH : IsStoppingTime 𝓕 H := by
    have h := isStoppingTime_domainExitTime (E := EuclideanSpace ℝ (Fin d)) (D := Kᶜ) hK.isOpen_compl
    have hEq : domainExitTime (Kᶜ : Set (EuclideanSpace ℝ (Fin d))) =
        hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K := by
      unfold domainExitTime
      rw [compl_compl]
    rw [hEq] at h
    exact h
  have hζ' : IsStoppingTime 𝓕 (domainExitTime D') := by
    simpa [𝓕] using isStoppingTime_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD'
  have hζD : IsStoppingTime 𝓕 (domainExitTime D) := by
    simpa [𝓕] using isStoppingTime_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD
  have hzero : IsStoppingTime 𝓕 (excursionHittingTime D D' K 0) := by
    have hc : IsStoppingTime 𝓕
        (fun ω => if H ω < domainExitTime D' ω then H ω else ⊤) :=
      isStoppingTime_censor hζ' hH
    convert hc using 1
    funext ω
    simp only [excursionHittingTime, hittingTimeBeforeExit, H]
  induction j with
  | zero => exact hzero
  | succ j ih =>
    let σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
      iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (domainExitTime D)
    have hσ : IsStoppingTime 𝓕 σ :=
      (Kallenberg.isStoppingTime_iteratedTime_continuousPath ih hζD)
    let a : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
      iteratedTime ContinuousPath.shift σ H
    have ha : IsStoppingTime 𝓕 a :=
      (Kallenberg.isStoppingTime_iteratedTime_continuousPath hσ hH)
    have hc : IsStoppingTime 𝓕
        (fun ω => if a ω < domainExitTime D' ω then a ω else ⊤) :=
      isStoppingTime_censor hζ' ha
    have hfun : excursionHittingTime D D' K (j + 1) =
        fun ω => if a ω < domainExitTime D' ω then a ω else ⊤ := by
      funext ω
      exact ExcursionStops.restart hD hD' hDD' hK hKD j ω
    rw [hfun]
    exact hc

end Green

end Kallenberg.Internal.PotentialTheory
