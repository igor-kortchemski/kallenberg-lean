/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.LocalTime.BrownianFamilies
public import Kallenberg.Internal.Brownian.StrongMarkov

/-! # Auxiliary results: The exit time of an open set, and basic tools for the Brownian family

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExitTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section ExitTime

/-- For `t : ℝ≥0` and `S : Set ℝ≥0`, the infimum in `WithTop ℝ≥0` of the image of `S` under
`s ↦ t + s` is `t` plus the infimum of the image of `S` under `s ↦ s`. -/
private lemma sInf_image_add_withTop (t : ℝ≥0) (S : Set ℝ≥0) :
    sInf ((fun s : ℝ≥0 => ((t + s : ℝ≥0) : WithTop ℝ≥0)) '' S) =
      (t : WithTop ℝ≥0) + sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S) := by
  by_cases hS : S.Nonempty
  · have h1 : sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) :=
      (WithTop.coe_sInf' hS (OrderBot.bddBelow S)).symm
    have h2 : sInf ((fun s : ℝ≥0 => ((t + s : ℝ≥0) : WithTop ℝ≥0)) '' S) =
        ((sInf ((fun s : ℝ≥0 => t + s) '' S) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_sInf' (hS.image _) (OrderBot.bddBelow _)]
      congr 1
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨t + s, ⟨s, hs, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, rfl⟩
    have h3 : sInf ((fun s : ℝ≥0 => t + s) '' S) = t + sInf S := by
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right (sInf S) hε)
        calc sInf ((fun s : ℝ≥0 => t + s) '' S) ≤ t + s :=
              csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩
          _ ≤ t + (sInf S + ε) := add_le_add_right hlt.le t
          _ = t + sInf S + ε := (add_assoc _ _ _).symm
      · refine le_csInf (hS.image _) ?_
        rintro x ⟨s, hs, rfl⟩
        exact add_le_add_right (csInf_le (OrderBot.bddBelow S) hs) t
    rw [h1, h2, h3, WithTop.coe_add]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    simp only [Set.image_empty, sInf_empty, WithTop.add_top]

/-- If `t < domainExitTime D ω`, then `domainExitTime D ω = t + domainExitTime D (ω.shift t)`. -/
private lemma domainExitTime_shift_eq_add {E : Type*} [TopologicalSpace E] {D : Set E}
    (t : ℝ≥0) (ω : ContinuousPath E) (h : (t : WithTop ℝ≥0) < domainExitTime D ω) :
    domainExitTime D ω = t + domainExitTime D (ω.shift t) := by
  let Sω : Set ℝ≥0 := {s | 0 < s ∧ ω.1 s ∉ D}
  let Ssh : Set ℝ≥0 := {s | 0 < s ∧ ω.1 (s + t) ∉ D}
  have hζ : domainExitTime D ω = sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) := rfl
  have hζsh : domainExitTime D (ω.shift t) = sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Ssh) := rfl
  have hS : Sω = (fun s : ℝ≥0 => t + s) '' Ssh := by
    ext r
    constructor
    · rintro ⟨hr0, hrD⟩
      have htr : t < r := by
        by_contra hle'
        have hle : r ≤ t := le_of_not_gt hle'
        have hle' : domainExitTime D ω ≤ (r : WithTop ℝ≥0) :=
          sInf_le (show (r : WithTop ℝ≥0) ∈ ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) from
            ⟨r, ⟨hr0, hrD⟩, rfl⟩)
        exact (not_lt_of_ge (hle'.trans (WithTop.coe_le_coe.2 hle))) h
      refine ⟨r - t, ⟨tsub_pos_of_lt htr, ?_⟩, ?_⟩
      · have hsub : (r - t) + t = r := tsub_add_cancel_of_le htr.le
        simpa [hsub] using hrD
      · change t + (r - t) = r
        rw [add_comm, tsub_add_cancel_of_le htr.le]
    · rintro ⟨s, ⟨hs0, hsD⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le hs0 (le_add_left (b := t) (c := s) le_rfl)
      · have hst : s + t = t + s := add_comm s t
        simpa [hst] using hsD
  calc domainExitTime D ω
      = sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) := hζ
    _ = sInf ((fun r : ℝ≥0 => (r : WithTop ℝ≥0)) '' ((fun s : ℝ≥0 => t + s) '' Ssh)) := by rw [hS]
    _ = sInf ((fun s : ℝ≥0 => ((t + s : ℝ≥0) : WithTop ℝ≥0)) '' Ssh) := by rw [Set.image_image]
    _ = (t : WithTop ℝ≥0) + sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Ssh) :=
          sInf_image_add_withTop t Ssh
    _ = t + domainExitTime D (ω.shift t) := by rw [hζsh]

/-- The exit time `ζ_D` of an open set `D` is a stopping time for the right-continuous filtration of
the space of continuous paths. -/
theorem isStoppingTime_domainExitTime {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {D : Set E} (hD : IsOpen D) :
    IsStoppingTime (Filtration.pathRightCont (S := E) Continuous) (domainExitTime D) := by
  have hweak : IsWeaklyOptional (Filtration.pathRightCont (S := E) Continuous) (domainExitTime D) :=
    Kallenberg.isWeaklyOptional_hittingPos_of_isClosed
      (𝓕 := Filtration.pathRightCont (S := E) Continuous)
      (X := fun (t : ℝ≥0) (ω : ContinuousPath E) => ω.1 t)
      (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := E))
      (fun ω => ω.2)
      hD.isClosed_compl
  have hstop := (Kallenberg.isWeaklyOptional_iff (𝓕 := Filtration.pathRightCont (S := E) Continuous)
    (τ := domainExitTime D)).mp hweak
  have hrc : (Filtration.pathRightCont (S := E) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  rw [Filtration.IsRightContinuous.eq (𝓕 := Filtration.pathRightCont (S := E) Continuous) (h := hrc)] at hstop
  exact hstop

/-- The exit time `ζ_D` of an open set is measurable. -/
theorem measurable_domainExitTime {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {D : Set E} (hD : IsOpen D) :
    Measurable (domainExitTime D) :=
  (isStoppingTime_domainExitTime hD).measurable'

/-- A path at a time `s` strictly between `0` and the exit time `ζ_D` stays in `D`. -/
theorem domainExitTime_mem_of_lt {E : Type*} [TopologicalSpace E] {D : Set E}
    (ω : ContinuousPath E) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) < domainExitTime D ω) : ω.1 s ∈ D := by
  by_contra hD
  have hle : domainExitTime D ω ≤ (s : WithTop ℝ≥0) :=
    sInf_le (show (s : WithTop ℝ≥0) ∈ ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ ω.1 t ∉ D}) from
      ⟨s, ⟨hs0, hD⟩, rfl⟩)
  exact not_lt_of_ge hle hs

/-- For an open set `D`, the exit time `ζ_D` of a continuous path started in `D` is positive. -/
lemma domainExitTime_pos_of_mem {E : Type*} [PseudoMetricSpace E] {D : Set E}
    (hD : IsOpen D) {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ D) :
    0 < domainExitTime D ω := by
  rw [Metric.isOpen_iff] at hD
  obtain ⟨ε, hε, hball⟩ := hD (ω.1 0) hω0
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := 0)) ε hε
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := by exact_mod_cast hδ
  have hle : (δ' : WithTop ℝ≥0) ≤ domainExitTime D ω := by
    refine le_sInf ?_
    rintro x ⟨s, ⟨hs0, hsD⟩, rfl⟩
    by_contra hlt
    have hslt : s < δ' := WithTop.coe_lt_coe.1 (lt_of_not_ge hlt)
    have hdist : dist s 0 < δ := by
      rw [NNReal.dist_eq]
      have hdist_eq : |(s : ℝ) - ((0 : ℝ≥0) : ℝ)| = (s : ℝ) := by simp
      rw [hdist_eq]
      have hslt' : (s : ℝ) < (δ' : ℝ) := by exact_mod_cast hslt
      exact hslt'
    have hmem : ω.1 s ∈ Metric.ball (ω.1 0) ε := by
      rw [Metric.mem_ball]
      exact hδsub hdist
    exact hsD (hball hmem)
  have h0δ' : ((0 : ℝ≥0) : WithTop ℝ≥0) < (δ' : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hδ'
  exact lt_of_lt_of_le h0δ' hle

/-- For a continuous path started in `D`, the exit time of `D` agrees with `firstExitTime`. -/
private lemma domainExitTime_eq_firstExitTime_of_mem {E : Type*} [TopologicalSpace E] {D : Set E}
    {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ D) :
    domainExitTime D ω = firstExitTime (fun t (ω : ContinuousPath E) => ω.1 t) D ω := by
  unfold domainExitTime firstExitTime debut hittingPos
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  have hset : {t : ℝ≥0 | 0 < t ∧ ω.1 t ∉ D} = {t : ℝ≥0 | ω.1 t ∉ D} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs0, hsD⟩
      exact hsD
    · intro hsD
      refine ⟨?_, hsD⟩
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with h | h
      · exfalso
        rw [← h] at hsD
        exact hsD hω0
      · exact h
  rw [hset]

/-- For an open set `D` and `0 < r`, a path with exit time `r` is in the closure of `D` at time `r`.
-/
private lemma domainExitTime_mem_closure_of_pos {E : Type*} [PseudoMetricSpace E] {D : Set E}
    {ω : ContinuousPath E} {r : ℝ≥0}
    (hζ : domainExitTime D ω = (r : WithTop ℝ≥0)) (hr0 : 0 < r) :
    ω.1 r ∈ closure D := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := r)) ε hε
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := by exact_mod_cast hδ
  let η : ℝ≥0 := min (r / 2) (δ' / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_r : η < r := (min_le_left _ _).trans_lt (NNReal.half_lt_self hr0.ne')
  have hη_δ : η < δ' := (min_le_right _ _).trans_lt (NNReal.half_lt_self hδ'.ne')
  have hs0 : 0 < r - η := tsub_pos_of_lt hη_r
  have hsr : r - η < r := tsub_lt_self hr0 hη_pos
  refine ⟨ω.1 (r - η), ?_, ?_⟩
  · exact domainExitTime_mem_of_lt ω hs0 (by rw [hζ]; exact WithTop.coe_lt_coe.2 hsr)
  · have hdist : dist (r - η) r < δ := by
      have hdist_eq : dist (r - η) r = (η : ℝ) := by
        rw [NNReal.dist_eq]
        have hcast : ((r - η : ℝ≥0) : ℝ) = (r : ℝ) - (η : ℝ) := NNReal.coe_sub hη_r.le
        rw [hcast]
        have hring : (r : ℝ) - (η : ℝ) - (r : ℝ) = -(η : ℝ) := by ring
        rw [hring, abs_neg, abs_of_nonneg (NNReal.coe_nonneg η)]
      rw [hdist_eq]
      exact_mod_cast hη_δ
    simpa [dist_comm] using hδsub hdist

/-- For a path with exit time `r`, the path at time `r` is in the closure of the complement of `D`.
-/
private lemma domainExitTime_mem_closure_compl {E : Type*} [PseudoMetricSpace E] {D : Set E}
    {ω : ContinuousPath E} {r : ℝ≥0}
    (hζ : domainExitTime D ω = (r : WithTop ℝ≥0)) (hfin : domainExitTime D ω < ⊤) :
    ω.1 r ∈ closure Dᶜ := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := r)) ε hε
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := by exact_mod_cast hδ
  let Sω : Set ℝ≥0 := {s | 0 < s ∧ ω.1 s ∉ D}
  have hSne : ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have htop : domainExitTime D ω = ⊤ := by
      rw [show domainExitTime D ω = sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) from rfl,
        hne, sInf_empty]
    rw [htop] at hfin
    exact (lt_irrefl ⊤) hfin
  have hζ' : sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) = (r : WithTop ℝ≥0) := hζ
  have hlt : sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' Sω) <
      ((r + δ' : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hζ']
    exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right r hδ')
  obtain ⟨x, ⟨s, ⟨hs0, hsD⟩, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hSne hlt
  have hrs : r ≤ s := by
    have hle : domainExitTime D ω ≤ (s : WithTop ℝ≥0) :=
      sInf_le (show (s : WithTop ℝ≥0) ∈ ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' Sω) from
        ⟨s, ⟨hs0, hsD⟩, rfl⟩)
    rw [hζ] at hle
    exact WithTop.coe_le_coe.1 hle
  have hsr : s < r + δ' := WithTop.coe_lt_coe.1 hxlt
  have hdist : dist s r < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hrs))]
    have hsr' : (s : ℝ) < (r : ℝ) + (δ' : ℝ) := by exact_mod_cast hsr
    have hδcast : (δ' : ℝ) = δ := rfl
    linarith
  refine ⟨ω.1 s, hsD, ?_⟩
  simpa [dist_comm] using hδsub hdist

/-- For an open set `D`, a continuous path started in the closure of `D` and with finite exit time
`ζ_D` is on the boundary of `D` at time `ζ_D`. -/
theorem domainExitTime_mem_frontier_of_mem_closure {E : Type*} [PseudoMetricSpace E] {D : Set E}
    (hD : IsOpen D) {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ closure D)
    (hfin : domainExitTime D ω < ⊤) :
    ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  have hζ : domainExitTime D ω = (r : WithTop ℝ≥0) := hr.symm
  by_cases hr0 : r = 0
  · have hzero : (domainExitTime D ω).untopD 0 = 0 := by rw [hζ, hr0, WithTop.untopD_coe]
    rw [hzero, frontier_eq_closure_inter_closure]
    refine ⟨hω0, ?_⟩
    rw [hD.isClosed_compl.closure_eq]
    intro hmem
    have hpos := domainExitTime_pos_of_mem hD hmem
    rw [hζ, hr0] at hpos
    exact (lt_irrefl _) hpos
  · have hrpos : 0 < r := lt_of_le_of_ne (bot_le : (0 : ℝ≥0) ≤ r) (Ne.symm hr0)
    have hclosure := domainExitTime_mem_closure_of_pos hζ hrpos
    have hcomp := domainExitTime_mem_closure_compl hζ hfin
    rw [hζ, WithTop.untopD_coe, frontier_eq_closure_inter_closure]
    exact ⟨hclosure, hcomp⟩

/-- For an open set `D`, a continuous path started in `D` and with finite exit time `ζ_D` is on the
boundary of `D` at time `ζ_D`. -/
theorem domainExitTime_mem_frontier_of_mem {E : Type*} [PseudoMetricSpace E] {D : Set E}
    (hD : IsOpen D) {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ D) (hfin : domainExitTime D ω < ⊤) :
    ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D :=
  domainExitTime_mem_frontier_of_mem_closure hD (subset_closure hω0) hfin

/-- For an open set `D`, a continuous path started in `D` and a time `t`, `t < ζ_D` iff the path
stays in `D` on `[0, t]`. -/
theorem lt_domainExitTime_iff {E : Type*} [PseudoMetricSpace E] {D : Set E}
    (hD : IsOpen D) {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ D) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < domainExitTime D ω ↔ ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D := by
  constructor
  · intro ht s hst
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with hs0 | hs0
    · rw [← hs0]
      exact hω0
    · exact domainExitTime_mem_of_lt ω hs0 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hst) ht)
  · intro h
    by_contra hle
    have hle' : domainExitTime D ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt hle
    have hfin : domainExitTime D ω < ⊤ := lt_of_le_of_lt hle' (WithTop.coe_lt_top t)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hζ : domainExitTime D ω = (r : WithTop ℝ≥0) := hr.symm
    have hrt : r ≤ t := by
      have hle'' : (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
        simpa [hζ] using hle'
      exact WithTop.coe_le_coe.1 hle''
    have hmem : ω.1 r ∈ closure Dᶜ := domainExitTime_mem_closure_compl hζ hfin
    rw [hD.isClosed_compl.closure_eq] at hmem
    exact hmem (h r hrt)

/-- If `D₁ ⊆ D₂`, the exit time of `D₁` is at most the exit time of `D₂`. -/
theorem domainExitTime_le_of_subset {E : Type*} [TopologicalSpace E] {D₁ D₂ : Set E}
    (hsub : D₁ ⊆ D₂) (ω : ContinuousPath E) :
    domainExitTime D₁ ω ≤ domainExitTime D₂ ω := by
  refine le_sInf ?_
  rintro y ⟨s, ⟨hs0, hsD₂⟩, rfl⟩
  exact sInf_le (show (s : WithTop ℝ≥0) ∈
    ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ ω.1 t ∉ D₁}) from
    ⟨s, ⟨hs0, fun h => hsD₂ (hsub h)⟩, rfl⟩)

/-- If open sets `D n` increase to an open set `D`, then `t < ζ_D` iff `t < ζ_{D n}` for some `n`,
by compactness of the path on `[0, t]`. -/
theorem lt_domainExitTime_iff_exists_of_increasing {E : Type*} [PseudoMetricSpace E]
    {D : ℕ → Set E} {Dlim : Set E} (hD : IsOpen Dlim) (hDopen : ∀ n, IsOpen (D n))
    (hmono : ∀ n, D n ⊆ D (n + 1)) (hUnion : (⋃ n, D n) = Dlim)
    {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ Dlim) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < domainExitTime Dlim ω ↔
      ∃ n, (t : WithTop ℝ≥0) < domainExitTime (D n) ω := by
  have hsub : ∀ n, D n ⊆ Dlim := fun n x hx => by
    rw [← hUnion]
    exact Set.mem_iUnion.2 ⟨n, hx⟩
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → D a ⊆ D b := by
    intro a b hab
    induction hab with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (hmono _)
  constructor
  · intro ht
    have hmemD : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ Dlim :=
      (lt_domainExitTime_iff hD hω0 t).1 ht
    let K : Set E := ω.1 '' Set.Icc (0 : ℝ≥0) t
    have hKcompact : IsCompact K := isCompact_Icc.image ω.2
    have hKcover : K ⊆ ⋃ n, D n := by
      rintro x ⟨s, hs, rfl⟩
      have hxD : ω.1 s ∈ Dlim := hmemD s hs.2
      rw [← hUnion] at hxD
      exact hxD
    have hdirected : Directed (· ⊆ ·) D := fun i j =>
      ⟨max i j, hmono_le (le_max_left i j), hmono_le (le_max_right i j)⟩
    obtain ⟨N, hKN⟩ := hKcompact.elim_directed_cover D hDopen hKcover hdirected
    have hωN : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D N := by
      intro s hst
      exact hKN ⟨s, ⟨bot_le, hst⟩, rfl⟩
    exact ⟨N, (lt_domainExitTime_iff (hDopen N) (hωN 0 bot_le) t).2 hωN⟩
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le hn (domainExitTime_le_of_subset (hsub n) ω)

/-- If open sets `D n` increase to an open set `D`, the exit times `ζ_{D n}` increase to `ζ_D`. -/
theorem domainExitTime_eq_iSup_of_increasing {E : Type*} [PseudoMetricSpace E]
    {D : ℕ → Set E} {Dlim : Set E} (hD : IsOpen Dlim) (hDopen : ∀ n, IsOpen (D n))
    (hmono : ∀ n, D n ⊆ D (n + 1)) (hUnion : (⋃ n, D n) = Dlim)
    {ω : ContinuousPath E} (hω0 : ω.1 0 ∈ Dlim) :
    (⨆ n, domainExitTime (D n) ω) = domainExitTime Dlim ω := by
  have hsub : ∀ n, D n ⊆ Dlim := fun n x hx => by
    rw [← hUnion]
    exact Set.mem_iUnion.2 ⟨n, hx⟩
  have hle : ∀ n, domainExitTime (D n) ω ≤ domainExitTime Dlim ω :=
    fun n => domainExitTime_le_of_subset (hsub n) ω
  refine le_antisymm (iSup_le hle) ?_
  by_contra hnot
  have hlt : (⨆ n, domainExitTime (D n) ω) < domainExitTime Dlim ω := lt_of_not_ge hnot
  obtain ⟨t, htS, htz⟩ := exists_between hlt
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (htz.trans_le le_top))
  have htz' : (q : WithTop ℝ≥0) < domainExitTime Dlim ω := by simpa [hq] using htz
  have htS' : (⨆ n, domainExitTime (D n) ω) < (q : WithTop ℝ≥0) := by simpa [hq] using htS
  obtain ⟨n, hn⟩ :=
    (lt_domainExitTime_iff_exists_of_increasing hD hDopen hmono hUnion hω0 q).1 htz'
  exact (lt_asymm (hn.trans_le (le_iSup (fun n => domainExitTime (D n) ω) n)) htS')

/-- For a Brownian family and `h > 0`, the law of `ω.1 h` under `Q x` has density
`y ↦ p_h(x - y)` with respect to Lebesgue measure. -/
theorem lintegral_brownianFamily_eval {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {h : ℝ≥0} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, g (ω.1 h) ∂Q x =
      ∫⁻ y, brownianDensity d h (x - y) * g y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω => ω.1 t - x
  have hB : IsBrownianVec B (Q x) := hQ x
  have hmap := map_eq_withDensity_brownianDensity_of_isBrownianVec hB hh
  have hBm : Measurable (B h) :=
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval h).sub measurable_const
  have hg' : Measurable (fun z : EuclideanSpace ℝ (Fin d) => g (z + x)) :=
    hg.comp (measurable_id.add_const x)
  have h1 : ∫⁻ ω, g (ω.1 h) ∂Q x = ∫⁻ z, g (z + x) ∂((Q x).map (B h)) := by
    have h := (lintegral_map (μ := Q x) hg' hBm).symm
    simpa [B, sub_add_cancel] using h
  have h2 : ∫⁻ z, g (z + x) ∂(volume.withDensity (brownianDensity d h)) =
      ∫⁻ z, brownianDensity d h z * g (z + x) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [lintegral_withDensity_eq_lintegral_mul volume (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d h) hg']
    simp only [Pi.mul_apply]
  have h3 : ∫⁻ z, brownianDensity d h z * g (z + x) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, brownianDensity d h (x - y) * g y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun z => brownianDensity d h z * g (z + x)
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) => f (y - x)) =
        (fun y => brownianDensity d h (y - x) * g y) := by
      funext y
      simp [f, sub_add_cancel]
    calc ∫⁻ z, f z ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
        = ∫⁻ y, f (y - x) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
            (lintegral_sub_right_eq_self f x).symm
      _ = ∫⁻ y, brownianDensity d h (y - x) * g y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
            rw [hfun]
      _ = ∫⁻ y, brownianDensity d h (x - y) * g y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
            apply lintegral_congr
            intro y
            rw [Kallenberg.Internal.LocalTime.brownianDensity_sub_comm d h y x]
  calc ∫⁻ ω, g (ω.1 h) ∂Q x
      = ∫⁻ z, g (z + x) ∂((Q x).map (B h)) := h1
    _ = ∫⁻ z, g (z + x) ∂(volume.withDensity (brownianDensity d h)) := by rw [hmap]
    _ = ∫⁻ z, brownianDensity d h z * g (z + x) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := h2
    _ = ∫⁻ y, brownianDensity d h (x - y) * g y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := h3

private lemma brownian_exp_bound_real {a b H : ℝ} (ha0 : 0 ≤ a) (hH : 0 < H) (hab : a ≤ b + 1) :
    -b ^ 2 / (2 * H) ≤ 1 / H - a ^ 2 / (2 * (2 * H)) := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have h2 : a ^ 2 ≤ 1 := by nlinarith
    have hL : -b ^ 2 / (2 * H) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b)) (by positivity)
    have hR : 0 ≤ 1 / H - a ^ 2 / (2 * (2 * H)) := by
      rw [sub_nonneg]
      calc a ^ 2 / (2 * (2 * H)) ≤ 1 / (2 * (2 * H)) := by gcongr
        _ ≤ 1 / H := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    linarith
  · have hb : a - 1 ≤ b := by linarith
    have hb2 : (a - 1) ^ 2 ≤ b ^ 2 := by nlinarith
    have hstep1 : -b ^ 2 / (2 * H) ≤ -(a - 1) ^ 2 / (2 * H) := by
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hb2 (by positivity))
    have hstep2 : -(a - 1) ^ 2 / (2 * H) ≤ 1 / H - a ^ 2 / (2 * (2 * H)) := by
      have hEq : 1 / H - a ^ 2 / (2 * (2 * H)) = (4 - a ^ 2) / (4 * H) := by
        field_simp
        ring_nf
      rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a - 2)]
    linarith

/-- The Brownian density `p_t`, `t > 0`, is strictly positive. -/
theorem brownianDensity_pos {d : ℕ} {t : ℝ≥0} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    0 < brownianDensity d t z := by
  rw [brownianDensity, ENNReal.ofReal_pos]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Comparison of the Brownian densities at times `h` and `2 h` for starting points within
distance `1` of each other. -/
theorem brownianDensity_le_of_dist_le_one {d : ℕ} {h : ℝ≥0} (hh : 0 < h)
    {x x₀ y : EuclideanSpace ℝ (Fin d)} (hx : dist x x₀ ≤ 1) :
    brownianDensity d h (x - y) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (1 / (h : ℝ))) *
        brownianDensity d (2 * h) (x₀ - y) := by
  have hH : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have h2pi : (0 : ℝ) < 2 * Real.pi * (h : ℝ) := by positivity
  have hbase : 2 * Real.pi * (2 * (h : ℝ)) = 2 * (2 * Real.pi * (h : ℝ)) := by ring
  have hpow : (2 * Real.pi * (2 * (h : ℝ))) ^ (-(d : ℝ) / 2) =
      2 ^ (-(d : ℝ) / 2) * (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) := by
    rw [hbase, Real.mul_rpow (by norm_num) h2pi.le]
  have hcancel : (2 ^ ((d : ℝ) / 2) : ℝ) * 2 ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
    simp
  have ha_le : ‖x₀ - y‖ ≤ ‖x - y‖ + 1 := by
    have h1 : ‖x₀ - y‖ = ‖(x₀ - x) + (x - y)‖ := by congr 1; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖x₀ - x‖ ≤ 1 := by
      have hdist : dist x x₀ = ‖x - x₀‖ := dist_eq_norm x x₀
      rw [norm_sub_rev x₀ x]
      simpa [hdist] using hx
    linarith
  have hexp : -‖x - y‖ ^ 2 / (2 * (h : ℝ)) ≤
      1 / (h : ℝ) - ‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))) :=
    brownian_exp_bound_real (norm_nonneg _) hH ha_le
  have hreal : (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * (h : ℝ))) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (1 / (h : ℝ)) *
        ((2 * Real.pi * (2 * (h : ℝ))) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))) := by
    have hA : (0 : ℝ) ≤ (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg h2pi.le _
    rw [hpow]
    calc (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * (h : ℝ)))
        ≤ (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) *
            Real.exp (1 / (h : ℝ) - ‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA
      _ = 2 ^ ((d : ℝ) / 2) * Real.exp (1 / (h : ℝ)) *
            ((2 ^ (-(d : ℝ) / 2) * (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2)) *
              Real.exp (-‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))) := by
            rw [show (1 / (h : ℝ) - ‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ)))) =
                1 / (h : ℝ) + (-(‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))) by ring]
            rw [Real.exp_add]
            calc (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) *
                  (Real.exp (1 / (h : ℝ)) * Real.exp (-(‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))))
                = (1 : ℝ) * ((2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) *
                    (Real.exp (1 / (h : ℝ)) * Real.exp (-(‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))))) := by
                    rw [one_mul]
              _ = (2 ^ ((d : ℝ) / 2) * 2 ^ (-(d : ℝ) / 2)) *
                    ((2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) *
                    (Real.exp (1 / (h : ℝ)) * Real.exp (-(‖x₀ - y‖ ^ 2 / (2 * (2 * (h : ℝ))))))) := by
                    rw [← hcancel]
              _ = _ := by ring_nf
  unfold brownianDensity
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact hreal

/-- Brownian motion is invariant under translations and linear isometries: the image of `Q x` by
`ω ↦ x' + e (ω - x)` is `Q x'`. -/
theorem map_brownianFamily_add_isometryEquiv {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) :
    (Q x).map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        ⟨fun t => x' + e (ω.1 t - x), by
          exact continuous_const.add (e.continuous.comp (ω.2.sub continuous_const))⟩) = Q x' := by
  let Φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    fun ω => ⟨fun t => x' + e (ω.1 t - x), by
      exact continuous_const.add (e.continuous.comp (ω.2.sub continuous_const))⟩
  change (Q x).map Φ = Q x'
  have hQm : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hprob_x : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure x
  have hprob_x' : IsProbabilityMeasure (Q x') := hQm.isProbabilityMeasure x'
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω => e (ω.1 t - x)
  let B' : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω => ω.1 t - x'
  have hB : IsBrownianVec B (Q x) :=
    Kallenberg.Internal.Brownian.isBrownianVec_linearIsometryEquiv (hQ x) e
  have hB' : IsBrownianVec B' (Q x') := hQ x'
  have hBm : ∀ t, Measurable (B t) := fun t =>
    e.continuous.measurable.comp ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x)
  have hBm' : ∀ t, Measurable (B' t) := fun t =>
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x'
  have hpaths : (Q x').map (fun ω t => B' t ω) = (Q x).map (fun ω t => B t ω) :=
    @Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec
      (ContinuousPath (EuclideanSpace ℝ (Fin d))) inferInstance (Q x) hprob_x d B
      (ContinuousPath (EuclideanSpace ℝ (Fin d))) inferInstance (Q x') hprob_x' B'
      hBm hB hBm' hB'
  let addConst : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f t => x' + f t
  have hadd_meas : Measurable addConst :=
    measurable_pi_iff.2 fun t => measurable_const.add (measurable_pi_apply t)
  have hBpath_meas : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (fun t : ℝ≥0 => B t ω)) :=
    measurable_pi_iff.2 hBm
  have hB'path_meas : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (fun t : ℝ≥0 => B' t ω)) :=
    measurable_pi_iff.2 hBm'
  have hleft : (Q x').map Subtype.val =
      ((Q x').map (fun ω => (fun t => B' t ω))).map addConst := by
    rw [Measure.map_map hadd_meas hB'path_meas]
    congr 1
    funext ω t
    simp [B', addConst]
  have hright : (Q x).map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        (fun t => x' + B t ω)) =
      ((Q x).map (fun ω => (fun t => B t ω))).map addConst := by
    rw [Measure.map_map hadd_meas hBpath_meas]
    congr 1
  apply Kallenberg.Internal.LocalTime.map_continuousPath_val_injective
  have hΦ_meas : Measurable Φ :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_of_eval fun t =>
      measurable_const.add (e.continuous.measurable.comp
        ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x))
  have hmap_left : ((Q x).map Φ).map Subtype.val =
      (Q x).map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        (fun t => x' + B t ω)) := by
    rw [Measure.map_map measurable_subtype_coe hΦ_meas]
    congr 1
  change Measure.map Subtype.val (Measure.map Φ (Q x)) = Measure.map Subtype.val (Q x')
  rw [hmap_left, hleft, hpaths]
  rw [← hright]

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `domainExitTime`: the exit time of an open set is a lifetime for the right-continuous
filtration. For a path started in `D` it is positive, it is the time `firstExitTime`, and if it is
finite, the path is then on the boundary. -/
theorem isTerminalTime_domainExitTime_and_mem_frontier (hD : IsOpen D) :
    IsTerminalTime (Filtration.pathRightCont Continuous) ContinuousPath.shift (domainExitTime D) ∧
      ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), ω.1 0 ∈ D →
        0 < domainExitTime D ω ∧ domainExitTime D ω = firstExitTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D ω ∧
          (domainExitTime D ω < ⊤ → ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D) := by
  refine ⟨⟨isStoppingTime_domainExitTime hD, ?_⟩, ?_⟩
  · intro t ω h
    exact domainExitTime_shift_eq_add t ω h
  · intro ω hω0
    refine ⟨domainExitTime_pos_of_mem hD hω0, domainExitTime_eq_firstExitTime_of_mem hω0, ?_⟩
    intro hfin
    exact domainExitTime_mem_frontier_of_mem_closure hD (subset_closure hω0) hfin

end ExitTime

end Kallenberg.Internal.PotentialTheory
