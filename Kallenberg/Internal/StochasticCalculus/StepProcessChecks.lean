/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: checks of the step processes and of their elementary integral

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.PathsAndSteps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For an optional time `τ`, the set `{(t, ω) | τ ω < t}` is predictable. -/
private lemma measurableSet_predictable_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
  have hEq : {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} =
      ⋃ q : ℚ, Set.Ioi (Real.toNNReal q) ×ˢ {ω | τ ω < ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)} := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
    constructor
    · intro h
      cases hτω : τ ω with
      | top =>
        rw [hτω] at h
        exact absurd h not_top_lt
      | coe a =>
        have hat : a < t := by
          rw [hτω] at h
          exact WithTop.coe_lt_coe.mp h
        obtain ⟨q, hq0, haq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn a t).mp hat
        refine ⟨q, hqt, ?_⟩
        exact WithTop.coe_lt_coe.mpr haq
    · rintro ⟨q, hqt, hτq⟩
      exact lt_trans hτq (WithTop.coe_lt_coe.mpr hqt)
  rw [hEq]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (hτ.measurableSet_lt (Real.toNNReal q))

/-- The process `(t, ω) ↦ η(ω) 1 {τ ω < t}` is predictable when `η` is measurable for the σ-field
at the optional time `τ`. -/
private lemma measurable_predictable_ite_lt_coeff (V : StepProcess 𝓕) (k : Fin V.length) :
    Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω =>
      if V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0) then V.coeff k p.2 else 0) := by
  classical
  intro B hB
  have hT : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0)} :=
    measurableSet_predictable_lt_time (V.isStoppingTime k.castSucc)
  have hA : MeasurableSet[(V.isStoppingTime k.castSucc).ambientSpace]
      {ω | V.coeff k ω ∈ B} := V.measurable_coeff k hB
  have hcoeff_lt : MeasurableSet[𝓕.predictable]
      ({p : ℝ≥0 × Ω | V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0)} ∩
        {p : ℝ≥0 × Ω | V.coeff k p.2 ∈ B}) := by
    have hEq : ({p : ℝ≥0 × Ω | V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0)} ∩
        {p : ℝ≥0 × Ω | V.coeff k p.2 ∈ B}) =
        ⋃ q : ℚ, Set.Ioi (Real.toNNReal q) ×ˢ
          ({ω | V.coeff k ω ∈ B} ∩
            {ω | V.time k.castSucc ω ≤ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
      constructor
      · rintro ⟨hlt, hBmem⟩
        cases hτω : V.time k.castSucc ω with
        | top =>
          rw [hτω] at hlt
          exact absurd hlt not_top_lt
        | coe a =>
          have hat : a < t := by
            rw [hτω] at hlt
            exact WithTop.coe_lt_coe.mp hlt
          obtain ⟨q, hq0, haq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn a t).mp hat
          exact ⟨q, hqt, hBmem, WithTop.coe_le_coe.mpr haq.le⟩
      · rintro ⟨q, hqt, hBmem, hle⟩
        exact ⟨lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr hqt), hBmem⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun q =>
      measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (hA.2 (Real.toNNReal q))
  have hpre : (fun p : ℝ≥0 × Ω =>
      if V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0) then V.coeff k p.2 else 0) ⁻¹' B =
      ({p : ℝ≥0 × Ω | V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0)} ∩
        {p : ℝ≥0 × Ω | V.coeff k p.2 ∈ B}) ∪
        ({p : ℝ≥0 × Ω | V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0)}ᶜ ∩
          (if (0 : ℝ) ∈ B then Set.univ else ∅)) := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    by_cases h : V.time k.castSucc ω < (t : WithTop ℝ≥0)
    · simp only [h, ite_true]
      tauto
    · by_cases h0 : (0 : ℝ) ∈ B <;>
        simp only [h, h0, ite_true, ite_false, Set.mem_univ, Set.mem_empty_iff_false] <;>
        tauto
  rw [hpre]
  refine MeasurableSet.union hcoeff_lt ?_
  refine hT.compl.inter ?_
  by_cases h0 : (0 : ℝ) ∈ B
  · rw [ite_eq_left h0]; exact MeasurableSet.univ
  · rw [ite_eq_right h0]; exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable

/-- The process `(t, ω) ↦ 1 {t ≤ τ ω}` is predictable for an optional time `τ`. -/
private lemma measurable_predictable_ite_le_one (V : StepProcess 𝓕) (k : Fin V.length) :
    Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω =>
      if p.1 ≤ V.time k.succ p.2 then (1 : ℝ) else 0) := by
  classical
  intro B hB
  have hT : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | V.time k.succ p.2 < (p.1 : WithTop ℝ≥0)} :=
    measurableSet_predictable_lt_time (V.isStoppingTime k.succ)
  have hle : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | p.1 ≤ V.time k.succ p.2} := by
    have hEq : {p : ℝ≥0 × Ω | p.1 ≤ V.time k.succ p.2} =
        {p : ℝ≥0 × Ω | V.time k.succ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [hEq]
    exact hT.compl
  have hpre : (fun p : ℝ≥0 × Ω =>
      if p.1 ≤ V.time k.succ p.2 then (1 : ℝ) else 0) ⁻¹' B =
      (if (1 : ℝ) ∈ B then {p : ℝ≥0 × Ω | p.1 ≤ V.time k.succ p.2} else ∅) ∪
        (if (0 : ℝ) ∈ B then {p : ℝ≥0 × Ω | p.1 ≤ V.time k.succ p.2}ᶜ else ∅) := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_preimage, Set.mem_union]
    by_cases h : t ≤ V.time k.succ ω
    · by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
        simp only [h, h1, h0, ite_true, ite_false, Set.mem_ofPred_eq, Set.mem_compl_iff,
          Set.mem_empty_iff_false] <;>
        tauto
    · by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
        simp only [h, h1, h0, ite_true, ite_false, Set.mem_ofPred_eq, Set.mem_compl_iff,
          Set.mem_empty_iff_false] <;>
        tauto
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · by_cases h1 : (1 : ℝ) ∈ B
    · rw [ite_eq_left h1]; exact hle
    · rw [ite_eq_right h1]; exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable
  · by_cases h0 : (0 : ℝ) ∈ B
    · rw [ite_eq_left h0]; exact hle.compl
    · rw [ite_eq_right h0]; exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable

/-- Check of `StepProcess`: a step process is predictable, with value `0` at time `0`. -/
theorem stepProcess_isStronglyPredictable_and_zero (V : StepProcess 𝓕) :
    IsStronglyPredictable 𝓕 V.toProcess ∧ ∀ ω, V.toProcess 0 ω = 0 := by
  classical
  constructor
  · refine Measurable.stronglyMeasurable ?_
    have huncurry : Function.uncurry V.toProcess =
        fun p : ℝ≥0 × Ω => ∑ k : Fin V.length,
          (if V.time k.castSucc p.2 < (p.1 : WithTop ℝ≥0) then V.coeff k p.2 else 0) *
            (if p.1 ≤ V.time k.succ p.2 then (1 : ℝ) else 0) := by
      funext p
      rcases p with ⟨t, ω⟩
      simp only [Function.uncurry_apply_pair, StepProcess.toProcess]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : V.time k.castSucc ω < (t : WithTop ℝ≥0)
      · by_cases h2 : (t : WithTop ℝ≥0) ≤ V.time k.succ ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
              (t : WithTop ℝ≥0) ≤ V.time k.succ ω} from ⟨h1, h2⟩),
            ite_eq_left h1, ite_eq_left h2]
          ring
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
              (t : WithTop ℝ≥0) ≤ V.time k.succ ω} from fun h => h2 h.2),
            ite_eq_right h2]
          ring
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
            (t : WithTop ℝ≥0) ≤ V.time k.succ ω} from fun h => h1 h.1),
          ite_eq_right h1]
        ring
    rw [huncurry]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_predictable_ite_lt_coeff V k).mul (measurable_predictable_ite_le_one V k)
  · intro ω
    simp only [StepProcess.toProcess]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : ¬ V.time k.castSucc ω < ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      cases h : V.time k.castSucc ω with
      | top => exact not_lt.mpr (le_top : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ⊤)
      | coe a => exact not_lt.mpr (WithTop.coe_le_coe.mpr bot_le)
    rw [Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < ((0 : ℝ≥0) : WithTop ℝ≥0) ∧
      ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ V.time k.succ ω} from fun h => hnot h.1)]

/-- The indicator form of `StepProcess.toProcess` as a difference of two step indicators. -/
theorem toProcess_eq_sum_sub (V : StepProcess 𝓕) (t : ℝ≥0) (ω : Ω) :
    V.toProcess t ω =
      ∑ k : Fin V.length, V.coeff k ω *
        ((if V.time k.castSucc ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) -
          (if V.time k.succ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0)) := by
  rw [StepProcess.toProcess]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hab : V.time k.castSucc ω ≤ V.time k.succ ω := V.mono ω (Fin.castSucc_le_succ k)
  by_cases hb : V.time k.succ ω < (t : WithTop ℝ≥0)
  · have ha : V.time k.castSucc ω < (t : WithTop ℝ≥0) := lt_of_le_of_lt hab hb
    have hnot : ω ∉ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
        (t : WithTop ℝ≥0) ≤ V.time k.succ ω} := fun h => not_lt_of_ge h.2 hb
    rw [Set.indicator_of_notMem hnot, ite_eq_left ha, ite_eq_left hb]
    ring
  · by_cases ha : V.time k.castSucc ω < (t : WithTop ℝ≥0)
    · have hmem : ω ∈ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω} := ⟨ha, le_of_not_gt hb⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left ha, ite_eq_right hb]
      ring
    · have hnot : ω ∉ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω} := fun h => ha h.1
      rw [Set.indicator_of_notMem hnot, ite_eq_right ha, ite_eq_right hb]
      ring

/-- The elementary integral `StepProcess.integral` as a difference of two increments. -/
theorem integral_eq_sum_sub (V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    V.integral X t ω =
      ∑ k : Fin V.length, V.coeff k ω *
        ((X t ω - stoppedProcess X (V.time k.castSucc) t ω) -
          (X t ω - stoppedProcess X (V.time k.succ) t ω)) := by
  rw [StepProcess.integral]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Telescoping identity: a sum of cumulative coefficients times successive differences equals the
corresponding weighted sum. -/
private lemma sum_Iic_mul_sub_castSucc {n : ℕ} (c : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (∑ j ≤ k, c j) * (a k.castSucc - a k.succ) =
      ∑ j : Fin n, c j * (a j.castSucc - a (Fin.last n)) := by
  revert c a
  induction n with
  | zero =>
      intro c a
      simp
  | succ m ih =>
      intro c a
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) =>
        (∑ j ≤ k, c j) * (a k.castSucc - a k.succ))]
      set c' : Fin m → ℝ := fun j => c j.castSucc
      set a' : Fin (m + 1) → ℝ := fun i => a i.castSucc
      have h1 : (∑ k : Fin m,
          (∑ j ≤ k.castSucc, c j) * (a k.castSucc.castSucc - a k.castSucc.succ)) =
          ∑ k : Fin m, (∑ j ≤ k, c' j) * (a' k.castSucc - a' k.succ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hIic : (∑ j ≤ k.castSucc, c j) = ∑ j ≤ k, c' j := by
          simpa [c'] using Fin.sum_Iic_castSucc c k
        have hdiff : a k.castSucc.castSucc - a k.castSucc.succ = a' k.castSucc - a' k.succ := by
          simp only [a']
          rw [Fin.succ_castSucc]
        rw [hIic, hdiff]
      rw [h1, ih c' a']
      rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) =>
        c j * (a j.castSucc - a (Fin.last (m + 1))))]
      have hIic_last : Finset.Iic (Fin.last m) = Finset.univ := by
        ext i
        simp [Fin.le_last]
      have hsplit : (∑ j ≤ Fin.last m, c j) = (∑ k : Fin m, c' k) + c (Fin.last m) := by
        rw [hIic_last]
        simpa [c'] using Fin.sum_univ_castSucc c
      rw [hsplit]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [a', c', hlast]
      have hsum : (∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc)) +
          (∑ k : Fin m, c k.castSucc) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) =
          ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last (m + 1))) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      calc
        ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc) +
            (∑ k : Fin m, c k.castSucc + c (Fin.last m)) *
              (a (Fin.last m).castSucc - a (Fin.last (m + 1))) =
            (∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc) +
              (∑ k : Fin m, c k.castSucc) *
                (a (Fin.last m).castSucc - a (Fin.last (m + 1)))) +
              c (Fin.last m) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) := by ring
        _ = ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last (m + 1))) +
              c (Fin.last m) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) := by rw [hsum]

/-- Telescoping identity with the opposite sign, suited to the elementary integral. -/
private lemma sum_Iic_mul_sub_succ {n : ℕ} (c : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (∑ j ≤ k, c j) * (a k.succ - a k.castSucc) =
      ∑ j : Fin n, c j * (a (Fin.last n) - a j.castSucc) := by
  have h := sum_Iic_mul_sub_castSucc c a
  have hL : (∑ k : Fin n, (∑ j ≤ k, c j) * (a k.succ - a k.castSucc)) =
      - ∑ k : Fin n, (∑ j ≤ k, c j) * (a k.castSucc - a k.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hR : (∑ j : Fin n, c j * (a (Fin.last n) - a j.castSucc)) =
      - ∑ j : Fin n, c j * (a j.castSucc - a (Fin.last n)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hR, h]

/-- The σ-field at an optional time is invariant under replacing the stopping-time proof. -/
private lemma ambientSpace_congr {σ τ : Ω → WithTop ℝ≥0} (h : σ = τ)
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    hσ.ambientSpace = hτ.ambientSpace := by
  subst h
  rfl

/-- [kallenberg2021], formulas (1) and (2) of Chapter 18, the first expressions: for optional times
`τ_0 ≤ ⋯ ≤ τ_{n-1}` and variables `ξ_k`, measurable for the σ-field at `τ_k`, the process
`∑_k ξ_k 1 {t > τ_k}` is a step process, and its elementary integral is
`∑_k ξ_k (X_t - X_{t ∧ τ_k})`. -/
theorem exists_stepProcess_eq_sum {n : ℕ} {τ : Fin n → Ω → WithTop ℝ≥0}
    (hτ : ∀ k, IsStoppingTime 𝓕 (τ k))
    (hmono : ∀ ω, Monotone fun k ↦ τ k ω)
    {ξ : Fin n → Ω → ℝ} (hξ : ∀ k, Measurable[(hτ k).ambientSpace] (ξ k)) :
    ∃ V : StepProcess 𝓕, (∀ (t : ℝ≥0) ω, V.toProcess t ω = ∑ k, {ω | τ k ω < t}.indicator (ξ k) ω) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω,
        V.integral X t ω = ∑ k, ξ k ω * (X t ω - stoppedProcess X (τ k) t ω) := by
  classical
  let time : Fin (n + 1) → Ω → WithTop ℝ≥0 := Fin.snoc τ (fun _ => ⊤)
  have htime_castSucc : ∀ k : Fin n, time k.castSucc = τ k := fun k => Fin.snoc_castSucc _ _ _
  have htime_last : time (Fin.last n) = fun _ => ⊤ := Fin.snoc_last _ _
  have htop_stop : IsStoppingTime 𝓕 (fun _ : Ω => (⊤ : WithTop ℝ≥0)) := by
    intro t
    have hset : {ω : Ω | (fun _ : Ω => (⊤ : WithTop ℝ≥0)) ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      exact iff_false_intro (not_le.mpr (WithTop.coe_lt_top t))
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 t)
  have htime_stop : ∀ i : Fin (n + 1), IsStoppingTime 𝓕 (time i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
        rw [htime_last]
        exact htop_stop
    | cast k =>
        rw [htime_castSucc k]
        exact hτ k
  have htime_mono : ∀ ω, Monotone fun i : Fin (n + 1) => time i ω := by
    intro ω i j hij
    induction i using Fin.lastCases with
    | last =>
        have hj : j = Fin.last n := le_antisymm (Fin.le_last j) hij
        subst hj
        simp [time]
    | cast a =>
        induction j using Fin.lastCases with
        | last =>
            simp [time]
        | cast b =>
            have hab : a ≤ b := Fin.castSucc_le_castSucc_iff.mp hij
            simpa [time] using hmono ω hab
  let coeff : Fin n → Ω → ℝ := fun k ω => ∑ j ≤ k, ξ j ω
  have hcoeff_meas : ∀ k : Fin n, Measurable[(htime_stop k.castSucc).ambientSpace] (coeff k) := by
    intro k
    rw [ambientSpace_congr (htime_castSucc k) (htime_stop k.castSucc) (hτ k)]
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := Finset.mem_Iic.mp hj
    have hle : ∀ ω, τ j ω ≤ τ k ω := fun ω => hmono ω hjk
    exact (hξ j).mono (Kallenberg.Internal.Martingale.ambientSpace_mono (hτ j) (hτ k) hle) le_rfl
  let V : StepProcess 𝓕 :=
    { length := n
      time := time
      coeff := coeff
      isStoppingTime := htime_stop
      mono := htime_mono
      measurable_coeff := hcoeff_meas }
  refine ⟨V, ?_, ?_⟩
  · intro t ω
    rw [toProcess_eq_sum_sub]
    let a : Fin (n + 1) → ℝ := fun i => if time i ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
    have hcoeff : ∀ k : Fin V.length, V.coeff k ω = ∑ j ≤ k, ξ j ω := fun k => rfl
    simp_rw [hcoeff]
    change (∑ k : Fin n, (∑ j ≤ k, ξ j ω) * (a k.castSucc - a k.succ)) =
      ∑ k : Fin n, {ω | τ k ω < (t : WithTop ℝ≥0)}.indicator (ξ k) ω
    rw [sum_Iic_mul_sub_castSucc]
    have hnot : ¬ (⊤ : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := not_lt_of_ge le_top
    have hlast : a (Fin.last n) = 0 := by
      dsimp only [a]
      rw [htime_last, ite_eq_right hnot]
    rw [hlast]
    simp only [sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : a j.castSucc = if τ j ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
      dsimp only [a]
      rw [htime_castSucc j]
    rw [hcast]
    by_cases h : τ j ω < (t : WithTop ℝ≥0)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ j ω < (t : WithTop ℝ≥0)} from h),
        ite_eq_left h]
      ring
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ j ω < (t : WithTop ℝ≥0)} from h),
        ite_eq_right h]
      ring
  · intro X t ω
    rw [integral_eq_sum_sub]
    let a : Fin (n + 1) → ℝ := fun i => stoppedProcess X (V.time i) t ω
    have hcoeff : ∀ k : Fin V.length, V.coeff k ω = ∑ j ≤ k, ξ j ω := fun k => rfl
    have hterm : ∀ k : Fin V.length,
        V.coeff k ω *
          ((X t ω - stoppedProcess X (V.time k.castSucc) t ω) -
            (X t ω - stoppedProcess X (V.time k.succ) t ω)) =
        (∑ j ≤ k, ξ j ω) * (a k.succ - a k.castSucc) := by
      intro k
      rw [hcoeff k]
      dsimp only [a]
      ring
    simp_rw [hterm]
    change (∑ k : Fin n, (∑ j ≤ k, ξ j ω) * (a k.succ - a k.castSucc)) =
      ∑ k : Fin n, ξ k ω * (X t ω - stoppedProcess X (τ k) t ω)
    rw [sum_Iic_mul_sub_succ]
    have hlast : a (Fin.last n) = X t ω := by
      dsimp only [a]
      rw [show V.time (Fin.last n) = fun _ => ⊤ from htime_last]
      simp [stoppedProcess_const_top]
    rw [hlast]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    dsimp only [a]
    rw [show V.time j.castSucc = τ j from htime_castSucc j]

/-- For a step process, the truncated step indicator sums to the process at `u` when `u ≤ t`, and
to `0` otherwise. -/
private lemma sum_min_indicator_eq (W : StepProcess 𝓕) (t u : ℝ≥0) (ω : Ω) :
    (∑ k : Fin W.length, W.coeff k ω *
      (if (min (t : WithTop ℝ≥0) (W.time k.castSucc ω)).untopA < u ∧
          u ≤ (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA then (1 : ℝ) else 0)) =
      if u ≤ t then W.toProcess u ω else 0 := by
  classical
  by_cases hu : u ≤ t
  · rw [ite_eq_left hu]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne1 : min (t : WithTop ℝ≥0) (W.time k.castSucc ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
    have hne2 : min (t : WithTop ℝ≥0) (W.time k.succ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
    have hlt : (min (t : WithTop ℝ≥0) (W.time k.castSucc ω)).untopA < u ↔
        W.time k.castSucc ω < (u : WithTop ℝ≥0) := by
      rw [WithTop.untopA_lt_iff (a := u) hne1, min_lt_iff]
      constructor
      · rintro (htu | hτu)
        · exact absurd htu (not_lt.mpr (WithTop.coe_le_coe.mpr hu))
        · exact hτu
      · exact Or.inr
    have hle : u ≤ (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA ↔
        (u : WithTop ℝ≥0) ≤ W.time k.succ ω := by
      rw [WithTop.le_untopA_iff (a := u) hne2, le_min_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨WithTop.coe_le_coe.mpr hu, h⟩
    by_cases hcond : W.time k.castSucc ω < (u : WithTop ℝ≥0) ∧
        (u : WithTop ℝ≥0) ≤ W.time k.succ ω
    · have hcond' : (min (t : WithTop ℝ≥0) (W.time k.castSucc ω)).untopA < u ∧
          u ≤ (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA :=
        ⟨hlt.mpr hcond.1, hle.mpr hcond.2⟩
      have hmem : ω ∈ {ω | W.time k.castSucc ω < (u : WithTop ℝ≥0) ∧
          (u : WithTop ℝ≥0) ≤ W.time k.succ ω} := hcond
      rw [ite_eq_left hcond',
        show {ω | W.time k.castSucc ω < (u : WithTop ℝ≥0) ∧
          (u : WithTop ℝ≥0) ≤ W.time k.succ ω}.indicator (W.coeff k) ω = W.coeff k ω from
          Set.indicator_of_mem hmem (W.coeff k)]
      ring
    · have hcond' : ¬ ((min (t : WithTop ℝ≥0) (W.time k.castSucc ω)).untopA < u ∧
          u ≤ (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA) :=
        fun h => hcond ⟨hlt.mp h.1, hle.mp h.2⟩
      have hnomem : ω ∉ {ω | W.time k.castSucc ω < (u : WithTop ℝ≥0) ∧
          (u : WithTop ℝ≥0) ≤ W.time k.succ ω} := hcond
      rw [ite_eq_right hcond',
        show {ω | W.time k.castSucc ω < (u : WithTop ℝ≥0) ∧
          (u : WithTop ℝ≥0) ≤ W.time k.succ ω}.indicator (W.coeff k) ω = 0 from
          Set.indicator_of_notMem hnomem (W.coeff k)]
      ring
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : min (t : WithTop ℝ≥0) (W.time k.succ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
    have hb_le : (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA ≤ t := by
      rw [WithTop.untopA_le_iff hne]
      exact min_le_left _ _
    have hnot : ¬ u ≤ (min (t : WithTop ℝ≥0) (W.time k.succ ω)).untopA :=
      not_le.mpr (lt_of_le_of_lt hb_le (not_le.mp hu))
    rw [ite_eq_right (fun h => hnot h.2)]
    ring

/-- On a finite set of nonnegative reals, any function is a constant plus a linear combination of
the suffix indicators `s ↦ 1 {u ≤ s}`, `u` in the set. -/
private lemma exists_sum_indicator_eq_on {F : Finset ℝ≥0} (x : ℝ≥0 → ℝ) :
    ∃ (c0 : ℝ) (c : ℝ≥0 → ℝ),
      ∀ s ∈ F, x s = c0 + ∑ u ∈ F, c u * (if u ≤ s then (1 : ℝ) else 0) := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
      exact ⟨0, fun _ => 0, by simp⟩
  | insert a s hs ih =>
      obtain ⟨c0, c, hc⟩ := ih
      let c' : ℝ≥0 → ℝ := Function.update c a (x a - (c0 + ∑ u ∈ s, c u))
      have ha_notin : a ∉ s := fun hmem => lt_irrefl a (hs a hmem)
      have hc'_s : ∀ u ∈ s, c' u = c u := by
        intro u hu
        have hne : u ≠ a := fun h => ha_notin (h ▸ hu)
        simp [c', Function.update_of_ne hne]
      have hc'_a : c' a = x a - (c0 + ∑ u ∈ s, c u) := by simp [c']
      refine ⟨c0, c', fun t ht => ?_⟩
      rw [Finset.mem_insert] at ht
      rcases ht with hta | hts
      · subst t
        have hsum : (∑ u ∈ insert a s, c' u * (if u ≤ a then (1 : ℝ) else 0)) =
            c' a + ∑ u ∈ s, c u := by
          rw [Finset.sum_insert ha_notin, ite_eq_left le_rfl, mul_one, hc'_a]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hua : u ≤ a := le_of_lt (hs u hu)
          rw [hc'_s u hu, ite_eq_left hua, mul_one]
        rw [hsum, hc'_a]
        ring
      · have hta : ¬ a ≤ t := not_le.mpr (hs t hts)
        have hsum : (∑ u ∈ insert a s, c' u * (if u ≤ t then (1 : ℝ) else 0)) =
            ∑ u ∈ s, c u * (if u ≤ t then (1 : ℝ) else 0) := by
          rw [Finset.sum_insert ha_notin, ite_eq_right hta, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun u hu => by rw [hc'_s u hu]
        rw [hsum]
        exact hc t hts

/-- The σ-field at an optional time is monotone in the time, for the values `t ∧ τ`. -/
private lemma untopA_min_mono {t : ℝ≥0} {σ τ : WithTop ℝ≥0} (h : σ ≤ τ) :
    (min (t : WithTop ℝ≥0) σ).untopA ≤ (min (t : WithTop ℝ≥0) τ).untopA := by
  have hle : min (t : WithTop ℝ≥0) σ ≤ min (t : WithTop ℝ≥0) τ := min_le_min le_rfl h
  have hne : min (t : WithTop ℝ≥0) τ ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
  exact WithTop.untopA_mono hne hle

/-- Check of `StepProcess.integral`: for each `ω`, the elementary integral depends only on the path
of the step process, not on the times and coefficients that represent it. -/
theorem stepProcess_integral_congr (U V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (h : ∀ t, U.toProcess t ω = V.toProcess t ω) (t : ℝ≥0) :
    U.integral X t ω = V.integral X t ω := by
  classical
  let x : ℝ≥0 → ℝ := fun s => X s ω
  let aU : Fin U.length → ℝ≥0 := fun k => (min (t : WithTop ℝ≥0) (U.time k.castSucc ω)).untopA
  let bU : Fin U.length → ℝ≥0 := fun k => (min (t : WithTop ℝ≥0) (U.time k.succ ω)).untopA
  let aV : Fin V.length → ℝ≥0 := fun k => (min (t : WithTop ℝ≥0) (V.time k.castSucc ω)).untopA
  let bV : Fin V.length → ℝ≥0 := fun k => (min (t : WithTop ℝ≥0) (V.time k.succ ω)).untopA
  let F : Finset ℝ≥0 := (Finset.univ.image aU) ∪ (Finset.univ.image bU) ∪
    (Finset.univ.image aV) ∪ (Finset.univ.image bV)
  have hUL : U.integral X t ω = ∑ k : Fin U.length, U.coeff k ω * (x (bU k) - x (aU k)) := by
    rw [StepProcess.integral]
    simp [x, aU, bU, stoppedProcess]
  have hVL : V.integral X t ω = ∑ k : Fin V.length, V.coeff k ω * (x (bV k) - x (aV k)) := by
    rw [StepProcess.integral]
    simp [x, aV, bV, stoppedProcess]
  have hsum_all : ∀ u : ℝ≥0,
      (∑ k : Fin U.length, U.coeff k ω * (if aU k < u ∧ u ≤ bU k then (1 : ℝ) else 0)) =
        ∑ k : Fin V.length, V.coeff k ω * (if aV k < u ∧ u ≤ bV k then (1 : ℝ) else 0) := by
    intro u
    have hU := sum_min_indicator_eq U t u ω
    have hV := sum_min_indicator_eq V t u ω
    dsimp only [aU, bU, aV, bV]
    rw [hU, hV]
    by_cases hu : u ≤ t
    · rw [ite_eq_left hu, ite_eq_left hu]
      exact h u
    · rw [ite_eq_right hu, ite_eq_right hu]
  obtain ⟨c0, c, hcx⟩ := exists_sum_indicator_eq_on (F := F) x
  let x' : ℝ≥0 → ℝ := fun s => c0 + ∑ u ∈ F, c u * (if u ≤ s then (1 : ℝ) else 0)
  have haU_mem : ∀ k : Fin U.length, aU k ∈ F := by
    intro k
    simp [F]
  have hbU_mem : ∀ k : Fin U.length, bU k ∈ F := by
    intro k
    simp [F]
  have haV_mem : ∀ k : Fin V.length, aV k ∈ F := by
    intro k
    simp [F]
  have hbV_mem : ∀ k : Fin V.length, bV k ∈ F := by
    intro k
    simp [F]
  have hxU : ∀ k : Fin U.length, x (bU k) - x (aU k) = x' (bU k) - x' (aU k) := by
    intro k
    rw [hcx (bU k) (hbU_mem k), hcx (aU k) (haU_mem k)]
  have hxV : ∀ k : Fin V.length, x (bV k) - x (aV k) = x' (bV k) - x' (aV k) := by
    intro k
    rw [hcx (bV k) (hbV_mem k), hcx (aV k) (haV_mem k)]
  have hdiffU : ∀ k : Fin U.length, x' (bU k) - x' (aU k) =
      ∑ u ∈ F, c u *
        (if aU k < u ∧ u ≤ bU k then (1 : ℝ) else 0) := by
    intro k
    have hab : aU k ≤ bU k := by
      dsimp only [aU, bU]
      exact untopA_min_mono (U.mono ω (Fin.castSucc_le_succ k))
    have hsub : x' (bU k) - x' (aU k) =
        ∑ u ∈ F, c u * ((if u ≤ bU k then (1 : ℝ) else 0) -
          (if u ≤ aU k then (1 : ℝ) else 0)) := by
      dsimp only [x']
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsub]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    by_cases hb : u ≤ bU k <;> by_cases ha : u ≤ aU k
    · have hnot : ¬ aU k < u := not_lt_of_ge ha
      rw [ite_eq_left hb, ite_eq_left ha, ite_eq_right (fun h => hnot h.1)]
      ring
    · have hau : aU k < u := lt_of_not_ge ha
      rw [ite_eq_left hb, ite_eq_right ha, ite_eq_left ⟨hau, hb⟩]
      ring
    · exact absurd (ha.trans hab) (not_le.mpr (lt_of_not_ge hb))
    · have hbu : bU k < u := lt_of_not_ge hb
      rw [ite_eq_right hb, ite_eq_right ha,
        ite_eq_right (fun h => not_le.mpr hbu h.2)]
      ring
  have hdiffV : ∀ k : Fin V.length, x' (bV k) - x' (aV k) =
      ∑ u ∈ F, c u *
        (if aV k < u ∧ u ≤ bV k then (1 : ℝ) else 0) := by
    intro k
    have hab : aV k ≤ bV k := by
      dsimp only [aV, bV]
      exact untopA_min_mono (V.mono ω (Fin.castSucc_le_succ k))
    have hsub : x' (bV k) - x' (aV k) =
        ∑ u ∈ F, c u * ((if u ≤ bV k then (1 : ℝ) else 0) -
          (if u ≤ aV k then (1 : ℝ) else 0)) := by
      dsimp only [x']
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsub]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    by_cases hb : u ≤ bV k <;> by_cases ha : u ≤ aV k
    · have hnot : ¬ aV k < u := not_lt_of_ge ha
      rw [ite_eq_left hb, ite_eq_left ha, ite_eq_right (fun h => hnot h.1)]
      ring
    · have hau : aV k < u := lt_of_not_ge ha
      rw [ite_eq_left hb, ite_eq_right ha, ite_eq_left ⟨hau, hb⟩]
      ring
    · exact absurd (ha.trans hab) (not_le.mpr (lt_of_not_ge hb))
    · have hbu : bV k < u := lt_of_not_ge hb
      rw [ite_eq_right hb, ite_eq_right ha,
        ite_eq_right (fun h => not_le.mpr hbu h.2)]
      ring
  have hU' : (∑ k : Fin U.length, U.coeff k ω * (x' (bU k) - x' (aU k))) =
      ∑ u ∈ F, c u * (∑ k : Fin U.length,
        U.coeff k ω * (if aU k < u ∧ u ≤ bU k then (1 : ℝ) else 0)) := by
    simp_rw [hdiffU, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hV' : (∑ k : Fin V.length, V.coeff k ω * (x' (bV k) - x' (aV k))) =
      ∑ u ∈ F, c u * (∑ k : Fin V.length,
        V.coeff k ω * (if aV k < u ∧ u ≤ bV k then (1 : ℝ) else 0)) := by
    simp_rw [hdiffV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hUL, hVL]
  simp_rw [hxU, hxV]
  rw [hU', hV']
  exact Finset.sum_congr rfl fun u _ => by rw [hsum_all u]

/-- The value of a nonnegative real seen in `WithTop` under `untopA`. -/
private lemma untopA_coe_nnreal (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a := by
  change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑a) = a
  exact WithTop.untopD_coe _ a

/-- `(V · X)_0 = 0`, `V · X = V · (X - X_0)`, and the path of `V · X` at `ω` is continuous
when the path of `X` at `ω` is continuous. -/
theorem stepProcess_integral_basic (V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    V.integral X 0 ω = 0 ∧ (∀ t, V.integral X t ω = V.integral (fun t ω ↦ X t ω - X 0 ω) t ω) ∧
      ((Continuous fun t ↦ X t ω) → Continuous fun t ↦ V.integral X t ω) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [StepProcess.integral]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [stoppedProcess_zero_time, stoppedProcess_zero_time]
    ring
  · intro t
    rw [StepProcess.integral, StepProcess.integral]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hst : ∀ τ : Ω → WithTop ℝ≥0,
        stoppedProcess (fun t ω => X t ω - X 0 ω) τ t ω = stoppedProcess X τ t ω - X 0 ω := by
      intro τ
      rfl
    rw [hst (V.time k.succ), hst (V.time k.castSucc)]
    ring
  · intro hX
    rw [show (fun t : ℝ≥0 => V.integral X t ω) = fun t : ℝ≥0 => ∑ k : Fin V.length,
        V.coeff k ω * (stoppedProcess X (V.time k.succ) t ω -
          stoppedProcess X (V.time k.castSucc) t ω) by
      funext t
      rw [StepProcess.integral]]
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    exact Continuous.mul continuous_const
      ((continuous_stoppedProcess hX (V.time k.succ)).sub
        (continuous_stoppedProcess hX (V.time k.castSucc)))

/-- A process stopped at the constant time `a` is the path evaluated at `min t a`. -/
private lemma stoppedProcess_const_eq (X : ℝ≥0 → Ω → ℝ) (a t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ : Ω => (a : WithTop ℝ≥0)) t ω = X (min t a) ω := by
  simp only [stoppedProcess]
  rw [show min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0) = ((min t a : ℝ≥0) : WithTop ℝ≥0) from
    (WithTop.coe_min t a).symm, untopA_coe_nnreal]

/-- Check of `StepProcess.IsElementary`: for fixed times `s ≤ u` and an event `B` of `𝓕 s`,
the indicator of `(s, u] × B` belongs to the class `𝓔`, and its elementary integral is
`1_B (X_{t ∧ u} - X_{t ∧ s})`. -/
theorem exists_isElementary_indicator {s u : ℝ≥0} (hsu : s ≤ u) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    ∃ V : StepProcess 𝓕, V.IsElementary ∧
      (∀ (t : ℝ≥0) ω, V.toProcess t ω = (Set.Ioc s u ×ˢ B).indicator (fun _ ↦ 1) (t, ω)) ∧
        ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω,
          V.integral X t ω = B.indicator (fun ω ↦ X (min t u) ω - X (min t s) ω) ω := by
  classical
  have hs_stop : IsStoppingTime 𝓕 (fun _ : Ω => (s : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 s
  have hu_stop : IsStoppingTime 𝓕 (fun _ : Ω => (u : WithTop ℝ≥0)) :=
    isStoppingTime_const 𝓕 u
  let time : Fin 2 → Ω → WithTop ℝ≥0 :=
    ![fun _ : Ω => (s : WithTop ℝ≥0), fun _ : Ω => (u : WithTop ℝ≥0)]
  have htime_zero : time 0 = fun _ : Ω => (s : WithTop ℝ≥0) := rfl
  have htime_one : time 1 = fun _ : Ω => (u : WithTop ℝ≥0) := rfl
  have htime_stop : ∀ i : Fin 2, IsStoppingTime 𝓕 (time i) := by
    intro i
    fin_cases i
    · simpa [htime_zero] using hs_stop
    · simpa [htime_one] using hu_stop
  have htime_mono : ∀ ω, Monotone fun i : Fin 2 => time i ω := by
    intro ω i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change time 0 ω ≤ time 1 ω
      rw [htime_zero, htime_one]
      exact WithTop.coe_le_coe.mpr hsu
    · simp at hij
    · rfl
  let coeff : Fin 1 → Ω → ℝ := fun _ => B.indicator (fun _ : Ω => (1 : ℝ))
  have hcoeff_meas : ∀ k : Fin 1, Measurable[(htime_stop k.castSucc).ambientSpace] (coeff k) := by
    intro k
    fin_cases k
    have ht0 : time ((0 : Fin 1).castSucc) = fun _ : Ω => (s : WithTop ℝ≥0) := by
      simpa using htime_zero
    have hamb : (htime_stop (0 : Fin 1).castSucc).ambientSpace = (hs_stop).ambientSpace :=
      ambientSpace_congr ht0 _ hs_stop
    rw [hamb, ambientSpace_isStoppingTime_const s]
    exact (measurable_const : Measurable[𝓕 s] (fun _ : Ω => (1 : ℝ))).indicator hB
  let V : StepProcess 𝓕 :=
    { length := 1
      time := time
      coeff := coeff
      isStoppingTime := htime_stop
      mono := htime_mono
      measurable_coeff := hcoeff_meas }
  have hprocess : ∀ (t : ℝ≥0) ω,
      V.toProcess t ω = (Set.Ioc s u ×ˢ B).indicator (fun _ ↦ 1) (t, ω) := by
    intro t ω
    have hto : V.toProcess t ω =
        if (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
          then B.indicator (fun _ : Ω => (1 : ℝ)) ω else 0 := by
      have h1 : V.toProcess t ω =
          ({ω | (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
            (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)}.indicator
              (B.indicator (fun _ : Ω => (1 : ℝ))) ω) := by
        simp only [V, StepProcess.toProcess, time, coeff, Fin.sum_univ_one, Fin.castSucc_zero,
          Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h1]
      by_cases hcond : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
            (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} from hcond), ite_eq_left hcond]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
            (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} from hcond), ite_eq_right hcond]
    rw [hto]
    by_cases hcond : s < t ∧ t ≤ u
    · have hcond' : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
        ⟨WithTop.coe_lt_coe.mpr hcond.1, WithTop.coe_le_coe.mpr hcond.2⟩
      by_cases hω : ω ∈ B
      · have hB1 : B.indicator (fun _ : Ω => (1 : ℝ)) ω = 1 := by
          rw [Set.indicator_of_mem hω]
        have hI : (Set.Ioc s u ×ˢ B).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (t, ω) = 1 := by
          rw [Set.indicator_of_mem (show (t, ω) ∈ Set.Ioc s u ×ˢ B from ⟨hcond, hω⟩)]
        rw [ite_eq_left hcond', hB1, hI]
      · have hB0 : B.indicator (fun _ : Ω => (1 : ℝ)) ω = 0 := by
          rw [Set.indicator_of_notMem hω]
        have hI0 : (Set.Ioc s u ×ˢ B).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (t, ω) = 0 := by
          rw [Set.indicator_of_notMem (show (t, ω) ∉ Set.Ioc s u ×ˢ B from fun h => hω h.2)]
        rw [ite_eq_left hcond', hB0, hI0]
    · have hcond' : ¬ ((s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)) := by
        intro h
        exact hcond ⟨WithTop.coe_lt_coe.mp h.1, WithTop.coe_le_coe.mp h.2⟩
      rw [ite_eq_right hcond',
        Set.indicator_of_notMem (show (t, ω) ∉ Set.Ioc s u ×ˢ B from fun h => hcond ⟨h.1.1, h.1.2⟩)]
  have helem : V.IsElementary := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k
      · refine ⟨(s : WithTop ℝ≥0), fun ω => ?_⟩
        change time 0 ω = (s : WithTop ℝ≥0)
        rw [htime_zero]
      · refine ⟨(u : WithTop ℝ≥0), fun ω => ?_⟩
        change time 1 ω = (u : WithTop ℝ≥0)
        rw [htime_one]
    · refine ⟨1, ?_⟩
      intro t ω
      rw [hprocess t ω]
      by_cases h : (t, ω) ∈ Set.Ioc s u ×ˢ B
      · rw [Set.indicator_of_mem h]
        norm_num
      · rw [Set.indicator_of_notMem h]
        norm_num
  have hintegral : ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω,
      V.integral X t ω = B.indicator (fun ω ↦ X (min t u) ω - X (min t s) ω) ω := by
    intro X t ω
    have hto : V.integral X t ω =
        B.indicator (fun _ : Ω => (1 : ℝ)) ω *
          (stoppedProcess X (fun _ : Ω => (u : WithTop ℝ≥0)) t ω -
            stoppedProcess X (fun _ : Ω => (s : WithTop ℝ≥0)) t ω) := by
      simp [V, StepProcess.integral, time, coeff]
    rw [hto, stoppedProcess_const_eq X u t ω, stoppedProcess_const_eq X s t ω]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      ring
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      ring
  exact ⟨V, helem, hprocess, hintegral⟩

end Kallenberg.Internal.StochasticCalculus

