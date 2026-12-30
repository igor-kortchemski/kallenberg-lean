/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions

/-! # Auxiliary results: the definitions for time processes and measures on the half-line

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section TimeProcessJumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The value of `timeProcess τ` at time `t`. -/
private lemma node_timeProcess_apply {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    timeProcess τ t ω = if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  simp only [timeProcess, Set.indicator_apply, Set.mem_ofPred_eq]

/-- A left limit from an eventually constant function on `𝓝[<] t`, for `t > 0`. -/
private lemma node_leftLim_eq_of_eventually_eq {x : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t)
    {c : ℝ} (h : ∀ᶠ s in 𝓝[<] t, x s = c) : Function.leftLim x t = c := by
  have heq : (fun _ : ℝ≥0 => c) =ᶠ[𝓝[<] t] x := h.mono fun _ hs => hs.symm
  have htend : Tendsto x (𝓝[<] t) (𝓝 c) :=
    (tendsto_const_nhds (x := c) (f := 𝓝[<] t)).congr' heq
  exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩) htend

/-- The left limit of the path of `timeProcess τ` at a positive time. -/
private lemma node_leftLim_timeProcess {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Function.leftLim (fun s ↦ timeProcess τ s ω) t =
      if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
  · obtain ⟨t', ht'⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt.trans_le le_top))
    have ht'lt : t' < t := by
      have h' : (t' : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by rwa [ht']
      exact WithTop.coe_lt_coe.mp h'
    have hIoi : Set.Ioi t' ∈ 𝓝 (t : ℝ≥0) := isOpen_Ioi.mem_nhds ht'lt
    have hev : ∀ᶠ s in 𝓝[<] t, timeProcess τ s ω = (1 : ℝ) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hIoi] with s hs _
      rw [node_timeProcess_apply]
      have hτs : τ ω ≤ (s : WithTop ℝ≥0) := by
        rw [← ht']; exact WithTop.coe_le_coe.mpr hs.le
      rw [ite_eq_left hτs]
    rw [node_leftLim_eq_of_eventually_eq ht hev, ite_eq_left hlt]
  · have hev : ∀ᶠ s in 𝓝[<] t, timeProcess τ s ω = (0 : ℝ) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards with s hst
      rw [node_timeProcess_apply]
      have hst' : s < t := Set.mem_Iio.mp hst
      have hns : ¬ (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := by
        rw [WithTop.coe_le_coe]; exact not_le.mpr hst'
      rw [heq, ite_eq_right hns]
    rw [node_leftLim_eq_of_eventually_eq ht hev]
    rw [heq, ite_eq_right (lt_irrefl _)]
  · have hev : ∀ᶠ s in 𝓝[<] t, timeProcess τ s ω = (0 : ℝ) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards with s hst
      rw [node_timeProcess_apply]
      have hst' : s < t := Set.mem_Iio.mp hst
      have hst'' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hst'.le
      have hns : ¬ τ ω ≤ (s : WithTop ℝ≥0) := not_le.mpr (hst''.trans_lt hgt)
      rw [ite_eq_right hns]
    rw [node_leftLim_eq_of_eventually_eq ht hev, ite_eq_right (not_lt.mpr hgt.le)]

/-- The jump of the path of `timeProcess τ` at a positive time. -/
private lemma node_pathJump_timeProcess_of_pos {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    pathJump (fun s ↦ timeProcess τ s ω) t =
      if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  rw [pathJump, node_timeProcess_apply, node_leftLim_timeProcess ht]
  rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
  · have hle : τ ω ≤ (t : WithTop ℝ≥0) := hlt.le
    have hnot : ¬ τ ω = (t : WithTop ℝ≥0) := hlt.ne
    rw [ite_eq_left hle, ite_eq_left hlt, ite_eq_right hnot, sub_self]
  · rw [heq, ite_eq_left (le_refl _), ite_eq_right (lt_irrefl _), ite_eq_left rfl, sub_zero]
  · have hle : ¬ τ ω ≤ (t : WithTop ℝ≥0) := not_le.mpr hgt
    have hlt' : ¬ τ ω < (t : WithTop ℝ≥0) := not_lt.mpr hgt.le
    have hnot : ¬ τ ω = (t : WithTop ℝ≥0) := hgt.ne'
    rw [ite_eq_right hle, ite_eq_right hlt', ite_eq_right hnot, sub_self]

/-- The jump of the path of `timeProcess τ` at time `0` is `0`. -/
private lemma node_pathJump_timeProcess_zero {τ : Ω → WithTop ℝ≥0} (ω : Ω) :
    pathJump (fun s ↦ timeProcess τ s ω) 0 = 0 := by
  rw [pathJump]
  have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
  rw [leftLim_eq_of_isBot hbot, sub_self]

/-- For `τ > 0`, the jumps of `timeProcess τ` at a time `σ` vanish almost surely iff `σ` misses `τ`
on finite times almost surely. -/
private lemma node_timeProcess_jumps_zero_iff {τ σ : Ω → WithTop ℝ≥0}
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω = (t : WithTop ℝ≥0) →
      pathJump (fun s ↦ timeProcess τ s ω) t = 0) ↔
      P {ω | σ ω = τ ω ∧ τ ω < ⊤} = 0 := by
  constructor
  · intro h
    have hN : P {ω | ¬ (∀ t : ℝ≥0, σ ω = (t : WithTop ℝ≥0) →
        pathJump (fun s ↦ timeProcess τ s ω) t = 0)} = 0 := ae_iff.mp h
    have hN0 : P {ω | ¬ (0 < τ ω)} = 0 := ae_iff.mp hpos
    refine measure_mono_null ?_ (measure_union_null hN hN0)
    intro ω hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    obtain ⟨hQLω, hposω⟩ := hmem
    obtain ⟨hEq, hlt⟩ := hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
    have htpos : 0 < t := by
      have : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by simpa [ht] using hposω
      exact WithTop.coe_lt_coe.mp this
    have hσt : σ ω = (t : WithTop ℝ≥0) := by rw [hEq, ht]
    have hzero := hQLω t hσt
    have hone := node_pathJump_timeProcess_of_pos (τ := τ) htpos ω
    rw [ite_eq_left ht.symm] at hone
    rw [hone] at hzero
    norm_num at hzero
  · intro h0
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    push Not at hω
    obtain ⟨t, ht, hjump⟩ := hω
    have ht0 : t ≠ 0 := by
      intro h0t
      apply hjump
      rw [h0t]
      exact node_pathJump_timeProcess_zero ω
    have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have hjeq := node_pathJump_timeProcess_of_pos (τ := τ) htpos ω
    have hτt : τ ω = (t : WithTop ℝ≥0) := by
      by_contra hne
      rw [hjeq, ite_eq_right hne] at hjump
      exact hjump rfl
    exact ⟨by rw [ht, hτt], by rw [hτt]; exact WithTop.coe_lt_top t⟩

end TimeProcessJumps

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- Check of `Measure.IsPurelyAtomic`: a σ-finite measure is purely atomic iff it is carried by a
countable set. -/
theorem isPurelyAtomic_iff_exists_countable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [SigmaFinite μ] :
    μ.IsPurelyAtomic ↔ ∃ C : Set E, C.Countable ∧ μ Cᶜ = 0 := by
  constructor
  · intro h
    refine ⟨Measure.atoms μ, ?_, h⟩
    exact Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := μ) (As := fun x : E ↦ {x}) (fun x ↦ measurableSet_singleton x)
      (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy)
  · rintro ⟨C, hC, hCc⟩
    have hrest : μ (C ∩ (Measure.atoms μ)ᶜ) = 0 := by
      have hset : C ∩ (Measure.atoms μ)ᶜ = ⋃ x ∈ C ∩ (Measure.atoms μ)ᶜ, ({x} : Set E) := by
        ext x; simp
      rw [hset]
      refine (measure_biUnion_null_iff (hC.mono Set.inter_subset_left)).2 ?_
      intro x hx
      have hx' : x ∉ Measure.atoms μ := hx.2
      simpa [Measure.atoms] using hx'
    have hsub : (Measure.atoms μ)ᶜ ⊆ Cᶜ ∪ (C ∩ (Measure.atoms μ)ᶜ) := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact Or.inr ⟨hxC, hx⟩
      · exact Or.inl hxC
    refine measure_mono_null hsub (measure_union_null hCc hrest)

omit [IsProbabilityMeasure P] in
/-- Check of `IsQuasiLeftContinuous` and `HasAccessibleJumps`: for an optional time `τ > 0`, the
process `1 {τ ≤ t}` is quasi-left-continuous iff `τ` is totally inaccessible, and has accessible
jumps iff `τ` is accessible. -/
theorem isQuasiLeftContinuous_timeProcess_iff {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    (IsQuasiLeftContinuous 𝓕 P (timeProcess τ) ↔ IsTotallyInaccessibleTime 𝓕 P τ) ∧
      (HasAccessibleJumps 𝓕 P (timeProcess τ) ↔ IsAccessibleTime 𝓕 P τ) := by
  constructor
  · constructor
    · intro hQL
      refine ⟨hτ, fun σ hσ ↦ ?_⟩
      exact (node_timeProcess_jumps_zero_iff (P := P) (τ := τ) (σ := σ) hpos).mp (hQL σ hσ)
    · intro hTI σ hσ
      exact (node_timeProcess_jumps_zero_iff (P := P) (τ := τ) (σ := σ) hpos).mpr
        (hTI.measure_eq_zero σ hσ)
  · constructor
    · intro hJ
      refine ⟨hτ, fun σ hσ ↦ ?_⟩
      exact (node_timeProcess_jumps_zero_iff (P := P) (τ := τ) (σ := σ) hpos).mp (hJ σ hσ)
    · intro hA σ hσ
      exact (node_timeProcess_jumps_zero_iff (P := P) (τ := τ) (σ := σ) hpos).mpr
        (hA.measure_eq_zero σ hσ)

/-- The strict past of the constant time `⊤` is the σ-field generated by all `𝓕 t`. -/
private lemma node_strictPast_top_eq (𝓕 : Filtration ℝ≥0 m) :
    𝓕.strictPast (fun _ : Ω => (⊤ : WithTop ℝ≥0)) = ⨆ t, 𝓕 t := by
  rw [Filtration.strictPast]
  have hgen : MeasurableSpace.generateFrom
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧
        B = A ∩ {ω | (t : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0)}} = ⨆ t, 𝓕 t := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro B ⟨t, A, hA, rfl⟩
      have hset : A ∩ {ω | (t : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0)} = A := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hmem => hmem.1, fun hmem => ⟨hmem, WithTop.coe_lt_top t⟩⟩
      rw [hset]
      exact (le_iSup (fun t => 𝓕 t) t) A hA
    · refine iSup_le fun t => ?_
      intro A hA
      refine MeasurableSpace.measurableSet_generateFrom ⟨t, A, hA, ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hmem => ⟨hmem, WithTop.coe_lt_top t⟩, fun hmem => hmem.1⟩
  rw [hgen]
  apply le_antisymm
  · refine sup_le ?_ le_rfl
    exact (𝓕.mono (bot_le : (⊥ : ℝ≥0) ≤ 0)).trans (le_iSup (fun t => 𝓕 t) 0)
  · exact le_sup_right

/-- The strict past of an optional time is contained in its σ-field. -/
private lemma node_strictPast_le_ambientSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.strictPast τ ≤ hτ.ambientSpace := by
  rw [Filtration.strictPast]
  refine sup_le ?_ ?_
  · have h0 : 𝓕 0 ≤ hτ.ambientSpace := by
      intro B hB
      refine ⟨𝓕.le 0 B hB, fun t => ?_⟩
      have hBt : MeasurableSet[𝓕 t] B := 𝓕.mono zero_le B hB
      exact hBt.inter (hτ t)
    exact (𝓕.mono (bot_le : (⊥ : ℝ≥0) ≤ 0)).trans h0
  · refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨s, A, hA, rfl⟩
    refine ⟨?_, fun t => ?_⟩
    · have hmA : MeasurableSet[m] A := 𝓕.le s A hA
      have hmτs : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
        𝓕.le s _ (hτ s)
      have hltcomp : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
        have : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        rw [this]
        exact hmτs.compl
      exact hmA.inter hltcomp
    · by_cases hst : s ≤ t
      · have hAt : MeasurableSet[𝓕 t] A := 𝓕.mono hst A hA
        have h_st : MeasurableSet[𝓕 t] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
          𝓕.mono hst _ (hτ s)
        have h_t : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ t
        have hset : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
              {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
            A ∩ ({ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ ∩
              {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          tauto
        rw [hset]
        exact hAt.inter (h_st.compl.inter h_t)
      · have hempty : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
            {ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hsτ⟩, hτt⟩
          have hts : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by
            exact_mod_cast (not_le.mp hst)
          exact (hts.trans hsτ).not_ge hτt
        rw [hempty]
        exact @MeasurableSet.empty Ω (𝓕 t)

omit [IsProbabilityMeasure P] in
/-- Check of `Filtration.IsQuasiLeftContinuous`: the σ-fields `𝓕_{τ-}` and `𝓕_τ` agree on the whole
of `Ω` for all predictable times iff the filtration is quasi-left-continuous and every event belongs
to `⨆ t, 𝓕 t`. -/
theorem forall_strictPast_eq_iff :
    (∀ τ, IsPredictableTime 𝓕 P τ → ∀ hτ : IsStoppingTime 𝓕 τ, 𝓕.strictPast τ = hτ.ambientSpace) ↔
      𝓕.IsQuasiLeftContinuous P ∧ ⨆ t, 𝓕 t = m := by
  constructor
  · intro h
    constructor
    · intro τ hpred hτ A hA
      rw [h τ hpred hτ]
      have hlt : MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
        refine ⟨?_, fun t => ?_⟩
        · have hset : {ω | τ ω < ⊤} =
              ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · intro hltω
              obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hltω)
              obtain ⟨n, hn⟩ := exists_nat_ge r
              exact ⟨n, by rw [← hr]; exact WithTop.coe_le_coe.mpr hn⟩
            · rintro ⟨n, hn⟩
              exact hn.trans_lt (WithTop.coe_lt_top _)
          rw [hset]
          exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hτ n)
        · have hset : {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
              {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · exact fun hmem => hmem.2
            · intro hle
              exact ⟨hle.trans_lt (WithTop.coe_lt_top t), hle⟩
          rw [hset]
          exact hτ t
      exact hA.inter hlt
    · let τtop : Ω → WithTop ℝ≥0 := fun _ => ⊤
      have hpred : IsPredictableTime 𝓕 P τtop := by
        refine ⟨fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0), ?_⟩
        refine ⟨fun n => isStoppingTime_const 𝓕 (n : ℝ≥0), ?_, ?_, ?_⟩
        · exact ae_of_all _ fun ω a b hab => by
            exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hab)
        · exact ae_of_all _ fun ω => by
            simp only [τtop]
            simpa only [Function.comp_def] using
              ((WithTop.tendsto_coe_atTop (ι := ℝ≥0)).comp
                (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
        · exact ae_of_all _ fun ω _ n => WithTop.coe_lt_top _
      have hτtop : IsStoppingTime 𝓕 τtop := by
        intro t
        have hset : {ω | τtop ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hle => WithTop.coe_ne_top (top_le_iff.mp hle)
        rw [hset]
        exact @MeasurableSet.empty Ω (𝓕 t)
      have hamb : hτtop.ambientSpace = m := by
        apply le_antisymm
        · intro A hA
          exact hA.1
        · intro A hA
          refine ⟨hA, fun t => ?_⟩
          have hset : A ∩ {ω | τtop ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun hmem => WithTop.coe_ne_top (top_le_iff.mp hmem.2)
          rw [hset]
          exact @MeasurableSet.empty Ω (𝓕 t)
      have hEq := h τtop hpred hτtop
      rw [← node_strictPast_top_eq (Ω := Ω) (m := m) 𝓕, hEq, hamb]
  · rintro ⟨hQL, htop⟩ τ hpred hτ
    refine le_antisymm (node_strictPast_le_ambientSpace hτ) ?_
    intro A hA
    have hlt : MeasurableSet[𝓕.strictPast τ] {ω | τ ω < ⊤} := by
      have hOne : MeasurableSet[hτ.ambientSpace] (Set.univ : Set Ω) :=
        ⟨MeasurableSet.univ, fun t => by simpa using hτ t⟩
      simpa using hQL τ hpred hτ Set.univ hOne
    have htop_in : MeasurableSet[𝓕.strictPast τ] {ω | τ ω = ⊤} := by
      have hset : {ω | τ ω = ⊤} = {ω | τ ω < ⊤}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, top_le_iff]
      rw [hset]
      exact hlt.compl
    have hA1 : MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ ω < ⊤}) :=
      hQL τ hpred hτ A hA
    let 𝒦 : MeasurableSpace Ω :=
      { MeasurableSet' := fun B => MeasurableSet[𝓕.strictPast τ] (B ∩ {ω | τ ω = ⊤})
        measurableSet_empty := by simp
        measurableSet_compl := by
          intro B hB
          have hset : Bᶜ ∩ {ω | τ ω = ⊤} = {ω | τ ω = ⊤} \ (B ∩ {ω | τ ω = ⊤}) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
            tauto
          rw [hset]
          exact htop_in.diff hB
        measurableSet_iUnion := by
          intro f hf
          have hset : (⋃ n, f n) ∩ {ω | τ ω = ⊤} = ⋃ n, (f n ∩ {ω | τ ω = ⊤}) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_iUnion]
            tauto
          rw [hset]
          exact MeasurableSet.iUnion fun n => hf n }
    have hm_le : m ≤ 𝒦 := by
      rw [← htop]
      refine iSup_le fun t => ?_
      intro B hB
      change MeasurableSet[𝓕.strictPast τ] (B ∩ {ω | τ ω = ⊤})
      have hgen : MeasurableSet[𝓕.strictPast τ] (B ∩ {ω | (t : WithTop ℝ≥0) < τ ω}) := by
        have hle : MeasurableSpace.generateFrom
            {C | ∃ (s : ℝ≥0) (D : Set Ω), MeasurableSet[𝓕 s] D ∧
              C = D ∩ {ω | (s : WithTop ℝ≥0) < τ ω}} ≤ 𝓕.strictPast τ := by
          rw [Filtration.strictPast]
          exact le_sup_right
        exact hle _ (MeasurableSpace.measurableSet_generateFrom ⟨t, B, hB, rfl⟩)
      have hset : B ∩ {ω | τ ω = ⊤} =
          (B ∩ {ω | (t : WithTop ℝ≥0) < τ ω}) ∩ {ω | τ ω = ⊤} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hmem
          exact ⟨⟨hmem.1, hmem.2 ▸ WithTop.coe_lt_top t⟩, hmem.2⟩
        · exact fun hmem => ⟨hmem.1.1, hmem.2⟩
      rw [hset]
      exact hgen.inter htop_in
    have hA2 : MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ ω = ⊤}) := hm_le A hA.1
    have hAu : A = (A ∩ {ω | τ ω < ⊤}) ∪ (A ∩ {ω | τ ω = ⊤}) := by
      ext ω
      by_cases h : τ ω = ⊤
      · constructor
        · intro hmem
          exact Or.inr ⟨hmem, h⟩
        · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
        have hlt : τ ω < ⊤ := by rw [← hr]; exact WithTop.coe_lt_top r
        constructor
        · intro hmem
          exact Or.inl ⟨hmem, hlt⟩
        · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
    rw [hAu]
    exact hA1.union hA2

section MassProcessJumps

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A boundedly finite random measure has finite mass on `(0, t]`. -/
private lemma node_mass_Ioc_lt_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω (Set.Ioc 0 t) < ⊤ :=
  (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)

/-- A boundedly finite random measure has finite mass on `(0, t)`. -/
private lemma node_mass_Ioo_ne_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω (Set.Ioo 0 t) ≠ ⊤ := by
  have hsub : Set.Ioo (0 : ℝ≥0) t ⊆ Set.Ioc 0 t := fun _ hx => ⟨hx.1, hx.2.le⟩
  exact ne_top_of_le_ne_top (node_mass_Ioc_lt_top hξ ω t).ne (measure_mono hsub)

/-- A singleton has finite mass under a time random measure. -/
private lemma node_mass_singleton_lt_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω {t} < ⊤ := by
  by_cases ht : t = 0
  · subst t
    rw [hξ.measure_zero ω]
    exact ENNReal.zero_lt_top
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hsub : ({t} : Set ℝ≥0) ⊆ Set.Ioc 0 t := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨htpos, le_rfl⟩
    exact (measure_mono hsub).trans_lt (node_mass_Ioc_lt_top hξ ω t)

/-- The left limit of the path of `massProcess ξ` at a positive time. -/
private lemma node_leftLim_massProcess {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Function.leftLim (fun s ↦ massProcess ξ s ω) t = (ξ ω (Set.Ioo 0 t)).toReal := by
  have hXmono : Monotone (fun s : ℝ≥0 ↦ massProcess ξ s ω) := by
    intro s s' hss'
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω s').ne
      (measure_mono (Set.Ioc_subset_Ioc_right hss'))
  obtain ⟨u, hu_strict, hu_mem, hu_tend⟩ :=
    exists_seq_strictMono_tendsto' (y := (0 : ℝ≥0)) (x := t) ht
  have hmono_u : Monotone (fun n => Set.Ioc (0 : ℝ≥0) (u n)) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hu_strict.monotone hmn)
  have hUnion : (⋃ n, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioo 0 t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hx0, hxu⟩
      exact ⟨hx0, hxu.trans_lt (hu_mem n).2⟩
    · rintro ⟨hx0, hxt⟩
      have hev : ∀ᶠ n in atTop, x < u n := by
        have hmem : Set.Ioi x ∈ 𝓝 t := isOpen_Ioi.mem_nhds hxt
        exact hu_tend.eventually hmem
      obtain ⟨n, hn⟩ := eventually_atTop.mp hev
      exact ⟨n, hx0, (hn n le_rfl).le⟩
  have htend_enn : Tendsto (fun n => ξ ω (Set.Ioc (0 : ℝ≥0) (u n))) atTop
      (𝓝 (ξ ω (Set.Ioo 0 t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ ω)
      (s := fun n => Set.Ioc (0 : ℝ≥0) (u n)) hmono_u
    simpa [Function.comp_def, hUnion] using h
  have htend_real : Tendsto (fun n => (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) :=
    (ENNReal.tendsto_toReal (node_mass_Ioo_ne_top hξ ω t)).comp htend_enn
  have htend : Tendsto (fun s : ℝ≥0 ↦ massProcess ξ s ω) (𝓝[<] t)
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      have hev : ∀ᶠ n in atTop, y < (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal :=
        htend_real.eventually (isOpen_Ioi.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hmem : Set.Ioo (u N) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (hu_mem N).2
      filter_upwards [hmem] with s hs
      have hle : (ξ ω (Set.Ioc (0 : ℝ≥0) (u N))).toReal ≤ massProcess ξ s ω := by
        exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω s).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hs.1.le))
      have hNu : y < (ξ ω (Set.Ioc (0 : ℝ≥0) (u N))).toReal := hN N le_rfl
      exact lt_of_lt_of_le hNu hle
    · intro y hy
      have hev : ∀ᶠ n in atTop, (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal < y :=
        htend_real.eventually (isOpen_Iio.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun s hs => ?_
      have hst : s < t := Set.mem_Iio.mp hs
      have hevu : ∀ᶠ n in atTop, s < u n :=
        hu_tend.eventually (isOpen_Ioi.mem_nhds hst)
      obtain ⟨M, hM⟩ := eventually_atTop.mp hevu
      let n := max N M
      have hsn : s < u n := hM n (le_max_right N M)
      have hNn : N ≤ n := le_max_left N M
      have hle : massProcess ξ s ω ≤ (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal := by
        exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω (u n)).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hsn.le))
      exact lt_of_le_of_lt hle (hN n hNn)
  exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩) htend

/-- The jumps of `massProcess ξ` are the real masses of the singletons of `ξ`. -/
private lemma node_pathJump_massProcess {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (t : ℝ≥0) (ω : Ω) :
    pathJump (fun s ↦ massProcess ξ s ω) t = (ξ ω {t}).toReal := by
  by_cases ht : t = 0
  · subst t
    rw [pathJump]
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot, sub_self, hξ.measure_zero ω]
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    rw [pathJump, node_leftLim_massProcess hξ htpos ω]
    have hset : Set.Ioc (0 : ℝ≥0) t = Set.Ioo 0 t ∪ {t} := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx0, hxt⟩
        rcases lt_or_eq_of_le hxt with h | h
        · exact Or.inl ⟨hx0, h⟩
        · exact Or.inr h
      · rintro (⟨hx0, hxt⟩ | rfl)
        · exact ⟨hx0, hxt.le⟩
        · exact ⟨htpos, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ≥0) t) ({t} : Set ℝ≥0) := by
      rw [Set.disjoint_singleton_right]
      exact fun hx => lt_irrefl t hx.2
    have hdecomp : ξ ω (Set.Ioc (0 : ℝ≥0) t) =
        ξ ω (Set.Ioo 0 t) + ξ ω {t} := by
      rw [hset, measure_union hdisj (measurableSet_singleton t)]
    have hreal : (ξ ω (Set.Ioc (0 : ℝ≥0) t)).toReal =
        (ξ ω (Set.Ioo 0 t)).toReal + (ξ ω {t}).toReal := by
      rw [hdecomp, ENNReal.toReal_add (node_mass_Ioo_ne_top hξ ω t)
        (node_mass_singleton_lt_top hξ ω t).ne]
    unfold massProcess
    linarith

/-- For a time random measure `ξ`, a jump of `massProcess ξ` vanishes iff `ξ` has no mass at that
time. -/
private lemma node_massProcess_jump_eq_zero_iff {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (t : ℝ≥0) (ω : Ω) :
    pathJump (fun s ↦ massProcess ξ s ω) t = 0 ↔ ξ ω {t} = 0 := by
  rw [node_pathJump_massProcess hξ t ω, ENNReal.toReal_eq_zero_iff,
    or_iff_left (node_mass_singleton_lt_top hξ ω t).ne]

end MassProcessJumps

omit [IsProbabilityMeasure P] in
/-- Check of `IsQuasiLeftContinuousMeasure`: a random measure on `(0, ∞)` is quasi-left-continuous
iff its process is, and a purely atomic one is accessible iff its process has accessible jumps. -/
theorem isQuasiLeftContinuousMeasure_iff {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    (IsQuasiLeftContinuousMeasure 𝓕 P ξ ↔ IsQuasiLeftContinuous 𝓕 P (massProcess ξ)) ∧
      (IsAccessibleMeasure 𝓕 P ξ ↔
        (∀ᵐ ω ∂P, (ξ ω).IsPurelyAtomic) ∧ HasAccessibleJumps 𝓕 P (massProcess ξ)) := by
  constructor
  · constructor
    · intro hQL τ hτ
      filter_upwards [hQL τ hτ] with ω hω t ht
      exact (node_massProcess_jump_eq_zero_iff hξ t ω).mpr (hω t ht)
    · intro hQL τ hτ
      filter_upwards [hQL τ hτ] with ω hω t ht
      exact (node_massProcess_jump_eq_zero_iff hξ t ω).mp (hω t ht)
  · constructor
    · intro hA
      refine ⟨hA.isPurelyAtomic, fun τ hτ => ?_⟩
      filter_upwards [hA.measure_eq_zero τ hτ] with ω hω t ht
      exact (node_massProcess_jump_eq_zero_iff hξ t ω).mpr (hω t ht)
    · rintro ⟨hPA, hJ⟩
      refine ⟨hPA, fun τ hτ => ?_⟩
      filter_upwards [hJ τ hτ] with ω hω t ht
      exact (node_massProcess_jump_eq_zero_iff hξ t ω).mp (hω t ht)

/-- The measurable equivalence `t ↦ (t, ())` from `ℝ≥0` to `ℝ≥0 × Unit`. -/
private noncomputable def nodeUnitEquiv : ℝ≥0 ≃ᵐ (ℝ≥0 × Unit) where
  toFun := fun t => (t, ())
  invFun := Prod.fst
  left_inv := fun _ => rfl
  right_inv := fun p => by
    rcases p with ⟨t, u⟩
    cases u
    rfl
  measurable_toFun := measurable_id.prodMk measurable_const
  measurable_invFun := measurable_fst

/-- Any bounded set in `ℝ≥0` is contained in some `Iic b`. -/
private lemma node_bounded_subset_Iic {S : Set ℝ≥0} (hS : Bornology.IsBounded S) :
    ∃ b : ℝ≥0, S ⊆ Set.Iic b :=
  ⟨sSup S, fun _ hx => (hS.subset_Icc_sInf_sSup hx).2⟩

/-- Measurability of the map `t ↦ (t, ())`. -/
private lemma node_unit_map_measurable : Measurable (fun t : ℝ≥0 => (t, ())) :=
  measurable_id.prodMk measurable_const

/-- The image of a set under `t ↦ (t, ())` is the preimage under the first projection. -/
private lemma node_unit_image_eq (s : Set ℝ≥0) :
    (fun t : ℝ≥0 => (t, ())) '' s = (fun p : ℝ≥0 × Unit => p.1) ⁻¹' s := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hp
    refine ⟨p.1, hp, ?_⟩
    cases p with
    | mk t u => cases u; rfl

/-- The map `t ↦ (t, ())` is injective, so its preimage of its image is the set itself. -/
private lemma node_unit_preimage_image (s : Set ℝ≥0) :
    (fun t : ℝ≥0 => (t, ())) ⁻¹' ((fun t : ℝ≥0 => (t, ())) '' s) = s := by
  ext t
  constructor
  · rintro ⟨a, ha, h⟩
    have hat : a = t := congrArg Prod.fst h
    rwa [hat] at ha
  · intro ht
    exact ⟨t, ht, rfl⟩

/-- Mapping `ℝ≥0` to `ℝ≥0 × Unit` preserves the mass of `Iic b`. -/
private lemma node_map_unit_Iic (μ : Measure ℝ≥0) (b : ℝ≥0) :
    (μ.map (fun t : ℝ≥0 => (t, ()))) (Set.Iic b ×ˢ (Set.univ : Set Unit)) = μ (Set.Iic b) := by
  rw [Measure.map_apply node_unit_map_measurable (measurableSet_Iic.prod MeasurableSet.univ)]
  congr 1
  ext t
  simp

/-- Mapping `ℝ≥0` to `ℝ≥0 × Unit` preserves bounded finiteness. -/
private lemma node_map_unit_isBoundedlyFinite {μ : Measure ℝ≥0} (hμ : μ.IsBoundedlyFinite) :
    (μ.map (fun t : ℝ≥0 => (t, ()))).IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  obtain ⟨b, hb⟩ := node_bounded_subset_Iic hB.image_fst
  have hsub : B ⊆ Set.Iic b ×ˢ (Set.univ : Set Unit) := by
    rintro ⟨t, u⟩ htB
    exact ⟨hb ⟨(t, u), htB, rfl⟩, trivial⟩
  have hIic : (Set.Iic b : Set ℝ≥0) = Set.Icc 0 b := by
    ext x; simp
  have hfin : (μ.map (fun t : ℝ≥0 => (t, ()))) (Set.Iic b ×ˢ (Set.univ : Set Unit)) < ⊤ := by
    rw [node_map_unit_Iic μ b, hIic]
    exact hμ.measure_lt_top_of_isBounded (Metric.isBounded_Icc 0 b)
  exact (measure_mono hsub).trans_lt hfin

/-- A measure whose image under `t ↦ (t, ())` is boundedly finite is boundedly finite. -/
private lemma node_isBoundedlyFinite_of_map_unit {μ : Measure ℝ≥0}
    (hμ : (μ.map (fun t : ℝ≥0 => (t, ()))).IsBoundedlyFinite) : μ.IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  obtain ⟨b, hb⟩ := node_bounded_subset_Iic hB
  have hIic : (Set.Iic b : Set ℝ≥0) = Set.Icc 0 b := by
    ext x; simp
  have hbound : (μ.map (fun t : ℝ≥0 => (t, ()))) (Set.Iic b ×ˢ (Set.univ : Set Unit)) < ⊤ := by
    refine hμ.measure_lt_top_of_isBounded ?_
    rw [hIic]
    exact (Metric.isBounded_Icc 0 b).prod Set.finite_univ.isBounded
  calc μ B ≤ μ (Set.Iic b) := measure_mono hb
    _ = (μ.map (fun t : ℝ≥0 => (t, ()))) (Set.Iic b ×ˢ (Set.univ : Set Unit)) :=
        (node_map_unit_Iic μ b).symm
    _ < ⊤ := hbound

/-- Measurability of a measure-valued map is unchanged by mapping `ℝ≥0` to `ℝ≥0 × Unit`. -/
private lemma node_measurable_map_unit (ν : Ω → Measure ℝ≥0) :
    Measurable ν ↔ Measurable (fun ω => (ν ω).map (fun t : ℝ≥0 => (t, ()))) := by
  constructor
  · intro hν
    exact (Measure.measurable_map (fun t : ℝ≥0 => (t, ())) node_unit_map_measurable).comp hν
  · intro hm
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have himg : MeasurableSet ((fun t : ℝ≥0 => (t, ())) '' s) := by
      rw [node_unit_image_eq]
      exact measurable_fst hs
    have hpre := node_unit_preimage_image s
    have heq : (fun ω => ν ω s) =
        fun ω => ((ν ω).map (fun t : ℝ≥0 => (t, ()))) ((fun t : ℝ≥0 => (t, ())) '' s) := by
      funext ω
      rw [Measure.map_apply node_unit_map_measurable himg, hpre]
    rw [heq]
    exact (Measure.measurable_coe himg).comp hm

/-- A random measure on `(0, ∞)` is a marked random measure on `(0, ∞) × Unit` with the same
masses. -/
private lemma node_isTimeRandomMeasure_map_unit_iff (ν : Ω → Measure ℝ≥0) :
    IsTimeRandomMeasure ν ↔
      IsMarkedRandomMeasure (fun ω => (ν ω).map (fun t : ℝ≥0 => (t, ()))) := by
  constructor
  · intro hν
    refine ⟨?_, ?_, ?_⟩
    · exact (Measure.measurable_map (fun t : ℝ≥0 => (t, ())) node_unit_map_measurable).comp hν.measurable
    · intro ω
      have hpre : (fun t : ℝ≥0 => (t, ())) ⁻¹' (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) = {0} := by
        ext t; simp
      rw [Measure.map_apply node_unit_map_measurable
        (measurableSet_singleton (0 : ℝ≥0) |>.prod MeasurableSet.univ), hpre]
      exact hν.measure_zero ω
    · intro ω
      exact node_map_unit_isBoundedlyFinite (hν.isBoundedlyFinite ω)
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · exact (node_measurable_map_unit ν).mpr hM.measurable
    · intro ω
      have hpre : (fun t : ℝ≥0 => (t, ())) ⁻¹' (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) = {0} := by
        ext t; simp
      have h := hM.measure_zero ω
      rwa [Measure.map_apply node_unit_map_measurable
        (measurableSet_singleton (0 : ℝ≥0) |>.prod MeasurableSet.univ), hpre] at h
    · intro ω
      exact node_isBoundedlyFinite_of_map_unit (hM.isBoundedlyFinite ω)

/-- The mass process of a time random measure equals the mark process on the whole mark space. -/
private lemma node_massProcess_eq_markProcess_unit (ν : Ω → Measure ℝ≥0) :
    massProcess ν = markProcess (fun ω => (ν ω).map (fun t : ℝ≥0 => (t, ()))) Set.univ := by
  funext t ω
  unfold massProcess markProcess
  change (ν ω (Set.Ioc 0 t)).toReal =
    (((ν ω).map (fun t : ℝ≥0 => (t, ()))) (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit))).toReal
  congr 1
  have hpre : (fun t : ℝ≥0 => (t, ())) ⁻¹'
      (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) = Set.Ioc 0 t := by
    ext s; simp
  rw [Measure.map_apply node_unit_map_measurable
    (measurableSet_Ioc.prod MeasurableSet.univ), hpre]

/-- The zero process is a compensator of itself. -/
private lemma node_isCompensator_zero (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsCompensator 𝓕 P (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t; exact measurable_const
    · intro ω; rfl
    · intro ω a b hab; exact le_rfl
    · intro ω; exact continuous_const.isRightContinuous
  · refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
    simp [HasIntegrableLimit, terminalValue, stoppedProcess]
  · unfold IsStronglyPredictable
    exact stronglyMeasurable_const
  · refine ⟨?_, ?_⟩
    · intro t; exact stronglyMeasurable_const
    · refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
      have hzero : (fun t : ℝ≥0 => fun ω : Ω =>
          stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => ((0 : ℝ) - 0))
            (fun _ : Ω => (⊤ : WithTop ℝ≥0)) t ω -
            (fun (_ : ℝ≥0) (_ : Ω) => ((0 : ℝ) - 0)) 0 ω) = fun _ _ => (0 : ℝ) := by
        funext t ω
        simp
      rw [hzero]
      exact martingale_zero ℝ 𝓕 P
  · exact ae_of_all _ fun ω => continuous_const.isRightContinuous

/-- The mark process at the empty mark set is zero. -/
private lemma node_markProcess_empty (ν : Ω → Measure (ℝ≥0 × Unit)) :
    markProcess ν (∅ : Set Unit) = 0 := by
  funext t ω
  simp [markProcess]

omit [IsProbabilityMeasure P] in
/-- A random measure on `(0, ∞)` is a random measure on `(0, ∞) × S` where `S` has one point, with
the same process and the same compensators. -/
theorem isTimeRandomMeasure_iff_unit (ξ η : Ω → Measure ℝ≥0) :
    (IsTimeRandomMeasure ξ ↔ IsMarkedRandomMeasure fun ω ↦ (ξ ω).map fun t ↦ (t, ())) ∧
      massProcess ξ = markProcess (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) Set.univ ∧
        (IsTimeRandomMeasure ξ ∧ IsTimeRandomMeasure η ∧ IsCompensator 𝓕 P (massProcess ξ) (massProcess η) ↔
          IsCompensatorMeasure 𝓕 P (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) fun ω ↦ (η ω).map fun t ↦ (t, ())) := by
  refine ⟨node_isTimeRandomMeasure_map_unit_iff ξ, node_massProcess_eq_markProcess_unit ξ, ?_⟩
  constructor
  · rintro ⟨hξ, hη, hcomp⟩
    refine ⟨(node_isTimeRandomMeasure_map_unit_iff ξ).mp hξ,
      (node_isTimeRandomMeasure_map_unit_iff η).mp hη, ?_⟩
    intro B hB _
    by_cases hmem : (() : Unit) ∈ B
    · have hBuniv : B = Set.univ := by
        ext u; cases u; simp [hmem]
      subst hBuniv
      rw [← node_massProcess_eq_markProcess_unit ξ, ← node_massProcess_eq_markProcess_unit η]
      exact hcomp
    · have hBempty : B = ∅ := by
        ext u; cases u; simp [hmem]
      subst hBempty
      rw [node_markProcess_empty, node_markProcess_empty]
      exact node_isCompensator_zero 𝓕 P
  · intro hCM
    refine ⟨(node_isTimeRandomMeasure_map_unit_iff ξ).mpr hCM.source,
      (node_isTimeRandomMeasure_map_unit_iff η).mpr hCM.isMarkedRandomMeasure, ?_⟩
    have hcomp := hCM.isCompensator Set.univ MeasurableSet.univ Set.finite_univ.isBounded
    rw [← node_massProcess_eq_markProcess_unit ξ, ← node_massProcess_eq_markProcess_unit η] at hcomp
    exact hcomp

end Checks

section PathMeasureChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A monotone right-continuous real path has its right limits equal to its values. -/
private lemma node_stieltjesFunction_eq_of_isRightContinuous {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) :
    ⇑hmono.stieltjesFunction = x := by
  funext t
  rw [Monotone.stieltjesFunction_eq hmono t]
  exact rightLim_eq_of_tendsto (hrc t)

/-- The Stieltjes measure of a monotone right-continuous path gives `x b - x a` to `Ioc a b`. -/
private lemma node_pathMeasure_Ioc {x : ℝ≥0 → ℝ} (hmono : Monotone x) (hrc : IsRightContinuous x)
    (a b : ℝ≥0) :
    pathMeasure x (Set.Ioc a b) = ENNReal.ofReal (x b - x a) := by
  rw [pathMeasure, dite_eq_left hmono]
  have hsf := node_stieltjesFunction_eq_of_isRightContinuous hmono hrc
  simp [hsf]

/-- The Stieltjes measure of a monotone right-continuous path at a singleton is the jump. -/
private lemma node_pathMeasure_singleton {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathMeasure x {t} = ENNReal.ofReal (pathJump x t) := by
  rw [pathMeasure, dite_eq_left hmono]
  have hsf := node_stieltjesFunction_eq_of_isRightContinuous hmono hrc
  simp [pathJump, hsf]

/-- The Stieltjes measure of a monotone right-continuous path has no mass at `0`. -/
private lemma node_pathMeasure_zero {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) :
    pathMeasure x {0} = 0 := by
  rw [node_pathMeasure_singleton hmono hrc 0, pathJump]
  have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
  rw [leftLim_eq_of_isBot hbot, sub_self]
  simp

/-- The Stieltjes measure of a monotone right-continuous path with `x 0 = 0` gives `x q` to `Iic q`.
-/
private lemma node_pathMeasure_Iic {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (h0 : x 0 = 0) (q : ℝ≥0) :
    pathMeasure x (Set.Iic q) = ENNReal.ofReal (x q) := by
  have hset : Set.Iic q = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 q := by
    ext y
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hy
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hy⟩
    · rintro (rfl | ⟨_, hy⟩)
      · exact zero_le
      · exact hy
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 q) := by
    simp [Set.mem_Ioc]
  rw [hset, measure_union hdisj measurableSet_Ioc, node_pathMeasure_zero hmono hrc,
    node_pathMeasure_Ioc hmono hrc 0 q, h0, sub_zero, zero_add]

/-- Measurability of the path measure of an increasing process, restricted to a bounded measurable
set. -/
private lemma node_measurable_pathMeasure_bounded {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω)
    (hzero : ∀ ω, A 0 ω = 0)
    (hmeas : ∀ t, Measurable (A t))
    {B : Set ℝ≥0} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) B := by
  obtain ⟨b, hb⟩ := node_bounded_subset_Iic hBb
  let ν : Ω → Measure ℝ≥0 := fun ω => (pathMeasure (fun t => A t ω)).restrict (Set.Iic b)
  have hν_finite : ∀ ω, IsFiniteMeasure (ν ω) := by
    intro ω
    refine ⟨?huni⟩
    rw [show ν ω Set.univ = (pathMeasure (fun t => A t ω)) (Set.Iic b) from Measure.restrict_apply_univ _]
    rw [node_pathMeasure_Iic (hmono ω) (hrc ω) (hzero ω) b]
    exact ENNReal.ofReal_lt_top
  have hνmeas : Measurable ν := by
    have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
        MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) := by
      rw [BorelSpace.measurable_eq (α := ℝ≥0)]
      exact borel_eq_generateFrom_Iic ℝ≥0
    refine @Measurable.measure_of_isPiSystem Ω ℝ≥0 m (inferInstance : MeasurableSpace ℝ≥0) ν
      hν_finite (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) hgen isPiSystem_Iic ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have hfun : (fun ω => ν ω (Set.Iic t)) =
          fun ω => ENNReal.ofReal (A (min t b) ω) := by
        funext ω
        simp only [ν]
        rw [Measure.restrict_apply measurableSet_Iic]
        have hset : Set.Iic t ∩ Set.Iic b = Set.Iic (min t b) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
        rw [hset, node_pathMeasure_Iic (hmono ω) (hrc ω) (hzero ω) (min t b)]
      rw [hfun]
      exact ENNReal.measurable_ofReal.comp (hmeas (min t b))
    · have hfun : (fun ω => ν ω Set.univ) =
          fun ω => ENNReal.ofReal (A b ω) := by
        funext ω
        simp only [ν]
        rw [Measure.restrict_apply_univ, node_pathMeasure_Iic (hmono ω) (hrc ω) (hzero ω) b]
      rw [hfun]
      exact ENNReal.measurable_ofReal.comp (hmeas b)
  have heq : (fun ω => pathMeasure (fun t => A t ω) B) = fun ω => ν ω B := by
    funext ω
    simp only [ν]
    rw [Measure.restrict_apply hB]
    congr 1
    exact (Set.inter_eq_left.mpr hb).symm
  rw [heq]
  exact (Measure.measurable_coe hB).comp hνmeas

/-- Measurability of the path measure of an increasing process. -/
private lemma node_measurable_pathMeasure {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω)
    (hzero : ∀ ω, A 0 ω = 0)
    (hmeas : ∀ t, Measurable (A t)) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hUnion : B = ⋃ n : ℕ, B ∩ Set.Iic ((n : ℕ) : ℝ≥0) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact ⟨n, hy, hn⟩
    · rintro ⟨n, hy, _⟩
      exact hy
  have hmonoB : Monotone (fun n : ℕ => B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) :=
    fun m n hmn => Set.inter_subset_inter_right B
      (Set.Iic_subset_Iic.mpr (by exact_mod_cast hmn))
  have heval : (fun ω => pathMeasure (fun t => A t ω) B) =
      fun ω => ⨆ n : ℕ, pathMeasure (fun t => A t ω) (B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) := by
    funext ω
    have h := hmonoB.measure_iUnion (μ := pathMeasure (fun t => A t ω))
    rwa [← hUnion] at h
  rw [heval]
  refine Measurable.iSup fun n => ?_
  have hbounded : Bornology.IsBounded (Set.Iic ((n : ℕ) : ℝ≥0)) := by
    have hset : Set.Iic ((n : ℕ) : ℝ≥0) = Set.Icc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0) := by
      ext x; simp
    rw [hset]
    exact Metric.isBounded_Icc 0 _
  exact node_measurable_pathMeasure_bounded hmono hrc hzero hmeas
    (hB.inter measurableSet_Iic) (hbounded.subset Set.inter_subset_right)

/-- First half of the identification: the Stieltjes measure of an increasing process is a time
random measure with the same mass process. -/
private lemma node_isTimeRandomMeasure_pathMeasure {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) :
    IsTimeRandomMeasure (fun ω ↦ pathMeasure fun t ↦ A t ω) ∧
      massProcess (fun ω ↦ pathMeasure fun t ↦ A t ω) = A := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact node_measurable_pathMeasure (fun ω => hA.mono ω) (fun ω => hA.isRightContinuous ω)
        (fun ω => hA.zero ω) (fun t => hA.adapted.measurable)
    · intro ω
      exact node_pathMeasure_zero (hA.mono ω) (hA.isRightContinuous ω)
    · intro ω
      refine ⟨fun B hB => ?_⟩
      obtain ⟨b, hb⟩ := node_bounded_subset_Iic hB
      have hle : (pathMeasure fun t => A t ω) B ≤ (pathMeasure fun t => A t ω) (Set.Iic b) :=
        measure_mono hb
      have hfin : (pathMeasure fun t => A t ω) (Set.Iic b) < ⊤ := by
        rw [node_pathMeasure_Iic (hA.mono ω) (hA.isRightContinuous ω) (hA.zero ω) b]
        exact ENNReal.ofReal_lt_top
      exact hle.trans_lt hfin
  · funext t ω
    simp only [massProcess]
    rw [node_pathMeasure_Ioc (hA.mono ω) (hA.isRightContinuous ω) 0 t]
    have h0 : A 0 ω = 0 := hA.zero ω
    rw [h0, sub_zero]
    exact ENNReal.toReal_ofReal (by simpa [h0] using hA.mono ω (zero_le : (0 : ℝ≥0) ≤ t))

/-- The mass process of a time random measure is right-continuous in time. -/
private lemma node_massProcess_isRightContinuous {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (ω : Ω) :
    IsRightContinuous fun t ↦ massProcess ξ t ω := by
  intro t₀
  have hXmono : Monotone (fun t : ℝ≥0 ↦ massProcess ξ t ω) := by
    intro s t hst
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω t).ne
      (measure_mono (Set.Ioc_subset_Ioc_right hst))
  obtain ⟨u, hu_anti, hu_gt, hu_tend⟩ := exists_seq_strictAnti_tendsto (α := ℝ≥0) t₀
  have hanti : Antitone (fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n)) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hu_anti.antitone hmn)
  have hInter : (⋂ n : ℕ, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioc 0 t₀ := by
    ext x
    constructor
    · intro hx
      have hx0 : x ∈ Set.Ioc (0 : ℝ≥0) (u 0) := Set.mem_iInter.mp hx 0
      refine ⟨hx0.1, ?_⟩
      by_contra hxt
      have hlt : t₀ < x := lt_of_not_ge hxt
      have hev : ∀ᶠ n in atTop, u n < x :=
        hu_tend.eventually (isOpen_Iio.mem_nhds hlt)
      obtain ⟨n, hn⟩ := eventually_atTop.mp hev
      exact not_lt_of_ge (Set.mem_iInter.mp hx n).2 (hn n le_rfl)
    · intro hx
      rw [Set.mem_iInter]
      intro n
      exact ⟨hx.1, hx.2.trans (hu_gt n).le⟩
  have htend_enn : Tendsto (fun n : ℕ => ξ ω (Set.Ioc (0 : ℝ≥0) (u n))) atTop
      (𝓝 (ξ ω (Set.Ioc (0 : ℝ≥0) t₀))) := by
    have h := tendsto_measure_iInter_atTop (μ := ξ ω)
      (s := fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n))
      (fun _ => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, (node_mass_Ioc_lt_top hξ ω (u 0)).ne⟩
    simpa [Function.comp_def, hInter] using h
  have htend_real : Tendsto (fun n : ℕ => (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
      (𝓝 ((ξ ω (Set.Ioc (0 : ℝ≥0) t₀)).toReal)) :=
    (ENNReal.tendsto_toReal (node_mass_Ioc_lt_top hξ ω t₀).ne).comp htend_enn
  have htend : Tendsto (fun t : ℝ≥0 => massProcess ξ t ω) (𝓝[>] t₀)
      (𝓝 (massProcess ξ t₀ ω)) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun s hs => ?_
      have hle : massProcess ξ t₀ ω ≤ massProcess ξ s ω := hXmono hs.le
      exact lt_of_lt_of_le hy hle
    · intro y hy
      have hev : ∀ᶠ n in atTop, (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal < y :=
        htend_real.eventually (isOpen_Iio.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hIio : Set.Iio (u N) ∈ 𝓝 (t₀ : ℝ≥0) := isOpen_Iio.mem_nhds (hu_gt N)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hIio] with s hs hst
      have hle : massProcess ξ s ω ≤ massProcess ξ (u N) ω := hXmono hs.le
      exact lt_of_le_of_lt hle (hN N le_rfl)
  exact htend

/-- The mass process of a time random measure is an increasing process when it is adapted. -/
private lemma node_massProcess_isIncreasingProcess {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hAdap : Adapted 𝓕 (massProcess ξ)) :
    IsIncreasingProcess 𝓕 (massProcess ξ) := by
  refine ⟨hAdap, ?_, ?_, ?_⟩
  · intro ω
    simp [massProcess]
  · intro ω s t hst
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω t).ne
      (measure_mono (Set.Ioc_subset_Ioc_right hst))
  · intro ω
    exact node_massProcess_isRightContinuous hξ ω

/-- The Stieltjes measure of the mass process of a time random measure is the measure itself. -/
private lemma node_pathMeasure_massProcess_eq {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (ω : Ω) :
    pathMeasure (fun t ↦ massProcess ξ t ω) = ξ ω := by
  let x : ℝ≥0 → ℝ := fun t => massProcess ξ t ω
  have hmono : Monotone x := by
    intro s t hst
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω t).ne
      (measure_mono (Set.Ioc_subset_Ioc_right hst))
  have hrc : IsRightContinuous x := node_massProcess_isRightContinuous hξ ω
  have hx0 : x 0 = 0 := by
    simp [x, massProcess]
  let S : Set (Set ℝ≥0) :=
    Set.range (fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t) ∪ {{0}}
  let T : Set (Set ℝ≥0) :=
    Set.range (fun n : ℕ => Set.Ioc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0)) ∪ {{0}}
  have hborel_le : borel ℝ≥0 ≤ MeasurableSpace.generateFrom S := by
    rw [borel_eq_generateFrom_Ioi]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha : a = 0
    · subst a
      have hset : Set.Ioi (0 : ℝ≥0) =
          ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0) := by
        ext y
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · intro hy
          obtain ⟨n, hn⟩ := exists_nat_ge y
          exact ⟨n, hy, hn⟩
        · rintro ⟨n, hy, _⟩
          exact hy
      rw [hset]
      refine MeasurableSet.iUnion fun n => ?_
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨((n : ℕ) : ℝ≥0), rfl⟩)
    · have hapos : 0 < a := pos_iff_ne_zero.mpr ha
      have hset : Set.Ioi a =
          ⋃ n : ℕ, (Set.Ioc (0 : ℝ≥0) (a + (n : ℝ≥0) + 1) \ Set.Ioc (0 : ℝ≥0) a) := by
        ext y
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_sdiff, Set.mem_Ioc]
        constructor
        · intro hya
          have hy0 : 0 < y := hapos.trans hya
          obtain ⟨n, hn⟩ := exists_nat_ge y
          refine ⟨n, ⟨hy0, ?_⟩, fun h => (not_le_of_gt hya) h.2⟩
          exact hn.trans (le_trans (le_add_of_nonneg_left hapos.le) (le_add_right le_rfl))
        · rintro ⟨n, ⟨h0y, _⟩, hna⟩
          by_contra hle
          have hle' : y ≤ a := not_lt.mp hle
          exact hna ⟨h0y, hle'⟩
      rw [hset]
      refine MeasurableSet.iUnion fun n => ?_
      have h1 : MeasurableSet[MeasurableSpace.generateFrom S]
          (Set.Ioc (0 : ℝ≥0) (a + (n : ℝ≥0) + 1)) :=
        MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨a + (n : ℝ≥0) + 1, rfl⟩)
      have h2 : MeasurableSet[MeasurableSpace.generateFrom S] (Set.Ioc (0 : ℝ≥0) a) :=
        MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨a, rfl⟩)
      exact h1.diff h2
  have hborel_ge : MeasurableSpace.generateFrom S ≤ borel ℝ≥0 := by
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rw [← BorelSpace.measurable_eq (α := ℝ≥0)]
    rcases hs with ⟨t, rfl⟩ | rfl
    · exact measurableSet_Ioc
    · exact measurableSet_singleton 0
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom S := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0)]
    exact le_antisymm hborel_le hborel_ge
  have hpi : IsPiSystem S := by
    rintro s hs t ht _
    rcases hs with ⟨a, rfl⟩ | rfl <;> rcases ht with ⟨b, rfl⟩ | rfl
    · refine Or.inl ⟨min a b, ?_⟩
      rw [Set.Ioc_inter_Ioc, max_self]
    · refine Or.inl ⟨0, ?_⟩
      show Set.Ioc (0 : ℝ≥0) 0 = Set.Ioc (0 : ℝ≥0) a ∩ {0}
      have hIoc0 : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact not_lt_of_ge hle h0
      rw [hIoc0]
      exact (Set.disjoint_iff_inter_eq_empty.mp (by
        rw [Set.disjoint_singleton_right]
        intro h
        exact (lt_irrefl (0 : ℝ≥0)) h.1)).symm
    · refine Or.inl ⟨0, ?_⟩
      show Set.Ioc (0 : ℝ≥0) 0 = {0} ∩ Set.Ioc (0 : ℝ≥0) b
      have hIoc0 : Set.Ioc (0 : ℝ≥0) 0 = ∅ := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hle⟩
        exact not_lt_of_ge hle h0
      rw [hIoc0, Set.inter_comm]
      exact (Set.disjoint_iff_inter_eq_empty.mp (by
        rw [Set.disjoint_singleton_right]
        intro h
        exact (lt_irrefl (0 : ℝ≥0)) h.1)).symm
    · have hset : ({0} : Set ℝ≥0) ∩ {0} = {0} := by ext y; simp
      rw [hset]
      exact Or.inr rfl
  have hsubT : T ⊆ S := by
    rintro s (⟨n, rfl⟩ | rfl)
    · exact Or.inl ⟨((n : ℕ) : ℝ≥0), rfl⟩
    · exact Or.inr rfl
  have hcountT : T.Countable := by
    exact (Set.countable_range _).union (Set.countable_singleton ({0} : Set ℝ≥0))
  have hcoverT : ⋃₀ T = Set.univ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      by_cases hy : y = 0
      · subst y
        exact ⟨{0}, Or.inr rfl, rfl⟩
      · have hypos : 0 < y := pos_iff_ne_zero.mpr hy
        obtain ⟨n, hn⟩ := exists_nat_ge y
        exact ⟨Set.Ioc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0), Or.inl ⟨n, rfl⟩, hypos, hn⟩
  have hfinT : ∀ s ∈ T, pathMeasure x s ≠ ⊤ := by
    rintro s (⟨n, rfl⟩ | rfl)
    · rw [node_pathMeasure_Ioc hmono hrc 0 ((n : ℕ) : ℝ≥0), hx0, sub_zero]
      exact ENNReal.ofReal_lt_top.ne
    · rw [node_pathMeasure_zero hmono hrc]
      exact ENNReal.zero_ne_top
  have heqS : ∀ s ∈ S, pathMeasure x s = ξ ω s := by
    rintro s (⟨t, rfl⟩ | rfl)
    · rw [node_pathMeasure_Ioc hmono hrc 0 t, hx0, sub_zero]
      change ENNReal.ofReal (massProcess ξ t ω) = ξ ω (Set.Ioc 0 t)
      rw [show massProcess ξ t ω = (ξ ω (Set.Ioc 0 t)).toReal from rfl]
      exact ENNReal.ofReal_toReal (node_mass_Ioc_lt_top hξ ω t).ne
    · rw [node_pathMeasure_zero hmono hrc]
      exact (hξ.measure_zero ω).symm
  exact Measure.ext_of_generateFrom_of_cover_subset hgen hpi hsubT hcountT hcoverT hfinT heqS

/-- [kallenberg2021], before Theorem 10.17: increasing processes and adapted random measures on
`(0, ∞)` are identified by `X_t = ξ (0, t]`. The measure of a process is its Lebesgue–Stieltjes
measure. -/
theorem isTimeRandomMeasure_pathMeasure_and_massProcess :
    (∀ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A →
      IsTimeRandomMeasure (fun ω ↦ pathMeasure fun t ↦ A t ω) ∧
        massProcess (fun ω ↦ pathMeasure fun t ↦ A t ω) = A) ∧
      ∀ ξ : Ω → Measure ℝ≥0, IsTimeRandomMeasure ξ → Adapted 𝓕 (massProcess ξ) →
        IsIncreasingProcess 𝓕 (massProcess ξ) ∧ ∀ ω, pathMeasure (fun t ↦ massProcess ξ t ω) = ξ ω := by
  constructor
  · intro A hA
    exact node_isTimeRandomMeasure_pathMeasure hA
  · intro ξ hξ hAdap
    exact ⟨node_massProcess_isIncreasingProcess hξ hAdap, fun ω => node_pathMeasure_massProcess_eq hξ ω⟩

end PathMeasureChecks

end Kallenberg.Internal.Compensator
