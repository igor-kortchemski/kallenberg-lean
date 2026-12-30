/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.PredictableTimeCriteria
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.DefinitionChecks
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.AccessibleTimes
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.19)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.JumpDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The strict past of an optional time is contained in its σ-field. -/
private lemma node_strictPast_le_ambientSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.strictPast τ ≤ hτ.ambientSpace :=
  (Kallenberg.Internal.Compensator.measurableSet_strictPast_inter_lt hτ hτ).2

/-- Evaluate `stoppedValueWithTop` at a finite time. -/
private lemma node_stoppedValueWithTop_apply_coe {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0} (h : τ ω = (t : WithTop ℝ≥0)) :
    stoppedValueWithTop X ξ τ ω = X t ω := by
  change ((τ ω).map fun s => X s ω).untopD (ξ ω) = X t ω
  rw [h]
  rfl

/-- Evaluate `stoppedValueWithTop` at `⊤`. -/
private lemma node_stoppedValueWithTop_apply_top {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω = ⊤) :
    stoppedValueWithTop X ξ τ ω = ξ ω := by
  change ((τ ω).map fun s => X s ω).untopD (ξ ω) = ξ ω
  rw [h]
  rfl

/-- The event `{τ < ⊤}` belongs to the σ-field of an optional time. -/
private lemma node_ambientSpace_measurableSet_lt_top {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
  refine ⟨?_, fun t => ?_⟩
  · have hset : {ω | τ ω < ⊤} =
        ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        cases hτm : τ ω with
        | top => simp [hτm] at h
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_ge r
          refine ⟨n, ?_⟩
          exact WithTop.coe_le_coe.mpr hn
      · rintro ⟨n, hn⟩
        exact hn.trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
    rw [hset]
    exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hτ n)
  · have hset : {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_lt (WithTop.coe_lt_top t), h⟩⟩
    rw [hset]
    exact hτ t

/-- The event `{τ = ⊤}` belongs to the strict past of any random time. -/
private lemma node_strictPast_measurableSet_top (𝓕 : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) :
    MeasurableSet[𝓕.strictPast τ] {ω | τ ω = ⊤} := by
  have hgen : MeasurableSpace.generateFrom
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧
        B = A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}} ≤ 𝓕.strictPast τ := by
    rw [Filtration.strictPast]
    exact le_sup_right
  have hlt : ∀ n : ℕ, MeasurableSet[𝓕.strictPast τ] {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
    intro n
    exact hgen _ (MeasurableSpace.measurableSet_generateFrom
      ⟨(n : ℝ≥0), Set.univ, MeasurableSet.univ, by simp⟩)
  have hset : {ω | τ ω = ⊤} = ⋂ n : ℕ, {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n
      rw [h]
      exact WithTop.coe_lt_top (n : ℝ≥0)
    · intro h
      by_contra hne
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨n, hn⟩ := exists_nat_ge r
      have hlt := h n
      rw [← hr] at hlt
      exact (not_lt_of_ge (WithTop.coe_le_coe.mpr hn)) hlt
  rw [hset]
  exact MeasurableSet.iInter hlt

omit [IsProbabilityMeasure P] in
/-- The strict past and the σ-field at an optional time have the same trace on `{τ = ⊤}`, provided
every event belongs to `⨆ t, 𝓕 t`. -/
theorem measurableSet_strictPast_inter_top_iff (hm : ⨆ t, 𝓕 t = m) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (A : Set Ω) :
    MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ ω = ⊤}) ↔
      MeasurableSet[hτ.ambientSpace] (A ∩ {ω | τ ω = ⊤}) := by
  constructor
  · intro hA
    exact node_strictPast_le_ambientSpace hτ _ hA
  · intro hA
    have htop : MeasurableSet[𝓕.strictPast τ] {ω | τ ω = ⊤} :=
      node_strictPast_measurableSet_top 𝓕 τ
    -- the trace of any `m`-event on `{τ = ⊤}` lies in the strict past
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
          exact htop.diff hB
        measurableSet_iUnion := by
          intro f hf
          have hset : (⋃ n, f n) ∩ {ω | τ ω = ⊤} =
              ⋃ n, (f n ∩ {ω | τ ω = ⊤}) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_iUnion]
            tauto
          rw [hset]
          exact MeasurableSet.iUnion fun n => hf n }
    have hm_le : m ≤ 𝒦 := by
      rw [← hm]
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
      exact hgen.inter htop
    have hB : MeasurableSet[m] (A ∩ {ω | τ ω = ⊤}) := hA.1
    have hB' : MeasurableSet[𝓕.strictPast τ] ((A ∩ {ω | τ ω = ⊤}) ∩ {ω | τ ω = ⊤}) :=
      hm_le _ hB
    have hset : (A ∩ {ω | τ ω = ⊤}) ∩ {ω | τ ω = ⊤} = A ∩ {ω | τ ω = ⊤} := by
      ext ω
      simp only [Set.mem_inter_iff]
      tauto
    rwa [hset] at hB'

/-- Optional times that are pointwise ordered have ordered σ-fields. -/
private lemma node_ambientSpace_mono {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (h : ∀ ω, σ ω ≤ τ ω) :
    hσ.ambientSpace ≤ hτ.ambientSpace := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  have hset : A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      (A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hτt⟩
      exact ⟨⟨hA, (h ω).trans hτt⟩, hτt⟩
    · rintro ⟨⟨hA, _⟩, hτt⟩
      exact ⟨hA, hτt⟩
  rw [hset]
  exact (hA.2 t).inter (hτ t)

/-- Optional sampling for a martingale with right-continuous paths, at a bounded optional time and
an arbitrary optional time. -/
private lemma node_stoppedValue_condExp_eq [𝓕.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    {ρ σ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (hσ : IsStoppingTime 𝓕 σ)
    (hbdd : IsAEBoundedTime P σ) :
    Integrable (stoppedValue M σ) P ∧
      stoppedValue M (fun ω => min (ρ ω) (σ ω)) =ᵐ[P]
        P[stoppedValue M σ | hρ.ambientSpace] := by
  have hrc_neg : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-M) t ω :=
    hrc.mono fun ω hω => hω.continuous_comp continuous_neg
  have hstopped_neg (τ : Ω → WithTop ℝ≥0) :
      stoppedValue (-M) τ = - stoppedValue M τ := by
    funext ω
    simp [stoppedValue]
  have h1 := Kallenberg.submartingale_stoppedValue_min_le_condExp hM.submartingale hrc hρ hσ hbdd
  have h2 := Kallenberg.submartingale_stoppedValue_min_le_condExp hM.neg.submartingale
    hrc_neg hρ hσ hbdd
  have h2' : - stoppedValue M (fun ω => min (ρ ω) (σ ω)) ≤ᵐ[P]
      P[- stoppedValue M σ | hρ.ambientSpace] := by
    have h := h2.2
    rw [hstopped_neg, hstopped_neg] at h
    exact h
  have h2'' : P[stoppedValue M σ | hρ.ambientSpace] ≤ᵐ[P]
      stoppedValue M (fun ω => min (ρ ω) (σ ω)) := by
    have hnegcond : P[-stoppedValue M σ | hρ.ambientSpace] =ᵐ[P]
        -(P[stoppedValue M σ | hρ.ambientSpace]) := condExp_neg _ _
    filter_upwards [h2', hnegcond] with ω hle hce
    rw [hce] at hle
    simpa using neg_le_neg hle
  refine ⟨h1.1, ?_⟩
  filter_upwards [h1.2, h2''] with ω h1ω h2ω
  exact le_antisymm h1ω h2ω

/-- Value at a non-infinite time in terms of `WithTop.untopD`. -/
private lemma node_stoppedValue_eq_untopD {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω ≠ ⊤) :
    stoppedValue X τ ω = X (WithTop.untopD 0 (τ ω)) ω := by
  unfold stoppedValue
  cases hx : τ ω with
  | top => exact absurd hx h
  | coe a => rfl

/-- Zero is below any finite time in `WithTop ℝ≥0`. -/
private lemma node_zero_le_coe_time (t : ℝ≥0) : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
  WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ t)

/-- A sequence increasing strictly to `t` recovers the left limit of a càdlàg path. -/
private lemma node_tendsto_leftLim_of_tendsto_lt {x : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : IsCadlag x) {s : ℕ → ℝ≥0} (hst : Tendsto s atTop (𝓝 t))
    (hlt : ∀ k, s k < t) :
    Tendsto (fun k => x (s k)) atTop (𝓝 (Function.leftLim x t)) := by
  have hmem : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hst, Filter.Eventually.of_forall hlt⟩
  exact (hx.tendsto_nhdsLT_leftLim t).comp hmem

/-- Quasi-left-continuity of the filtration implies the vanishing of the jumps of a right-continuous
martingale at bounded predictable times. -/
private lemma node_qlc_at_bounded_time [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hQLC : 𝓕.IsQuasiLeftContinuous P)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτpred : IsPredictableTime 𝓕 P τ) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) →
        pathJump (fun s ↦ M s ω) t = 0 := by
  classical
  set σ : Ω → WithTop ℝ≥0 := fun ω => min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with hσdef
  have hσpred : IsPredictableTime 𝓕 P σ :=
    (Kallenberg.Internal.Compensator.isPredictableTime_min h𝓕 hτpred
      (Kallenberg.Internal.Compensator.isPredictableTime_const 𝓕 P ((N : ℝ≥0) : WithTop ℝ≥0))).1
  have hσstop : IsStoppingTime 𝓕 σ :=
    Kallenberg.Internal.Compensator.isStoppingTime_of_isPredictableTime h𝓕 hσpred
  have hσbdd : IsAEBoundedTime P σ :=
    ⟨(N : ℝ≥0), Filter.Eventually.of_forall fun ω => min_le_right _ _⟩
  have hσfin : ∀ ω, σ ω < ⊤ := fun ω =>
    (min_le_right _ _).trans_lt (WithTop.coe_lt_top (N : ℝ≥0))
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hcad.mono fun ω hω => hω.isRightContinuous
  obtain ⟨ρ, hρ⟩ := hσpred
  have hσpred' : IsPredictableTime 𝓕 P σ := ⟨ρ, hρ⟩
  set η : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (ρ k ω) (σ ω) with hηdef
  have hηstop : ∀ k, IsStoppingTime 𝓕 (η k) := fun k =>
    (hρ.isStoppingTime k).min hσstop
  have hη_le : ∀ k ω, η k ω ≤ σ ω := fun k ω => min_le_right _ _
  have hη_ann : IsAnnouncedBy 𝓕 P σ η := by
    refine ⟨hηstop, ?_, ?_, ?_⟩
    · filter_upwards [hρ.mono] with ω hmono a b hab
      exact min_le_min (hmono hab) le_rfl
    · filter_upwards [hρ.tendsto] with ω htend
      have h := htend.min (tendsto_const_nhds (x := σ ω))
      simpa using h
    · filter_upwards [hρ.lt] with ω hlt hpos k
      exact (min_le_left _ _).trans_lt (hlt hpos k)
  have hsup_η : ⨆ k, (hηstop k).ambientSpace = 𝓕.strictPast σ :=
    Kallenberg.Internal.Compensator.iSup_ambientSpace_eq_strictPast h𝓕 hη_ann
  -- Modify `η` on a null set so that it is pointwise monotone.
  let Bad : Set Ω := {ω | ¬ Monotone fun k => η k ω}
  have hBad0 : P Bad = 0 := ae_iff.mp hη_ann.mono
  have hBadmeas : MeasurableSet[𝓕 0] Bad := h𝓕.measurableSet_of_null 0 Bad hBad0
  let G : Set Ω := Badᶜ
  have hGmeas : MeasurableSet[𝓕 0] G := hBadmeas.compl
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    refine ae_iff.mpr ?_
    simpa [G, Bad] using hBad0
  let η' : ℕ → Ω → WithTop ℝ≥0 := fun k ω => if ω ∈ G then η k ω else 0
  have hη'_eq_ae : ∀ k, η' k =ᵐ[P] η k := fun k => by
    filter_upwards [hG_ae] with ω hω
    simp [η', hω]
  have hη'_mono : ∀ ω, Monotone fun k => η' k ω := by
    intro ω a b hab
    by_cases hω : ω ∈ G
    · have hmono : Monotone fun k => η k ω := by
        simpa [G, Bad] using hω
      simpa [η', hω] using hmono hab
    · simp [η', hω]
  have hη'_le : ∀ k ω, η' k ω ≤ σ ω := by
    intro k ω
    by_cases hω : ω ∈ G
    · simpa [η', hω] using hη_le k ω
    · simp only [η']
      rw [ite_eq_right hω]
      cases hσ : σ ω with
      | top => simp
      | coe r => exact WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ r)
  have hη'stop : ∀ k, IsStoppingTime 𝓕 (η' k) := by
    intro k t
    have hset : {ω | η' k ω ≤ (t : WithTop ℝ≥0)} =
        ({ω | η k ω ≤ (t : WithTop ℝ≥0)} ∩ G) ∪ Gᶜ := by
      ext ω
      by_cases hω : ω ∈ G
      · simp [η', hω]
      · simp only [Set.mem_ofPred_eq, η']
        rw [ite_eq_right hω]
        constructor
        · intro _
          exact Or.inr hω
        · intro _
          exact node_zero_le_coe_time t
    have hGt : MeasurableSet[𝓕 t] G := 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) G hGmeas
    rw [hset]
    exact ((hηstop k t).inter hGt).union hGt.compl
  have hamb_eq (k : ℕ) : (hη'stop k).ambientSpace = (hηstop k).ambientSpace := by
    refine le_antisymm ?_ ?_
    · intro A hA
      refine ⟨hA.1, fun t => ?_⟩
      have hA' := hA.2 t
      have hset : A ∩ {ω | η k ω ≤ (t : WithTop ℝ≥0)} =
          (A ∩ {ω | η' k ω ≤ (t : WithTop ℝ≥0)} ∩ G) ∪
            (A ∩ {ω | η k ω ≤ (t : WithTop ℝ≥0)} ∩ Gᶜ) := by
        ext ω
        by_cases hω : ω ∈ G
        · simp [η', hω]
        · simp [η', hω]
      rw [hset]
      have hGt : MeasurableSet[𝓕 t] G := 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) G hGmeas
      have hnull : P (A ∩ {ω | η k ω ≤ (t : WithTop ℝ≥0)} ∩ Gᶜ) = 0 := by
        refine measure_mono_null ?_ hBad0
        intro ω hω
        simpa [G] using hω.2
      exact (hA'.inter hGt).union (h𝓕.measurableSet_of_null t _ hnull)
    · intro A hA
      refine ⟨hA.1, fun t => ?_⟩
      have hA' := hA.2 t
      have hset : A ∩ {ω | η' k ω ≤ (t : WithTop ℝ≥0)} =
          (A ∩ {ω | η k ω ≤ (t : WithTop ℝ≥0)} ∩ G) ∪
            (A ∩ {ω | η' k ω ≤ (t : WithTop ℝ≥0)} ∩ Gᶜ) := by
        ext ω
        by_cases hω : ω ∈ G
        · simp [η', hω]
        · simp [η', hω]
      rw [hset]
      have hGt : MeasurableSet[𝓕 t] G := 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) G hGmeas
      have hnull : P (A ∩ {ω | η' k ω ≤ (t : WithTop ℝ≥0)} ∩ Gᶜ) = 0 := by
        refine measure_mono_null ?_ hBad0
        intro ω hω
        simpa [G] using hω.2
      exact (hA'.inter hGt).union (h𝓕.measurableSet_of_null t _ hnull)
  let 𝓖 : Filtration ℕ m :=
    { seq := fun k => (hη'stop k).ambientSpace
      mono' := fun i j hij A hA =>
        node_ambientSpace_mono (hη'stop i) (hη'stop j) (fun ω => hη'_mono ω hij) A hA
      le' := fun k A hA => hA.1 }
  have hGsup : ⨆ k, 𝓖 k = 𝓕.strictPast σ := by
    change ⨆ k, (hη'stop k).ambientSpace = 𝓕.strictPast σ
    have hfun : (fun k => (hη'stop k).ambientSpace) = fun k => (hηstop k).ambientSpace :=
      funext hamb_eq
    rw [hfun]
    exact hsup_η
  have hcond_k (k : ℕ) :
      stoppedValue M (η' k) =ᵐ[P] P[stoppedValue M σ | 𝓖 k] := by
    have h := (node_stoppedValue_condExp_eq (P := P) (𝓕 := 𝓕) hM hrc
      (hηstop k) hσstop hσbdd).2
    have hmin : (fun ω => min (η k ω) (σ ω)) = η k := by
      funext ω
      exact min_eq_left (hη_le k ω)
    rw [hmin] at h
    rw [← hamb_eq k] at h
    have hstop_ae : stoppedValue M (η' k) =ᵐ[P] stoppedValue M (η k) := by
      filter_upwards [hη'_eq_ae k] with ω hω
      simp [stoppedValue, hω]
    exact hstop_ae.trans h
  have hσint : Integrable (stoppedValue M σ) P :=
    (node_stoppedValue_condExp_eq (P := P) (𝓕 := 𝓕) hM hrc hσstop hσstop hσbdd).1
  have hσmeas_eq : P[stoppedValue M σ | 𝓕.strictPast σ] =ᵐ[P] stoppedValue M σ := by
    have hsp_eq_amb : 𝓕.strictPast σ = hσstop.ambientSpace := by
      refine le_antisymm (node_strictPast_le_ambientSpace hσstop) ?_
      intro A hA
      have h := hQLC σ hσpred' hσstop A hA
      have hset : A ∩ {ω | σ ω < ⊤} = A := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, hσfin ω⟩⟩
      rwa [hset] at h
    have hself := (node_stoppedValue_condExp_eq (P := P) (𝓕 := 𝓕) hM hrc
      hσstop hσstop hσbdd).2
    have hmin_self : (fun ω => min (σ ω) (σ ω)) = σ := by
      funext ω
      exact min_self _
    rw [hmin_self] at hself
    rw [hsp_eq_amb]
    exact hself.symm
  have hconv := (Kallenberg.tendsto_condExp_atTop 𝓖 hσint).1
  have hconv' : ∀ᵐ ω ∂P, Tendsto (fun k => (P[stoppedValue M σ | 𝓖 k]) ω) atTop
      (𝓝 (stoppedValue M σ ω)) := by
    filter_upwards [hconv, hσmeas_eq] with ω h1 h2
    rw [hGsup] at h1
    rw [h2] at h1
    exact h1
  have hall_cond : ∀ᵐ ω ∂P, ∀ k, (P[stoppedValue M σ | 𝓖 k]) ω = stoppedValue M (η' k) ω := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [hcond_k k] with ω hω
    exact hω.symm
  have hcad_lim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → σ ω = (t : WithTop ℝ≥0) →
      Tendsto (fun k => stoppedValue M (η' k) ω) atTop
        (𝓝 (Function.leftLim (fun s => M s ω) t)) := by
    filter_upwards [hcad, hρ.tendsto, hρ.lt, hG_ae] with ω hcadω htend hlt hGω
    intro t htpos hst
    have hη'eq : ∀ k, η' k ω = min (ρ k ω) (σ ω) := fun k => by
      simp [η', hGω, η]
    have hη'tend : Tendsto (fun k => η' k ω) atTop (𝓝 (σ ω)) := by
      have h := htend.min (tendsto_const_nhds (x := σ ω))
      simpa [hη'eq, min_self] using h
    have hstend : Tendsto (fun k => (η' k ω).untopD 0) atTop (𝓝 t) := by
      have hη'tend' : Tendsto (fun k => η' k ω) atTop (𝓝 (t : WithTop ℝ≥0)) := by
        rwa [← hst]
      have h := (WithTop.tendsto_untopD (0 : ℝ≥0) (a := (t : WithTop ℝ≥0))
        (WithTop.coe_ne_top (a := t))).comp hη'tend'
      have hlim : (WithTop.untopD (0 : ℝ≥0) (t : WithTop ℝ≥0)) = t :=
        WithTop.untopD_coe (0 : ℝ≥0) t
      rw [hlim] at h
      simpa [Function.comp_def] using h
    have hslt : ∀ k, (η' k ω).untopD 0 < t := by
      intro k
      have hne : η' k ω ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t))
          (by rw [← hst]; exact hη'_le k ω)
      rw [WithTop.untopD_lt_iff hne]
      rw [← hst]
      have hpos : (0 : WithTop ℝ≥0) < σ ω := by
        rw [hst]
        exact WithTop.coe_lt_coe.mpr htpos
      rw [hη'eq k]
      exact (min_le_left _ _).trans_lt (hlt hpos k)
    have hMlim := node_tendsto_leftLim_of_tendsto_lt hcadω hstend hslt
    have hsv_eq : ∀ k, stoppedValue M (η' k) ω = M ((η' k ω).untopD 0) ω := by
      intro k
      have hne : η' k ω ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t))
          (by rw [← hst]; exact hη'_le k ω)
      exact node_stoppedValue_eq_untopD hne
    simpa [hsv_eq] using hMlim
  filter_upwards [hconv', hall_cond, hcad_lim] with ω hconvω hallω hlimω
  intro t hst
  by_cases ht0 : t = 0
  · subst t
    exact Kallenberg.Internal.Compensator.pathJump_zero _
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hstσ : σ ω = (t : WithTop ℝ≥0) := hst
    have h1 : Tendsto (fun k => stoppedValue M (η' k) ω) atTop
        (𝓝 (stoppedValue M σ ω)) := by
      have hfun : (fun k => (P[stoppedValue M σ | 𝓖 k]) ω) =
          fun k => stoppedValue M (η' k) ω := funext hallω
      rwa [hfun] at hconvω
    have h2 : Tendsto (fun k => stoppedValue M (η' k) ω) atTop
        (𝓝 (Function.leftLim (fun s => M s ω) t)) := hlimω t htpos hstσ
    have huniq : stoppedValue M σ ω = Function.leftLim (fun s => M s ω) t :=
      tendsto_nhds_unique h1 h2
    have hσeq : stoppedValue M σ ω = M t ω := by
      have hne : σ ω ≠ ⊤ := by
        rw [hstσ]
        exact WithTop.coe_ne_top
      rw [node_stoppedValue_eq_untopD hne, hstσ, WithTop.untopD_coe]
    have hleft : Function.leftLim (fun s => M s ω) t = M t ω := by
      rw [← huniq, hσeq]
    simp [pathJump, hleft]

/-- If `τ` is predictable and `B ∈ 𝓕_τ`, then `B ∩ {τ < ⊤}` belongs to `𝓕_{τ-}`. -/
private lemma node_QLC_of_accessible_predictable (h𝓕 : 𝓕.IsCompleteFor P)
    (hA : ∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ) :
    𝓕.IsQuasiLeftContinuous P := by
  intro τ hτpred hτ B hB
  set C : Set Ω := B ∩ {ω | τ ω < ⊤} with hCdef
  have hC : MeasurableSet[hτ.ambientSpace] C := by
    refine ⟨?_, fun t => ?_⟩
    · exact hB.1.inter (node_ambientSpace_measurableSet_lt_top hτ).1
    · have hset : (B ∩ {ω | τ ω < ⊤}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
          B ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · intro h
          exact ⟨⟨h.1, h.2.trans_lt (WithTop.coe_lt_top t)⟩, h.2⟩
      rw [hset]
      exact hB.2 t
  have hτC : IsStoppingTime 𝓕 (restrictTime τ C) :=
    Kallenberg.Internal.Compensator.isStoppingTime_restrictTime hτ hC
  have haccτ : IsAccessibleTime 𝓕 P τ :=
    Kallenberg.Internal.Compensator.isAccessibleTime_of_isPredictableTime h𝓕 hτpred
  have haccC : IsAccessibleTime 𝓕 P (restrictTime τ C) := by
    refine ⟨hτC, fun σ hσtot => ?_⟩
    refine measure_mono_null ?_ (haccτ.measure_eq_zero σ hσtot)
    intro ω hω
    rcases hω with ⟨heq, hfin⟩
    have hmem : ω ∈ C := by
      by_contra hnot
      simp [restrictTime, hnot] at heq hfin
    have hτCeq : restrictTime τ C ω = τ ω := by simp [restrictTime, hmem]
    have hτfin : τ ω < ⊤ := by rwa [hτCeq] at hfin
    exact ⟨heq.trans hτCeq, hτfin⟩
  have hpredC : IsPredictableTime 𝓕 P (restrictTime τ C) := hA _ haccC
  have hX : IsStronglyPredictable 𝓕 (timeProcess (restrictTime τ C)) := by
    have h := Kallenberg.Internal.Compensator.isStronglyPredictable_indicator h𝓕 hpredC
      (α := fun _ : Ω => (1 : ℝ)) stronglyMeasurable_const
    convert h using 1
    ext t ω
    simp [timeProcess]
  have hXmeas : Measurable[𝓕.predictable] (Function.uncurry (timeProcess (restrictTime τ C))) :=
    (show StronglyMeasurable[𝓕.predictable]
      (Function.uncurry (timeProcess (restrictTime τ C))) from hX).measurable
  have hsv := Kallenberg.Internal.Compensator.measurable_strictPast_stoppedValueWithTop hXmeas hτ (0 : ℝ)
  have hCeq : C = {ω | stoppedValueWithTop (timeProcess (restrictTime τ C))
      (fun _ : Ω => (0 : ℝ)) τ ω = 1} := by
    ext ω
    change ω ∈ C ↔ stoppedValueWithTop (timeProcess (restrictTime τ C))
      (fun _ : Ω => (0 : ℝ)) τ ω = 1
    by_cases hω : ω ∈ C
    · have hlt : τ ω < ⊤ := hω.2
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
      have hτω : τ ω = (t : WithTop ℝ≥0) := ht.symm
      have hrt : restrictTime τ C ω = τ ω := by simp [restrictTime, hω]
      rw [node_stoppedValueWithTop_apply_coe (X := timeProcess (restrictTime τ C))
        (ξ := fun _ : Ω => (0 : ℝ)) hτω]
      have hle : restrictTime τ C ω ≤ (t : WithTop ℝ≥0) := by rw [hrt, hτω]
      have hmem : ω ∈ {ω : Ω | restrictTime τ C ω ≤ (t : WithTop ℝ≥0)} := hle
      rw [timeProcess, Set.indicator_of_mem hmem]
      simp [hω]
    · have hsvzero : stoppedValueWithTop (timeProcess (restrictTime τ C))
          (fun _ : Ω => (0 : ℝ)) τ ω = 0 := by
        cases hτω : τ ω with
        | top =>
          rw [node_stoppedValueWithTop_apply_top (X := timeProcess (restrictTime τ C))
            (ξ := fun _ : Ω => (0 : ℝ)) hτω]
        | coe t =>
          have hrtTop : restrictTime τ C ω = ⊤ := by simp [restrictTime, hω]
          rw [node_stoppedValueWithTop_apply_coe (X := timeProcess (restrictTime τ C))
            (ξ := fun _ : Ω => (0 : ℝ)) hτω]
          have hnot : ω ∉ {ω : Ω | restrictTime τ C ω ≤ (t : WithTop ℝ≥0)} := by
            intro hmem
            exact not_le.mpr (WithTop.coe_lt_top t) (by simpa [hrtTop] using hmem)
          rw [timeProcess, Set.indicator_of_notMem hnot]
      rw [hsvzero]
      simp [hω]
  have hmeasC : MeasurableSet[𝓕.strictPast τ] C := by
    rw [hCeq]
    simpa [Set.preimage] using hsv (measurableSet_singleton (1 : ℝ))
  simpa [hCdef] using hmeasC

/-- Quasi-left-continuity of the filtration implies that every martingale with càdlàg paths is
quasi-left-continuous. -/
private lemma node_qlc_process_of_qlc_filtration [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hQLC : 𝓕.IsQuasiLeftContinuous P)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) :
    IsQuasiLeftContinuous 𝓕 P M := by
  intro τ hτpred
  have hall : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ t : ℝ≥0,
      min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) →
        pathJump (fun s ↦ M s ω) t = 0 :=
    ae_all_iff.mpr fun N => node_qlc_at_bounded_time h𝓕 hQLC hM hcad hτpred N
  filter_upwards [hall] with ω hω
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact Kallenberg.Internal.Compensator.pathJump_zero _
  · obtain ⟨N, hNt⟩ : ∃ N : ℕ, t < (N : ℝ≥0) := exists_nat_gt t
    have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
      rw [ht]
      exact min_eq_left (WithTop.coe_le_coe.mpr hNt.le)
    exact hω N t hmin

/-- Under 10.14, if every bounded martingale with càdlàg paths has vanishing jumps at an accessible
time, then that time is predictable. -/
private lemma node_accessible_predictable_of_qlc_process
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    (hC : ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
      IsQuasiLeftContinuous 𝓕 P M) :
    ∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ := by
  intro τ hτacc
  have hτstop : IsStoppingTime 𝓕 τ := hτacc.isStoppingTime
  suffices hR : ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
      ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0 by
    have hiff := (h1014 τ hτstop)
      (∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0)
      (by simp [List.mem_cons]) (IsPredictableTime 𝓕 P τ) (by simp [List.mem_cons])
    exact hiff.mp hR
  intro M hM
  set A : Set Ω := {ω | τ ω < ⊤} with hAdef
  have hAmeas : MeasurableSet[hτstop.ambientSpace] A :=
    node_ambientSpace_measurableSet_lt_top hτstop
  have hresA : restrictTime τ A = τ := by
    funext ω
    by_cases h : τ ω < ⊤
    · simp [restrictTime, hAdef, h]
    · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp h)
      simp [restrictTime, hAdef, htop]
  have hresAc : restrictTime τ Aᶜ = fun _ : Ω => (⊤ : WithTop ℝ≥0) := by
    funext ω
    by_cases h : ω ∈ Aᶜ
    · have hlt : ¬ τ ω < ⊤ := by simpa [hAdef] using h
      have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp hlt)
      simp [restrictTime, h, htop]
    · simp [restrictTime, h]
  have htop_inacc : IsTotallyInaccessibleTime 𝓕 P (fun _ : Ω => (⊤ : WithTop ℝ≥0)) := by
    refine ⟨?_, ?_⟩
    · intro t
      have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_le.mpr (WithTop.coe_lt_top t)
      rw [hset]
      exact @MeasurableSet.empty Ω (𝓕 t)
    · intro σ _
      have hset : {ω : Ω | σ ω = ⊤ ∧ (⊤ : WithTop ℝ≥0) < ⊤} = ∅ := by
        ext ω
        simp
      rw [hset]
      exact measure_empty
  have hA1 : IsAccessibleTime 𝓕 P (restrictTime τ A) := by
    rw [hresA]
    exact hτacc
  have hA2 : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Aᶜ) := by
    rw [hresAc]
    exact htop_inacc
  obtain ⟨σ, hσpred, hcover⟩ :=
    Kallenberg.Internal.Compensator.exists_isPredictableTime_timeGraph_subset h𝓕 hτstop hAmeas
      (Set.Subset.refl _) hA1 hA2
  have hJ : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0,
      σ n ω = (t : WithTop ℝ≥0) → pathJump (fun s ↦ M s ω) t = 0 :=
    ae_all_iff.mpr fun n => hC M hM.martingale hM.isCadlag (σ n) (hσpred n)
  have hzero_ae : ∀ᵐ ω ∂P,
      stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω = 0 := by
    filter_upwards [hcover, hJ] with ω hcov hjc
    by_cases hfin : τ ω < ⊤
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
      rw [node_stoppedValueWithTop_apply_coe
        (X := fun t ω ↦ pathJump (fun s ↦ M s ω) t) (ξ := fun _ : Ω => (0 : ℝ)) ht.symm]
      have hmem : (t, ω) ∈ timeGraph (restrictTime τ A) := by
        show restrictTime τ A ω = (t : WithTop ℝ≥0)
        rw [hresA]
        exact ht.symm
      have hcov' := hcov t hmem
      rw [Set.mem_iUnion] at hcov'
      obtain ⟨n, hn⟩ := hcov'
      exact hjc n t (by simpa [timeGraph] using hn)
    · have htop : τ ω = ⊤ := top_le_iff.mp (not_lt.mp hfin)
      rw [node_stoppedValueWithTop_apply_top
        (X := fun t ω ↦ pathJump (fun s ↦ M s ω) t) (ξ := fun _ : Ω => (0 : ℝ)) htop]
  rw [integral_congr_ae hzero_ae]
  simp

/-- [kallenberg2021], Proposition 10.19: equivalence of (i), (ii), (iii), using 10.14 as a
hypothesis. -/
theorem isQuasiLeftContinuous_filtration_tfae_of_times [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE) :
    [∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ,
      𝓕.IsQuasiLeftContinuous P,
      ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
        IsQuasiLeftContinuous 𝓕 P M].TFAE := by
  have hAB : (∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ) →
      𝓕.IsQuasiLeftContinuous P :=
    node_QLC_of_accessible_predictable h𝓕
  have hBC : 𝓕.IsQuasiLeftContinuous P →
      ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
        IsQuasiLeftContinuous 𝓕 P M :=
    fun hB M hM hcad => node_qlc_process_of_qlc_filtration h𝓕 hB hM hcad
  have hCA : (∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P →
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsQuasiLeftContinuous 𝓕 P M) →
      ∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ :=
    node_accessible_predictable_of_qlc_process h𝓕 h1014
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨hAB, fun hq => hCA (hBC hq)⟩
  · exact ⟨fun hp => hBC (hAB hp), hCA⟩
  · exact ⟨fun hq => hCA (hBC hq), hAB⟩
  · exact Iff.rfl
  · exact ⟨hBC, fun hr => hAB (hCA hr)⟩
  · exact ⟨hCA, fun hp => hBC (hAB hp)⟩
  · exact ⟨fun hr => hAB (hCA hr), hBC⟩
  · exact Iff.rfl

omit [IsProbabilityMeasure P] in
/-- If every event belongs to `⨆ t, 𝓕 t`, quasi-left-continuity of the filtration is equality of the
strict past and the σ-field at every predictable time. -/
theorem isQuasiLeftContinuous_filtration_iff_eq (hm : ⨆ t, 𝓕 t = m) :
    𝓕.IsQuasiLeftContinuous P ↔
      ∀ τ, IsPredictableTime 𝓕 P τ → ∀ hτ : IsStoppingTime 𝓕 τ, 𝓕.strictPast τ = hτ.ambientSpace := by
  rw [forall_strictPast_eq_iff, and_iff_left hm]

end Helpers

section Final

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 10.19: equivalent descriptions of quasi-left-continuous
filtrations. -/
theorem isQuasiLeftContinuous_filtration_tfae (h𝓕 : 𝓕.IsCompleteFor P) :
    [∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ,
      𝓕.IsQuasiLeftContinuous P,
      ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
        IsQuasiLeftContinuous 𝓕 P M].TFAE :=
  isQuasiLeftContinuous_filtration_tfae_of_times h𝓕 fun _ ↦ isPredictableTime_tfae h𝓕

end Final

end Kallenberg.Internal.Compensator
