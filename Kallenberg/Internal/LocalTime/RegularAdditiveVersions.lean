/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.Feller.OptionalProjection

/-! # Auxiliary results: Regular versions and measurability of the measure of a path

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

private def denseSetNNReal : Set ℝ≥0 :=
  Set.range (TopologicalSpace.denseSeq ℝ≥0) ∪ {0}

private lemma countable_denseSetNNReal : denseSetNNReal.Countable :=
  (Set.countable_range _).union (Set.countable_singleton 0)

private lemma dense_denseSetNNReal : Dense denseSetNNReal := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro x
  exact closure_mono Set.subset_union_left (TopologicalSpace.denseRange_denseSeq ℝ≥0 x)

private lemma zero_mem_denseSetNNReal : (0 : ℝ≥0) ∈ denseSetNNReal :=
  Or.inr rfl

private def regularMonoSet {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ q₁ ∈ denseSetNNReal, ∀ q₂ ∈ denseSetNNReal, q₁ ≤ q₂ → A q₁ ω ≤ A q₂ ω}

private def regularBoundSet {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ n : ℕ, ∃ M : ℕ, ∀ q ∈ denseSetNNReal, q ≤ (n : ℝ≥0) → |A q ω| ≤ (M : ℝ)}

private def regularUContSet {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ n : ℕ, ∀ k : ℕ, ∃ m : ℕ,
    ∀ q₁ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
      ∀ q₂ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
        |(q₁ : ℝ) - (q₂ : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1) →
          |A q₁ ω - A q₂ ω| < (1 : ℝ) / ((k : ℝ) + 1)}

private def regularEvent {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | A 0 ω = 0} ∩ (regularMonoSet A ∩ (regularBoundSet A ∩ regularUContSet A))

private lemma regularEvent_zero {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ω ∈ regularEvent A) :
    A 0 ω = 0 :=
  h.1

private lemma regularEvent_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ω ∈ regularEvent A) :
    ∀ q₁ ∈ denseSetNNReal, ∀ q₂ ∈ denseSetNNReal, q₁ ≤ q₂ → A q₁ ω ≤ A q₂ ω :=
  h.2.1

private lemma regularEvent_bound {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ω ∈ regularEvent A) :
    ∀ n : ℕ, ∃ M : ℕ, ∀ q ∈ denseSetNNReal, q ≤ (n : ℝ≥0) → |A q ω| ≤ (M : ℝ) :=
  h.2.2.1

private lemma regularEvent_ucont {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ω ∈ regularEvent A) :
    ∀ n : ℕ, ∀ k : ℕ, ∃ m : ℕ,
      ∀ q₁ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
        ∀ q₂ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
          |(q₁ : ℝ) - (q₂ : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1) →
            |A q₁ ω - A q₂ ω| < (1 : ℝ) / ((k : ℝ) + 1) :=
  h.2.2.2

private lemma measurableSet_regularMonoSet {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) : MeasurableSet (regularMonoSet A) := by
  have hD2 : ({p : ℝ≥0 × ℝ≥0 | p.1 ∈ denseSetNNReal ∧ p.2 ∈ denseSetNNReal}).Countable := by
    have hprod : (denseSetNNReal ×ˢ denseSetNNReal).Countable :=
      countable_denseSetNNReal.prod countable_denseSetNNReal
    convert hprod using 1
    ext p
    simp [Set.mem_prod]
  have hsub : ({p : ℝ≥0 × ℝ≥0 | p.1 ∈ denseSetNNReal ∧ p.2 ∈ denseSetNNReal ∧ p.1 ≤ p.2}).Countable := by
    refine hD2.mono ?_
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have : Countable {p : ℝ≥0 × ℝ≥0 // p.1 ∈ denseSetNNReal ∧ p.2 ∈ denseSetNNReal ∧ p.1 ≤ p.2} :=
    hsub.to_subtype
  have hset : regularMonoSet A =
      ⋂ p : {p : ℝ≥0 × ℝ≥0 // p.1 ∈ denseSetNNReal ∧ p.2 ∈ denseSetNNReal ∧ p.1 ≤ p.2},
        {ω | A p.1.1 ω ≤ A p.1.2 ω} := by
    ext ω
    simp only [regularMonoSet, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h p
      exact h p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2
    · intro h q₁ hq₁ q₂ hq₂ hle
      exact h ⟨(q₁, q₂), hq₁, hq₂, hle⟩
  rw [hset]
  exact MeasurableSet.iInter fun p => measurableSet_le (hA p.1.1) (hA p.1.2)

private lemma measurableSet_regularBoundSet {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) : MeasurableSet (regularBoundSet A) := by
  have hset : regularBoundSet A =
      ⋂ n : ℕ, ⋃ M : ℕ, ⋂ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (n : ℝ≥0)},
        {ω | |A q.1 ω| ≤ (M : ℝ)} := by
    ext ω
    simp only [regularBoundSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n
      obtain ⟨M, hM⟩ := h n
      exact ⟨M, fun q => hM q.1 q.2.1 q.2.2⟩
    · intro h n
      obtain ⟨M, hM⟩ := h n
      refine ⟨M, fun q hq hle => ?_⟩
      exact hM ⟨q, hq, hle⟩
  rw [hset]
  refine MeasurableSet.iInter fun n => ?_
  have : Countable {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (n : ℝ≥0)} :=
    (countable_denseSetNNReal.mono fun q hq => hq.1).to_subtype
  refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (hA q.1)) measurable_const

private lemma measurableSet_regularUContSet {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) : MeasurableSet (regularUContSet A) := by
  have : Countable denseSetNNReal := countable_denseSetNNReal.to_subtype
  have hset : regularUContSet A =
      ⋂ n : ℕ, ⋂ k : ℕ, ⋃ m : ℕ,
        ⋂ p : {p : ℝ≥0 × ℝ≥0 //
          p.1 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
          p.2 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
          |(p.1 : ℝ) - (p.2 : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1)},
          {ω | |A p.1.1 ω - A p.1.2 ω| < (1 : ℝ) / ((k : ℝ) + 1)} := by
    ext ω
    simp only [regularUContSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro h n k
      obtain ⟨m, hm⟩ := h n k
      refine ⟨m, fun p => ?_⟩
      exact hm p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2
    · intro h n k
      obtain ⟨m, hm⟩ := h n k
      refine ⟨m, fun q₁ hq₁ q₂ hq₂ hdist => ?_⟩
      exact hm ⟨(q₁, q₂), hq₁, hq₂, hdist⟩
  rw [hset]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun m => ?_
  have hD2 : ({p : ℝ≥0 × ℝ≥0 | p.1 ∈ denseSetNNReal ∧ p.2 ∈ denseSetNNReal}).Countable := by
    have hprod : (denseSetNNReal ×ˢ denseSetNNReal).Countable :=
      countable_denseSetNNReal.prod countable_denseSetNNReal
    convert hprod using 1
    ext p
    simp [Set.mem_prod]
  have hsub : ({p : ℝ≥0 × ℝ≥0 |
      p.1 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
      p.2 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
      |(p.1 : ℝ) - (p.2 : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1)}).Countable := by
    refine hD2.mono ?_
    intro p hp
    exact ⟨hp.1.1, hp.2.1.1⟩
  have : Countable {p : ℝ≥0 × ℝ≥0 //
      p.1 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
      p.2 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧
      |(p.1 : ℝ) - (p.2 : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1)} :=
    hsub.to_subtype
  refine MeasurableSet.iInter fun p => ?_
  exact measurableSet_lt
    (continuous_abs.measurable.comp ((hA p.1.1).sub (hA p.1.2))) measurable_const

private lemma measurableSet_regularEvent {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) : MeasurableSet (regularEvent A) := by
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (measurableSet_regularMonoSet hA)
    (MeasurableSet.inter (measurableSet_regularBoundSet hA) (measurableSet_regularUContSet hA)))
  exact hA 0 (measurableSet_singleton 0)

private noncomputable def regSup {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, A q.1 ω

private noncomputable def regularVersion {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ regularEvent A then regSup A t ω else 0

private lemma bddAbove_regSup {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A)
    (t : ℝ≥0) : BddAbove (Set.range fun q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} => A q.1 ω) := by
  obtain ⟨n, htn⟩ := exists_nat_ge t
  obtain ⟨M, hM⟩ := regularEvent_bound hΓ n
  refine ⟨(M : ℝ), ?_⟩
  rintro _ ⟨q, rfl⟩
  have hle : q.1 ≤ (n : ℝ≥0) := le_trans q.2.2 htn
  exact (abs_le.mp (hM q.1 q.2.1 hle)).2

private lemma le_regSup_of_mem {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A)
    {t : ℝ≥0} {q : ℝ≥0} (hqD : q ∈ denseSetNNReal) (hqt : q ≤ t) :
    A q ω ≤ regSup A t ω := by
  exact le_ciSup (bddAbove_regSup hΓ t) ⟨q, hqD, hqt⟩

private lemma regSup_le_of_forall {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0} {C : ℝ} (h : ∀ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, A q.1 ω ≤ C) :
    regSup A t ω ≤ C := by
  have : Nonempty {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} :=
    ⟨⟨0, zero_mem_denseSetNNReal, zero_le⟩⟩
  exact ciSup_le h

private lemma regSup_eq_of_mem {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A)
    {q : ℝ≥0} (hq : q ∈ denseSetNNReal) : regSup A q ω = A q ω := by
  apply le_antisymm
  · refine regSup_le_of_forall fun p => ?_
    exact regularEvent_mono hΓ p.1 p.2.1 q hq p.2.2
  · exact le_regSup_of_mem hΓ hq le_rfl

private lemma regSup_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A) :
    Monotone fun t => regSup A t ω := by
  intro s t hst
  refine regSup_le_of_forall fun q => ?_
  exact le_regSup_of_mem hΓ q.2.1 (le_trans q.2.2 hst)

private lemma exists_dense_below {x : ℝ≥0} {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ denseSetNNReal, (x : ℝ) - η < (q : ℝ) ∧ q ≤ x := by
  by_cases hx : x = 0
  · refine ⟨0, zero_mem_denseSetNNReal, ?_, ?_⟩
    · rw [hx]
      simpa using hη
    · rw [hx]
  · have hxpos : 0 < (x : ℝ) := by
      have hxpos' : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx)
      exact_mod_cast hxpos'
    let a : ℝ≥0 := ⟨max 0 ((x : ℝ) - η), le_max_left _ _⟩
    have hax : a < x := by
      rw [← NNReal.coe_lt_coe]
      change max (0 : ℝ) ((x : ℝ) - η) < (x : ℝ)
      exact max_lt hxpos (by linarith)
    obtain ⟨q, hqD, hqa⟩ := dense_denseSetNNReal.exists_between hax
    have hqx : q ≤ x := le_of_lt hqa.2
    have hgt : (x : ℝ) - η < (q : ℝ) := by
      have h1 : (x : ℝ) - η ≤ (a : ℝ) := le_max_right _ _
      have h2 : (a : ℝ) < (q : ℝ) := by exact_mod_cast hqa.1
      linarith
    exact ⟨q, hqD, hgt, hqx⟩

private lemma uniformContinuousOnDense_of_uniformContinuousOn {f : ℝ≥0 → ℝ} {n : ℕ}
    (hf : UniformContinuousOn f (denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0))) :
    ∀ k : ℕ, ∃ m : ℕ,
      ∀ q₁ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
        ∀ q₂ ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0),
          |(q₁ : ℝ) - (q₂ : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1) →
            |f q₁ - f q₂| < (1 : ℝ) / ((k : ℝ) + 1) := by
  intro k
  have hε : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hf
  obtain ⟨δ, hδ, hδh⟩ := hf _ hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  refine ⟨m, fun q₁ hq₁ q₂ hq₂ hdist => ?_⟩
  have hδ' : (1 : ℝ) / ((m : ℝ) + 1) < δ := by
    have hm' : (1 : ℝ) / δ < (m : ℝ) := hm
    rw [div_lt_iff₀ hδ] at hm'
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    nlinarith [hm']
  have hdist' : dist q₁ q₂ < δ := by
    rw [NNReal.dist_eq]
    exact lt_trans hdist hδ'
  have hres := hδh q₁ hq₁ q₂ hq₂ hdist'
  rwa [Real.dist_eq] at hres

private lemma exists_close_regSup {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A)
    {n : ℕ} {x : ℝ≥0} (hx : x ≤ (n : ℝ≥0)) {k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ q : ℝ≥0, q ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) ∧ q ≤ x ∧
      |(x : ℝ) - (q : ℝ)| < η ∧
      |regSup A x ω - A q ω| ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := regularEvent_ucont hΓ n k
  have hδpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  let η' := min η ((1 : ℝ) / ((m : ℝ) + 1) / 2)
  have hη'pos : 0 < η' := lt_min hη (by positivity)
  obtain ⟨q, hqD, hqx, hqle⟩ := exists_dense_below (x := x) hη'pos
  have hqx_lt : (x : ℝ) - (q : ℝ) < η' := by linarith
  have hqx_lt_eta : |(x : ℝ) - (q : ℝ)| < η := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hqle))]
    exact lt_of_lt_of_le hqx_lt (min_le_left _ _)
  have hqx_lt_δ : (x : ℝ) - (q : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by
    have hle : η' ≤ (1 : ℝ) / ((m : ℝ) + 1) / 2 := min_le_right _ _
    have hpos' : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := hδpos
    linarith
  have hq_mem : q ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) :=
    ⟨hqD, zero_le, le_trans hqle hx⟩
  refine ⟨q, hq_mem, hqle, hqx_lt_eta, ?_⟩
  have hle' : regSup A x ω ≤ A q ω + (1 : ℝ) / ((k : ℝ) + 1) := by
    refine regSup_le_of_forall fun p => ?_
    by_cases hpq : p.1 ≤ q
    · have hmono := regularEvent_mono hΓ p.1 p.2.1 q hqD hpq
      have hc : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      linarith
    · have hqp : q < p.1 := lt_of_not_ge hpq
      have hp_mem : p.1 ∈ denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0) :=
        ⟨p.2.1, zero_le, le_trans p.2.2 hx⟩
      have hdist : |(p.1 : ℝ) - (q : ℝ)| < (1 : ℝ) / ((m : ℝ) + 1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hqp.le))]
        have hpx : (p.1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast p.2.2
        linarith
      have huc := hm p.1 hp_mem q hq_mem hdist
      have hc : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      linarith [(abs_lt.mp huc).2]
  have hge : A q ω ≤ regSup A x ω := le_regSup_of_mem hΓ hqD hqle
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_regSup {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hΓ : ω ∈ regularEvent A) :
    Continuous fun t : ℝ≥0 => regSup A t ω := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) < ε / 3 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    refine ⟨k, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    norm_num
    have hk' : (3 : ℝ) / ε < (k : ℝ) := hk
    rw [div_lt_iff₀ hε] at hk'
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t + 1)
  obtain ⟨m, hm⟩ := regularEvent_ucont hΓ n k
  let δ₁ : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
  have hδ₁pos : 0 < δ₁ := by positivity
  let η : ℝ := min (δ₁ / 4) (1 / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηδ : η ≤ δ₁ / 4 := min_le_left _ _
  have hηhalf : η ≤ 1 / 2 := min_le_right _ _
  let δnn : ℝ≥0 := ⟨η, le_of_lt hηpos⟩
  refine ⟨δnn, by exact_mod_cast hηpos, fun s hs => ?_⟩
  have hst : |(s : ℝ) - (t : ℝ)| < η := by
    have h := hs
    rw [NNReal.dist_eq] at h
    exact h
  have htn : (t : ℝ) + 1 ≤ ((n : ℝ≥0) : ℝ) := by exact_mod_cast hn
  have hs_n : s ≤ (n : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    have hst' : (s : ℝ) ≤ (t : ℝ) + η := by
      have := (abs_le.mp hst.le).2
      linarith
    linarith
  have ht_n : t ≤ (n : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    linarith
  obtain ⟨q_s, hq_s_mem, hq_s_le, hq_s_dist, hq_s_close⟩ :=
    exists_close_regSup hΓ hs_n (k := k) hηpos
  obtain ⟨q_t, hq_t_mem, hq_t_le, hq_t_dist, hq_t_close⟩ :=
    exists_close_regSup hΓ ht_n (k := k) hηpos
  have hq_dist : |(q_s : ℝ) - (q_t : ℝ)| < δ₁ := by
    have h1 : |(q_s : ℝ) - (q_t : ℝ)| ≤ |(q_s : ℝ) - (s : ℝ)| + |(s : ℝ) - (t : ℝ)| + |(t : ℝ) - (q_t : ℝ)| := by
      have h2 : (s : ℝ) - (q_t : ℝ) = (s : ℝ) - (t : ℝ) + ((t : ℝ) - (q_t : ℝ)) := by ring
      calc |(q_s : ℝ) - (q_t : ℝ)| = |((q_s : ℝ) - (s : ℝ)) + ((s : ℝ) - (q_t : ℝ))| := by ring_nf
        _ ≤ |(q_s : ℝ) - (s : ℝ)| + |(s : ℝ) - (q_t : ℝ)| := abs_add_le _ _
        _ = |(q_s : ℝ) - (s : ℝ)| + |((s : ℝ) - (t : ℝ)) + ((t : ℝ) - (q_t : ℝ))| := by rw [h2]
        _ ≤ |(q_s : ℝ) - (s : ℝ)| + (|(s : ℝ) - (t : ℝ)| + |(t : ℝ) - (q_t : ℝ)|) := by
          gcongr; exact abs_add_le _ _
        _ = _ := by ring
    have hqs : |(q_s : ℝ) - (s : ℝ)| = |(s : ℝ) - (q_s : ℝ)| := abs_sub_comm _ _
    have hqt : |(t : ℝ) - (q_t : ℝ)| = |(q_t : ℝ) - (t : ℝ)| := abs_sub_comm _ _
    have hsum : |(s : ℝ) - (q_s : ℝ)| + |(s : ℝ) - (t : ℝ)| + |(q_t : ℝ) - (t : ℝ)| < η + η + η := by
      have h1' : |(s : ℝ) - (q_s : ℝ)| < η := hq_s_dist
      have h2' : |(s : ℝ) - (t : ℝ)| < η := hst
      have h3' : |(q_t : ℝ) - (t : ℝ)| < η := by rwa [abs_sub_comm] at hq_t_dist
      linarith
    have h3η : (3 : ℝ) * η ≤ 3 * (δ₁ / 4) := by nlinarith
    have hδpos : 0 < δ₁ := hδ₁pos
    have hfin : η + η + η < δ₁ := by linarith
    linarith
  have huc := hm q_s hq_s_mem q_t hq_t_mem hq_dist
  have hclose : |regSup A s ω - regSup A t ω| < ε := by
    have htri : |regSup A s ω - regSup A t ω| ≤
        |regSup A s ω - A q_s ω| + |A q_s ω - A q_t ω| + |A q_t ω - regSup A t ω| := by
      have h2 : (A q_s ω) - regSup A t ω = (A q_s ω - A q_t ω) + (A q_t ω - regSup A t ω) := by ring
      calc |regSup A s ω - regSup A t ω| = |((regSup A s ω) - (A q_s ω)) + ((A q_s ω) - regSup A t ω)| := by ring_nf
        _ ≤ |regSup A s ω - A q_s ω| + |(A q_s ω) - regSup A t ω| := abs_add_le _ _
        _ = |regSup A s ω - A q_s ω| + |(A q_s ω - A q_t ω) + (A q_t ω - regSup A t ω)| := by rw [h2]
        _ ≤ |regSup A s ω - A q_s ω| + (|A q_s ω - A q_t ω| + |A q_t ω - regSup A t ω|) := by
          gcongr; exact abs_add_le _ _
        _ = _ := by ring
    have hc : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hlast : |A q_t ω - regSup A t ω| = |regSup A t ω - A q_t ω| := abs_sub_comm _ _
    have h3k : (3 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) < ε := by
      have h3 : (3 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) = 3 / ((k : ℝ) + 1) := by ring
      rw [h3, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hk' : (1 : ℝ) / ((k : ℝ) + 1) < ε / 3 := hk
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hk'
      nlinarith
    have hbound : |regSup A s ω - regSup A t ω| ≤
        (1 : ℝ) / ((k : ℝ) + 1) + |A q_s ω - A q_t ω| + (1 : ℝ) / ((k : ℝ) + 1) := by
      have hsum : |regSup A s ω - A q_s ω| + |A q_s ω - A q_t ω| + |A q_t ω - regSup A t ω| ≤
          (1 : ℝ) / ((k : ℝ) + 1) + |A q_s ω - A q_t ω| + (1 : ℝ) / ((k : ℝ) + 1) := by
        have hlast' : |A q_t ω - regSup A t ω| = |regSup A t ω - A q_t ω| := abs_sub_comm _ _
        rw [hlast']
        linarith [hq_s_close, hq_t_close]
      linarith
    have huc' : |A q_s ω - A q_t ω| < (1 : ℝ) / ((k : ℝ) + 1) := huc
    linarith
  have hdist_real : dist (regSup A s ω) (regSup A t ω) < ε := by
    rw [Real.dist_eq]
    exact hclose
  exact hdist_real

private lemma mem_regularEvent_of_regular {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : A 0 ω = 0) (hmono : Monotone fun t => A t ω) (hcont : Continuous fun t => A t ω) :
    ω ∈ regularEvent A := by
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hle
    exact hmono hle
  · intro n
    obtain ⟨M, hM⟩ := exists_nat_ge |A (n : ℝ≥0) ω|
    refine ⟨M, fun q hq hle => ?_⟩
    have hq0 : 0 ≤ A q ω := by simpa [h0] using hmono zero_le
    have hqn : A q ω ≤ A (n : ℝ≥0) ω := hmono hle
    have hAn0 : 0 ≤ A (n : ℝ≥0) ω := by simpa [h0] using hmono zero_le
    calc |A q ω| = A q ω := abs_of_nonneg hq0
      _ ≤ A (n : ℝ≥0) ω := hqn
      _ = |A (n : ℝ≥0) ω| := (abs_of_nonneg hAn0).symm
      _ ≤ (M : ℝ) := hM
  · intro n k
    have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) := isCompact_Icc
    have huc : UniformContinuousOn (fun q => A q ω) (denseSetNNReal ∩ Set.Icc 0 (n : ℝ≥0)) :=
      (hcompact.uniformContinuousOn_of_continuous hcont.continuousOn).mono Set.inter_subset_right
    exact uniformContinuousOnDense_of_uniformContinuousOn huc k

private lemma regSup_eq_of_regular {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : A 0 ω = 0) (hmono : Monotone fun t => A t ω) (hcont : Continuous fun t => A t ω) :
    ∀ t, regSup A t ω = A t ω := by
  have hΓ : ω ∈ regularEvent A := mem_regularEvent_of_regular h0 hmono hcont
  have hEq : (fun t : ℝ≥0 => regSup A t ω) = fun t => A t ω := by
    refine Continuous.ext_on dense_denseSetNNReal (continuous_regSup hΓ) hcont ?_
    intro q hq
    exact regSup_eq_of_mem hΓ hq
  intro t
  exact congrFun hEq t

private lemma measurable_regSup {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) (t : ℝ≥0) :
    Measurable fun ω => regSup A t ω := by
  have : Countable {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} :=
    (countable_denseSetNNReal.mono fun q hq => hq.1).to_subtype
  exact Measurable.iSup fun q => hA q.1

private lemma measurable_regularVersion {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) (t : ℝ≥0) :
    Measurable (regularVersion A t) := by
  have hΓ : MeasurableSet (regularEvent A) := measurableSet_regularEvent hA
  have hsup : Measurable fun ω => regSup A t ω := measurable_regSup hA t
  have hfun : regularVersion A t = (regularEvent A).indicator (fun ω => regSup A t ω) := by
    funext ω
    by_cases h : ω ∈ regularEvent A <;> simp [regularVersion, h]
  rw [hfun]
  exact hsup.indicator hΓ

private lemma regularVersion_zero {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    regularVersion A 0 ω = 0 := by
  by_cases hΓ : ω ∈ regularEvent A
  · simp only [regularVersion, hΓ, ite_true]
    have hsub : ∀ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (0 : ℝ≥0)}, q.1 = 0 := by
      intro q; exact le_antisymm q.2.2 zero_le
    have : Nonempty {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (0 : ℝ≥0)} :=
      ⟨⟨0, zero_mem_denseSetNNReal, le_rfl⟩⟩
    have hle0 : (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (0 : ℝ≥0)}, A q.1 ω) ≤ 0 := by
      refine ciSup_le fun q => ?_
      rw [hsub q, regularEvent_zero hΓ]
    have hge0 : (0 : ℝ) ≤ ⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ (0 : ℝ≥0)}, A q.1 ω := by
      have h := le_ciSup (bddAbove_regSup hΓ 0) ⟨0, zero_mem_denseSetNNReal, le_rfl⟩
      simpa [regularEvent_zero hΓ] using h
    exact le_antisymm hle0 hge0
  · simp [regularVersion, hΓ]

private lemma regularVersion_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    Monotone fun t => regularVersion A t ω := by
  intro s t hst
  by_cases hΓ : ω ∈ regularEvent A
  · simp only [regularVersion, hΓ, ite_true]
    exact regSup_mono hΓ hst
  · simp [regularVersion, hΓ]

private lemma regularVersion_continuous {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    Continuous fun t => regularVersion A t ω := by
  by_cases hΓ : ω ∈ regularEvent A
  · have hfun : (fun t => regularVersion A t ω) = fun t => regSup A t ω := by
      funext t; simp only [regularVersion, hΓ, ite_true]
    rw [hfun]
    exact continuous_regSup hΓ
  · have hfun : (fun t => regularVersion A t ω) = fun _ => (0 : ℝ) := by
      funext t; simp [regularVersion, hΓ]
    rw [hfun]
    exact continuous_const

/-- [kallenberg2021], before Lemma 29.20: a measurable version `R` of a process `A` whose paths are
regular (zero at zero, nondecreasing, continuous), agreeing with `A` on every regular path. -/
theorem exists_measurable_regular_version {Ω : Type*} [MeasurableSpace Ω] {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) :
    ∃ R : ℝ≥0 → Ω → ℝ,
      (∀ t, Measurable (R t)) ∧
      (∀ ω, R 0 ω = 0 ∧ Monotone (fun t ↦ R t ω) ∧ Continuous fun t ↦ R t ω) ∧
      ∀ ω, A 0 ω = 0 → Monotone (fun t ↦ A t ω) → Continuous (fun t ↦ A t ω) → ∀ t, R t ω = A t ω := by
  refine ⟨regularVersion A, ?_, ?_, ?_⟩
  · intro t
    exact measurable_regularVersion hA t
  · intro ω
    exact ⟨regularVersion_zero ω, regularVersion_mono ω, regularVersion_continuous ω⟩
  · intro ω h0 hmono hcont
    have hΓ : ω ∈ regularEvent A := mem_regularEvent_of_regular h0 hmono hcont
    intro t
    simp only [regularVersion, hΓ, ite_true]
    exact regSup_eq_of_regular h0 hmono hcont t

private noncomputable def adaptedMonotoneVersion {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (min (N : ℝ≥0∞) (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω))).toReal

private lemma measurable_adaptedMonotoneVersion {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (N : ℕ) (t : ℝ≥0) :
    Measurable[𝓕 t] (adaptedMonotoneVersion A N t) := by
  have : Countable {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} :=
    (countable_denseSetNNReal.mono fun q hq => hq.1).to_subtype
  have hsup : Measurable[𝓕 t]
      (fun ω => ⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω)) := by
    refine Measurable.iSup fun q => ?_
    have hq : Measurable[𝓕 t] (A q.1) := (hA q.1).mono (𝓕.mono q.2.2) le_rfl
    exact ENNReal.measurable_ofReal.comp hq
  have hmin : Measurable[𝓕 t]
      (fun ω => min (N : ℝ≥0∞) (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω))) :=
    Measurable.min measurable_const hsup
  exact ENNReal.measurable_toReal.comp hmin

private lemma adaptedMonotoneVersion_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (N : ℕ) (ω : Ω) :
    Monotone fun t => adaptedMonotoneVersion A N t ω := by
  intro s t hst
  have hsup_le :
      (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ s}, ENNReal.ofReal (A q.1 ω)) ≤
        (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω)) := by
    refine iSup_le fun q => ?_
    exact le_iSup (fun q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} => ENNReal.ofReal (A q.1 ω))
      ⟨q.1, q.2.1, le_trans q.2.2 hst⟩
  have hmin_le :
      min (N : ℝ≥0∞) (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ s}, ENNReal.ofReal (A q.1 ω)) ≤
        min (N : ℝ≥0∞) (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω)) :=
    min_le_min (le_refl (N : ℝ≥0∞)) hsup_le
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (min_le_left _ _)) hmin_le

private lemma adaptedMonotoneVersion_nonneg {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ adaptedMonotoneVersion A N t ω :=
  ENNReal.toReal_nonneg

private lemma adaptedMonotoneVersion_le {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    adaptedMonotoneVersion A N t ω ≤ (N : ℝ) := by
  unfold adaptedMonotoneVersion
  have h := ENNReal.toReal_mono (a := min (N : ℝ≥0∞)
    (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω)))
    (b := (N : ℝ≥0∞)) (by simp) (min_le_left _ _)
  simpa using h

private lemma ofReal_iSup_of_nonneg {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbdd : BddAbove (Set.range f)) :
    ENNReal.ofReal (⨆ i, f i) = ⨆ i, ENNReal.ofReal (f i) := by
  have hbdd_img : BddAbove (Set.range fun i => ENNReal.ofReal (f i)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨ENNReal.ofReal M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hM ⟨i, rfl⟩)
  have hB_ne_top : (⨆ i, ENNReal.ofReal (f i)) ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hbdd
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
    exact ciSup_le fun i => ENNReal.ofReal_le_ofReal (hM ⟨i, rfl⟩)
  apply le_antisymm
  · rw [ENNReal.ofReal_le_iff_le_toReal hB_ne_top]
    refine ciSup_le fun i => ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hB_ne_top]
    exact le_iSup (fun j => ENNReal.ofReal (f j)) i
  · refine iSup_le fun i => ?_
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)

private lemma adaptedMonotoneVersion_eq_of_regular {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : A 0 ω = 0) (hmono : Monotone fun t => A t ω) (hcont : Continuous fun t => A t ω)
    (N : ℕ) (t : ℝ≥0) :
    adaptedMonotoneVersion A N t ω = min (A t ω) (N : ℝ) := by
  have hΓ : ω ∈ regularEvent A := mem_regularEvent_of_regular h0 hmono hcont
  have hsup_eq : (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω)) =
      ENNReal.ofReal (A t ω) := by
    have : Nonempty {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t} :=
      ⟨⟨0, zero_mem_denseSetNNReal, zero_le⟩⟩
    calc
      (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, ENNReal.ofReal (A q.1 ω))
          = ENNReal.ofReal (⨆ q : {q : ℝ≥0 // q ∈ denseSetNNReal ∧ q ≤ t}, A q.1 ω) :=
            (ofReal_iSup_of_nonneg (bddAbove_regSup hΓ t)).symm
      _ = ENNReal.ofReal (A t ω) := by
        change ENNReal.ofReal (regSup A t ω) = ENNReal.ofReal (A t ω)
        rw [regSup_eq_of_regular h0 hmono hcont t]
  have hA_nonneg : 0 ≤ A t ω := by simpa [h0] using hmono zero_le
  unfold adaptedMonotoneVersion
  rw [hsup_eq]
  have hmin_eq : min (N : ℝ≥0∞) (ENNReal.ofReal (A t ω)) = ENNReal.ofReal (min (N : ℝ) (A t ω)) := by
    rw [← ENNReal.ofReal_natCast (n := N), ← ENNReal.ofReal_min]
  rw [hmin_eq, ENNReal.toReal_ofReal (le_min (Nat.cast_nonneg N) hA_nonneg)]
  exact min_comm _ _

/-- [kallenberg2021], before Lemma 29.20: for an adapted process `A` and `N : ℕ`, an adapted version
whose paths are all nondecreasing and take values in `[0, N]`, agreeing with `min (A t ω) N` on
regular paths. -/
theorem exists_adapted_monotone_version {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (N : ℕ) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      Adapted 𝓕 Y ∧
      (∀ ω, Monotone fun t ↦ Y t ω) ∧
      (∀ t ω, 0 ≤ Y t ω ∧ Y t ω ≤ (N : ℝ)) ∧
      (∀ ω, A 0 ω = 0 → Monotone (fun t ↦ A t ω) → Continuous (fun t ↦ A t ω) →
        ∀ t, Y t ω = min (A t ω) (N : ℝ)) := by
  refine ⟨adaptedMonotoneVersion A N, ?_, ?_, ?_, ?_⟩
  · intro t
    exact measurable_adaptedMonotoneVersion hA N t
  · intro ω
    exact adaptedMonotoneVersion_mono N ω
  · intro t ω
    exact ⟨adaptedMonotoneVersion_nonneg N t ω, adaptedMonotoneVersion_le N t ω⟩
  · intro ω h0 hmono hcont t
    exact adaptedMonotoneVersion_eq_of_regular h0 hmono hcont N t

/-- [kallenberg2021], before Lemma 29.20: the integral of a jointly measurable function against the
measure of a monotone path is measurable in the path parameter. -/
theorem measurable_lintegral_pathMeasure {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ Y t ω) (hY : ∀ t, Measurable (Y t))
    {g : ℝ≥0 × Ω → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω ↦ ∫⁻ t, g (t, ω) ∂pathMeasure (fun t ↦ Y t ω) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let γ : ℝ≥0 × Ω → WithTop ℝ≥0 := fun p => Kallenberg.Internal.Feller.pathInverse (fun t => Y t p.2) p.1
  have hγ : Measurable γ := Kallenberg.Internal.Feller.measurable_pathInverse hmono hY
  have hE : MeasurableSet {p : ℝ≥0 × Ω | γ p ≠ ⊤} := hγ (measurableSet_singleton ⊤).compl
  let F : ℝ≥0 × Ω → ℝ≥0∞ := fun p =>
    {p : ℝ≥0 × Ω | γ p ≠ ⊤}.indicator
      (fun p => g ((γ p).untopD 0, p.2)) p
  have hF : Measurable F := by
    refine (hg.comp ((hγ.untopD 0).prodMk measurable_snd)).indicator hE
  have hEq : ∀ ω, ∫⁻ t, g (t, ω) ∂pathMeasure (fun t ↦ Y t ω) =
      ∫⁻ s, F (s, ω) ∂lebesgueNNReal := by
    intro ω
    have hmeasω : Measurable (fun t : ℝ≥0 => g (t, ω)) :=
      hg.comp (measurable_id.prodMk measurable_const)
    rw [Kallenberg.Internal.Feller.lintegral_pathMeasure_eq (hmono ω) hmeasω]
    refine lintegral_congr fun s => ?_
    rfl
  simpa only [hEq] using (hF.lintegral_prod_left' (μ := lebesgueNNReal))

/-- [kallenberg2021], before Lemma 29.20: the measure of a monotone path is measurable in the path
parameter. -/
theorem measurable_pathMeasure {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ Y t ω) (hY : ∀ t, Measurable (Y t)) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ Y t ω) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let g : ℝ≥0 × Ω → ℝ≥0∞ := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p.1
  have hg : Measurable g := (measurable_const.indicator hB).comp measurable_fst
  have h := measurable_lintegral_pathMeasure hmono hY (g := g) hg
  convert h using 1
  funext ω
  simp only [g]
  rw [lintegral_indicator hB]
  simp

/-- [kallenberg2021], before Lemma 29.20: almost surely on `{s < ζ}`, the shifted path of a
continuous additive functional is regular and satisfies `A_t ∘ θ_s = A_{s+t} - A_s` for all `t`. -/
theorem regular_shift {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    {P : Kernel E Ω} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {ζ : Ω → WithTop ℝ≥0}
    {A : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (x : E) (s : ℝ≥0) :
    ∀ᵐ ω ∂P x, (s : WithTop ℝ≥0) < ζ ω →
      (A 0 (θ s ω) = 0 ∧ Monotone (fun t ↦ A t (θ s ω)) ∧ Continuous (fun t ↦ A t (θ s ω))) ∧
        ∀ t : ℝ≥0, A t (θ s ω) = A (s + t) ω - A s ω := by
  filter_upwards [hA.ae_monotone x, hA.ae_continuous x, hA.ae_add x s] with ω hmono hcont hadd
  intro hs
  have hshift : ∀ t : ℝ≥0, A t (θ s ω) = A (s + t) ω - A s ω := by
    intro t
    have h := hadd t hs
    linarith
  refine ⟨⟨?_, ?_, ?_⟩, hshift⟩
  · simpa using hshift 0
  · intro t₁ t₂ hle
    change A t₁ (θ s ω) ≤ A t₂ (θ s ω)
    rw [hshift t₁, hshift t₂]
    exact sub_le_sub_right (hmono (add_le_add_right hle s)) (A s ω)
  · have hcomp : Continuous fun t : ℝ≥0 => A (s + t) ω :=
      hcont.comp (continuous_const.add continuous_id)
    have hsub : Continuous fun t : ℝ≥0 => A (s + t) ω - A s ω := hcomp.sub continuous_const
    simpa only [hshift] using hsub

/-- [kallenberg2021], before Lemma 29.20: the `α`-potential of a process agrees with that of its
regular version on every path where the process is regular. -/
theorem additivePotential_eq_of_regular_version {E Ω : Type*} [MeasurableSpace E]
    {m : MeasurableSpace Ω} {P : Kernel E Ω} {A R : ℝ≥0 → Ω → ℝ}
    (hRA : ∀ ω, A 0 ω = 0 → Monotone (fun t ↦ A t ω) → Continuous (fun t ↦ A t ω) →
      ∀ t, R t ω = A t ω)
    (hreg : ∀ x, ∀ᵐ ω ∂P x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω))
    (α : ℝ≥0) (x : E) :
    additivePotential P A α x = additivePotential P R α x := by
  unfold additivePotential
  refine lintegral_congr_ae ?_
  filter_upwards [hreg x] with ω hω
  have hpath : (fun t : ℝ≥0 => A t ω) = fun t => R t ω := by
    funext t
    exact (hRA ω hω.1 hω.2.1 hω.2.2 t).symm
  rw [hpath]

/-- [kallenberg2021], before Lemma 29.20: the `α`-potential of a measurable process that is almost
surely regular under each law is measurable in the starting state. -/
theorem measurable_additivePotential_of_ae_regular {E Ω : Type*} [MeasurableSpace E]
    {m : MeasurableSpace Ω} {P : Kernel E Ω} {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t))
    (hreg : ∀ x, ∀ᵐ ω ∂P x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω))
    (α : ℝ≥0) :
    Measurable fun x : E ↦ additivePotential P A α x := by
  obtain ⟨R, hRmeas, hRreg, hRA⟩ := exists_measurable_regular_version hA
  have hFR : Measurable fun ω : Ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦ R t ω) := by
    have hmonoR : ∀ ω, Monotone fun t ↦ R t ω := fun ω => (hRreg ω).2.1
    have hg : Measurable (fun p : ℝ≥0 × Ω => ENNReal.ofReal (Real.exp (-(α * p.1)))) := by
      have hpt : Measurable fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0) : ℝ) :=
        measurable_subtype_coe.comp measurable_fst
      have hαt : Measurable fun p : ℝ≥0 × Ω => (α : ℝ) * ((p.1 : ℝ≥0) : ℝ) :=
        measurable_const.mul hpt
      have hneg : Measurable fun p : ℝ≥0 × Ω => -((α : ℝ) * ((p.1 : ℝ≥0) : ℝ)) := hαt.neg
      have hexp : Measurable fun p : ℝ≥0 × Ω => Real.exp (-((α : ℝ) * ((p.1 : ℝ≥0) : ℝ))) :=
        Real.continuous_exp.measurable.comp hneg
      exact ENNReal.measurable_ofReal.comp hexp
    exact measurable_lintegral_pathMeasure hmonoR hRmeas hg
  have hpotR : Measurable fun x : E => additivePotential P R α x := by
    have h := hFR.lintegral_kernel (κ := P)
    simpa only [additivePotential] using h
  have heq : (fun x : E => additivePotential P A α x) = fun x => additivePotential P R α x := by
    funext x
    exact additivePotential_eq_of_regular_version hRA hreg α x
  rw [heq]
  exact hpotR

/-- [kallenberg2021], before Lemma 29.20: the `α`-potential of a continuous additive functional is
measurable in the starting state. -/
theorem measurable_additivePotential {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    {P : Kernel E Ω} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {ζ : Ω → WithTop ℝ≥0}
    {A : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (α : ℝ≥0) :
    Measurable fun x : E ↦ additivePotential P A α x := by
  refine measurable_additivePotential_of_ae_regular ?_ ?_ α
  · intro t
    exact (hA.adapted t).mono (𝓕.le t) le_rfl
  · intro x
    filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩

end Kallenberg.Internal.LocalTime
