/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential

import Mathlib.Data.Rat.Encodable
import Kallenberg.Measure.Localized
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Compensator.PredictableCriteria
import Kallenberg.Internal.Discounted.Atoms
import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
import Kallenberg.Internal.Semimartingales.MartingaleJumpTruncation
import Kallenberg.Internal.Semimartingales.PathJumps
import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess

/-! # Auxiliary results: Predictable enumeration and site mass

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.Semimartingales.AtomLevels

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The chosen bounded measurable exhaustion of the mark space. -/
noncomputable def markSeq (d : ℕ) (k : ℕ) : Set (JumpVector (EuclideanSpace ℝ (Fin d))) :=
  LocalizedSpace.seq (JumpVector (EuclideanSpace ℝ (Fin d))) k

/-- A surjection from `ℕ` onto `ℕ × ℚ`. -/
noncomputable def pairDecode (n : ℕ) : ℕ × ℚ := (Encodable.decode n).getD (0, 0)

/-- The sequence of pairs of exhaustion index and nonnegative rational level. -/
noncomputable def indexNat (n : ℕ) : ℕ × ℚ≥0 :=
  let p := pairDecode n
  (p.1, ⟨max p.2 0, le_max_right _ _⟩)

/-- The first time at which the cumulative mass on the mark exhaustion set reaches the level `q`. -/
noncomputable def levelTime (d : ℕ) (k : ℕ) (q : ℚ≥0)
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) : WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) |
    ((q : ℝ≥0) : ℝ≥0∞) ≤ p.2 (Set.Ioc 0 p.1 ×ˢ markSeq d k)} μ

/-- The rational test that the cumulative mass has a positive jump at the time `τ`. -/
noncomputable def jumpPos (d : ℕ) (k : ℕ)
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (τ : WithTop ℝ≥0) : Prop :=
  τ < ⊤ ∧ ∃ p q : ℚ≥0, p < q ∧
    (∀ r : ℚ≥0, ((r : ℝ≥0) : WithTop ℝ≥0) < τ →
      μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ r : ℚ≥0, τ < ((r : ℝ≥0) : WithTop ℝ≥0) →
      ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k))

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma pairDecode_surjective : Function.Surjective pairDecode :=
  Encodable.surjective_decode_getD (ℕ × ℚ) (0, 0)

private lemma indexNat_surjective : Function.Surjective indexNat := by
  rintro ⟨k, q⟩
  obtain ⟨n, hn⟩ := pairDecode_surjective (k, (q : ℚ))
  refine ⟨n, ?_⟩
  apply Prod.ext
  · simp [indexNat, hn]
  · apply Subtype.ext
    simp only [indexNat, hn]
    exact max_eq_left q.2

private lemma markSeq_monotone : Monotone (markSeq d) :=
  LocalizedSpace.monotone_seq

private lemma markSeq_measurable (k : ℕ) : MeasurableSet (markSeq d k) :=
  LocalizedSpace.measurableSet_seq k

private lemma markSeq_isBounded (k : ℕ) : Bornology.IsBounded (markSeq d k) :=
  LocalizedSpace.isBounded_seq k

private lemma markSeq_iUnion : ⋃ k, markSeq d k = Set.univ :=
  LocalizedSpace.iUnion_seq

/-- For a monotone family of sets in time, the debut is below `u` iff some rational time below `u`
belongs to the family. -/
private lemma debut_lt_iff_exists_nnrat {α : Type*} {A : Set (ℝ≥0 × α)}
    (hmono : ∀ a b : ℝ≥0, a ≤ b → ∀ ω : α, (a, ω) ∈ A → (b, ω) ∈ A)
    (ω : α) (u : WithTop ℝ≥0) :
    debut A ω < u ↔ ∃ r : ℚ≥0, ((r : ℝ≥0) : WithTop ℝ≥0) < u ∧ ((r : ℝ≥0), ω) ∈ A := by
  constructor
  · intro hlt
    have hmem : ∃ a ∈ (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ A}, a < u :=
      sInf_lt_iff.1 hlt
    obtain ⟨a, ⟨t, ht, rfl⟩, hadu⟩ := hmem
    cases u with
    | top =>
      obtain ⟨q, hq⟩ := exists_rat_gt (t : ℝ)
      let r : ℚ≥0 := ⟨max q 0, le_max_right _ _⟩
      have hr : t ≤ (r : ℝ≥0) := by
        have htr : (t : ℝ) < (max q 0 : ℚ) := lt_of_lt_of_le hq (Rat.cast_le.2 (le_max_left _ _))
        exact_mod_cast htr.le
      refine ⟨r, WithTop.coe_lt_top _, hmono t (r : ℝ≥0) hr ω ht⟩
    | coe u0 =>
      have htu : t < u0 := WithTop.coe_lt_coe.1 hadu
      obtain ⟨r, htr, hru⟩ := exists_nnrat_between htu
      exact ⟨r, WithTop.coe_lt_coe.2 hru, hmono t (r : ℝ≥0) htr.le ω ht⟩
  · rintro ⟨r, hru, hrA⟩
    exact lt_of_le_of_lt (sInf_le ⟨(r : ℝ≥0), hrA, rfl⟩) hru

private lemma measure_Ioc_prod_mono (μ : Measure 𝐉) (k : ℕ) :
    Monotone fun t : ℝ≥0 => μ (Set.Ioc 0 t ×ˢ markSeq d k) := by
  intro a b hab
  exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hab) subset_rfl)

private lemma measurable_levelTime (k : ℕ) (q : ℚ≥0) : Measurable (levelTime d k q) := by
  refine measurable_of_Iio fun u => ?_
  have hset : (levelTime d k q) ⁻¹' Set.Iio u =
      ⋃ r : ℚ≥0, (if ((r : ℝ≥0) : WithTop ℝ≥0) < u then
        {μ : Measure 𝐉 | ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)}
        else ∅) := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    have hiff := debut_lt_iff_exists_nnrat (A := {p : ℝ≥0 × Measure 𝐉 |
      ((q : ℝ≥0) : ℝ≥0∞) ≤ p.2 (Set.Ioc 0 p.1 ×ˢ markSeq d k)})
      (fun a b hab _ h => by
        exact le_trans h (measure_Ioc_prod_mono (d := d) _ k hab)) μ u
    rw [levelTime, hiff]
    constructor
    · rintro ⟨r, hru, hrq⟩
      have hmem : μ ∈ (if ((r : ℝ≥0) : WithTop ℝ≥0) < u then
          {μ : Measure 𝐉 | ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)}
          else ∅) := by
        rw [ite_eq_left hru]
        exact hrq
      exact ⟨r, hmem⟩
    · rintro ⟨r, hr⟩
      by_cases hru : ((r : ℝ≥0) : WithTop ℝ≥0) < u
      · rw [ite_eq_left hru] at hr
        exact ⟨r, hru, hr⟩
      · rw [ite_eq_right hru] at hr
        simp at hr
  rw [hset]
  refine MeasurableSet.iUnion fun r => ?_
  by_cases hru : ((r : ℝ≥0) : WithTop ℝ≥0) < u
  · rw [ite_eq_left hru]
    exact (Measure.measurable_coe (measurableSet_Ioc.prod (markSeq_measurable (d := d) k)) measurableSet_Ici)
  · rw [ite_eq_right hru]
    exact MeasurableSet.empty

private lemma measurable_jumpPos (k : ℕ) {τ : Measure 𝐉 → WithTop ℝ≥0} (hτ : Measurable τ) :
    MeasurableSet {μ : Measure 𝐉 | jumpPos d k μ (τ μ)} := by
  have h_eval : ∀ r : ℚ≥0,
      Measurable fun μ : Measure 𝐉 => μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) :=
    fun r => Measure.measurable_coe (measurableSet_Ioc.prod (markSeq_measurable (d := d) k))
  have h_lt_top : MeasurableSet {μ : Measure 𝐉 | τ μ < ⊤} :=
    hτ measurableSet_Iio
  set P : ℚ≥0 → ℚ≥0 → Set (Measure 𝐉) := fun p q =>
    {μ : Measure 𝐉 |
      p < q ∧
        (∀ r : ℚ≥0, ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ →
          μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)) ∧
        (∀ r : ℚ≥0, τ μ < ((r : ℝ≥0) : WithTop ℝ≥0) →
          ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k))}
  have h_exists : MeasurableSet (⋃ p : ℚ≥0, ⋃ q : ℚ≥0, P p q) := by
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
    by_cases hpq : p < q
    · have hEq : P p q =
          (⋂ r : ℚ≥0, {μ : Measure 𝐉 | ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ →
              μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)}) ∩
          (⋂ r : ℚ≥0, {μ : Measure 𝐉 | τ μ < ((r : ℝ≥0) : WithTop ℝ≥0) →
              ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)}) := by
        ext μ
        simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨fun r hr => h1 r hr, fun r hr => h2 r hr⟩
        · rintro ⟨h1, h2⟩
          exact ⟨hpq, fun r hr => h1 r hr, fun r hr => h2 r hr⟩
      rw [hEq]
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun r => ?_
        have hA : MeasurableSet {μ : Measure 𝐉 | ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ} :=
          hτ measurableSet_Ioi
        have hB : MeasurableSet {μ : Measure 𝐉 | μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)} :=
          (h_eval r) measurableSet_Iic
        rw [show {μ : Measure 𝐉 | ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ →
              μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)} =
            {μ : Measure 𝐉 | ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ}ᶜ ∪
              {μ : Measure 𝐉 | μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)} by
          ext μ; simp [imp_iff_not_or]]
        exact hA.compl.union hB
      · refine MeasurableSet.iInter fun r => ?_
        have hA : MeasurableSet {μ : Measure 𝐉 | τ μ < ((r : ℝ≥0) : WithTop ℝ≥0)} :=
          hτ measurableSet_Iio
        have hB : MeasurableSet {μ : Measure 𝐉 | ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)} :=
          (h_eval r) measurableSet_Ici
        rw [show {μ : Measure 𝐉 | τ μ < ((r : ℝ≥0) : WithTop ℝ≥0) →
              ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)} =
            {μ : Measure 𝐉 | τ μ < ((r : ℝ≥0) : WithTop ℝ≥0)}ᶜ ∪
              {μ : Measure 𝐉 | ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)} by
          ext μ; simp [imp_iff_not_or]]
        exact hA.compl.union hB
    · have hEq : P p q = ∅ := by
        ext μ
        simp only [P, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩
        exact hpq h
      rw [hEq]
      exact MeasurableSet.empty
  have hEqUnion : {μ : Measure 𝐉 |
      ∃ p q : ℚ≥0, p < q ∧
        (∀ r : ℚ≥0, ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ →
          μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)) ∧
        (∀ r : ℚ≥0, τ μ < ((r : ℝ≥0) : WithTop ℝ≥0) →
          ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k))} =
      ⋃ p : ℚ≥0, ⋃ q : ℚ≥0, P p q := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P]
  unfold jumpPos
  rw [show {μ : Measure 𝐉 | τ μ < ⊤ ∧ ∃ p q : ℚ≥0, p < q ∧
        (∀ r : ℚ≥0, ((r : ℝ≥0) : WithTop ℝ≥0) < τ μ →
          μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)) ∧
        (∀ r : ℚ≥0, τ μ < ((r : ℝ≥0) : WithTop ℝ≥0) →
          ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k))} =
      {μ : Measure 𝐉 | τ μ < ⊤} ∩ (⋃ p : ℚ≥0, ⋃ q : ℚ≥0, P p q) by
    ext μ; simp [P]]
  exact h_lt_top.inter h_exists

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- One recursive step of the site enumeration. -/
noncomputable def rawSiteStep (d : ℕ) (m : ℕ)
    (ih : (j : ℕ) → j < m →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → WithTop ℝ≥0) :
    Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → WithTop ℝ≥0 :=
  fun μ =>
    let k := (indexNat m).1
    let q := (indexNat m).2
    let τ := levelTime d k q μ
    if jumpPos d k μ τ ∧ ∀ j, (hj : j < m) → ih j hj μ ≠ τ then τ else ⊤

/-- Recursively accepted sites: the `n`-th candidate is kept if it passes the jump test and is
not equal to any earlier accepted site. -/
noncomputable def rawSite (d : ℕ) (n : ℕ) :
    Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → WithTop ℝ≥0 :=
  Nat.strongRecOn n (rawSiteStep d)

private lemma rawSite_eq (d : ℕ) (n : ℕ)
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    rawSite d n μ =
      let k := (indexNat n).1
      let q := (indexNat n).2
      let τ := levelTime d k q μ
      if jumpPos d k μ τ ∧ ∀ j, (hj : j < n) → rawSite d j μ ≠ τ then τ else ⊤ := by
  rw [rawSite, Nat.strongRecOn_eq]
  rfl

/-- The property that a measure is boundedly finite and charges no mass to time `0`. -/
def validMeasure (d : ℕ) (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) : Prop :=
  μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ Set.univ) = 0

/-- The `n`-th site of a measure on `ℝ₊ × (Eᵈ \ {0})`. For a boundedly finite measure without mass
at time `0`, these sites enumerate, without repetition, the positive atoms of the time marginal. -/
noncomputable def site (d : ℕ) (n : ℕ) :
    Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → WithTop ℝ≥0 :=
  fun μ => if validMeasure d μ then rawSite d n μ else 0

private lemma measurable_validMeasure (d : ℕ) :
    MeasurableSet {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) | validMeasure d μ} := by
  have h1 : MeasurableSet {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) |
      μ.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have h2 : MeasurableSet {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) |
      μ ({0} ×ˢ Set.univ) = 0} := by
    have hmeas : Measurable fun μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) =>
        μ ({0} ×ˢ Set.univ) :=
      Measure.measurable_coe ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)
    exact hmeas (measurableSet_singleton 0)
  exact h1.inter h2

private lemma measurable_rawSite : ∀ n : ℕ, Measurable (rawSite d n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hk : Measurable fun μ : Measure 𝐉 =>
        levelTime d (indexNat n).1 (indexNat n).2 μ :=
      measurable_levelTime _ _
    have h_jump : MeasurableSet {μ : Measure 𝐉 | jumpPos d (indexNat n).1 μ
        (levelTime d (indexNat n).1 (indexNat n).2 μ)} :=
      measurable_jumpPos _ hk
    have h_prev : MeasurableSet {μ : Measure 𝐉 |
        ∀ j, (hj : j < n) →
          rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ} := by
      rw [show {μ : Measure 𝐉 | ∀ j, (hj : j < n) →
            rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ} =
          ⋂ j : ℕ, ⋂ (_ : j < n),
            {μ : Measure 𝐉 | rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ} by
        ext μ; simp]
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      exact (measurableSet_eq_fun (ih j hj) hk).compl
    have hcond : MeasurableSet {μ : Measure 𝐉 |
        jumpPos d (indexNat n).1 μ (levelTime d (indexNat n).1 (indexNat n).2 μ) ∧
          ∀ j, (hj : j < n) →
            rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ} :=
      h_jump.inter h_prev
    have hfun : rawSite d n = fun μ : Measure 𝐉 =>
        if μ ∈ {μ : Measure 𝐉 |
            jumpPos d (indexNat n).1 μ (levelTime d (indexNat n).1 (indexNat n).2 μ) ∧
              ∀ j, (hj : j < n) →
                rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ}
        then levelTime d (indexNat n).1 (indexNat n).2 μ else ⊤ := by
      funext μ
      rw [rawSite_eq]
      simp
    rw [hfun]
    exact Measurable.ite hcond hk measurable_const

/-- The `n`-th site is a measurable function of the measure, for the Borel σ-field on measures. -/
lemma borel (n : ℕ) : Measurable (site d n) := by
  have hval := measurable_validMeasure d
  have hraw := measurable_rawSite (d := d) n
  have hfun : site d n = fun μ =>
      if validMeasure d μ then rawSite d n μ else 0 := by
    funext μ; rw [site]
  rw [hfun]
  exact Measurable.ite hval hraw measurable_const

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma isBounded_Ioc_prod_markSeq (k : ℕ) (t : ℝ≥0) :
    Bornology.IsBounded (Set.Ioc 0 t ×ˢ markSeq d k) :=
  (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod (markSeq_isBounded (d := d) k)

private lemma measure_lt_top_Ioc_prod_markSeq (μ : Measure 𝐉) (hb : μ.IsBoundedlyFinite)
    (k : ℕ) (t : ℝ≥0) :
    μ (Set.Ioc 0 t ×ˢ markSeq d k) < ∞ :=
  hb.measure_lt_top_of_isBounded (isBounded_Ioc_prod_markSeq k t)

private lemma measure_Ioo_prod_le_iSup_rat_lt (μ : Measure 𝐉) (k : ℕ) (t : ℝ≥0) :
    μ (Set.Ioo 0 t ×ˢ markSeq d k) ≤
      ⨆ (r : ℚ≥0) (_ : (r : ℝ≥0) < t), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) := by
  by_cases ht : t = 0
  · subst t
    rw [Set.Ioo_self, Set.empty_prod]
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht
    let r : ℕ → ℝ≥0 := fun n => t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hrn : ∀ n, r n < t := by
      intro n
      dsimp [r]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
      simpa [mul_comm] using mul_lt_mul_of_pos_left h1 htpos
    have hmono : Monotone r := by
      intro m n hmn
      dsimp [r]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hmn
      have hprod : (m : ℝ≥0) * ((n : ℝ≥0) + 1) ≤ (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by
        calc (m : ℝ≥0) * ((n : ℝ≥0) + 1) = (m : ℝ≥0) * (n : ℝ≥0) + (m : ℝ≥0) := by ring
          _ = (n : ℝ≥0) * (m : ℝ≥0) + (m : ℝ≥0) := by ring
          _ ≤ (n : ℝ≥0) * (m : ℝ≥0) + (n : ℝ≥0) := by gcongr
          _ = (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by ring
      calc t * (m : ℝ≥0) * ((n : ℝ≥0) + 1) = t * ((m : ℝ≥0) * ((n : ℝ≥0) + 1)) := by ring
        _ ≤ t * ((n : ℝ≥0) * ((m : ℝ≥0) + 1)) := mul_le_mul_of_nonneg_left hprod (zero_le : (0 : ℝ≥0) ≤ t)
        _ = t * (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by ring
    have hsub : ∀ n, Set.Ioc 0 (r n) ×ˢ markSeq d k ⊆ Set.Ioo 0 t ×ˢ markSeq d k := by
      rintro n ⟨s, x⟩ ⟨⟨hs0, hs⟩, hx⟩
      exact ⟨⟨hs0, lt_of_le_of_lt hs (hrn n)⟩, hx⟩
    have hunion : (⋃ n : ℕ, Set.Ioc 0 (r n) ×ˢ markSeq d k) =
        Set.Ioo 0 t ×ˢ markSeq d k := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset hsub
      · rintro ⟨s, x⟩ ⟨⟨hs0, hst⟩, hx⟩
        have hreal : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
        have hpos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / ((t : ℝ) - (s : ℝ)))
        have hN' : (s : ℝ) < (N : ℝ) * ((t : ℝ) - (s : ℝ)) := by
          rwa [div_lt_iff₀ hpos] at hN
        have hNs : (s : ℝ) < (t : ℝ) * (N : ℝ) / ((N : ℝ) + 1) := by
          rw [lt_div_iff₀ (by positivity)]
          nlinarith
        have hNs' : s ≤ r N := by
          dsimp [r]
          exact_mod_cast hNs.le
        exact Set.mem_iUnion.2 ⟨N, ⟨⟨hs0, hNs'⟩, hx⟩⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun n : ℕ => Set.Ioc 0 (r n) ×ˢ markSeq d k) (by
        intro m n hmn
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right (hmono hmn)) subset_rfl)
    rw [hunion] at hlim
    refine le_of_tendsto' hlim fun n => ?_
    obtain ⟨q, hrq, hqt⟩ := exists_nnrat_between (hrn n)
    refine (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hrq.le) subset_rfl)).trans ?_
    exact le_iSup₂ (f := fun (r : ℚ≥0) (_ : (r : ℝ≥0) < t) =>
      μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) q hqt

private lemma measure_Ioc_prod_le_iInf_rat_gt (μ : Measure 𝐉) (k : ℕ) (t : ℝ≥0) :
    μ (Set.Ioc 0 t ×ˢ markSeq d k) ≤
      ⨅ (r : ℚ≥0) (_ : t < (r : ℝ≥0)), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) := by
  refine le_iInf fun r => le_iInf fun hrt => ?_
  exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hrt.le) subset_rfl)

private lemma iInf_rat_gt_le_measure_Ioc_prod (μ : Measure 𝐉) (hb : μ.IsBoundedlyFinite)
    (k : ℕ) (t : ℝ≥0) :
    (⨅ (r : ℚ≥0) (_ : t < (r : ℝ≥0)), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) ≤
      μ (Set.Ioc 0 t ×ˢ markSeq d k) := by
  let s : ℕ → Set 𝐉 := fun n => Set.Ioc 0 (t + 1 / ((n : ℝ≥0) + 1)) ×ˢ markSeq d k
  have hanti : Antitone s := by
    intro m n hmn
    refine Set.prod_mono (Set.Ioc_subset_Ioc_right ?_) subset_rfl
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmn)) t
  have hinter : (⋂ n : ℕ, s n) = Set.Ioc 0 t ×ˢ markSeq d k := by
    apply Set.Subset.antisymm
    · intro p hp
      have hp0 : 0 < p.1 := (Set.mem_iInter.1 hp 0).1.1
      have hpB : p.2 ∈ markSeq d k := (Set.mem_iInter.1 hp 0).2
      have hp1 : p.1 ≤ t := by
        by_contra h
        have hlt : t < p.1 := lt_of_not_ge h
        have hltR : (t : ℝ) < (p.1 : ℝ) := by exact_mod_cast hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.2 hltR)
        have hmem := Set.mem_iInter.1 hp n
        have hle : p.1 ≤ t + 1 / ((n : ℝ≥0) + 1) := hmem.1.2
        have hleR : (p.1 : ℝ) ≤ (t : ℝ) + 1 / ((n : ℝ) + 1) := by
          exact_mod_cast hle
        linarith
      exact ⟨⟨hp0, hp1⟩, hpB⟩
    · intro p hp
      apply Set.mem_iInter.2
      intro n
      exact ⟨⟨hp.1.1, hp.1.2.trans (le_add_of_nonneg_right (by positivity))⟩, hp.2⟩
  have hfin : ∃ n : ℕ, μ (s n) ≠ ∞ := by
    refine ⟨0, ?_⟩
    have h0 : s 0 = Set.Ioc 0 (t + 1) ×ˢ markSeq d k := by
      dsimp [s]
      norm_num
    rw [h0]
    exact (measure_lt_top_Ioc_prod_markSeq μ hb k (t + 1)).ne
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun n => (measurableSet_Ioc.prod (markSeq_measurable (d := d) k)).nullMeasurableSet) hanti hfin
  simp only [Function.comp_def] at hlim
  rw [hinter] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  have hlt : t < t + 1 / ((n : ℝ≥0) + 1) := lt_add_of_pos_right t (by positivity)
  obtain ⟨q, htq, hqsn⟩ := exists_nnrat_between hlt
  refine (iInf₂_le q htq).trans ?_
  exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hqsn.le) subset_rfl)

private lemma iInf_rat_gt_eq_measure_Ioc_prod (μ : Measure 𝐉) (hb : μ.IsBoundedlyFinite)
    (k : ℕ) (t : ℝ≥0) :
    (⨅ (r : ℚ≥0) (_ : t < (r : ℝ≥0)), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) =
      μ (Set.Ioc 0 t ×ˢ markSeq d k) :=
  le_antisymm (iInf_rat_gt_le_measure_Ioc_prod μ hb k t)
    (measure_Ioc_prod_le_iInf_rat_gt μ k t)

private lemma measure_Ioc_prod_eq_measure_Ioo_prod_add_singleton (μ : Measure 𝐉) (k : ℕ) {t : ℝ≥0}
    (ht : 0 < t) :
    μ (Set.Ioc 0 t ×ˢ markSeq d k) =
      μ (Set.Ioo 0 t ×ˢ markSeq d k) + μ ({t} ×ˢ markSeq d k) := by
  have hdisj : Disjoint (Set.Ioo 0 t ×ˢ markSeq d k) ({t} ×ˢ markSeq d k) := by
    rw [Set.disjoint_left]
    rintro ⟨s, x⟩ ⟨⟨_, hst⟩, _⟩ ⟨hs, _⟩
    subst hs
    exact lt_irrefl _ hst
  have hmeas1 : MeasurableSet (Set.Ioo 0 t ×ˢ markSeq d k) :=
    measurableSet_Ioo.prod (markSeq_measurable (d := d) k)
  have hmeas2 : MeasurableSet ({t} ×ˢ markSeq d k) :=
    (measurableSet_singleton t).prod (markSeq_measurable (d := d) k)
  have hunion : (Set.Ioo 0 t ×ˢ markSeq d k) ∪ ({t} ×ˢ markSeq d k) =
      Set.Ioc 0 t ×ˢ markSeq d k := by
    ext ⟨s, x⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨⟨hs0, hst⟩, hx⟩ | ⟨rfl, hx⟩)
      · exact ⟨⟨hs0, hst.le⟩, hx⟩
      · exact ⟨⟨ht, le_rfl⟩, hx⟩
    · rintro ⟨⟨hs0, hst⟩, hx⟩
      rcases lt_or_eq_of_le hst with hlt | rfl
      · exact Or.inl ⟨⟨hs0, hlt⟩, hx⟩
      · exact Or.inr ⟨rfl, hx⟩
  rw [← hunion, measure_union hdisj hmeas2]

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma exists_nnrat_between_ennreal {a b : ℝ≥0∞} (hab : a < b) (hb : b ≠ ⊤) :
    ∃ p q : ℚ≥0, p < q ∧ a ≤ ((p : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) ≤ b := by
  have ha : a ≠ ⊤ := ne_top_of_lt hab
  have hreal : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha hb).2 hab
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hreal
  have hq0q : (0 : ℚ) ≤ q := by
    have h0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt ha0 hqa)
    exact_mod_cast h0
  obtain ⟨p, hpa, hpq⟩ := exists_rat_btwn (show a.toReal < (q : ℝ) from hqa)
  have hp0q : (0 : ℚ) ≤ p := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) := le_of_lt (lt_of_le_of_lt ha0 hpa)
    exact_mod_cast h0
  let P : ℚ≥0 := ⟨p, hp0q⟩
  let Q : ℚ≥0 := ⟨q, hq0q⟩
  have hpqQ : p < q := by exact_mod_cast hpq
  have hPQ : P < Q := by
    dsimp [P, Q]
    exact hpqQ
  refine ⟨P, Q, hPQ, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hpa.le
  · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal hb]
    exact hqb.le

private lemma iSup_rat_lt_eq_measure_Ioo_prod (μ : Measure 𝐉) (k : ℕ) (t : ℝ≥0) :
    (⨆ (r : ℚ≥0) (_ : (r : ℝ≥0) < t), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) =
      μ (Set.Ioo 0 t ×ˢ markSeq d k) :=
  le_antisymm
    (iSup₂_le fun r (hrt : (r : ℝ≥0) < t) =>
      measure_mono (Set.prod_mono (fun p (hp : p ∈ Set.Ioc 0 (r : ℝ≥0)) =>
        ⟨hp.1, lt_of_le_of_lt hp.2 hrt⟩) subset_rfl))
    (measure_Ioo_prod_le_iSup_rat_lt μ k t)

private lemma jumpPos_iff_of_isBoundedlyFinite {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite)
    (hz : μ ({0} ×ˢ Set.univ) = 0) (k : ℕ) (t : ℝ≥0) :
    0 < μ ({t} ×ˢ markSeq d k) ↔ jumpPos d k μ (t : WithTop ℝ≥0) := by
  have hL_eq (t : ℝ≥0) : μ (Set.Ioo 0 t ×ˢ markSeq d k) =
      ⨆ (r : ℚ≥0) (_ : (r : ℝ≥0) < t), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) :=
    (iSup_rat_lt_eq_measure_Ioo_prod μ k t).symm
  have hR_eq (t : ℝ≥0) : μ (Set.Ioc 0 t ×ˢ markSeq d k) =
      ⨅ (r : ℚ≥0) (_ : t < (r : ℝ≥0)), μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) :=
    (iInf_rat_gt_eq_measure_Ioc_prod μ hb k t).symm
  constructor
  · intro hpos
    have ht : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := le_antisymm (not_lt.mp hle) zero_le
      subst ht0
      have h0 : μ ({0} ×ˢ markSeq d k) ≤ μ ({0} ×ˢ Set.univ) :=
        measure_mono (Set.prod_mono subset_rfl (Set.subset_univ _))
      rw [hz] at h0
      exact not_lt_of_ge h0 hpos
    let L := μ (Set.Ioo 0 t ×ˢ markSeq d k)
    let R := μ (Set.Ioc 0 t ×ˢ markSeq d k)
    have hRtop : R < ⊤ := measure_lt_top_Ioc_prod_markSeq μ hb k t
    have hdec : R = L + μ ({t} ×ˢ markSeq d k) :=
      measure_Ioc_prod_eq_measure_Ioo_prod_add_singleton μ k ht
    have hLtop : L ≠ ⊤ := by
      have hle : L ≤ R :=
        measure_mono (Set.prod_mono (Set.Ioo_subset_Ioc_self) subset_rfl)
      exact ne_top_of_le_ne_top hRtop.ne hle
    have hLR : L < R := by
      rw [hdec]
      exact ENNReal.lt_add_right hLtop (ne_of_gt hpos)
    obtain ⟨p, q, hpq, hLp, hqR⟩ := exists_nnrat_between_ennreal hLR hRtop.ne
    refine ⟨WithTop.coe_lt_top t, p, q, hpq, ?_, ?_⟩
    · intro r hrt
      have hrt' : (r : ℝ≥0) < t := WithTop.coe_lt_coe.1 hrt
      have hle : μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ L := by
        change μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤
          μ (Set.Ioo 0 t ×ˢ markSeq d k)
        rw [hL_eq t]
        exact le_iSup₂ (f := fun (s : ℚ≥0) (_ : (s : ℝ≥0) < t) =>
          μ (Set.Ioc 0 (s : ℝ≥0) ×ˢ markSeq d k)) r hrt'
      exact le_trans hle hLp
    · intro r hrt
      have hrt' : t < (r : ℝ≥0) := WithTop.coe_lt_coe.1 hrt
      have hRle : R ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) := by
        change μ (Set.Ioc 0 t ×ˢ markSeq d k) ≤
          μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)
        rw [hR_eq t]
        exact iInf₂_le r hrt'
      exact le_trans hqR hRle
  · intro hjump
    obtain ⟨_, p, q, hpq, hleft, hright⟩ := hjump
    have hpq_en : ((p : ℝ≥0) : ℝ≥0∞) < ((q : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast hpq
    have hqpos_nn : (0 : ℝ≥0) < (q : ℝ≥0) := by
      have hqpos : (0 : ℚ≥0) < q := lt_of_le_of_lt zero_le hpq
      exact_mod_cast hqpos
    have hqpos : (0 : ℝ≥0∞) < ((q : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_pos.2 (by exact_mod_cast hqpos_nn)
    have ht : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := le_antisymm (not_lt.mp hle) zero_le
      subst ht0
      have hqle : ((q : ℝ≥0) : ℝ≥0∞) ≤
          (⨅ (r : ℚ≥0) (_ : (0 : ℝ≥0) < (r : ℝ≥0)),
            μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) := by
        refine le_iInf₂ fun r (hr : (0 : ℝ≥0) < (r : ℝ≥0)) => ?_
        exact hright r (by exact_mod_cast hr)
      rw [iInf_rat_gt_eq_measure_Ioc_prod μ hb k 0] at hqle
      have hzero : μ (Set.Ioc 0 (0 : ℝ≥0) ×ˢ markSeq d k) = 0 := by
        simp
      rw [hzero] at hqle
      exact not_le_of_gt hqpos hqle
    let L := μ (Set.Ioo 0 t ×ˢ markSeq d k)
    let R := μ (Set.Ioc 0 t ×ˢ markSeq d k)
    have hLp : L ≤ ((p : ℝ≥0) : ℝ≥0∞) := by
      change μ (Set.Ioo 0 t ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞)
      rw [hL_eq t]
      refine iSup₂_le fun r (hrt : (r : ℝ≥0) < t) => ?_
      exact hleft r (by exact_mod_cast hrt)
    have hqR : ((q : ℝ≥0) : ℝ≥0∞) ≤ R := by
      change ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 t ×ˢ markSeq d k)
      rw [hR_eq t]
      refine le_iInf₂ fun r (hrt : t < (r : ℝ≥0)) => ?_
      exact hright r (by exact_mod_cast hrt)
    have hLR : L < R := lt_of_le_of_lt hLp (lt_of_lt_of_le hpq_en hqR)
    have hdec : R = L + μ ({t} ×ˢ markSeq d k) :=
      measure_Ioc_prod_eq_measure_Ioo_prod_add_singleton μ k ht
    by_contra hnot
    have hδ0 : μ ({t} ×ˢ markSeq d k) = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hRL : R = L := by rw [hdec, hδ0, add_zero]
    rw [hRL] at hLR
    exact lt_irrefl L hLR

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma levelTime_eq_of_jumpPos_data {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite)
    (k : ℕ) {t : ℝ≥0} {p q : ℚ≥0} (hpq : p < q)
    (hleft : ∀ r : ℚ≥0, (r : ℝ≥0) < t →
      μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞))
    (hright : ∀ r : ℚ≥0, t < (r : ℝ≥0) →
      ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k)) :
    levelTime d k q μ = (t : WithTop ℝ≥0) := by
  have hq_le : ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 t ×ˢ markSeq d k) := by
    rw [← iInf_rat_gt_eq_measure_Ioc_prod μ hb k t]
    exact le_iInf₂ fun r hrt => hright r hrt
  have hle : levelTime d k q μ ≤ (t : WithTop ℝ≥0) :=
    sInf_le ⟨(t : ℝ≥0), hq_le, rfl⟩
  have hge : (t : WithTop ℝ≥0) ≤ levelTime d k q μ := by
    refine le_sInf ?_
    rintro a ⟨s, hs, rfl⟩
    by_contra hnot
    have hst : s < t := WithTop.coe_lt_coe.1 (lt_of_not_ge hnot)
    obtain ⟨r, hsr, hrt⟩ := exists_nnrat_between hst
    have hmono : μ (Set.Ioc 0 s ×ˢ markSeq d k) ≤
        μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) :=
      measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hsr.le) subset_rfl)
    have hlt : μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) < ((q : ℝ≥0) : ℝ≥0∞) :=
      lt_of_le_of_lt (hleft r hrt) (by exact_mod_cast hpq)
    exact not_le_of_gt (lt_of_le_of_lt hmono hlt) hs
  exact le_antisymm hle hge

private lemma site_eq_rawSite_of_valid {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite)
    (hz : μ ({0} ×ˢ Set.univ) = 0) (n : ℕ) : site d n μ = rawSite d n μ := by
  rw [site]
  have hv : validMeasure d μ := ⟨hb, hz⟩
  rw [ite_eq_left hv]

private lemma rawSite_eq_coe_iff {μ : Measure 𝐉} (n : ℕ) (t : ℝ≥0) :
    rawSite d n μ = (t : WithTop ℝ≥0) ↔
      levelTime d (indexNat n).1 (indexNat n).2 μ = (t : WithTop ℝ≥0) ∧
        jumpPos d (indexNat n).1 μ (t : WithTop ℝ≥0) ∧
          ∀ j, j < n → rawSite d j μ ≠ (t : WithTop ℝ≥0) := by
  have hkq := rawSite_eq d n μ
  let k := (indexNat n).1
  let q := (indexNat n).2
  let τ := levelTime d k q μ
  change (rawSite d n μ = (t : WithTop ℝ≥0)) ↔
    (τ = (t : WithTop ℝ≥0) ∧ jumpPos d k μ (t : WithTop ℝ≥0) ∧
      ∀ j, j < n → rawSite d j μ ≠ (t : WithTop ℝ≥0))
  rw [hkq]
  by_cases hP : jumpPos d k μ τ ∧ ∀ j, (hj : j < n) → rawSite d j μ ≠ τ
  · rw [ite_eq_left hP]
    constructor
    · intro h
      have hτt : τ = (t : WithTop ℝ≥0) := h
      refine ⟨hτt, ?_, ?_⟩
      · rw [← hτt]
        exact hP.1
      · intro j hj
        rw [← hτt]
        exact hP.2 j hj
    · rintro ⟨hτt, -, -⟩
      exact hτt
  · rw [ite_eq_right hP]
    constructor
    · intro h
      exfalso
      exact WithTop.coe_ne_top h.symm
    · rintro ⟨hτt, hjp, hprev⟩
      exfalso
      exact hP ⟨by rwa [hτt], fun j hj => by rw [hτt]; exact hprev j hj⟩

private lemma site_eq_coe_iff {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite)
    (hz : μ ({0} ×ˢ Set.univ) = 0) (n : ℕ) (t : ℝ≥0) :
    site d n μ = (t : WithTop ℝ≥0) ↔
      levelTime d (indexNat n).1 (indexNat n).2 μ = (t : WithTop ℝ≥0) ∧
        jumpPos d (indexNat n).1 μ (t : WithTop ℝ≥0) ∧
          ∀ j, j < n → site d j μ ≠ (t : WithTop ℝ≥0) := by
  have hsite : ∀ m, site d m μ = rawSite d m μ := fun m => site_eq_rawSite_of_valid hb hz m
  rw [hsite n]
  have hR := rawSite_eq_coe_iff (d := d) (μ := μ) n t
  refine hR.trans ?_
  constructor
  · rintro ⟨hlev, hjp, hprev⟩
    refine ⟨hlev, hjp, fun j hj => ?_⟩
    rw [hsite j]
    exact hprev j hj
  · rintro ⟨hlev, hjp, hprev⟩
    refine ⟨hlev, hjp, fun j hj => ?_⟩
    have := hprev j hj
    rwa [hsite j] at this

/-- For a boundedly finite measure without mass at time `0`, the accepted sites enumerate
exactly the positive atoms of the time marginal, each exactly once. -/
theorem once (μ : Measure 𝐉) (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0)
    (t : ℝ≥0) :
    (0 < μ ({t} ×ˢ Set.univ) ↔ ∃! n, site d n μ = t) ∧
      (∀ n, site d n μ = t → 0 < μ ({t} ×ˢ Set.univ)) := by
  have hsite : ∀ n, site d n μ = rawSite d n μ := fun n => site_eq_rawSite_of_valid hb hz n
  have hB : ∀ n, site d n μ = (t : WithTop ℝ≥0) → 0 < μ ({t} ×ˢ Set.univ) := by
    intro n h
    have hraw : rawSite d n μ = (t : WithTop ℝ≥0) := by rwa [hsite n] at h
    obtain ⟨-, hjp, -⟩ := (rawSite_eq_coe_iff (d := d) (μ := μ) n t).1 hraw
    have hk : 0 < μ ({t} ×ˢ markSeq d (indexNat n).1) :=
      (jumpPos_iff_of_isBoundedlyFinite hb hz (indexNat n).1 t).2 hjp
    exact lt_of_lt_of_le hk (measure_mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  refine ⟨?_, hB⟩
  constructor
  · intro hpos
    have ht : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := le_antisymm (not_lt.mp hle) zero_le
      subst ht0
      rw [hz] at hpos
      exact lt_irrefl 0 hpos
    have hunion : (⋃ k : ℕ, ({t} ×ˢ markSeq d k : Set 𝐉)) = ({t} ×ˢ Set.univ : Set 𝐉) := by
      ext ⟨s, x⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · rintro ⟨k, hs, _⟩
        exact hs
      · rintro hs
        have hx : x ∈ ⋃ k, markSeq d k := by
          rw [markSeq_iUnion]
          exact Set.mem_univ x
        rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
        exact ⟨k, hs, hk⟩
    have hsup : μ ({t} ×ˢ Set.univ) = ⨆ k, μ ({t} ×ˢ markSeq d k) := by
      rw [← hunion]
      exact (show Monotone fun k : ℕ => ({t} ×ˢ markSeq d k : Set 𝐉) from fun m n hmn =>
        Set.prod_mono subset_rfl (markSeq_monotone hmn)).measure_iUnion
    rw [hsup] at hpos
    have hk_exists : ∃ k : ℕ, 0 < μ ({t} ×ˢ markSeq d k) := by
      by_contra hnot
      have hall : ∀ k, μ ({t} ×ˢ markSeq d k) ≤ 0 :=
        fun k => not_lt.mp (fun hk => hnot ⟨k, hk⟩)
      have hzero : (⨆ k, μ ({t} ×ˢ markSeq d k)) = 0 :=
        le_antisymm (iSup_le hall) zero_le
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨k, hkpos⟩ := hk_exists
    have hjp_t : jumpPos d k μ (t : WithTop ℝ≥0) :=
      (jumpPos_iff_of_isBoundedlyFinite hb hz k t).1 hkpos
    have hjp_t' := hjp_t
    obtain ⟨-, p, q, hpq, hleft_t, hright_t⟩ := hjp_t
    have hleft : ∀ r : ℚ≥0, (r : ℝ≥0) < t →
        μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) ≤ ((p : ℝ≥0) : ℝ≥0∞) :=
      fun r hr => hleft_t r (WithTop.coe_lt_coe.2 hr)
    have hright : ∀ r : ℚ≥0, t < (r : ℝ≥0) →
        ((q : ℝ≥0) : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ markSeq d k) :=
      fun r hr => hright_t r (WithTop.coe_lt_coe.2 hr)
    have hlev : levelTime d k q μ = (t : WithTop ℝ≥0) :=
      levelTime_eq_of_jumpPos_data hb k hpq hleft hright
    obtain ⟨n0, hn0⟩ := indexNat_surjective (k, q)
    have hlev0 : levelTime d (indexNat n0).1 (indexNat n0).2 μ = (t : WithTop ℝ≥0) := by
      rw [hn0]
      exact hlev
    have hjp0 : jumpPos d (indexNat n0).1 μ (t : WithTop ℝ≥0) := by
      rw [hn0]
      exact hjp_t'
    let S : Set ℕ := {n | levelTime d (indexNat n).1 (indexNat n).2 μ = (t : WithTop ℝ≥0) ∧
      jumpPos d (indexNat n).1 μ (t : WithTop ℝ≥0)}
    have hex : ∃ n, n ∈ S := ⟨n0, hlev0, hjp0⟩
    let n1 := Nat.find hex
    have hn1_mem : n1 ∈ S := Nat.find_spec hex
    have hn1_min : ∀ j < n1, j ∉ S := fun j hj => Nat.find_min hex hj
    have hprev_ne : ∀ j, j < n1 → rawSite d j μ ≠ (t : WithTop ℝ≥0) := by
      intro j hj hjt
      obtain ⟨hjlev, hjump, -⟩ := (rawSite_eq_coe_iff (d := d) (μ := μ) j t).1 hjt
      exact hn1_min j hj ⟨hjlev, hjump⟩
    have hraw_n1 : rawSite d n1 μ = (t : WithTop ℝ≥0) := by
      exact (rawSite_eq_coe_iff (d := d) (μ := μ) n1 t).2 ⟨hn1_mem.1, hn1_mem.2, hprev_ne⟩
    have hsite_n1 : site d n1 μ = (t : WithTop ℝ≥0) := by
      rw [hsite n1]
      exact hraw_n1
    refine ⟨n1, hsite_n1, ?_⟩
    intro m hm
    have hraw_m : rawSite d m μ = (t : WithTop ℝ≥0) := by rwa [hsite m] at hm
    rcases lt_trichotomy m n1 with hlt | heq | hgt
    · have hm_mem : m ∈ S := by
        obtain ⟨hlevm, hjumpm, -⟩ := (rawSite_eq_coe_iff (d := d) (μ := μ) m t).1 hraw_m
        exact ⟨hlevm, hjumpm⟩
      exact absurd hm_mem (hn1_min m hlt)
    · exact heq
    · have hprev_m := ((rawSite_eq_coe_iff (d := d) (μ := μ) m t).1 hraw_m).2.2
      exact absurd hraw_n1 (hprev_m n1 hgt)
  · rintro ⟨n, hn, -⟩
    exact hB n hn

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma iUnion_Ioc_mul_div (k : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    (⋃ n : ℕ, Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ markSeq d k) =
      Set.Ioo 0 t ×ˢ markSeq d k := by
  let r : ℕ → ℝ≥0 := fun n => t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
  have hrn : ∀ n, r n < t := by
    intro n
    dsimp [r]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
    simpa [mul_comm] using mul_lt_mul_of_pos_left h1 ht
  apply Set.Subset.antisymm
  · rintro ⟨s, x⟩ hs
    rcases Set.mem_iUnion.1 hs with ⟨n, ⟨⟨hs0, hsr⟩, hx⟩⟩
    exact ⟨⟨hs0, lt_of_le_of_lt hsr (hrn n)⟩, hx⟩
  · rintro ⟨s, x⟩ ⟨⟨hs0, hst⟩, hx⟩
    have hreal : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
    have hpos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / ((t : ℝ) - (s : ℝ)))
    have hN' : (s : ℝ) < (N : ℝ) * ((t : ℝ) - (s : ℝ)) := by
      rwa [div_lt_iff₀ hpos] at hN
    have hNs : (s : ℝ) < (t : ℝ) * (N : ℝ) / ((N : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hNs' : s ≤ r N := by
      dsimp [r]
      exact_mod_cast hNs.le
    exact Set.mem_iUnion.2 ⟨N, ⟨⟨hs0, hNs'⟩, hx⟩⟩

private lemma measure_Ioo_prod_eq_iSup_mul_div (μ : Measure 𝐉) (k : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    μ (Set.Ioo 0 t ×ˢ markSeq d k) =
      ⨆ n : ℕ, μ (Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ markSeq d k) := by
  rw [← iUnion_Ioc_mul_div (d := d) k ht]
  refine (show Monotone fun n : ℕ =>
    Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ markSeq d k from ?_).measure_iUnion
  intro m n hmn
  have hmono : t * (m : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) ≤
      t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hmn
    have hprod : (m : ℝ≥0) * ((n : ℝ≥0) + 1) ≤ (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by
      calc (m : ℝ≥0) * ((n : ℝ≥0) + 1) = (m : ℝ≥0) * (n : ℝ≥0) + (m : ℝ≥0) := by ring
        _ = (n : ℝ≥0) * (m : ℝ≥0) + (m : ℝ≥0) := by ring
        _ ≤ (n : ℝ≥0) * (m : ℝ≥0) + (n : ℝ≥0) := by gcongr
        _ = (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by ring
    calc t * (m : ℝ≥0) * ((n : ℝ≥0) + 1) = t * ((m : ℝ≥0) * ((n : ℝ≥0) + 1)) := by ring
      _ ≤ t * ((n : ℝ≥0) * ((m : ℝ≥0) + 1)) := mul_le_mul_of_nonneg_left hprod (zero_le : (0 : ℝ≥0) ≤ t)
      _ = t * (n : ℝ≥0) * ((m : ℝ≥0) + 1) := by ring
  exact Set.prod_mono (Set.Ioc_subset_Ioc_right hmono) subset_rfl

private lemma leftLim_markProcess_eq_measure_Ioo {μ : Measure 𝐉} (hμ : μ.IsBoundedlyFinite)
    (k : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun s : ℝ≥0 => (μ (Set.Ioc 0 s ×ˢ markSeq d k)).toReal) t =
      (μ (Set.Ioo 0 t ×ˢ markSeq d k)).toReal := by
  let f : ℝ≥0 → ℝ := fun s => (μ (Set.Ioc 0 s ×ˢ markSeq d k)).toReal
  let L : ℝ := (μ (Set.Ioo 0 t ×ˢ markSeq d k)).toReal
  have hfin : ∀ s : ℝ≥0, μ (Set.Ioc 0 s ×ˢ markSeq d k) ≠ ⊤ :=
    fun s => (measure_lt_top_Ioc_prod_markSeq μ hμ k s).ne
  have hfmono : Monotone f := by
    intro s1 s2 h12
    exact ENNReal.toReal_mono (hfin s2)
      (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right h12) subset_rfl))
  have hLfin : μ (Set.Ioo 0 t ×ˢ markSeq d k) ≠ ⊤ :=
    (hμ.measure_lt_top_of_isBounded
      ((Metric.isBounded_Ioo (0 : ℝ≥0) t).prod (markSeq_isBounded (d := d) k))).ne
  have hsup := measure_Ioo_prod_eq_iSup_mul_div μ k ht
  have hTend : Tendsto f (𝓝[<] t) (𝓝 L) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      by_cases ha0 : a < 0
      · exact Filter.Eventually.of_forall fun s => lt_of_lt_of_le ha0 ENNReal.toReal_nonneg
      · have ha0' : 0 ≤ a := le_of_not_gt ha0
        have hof : ENNReal.ofReal a < μ (Set.Ioo 0 t ×ˢ markSeq d k) := by
          rw [← ENNReal.ofReal_toReal hLfin]
          exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨ha, lt_of_le_of_lt ha0' ha⟩
        rw [hsup] at hof
        have hex : ∃ n : ℕ, ENNReal.ofReal a <
            μ (Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ markSeq d k) := by
          by_contra h
          have hle : (⨆ n : ℕ, μ (Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ
              markSeq d k)) ≤ ENNReal.ofReal a :=
            iSup_le fun n => le_of_not_gt (fun hn => h ⟨n, hn⟩)
          exact not_lt_of_ge hle hof
        obtain ⟨n, hn⟩ := hex
        have hfn : a < f (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) := by
          have hne : μ (Set.Ioc 0 (t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ×ˢ markSeq d k) ≠ ⊤ :=
            hfin _
          exact (ENNReal.ofReal_lt_iff_lt_toReal ha0' hne).1 hn
        have hrn : t * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) < t := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
          simpa [mul_comm] using mul_lt_mul_of_pos_left h1 ht
        filter_upwards [Ioo_mem_nhdsLT hrn] with s hs
        exact lt_of_lt_of_le hfn (hfmono hs.1.le)
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : s < t := hs
      have hle : μ (Set.Ioc 0 s ×ˢ markSeq d k) ≤ μ (Set.Ioo 0 t ×ˢ markSeq d k) := by
        refine measure_mono (Set.prod_mono ?_ subset_rfl)
        intro p hp
        exact ⟨hp.1, lt_of_le_of_lt hp.2 hst⟩
      exact lt_of_le_of_lt (ENNReal.toReal_mono hLfin hle) hb
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩
  exact leftLim_eq_of_tendsto hTend

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

universe u

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma pathJump_markProcess_eq_toReal {μ : Measure 𝐉} (hμ : μ.IsBoundedlyFinite)
    (hz : μ ({0} ×ˢ Set.univ) = 0) (k : ℕ) (t : ℝ≥0) :
    pathJump (fun s => (μ (Set.Ioc 0 s ×ˢ markSeq d k)).toReal) t =
      (μ ({t} ×ˢ markSeq d k)).toReal := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [pathJump_zero]
    have hsub : ({0} ×ˢ markSeq d k : Set 𝐉) ⊆ {0} ×ˢ Set.univ :=
      Set.prod_mono subset_rfl (Set.subset_univ _)
    have h0 : μ ({0} ×ˢ markSeq d k) = 0 := measure_mono_null hsub hz
    rw [h0]
    simp
  · have ht : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    rw [pathJump, leftLim_markProcess_eq_measure_Ioo hμ k ht]
    have hdec := measure_Ioc_prod_eq_measure_Ioo_prod_add_singleton μ k ht
    have hfin_ioo : μ (Set.Ioo 0 t ×ˢ markSeq d k) ≠ ⊤ :=
      (hμ.measure_lt_top_of_isBounded
        ((Metric.isBounded_Ioo (0 : ℝ≥0) t).prod (markSeq_isBounded (d := d) k))).ne
    have hfin_sing : μ ({t} ×ˢ markSeq d k) ≠ ⊤ :=
      (hμ.measure_lt_top_of_isBounded
        ((Bornology.isBounded_singleton (x := t)).prod (markSeq_isBounded (d := d) k))).ne
    rw [hdec, ENNReal.toReal_add hfin_ioo hfin_sing]
    ring

private lemma jumpPos_comp_iff_stopped_pathJump
    {Ω : Type u} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {ν : Ω → Measure 𝐉}
    (hν_marked : IsMarkedRandomMeasure ν) (hν_pred : IsPredictableMeasure 𝓕 ν)
    (ω : Ω) (k : ℕ) (τ : Ω → WithTop ℝ≥0) :
    jumpPos d k (ν ω) (τ ω) ↔
      0 < stoppedValueWithTop
        (fun t ω => pathJump (fun s => markProcess ν (markSeq d k) s ω) t)
        (fun _ => (0 : ℝ)) τ ω := by
  have hb : (ν ω).IsBoundedlyFinite := hν_marked.isBoundedlyFinite ω
  have hz : ν ω ({0} ×ˢ Set.univ) = 0 := hν_marked.measure_zero ω
  cases hτω : τ ω with
  | top =>
    simp [jumpPos, stoppedValueWithTop, hτω]
  | coe t =>
    have hjp := jumpPos_iff_of_isBoundedlyFinite (d := d) (μ := ν ω) hb hz k t
    have hsing := Kallenberg.Internal.Discounted.markProcess_singleton_eq_ofReal_pathJump
      (𝓕 := 𝓕) hν_marked hν_pred
      (markSeq_measurable (d := d) k) (markSeq_isBounded (d := d) k) t ω
    have hR : stoppedValueWithTop
        (fun t ω => pathJump (fun s => markProcess ν (markSeq d k) s ω) t)
        (fun _ => (0 : ℝ)) τ ω = pathJump (fun s => markProcess ν (markSeq d k) s ω) t := by
      simp only [stoppedValueWithTop, hτω]
      rw [WithTop.map_coe, WithTop.untopD_coe]
    rw [hR, ← hjp, hsing]
    simp [ENNReal.ofReal_pos]

private lemma isPredictableTime_levelTime_comp
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ξ ν : Ω → Measure 𝐉}
    (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (k : ℕ) (q : ℚ≥0) :
    IsPredictableTime 𝓕 P (fun ω => levelTime d k q (ν ω)) := by
  let S : ℝ≥0 → Ω → ℝ := fun t ω => markProcess ν (markSeq d k) t ω
  have hcomp := hc.isCompensator (markSeq d k) (markSeq_measurable (d := d) k)
    (markSeq_isBounded (d := d) k)
  have hS : IsStronglyPredictable 𝓕 S := hcomp.isPredictable
  have hmono : ∀ ω, Monotone fun t => S t ω := hcomp.isIncreasingProcess.mono
  have hrc : ∀ ω, IsRightContinuous fun t => S t ω := hcomp.isIncreasingProcess.isRightContinuous
  have hpred : IsPredictableTime 𝓕 P (debut {p : ℝ≥0 × Ω | (q : ℝ) ≤ S p.1 p.2}) :=
    (isPredictableTime_level hf hS hmono hrc (q : ℝ)).1
  have hEq : (fun ω => levelTime d k q (ν ω)) =
      fun ω => debut {p : ℝ≥0 × Ω | (q : ℝ) ≤ S p.1 p.2} ω := by
    funext ω
    have hset : {t : ℝ≥0 | ((q : ℝ≥0) : ℝ≥0∞) ≤ ν ω (Set.Ioc 0 t ×ˢ markSeq d k)} =
        {t : ℝ≥0 | (q : ℝ) ≤ S t ω} := by
      ext t
      have hfin : ν ω (Set.Ioc 0 t ×ˢ markSeq d k) ≠ ⊤ :=
        (measure_lt_top_Ioc_prod_markSeq (ν ω)
          (hc.isMarkedRandomMeasure.isBoundedlyFinite ω) k t).ne
      change ((q : ℝ≥0) : ℝ≥0∞) ≤ ν ω (Set.Ioc 0 t ×ˢ markSeq d k) ↔
        (q : ℝ) ≤ (ν ω (Set.Ioc 0 t ×ˢ markSeq d k)).toReal
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal hfin]
      rfl
    rw [levelTime]
    unfold debut
    change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 |
        ((q : ℝ≥0) : ℝ≥0∞) ≤ (ν ω) (Set.Ioc 0 t ×ˢ markSeq d k)}) =
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (q : ℝ) ≤ S t ω})
    rw [hset]
  rw [hEq]
  exact hpred

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

universe u

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma rawSite_eq_top_or_levelTime (n : ℕ) {μ : Measure 𝐉} :
    rawSite d n μ = ⊤ ∨
      rawSite d n μ = levelTime d (indexNat n).1 (indexNat n).2 μ := by
  rw [rawSite_eq]
  by_cases hP : jumpPos d (indexNat n).1 μ (levelTime d (indexNat n).1 (indexNat n).2 μ) ∧
      ∀ j, (hj : j < n) → rawSite d j μ ≠ levelTime d (indexNat n).1 (indexNat n).2 μ
  · rw [ite_eq_left hP]
    exact Or.inr rfl
  · rw [ite_eq_right hP]
    exact Or.inl rfl

end

end Kallenberg.Internal.Semimartingales.AtomLevels

namespace Kallenberg.Internal.Semimartingales.AtomLevels

open Classical

noncomputable section

universe u

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- For a compensator measure `ν` of a marked point process, the accepted sites are predictable
times, and the compensator has mass at most `1` at every time. -/
theorem times {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {ξ ν : Ω → Measure 𝐉}
    (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) :
    (∀ n, IsPredictableTime 𝓕 P (fun ω ↦ site d n (ν ω))) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1 := by
  have hν_marked : IsMarkedRandomMeasure ν := hc.isMarkedRandomMeasure
  have hν_pred : IsPredictableMeasure 𝓕 ν :=
    fun B hB hBbd => (hc.isCompensator B hB hBbd).isPredictable
  have hsite_raw : ∀ n ω, site d n (ν ω) = rawSite d n (ν ω) := fun n ω =>
    site_eq_rawSite_of_valid (hν_marked.isBoundedlyFinite ω) (hν_marked.measure_zero ω) n
  have hpred_site : ∀ n, IsPredictableTime 𝓕 P (fun ω ↦ site d n (ν ω)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let τ : Ω → WithTop ℝ≥0 := fun ω => levelTime d (indexNat n).1 (indexNat n).2 (ν ω)
      have hτpred : IsPredictableTime 𝓕 P τ :=
        isPredictableTime_levelTime_comp hf hc (indexNat n).1 (indexNat n).2
      have hτstop : IsStoppingTime 𝓕 τ := isStoppingTime_of_isPredictableTime hf hτpred
      let σ : ℕ → Ω → WithTop ℝ≥0 := fun j ω => site d j (ν ω)
      let G : ℕ → Set (ℝ≥0 × Ω) := fun j => timeGraph (σ j)
      let V : ℕ → ℝ≥0 → Ω → ℝ := fun j t ω => (G j).indicator (fun _ => (1 : ℝ)) (t, ω)
      let J : ℝ≥0 → Ω → ℝ := fun t ω =>
        pathJump (fun s => markProcess ν (markSeq d (indexNat n).1) s ω) t
      have hJmeas : Measurable[𝓕.predictable] (Function.uncurry J) :=
        Kallenberg.Internal.Discounted.measurable_pathJump_markProcess (𝓕 := 𝓕) hν_marked hν_pred
          (markSeq_measurable (d := d) (indexNat n).1) (markSeq_isBounded (d := d) (indexNat n).1)
      have hJstopped := measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕) hJmeas hτstop (0 : ℝ)
      have hJtest : MeasurableSet[𝓕.strictPast τ]
          {ω | 0 < stoppedValueWithTop J (fun _ => (0 : ℝ)) τ ω} :=
        hJstopped measurableSet_Ioi
      have hVtest : ∀ j, j < n → MeasurableSet[𝓕.strictPast τ]
          {ω | stoppedValueWithTop (V j) (fun _ => (0 : ℝ)) τ ω = 0} := by
        intro j hj
        have hGmeas : MeasurableSet[𝓕.predictable] (G j) :=
          measurableSet_predictable_timeGraph hf (ih j hj)
        have hVmeas : Measurable[𝓕.predictable] (Function.uncurry (V j)) := by
          have hE : Function.uncurry (V j) = (G j).indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) := by
            funext p
            rcases p with ⟨t, ω⟩
            rfl
          rw [hE]
          exact Measurable.indicator (m := 𝓕.predictable) measurable_const hGmeas
        have hstopped := measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕) hVmeas hτstop (0 : ℝ)
        exact hstopped (measurableSet_singleton 0)
      let A : Set Ω := {ω | 0 < stoppedValueWithTop J (fun _ => (0 : ℝ)) τ ω} ∩
        ⋂ j : ℕ, ⋂ (_ : j < n),
          {ω | stoppedValueWithTop (V j) (fun _ => (0 : ℝ)) τ ω = 0}
      have hAmeas : MeasurableSet[𝓕.strictPast τ] A := by
        refine hJtest.inter ?_
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => hVtest j hj
      have hrestrict : IsPredictableTime 𝓕 P (restrictTime τ A) :=
        isPredictableTime_restrictTime hf hτpred hAmeas
      have hEqFun : (fun ω => site d n (ν ω)) = restrictTime τ A := by
        funext ω
        by_cases htop : τ ω = ⊤
        · have hraw_top : rawSite d n (ν ω) = ⊤ := by
            rcases rawSite_eq_top_or_levelTime (d := d) (μ := ν ω) n with h | h
            · exact h
            · rw [h]
              exact (by simpa [τ] using htop)
          rw [hsite_raw n ω, hraw_top]
          by_cases hωA : ω ∈ A
          · rw [restrictTime, ite_eq_left hωA, htop]
          · rw [restrictTime, ite_eq_right hωA]
        · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
          have hτω : τ ω = (t : WithTop ℝ≥0) := ht.symm
          have hVzero : ∀ j, stoppedValueWithTop (V j) (fun _ => (0 : ℝ)) τ ω = 0 ↔
              site d j (ν ω) ≠ (t : WithTop ℝ≥0) := by
            intro j
            have hstop_eq : stoppedValueWithTop (V j) (fun _ => (0 : ℝ)) τ ω = V j t ω := by
              simp only [stoppedValueWithTop, hτω]
              rw [WithTop.map_coe, WithTop.untopD_coe]
            rw [hstop_eq]
            have hVval : V j t ω = if (t, ω) ∈ G j then (1 : ℝ) else 0 := by
              simp only [V, Set.indicator_apply]
            rw [hVval]
            by_cases hmem : (t, ω) ∈ G j
            · have hσ : site d j (ν ω) = (t : WithTop ℝ≥0) := hmem
              rw [ite_eq_left hmem]
              exact iff_of_false (by norm_num) (fun hne => hne hσ)
            · have hσ : site d j (ν ω) ≠ (t : WithTop ℝ≥0) := hmem
              rw [ite_eq_right hmem]
              exact iff_of_true rfl hσ
          have hmemA : ω ∈ A ↔ (0 < stoppedValueWithTop J (fun _ => (0 : ℝ)) τ ω ∧
              ∀ j, j < n → stoppedValueWithTop (V j) (fun _ => (0 : ℝ)) τ ω = 0) := by
            simp [A, Set.mem_iInter]
          have hsite_iff : site d n (ν ω) = (t : WithTop ℝ≥0) ↔ ω ∈ A := by
            rw [site_eq_coe_iff (hν_marked.isBoundedlyFinite ω) (hν_marked.measure_zero ω) n t]
            rw [hmemA]
            constructor
            · rintro ⟨-, hjp, hprev⟩
              refine ⟨?_, fun j hj => (hVzero j).2 (hprev j hj)⟩
              have hjpτ : jumpPos d (indexNat n).1 (ν ω) (τ ω) := by
                simpa [τ, hτω] using hjp
              exact (jumpPos_comp_iff_stopped_pathJump (d := d) hν_marked hν_pred ω
                (indexNat n).1 τ).1 hjpτ
            · rintro ⟨hJpos, hVall⟩
              refine ⟨by simpa [τ] using hτω, ?_, fun j hj => (hVzero j).1 (hVall j hj)⟩
              have hjpτ := (jumpPos_comp_iff_stopped_pathJump (d := d) hν_marked hν_pred ω
                (indexNat n).1 τ).2 hJpos
              simpa [τ, hτω] using hjpτ
          have hsite_or : site d n (ν ω) = ⊤ ∨ site d n (ν ω) = τ ω := by
            rcases rawSite_eq_top_or_levelTime (d := d) (μ := ν ω) n with h | h
            · rw [hsite_raw n ω, h]
              exact Or.inl rfl
            · rw [hsite_raw n ω, h]
              exact Or.inr rfl
          by_cases hωA : ω ∈ A
          · have hsite_t : site d n (ν ω) = (t : WithTop ℝ≥0) := hsite_iff.2 hωA
            rw [hsite_t, restrictTime, ite_eq_left hωA, hτω]
          · have hsite_top : site d n (ν ω) = ⊤ := by
              rcases hsite_or with h | h
              · exact h
              · exfalso
                have hsite_t : site d n (ν ω) = (t : WithTop ℝ≥0) := by rw [h, hτω]
                exact hωA (hsite_iff.1 hsite_t)
            rw [hsite_top, restrictTime, ite_eq_right hωA]
      rwa [hEqFun]
  refine ⟨hpred_site, ?_⟩
  have hle_each : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ markSeq d k) ≤ 1 := by
    intro k
    let Bk := markSeq d k
    have hBk : MeasurableSet Bk := markSeq_measurable (d := d) k
    have hBb : Bornology.IsBounded Bk := markSeq_isBounded (d := d) k
    have hcomp := hc.isCompensator Bk hBk hBb
    let B : ℝ≥0 → Ω → ℝ := fun t ω => markProcess ν Bk t ω
    let N : ℝ≥0 → Ω → ℝ := fun t ω => B t ω - markProcess ξ Bk t ω
    have hBpred : IsStronglyPredictable 𝓕 B := hcomp.isPredictable
    have hBcad : ∀ ω, IsCadlag fun t => B t ω := fun ω =>
      Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous
        (hcomp.isIncreasingProcess.mono ω) (hcomp.isIncreasingProcess.isRightContinuous ω)
    have hξcad : ∀ᵐ ω ∂P, IsCadlag fun t => markProcess ξ Bk t ω := by
      filter_upwards [hp.ae_isBoundedlyFinite, hcomp.isRightContinuous] with ω hbf hrc
      refine Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous ?_ hrc
      intro a b hab
      exact ENNReal.toReal_mono
        ((hbf.measure_lt_top_of_isBounded (isBounded_Ioc_prod_markSeq (d := d) k b)).ne)
        (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hab) subset_rfl))
    have hN : IsLocalMartingale 𝓕 P N := by
      have hneg := IsLocalMartingale.neg hcomp.isLocalMartingale
      refine IsLocalMartingale.congr_indistinguishable hf hneg ?_
      exact Filter.Eventually.of_forall fun ω t => by
        dsimp [N, B]
        ring
    have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => N t ω := by
      filter_upwards [hcomp.isRightContinuous] with ω hξrc
      exact (hcomp.isIncreasingProcess.isRightContinuous ω).fun_sub hξrc
    have hNcad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω :=
      ae_isCadlag_of_isLocalMartingale hN hNrc
    have hξleq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s => markProcess ξ Bk s ω) t ≤ 1 := by
      filter_upwards [hp.ae_isBoundedlyFinite, hp.ae_le_one] with ω hbf hle
      intro t
      have hzω : ξ ω ({0} ×ˢ Set.univ) = 0 := hc.source.measure_zero ω
      have hpath := pathJump_markProcess_eq_toReal (d := d) hbf hzω k t
      have hpath' : pathJump (fun s => markProcess ξ Bk s ω) t =
          (ξ ω ({t} ×ˢ markSeq d k)).toReal := by
        simpa [Bk, markProcess] using hpath
      rw [hpath']
      have hsub : ξ ω ({t} ×ˢ markSeq d k) ≤ ξ ω ({t} ×ˢ Set.univ) :=
        measure_mono (Set.prod_mono subset_rfl (Set.subset_univ _))
      have hle1 : ξ ω ({t} ×ˢ markSeq d k) ≤ 1 := le_trans hsub (hle t)
      have hto := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hle1
      simpa using hto
    have hleν : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s => markProcess ν Bk s ω) t ≤ 1 := by
      refine ae_forall_pathJump_le_of_isStronglyPredictable hf hBpred hBcad hN hNcad
        (d := (1 : ℝ)) (by norm_num) ?_
      filter_upwards [hξcad, hξleq] with ω hξc hξle
      intro t
      have hNpath : pathJump (fun s => N s ω) t =
          pathJump (fun s => B s ω) t - pathJump (fun s => markProcess ξ Bk s ω) t :=
        pathJump_sub_of_isCadlag (hBcad ω) hξc t
      rw [hNpath]
      linarith [hξle t]
    filter_upwards [hleν] with ω hω t
    have hsing := Kallenberg.Internal.Discounted.markProcess_singleton_eq_ofReal_pathJump
      (𝓕 := 𝓕) hν_marked hν_pred hBk hBb t ω
    rw [hsing]
    calc ENNReal.ofReal (pathJump (fun s => markProcess ν Bk s ω) t)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hω t)
      _ = 1 := by simp
  filter_upwards [ae_all_iff.2 hle_each] with ω hω t
  have hunion : (⋃ k : ℕ, ({t} ×ˢ markSeq d k : Set 𝐉)) = ({t} ×ˢ Set.univ : Set 𝐉) := by
    ext ⟨s, x⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨k, hs, _⟩
      exact hs
    · rintro hs
      have hx : x ∈ ⋃ k, markSeq d k := by
        rw [markSeq_iUnion]
        exact Set.mem_univ x
      rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
      exact ⟨k, hs, hk⟩
  have hsup : ν ω ({t} ×ˢ Set.univ) = ⨆ k, ν ω ({t} ×ˢ markSeq d k) := by
    rw [← hunion]
    exact (show Monotone fun k : ℕ => ({t} ×ˢ markSeq d k : Set 𝐉) from fun m n hmn =>
      Set.prod_mono subset_rfl (markSeq_monotone hmn)).measure_iUnion
  rw [hsup]
  exact iSup_le fun k => hω k t

end

end Kallenberg.Internal.Semimartingales.AtomLevels
