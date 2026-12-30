/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
import all Kallenberg.Internal.LocalTime.GapPaths
import all Kallenberg.Internal.LocalTime.LastReturn

/-! # Auxiliary results: Stopped independent waits and marks

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LongExcursionRows`.

The method: the observed sequence of the pairs (waiting time, excursion), continued by the value
`inl ()` after the last one, satisfies a one-step recursion by regeneration at the end of the first
long gap. An i.i.d. sequence of pairs, cut after its first infinite excursion, satisfies the same
recursion. The recursion determines the probabilities of all cylinders, hence the law, and the
coupling follows by an extension of the probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

universe u v

/-! ### Laws of stopped sequences -/

section StoppedSequences

variable {E : Type*}

open Classical in
/-- The sequence `e` cut after its first term in the set `D`: the terms up to this one are kept, the
later ones are replaced by `inl ()`. -/
private noncomputable def stopAfter (D : Set E) (e : ℕ → E) (n : ℕ) : Unit ⊕ E :=
  if ∀ j < n, e j ∉ D then Sum.inr (e n) else Sum.inl ()

/-- The first term of a sequence is always kept. -/
private lemma stopAfter_zero (D : Set E) (e : ℕ → E) : stopAfter D e 0 = Sum.inr (e 0) := by
  simp [stopAfter]

/-- If the first term is in `D`, all later terms are removed. -/
private lemma stopAfter_succ_of_mem {D : Set E} {e : ℕ → E} (h : e 0 ∈ D) (n : ℕ) : stopAfter D e (n + 1) = Sum.inl () :=
  ite_eq_right fun h1 ↦ h1 0 n.succ_pos h

/-- If the first term is not in `D`, the later terms are those of the shifted sequence, cut in the
same way. -/
private lemma stopAfter_succ_of_notMem {D : Set E} {e : ℕ → E} (h : e 0 ∉ D) (n : ℕ) :
    stopAfter D e (n + 1) = stopAfter D (fun k ↦ e (k + 1)) n := by
  have hiff : (∀ j < n + 1, e j ∉ D) ↔ ∀ j < n, e (j + 1) ∉ D := by
    refine ⟨fun h1 j hj ↦ h1 (j + 1) (Nat.succ_lt_succ hj), fun h1 j hj ↦ ?_⟩
    cases j with
    | zero => exact h
    | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hj)
  unfold stopAfter
  by_cases h1 : ∀ j < n, e (j + 1) ∉ D
  · rw [ite_eq_left (hiff.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (hiff.not.2 h1), ite_eq_right h1]

variable [MeasurableSpace E]

/-- Cutting a sequence after its first term in a measurable set is a measurable operation. -/
private lemma measurable_stopAfter {D : Set E} (hD : MeasurableSet D) : Measurable (stopAfter D) := by
  classical
  refine measurable_pi_iff.2 fun n ↦ ?_
  refine Measurable.ite ?_ (measurable_inr.comp (measurable_pi_apply n)) measurable_const
  have hset : {e : ℕ → E | ∀ j < n, e j ∉ D} = ⋂ j : ℕ, ⋂ _ : j < n, (fun e : ℕ → E ↦ e j) ⁻¹' Dᶜ := by
    ext e
    simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurable_pi_apply j hD.compl

/-- Two probability measures on sequences are equal if they agree on the boxes in the first
coordinates. -/
private lemma ext_of_prefix {ν₁ ν₂ : Measure (ℕ → E)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ (n : ℕ) (A : ℕ → Set E), (∀ i, MeasurableSet (A i)) →
      ν₁ {w | ∀ i < n, w i ∈ A i} = ν₂ {w | ∀ i < n, w i ∈ A i}) : ν₁ = ν₂ := by
  classical
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_ (by simp)
  rintro _ ⟨s, t, ht, rfl⟩
  have hset : (s : Set ℕ).pi t = {w | ∀ i < s.sup id + 1, w i ∈ if i ∈ s then t i else Set.univ} := by
    ext w
    refine ⟨fun hw i _ ↦ ?_, fun hw i hi ↦ ?_⟩
    · by_cases hi : i ∈ s
      · rw [ite_eq_left hi]
        exact hw i hi
      · rw [ite_eq_right hi]
        exact Set.mem_univ _
    · have h1 := hw i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      rwa [ite_eq_left (Finset.mem_coe.1 hi)] at h1
  rw [hset]
  refine h _ _ fun i ↦ ?_
  split_ifs with hi
  · exact ht i (Set.mem_univ i)
  · exact MeasurableSet.univ

omit [MeasurableSpace E] in
/-- A box in the first `n + 1` coordinates is a condition on the head and a box for the tail. -/
private lemma prefix_succ (n : ℕ) (A : ℕ → Set E) :
    {w : ℕ → E | ∀ i < n + 1, w i ∈ A i} =
      {w | w 0 ∈ A 0 ∧ (fun k ↦ w (k + 1)) ∈ {w : ℕ → E | ∀ i < n, w i ∈ A (i + 1)}} := by
  ext w
  refine ⟨fun hw ↦ ⟨hw 0 n.succ_pos, fun i hi ↦ hw (i + 1) (Nat.succ_lt_succ hi)⟩, fun hw i hi ↦ ?_⟩
  cases i with
  | zero => exact hw.1
  | succ i => exact hw.2 i (Nat.lt_of_succ_lt_succ hi)

/-- A box in the first coordinates is measurable. -/
private lemma measurableSet_prefix (n : ℕ) {A : ℕ → Set E} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {w : ℕ → E | ∀ i < n, w i ∈ A i} := by
  have hset : {w : ℕ → E | ∀ i < n, w i ∈ A i} = ⋂ j : ℕ, ⋂ _ : j < n, (fun e : ℕ → E ↦ e j) ⁻¹' A j := by
    ext e
    simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurable_pi_apply j (hA j)

/-- The sequence with a given head and a given tail. -/
private def consSeq (p : E × (ℕ → E)) : ℕ → E
  | 0 => p.1
  | n + 1 => p.2 n

/-- Adding a head to a sequence is measurable. -/
private lemma measurable_consSeq : Measurable (consSeq (E := E)) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- In an i.i.d. sequence the head is independent of the tail, which has the law of the whole
sequence. -/
private lemma map_consSeq_prod :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map consSeq = Measure.infinitePi fun _ : ℕ ↦ μ := by
  have hprob : IsProbabilityMeasure ((μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map consSeq) :=
    (Measure.isProbabilityMeasure_map_iff measurable_consSeq.aemeasurable).2 inferInstance
  have hbox : ∀ (n : ℕ) (A : ℕ → Set E), (∀ i, MeasurableSet (A i)) →
      (Measure.infinitePi fun _ : ℕ ↦ μ) {w | ∀ i < n, w i ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
    intro n A hA
    rw [← Measure.infinitePi_pi (fun _ : ℕ ↦ μ) fun i _ ↦ hA i]
    congr 1
    ext w
    simp [Set.mem_pi]
  refine ext_of_prefix fun n A hA ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Measure.map_apply measurable_consSeq (measurableSet_prefix _ hA), hbox _ _ hA, prefix_succ]
    have hset : consSeq ⁻¹' {w : ℕ → E | w 0 ∈ A 0 ∧ (fun k ↦ w (k + 1)) ∈ {w : ℕ → E | ∀ i < n, w i ∈ A (i + 1)}} =
        A 0 ×ˢ {w : ℕ → E | ∀ i < n, w i ∈ A (i + 1)} := rfl
    rw [hset, Measure.prod_prod, hbox _ _ fun i ↦ hA (i + 1), Finset.prod_range_succ', mul_comm]

/-- The one-step recursion for the law `ν` of a sequence with values in `Unit ⊕ E`: if the first
term is in `D`, the later terms are all `inl ()`, and if it is not in `D`, the later terms are
independent of it and have the law `ν`. -/
private def IsStoppedLaw (D : Set E) (ν : Measure (ℕ → Unit ⊕ E)) : Prop :=
  ∀ (A : Set (Unit ⊕ E)) (B : Set (ℕ → Unit ⊕ E)), MeasurableSet A → MeasurableSet B →
    ν {w | w 0 ∈ A ∧ (fun n ↦ w (n + 1)) ∈ B} =
      μ (Sum.inr ⁻¹' A ∩ D) * B.indicator 1 (fun _ ↦ Sum.inl ()) + μ (Sum.inr ⁻¹' A ∩ Dᶜ) * ν B

variable {μ}

omit [IsProbabilityMeasure μ] in
/-- The one-step recursion has at most one solution. -/
private lemma IsStoppedLaw.unique {D : Set E} {ν₁ ν₂ : Measure (ℕ → Unit ⊕ E)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : IsStoppedLaw μ D ν₁) (h₂ : IsStoppedLaw μ D ν₂) : ν₁ = ν₂ := by
  refine ext_of_prefix fun n ↦ ?_
  induction n with
  | zero => intro A _; simp
  | succ n ih =>
    intro A hA
    rw [prefix_succ, h₁ _ _ (hA 0) (measurableSet_prefix n fun i ↦ hA (i + 1)),
      h₂ _ _ (hA 0) (measurableSet_prefix n fun i ↦ hA (i + 1)), ih _ fun i ↦ hA (i + 1)]

/-- An i.i.d. sequence cut after its first term in `D` satisfies the one-step recursion. -/
private lemma isStoppedLaw_map_stopAfter {D : Set E} (hD : MeasurableSet D) :
    IsStoppedLaw μ D ((Measure.infinitePi fun _ : ℕ ↦ μ).map (stopAfter D)) := by
  classical
  intro A B hA hB
  have hm := measurable_stopAfter hD
  have hAB : MeasurableSet {w : ℕ → Unit ⊕ E | w 0 ∈ A ∧ (fun n ↦ w (n + 1)) ∈ B} :=
    (measurable_pi_apply 0 hA).inter ((measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)) hB)
  have hA' : MeasurableSet (Sum.inr ⁻¹' A : Set E) := measurable_inr hA
  rw [Measure.map_apply hm hAB, Measure.map_apply hm hB]
  conv_lhs => rw [← map_consSeq_prod μ]
  rw [Measure.map_apply measurable_consSeq (hm hAB)]
  have hset : consSeq ⁻¹' (stopAfter D ⁻¹' {w : ℕ → Unit ⊕ E | w 0 ∈ A ∧ (fun n ↦ w (n + 1)) ∈ B}) =
      ((Sum.inr ⁻¹' A ∩ D) ×ˢ {_e : ℕ → E | (fun _ : ℕ ↦ (Sum.inl () : Unit ⊕ E)) ∈ B}) ∪
        ((Sum.inr ⁻¹' A ∩ Dᶜ) ×ˢ (stopAfter D ⁻¹' B)) := by
    ext ⟨x, e⟩
    have h0 : stopAfter D (consSeq (x, e)) 0 = Sum.inr x := stopAfter_zero _ _
    by_cases hx : x ∈ D
    · have h1 : (fun n ↦ stopAfter D (consSeq (x, e)) (n + 1)) = fun _ ↦ Sum.inl () :=
        funext fun n ↦ stopAfter_succ_of_mem (e := consSeq (x, e)) hx n
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_inter_iff, Set.mem_compl_iff, h0, h1, hx,
        not_true_eq_false, and_true, and_false, false_and, or_false]
    · have h1 : (fun n ↦ stopAfter D (consSeq (x, e)) (n + 1)) = stopAfter D e :=
        funext fun n ↦ stopAfter_succ_of_notMem (e := consSeq (x, e)) hx n
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_inter_iff, Set.mem_compl_iff, h0, h1, hx,
        not_false_eq_true, and_true, and_false, false_and, false_or]
  have hdisj : Disjoint ((Sum.inr ⁻¹' A ∩ D) ×ˢ {_e : ℕ → E | (fun _ : ℕ ↦ (Sum.inl () : Unit ⊕ E)) ∈ B})
      ((Sum.inr ⁻¹' A ∩ Dᶜ) ×ˢ (stopAfter D ⁻¹' B)) :=
    Set.disjoint_left.2 fun p h1 h2 ↦ h2.1.2 h1.1.2
  rw [hset, measure_union hdisj ((hA'.inter hD.compl).prod (hm hB)), Measure.prod_prod, Measure.prod_prod]
  congr 2
  by_cases hB0 : (fun _ : ℕ ↦ (Sum.inl () : Unit ⊕ E)) ∈ B
  · simp [hB0]
  · simp [hB0]

end StoppedSequences

/-- Adding a point to a standard Borel space gives a standard Borel space. -/
private lemma standardBorelSpace_unit_sum {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] : StandardBorelSpace (Unit ⊕ E) := by
  let := upgradeStandardBorel E
  have h1 : BorelSpace (Unit ⊕ E) := Kallenberg.Internal.VagueConvergence.borelSpace_sum
  have h2 : PolishSpace (Unit ⊕ E) := inferInstance
  infer_instance

/-! ### Waiting times and marks -/

section Marks

variable {S : Type v} [TopologicalSpace S]

/-- The right end of the gap number `n - 1` among the gaps of the visits of `x` to `a` that are
longer than `h`, as a real number, and `0` if `n = 0`. It is meant for the case where the gap number
`n` exists; then this right end is finite. -/
noncomputable def StoppedMarks.previousEnd (a : S) (h : ℝ≥0) : ℕ → CadlagPath S → ℝ
  | 0, _ => 0
  | n + 1, x => (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal).toReal

/-- The waiting time before the excursion number `n` of `x` from `a` among those longer than `h`:
its left end minus the right end of the previous one, and its left end if `n = 0`. It is meant for
the case where this excursion exists. -/
noncomputable def StoppedMarks.wait (a : S) (h : ℝ≥0) (n : ℕ) (x : CadlagPath S) : ℝ :=
  (nthLongGapStart (x.timesAt a) h n).toReal - StoppedMarks.previousEnd a h n x

open Classical in
/-- The sequence `y` of excursion paths cut after its first path of infinite lifetime: the index `n`
is kept, with the value `inr (y n)`, if and only if the lifetimes of `y 0, …, y (n - 1)` are all
finite; otherwise its value is `inl ()`. -/
noncomputable def StoppedMarks.pad (a : S) (y : ℕ → CadlagPath S) (n : ℕ) : Unit ⊕ CadlagPath S :=
  if ∀ j < n, lifetime a (y j) ≠ ⊤ then Sum.inr (y n) else Sum.inl ()

/-- The waiting time and the excursion of a given rank. -/
private noncomputable def pairAt (a : S) (h : ℝ≥0) (n : ℕ) (x : CadlagPath S) : ℝ × CadlagPath S :=
  (StoppedMarks.wait a h n x, x.nthLongExcursion a h n)

open Classical in
/-- The sequence of the pairs of the existing ranks, continued by `inl ()`. -/
private noncomputable def observed (a : S) (h : ℝ≥0) (x : CadlagPath S) (n : ℕ) : Unit ⊕ (ℝ × CadlagPath S) :=
  if nthLongGapStart (x.timesAt a) h n ≠ ⊤ then Sum.inr (pairAt a h n x) else Sum.inl ()

/-- The pairs with an excursion of infinite lifetime. -/
private def killing (a : S) : Set (ℝ × CadlagPath S) := {p | lifetime a p.2 = ⊤}

variable {a : S} {x : CadlagPath S} {h : ℝ≥0}

/-- The long gaps of a path that start before the end of the first one: only the first one. -/
private lemma longGapStarts_inter_Iio {s u : ℝ≥0} (hs : nthLongGapStart (x.timesAt a) h 0 = s) (hu : gapEnd (x.timesAt a) s = u) :
    ∀ t ∈ longGapStarts (x.timesAt a) h, t < u → t = s := by
  obtain ⟨-, hs0⟩ := GapRanks.nth_eq_coe_iff.1 hs
  rw [Nat.cast_zero, Set.encard_eq_zero] at hs0
  intro t ht htu
  rcases lt_trichotomy t s with h1 | h1 | h1
  · exact absurd (show t ∈ longGapStarts (x.timesAt a) h ∩ Set.Iio s from ⟨ht, h1⟩) (hs0 ▸ Set.notMem_empty t)
  · exact h1
  · have h2 := gapEnd_le_of_mem_closure h1 ht.1.1
    rw [hu] at h2
    exact absurd htu (not_lt.2 (ENNReal.coe_le_coe.1 h2))

/-- Regeneration of the ranks: after the end `u` of the first long gap, the long gap number `n + 1`
is the long gap number `n` of the path shifted by `u`. -/
private lemma nth_succ_eq_add_shift {s u : ℝ≥0} (hs : nthLongGapStart (x.timesAt a) h 0 = s)
    (hu : gapEnd (x.timesAt a) s = u) (hxu : x.1 u = a) (n : ℕ) :
    nthLongGapStart (x.timesAt a) h (n + 1) = u + nthLongGapStart ((x.shift u).timesAt a) h n := by
  have hsh := shift_gaps hxu
  have hsl := (GapRanks.nth_eq_coe_iff.1 hs).1
  have hsu : s < u := by
    have h1 := hsl.1.2
    rw [hu] at h1
    exact ENNReal.coe_lt_coe.1 h1
  have hbefore := longGapStarts_inter_Iio hs hu
  have hlong : ∀ r : ℝ≥0, r ∈ longGapStarts ((x.shift u).timesAt a) h ↔ u + r ∈ longGapStarts (x.timesAt a) h := by
    intro r
    refine and_congr_right_iff.2 (fun _ ↦ Iff.rfl) |>.trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hsh.2.1 r).1 h1, ?_⟩
      rw [(hsh.2.2.1 r h1).1, ENNReal.coe_add, add_assoc]
      exact ENNReal.add_lt_add_left ENNReal.coe_ne_top h2
    · rintro ⟨h1, h2⟩
      have h1' := (hsh.2.1 r).2 h1
      refine ⟨h1', ?_⟩
      rw [(hsh.2.2.1 r h1').1, ENNReal.coe_add, add_assoc] at h2
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 h2
  have hset : ∀ r : ℝ≥0, longGapStarts (x.timesAt a) h ∩ Set.Iio (u + r) =
      insert s ((fun v ↦ u + v) '' (longGapStarts ((x.shift u).timesAt a) h ∩ Set.Iio r)) := by
    intro r
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      by_cases htu : t < u
      · exact Or.inl (hbefore t h1 htu)
      · have h3 : u + (t - u) = t := add_tsub_cancel_of_le (not_lt.1 htu)
        refine Or.inr ⟨t - u, ⟨(hlong _).2 (by rwa [h3]), ?_⟩, h3⟩
        have h4 : u + (t - u) < u + r := by rw [h3]; exact h2
        exact lt_of_add_lt_add_left h4
    · rintro (rfl | ⟨v, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨hsl, hsu.trans_le le_self_add⟩
      · exact ⟨(hlong v).1 h1, add_lt_add_right (Set.mem_Iio.1 h2) u⟩
  have hcard : ∀ r : ℝ≥0, (longGapStarts (x.timesAt a) h ∩ Set.Iio (u + r)).encard =
      (longGapStarts ((x.shift u).timesAt a) h ∩ Set.Iio r).encard + 1 := by
    intro r
    rw [hset, Set.encard_insert_of_notMem, (add_right_injective u).encard_image]
    rintro ⟨v, -, hv⟩
    exact absurd (hv ▸ le_self_add : u ≤ s) (not_le.2 hsu)
  have hiff : ∀ r : ℝ≥0, nthLongGapStart (x.timesAt a) h (n + 1) = ((u + r : ℝ≥0) : ℝ≥0∞) ↔
      nthLongGapStart ((x.shift u).timesAt a) h n = r := by
    intro r
    rw [GapRanks.nth_eq_coe_iff, GapRanks.nth_eq_coe_iff, hlong, hcard, Nat.cast_add, Nat.cast_one]
    exact and_congr_right fun _ ↦ (ENat.add_left_injective_of_ne_top ENat.one_ne_top).eq_iff
  rcases eq_or_ne (nthLongGapStart ((x.shift u).timesAt a) h n) ⊤ with htop | hne
  · rw [htop, add_top]
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = nthLongGapStart (x.timesAt a) h (n + 1) := ⟨_, ENNReal.coe_toNNReal hne⟩
    obtain ⟨h1, h2⟩ := GapRanks.nth_eq_coe_iff.1 ht.symm
    by_cases htu : t < u
    · have h3 := hbefore t h1 htu
      rw [h3, (GapRanks.nth_eq_coe_iff.1 hs).2] at h2
      exact absurd (Nat.cast_injective h2) (Nat.succ_ne_zero n).symm
    · have h3 : u + (t - u) = t := add_tsub_cancel_of_le (not_lt.1 htu)
      have h4 := (hiff (t - u)).1 (by rw [h3]; exact ht.symm)
      rw [htop] at h4
      exact ENNReal.coe_ne_top h4.symm
  · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = nthLongGapStart ((x.shift u).timesAt a) h n := ⟨_, ENNReal.coe_toNNReal hne⟩
    rw [← hr, (hiff r).2 hr.symm, ENNReal.coe_add]

/-- Regeneration of the observations: if the first long gap ends at the time `u`, the later
observations are those of the path shifted by `u`. -/
private lemma observed_succ {s u : ℝ≥0} (hloc : ∀ t : ℝ≥0, (longGapStarts (x.timesAt a) h ∩ Set.Iic t).Finite)
    (hs : nthLongGapStart (x.timesAt a) h 0 = s) (hu : gapEnd (x.timesAt a) s = u) (hxu : x.1 u = a) (n : ℕ) :
    observed a h x (n + 1) = observed a h (x.shift u) n := by
  have hnth := nth_succ_eq_add_shift hs hu hxu
  have hsh := shift_gaps hxu
  by_cases hne : nthLongGapStart ((x.shift u).timesAt a) h n = ⊤
  · have h1 : nthLongGapStart (x.timesAt a) h (n + 1) = ⊤ := by rw [hnth, hne, add_top]
    unfold observed
    rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 hne)]
  have h1 : nthLongGapStart (x.timesAt a) h (n + 1) ≠ ⊤ := by
    rw [hnth]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hne⟩
  unfold observed
  rw [ite_eq_left h1, ite_eq_left hne]
  have hstart : ∀ k, nthLongGapStart ((x.shift u).timesAt a) h k ≠ ⊤ →
      (nthLongGapStart ((x.shift u).timesAt a) h k).toNNReal ∈ gapStarts ((x.shift u).timesAt a) ∧
        (nthLongGapStart (x.timesAt a) h (k + 1)).toNNReal = u + (nthLongGapStart ((x.shift u).timesAt a) h k).toNNReal := by
    intro k hk
    refine ⟨(GapRanks.nth_eq_coe_iff.1 (ENNReal.coe_toNNReal hk).symm).1.1, ?_⟩
    rw [hnth, ENNReal.toNNReal_add ENNReal.coe_ne_top hk, ENNReal.toNNReal_coe]
  have hmark : x.nthLongExcursion a h (n + 1) = (x.shift u).nthLongExcursion a h n := by
    unfold CadlagPath.nthLongExcursion
    rw [(hstart n hne).2]
    exact (hsh.2.2.1 _ (hstart n hne).1).2
  have hprev : StoppedMarks.previousEnd a h (n + 1) x = u + StoppedMarks.previousEnd a h n (x.shift u) := by
    cases n with
    | zero =>
      change (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h 0).toNNReal).toReal = u + 0
      rw [hs, ENNReal.toNNReal_coe, hu, ENNReal.coe_toReal, add_zero]
    | succ k =>
      have h2 := GapRanks.nth_lt_succ hloc h1
      have h3 : nthLongGapStart ((x.shift u).timesAt a) h k ≠ ⊤ := by
        intro h4
        rw [hnth k, h4, add_top] at h2
        exact not_top_lt h2
      have h5 : nthLongGapStart ((x.shift u).timesAt a) h k < nthLongGapStart ((x.shift u).timesAt a) h (k + 1) := by
        rw [hnth k, hnth (k + 1)] at h2
        exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 h2
      have h6 : (nthLongGapStart ((x.shift u).timesAt a) h k).toNNReal < (nthLongGapStart ((x.shift u).timesAt a) h (k + 1)).toNNReal :=
        (ENNReal.toNNReal_lt_toNNReal h3 hne).2 h5
      have h7 : gapEnd ((x.shift u).timesAt a) (nthLongGapStart ((x.shift u).timesAt a) h k).toNNReal ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (gapEnd_le_of_mem_closure h6 (hstart (k + 1) hne).1.1)
      change (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h (k + 1)).toNNReal).toReal =
        u + (gapEnd ((x.shift u).timesAt a) (nthLongGapStart ((x.shift u).timesAt a) h k).toNNReal).toReal
      rw [(hstart k h3).2, (hsh.2.2.1 _ (hstart k h3).1).1, ENNReal.toReal_add ENNReal.coe_ne_top h7, ENNReal.coe_toReal]
  have hwait : StoppedMarks.wait a h (n + 1) x = StoppedMarks.wait a h n (x.shift u) := by
    unfold StoppedMarks.wait
    rw [hprev, hnth, ENNReal.toReal_add ENNReal.coe_ne_top hne, ENNReal.coe_toReal]
    ring
  rw [pairAt, pairAt, hwait, hmark]

/-- If the first long gap is infinite, there is no later observation. -/
private lemma observed_succ_of_top {s : ℝ≥0} (hs : nthLongGapStart (x.timesAt a) h 0 = s)
    (hu : gapEnd (x.timesAt a) s = ⊤) (n : ℕ) : observed a h x (n + 1) = Sum.inl () := by
  refine ite_eq_right (not_not.2 ?_)
  by_contra hne
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = nthLongGapStart (x.timesAt a) h (n + 1) := ⟨_, ENNReal.coe_toNNReal hne⟩
  obtain ⟨h1, h2⟩ := GapRanks.nth_eq_coe_iff.1 ht.symm
  have h3 : t ≤ s := le_of_gapEnd_eq_top hu t h1.1
  have h4 : ((n + 1 : ℕ) : ℕ∞) ≤ (0 : ℕ) := by
    rw [← h2, ← (GapRanks.nth_eq_coe_iff.1 hs).2]
    exact Set.encard_mono (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h3))
  exact absurd (Nat.cast_le.1 h4) (Nat.not_succ_le_zero n)

/-- The excursion of an existing rank is an excursion path, and its lifetime is infinite if and only
if its gap is. -/
private lemma nthLongExcursion_spec {s : ℝ≥0} {n : ℕ} (hs : nthLongGapStart (x.timesAt a) h n = s) :
    x.nthLongExcursion a h n ∈ excursionPaths a ∧
      (lifetime a (x.nthLongExcursion a h n) = ⊤ ↔ gapEnd (x.timesAt a) s = ⊤) := by
  have h1 := excursionFrom_mem_excursionPaths (GapRanks.nth_eq_coe_iff.1 hs).1.1
  have h2 : x.nthLongExcursion a h n = x.excursionFrom a s := by
    unfold CadlagPath.nthLongExcursion
    rw [hs, ENNReal.toNNReal_coe]
  rw [h2]
  refine ⟨h1.1, ?_⟩
  rw [lifetime_eq_excursionLength h1.1, ← h1.2, ENNReal.add_eq_top]
  simp

open Classical in
/-- The sequence of the excursions of `x` from `a` longer than `h`, continued by `inl ()`: its value
at `n` is `inr` of the excursion number `n` if there are more than `n` such excursions, and `inl ()`
otherwise. -/
noncomputable def StoppedMarks.observedMarks (a : S) (h : ℝ≥0) (x : CadlagPath S) (n : ℕ) : Unit ⊕ CadlagPath S :=
  if (n : ℕ∞) < x.longExcursionCount a h then Sum.inr (x.nthLongExcursion a h n) else Sum.inl ()

/-- Cutting a sequence of paths after its first path of infinite lifetime is a measurable operation.
-/
theorem StoppedMarks.measurable_pad [MeasurableSpace S] [MeasurableSingletonClass S] (a : S) : Measurable (StoppedMarks.pad a) := by
  have h1 : StoppedMarks.pad a = stopAfter {u : CadlagPath S | lifetime a u = ⊤} := by
    funext y n
    unfold StoppedMarks.pad stopAfter
    congr
  rw [h1]
  exact measurable_stopAfter (measurable_lifetime a (measurableSet_singleton ⊤))

end Marks

/-! ### The recursion for the observed sequence -/

section Regeneration

/-- An event given by a random pair on `E` is measurable if this is so for the products of
measurable sets. -/
private lemma measurableSet_inter_pair {Ω α β : Type*} {𝓖 : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] {E : Set Ω}
    {f : Ω → α} {g : Ω → β}
    (h : ∀ B A, MeasurableSet B → MeasurableSet A → MeasurableSet {ω | ω ∈ E ∧ f ω ∈ B ∧ g ω ∈ A})
    {C : Set (α × β)} (hC : MeasurableSet C) : MeasurableSet {ω | ω ∈ E ∧ (f ω, g ω) ∈ C} := by
  have hE : MeasurableSet E := by simpa using h Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hf : Measurable fun ω : E ↦ f ω := fun B hB ↦ ⟨_, h B Set.univ hB MeasurableSet.univ, by ext ω; simp⟩
  have hg : Measurable fun ω : E ↦ g ω := fun A hA ↦ ⟨_, h Set.univ A MeasurableSet.univ hA, by ext ω; simp⟩
  have h1 := hE.subtype_image ((hf.prodMk hg) hC)
  convert h1 using 1
  ext ω
  simp [and_comm]

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-- The pairs of a random path are measurable for the completion of the probability measure. -/
private lemma aemeasurable_pairAt (hX : AEMeasurable X P) (h : ℝ≥0) (n : ℕ) : AEMeasurable (fun ω ↦ pairAt a h n (X ω)) P := by
  refine AEMeasurable.prodMk ?_ (GapObservations.aemeasurable_nth (a := a) hX h n).2.2
  refine (GapObservations.aemeasurable_nth (a := a) hX h n).1.ennreal_toReal.sub ?_
  cases n with
  | zero => exact aemeasurable_const
  | succ k =>
    exact (GapObservations.aemeasurable_gapEnd hX (GapObservations.aemeasurable_nth (a := a) hX h k).1.ennreal_toNNReal).ennreal_toReal

/-- The observed sequence of a random path is measurable for the completion of the probability
measure. -/
private lemma aemeasurable_observed (hX : AEMeasurable X P) (h : ℝ≥0) : AEMeasurable (fun ω ↦ observed a h (X ω)) P := by
  classical
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : StandardBorelSpace (Unit ⊕ (ℝ × CadlagPath S)) := standardBorelSpace_unit_sum
  refine aemeasurable_pi_iff.2 fun n ↦ NullMeasurable.aemeasurable ?_
  have hset : NullMeasurableSet {ω | nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤} P :=
    ((GapObservations.aemeasurable_nth (a := a) hX h n).1.nullMeasurable (measurableSet_singleton ⊤)).compl
  have hp : NullMeasurable (fun ω ↦ (Sum.inr (pairAt a h n (X ω)) : Unit ⊕ (ℝ × CadlagPath S))) P :=
    (measurable_inr.comp_aemeasurable (aemeasurable_pairAt hX h n)).nullMeasurable
  exact Measurable.ite (α := NullMeasurableSpace Ω P) hset hp measurable_const

/-- The sequence of the long excursions of a random path, continued by `inl ()`, is measurable if
the probability measure is complete. -/
theorem StoppedMarks.measurable_observedMarks [P.IsComplete] (hX : AEMeasurable X P) (h : ℝ≥0) :
    Measurable fun ω ↦ StoppedMarks.observedMarks a h (X ω) := by
  classical
  refine measurable_pi_iff.2 fun n ↦ ?_
  have hset : NullMeasurableSet {ω | (n : ℕ∞) < (X ω).longExcursionCount a h} P :=
    (GapObservations.aemeasurable_longCount (a := a) hX h ⊤).nullMeasurable (Set.to_countable (Set.Ioi (n : ℕ∞))).measurableSet
  exact Measurable.ite hset.measurable_of_complete
    (measurable_inr.comp (GapObservations.aemeasurable_nth (a := a) hX h n).2.2.nullMeasurable.measurable_of_complete) measurable_const

variable [𝓕.IsRightContinuous]

/-- Almost surely the existing ranks are those below the number of long excursions, the ranks can be
shifted, and there is a first long gap. -/
private lemma ae_ranks (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (longGapStarts ((X ω).timesAt a) h ∩ Set.Iic t).Finite) ∧
      (∀ n : ℕ, (n : ℕ∞) < (X ω).longExcursionCount a h ↔ nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤) ∧
        ∃ s : ℝ≥0, nthLongGapStart ((X ω).timesAt a) h 0 = s := by
  filter_upwards [LastReturn.ae_locallyFinite h𝓕 hX h0 hh, LastReturn.ae_pos_count h𝓕 hX h0 hκ] with ω h1 h2
  have h3 : ∀ n : ℕ, (n : ℕ∞) < (X ω).longExcursionCount a h ↔ nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤ := by
    intro n
    rw [GapRanks.nth_ne_top_iff h1, longExcursionCount_eq_encard]
  exact ⟨h1, h3, _, (ENNReal.coe_toNNReal ((h3 0).1 (by simpa using h2))).symm⟩

/-- The law of the observed sequence satisfies the one-step recursion: this is the regeneration at
the end of the first long gap. -/
private lemma isStoppedLaw_observed (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    IsStoppedLaw (P.map fun ω ↦ pairAt a h 0 (X ω)) (killing a) (P.map fun ω ↦ observed a h (X ω)) := by
  classical
  intro A B hA hB
  have hcomplete : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hO : Measurable fun ω ↦ observed a h (X ω) := (aemeasurable_observed (P := P) hXm.aemeasurable h).nullMeasurable.measurable_of_complete
  have hp : Measurable fun ω ↦ pairAt a h 0 (X ω) := (aemeasurable_pairAt (P := P) hXm.aemeasurable h 0).nullMeasurable.measurable_of_complete
  have hD : MeasurableSet (killing a) := measurable_snd (measurable_lifetime a (measurableSet_singleton ⊤))
  have hA' : MeasurableSet (Sum.inr ⁻¹' A : Set (ℝ × CadlagPath S)) := measurable_inr hA
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ LastReturn.endTime a h 0 (X ω)
  have hτ : IsStoppingTime 𝓕 τ := LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted 0
  let F : Set Ω := {ω | τ ω ≠ ⊤ ∧ pairAt a h 0 (X ω) ∈ (Sum.inr ⁻¹' A : Set (ℝ × CadlagPath S))}
  have hF : MeasurableSet[hτ.ambientSpace] F := by
    have hC : MeasurableSet ((fun p : ℝ≥0 × CadlagPath S ↦ ((p.1 : ℝ) - 0, p.2)) ⁻¹' (Sum.inr ⁻¹' A)) :=
      ((measurable_fst.coe_nnreal_real.sub_const 0).prodMk measurable_snd) hA'
    exact measurableSet_inter_pair (𝓖 := hτ.ambientSpace) (E := {ω | τ ω ≠ ⊤})
      (f := fun ω ↦ (nthLongGapStart ((X ω).timesAt a) h 0).toNNReal) (g := fun ω ↦ (X ω).nthLongExcursion a h 0)
      (fun B A hB hA ↦ LastReturn.measurable_completed_pair (a := a) (h := h) h𝓕 hX 0 hB hA) hC
  let T : Set (CadlagPath S) := {x | observed a h x ∈ B}
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hT : NullMeasurableSet T (P.map X) := (aemeasurable_observed (X := id) aemeasurable_id h).nullMeasurable hB
  let G : Set Ω := {ω | (X ω).shift ((τ ω).untopD 0) ∈ T}
  have hshift : Measurable fun ω ↦ (X ω).shift ((τ ω).untopD 0) := measurable_shift_at hX hτ.measurable'
  have hreg := map_shift_restrict h𝓕 hX h0 hτ hF (ae_of_all _ fun ω hω ↦ ⟨hω.1, endTime_untopD_eq_of_ne_top hω.1⟩)
  have hFG : P (G ∩ F) = P F * P ((fun ω ↦ observed a h (X ω)) ⁻¹' B) := by
    have h1 : P (X ⁻¹' T) = P.map X T := (Measure.map_apply₀ hXm.aemeasurable hT).symm
    change P (G ∩ F) = P F * P (X ⁻¹' T)
    rw [h1, ← Measure.restrict_apply' hF.1, ← smul_eq_mul, ← Measure.smul_apply, ← hreg]
    refine (Measure.map_apply₀ hshift.aemeasurable ?_).symm
    rw [hreg]
    exact hT.smul_measure _
  let K : Set Ω := {ω | τ ω = ⊤ ∧ pairAt a h 0 (X ω) ∈ (Sum.inr ⁻¹' A : Set (ℝ × CadlagPath S)) ∧
    (fun _ : ℕ ↦ (Sum.inl () : Unit ⊕ (ℝ × CadlagPath S))) ∈ B}
  have hae : ∀ᵐ ω ∂P, (τ ω = ⊤ ↔ pairAt a h 0 (X ω) ∈ killing a) ∧ observed a h (X ω) 0 = Sum.inr (pairAt a h 0 (X ω)) ∧
      (τ ω = ⊤ → (fun n ↦ observed a h (X ω) (n + 1)) = fun _ ↦ Sum.inl ()) ∧
      (τ ω ≠ ⊤ → (fun n ↦ observed a h (X ω) (n + 1)) = observed a h ((X ω).shift ((τ ω).untopD 0))) := by
    filter_upwards [ae_ranks h𝓕 hX h0 hh hκ] with ω ⟨hloc, _, s, hs⟩
    have hne : nthLongGapStart ((X ω).timesAt a) h 0 ≠ ⊤ := by rw [hs]; exact ENNReal.coe_ne_top
    have htop : τ ω = ⊤ ↔ gapEnd ((X ω).timesAt a) s = ⊤ := by
      change LastReturn.endTime a h 0 (X ω) = ⊤ ↔ _
      rw [endTime_eq_top_iff, hs, ENNReal.toNNReal_coe]
      simp
    refine ⟨htop.trans (nthLongExcursion_spec hs).2.symm, ite_eq_left hne, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · exact funext fun n ↦ observed_succ_of_top hs (htop.1 h1) n
    · have h2 : ((τ ω).untopD 0 : ℝ≥0) = (gapEnd ((X ω).timesAt a) s).toNNReal := by
        have h3 := untopD_endTime_eq_toNNReal (a := a) (x := X ω) (h := h) (n := 0) h1
        rwa [hs, ENNReal.toNNReal_coe] at h3
      have h4 : gapEnd ((X ω).timesAt a) s = ((τ ω).untopD 0 : ℝ≥0) := by
        rw [h2, ENNReal.coe_toNNReal fun h5 ↦ h1 (htop.2 h5)]
      exact funext fun n ↦ observed_succ hloc hs h4 (endTime_untopD_eq_of_ne_top h1) n
  have hsplit : ((fun ω ↦ observed a h (X ω)) ⁻¹' {w | w 0 ∈ A ∧ (fun n ↦ w (n + 1)) ∈ B} : Set Ω) =ᵐ[P] (K ∪ G ∩ F : Set Ω) := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hae] with ω ⟨_, h1, h2, h3⟩
    change (observed a h (X ω) 0 ∈ A ∧ (fun n ↦ observed a h (X ω) (n + 1)) ∈ B) ↔ ω ∈ K ∨ ω ∈ G ∧ ω ∈ F
    by_cases hω : τ ω = ⊤
    · rw [h1, h2 hω]
      exact ⟨fun h4 ↦ Or.inl ⟨hω, h4⟩, fun h4 ↦ h4.elim (fun h5 ↦ h5.2) fun h5 ↦ absurd hω h5.2.1⟩
    · rw [h1, h3 hω]
      exact ⟨fun h4 ↦ Or.inr ⟨h4.2, hω, h4.1⟩, fun h4 ↦ h4.elim (fun h5 ↦ absurd h5.1 hω) fun h5 ↦ ⟨h5.2.2, h5.1⟩⟩
  have hKm : MeasurableSet K := hτ.measurableSet_eq_top.inter ((hp hA').inter (MeasurableSet.const _))
  have hdisj : Disjoint K (G ∩ F) := Set.disjoint_left.2 fun ω h1 h2 ↦ h2.2.1 h1.1
  have hK : P K = P.map (fun ω ↦ pairAt a h 0 (X ω)) (Sum.inr ⁻¹' A ∩ killing a) * B.indicator 1 (fun _ ↦ Sum.inl ()) := by
    rw [Measure.map_apply hp (hA'.inter hD)]
    by_cases hB0 : (fun _ : ℕ ↦ (Sum.inl () : Unit ⊕ (ℝ × CadlagPath S))) ∈ B
    · rw [Set.indicator_of_mem hB0, Pi.one_apply, mul_one]
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hae] with ω ⟨h1, _⟩
      exact ⟨fun h2 ↦ ⟨h2.2.1, h1.1 h2.1⟩, fun h2 ↦ ⟨h1.2 h2.2, h2.1, hB0⟩⟩
    · rw [Set.indicator_of_notMem hB0, mul_zero]
      have h1 : K = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hB0 hω.2.2
      rw [h1, measure_empty]
  have hF' : P F = P.map (fun ω ↦ pairAt a h 0 (X ω)) (Sum.inr ⁻¹' A ∩ (killing a)ᶜ) := by
    rw [Measure.map_apply hp (hA'.inter hD.compl)]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with ω ⟨h1, _⟩
    exact ⟨fun h2 ↦ ⟨h2.2, fun h3 ↦ h2.1 (h1.2 h3)⟩, fun h2 ↦ ⟨fun h3 ↦ h2.2 (h1.1 h3), h2.1⟩⟩
  have hAB : MeasurableSet {w : ℕ → Unit ⊕ (ℝ × CadlagPath S) | w 0 ∈ A ∧ (fun n ↦ w (n + 1)) ∈ B} :=
    (measurable_pi_apply 0 hA).inter ((measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)) hB)
  rw [Measure.map_apply hO hAB, measure_congr hsplit, measure_union' hdisj hKm, hFG, hK, hF', Measure.map_apply hO hB]

/-! ### The coupling -/

/-- The stopped coupling of the pairs, with the additional information that almost surely all marks
are excursion paths. -/
private lemma exists_pairs_core (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℝ × CadlagPath S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧
        (∀ n, P'.map (Y n) = P'.map (Y 0)) ∧ (∀ᵐ ω ∂P', ∀ n, (Y n ω).2 ∈ excursionPaths a) ∧
        ∀ᵐ ω ∂P', ∀ n : ℕ, ((n : ℕ∞) < (X (π ω)).longExcursionCount a h ↔ ∀ j < n, (Y j ω).2.excursionLength a ≠ ⊤) ∧
          ((n : ℕ∞) < (X (π ω)).longExcursionCount a h →
            StoppedMarks.wait a h n (X (π ω)) = (Y n ω).1 ∧ (X (π ω)).nthLongExcursion a h n = (Y n ω).2) := by
  classical
  have hcomplete : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hO : Measurable fun ω ↦ observed a h (X ω) := (aemeasurable_observed (P := P) hXm.aemeasurable h).nullMeasurable.measurable_of_complete
  have hp : Measurable fun ω ↦ pairAt a h 0 (X ω) := (aemeasurable_pairAt (P := P) hXm.aemeasurable h 0).nullMeasurable.measurable_of_complete
  have hD : MeasurableSet (killing a) := measurable_snd (measurable_lifetime a (measurableSet_singleton ⊤))
  have hstd : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have hstd' : StandardBorelSpace (Unit ⊕ (ℝ × CadlagPath S)) := standardBorelSpace_unit_sum
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℝ × CadlagPath S), μ = P.map fun ω ↦ pairAt a h 0 (X ω) := ⟨_, rfl⟩
  have hμprob : IsProbabilityMeasure μ := hμ ▸ (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hm := measurable_stopAfter hD
  have hlaw : P.map (fun ω ↦ observed a h (X ω)) = (Measure.infinitePi fun _ : ℕ ↦ μ).map (stopAfter (killing a)) := by
    have h1 : IsProbabilityMeasure (P.map fun ω ↦ observed a h (X ω)) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ μ).map (stopAfter (killing a))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact IsStoppedLaw.unique (hμ ▸ isStoppedLaw_observed h𝓕 hX h0 hh hκ) (isStoppedLaw_map_stopAfter hD)
  obtain ⟨Ω', mΩ', P', π, η, hP', hπ, hsurj, hη, hident, heq⟩ := exists_extension_eq_comp (P := P) (P₀ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (ξ := fun ω ↦ observed a h (X ω)) (η := id) (f := stopAfter (killing a)) hO measurable_id hm
    ⟨hO.aemeasurable, hm.aemeasurable, hlaw⟩
  have hηlaw : P'.map η = Measure.infinitePi fun _ : ℕ ↦ μ := by rw [hident.map_eq, Measure.map_id]
  have hY : ∀ n, Measurable fun ω ↦ η ω n := fun n ↦ (measurable_pi_apply n).comp hη
  have hYlaw : ∀ n, P'.map (fun ω ↦ η ω n) = μ := by
    intro n
    have h1 := Measure.map_map (μ := P') (measurable_pi_apply n) hη
    rw [hηlaw, Measure.infinitePi_map_eval] at h1
    exact h1.symm
  have hexc : ∀ᵐ p ∂μ, p.2 ∈ excursionPaths a := by
    have h1 : NullMeasurableSet {p : ℝ × CadlagPath S | p.2 ∈ excursionPaths a} μ := by
      have h2 := nullMeasurableSet_longExcursions (a := a) 0 (μ.map Prod.snd)
      rw [longExcursions_zero] at h2
      exact h2.preimage (measurable_snd.quasiMeasurePreserving μ)
    rw [ae_iff]
    rw [hμ] at h1 ⊢
    refine (Measure.map_apply₀ hp.aemeasurable h1.compl).trans ?_
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_ranks h𝓕 hX h0 hh hκ] with ω ⟨_, _, s, hs⟩
    exact not_not.2 (nthLongExcursion_spec hs).1
  have hexc' : ∀ᵐ ω ∂P', ∀ n, (η ω n).2 ∈ excursionPaths a :=
    ae_all_iff.2 fun n ↦ ae_of_ae_map (hY n).aemeasurable ((hYlaw n).symm ▸ hexc)
  refine ⟨Ω', mΩ', P', π, fun n ω ↦ η ω n, hP', hπ, hsurj, hY, ?_, fun n ↦ (hYlaw n).trans (hYlaw 0).symm, hexc', ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY]
    simp_rw [hYlaw]
    exact hηlaw
  · filter_upwards [heq, hexc', hπ.quasiMeasurePreserving.ae (ae_ranks h𝓕 hX h0 hh hκ)] with ω h1 h2 h3 n
    have h4 := congrFun h1 n
    have h5 : (∀ j < n, η ω j ∉ killing a) ↔ ∀ j < n, (η ω j).2.excursionLength a ≠ ⊤ :=
      forall₂_congr fun j _ ↦ by rw [← lifetime_eq_excursionLength (h2 j)]; exact Iff.rfl
    rw [h3.2.1 n, ← h5]
    unfold observed stopAfter at h4
    by_cases h6 : nthLongGapStart ((X (π ω)).timesAt a) h n ≠ ⊤
    · rw [ite_eq_left h6] at h4
      by_cases h7 : ∀ j < n, η ω j ∉ killing a
      · rw [ite_eq_left h7] at h4
        have h8 := Sum.inr_injective h4
        exact ⟨iff_of_true h6 h7, fun _ ↦ ⟨congrArg Prod.fst h8, congrArg Prod.snd h8⟩⟩
      · rw [ite_eq_right h7] at h4
        exact absurd h4 Sum.inr_ne_inl
    · rw [ite_eq_right h6] at h4
      by_cases h7 : ∀ j < n, η ω j ∉ killing a
      · rw [ite_eq_left h7] at h4
        exact absurd h4 Sum.inl_ne_inr
      · exact ⟨iff_of_false h6 h7, fun h8 ↦ absurd h8 h6⟩

/-- The stopped coupling with waiting times. If there are excursions longer than `h`, then on an
extension of the probability space there is an i.i.d. sequence of pairs `Y 0, Y 1, …` of a real
number and a path, such that almost surely, for every `n`, there are more than `n` excursions longer
than `h` iff the paths of `Y 0, …, Y (n - 1)` have finite lengths, and then `Y n` is the pair of the
waiting time before the excursion number `n` and of this excursion. -/
theorem StoppedMarks.exists_pairs (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℝ × CadlagPath S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧
        (∀ n, P'.map (Y n) = P'.map (Y 0)) ∧
        ∀ᵐ ω ∂P', ∀ n : ℕ, ((n : ℕ∞) < (X (π ω)).longExcursionCount a h ↔ ∀ j < n, (Y j ω).2.excursionLength a ≠ ⊤) ∧
          ((n : ℕ∞) < (X (π ω)).longExcursionCount a h →
            StoppedMarks.wait a h n (X (π ω)) = (Y n ω).1 ∧ (X (π ω)).nthLongExcursion a h n = (Y n ω).2) := by
  obtain ⟨Ω', mΩ', P', π, Y, h1, h2, h3, h4, h5, h6, -, h7⟩ := exists_pairs_core h𝓕 hX h0 hh hκ
  exact ⟨Ω', mΩ', P', π, Y, h1, h2, h3, h4, h5, h6, h7⟩

/-- If there are excursions longer than `h`, the sequence of these excursions, continued by
`inl ()`, has the law of an i.i.d. sequence of paths, with the law of the first excursion longer
than `h`, cut after its first path of infinite lifetime. -/
theorem StoppedMarks.map_padded_marks (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    P.map (fun ω ↦ StoppedMarks.observedMarks a h (X ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ P.map fun ω ↦ (X ω).nthLongExcursion a h 0).map (StoppedMarks.pad a) := by
  classical
  have hcomplete : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hO : Measurable fun ω ↦ StoppedMarks.observedMarks a h (X ω) :=
    StoppedMarks.measurable_observedMarks (P := P) hXm.aemeasurable h
  have hfirst : Measurable fun ω ↦ (X ω).nthLongExcursion a h 0 :=
    (GapObservations.aemeasurable_nth (P := P) (a := a) hXm.aemeasurable h 0).2.2.nullMeasurable.measurable_of_complete
  obtain ⟨Ω', mΩ', P', π, Y, hP', hπ, -, hY, hindep, hident, hexc, heq⟩ := exists_pairs_core h𝓕 hX h0 hh hκ
  have hY' : ∀ n, Measurable fun ω ↦ (Y n ω).2 := fun n ↦ measurable_snd.comp (hY n)
  have hlaw0 : P'.map (fun ω ↦ (Y 0 ω).2) = P.map fun ω ↦ (X ω).nthLongExcursion a h 0 := by
    rw [← hπ.map_eq, Measure.map_map hfirst hπ.measurable]
    refine Measure.map_congr ?_
    filter_upwards [heq] with ω h1
    exact ((h1 0).2 ((h1 0).1.2 fun j hj ↦ absurd hj (Nat.not_lt_zero j))).2.symm
  have hlaw : ∀ n, P'.map (fun ω ↦ (Y n ω).2) = P.map fun ω ↦ (X ω).nthLongExcursion a h 0 := by
    intro n
    have h1 := congrArg (Measure.map Prod.snd) (hident n)
    rw [Measure.map_map measurable_snd (hY n), Measure.map_map measurable_snd (hY 0)] at h1
    exact h1.trans hlaw0
  have hindep' : iIndepFun (fun n ω ↦ (Y n ω).2) P' := hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hseq := (iIndepFun_iff_map_fun_eq_infinitePi_map hY').1 hindep'
  simp_rw [hlaw] at hseq
  rw [← hseq, Measure.map_map (StoppedMarks.measurable_pad a) (measurable_pi_iff.2 hY')]
  conv_lhs => rw [← hπ.map_eq]
  rw [Measure.map_map hO hπ.measurable]
  refine Measure.map_congr ?_
  filter_upwards [heq, hexc] with ω h1 h2
  funext n
  have h3 : (∀ j < n, lifetime a (Y j ω).2 ≠ ⊤) ↔ ∀ j < n, (Y j ω).2.excursionLength a ≠ ⊤ :=
    forall₂_congr fun j _ ↦ by rw [lifetime_eq_excursionLength (h2 j)]
  change StoppedMarks.observedMarks a h (X (π ω)) n = StoppedMarks.pad a (fun k ↦ (Y k ω).2) n
  unfold StoppedMarks.observedMarks StoppedMarks.pad
  by_cases h4 : (n : ℕ∞) < (X (π ω)).longExcursionCount a h
  · rw [ite_eq_left h4, ite_eq_left (h3.2 ((h1 n).1.1 h4)), ((h1 n).2 h4).2]
  · rw [ite_eq_right h4, ite_eq_right fun h5 ↦ h4 ((h1 n).1.2 (h3.1 h5))]

/-- [kallenberg2021], Lemma 29.9, last part: if there are excursions longer than `h`, they are
i.i.d. As their number `κ_h` is random, this means that, on an extension of the probability space,
they are the beginning of an i.i.d. sequence `Y 0, Y 1, …` of paths, stopped at its first term of
infinite length: almost surely, for every `n`, there are more than `n` excursions longer than `h`
iff `Y 0, …, Y (n - 1)` have finite lengths, and then the excursion number `n` is `Y n`. The
stopping index is determined by the sequence and need not be independent of it. -/
theorem exists_iid_eq_nthLongExcursion (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → CadlagPath S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧
        (∀ n, P'.map (Y n) = P'.map (Y 0)) ∧
        ∀ᵐ ω ∂P', ∀ n : ℕ, ((n : ℕ∞) < (X (π ω)).longExcursionCount a h ↔ ∀ j < n, (Y j ω).excursionLength a ≠ ⊤) ∧
          ((n : ℕ∞) < (X (π ω)).longExcursionCount a h → (X (π ω)).nthLongExcursion a h n = Y n ω) := by
  obtain ⟨Ω', mΩ', P', π, Y, hP', hπ, hsurj, hY, hindep, hident, heq⟩ := StoppedMarks.exists_pairs h𝓕 hX h0 hh hκ
  refine ⟨Ω', mΩ', P', π, fun n ω ↦ (Y n ω).2, hP', hπ, hsurj, fun n ↦ measurable_snd.comp (hY n),
    hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd, fun n ↦ ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) (hident n)
    rw [Measure.map_map measurable_snd (hY n), Measure.map_map measurable_snd (hY 0)] at h1
    exact h1
  · filter_upwards [heq] with ω h1 n
    exact ⟨(h1 n).1, fun h2 ↦ ((h1 n).2 h2).2⟩

end Regeneration

end Kallenberg.Internal.LocalTime
