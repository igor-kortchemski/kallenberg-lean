/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.StoppedMarks
public import Kallenberg.Internal.LocalTime.PoissonRows
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
import all Kallenberg.Internal.LocalTime.StoppedMarks
import all Kallenberg.Internal.LocalTime.PoissonRows
import all Kallenberg.Internal.LocalTime.LawScaling
import all Kallenberg.Internal.PointProcesses.PoissonKernelExistence

/-! # Auxiliary results: Simultaneous transfer through killing

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

The method: for thresholds `b 0 > b 1 > …` decreasing to `0`, the excursions longer than `b j`, in
the order of time, form a row of marks. The points of a Poisson process with marks longer than
`b j`, in the order of the levels and up to the first mark of infinite lifetime, form a row with the
same law. In both arrays a row is obtained from every later row by the same deletion, so that the
arrays have the same law, and the Poisson process can be transferred to an extension of the
probability space where the arrays are equal. Points with the same rank in a common row are then
matched. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

universe u v

/-! ### Rows of marks and deletion -/

section Rows

variable {E : Type*}

open Classical in
/-- The marks `m s` of the points `s` of a set `A` of times, in the order of time, continued by
`inl ()`. -/
private noncomputable def row (A : Set ℝ≥0) (m : ℝ≥0 → E) (n : ℕ) : Unit ⊕ E :=
  if GapRanks.nthOfSet A n ≠ ⊤ then Sum.inr (m (GapRanks.nthOfSet A n).toNNReal) else Sum.inl ()

/-- The value of a row at an existing rank. -/
private lemma row_of_eq {A : Set ℝ≥0} {n : ℕ} {s : ℝ≥0} (m : ℝ≥0 → E) (h : GapRanks.nthOfSet A n = s) : row A m n = Sum.inr (m s) := by
  unfold row
  rw [h, ite_eq_left ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

/-- The value of a row is a mark if and only if the rank exists. -/
private lemma row_eq_inr_iff {A : Set ℝ≥0} {m : ℝ≥0 → E} {n : ℕ} {e : E} :
    row A m n = Sum.inr e ↔ ∃ s : ℝ≥0, GapRanks.nthOfSet A n = s ∧ m s = e := by
  constructor
  · intro h
    by_cases h1 : GapRanks.nthOfSet A n = ⊤
    · unfold row at h
      rw [ite_eq_right (not_not.2 h1)] at h
      exact absurd h Sum.inl_ne_inr
    · have h2 := (ENNReal.coe_toNNReal h1).symm
      rw [row_of_eq m h2] at h
      exact ⟨_, h2, Sum.inr_injective h⟩
  · rintro ⟨s, h, rfl⟩
    exact row_of_eq m h

open Classical in
/-- The term number `i` of the sequence `w` is a mark in `G`, and there are exactly `n` such terms
before it. -/
private def IsKept (G : Set E) (w : ℕ → Unit ⊕ E) (n i : ℕ) : Prop :=
  w i ∈ Sum.inr '' G ∧ ((Finset.range i).filter fun j ↦ w j ∈ Sum.inr '' G).card = n

open Classical in
/-- The sequence of the marks of `w` that are in `G`, continued by `inl ()`. -/
private noncomputable def thin (G : Set E) (w : ℕ → Unit ⊕ E) (n : ℕ) : Unit ⊕ E :=
  if h : ∃ i, IsKept G w n i then w (Nat.find h) else Sum.inl ()

/-- In a locally finite set, every point has a rank. -/
private lemma exists_rank {A : Set ℝ≥0} (hl : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {s : ℝ≥0} (hs : s ∈ A) :
    ∃ n : ℕ, GapRanks.nthOfSet A n = s := by
  have h1 : (A ∩ Set.Iio s).Finite := (hl s).subset fun _ hx ↦ ⟨hx.1, le_of_lt hx.2⟩
  exact ⟨(A ∩ Set.Iio s).encard.toNat, GapRanks.nthOfSet_eq_coe_iff.2 ⟨hs, h1.encard_eq_coe⟩⟩

/-- The kept terms of a row are the marks of the points of the smaller set, with their ranks there.
-/
private lemma isKept_row_iff {A B : Set ℝ≥0} (hl : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {m : ℝ≥0 → E} {G : Set E}
    (hB : B = {s ∈ A | m s ∈ G}) {n i : ℕ} :
    IsKept G (row A m) n i ↔ ∃ s : ℝ≥0, GapRanks.nthOfSet A i = s ∧ GapRanks.nthOfSet B n = s := by
  classical
  have hmem : ∀ j, row A m j ∈ Sum.inr '' G ↔ ∃ t ∈ B, GapRanks.nthOfSet A j = (t : ℝ≥0∞) := by
    intro j
    constructor
    · rintro ⟨e, he, h1⟩
      obtain ⟨t, h2, rfl⟩ := row_eq_inr_iff.1 h1.symm
      exact ⟨t, hB ▸ ⟨(GapRanks.nthOfSet_eq_coe_iff.1 h2).1, he⟩, h2⟩
    · rintro ⟨t, ht, h2⟩
      rw [hB] at ht
      exact ⟨m t, ht.2, (row_of_eq m h2).symm⟩
  have hcount : ∀ s : ℝ≥0, GapRanks.nthOfSet A i = s →
      (B ∩ Set.Iio s).encard = (((Finset.range i).filter fun j ↦ row A m j ∈ Sum.inr '' G).card : ℕ∞) := by
    intro s hs
    rw [GapRanks.rank_in_subset hl (hB ▸ fun _ h ↦ h.1) hs, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, hmem]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, h3⟩ := (hmem i).1 h1
    exact ⟨s, h3, GapRanks.nthOfSet_eq_coe_iff.2 ⟨hs, by rw [hcount s h3, h2]⟩⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨h3, h4⟩ := GapRanks.nthOfSet_eq_coe_iff.1 h2
    refine ⟨(hmem i).2 ⟨s, h3, h1⟩, ?_⟩
    rw [hcount s h1] at h4
    exact_mod_cast h4

/-- The row of the points with marks in `G` is obtained by deletion from the row of all points. -/
private lemma row_eq_thin {A B : Set ℝ≥0} (hl : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {m : ℝ≥0 → E} {G : Set E}
    (hB : B = {s ∈ A | m s ∈ G}) : row B m = thin G (row A m) := by
  classical
  funext n
  unfold thin
  by_cases h : ∃ i, IsKept G (row A m) n i
  · rw [dite_eq_left h]
    obtain ⟨s, h1, h2⟩ := (isKept_row_iff hl hB).1 (Nat.find_spec h)
    rw [row_of_eq m h2, row_of_eq m h1]
  · rw [dite_eq_right h]
    unfold row
    refine ite_eq_right fun h1 ↦ h ?_
    have h2 := (ENNReal.coe_toNNReal h1).symm
    obtain ⟨i, hi⟩ := exists_rank hl ((Set.ext_iff.1 hB _).1 (GapRanks.nthOfSet_eq_coe_iff.1 h2).1).1
    exact ⟨i, (isKept_row_iff hl hB).2 ⟨_, hi, h2⟩⟩

/-- Deletion is a measurable operation on sequences. -/
private lemma measurable_thin [MeasurableSpace E] {G : Set E} (hG : MeasurableSet G) : Measurable (thin G) := by
  classical
  refine measurable_pi_iff.2 fun n ↦ ?_
  have hG' : MeasurableSet (Sum.inr '' G : Set (Unit ⊕ E)) := hG.inr_image
  have hev : ∀ i, MeasurableSet {w : ℕ → Unit ⊕ E | w i ∈ Sum.inr '' G} := fun i ↦
    (measurable_pi_apply i : Measurable fun w : ℕ → Unit ⊕ E ↦ w i) hG'
  have hk : ∀ i, MeasurableSet {w : ℕ → Unit ⊕ E | IsKept G w n i} := by
    intro i
    refine (hev i).inter ?_
    have h1 : Measurable fun w : ℕ → Unit ⊕ E ↦ ∑ j ∈ Finset.range i, if w j ∈ Sum.inr '' G then 1 else 0 :=
      Finset.measurable_sum _ fun j _ ↦ Measurable.ite (hev j) measurable_const measurable_const
    simp_rw [Finset.card_filter]
    exact h1 (measurableSet_singleton n)
  intro C hC
  have hset : (fun w ↦ thin G w n) ⁻¹' C =
      (⋃ i, ({w | IsKept G w n i} ∩ ⋂ j, ⋂ _ : j < i, {w | IsKept G w n j}ᶜ) ∩ (fun w ↦ w i) ⁻¹' C) ∪
        ((⋂ i, {w | IsKept G w n i}ᶜ) ∩ {_w | (Sum.inl () : Unit ⊕ E) ∈ C}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    unfold thin
    by_cases h : ∃ i, IsKept G w n i
    · rw [dite_eq_left h]
      constructor
      · exact fun h1 ↦ Or.inl ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩, h1⟩
      · rintro (⟨i, ⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩)
        · rwa [(Nat.find_eq_iff h).2 ⟨h1, h2⟩]
        · exact absurd h (not_exists.2 h1)
    · rw [dite_eq_right h]
      constructor
      · exact fun h1 ↦ Or.inr ⟨not_exists.1 h, h1⟩
      · rintro (⟨i, ⟨h1, -⟩, -⟩ | ⟨-, h1⟩)
        · exact absurd ⟨i, h1⟩ h
        · exact h1
  rw [hset]
  exact (MeasurableSet.iUnion fun i ↦ ((hk i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hk j).compl)).inter
    (measurable_pi_apply i hC)).union ((MeasurableSet.iInter fun i ↦ (hk i).compl).inter (MeasurableSet.const _))

/-- Matching by ranks: if two arrays of increasing sets of times with marks have the same rows, and
in both arrays a row consists of the points of every later row with marks in a given set, then the
points of the two arrays correspond to each other by an increasing map that preserves the marks. -/
private lemma exists_match {A A' : ℕ → Set ℝ≥0} {m m' : ℝ≥0 → E} {G : ℕ → Set E}
    (hl : ∀ (j : ℕ) (t : ℝ≥0), (A j ∩ Set.Iic t).Finite) (hl' : ∀ (j : ℕ) (t : ℝ≥0), (A' j ∩ Set.Iic t).Finite)
    (hA : ∀ i j, i ≤ j → A i = {s ∈ A j | m s ∈ G i}) (hA' : ∀ i j, i ≤ j → A' i = {s ∈ A' j | m' s ∈ G i})
    (hrow : ∀ j, row (A j) m = row (A' j) m') :
    ∃ f : ℝ≥0 → ℝ≥0, StrictMonoOn f (⋃ j, A j) ∧ f '' (⋃ j, A j) = ⋃ j, A' j ∧ ∀ s ∈ ⋃ j, A j, m' (f s) = m s := by
  classical
  let Rel : ℕ → ℝ≥0 → ℝ≥0 → Prop := fun j s s' ↦ ∃ n, GapRanks.nthOfSet (A j) n = s ∧ GapRanks.nthOfSet (A' j) n = s'
  have hex : ∀ j, ∀ s ∈ A j, ∃ s', Rel j s s' := by
    intro j s hs
    obtain ⟨n, hn⟩ := exists_rank (hl j) hs
    obtain ⟨s', h1, -⟩ := row_eq_inr_iff.1 ((congrFun (hrow j) n).symm.trans (row_of_eq m hn))
    exact ⟨s', n, hn, h1⟩
  have hex' : ∀ j, ∀ s' ∈ A' j, ∃ s, Rel j s s' := by
    intro j s' hs
    obtain ⟨n, hn⟩ := exists_rank (hl' j) hs
    obtain ⟨s, h1, -⟩ := row_eq_inr_iff.1 ((congrFun (hrow j) n).trans (row_of_eq m' hn))
    exact ⟨s, n, h1, hn⟩
  have hmark : ∀ j s s', Rel j s s' → m' s' = m s := by
    rintro j s s' ⟨n, h1, h2⟩
    exact Sum.inr_injective ((row_of_eq m' h2).symm.trans ((congrFun (hrow j) n).symm.trans (row_of_eq m h1)))
  have hmem : ∀ j s s', Rel j s s' → s ∈ A j ∧ s' ∈ A' j := by
    rintro j s s' ⟨n, h1, h2⟩
    exact ⟨(GapRanks.nthOfSet_eq_coe_iff.1 h1).1, (GapRanks.nthOfSet_eq_coe_iff.1 h2).1⟩
  have hdown : ∀ i j s s', i ≤ j → Rel j s s' → s ∈ A i → Rel i s s' := by
    rintro i j s s' hij ⟨r, h1, h2⟩ hs
    obtain ⟨n, hn⟩ := exists_rank (hl i) hs
    have h3 := (isKept_row_iff (hl j) (hA i j hij)).2 ⟨s, h1, hn⟩
    rw [hrow j] at h3
    obtain ⟨t, h4, h5⟩ := (isKept_row_iff (hl' j) (hA' i j hij)).1 h3
    have h6 : t = s' := ENNReal.coe_injective (h4.symm.trans h2)
    exact ⟨n, hn, h6 ▸ h5⟩
  have hlt : ∀ j s s' t t', Rel j s s' → Rel j t t' → s < t → s' < t' := by
    rintro j s s' t t' ⟨n, h1, h2⟩ ⟨k, h3, h4⟩ hst
    have h5 := GapRanks.encard_Iio_lt_encard_Iio (hl j) (GapRanks.nthOfSet_eq_coe_iff.1 h1).1 hst
    rw [(GapRanks.nthOfSet_eq_coe_iff.1 h1).2, (GapRanks.nthOfSet_eq_coe_iff.1 h3).2] at h5
    refine GapRanks.lt_of_encard_Iio_lt_encard_Iio (A := A' j) ?_
    rwa [(GapRanks.nthOfSet_eq_coe_iff.1 h2).2, (GapRanks.nthOfSet_eq_coe_iff.1 h4).2]
  have huniq : ∀ j s s' s'', Rel j s s' → Rel j s s'' → s' = s'' := by
    rintro j s s' s'' ⟨n, h1, h2⟩ ⟨k, h3, h4⟩
    have h5 := (GapRanks.nthOfSet_eq_coe_iff.1 h1).2.symm.trans (GapRanks.nthOfSet_eq_coe_iff.1 h3).2
    have h6 : n = k := by exact_mod_cast h5
    subst h6
    exact ENNReal.coe_injective (h2.symm.trans h4)
  have hf : ∀ s, ∃ s', ∀ j, s ∈ A j → Rel j s s' := by
    intro s
    by_cases h : ∃ j, s ∈ A j
    · obtain ⟨s', hs'⟩ := hex _ s (Nat.find_spec h)
      refine ⟨s', fun j hj ↦ ?_⟩
      obtain ⟨s'', hs''⟩ := hex j s hj
      have h1 := hdown _ j s s'' (Nat.find_min' h hj) hs'' (Nat.find_spec h)
      rwa [huniq _ _ _ _ hs' h1]
    · exact ⟨0, fun j hj ↦ absurd ⟨j, hj⟩ h⟩
  choose f hf using hf
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ht
    rw [hA i _ (le_max_left i j)] at hi
    rw [hA j _ (le_max_right i j)] at hj
    exact hlt _ _ _ _ _ (hf s _ hi.1) (hf t _ hj.1) hst
  · ext s'
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
      exact Set.mem_iUnion.2 ⟨i, (hmem _ _ _ (hf s i hi)).2⟩
    · intro hs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
      obtain ⟨s, h1⟩ := hex' i s' hi
      have h2 := (hmem _ _ _ h1).1
      exact ⟨s, Set.mem_iUnion.2 ⟨i, h2⟩, huniq _ _ _ _ (hf s i h2) h1⟩
  · intro s hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
    exact hmark _ _ _ (hf s i hi)

end Rows

/-! ### The points of a point measure, in rows -/

section Points

/-- Two measures carried by a countable set are equal if they agree on its points. -/
private lemma ext_of_countable_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {μ ν : Measure α} {C : Set α}
    (hC : C.Countable) (h1 : μ Cᶜ = 0) (h2 : ν Cᶜ = 0) (h : ∀ p ∈ C, μ {p} = ν {p}) : μ = ν := by
  have h3 : ∀ ρ : Measure α, ρ Cᶜ = 0 → ∀ B : Set α, ρ B = ∑' p : (B ∩ C : Set α), ρ {(p : α)} := by
    intro ρ hρ B
    have h4 : (B ∩ C).Countable := hC.mono Set.inter_subset_right
    have h5 : ρ (B \ C) = 0 := measure_mono_null (fun x hx ↦ hx.2) hρ
    have h6 : ρ B = ρ (⋃ p ∈ B ∩ C, {p}) := by
      rw [Set.biUnion_of_singleton, ← measure_inter_add_sdiff B hC.measurableSet, h5, add_zero]
    rw [h6]
    exact measure_biUnion h4 (fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne) fun _ _ ↦ measurableSet_singleton _
  refine Measure.ext fun B _ ↦ ?_
  rw [h3 μ h1, h3 ν h2]
  exact tsum_congr fun p ↦ h _ p.2.2

variable {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]

/-- The points of a point measure `η` with marks in the sets `G j`, read up to the first level `K`
with a mark in `D`: they form an array of rows of marks, stopped at the first mark in `D`, and they
give the restriction of `η` to the levels in `[0, K]`. -/
private lemma points_array {η : Measure (ℝ≥0 × E)} {W : ℕ → ℕ → ℝ × E} {G : ℕ → Set E} {D : Set E} (hG : Monotone G)
    (hD : ∀ j, D ⊆ G j) (hgood : ∀ j, GoodRow (W j))
    (hpts : ∀ j, η.restrict (Set.univ ×ˢ G j) = points (W j)) (hnull : η (Set.univ ×ˢ (⋃ j, G j)ᶜ) = 0)
    (hdense : ∀ r t : ℝ≥0, r < t → η (Set.Ioo r t ×ˢ Set.univ) ≠ 0) :
    ∃ (K : ℝ≥0∞) (A : ℕ → Set ℝ≥0) (m : ℝ≥0 → E),
      (∀ (j : ℕ) (t : ℝ≥0), (A j ∩ Set.Iic t).Finite) ∧ (∀ i j, i ≤ j → A i = {s ∈ A j | m s ∈ G i}) ∧
      (∀ j, row (A j) m = stopAfter D fun n ↦ (W j n).2) ∧
      (∀ s ∈ ⋃ j, A j, 0 < s ∧ (s : ℝ≥0∞) ≤ K ∧ ((s : ℝ≥0∞) = K ↔ m s ∈ D)) ∧
      (K ≠ ⊤ → ∃ s ∈ ⋃ j, A j, (s : ℝ≥0∞) = K) ∧
      (∀ r t : ℝ≥0, r < t → (t : ℝ≥0∞) < K → ∃ s ∈ ⋃ j, A j, r < s ∧ s < t) ∧
      ∀ (ι : Type) (F : ι → ℝ≥0 × E), Function.Injective F → Set.range F = (fun s ↦ (s, m s)) '' (⋃ j, A j) →
        η.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ K} ×ˢ Set.univ) = Measure.sum fun i ↦ Measure.dirac (F i) := by
  classical
  have hsing : ∀ j p, p.2 ∈ G j → η {p} = if p ∈ Set.range (pointPair (W j)) then 1 else 0 := by
    intro j p hp
    have h1 : ({p} : Set (ℝ≥0 × E)) ∩ Set.univ ×ˢ G j = {p} :=
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ⟨Set.mem_univ _, hp⟩)
    rw [← points_singleton_goodRow (hgood j) p, ← hpts j, Measure.restrict_apply (measurableSet_singleton p), h1]
  have hmark : ∀ j n, (W j n).2 ∈ G j := by
    intro j n
    by_contra h
    have h1 := points_singleton_goodRow (hgood j) (pointPair (W j) n)
    have h2 : ({pointPair (W j) n} : Set (ℝ≥0 × E)) ∩ Set.univ ×ˢ G j = ∅ :=
      Set.singleton_inter_eq_empty.2 fun h3 ↦ h h3.2
    rw [ite_eq_left (Set.mem_range_self n), ← hpts j, Measure.restrict_apply (measurableSet_singleton _), h2, measure_empty] at h1
    exact zero_ne_one h1
  let Q : Set (ℝ≥0 × E) := {p | p.2 ∈ ⋃ j, G j ∧ η {p} ≠ 0}
  have hone : ∀ j n, η {pointPair (W j) n} = 1 := fun j n ↦ by
    rw [hsing j _ (hmark j n), ite_eq_left (Set.mem_range_self n)]
  have hQ : ∀ j n, pointPair (W j) n ∈ Q := fun j n ↦
    ⟨Set.mem_iUnion.2 ⟨j, hmark j n⟩, by rw [hone]; exact one_ne_zero⟩
  have hQ' : ∀ j, ∀ p ∈ Q, p.2 ∈ G j → ∃ n, pointPair (W j) n = p := by
    intro j p hp hj
    have h1 := hp.2
    rw [hsing j p hj] at h1
    by_contra h2
    exact h1 (ite_eq_right h2)
  have huniq : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp.1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq.1
    obtain ⟨n, hn⟩ := hQ' (max i j) p hp (hG (le_max_left i j) hi)
    obtain ⟨k, hk⟩ := hQ' (max i j) q hq (hG (le_max_right i j) hj)
    have h1 : arrival (W (max i j)) n = arrival (W (max i j)) k :=
      (congrArg Prod.fst hn).trans (hpq.trans (congrArg Prod.fst hk).symm)
    rw [← hn, ← hk, (hgood _).2.1.injective h1]
  have hm : ∀ s : ℝ≥0, ∃ e : E, ∀ p ∈ Q, p.1 = s → p.2 = e := by
    intro s
    by_cases h : ∃ p ∈ Q, p.1 = s
    · obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p.2, fun q hq h1 ↦ congrArg Prod.snd (huniq q hq p hp h1)⟩
    · exact ⟨(W 0 0).2, fun p hp h1 ↦ absurd ⟨p, hp, h1⟩ h⟩
  choose m hm using hm
  have hmW : ∀ j n, m (arrival (W j) n) = (W j n).2 := fun j n ↦ (hm _ _ (hQ j n) rfl).symm
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℝ≥0∞, (∀ p ∈ Q, p.2 ∈ D → K ≤ p.1) ∧ (K ≠ ⊤ → ∃ n, (W 0 n).2 ∈ D ∧ (arrival (W 0) n : ℝ≥0∞) = K) := by
    by_cases h : ∃ n, (W 0 n).2 ∈ D
    · refine ⟨arrival (W 0) (Nat.find h), fun p hp hpD ↦ ?_, fun _ ↦ ⟨_, Nat.find_spec h, rfl⟩⟩
      obtain ⟨n, rfl⟩ := hQ' 0 p hp (hD 0 hpD)
      exact ENNReal.coe_le_coe.2 ((hgood 0).2.1.monotone (Nat.find_min' h hpD))
    · refine ⟨⊤, fun p hp hpD ↦ ?_, fun h1 ↦ absurd rfl h1⟩
      obtain ⟨n, rfl⟩ := hQ' 0 p hp (hD 0 hpD)
      exact absurd ⟨n, hpD⟩ h
  have hcond : ∀ j n, (arrival (W j) n : ℝ≥0∞) ≤ K ↔ ∀ i < n, (W j i).2 ∉ D := by
    intro j n
    constructor
    · intro h i hi hiD
      exact absurd (h.trans (hK1 _ (hQ j i) hiD)) (not_le.2 (ENNReal.coe_lt_coe.2 ((hgood j).2.1 hi)))
    · intro h
      by_cases hKt : K = ⊤
      · rw [hKt]
        exact le_top
      · obtain ⟨k, hkD, hk⟩ := hK2 hKt
        obtain ⟨i, hi⟩ := hQ' j _ (hQ 0 k) (hD j hkD)
        have h1 : arrival (W j) i = arrival (W 0) k := congrArg Prod.fst hi
        have h2 : (pointPair (W j) i).2 = (pointPair (W 0) k).2 := congrArg Prod.snd hi
        rw [← hk, ← h1]
        refine ENNReal.coe_le_coe.2 ((hgood j).2.1.monotone (not_lt.1 fun h3 ↦ h i h3 ?_))
        change (pointPair (W j) i).2 ∈ D
        rw [h2]
        exact hkD
  let A : ℕ → Set ℝ≥0 := fun j ↦ {s | (∃ n, arrival (W j) n = s) ∧ (s : ℝ≥0∞) ≤ K}
  have hfin : ∀ (j : ℕ) (t : ℝ≥0), (A j ∩ Set.Iic t).Finite := by
    intro j t
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hgood j).2.2.eventually_gt_atTop t)
    refine ((Finset.range N).finite_toSet.image (arrival (W j))).subset ?_
    rintro _ ⟨⟨⟨n, rfl⟩, -⟩, h2⟩
    refine ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h3 ↦ ?_)), rfl⟩
    exact absurd (Set.mem_Iic.1 h2) (not_le.2 (hN n h3))
  have hAQ : ∀ s, s ∈ ⋃ j, A j ↔ (s, m s) ∈ Q ∧ (s : ℝ≥0∞) ≤ K := by
    intro s
    constructor
    · intro h
      obtain ⟨j, ⟨n, rfl⟩, h1⟩ := Set.mem_iUnion.1 h
      rw [hmW]
      exact ⟨hQ j n, h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1.1
      obtain ⟨n, hn⟩ := hQ' j _ h1 hj
      exact Set.mem_iUnion.2 ⟨j, ⟨n, congrArg Prod.fst hn⟩, h2⟩
  refine ⟨K, A, m, hfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    ext s
    constructor
    · rintro ⟨⟨n, rfl⟩, h1⟩
      obtain ⟨k, hk⟩ := hQ' j _ (hQ i n) (hG hij (hmark i n))
      refine ⟨⟨⟨k, congrArg Prod.fst hk⟩, h1⟩, ?_⟩
      rw [hmW]
      exact hmark i n
    · rintro ⟨⟨⟨n, rfl⟩, h1⟩, h2⟩
      rw [hmW] at h2
      obtain ⟨k, hk⟩ := hQ' i _ (hQ j n) h2
      exact ⟨⟨k, congrArg Prod.fst hk⟩, h1⟩
  · intro j
    have hnth : ∀ k, (∀ i < k, (W j i).2 ∉ D) → GapRanks.nthOfSet (A j) k = arrival (W j) k := by
      intro k hk
      refine GapRanks.nthOfSet_eq_coe_iff.2 ⟨⟨⟨k, rfl⟩, (hcond j k).2 hk⟩, ?_⟩
      have hset : A j ∩ Set.Iio (arrival (W j) k) = arrival (W j) '' ((Finset.range k : Finset ℕ) : Set ℕ) := by
        ext s
        constructor
        · rintro ⟨⟨⟨n, rfl⟩, -⟩, h2⟩
          exact ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 ((hgood j).2.1.lt_iff_lt.1 h2)), rfl⟩
        · rintro ⟨n, hn, rfl⟩
          have hn' : n < k := Finset.mem_range.1 (Finset.mem_coe.1 hn)
          exact ⟨⟨⟨n, rfl⟩, (hcond j n).2 fun i hi ↦ hk i (hi.trans hn')⟩, (hgood j).2.1 hn'⟩
      rw [hset, (hgood j).2.1.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    funext n
    unfold stopAfter
    by_cases h : ∀ i < n, (W j i).2 ∉ D
    · rw [ite_eq_left h, row_of_eq m (hnth n h), hmW]
    · rw [ite_eq_right h]
      unfold row
      refine ite_eq_right fun h1 ↦ h ?_
      have h2 := (ENNReal.coe_toNNReal h1).symm
      obtain ⟨⟨⟨k, hk⟩, h3⟩, h4⟩ := GapRanks.nthOfSet_eq_coe_iff.1 h2
      rw [← hk] at h3
      have h5 := (hcond j k).1 h3
      have h6 := (GapRanks.nthOfSet_eq_coe_iff.1 (hnth k h5)).2
      rw [hk, h4] at h6
      have h7 : n = k := by exact_mod_cast h6
      rw [h7]
      exact h5
  · intro s hs
    obtain ⟨h1, h2⟩ := (hAQ s).1 hs
    obtain ⟨j, ⟨n, hn⟩, -⟩ := Set.mem_iUnion.1 hs
    refine ⟨hn ▸ (hgood j).1.trans_le ((hgood j).2.1.monotone (Nat.zero_le n)), h2, fun h3 ↦ ?_, fun h3 ↦ le_antisymm h2 (hK1 _ h1 h3)⟩
    obtain ⟨k, hkD, hk⟩ := hK2 (h3 ▸ ENNReal.coe_ne_top)
    have h4 : arrival (W 0) k = s := ENNReal.coe_injective (hk.trans h3.symm)
    rw [← h4, hmW]
    exact hkD
  · intro h
    obtain ⟨k, hkD, hk⟩ := hK2 h
    exact ⟨arrival (W 0) k, Set.mem_iUnion.2 ⟨0, ⟨k, rfl⟩, hk.le⟩, hk⟩
  · intro r t hrt htK
    have h1 : ∃ j, η ((Set.Ioo r t ×ˢ Set.univ) ∩ Set.univ ×ˢ G j) ≠ 0 := by
      by_contra h
      refine hdense r t hrt (measure_mono_null (t := (Set.univ ×ˢ (⋃ j, G j)ᶜ) ∪ ⋃ j, (Set.Ioo r t ×ˢ Set.univ) ∩ Set.univ ×ˢ G j) ?_
        (measure_union_null hnull (measure_iUnion_null fun j ↦ not_not.1 (not_exists.1 h j))))
      intro p hp
      by_cases h2 : p.2 ∈ ⋃ j, G j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h2
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hp, Set.mem_univ _, hj⟩)
      · exact Or.inl ⟨Set.mem_univ _, h2⟩
    obtain ⟨j, hj⟩ := h1
    have hIoo : MeasurableSet (Set.Ioo r t ×ˢ (Set.univ : Set E)) := measurableSet_Ioo.prod MeasurableSet.univ
    rw [← Measure.restrict_apply hIoo, hpts j, points, Measure.sum_apply _ hIoo] at hj
    obtain ⟨n, hn⟩ : ∃ n, (arrival (W j) n, (W j n).2) ∈ Set.Ioo r t ×ˢ (Set.univ : Set E) := by
      by_contra h
      refine hj (ENNReal.tsum_eq_zero.2 fun n ↦ ?_)
      rw [Measure.dirac_apply' _ hIoo]
      exact Set.indicator_of_notMem (not_exists.1 h n) _
    refine ⟨arrival (W j) n, Set.mem_iUnion.2 ⟨j, ⟨n, rfl⟩, ?_⟩, hn.1.1, hn.1.2⟩
    exact (ENNReal.coe_lt_coe.2 hn.1.2).le.trans htK.le
  · intro ι F hF hrange
    have hcount : (Set.range F).Countable := by
      rw [hrange]
      refine Set.Countable.image (Set.countable_iUnion fun j ↦ ?_) _
      exact (Set.countable_range (arrival (W j))).mono fun s hs ↦ hs.1
    have hL : MeasurableSet ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ K} ×ˢ (Set.univ : Set E)) :=
      (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
    have hrQ : ∀ p, p ∈ Set.range F ↔ p ∈ Q ∧ (p.1 : ℝ≥0∞) ≤ K := by
      intro p
      rw [hrange]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact (hAQ s).1 hs
      · rintro ⟨h1, h2⟩
        have h3 : (p.1, m p.1) = p := Prod.ext rfl (hm _ p h1 rfl).symm
        exact ⟨p.1, (hAQ _).2 ⟨by rw [h3]; exact h1, h2⟩, h3⟩
    refine ext_of_countable_support hcount ?_ ?_ ?_
    · rw [Measure.restrict_apply hcount.measurableSet.compl]
      have h1 : ∀ j, η ((Set.range (pointPair (W j)))ᶜ ∩ Set.univ ×ˢ G j) = 0 := by
        intro j
        have h2 : MeasurableSet (Set.range (pointPair (W j)))ᶜ := (Set.countable_range _).measurableSet.compl
        rw [← Measure.restrict_apply h2, hpts j, points, Measure.sum_apply _ h2]
        refine ENNReal.tsum_eq_zero.2 fun n ↦ ?_
        rw [Measure.dirac_apply' _ h2]
        refine Set.indicator_of_notMem ?_ _
        exact fun h3 ↦ h3 ⟨n, rfl⟩
      refine measure_mono_null ?_ (measure_union_null hnull (measure_iUnion_null h1))
      rintro p ⟨h2, h3⟩
      by_cases h4 : p.2 ∈ ⋃ j, G j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h4
        refine Or.inr (Set.mem_iUnion.2 ⟨j, ?_, Set.mem_univ _, hj⟩)
        rintro ⟨n, hn⟩
        exact h2 ((hrQ p).2 ⟨hn ▸ hQ j n, h3.1⟩)
      · exact Or.inl ⟨Set.mem_univ _, h4⟩
    · rw [Measure.sum_apply _ hcount.measurableSet.compl]
      refine ENNReal.tsum_eq_zero.2 fun i ↦ ?_
      rw [Measure.dirac_apply' _ hcount.measurableSet.compl]
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_range_self i)) _
    · intro p hp
      obtain ⟨h1, h2⟩ := (hrQ p).1 hp
      obtain ⟨i, hi⟩ := hp
      have h3 : ({p} : Set (ℝ≥0 × E)) ∩ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ K} ×ˢ Set.univ = {p} :=
        Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ⟨h2, Set.mem_univ _⟩)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1.1
      obtain ⟨n, hn⟩ := hQ' j p h1 hj
      rw [Measure.restrict_apply (measurableSet_singleton p), h3, ← hn, hone, hn, Measure.sum_apply _ (measurableSet_singleton p),
        tsum_eq_single i]
      · rw [hi, Measure.dirac_apply_of_mem (Set.mem_singleton p)]
      · intro k hk
        rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
        exact Set.indicator_of_notMem (fun h4 ↦ hk (hF ((Set.mem_singleton_iff.1 h4).trans hi.symm))) _

end Points

/-! ### Transfer on the product with the unit interval -/

section Transfer

/-- Transfer: if `V` and `V'` have the same law, then on the product with the unit interval there is
a random element `g` with the law `P₀`, such that `V` is almost surely the value of `V'` at `g`. -/
private lemma exists_seed {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] {V : Ω → T}
    (hV : Measurable V) {V' : Ω₀ → T} (hV' : Measurable V') (h : P.map V = P₀.map V') :
    ∃ g : Ω × unitInterval → Ω₀, Measurable g ∧ (P.prod (volume : Measure unitInterval)).map g = P₀ ∧
      ∀ᵐ z ∂P.prod (volume : Measure unitInterval), V z.1 = V' (g z) := by
  obtain ⟨μ, hμ, hμdis, -⟩ := Kallenberg.Internal.Conditioning.exists_disintegration (P := P₀) hV' measurable_id
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  obtain ⟨g, hg, hgμ⟩ := Kernel.exists_measurable_map_eq_unitInterval μ
  have hcond := Kallenberg.Internal.Conditioning.hasCondDistrib_comp_fst (P := P) μ hV hg hgμ
  have hfst : (P.prod (volume : Measure unitInterval)).map (fun p : Ω × unitInterval ↦ V p.1) = P.map V := by
    have h1 : (P.prod (volume : Measure unitInterval)).map Prod.fst = P := measurePreserving_fst.map_eq
    have h2 : (fun p : Ω × unitInterval ↦ V p.1) = V ∘ Prod.fst := rfl
    rw [h2, ← Measure.map_map hV measurable_fst, h1]
  have hmap : (P.prod (volume : Measure unitInterval)).map
      (fun p : Ω × unitInterval ↦ (V p.1, Function.uncurry g (V p.1, p.2))) = P₀.map fun ω ↦ (V' ω, ω) := by
    refine hcond.map_eq.trans ?_
    rw [hfst, h]
    exact hμdis.symm
  have hgm : Measurable fun p : Ω × unitInterval ↦ Function.uncurry g (V p.1, p.2) :=
    hg.comp ((hV.comp measurable_fst).prodMk measurable_snd)
  have hpm : Measurable fun p : Ω × unitInterval ↦ (V p.1, Function.uncurry g (V p.1, p.2)) := (hV.comp measurable_fst).prodMk hgm
  have hpm' : Measurable fun ω ↦ (V' ω, ω) := hV'.prodMk measurable_id
  refine ⟨_, hgm, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) hmap
    rw [Measure.map_map measurable_snd hpm, Measure.map_map measurable_snd hpm'] at h1
    exact h1.trans Measure.map_id
  · have hD : MeasurableSet {p : T × Ω₀ | p.1 = V' p.2} := measurableSet_eq_fun measurable_fst (hV'.comp measurable_snd)
    have h1 : ∀ᵐ p ∂P₀.map fun ω ↦ (V' ω, ω), p.1 = V' p.2 := (ae_map_iff hpm'.aemeasurable hD).2 (ae_of_all _ fun _ ↦ rfl)
    rw [← hmap] at h1
    exact ae_of_ae_map hpm.aemeasurable h1

/-- A Poisson process has almost surely no points in a set of intensity `0`. -/
private lemma ae_poisson_eq_zero {Ω₀ T : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [MeasurableSpace T] {ζ : Ω₀ → Measure T}
    {μ : Measure T} (hζ : IsPoissonProcess ζ μ P₀) {B : Set T} (hB : MeasurableSet B) (h : μ B = 0) : ∀ᵐ ω ∂P₀, ζ ω B = 0 := by
  have h1 : P₀ {ω | 0 < ζ ω B} = 0 := by
    rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hζ hB, h, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
  exact nonpos_iff_eq_zero.1 (not_lt.1 hω)

/-- A Poisson process with an infinite intensity on the marks has almost surely points in all
intervals of levels. -/
private lemma ae_poisson_dense {Ω₀ : Type*} {E : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] [MeasurableSpace E]
    {ν : Measure E} [SigmaFinite ν] {ζ : Ω₀ → Measure (ℝ≥0 × E)} (hζ : IsPoissonProcess ζ (lebesgueNNReal.prod ν) P₀)
    (hi : ν Set.univ = ∞) : ∀ᵐ ω ∂P₀, ∀ r t : ℝ≥0, r < t → ζ ω (Set.Ioo r t ×ˢ Set.univ) ≠ 0 := by
  have h1 : ∀ᵐ ω ∂P₀, ∀ q q' : ℚ, Real.toNNReal q < Real.toNNReal q' →
      0 < ζ ω (Set.Ioc (Real.toNNReal q) (Real.toNNReal q') ×ˢ Set.univ) := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun q' ↦ ?_
    by_cases hq : Real.toNNReal q < Real.toNNReal q'
    swap
    · exact ae_of_all _ fun ω h ↦ absurd h hq
    have hE : MeasurableSet (Set.Ioc (Real.toNNReal q) (Real.toNNReal q') ×ˢ (Set.univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
    have hne : ((Real.toNNReal q' : ℝ≥0) : ℝ≥0∞) - (Real.toNNReal q : ℝ≥0) ≠ 0 :=
      (tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hq)).ne'
    have h2 : P₀ {ω | 0 < ζ ω (Set.Ioc (Real.toNNReal q) (Real.toNNReal q') ×ˢ Set.univ)} = 1 := by
      rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hζ hE, Measure.prod_prod, hi, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
        ENNReal.mul_top hne, Kallenberg.oneSubExpNeg_spec.2]
    have h3 : ∀ᵐ ω ∂P₀, 0 < ζ ω (Set.Ioc (Real.toNNReal q) (Real.toNNReal q') ×ˢ Set.univ) :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const ((Measure.measurable_coe hE).comp hζ.measurable))).2 h2
    exact h3.mono fun ω h _ ↦ h
  filter_upwards [h1] with ω hω r t hrt h
  obtain ⟨q, -, h2, h3⟩ := (NNReal.lt_iff_exists_rat_btwn r t).1 hrt
  obtain ⟨q', -, h4, h5⟩ := (NNReal.lt_iff_exists_rat_btwn _ t).1 h3
  refine (hω q q' h4).ne' (measure_mono_null (Set.prod_mono_left ?_) h)
  exact fun s hs ↦ ⟨h2.trans hs.1, hs.2.trans_lt h5⟩

end Transfer

/-! ### The rows of the excursions of a path -/

section Paths

variable {S : Type v} [TopologicalSpace S] {a : S}

/-- The sequence of the excursions longer than `h` is the row of the left ends of their gaps, marked
by the excursions. -/
private lemma observedMarks_eq_row (x : CadlagPath S) {h : ℝ≥0} (hh : 0 < h) :
    StoppedMarks.observedMarks a h x = row (longGapStarts (x.timesAt a) h) (x.excursionFrom a) := by
  classical
  funext n
  have h1 := GapRanks.nth_ne_top_iff_of_pos (C := x.timesAt a) hh (n := n)
  unfold StoppedMarks.observedMarks row
  rw [GapRanks.nthOfSet_longGapStarts, longExcursionCount_eq_encard]
  by_cases h2 : (n : ℕ∞) < (longGapStarts (x.timesAt a) h).encard
  · rw [ite_eq_left h2, ite_eq_left (h1.2 h2)]
    rfl
  · rw [ite_eq_right h2, ite_eq_right (h1.not.2 h2)]

/-- The lifetime of the excursion on a gap is infinite if and only if the gap is. -/
private lemma lifetime_excursionFrom_eq_top_iff {x : CadlagPath S} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a)) :
    lifetime a (x.excursionFrom a s) = ⊤ ↔ gapEnd (x.timesAt a) s = ⊤ := by
  have h1 := excursionFrom_mem_excursionPaths hs
  rw [lifetime_eq_excursionLength h1.1, ← h1.2, ENNReal.add_eq_top]
  simp

/-- The gaps longer than `h` are the gaps whose excursion has a lifetime longer than `h`. -/
private lemma mem_longGapStarts_iff {x : CadlagPath S} {s h : ℝ≥0} :
    s ∈ longGapStarts (x.timesAt a) h ↔ s ∈ gapStarts (x.timesAt a) ∧ (h : ℝ≥0∞) < lifetime a (x.excursionFrom a s) := by
  refine and_congr_right fun hs ↦ ?_
  have h1 := excursionFrom_mem_excursionPaths hs
  rw [lifetime_eq_excursionLength h1.1, ← h1.2]
  exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top

end Paths

/-! ### The matching -/

/-- The point measure `μ` on `ℝ₊ × D₀` is matched with the excursions of the path `x` from `a`:
there are a level `K` and an increasing map `f` from the left ends of the gaps to the levels in
`(0, K]`, which takes the value `K` exactly at the infinite gap, if there is one, and has a dense
range in `[0, K]`, such that the points of `μ` with levels in `[0, K]` are the pairs of the level
`f s` and the excursion on the gap with left end `s`. If `K` is finite, it is the level of an
excursion. -/
def MatchRows.Matched {S : Type v} [TopologicalSpace S] [MeasurableSpace S] (a : S) (x : CadlagPath S) (μ : Measure (ℝ≥0 × CadlagPath S)) :
    Prop :=
  ∃ (K : ℝ≥0∞) (f : ℝ≥0 → ℝ≥0), StrictMonoOn f (gapStarts (x.timesAt a)) ∧
    (∀ s ∈ gapStarts (x.timesAt a), 0 < f s ∧ ↑(f s) ≤ K ∧ (↑(f s) = K ↔ gapEnd (x.timesAt a) s = ⊤)) ∧
    (K ≠ ⊤ → ∃ s ∈ gapStarts (x.timesAt a), ↑(f s) = K) ∧
    (∀ r t : ℝ≥0, r < t → ↑t < K → ∃ s ∈ gapStarts (x.timesAt a), r < f s ∧ f s < t) ∧
    μ.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ K} ×ˢ Set.univ) = x.excursionPointMeasure a (fun s ↦ (f s : ℝ))

/-- Let `X` start at `a` and be regenerative at `a`, with an excursion law `ν` of infinite mass.
Then on the product of the probability space with the unit interval there is a Poisson process with
intensity `λ ⊗ ν` whose points are almost surely matched with the excursions of `X`, up to the level
of the infinite excursion, if there is one. -/
theorem MatchRows.exists_matched {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
    {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)} (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) (hi : ν Set.univ = ∞) :
    ∃ ξ : Ω × unitInterval → Measure (ℝ≥0 × CadlagPath S), IsPoissonProcess ξ (lebesgueNNReal.prod ν) (P.prod volume) ∧
      ∀ᵐ z ∂P.prod (volume : Measure unitInterval), MatchRows.Matched a (X z.1) (ξ z) := by
  classical
  have hsf : SigmaFinite ν := isExcursionLaw_sigmaFinite hν
  have hlam : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hcomplete : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hstd : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have hstd1 : StandardBorelSpace (Unit ⊕ CadlagPath S) := standardBorelSpace_unit_sum
  have hstd2 : StandardBorelSpace (Kallenberg.Internal.PointProcesses.FiniteModel.FinModel (ℝ≥0 × CadlagPath S)) :=
    standardBorelSpace_unit_sum (E := (ℕ → ℝ≥0 × CadlagPath S) × ℕ)
  -- the thresholds
  have hcrit : 0 < criticalExcursionLength a X P := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [(excursionLaw_eq_zero_iff h0 hν).2 ((critical_zero_iff_const h0).1 h)] at hi
    simp at hi
  obtain ⟨k, hk0E, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcrit
  have hk0 : 0 < k := ENNReal.coe_pos.mp hk0E
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ≥0, b = seqStep k := ⟨_, rfl⟩
  have hb0 : ∀ j, 0 < b j := fun j ↦ hb ▸ seqStep_pos hk0 j
  have hbanti : Antitone b := by
    intro i j hij
    rw [hb]
    unfold seqStep
    gcongr
  have hbk : ∀ j, (b j : ℝ≥0∞) < criticalExcursionLength a X P := by
    intro j
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ((hbanti (Nat.zero_le j)).trans ?_)) hk
    rw [hb]
    simp [seqStep]
  let G : ℕ → Set (CadlagPath S) := fun j ↦ {u | (b j : ℝ≥0∞) < lifetime a u}
  let D : Set (CadlagPath S) := {u | lifetime a u = ⊤}
  have hGm : ∀ j, MeasurableSet (G j) := fun j ↦ measurableSet_lt measurable_const (measurable_lifetime a)
  have hDm : MeasurableSet D := measurable_lifetime a (measurableSet_singleton ⊤)
  have hGmono : Monotone G := fun i j hij u hu ↦ lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hbanti hij)) hu
  have hDG : ∀ j, D ⊆ G j := by
    intro j u hu
    change (b j : ℝ≥0∞) < lifetime a u
    rw [show lifetime a u = ⊤ from hu]
    exact ENNReal.coe_lt_top
  have hunion : ⋃ j, G j = {u | 0 < lifetime a u} := by
    simp only [G, hb]
    exact iUnion_lifetime_gt_div a hk0
  have hνG : ∀ j, ν (G j) = ν (longExcursions a (b j)) := by
    intro j
    rw [longExcursions_eq_inter_lifetime, Set.inter_comm (excursionPaths a)]
    exact (measure_inter_conull (s := G j) hν.measure_compl).symm
  have hGne : ∀ j, ν (G j) ≠ 0 := fun j ↦ hνG j ▸ hν.measure_ne_zero _ (hb0 j) (hbk j)
  have hGtop : ∀ j, ν (G j) ≠ ∞ := fun j ↦ hνG j ▸ hν.measure_ne_top _ (hb0 j) (hbk j)
  have hGae : ∀ j, G j =ᵐ[ν] longExcursions a (b j) := by
    intro j
    have h1 : ∀ᵐ u ∂ν, u ∈ excursionPaths a := hν.measure_compl
    rw [eventuallyEqSet_iff]
    filter_upwards [h1] with u hu
    rw [longExcursions_eq_inter_lifetime]
    exact ⟨fun h2 ↦ ⟨hu, h2⟩, fun h2 ↦ h2.2⟩
  have hcond : ∀ j, cond ν (longExcursions a (b j)) = cond ν (G j) := by
    intro j
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hνG j, Measure.restrict_congr_set (hGae j)]
  have hcprob : ∀ j, IsProbabilityMeasure (cond ν (G j)) := fun j ↦ cond_isProbabilityMeasure_of_finite (hGne j) (hGtop j)
  have hnullG : ν (⋃ j, G j)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.2 fun u hu ↦ ?_) hν.measure_compl
    rw [hunion]
    change 0 < lifetime a u
    rw [lifetime_eq_excursionLength hu]
    exact hu.1
  -- the model of the Poisson process and its rows
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ = Kallenberg.Internal.PointProcesses.sigmaP (lebesgueNNReal.prod ν) := ⟨_, rfl⟩
  have hP₀prob : IsProbabilityMeasure P₀ := hP₀ ▸ Kallenberg.Internal.PointProcesses.sigmaP_isProbabilityMeasure _
  have hζ : IsPoissonProcess Kallenberg.Internal.PointProcesses.sigmaEta (lebesgueNNReal.prod ν) P₀ := by
    rw [hP₀]
    exact ⟨Kallenberg.Internal.PointProcesses.sigmaEta_measurable, inferInstance, fun B hB hfin ↦ Kallenberg.Internal.PointProcesses.hasLaw_sigma_apply _ hB hfin,
      fun n B hB hfin hdisj ↦ Kallenberg.Internal.PointProcesses.iIndepFun_sigma_apply _ n B hB hfin hdisj⟩
  obtain ⟨ζ, hζeq⟩ : ∃ ζ : (ℕ → Kallenberg.Internal.PointProcesses.FiniteModel.FinModel (ℝ≥0 × CadlagPath S)) → Measure (ℝ≥0 × CadlagPath S),
      ζ = Kallenberg.Internal.PointProcesses.sigmaEta := ⟨_, rfl⟩
  rw [← hζeq] at hζ
  choose W hWm hWi hWl hWae using fun j ↦ exists_ordered_row hζ (hGm j) (hGne j) (hGtop j)
  let V' : (ℕ → Kallenberg.Internal.PointProcesses.FiniteModel.FinModel (ℝ≥0 × CadlagPath S)) → ℕ → ℕ → Unit ⊕ CadlagPath S :=
    fun ω j ↦ stopAfter D fun n ↦ (W j n ω).2
  let V : Ω → ℕ → ℕ → Unit ⊕ CadlagPath S := fun ω j ↦ StoppedMarks.observedMarks a (b j) (X ω)
  have hWm2 : ∀ j, Measurable fun ω n ↦ (W j n ω).2 := fun j ↦ measurable_pi_iff.2 fun n ↦ measurable_snd.comp (hWm j n)
  have hVm' : Measurable V' := measurable_pi_iff.2 fun j ↦ (measurable_stopAfter hDm).comp (hWm2 j)
  have hVm : Measurable V := measurable_pi_iff.2 fun j ↦ StoppedMarks.measurable_observedMarks (P := P) hXm.aemeasurable (b j)
  have hmodel : ∀ᵐ ω ∂P₀, ∃ (K : ℝ≥0∞) (A : ℕ → Set ℝ≥0) (m : ℝ≥0 → CadlagPath S),
      (∀ (j : ℕ) (t : ℝ≥0), (A j ∩ Set.Iic t).Finite) ∧ (∀ i j, i ≤ j → A i = {s ∈ A j | m s ∈ G i}) ∧
      (∀ j, row (A j) m = V' ω j) ∧
      (∀ s ∈ ⋃ j, A j, 0 < s ∧ (s : ℝ≥0∞) ≤ K ∧ ((s : ℝ≥0∞) = K ↔ m s ∈ D)) ∧
      (K ≠ ⊤ → ∃ s ∈ ⋃ j, A j, (s : ℝ≥0∞) = K) ∧
      (∀ r t : ℝ≥0, r < t → (t : ℝ≥0∞) < K → ∃ s ∈ ⋃ j, A j, r < s ∧ s < t) ∧
      ∀ (ι : Type) (F : ι → ℝ≥0 × CadlagPath S), Function.Injective F → Set.range F = (fun s ↦ (s, m s)) '' (⋃ j, A j) →
        (ζ ω).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ K} ×ˢ Set.univ) = Measure.sum fun i ↦ Measure.dirac (F i) := by
    have hnull : ∀ᵐ ω ∂P₀, ζ ω (Set.univ ×ˢ (⋃ j, G j)ᶜ) = 0 :=
      ae_poisson_eq_zero hζ (MeasurableSet.univ.prod (MeasurableSet.iUnion hGm).compl) (by rw [Measure.prod_prod, hnullG, mul_zero])
    filter_upwards [ae_all_iff.2 hWae, hnull, ae_poisson_dense hζ hi] with ω h1 h2 h3
    exact points_array hGmono hDG (fun j ↦ ⟨(h1 j).1, (h1 j).2.1, (h1 j).2.2.1⟩) (fun j ↦ (h1 j).2.2.2) h2 h3
  -- the rows of the excursions
  have hrowX : ∀ ω j, V ω j = row (longGapStarts ((X ω).timesAt a) (b j)) ((X ω).excursionFrom a) := fun ω j ↦
    observedMarks_eq_row (X ω) (hb0 j)
  have hlocX : ∀ ω (j : ℕ) (t : ℝ≥0), (longGapStarts ((X ω).timesAt a) (b j) ∩ Set.Iic t).Finite := fun ω j t ↦
    GapRanks.finite_longGapStarts_Iic (hb0 j) t
  have hdelX : ∀ ω i j, i ≤ j → longGapStarts ((X ω).timesAt a) (b i) =
      {s ∈ longGapStarts ((X ω).timesAt a) (b j) | (X ω).excursionFrom a s ∈ G i} := by
    intro ω i j hij
    ext s
    constructor
    · intro h1
      obtain ⟨h2, h3⟩ := mem_longGapStarts_iff.1 h1
      exact ⟨mem_longGapStarts_iff.2 ⟨h2, lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hbanti hij)) h3⟩, h3⟩
    · rintro ⟨h1, h2⟩
      exact mem_longGapStarts_iff.2 ⟨(mem_longGapStarts_iff.1 h1).1, h2⟩
  have hunionX : ∀ ω, ⋃ j, longGapStarts ((X ω).timesAt a) (b j) = gapStarts ((X ω).timesAt a) := by
    intro ω
    ext s
    constructor
    · intro h1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
      exact hj.1
    · intro h1
      have h2 := excursionFrom_mem_excursionPaths h1
      have h3 : (X ω).excursionFrom a s ∈ ⋃ j, G j := by
        rw [hunion]
        change 0 < lifetime a _
        rw [lifetime_eq_excursionLength h2.1]
        exact h2.1.1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h3
      exact Set.mem_iUnion.2 ⟨j, mem_longGapStarts_iff.2 ⟨h1, hj⟩⟩
  -- the two arrays have the same law
  have hpad : StoppedMarks.pad a = stopAfter D := by
    funext y n
    unfold StoppedMarks.pad stopAfter
    congr
  have hsingle : ∀ j, P.map (fun ω ↦ V ω j) = P₀.map fun ω ↦ V' ω j := by
    intro j
    have hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a (b j) = 0 := fun h1 ↦ absurd ((zero_count_iff_le (hb0 j)).1 h1) (not_le.2 (hbk j))
    have h1 : P.map (fun ω ↦ V ω j) = (Measure.infinitePi fun _ : ℕ ↦ cond ν (G j)).map (stopAfter D) := by
      refine (StoppedMarks.map_padded_marks h𝓕 hX h0 (Or.inl (hb0 j)) hκ).trans ?_
      rw [(hν.hasLaw_first _ (hb0 j) (hbk j)).map_eq, hcond j, hpad]
    have hexp : IsProbabilityMeasure (expMeasure (ν (G j)).toReal) :=
      isProbabilityMeasure_expMeasure (ENNReal.toReal_pos (hGne j) (hGtop j))
    have h2 : ∀ n, P₀.map (fun ω ↦ (W j n ω).2) = cond ν (G j) := by
      intro n
      have h3 := Measure.map_map (μ := P₀) measurable_snd (hWm j n)
      rw [(hWl j n).map_eq, Measure.map_snd_prod, measure_univ, one_smul] at h3
      exact h3.symm
    have h4 : iIndepFun (fun n ω ↦ (W j n ω).2) P₀ := (hWi j).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
    have h5 : P₀.map (fun ω n ↦ (W j n ω).2) = Measure.infinitePi fun n ↦ P₀.map fun ω ↦ (W j n ω).2 :=
      (iIndepFun_iff_map_fun_eq_infinitePi_map fun n ↦ measurable_snd.comp (hWm j n)).1 h4
    simp_rw [h2] at h5
    rw [h1, ← h5, Measure.map_map (measurable_stopAfter hDm) (hWm2 j)]
    rfl
  have hlaw : P.map V = P₀.map V' := by
    have hp1 : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).2 inferInstance
    have hp2 : IsProbabilityMeasure (P₀.map V') := (Measure.isProbabilityMeasure_map_iff hVm'.aemeasurable).2 inferInstance
    refine ext_of_prefix fun n A hA ↦ ?_
    let T : Set (ℕ → Unit ⊕ CadlagPath S) := {w | ∀ i < n, thin (G i) w ∈ A i}
    have hT : MeasurableSet T := by
      have h1 : T = ⋂ i, ⋂ _ : i < n, thin (G i) ⁻¹' A i := by
        ext w
        simp [T]
      rw [h1]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurable_thin (hGm i) (hA i)
    have hVn : Measurable fun ω ↦ V ω n := (measurable_pi_apply n).comp hVm
    have hVn' : Measurable fun ω ↦ V' ω n := (measurable_pi_apply n).comp hVm'
    have h1 : P.map V {w | ∀ i < n, w i ∈ A i} = P.map (fun ω ↦ V ω n) T := by
      rw [Measure.map_apply hVm (measurableSet_prefix n hA), Measure.map_apply hVn hT]
      congr 1
      ext ω
      refine forall₂_congr fun i hi ↦ ?_
      change V ω i ∈ A i ↔ thin (G i) (V ω n) ∈ A i
      rw [hrowX, hrowX, row_eq_thin (hlocX ω n) (hdelX ω i n hi.le)]
    have h2 : P₀.map V' {w | ∀ i < n, w i ∈ A i} = P₀.map (fun ω ↦ V' ω n) T := by
      rw [Measure.map_apply hVm' (measurableSet_prefix n hA), Measure.map_apply hVn' hT]
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hmodel] with ω ⟨K, B, m, hB1, hB2, hB3, _⟩
      refine forall₂_congr fun i hi ↦ ?_
      change V' ω i ∈ A i ↔ thin (G i) (V' ω n) ∈ A i
      rw [← hB3 i, ← hB3 n, row_eq_thin (hB1 n) (hB2 i n hi.le)]
    rw [h1, h2, hsingle n]
  -- the transfer
  obtain ⟨g, hg, hgmap, hgeq⟩ := exists_seed hVm hVm' hlaw
  refine ⟨fun z ↦ ζ (g z), ?_, ?_⟩
  · refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib (hζ.measurable.comp hg) ⟨(hζ.measurable.comp hg).aemeasurable,
      hζ.measurable.aemeasurable, ?_⟩ hζ
    have h1 := Measure.map_map (μ := P.prod (volume : Measure unitInterval)) hζ.measurable hg
    rw [hgmap] at h1
    exact h1.symm
  · filter_upwards [hgeq, ae_of_ae_map hg.aemeasurable (hgmap.symm ▸ hmodel)] with z hz ⟨K, A, m, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_match (hlocX z.1) hA1 (hdelX z.1) hA2 fun j ↦ by rw [hA3 j, ← hrowX, hz]
    rw [hunionX] at hf1 hf2 hf3
    have hfA : ∀ s ∈ gapStarts ((X z.1).timesAt a), f s ∈ ⋃ j, A j := fun s hs ↦ hf2 ▸ Set.mem_image_of_mem f hs
    refine ⟨K, f, hf1, fun s hs ↦ ?_, fun hK ↦ ?_, fun r t hrt htK ↦ ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hA4 _ (hfA s hs)
      refine ⟨h1, h2, h3.trans ?_⟩
      rw [hf3 s hs]
      exact lifetime_excursionFrom_eq_top_iff hs
    · obtain ⟨s', hs', h1⟩ := hA5 hK
      rw [← hf2] at hs'
      obtain ⟨s, hs, rfl⟩ := hs'
      exact ⟨s, hs, h1⟩
    · obtain ⟨s', hs', h1⟩ := hA6 r t hrt htK
      rw [← hf2] at hs'
      obtain ⟨s, hs, rfl⟩ := hs'
      exact ⟨s, hs, h1⟩
    · refine hA7 (gapStarts ((X z.1).timesAt a)) (fun s ↦ ((f s : ℝ).toNNReal, (X z.1).excursionFrom a s)) ?_ ?_
      · intro s t hst
        have h1 := congrArg Prod.fst hst
        simp only [Real.toNNReal_coe] at h1
        exact Subtype.ext (hf1.injOn s.2 t.2 h1)
      · rw [← hf2, Set.image_image]
        ext p
        constructor
        · rintro ⟨s, rfl⟩
          refine ⟨s, s.2, ?_⟩
          simp only [Real.toNNReal_coe, hf3 s s.2]
        · rintro ⟨s, hs, rfl⟩
          refine ⟨⟨s, hs⟩, ?_⟩
          simp only [Real.toNNReal_coe, hf3 s hs]

end Kallenberg.Internal.LocalTime
