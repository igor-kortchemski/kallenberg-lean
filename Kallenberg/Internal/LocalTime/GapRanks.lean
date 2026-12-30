/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapIntervals

/-! # Auxiliary results: Finite predecessors and deletion

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- For `h > 0`, two long gap starts are separated by at least `h`. -/
private lemma longGapStarts_sep {C : Set ℝ≥0} {h : ℝ≥0} {s s' : ℝ≥0}
    (hs : s ∈ longGapStarts C h) (hs' : s' ∈ longGapStarts C h) (hss' : s < s') :
    s + h < s' := by
  have hcoe : ((s + h : ℝ≥0) : ℝ≥0∞) < (s' : ℝ≥0∞) := by
    simpa [NNReal.coe_add] using
      lt_of_lt_of_le hs.2 (gapEnd_le_of_mem_closure hss' hs'.1.1)
  exact ENNReal.coe_lt_coe.mp hcoe

/-- For `h > 0`, only finitely many gaps longer than `h` start before any bounded time. -/
theorem GapRanks.finite_longGapStarts_Iic {C : Set ℝ≥0} {h : ℝ≥0} (hh : 0 < h)
    (t : ℝ≥0) : (longGapStarts C h ∩ Set.Iic t).Finite := by
  let f : ℝ≥0 → ℕ := fun s ↦ ⌊s / h⌋₊
  have hmaps : Set.MapsTo f (longGapStarts C h ∩ Set.Iic t)
      (Finset.range (⌊t / h⌋₊ + 1) : Set ℕ) := by
    intro s hs
    have hst : s ≤ t := hs.2
    have hdiv : s / h ≤ t / h := div_le_div_of_nonneg_right hst hh.le
    have hfloor : f s ≤ ⌊t / h⌋₊ := Nat.floor_le_floor hdiv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hfloor)
  have hinj : Set.InjOn f (longGapStarts C h ∩ Set.Iic t) := by
    intro s hs s' hs' hfs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsep : s + h < s' := longGapStarts_sep hs.1 hs'.1 hlt
      have hdiv : (s + h) / h < s' / h := div_lt_div_of_pos_right hsep hh
      have hdiv' : s / h + 1 < s' / h := by
        simpa [add_div, div_self hh.ne'] using hdiv
      have hle : ((⌊s / h⌋₊ + 1 : ℕ) : ℝ≥0) ≤ s' / h := by
        have h1 : ((⌊s / h⌋₊ : ℕ) : ℝ≥0) ≤ s / h := Nat.floor_le (by positivity)
        calc
          ((⌊s / h⌋₊ + 1 : ℕ) : ℝ≥0) = ((⌊s / h⌋₊ : ℕ) : ℝ≥0) + 1 := by push_cast; rfl
          _ ≤ s / h + 1 := add_le_add_left h1 1
          _ ≤ s' / h := hdiv'.le
      have hfloor : ⌊s / h⌋₊ + 1 ≤ ⌊s' / h⌋₊ := Nat.le_floor hle
      have hltfloor : f s < f s' := by
        simpa [f] using Nat.lt_of_succ_le hfloor
      exact (ne_of_lt hltfloor) hfs
    · have hsep : s' + h < s := longGapStarts_sep hs'.1 hs.1 hlt
      have hdiv : (s' + h) / h < s / h := div_lt_div_of_pos_right hsep hh
      have hdiv' : s' / h + 1 < s / h := by
        simpa [add_div, div_self hh.ne'] using hdiv
      have hle : ((⌊s' / h⌋₊ + 1 : ℕ) : ℝ≥0) ≤ s / h := by
        have h1 : ((⌊s' / h⌋₊ : ℕ) : ℝ≥0) ≤ s' / h := Nat.floor_le (by positivity)
        calc
          ((⌊s' / h⌋₊ + 1 : ℕ) : ℝ≥0) = ((⌊s' / h⌋₊ : ℕ) : ℝ≥0) + 1 := by push_cast; rfl
          _ ≤ s' / h + 1 := add_le_add_left h1 1
          _ ≤ s / h := hdiv'.le
      have hfloor : ⌊s' / h⌋₊ + 1 ≤ ⌊s / h⌋₊ := Nat.le_floor hle
      have hltfloor : f s' < f s := by
        simpa [f] using Nat.lt_of_succ_le hfloor
      exact (ne_of_lt hltfloor) hfs.symm
  exact Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet _)

/-- The `n`-th point of a set `A` of times, in the order of time: the infimum of the points of `A`
having exactly `n` predecessors in `A`, in `[0, ∞]`, and `⊤` if there is no such point. -/
noncomputable def GapRanks.nthOfSet (A : Set ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {s ∈ A | (A ∩ Set.Iio s).encard = n})

/-- The `n`-th point of `longGapStarts C h` is `nthLongGapStart C h n`. -/
theorem GapRanks.nthOfSet_longGapStarts (C : Set ℝ≥0) (h : ℝ≥0) (n : ℕ) :
    GapRanks.nthOfSet (longGapStarts C h) n = nthLongGapStart C h n := rfl

/-- Two points of a set with the same finite number of predecessors are equal. -/
private lemma eq_of_encard_Iio_eq {A : Set ℝ≥0} {s s' : ℝ≥0} {n : ℕ}
    (hs : s ∈ A) (hs' : s' ∈ A)
    (hsrank : (A ∩ Set.Iio s).encard = (n : ℕ∞))
    (hs'rank : (A ∩ Set.Iio s').encard = (n : ℕ∞)) :
    s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have hssub : A ∩ Set.Iio s ⊂ A ∩ Set.Iio s' := by
      refine ⟨fun x hx => ⟨hx.1, lt_trans hx.2 hlt⟩, ?_⟩
      intro hsub
      have hs_in : s ∈ A ∩ Set.Iio s' := ⟨hs, hlt⟩
      exact (lt_irrefl s) (hsub hs_in).2
    have hfin : (A ∩ Set.Iio s).Finite := Set.finite_of_encard_eq_coe hsrank
    have hltcard := hfin.encard_lt_encard hssub
    rw [hsrank, hs'rank] at hltcard
    exact (lt_irrefl _ hltcard).elim
  · exact heq
  · have hssub : A ∩ Set.Iio s' ⊂ A ∩ Set.Iio s := by
      refine ⟨fun x hx => ⟨hx.1, lt_trans hx.2 hgt⟩, ?_⟩
      intro hsub
      have hs'_in : s' ∈ A ∩ Set.Iio s := ⟨hs', hgt⟩
      exact (lt_irrefl s') (hsub hs'_in).2
    have hfin : (A ∩ Set.Iio s').Finite := Set.finite_of_encard_eq_coe hs'rank
    have hltcard := hfin.encard_lt_encard hssub
    rw [hs'rank, hsrank] at hltcard
    exact (lt_irrefl _ hltcard).elim

/-- Characterization of the finite values of `nthOfSet`: `nthOfSet A n = ↑s` iff `s ∈ A` has
exactly `n` predecessors in `A`. No local finiteness assumption is needed. -/
theorem GapRanks.nthOfSet_eq_coe_iff {A : Set ℝ≥0} {n : ℕ} {s : ℝ≥0} :
    GapRanks.nthOfSet A n = (s : ℝ≥0∞) ↔ s ∈ A ∧ (A ∩ Set.Iio s).encard = n := by
  let F : Set ℝ≥0 := {x ∈ A | (A ∩ Set.Iio x).encard = n}
  have hFsub : ∀ {x y : ℝ≥0}, x ∈ F → y ∈ F → x = y := by
    intro x y hx hy
    exact eq_of_encard_Iio_eq hx.1 hy.1 hx.2 hy.2
  constructor
  · intro h
    have hne : GapRanks.nthOfSet A n ≠ ⊤ := by rw [h]; exact ENNReal.coe_ne_top
    have hFne : F.Nonempty := by
      by_contra hne'
      rw [Set.not_nonempty_iff_eq_empty] at hne'
      have htop : GapRanks.nthOfSet A n = ⊤ := by
        simp [GapRanks.nthOfSet, F, hne']
      exact hne htop
    obtain ⟨x, hxF⟩ := hFne
    have hF_eq : F = {x} := by
      ext y
      constructor
      · intro hy
        exact hFsub hy hxF
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hxF
    have hval : GapRanks.nthOfSet A n = (x : ℝ≥0∞) := by
      change sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' F) = (x : ℝ≥0∞)
      rw [hF_eq]
      simp
    rw [hval] at h
    have hxs : x = s := ENNReal.coe_injective h
    subst hxs
    exact ⟨hxF.1, hxF.2⟩
  · rintro ⟨hsA, hsrank⟩
    have hF_eq : F = {s} := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_singleton_iff]
        exact hFsub hx ⟨hsA, hsrank⟩
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hsA, hsrank⟩
    change sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' F) = (s : ℝ≥0∞)
    rw [hF_eq]
    simp

/-- Characterization of the finite values of `nthLongGapStart`: `nthLongGapStart C h n = ↑s` iff
`s` is the left end of a gap longer than `h` with exactly `n` such gaps before it. No local
finiteness assumption is needed. -/
theorem GapRanks.nth_eq_coe_iff {C : Set ℝ≥0} {h : ℝ≥0} {n : ℕ} {s : ℝ≥0} :
    nthLongGapStart C h n = (s : ℝ≥0∞) ↔
      s ∈ longGapStarts C h ∧ (longGapStarts C h ∩ Set.Iio s).encard = n := by
  rw [← GapRanks.nthOfSet_longGapStarts]
  exact GapRanks.nthOfSet_eq_coe_iff

/-- A set locally finite on the left has finitely many predecessors for each of its points. -/
private lemma finite_Iio_of_locallyFinite {A : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) (s : ℝ≥0) :
    (A ∩ Set.Iio s).Finite :=
  (hloc s).subset (fun _ hx => ⟨hx.1, le_of_lt hx.2⟩)

/-- For a set locally finite on the left, the number of predecessors strictly increases along the
set. -/
theorem GapRanks.encard_Iio_lt_encard_Iio {A : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {s s' : ℝ≥0}
    (hs : s ∈ A) (hss' : s < s') :
    (A ∩ Set.Iio s).encard < (A ∩ Set.Iio s').encard := by
  have hssub : A ∩ Set.Iio s ⊂ A ∩ Set.Iio s' := by
    refine ⟨fun x hx => ⟨hx.1, lt_trans hx.2 hss'⟩, ?_⟩
    intro hsub
    have hs_in : s ∈ A ∩ Set.Iio s' := ⟨hs, hss'⟩
    exact (lt_irrefl s) (hsub hs_in).2
  exact (finite_Iio_of_locallyFinite hloc s).encard_lt_encard hssub

/-- The order of two points with finite predecessor encardinalities is the order of those
encardinalities. -/
theorem GapRanks.lt_of_encard_Iio_lt_encard_Iio {A : Set ℝ≥0} {s s' : ℝ≥0}
    (h : (A ∩ Set.Iio s).encard < (A ∩ Set.Iio s').encard) :
    s < s' := by
  by_contra hnot
  rw [not_lt] at hnot
  have hle : (A ∩ Set.Iio s').encard ≤ (A ∩ Set.Iio s).encard :=
    Set.encard_mono (fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hnot⟩)
  exact (not_lt_of_ge hle) h

/-- Sorting the finite truncation `A ∩ Iic m` enumerates its points with their global `A`-ranks. -/
private lemma encard_Iio_orderEmbOfFin {A : Set ℝ≥0} {m : ℝ≥0}
    (hTfin : (A ∩ Set.Iic m).Finite) (j : Fin hTfin.toFinset.card) :
    hTfin.toFinset.orderEmbOfFin rfl j ∈ A ∧
      (A ∩ Set.Iio (hTfin.toFinset.orderEmbOfFin rfl j)).encard = j.1 := by
  classical
  let e : Fin hTfin.toFinset.card ↪o ℝ≥0 := hTfin.toFinset.orderEmbOfFin rfl
  let x : ℝ≥0 := e j
  have hxT : x ∈ A ∩ Set.Iic m := hTfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ j)
  refine ⟨hxT.1, ?_⟩
  have hxle : x ≤ m := hxT.2
  have hset : A ∩ Set.Iio x = (hTfin.toFinset.filter (fun y => y < x) : Finset ℝ≥0) := by
    ext y
    constructor
    · intro hy
      have hyT : y ∈ A ∩ Set.Iic m := ⟨hy.1, le_of_lt (lt_of_lt_of_le hy.2 hxle)⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hTfin.mem_toFinset.mpr hyT, hy.2⟩)
    · intro hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      have hyT : y ∈ A ∩ Set.Iic m := hTfin.mem_toFinset.mp hy.1
      exact ⟨hyT.1, hy.2⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  have hfilter : hTfin.toFinset.filter (fun y => y < x) =
      (Finset.univ.filter (fun i : Fin hTfin.toFinset.card => e i < x)).image e := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (s := hTfin.toFinset)
      (k := hTfin.toFinset.card) rfl]
    ext y
    constructor
    · intro hy
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨⟨i, rfl⟩, hy_lt⟩ := hy
      exact ⟨i, hy_lt, rfl⟩
    · intro hy
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨i, hi_lt, rfl⟩ := hy
      exact ⟨⟨i, rfl⟩, hi_lt⟩
  have hcard_filter :
      (Finset.univ.filter (fun i : Fin hTfin.toFinset.card => e i < x)).card = j.1 := by
    have hset_fin : Finset.univ.filter (fun i : Fin hTfin.toFinset.card => e i < x) =
        Finset.Iio j := by
      ext i
      simp [x, e, OrderEmbedding.lt_iff_lt]
    rw [hset_fin, Fin.card_Iio]
  rw [hfilter, Finset.card_image_of_injective _ e.injective, hcard_filter]

/-- For a set of times locally finite on the left, every natural number below its encardinality is
the number of predecessors of some point of the set. -/
theorem GapRanks.exists_encard_Iio_eq {A : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {n : ℕ}
    (hn : (n : ℕ∞) < A.encard) :
    ∃ s ∈ A, (A ∩ Set.Iio s).encard = n := by
  classical
  have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ A.encard := by
    revert hn
    induction A.encard using ENat.recTopCoe with
    | top => intro _; exact le_top
    | coe m =>
      intro hn
      rw [ENat.natCast_le_natCast]
      exact Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hn)
  obtain ⟨B, hBA, hBcard⟩ := Set.exists_subset_encard_eq hsucc
  have hBfin : B.Finite := Set.finite_of_encard_eq_coe hBcard
  have hBne : B.Nonempty :=
    Set.nonempty_of_encard_ne_zero (by
      rw [hBcard]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  let m : ℝ≥0 := hBfin.toFinset.max' (hBfin.toFinset_nonempty.mpr hBne)
  have hBle : ∀ b ∈ B, b ≤ m := by
    intro b hb
    exact Finset.le_max' _ b (hBfin.mem_toFinset.mpr hb)
  let T : Set ℝ≥0 := A ∩ Set.Iic m
  have hTfin : T.Finite := hloc m
  have hBT : B ⊆ T := fun b hb => ⟨hBA hb, hBle b hb⟩
  have hcard_le : ((n + 1 : ℕ) : ℕ∞) ≤ (hTfin.toFinset.card : ℕ∞) := by
    have hle := Set.encard_mono hBT
    rwa [hBcard, hTfin.encard_eq_coe_toFinset_card] at hle
  have hn_lt : n < hTfin.toFinset.card :=
    Nat.lt_of_succ_le (ENat.natCast_le_natCast.mp hcard_le)
  let j : Fin hTfin.toFinset.card := ⟨n, hn_lt⟩
  let s : ℝ≥0 := hTfin.toFinset.orderEmbOfFin rfl j
  have hs := encard_Iio_orderEmbOfFin hTfin j
  exact ⟨s, hs.1, hs.2⟩

/-- For a set locally finite on the left, `nthOfSet A n` is finite iff `n < A.encard`. -/
theorem GapRanks.nthOfSet_ne_top_iff {A : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {n : ℕ} :
    GapRanks.nthOfSet A n ≠ ⊤ ↔ (n : ℕ∞) < A.encard := by
  constructor
  · intro h
    let F : Set ℝ≥0 := {s ∈ A | (A ∩ Set.Iio s).encard = n}
    have hFne : F.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have htop : GapRanks.nthOfSet A n = ⊤ := by
        change sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' F) = ⊤
        rw [hne]
        simp
      exact h htop
    obtain ⟨s, hsF⟩ := hFne
    have hssub : A ∩ Set.Iio s ⊂ A := by
      refine ⟨fun x hx => hx.1, ?_⟩
      intro hsub
      exact (lt_irrefl s) (hsub hsF.1).2
    have hfin : (A ∩ Set.Iio s).Finite := Set.finite_of_encard_eq_coe hsF.2
    have hlt := hfin.encard_lt_encard hssub
    rw [hsF.2] at hlt
    exact hlt
  · intro hn
    obtain ⟨s, hsA, hsrank⟩ := GapRanks.exists_encard_Iio_eq hloc hn
    have hval : GapRanks.nthOfSet A n = (s : ℝ≥0∞) :=
      GapRanks.nthOfSet_eq_coe_iff.mpr ⟨hsA, hsrank⟩
    rw [hval]
    exact ENNReal.coe_ne_top

/-- For a collection of long gap starts locally finite on the left, `nthLongGapStart C h n` is
finite iff `n < (longGapStarts C h).encard`. -/
theorem GapRanks.nth_ne_top_iff {C : Set ℝ≥0} {h : ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (longGapStarts C h ∩ Set.Iic t).Finite) {n : ℕ} :
    nthLongGapStart C h n ≠ ⊤ ↔ (n : ℕ∞) < (longGapStarts C h).encard := by
  rw [← GapRanks.nthOfSet_longGapStarts]
  exact GapRanks.nthOfSet_ne_top_iff hloc

/-- For `h > 0`, `nthLongGapStart C h n` is finite iff `n < (longGapStarts C h).encard`. -/
theorem GapRanks.nth_ne_top_iff_of_pos {C : Set ℝ≥0} {h : ℝ≥0} (hh : 0 < h) {n : ℕ} :
    nthLongGapStart C h n ≠ ⊤ ↔ (n : ℕ∞) < (longGapStarts C h).encard :=
  GapRanks.nth_ne_top_iff (GapRanks.finite_longGapStarts_Iic hh)

/-- For a set locally finite on the left, the finite values of `nthOfSet` strictly increase. -/
theorem GapRanks.nthOfSet_lt_succ {A : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) {n : ℕ}
    (h : GapRanks.nthOfSet A (n + 1) ≠ ⊤) :
    GapRanks.nthOfSet A n < GapRanks.nthOfSet A (n + 1) := by
  have hn_succ : ((n + 1 : ℕ) : ℕ∞) < A.encard :=
    (GapRanks.nthOfSet_ne_top_iff hloc).mp h
  have hn : (n : ℕ∞) < A.encard :=
    lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) hn_succ
  have hn_ne : GapRanks.nthOfSet A n ≠ ⊤ :=
    (GapRanks.nthOfSet_ne_top_iff hloc).mpr hn
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn_ne
  obtain ⟨s', hs'⟩ := WithTop.ne_top_iff_exists.mp h
  have hrank_s : (A ∩ Set.Iio s).encard = n :=
    (GapRanks.nthOfSet_eq_coe_iff.mp hs.symm).2
  have hrank_s' : (A ∩ Set.Iio s').encard = n + 1 :=
    (GapRanks.nthOfSet_eq_coe_iff.mp hs'.symm).2
  have hlt_rank : (A ∩ Set.Iio s).encard < (A ∩ Set.Iio s').encard := by
    rw [hrank_s, hrank_s']
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
  have hss' : s < s' := GapRanks.lt_of_encard_Iio_lt_encard_Iio hlt_rank
  rw [← hs, ← hs']
  exact ENNReal.coe_lt_coe.mpr hss'

/-- For a collection of long gap starts locally finite on the left, the finite values of
`nthLongGapStart` strictly increase. -/
theorem GapRanks.nth_lt_succ {C : Set ℝ≥0} {h : ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (longGapStarts C h ∩ Set.Iic t).Finite) {n : ℕ}
    (hn : nthLongGapStart C h (n + 1) ≠ ⊤) :
    nthLongGapStart C h n < nthLongGapStart C h (n + 1) := by
  have hn' : GapRanks.nthOfSet (longGapStarts C h) (n + 1) ≠ ⊤ := by
    simpa [GapRanks.nthOfSet_longGapStarts] using hn
  simpa [GapRanks.nthOfSet_longGapStarts] using
    GapRanks.nthOfSet_lt_succ hloc hn'

/-- For `h > 0`, the finite values of `nthLongGapStart` strictly increase. -/
theorem GapRanks.nth_lt_succ_of_pos {C : Set ℝ≥0} {h : ℝ≥0} (hh : 0 < h) {n : ℕ}
    (hn : nthLongGapStart C h (n + 1) ≠ ⊤) :
    nthLongGapStart C h n < nthLongGapStart C h (n + 1) :=
  GapRanks.nth_lt_succ (GapRanks.finite_longGapStarts_Iic hh) hn

/-- Check of `nthLongGapStart`: for `h > 0`, the finite values enumerate the left ends of the gaps
longer than `h`, in increasing order. -/
theorem range_nthLongGapStart {C : Set ℝ≥0} {h : ℝ≥0} (hh : 0 < h) :
    {s : ℝ≥0 | ∃ n, nthLongGapStart C h n = s} = longGapStarts C h ∧
      ∀ n, nthLongGapStart C h (n + 1) ≠ ⊤ →
        nthLongGapStart C h n < nthLongGapStart C h (n + 1) := by
  constructor
  · ext s
    constructor
    · rintro ⟨n, hn⟩
      exact (GapRanks.nth_eq_coe_iff.mp hn).1
    · intro hs
      have hfin : (longGapStarts C h ∩ Set.Iio s).Finite :=
        (GapRanks.finite_longGapStarts_Iic hh s).subset (fun _ hx => ⟨hx.1, le_of_lt hx.2⟩)
      refine ⟨(longGapStarts C h ∩ Set.Iio s).encard.toNat, ?_⟩
      exact GapRanks.nth_eq_coe_iff.mpr ⟨hs, hfin.encard_eq_coe⟩
  · intro n hn
    exact GapRanks.nth_lt_succ_of_pos hh hn

/-- For `B ⊆ A` with `A` locally finite on the left, the number of points of `B` before the
`A`-point of rank `i` counts the `A`-ranks `j < i` whose `A`-point lies in `B`. -/
theorem GapRanks.rank_in_subset {A B : Set ℝ≥0}
    (hloc : ∀ t : ℝ≥0, (A ∩ Set.Iic t).Finite) (hBA : B ⊆ A)
    {i : ℕ} {s : ℝ≥0} (his : GapRanks.nthOfSet A i = (s : ℝ≥0∞)) :
    (B ∩ Set.Iio s).encard =
      ({j : ℕ | j < i ∧ ∃ t ∈ B, GapRanks.nthOfSet A j = (t : ℝ≥0∞)} : Set ℕ).encard := by
  classical
  have hsA : s ∈ A := (GapRanks.nthOfSet_eq_coe_iff.mp his).1
  have hrank_s : (A ∩ Set.Iio s).encard = i :=
    (GapRanks.nthOfSet_eq_coe_iff.mp his).2
  let T : Set ℝ≥0 := A ∩ Set.Iic s
  have hTfin : T.Finite := hloc s
  let k : ℕ := hTfin.toFinset.card
  let e : Fin k ↪o ℝ≥0 := hTfin.toFinset.orderEmbOfFin rfl
  have hsT : s ∈ T := ⟨hsA, le_rfl⟩
  have hs_mem : s ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr hsT
  have hs_image : s ∈ Finset.image e Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ]
    exact hs_mem
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hs_image
  have hp_rank : (A ∩ Set.Iio (e p)).encard = p.1 := (encard_Iio_orderEmbOfFin hTfin p).2
  have hpi : p.1 = i := by
    have h1 : (p.1 : ℕ∞) = (i : ℕ∞) := by
      rw [← hp_rank, hp, hrank_s]
    exact ENat.natCast_inj.mp h1
  have hi : i < k := by
    have hp_lt : p.1 < k := p.2
    rwa [hpi] at hp_lt
  have hsi : e ⟨i, hi⟩ = s := by
    have hp_eq : p = ⟨i, hi⟩ := Fin.ext hpi
    rwa [hp_eq] at hp
  let S : Set (Fin k) := {j : Fin k | j < ⟨i, hi⟩ ∧ e j ∈ B}
  have hB_eq : B ∩ Set.Iio s = e '' S := by
    ext x
    constructor
    · intro hx
      have hxT : x ∈ A ∩ Set.Iic s := ⟨hBA hx.1, le_of_lt hx.2⟩
      have hx_mem : x ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr hxT
      have hx_image : x ∈ Finset.image e Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact hx_mem
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx_image
      have hj_lt : j < ⟨i, hi⟩ := by
        rw [← e.lt_iff_lt]
        rw [hsi]
        exact hx.2
      exact ⟨j, ⟨hj_lt, hx.1⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hjT : e j ∈ A ∩ Set.Iic s := by
        have hmem : e j ∈ hTfin.toFinset := Finset.orderEmbOfFin_mem _ _ j
        exact hTfin.mem_toFinset.mp hmem
      have hj_lt_s : e j < s := by
        rw [← hsi]
        exact e.lt_iff_lt.mpr hj.1
      exact ⟨hj.2, hj_lt_s⟩
  let R : Set ℕ := {j : ℕ | j < i ∧ ∃ t ∈ B, GapRanks.nthOfSet A j = (t : ℝ≥0∞)}
  have hR_eq : R = Fin.val '' S := by
    ext n
    constructor
    · intro hn
      rw [Set.mem_ofPred_eq] at hn
      obtain ⟨hn_lt, t, htB, hnt⟩ := hn
      have htA : t ∈ A := (GapRanks.nthOfSet_eq_coe_iff.mp hnt).1
      have htrank : (A ∩ Set.Iio t).encard = n :=
        (GapRanks.nthOfSet_eq_coe_iff.mp hnt).2
      have hlt_rank : (A ∩ Set.Iio t).encard < (A ∩ Set.Iio s).encard := by
        rw [htrank, hrank_s]
        exact ENat.natCast_lt_natCast.mpr hn_lt
      have hts : t < s := GapRanks.lt_of_encard_Iio_lt_encard_Iio hlt_rank
      have htT : t ∈ A ∩ Set.Iic s := ⟨htA, le_of_lt hts⟩
      have ht_mem : t ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr htT
      have ht_image : t ∈ Finset.image e Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact ht_mem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ht_image
      have hj_lt : j < ⟨i, hi⟩ := by
        rw [← e.lt_iff_lt]
        rw [hj, hsi]
        exact hts
      have hj_val : j.1 = n := by
        have hrank_j : (A ∩ Set.Iio (e j)).encard = j.1 := (encard_Iio_orderEmbOfFin hTfin j).2
        rw [hj] at hrank_j
        exact ENat.natCast_inj.mp (hrank_j.symm.trans htrank)
      refine ⟨j, ⟨hj_lt, ?_⟩, hj_val⟩
      rw [hj]
      exact htB
    · rintro ⟨j, hjS, rfl⟩
      obtain ⟨hj_lt, hjB⟩ := hjS
      have hjA : e j ∈ A := (encard_Iio_orderEmbOfFin hTfin j).1
      have hj_rank : (A ∩ Set.Iio (e j)).encard = j.1 := (encard_Iio_orderEmbOfFin hTfin j).2
      have hval : GapRanks.nthOfSet A j.1 = (e j : ℝ≥0∞) :=
        GapRanks.nthOfSet_eq_coe_iff.mpr ⟨hjA, hj_rank⟩
      exact ⟨by simpa using (Fin.lt_def.mp hj_lt), e j, hjB, hval⟩
  rw [hB_eq, Set.InjOn.encard_image e.injective.injOn]
  change S.encard = R.encard
  rw [hR_eq, Set.InjOn.encard_image Fin.val_injective.injOn]

end Kallenberg.Internal.LocalTime
