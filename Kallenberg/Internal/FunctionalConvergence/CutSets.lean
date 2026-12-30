/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Mathlib.Data.Finset.Sort

/-! # Auxiliary results: Finite cut sets and partition encoding

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`.

A partition of `[0, t)` into finitely many intervals `[u k, u (k + 1))` is encoded by the finite set
`C` of the left endpoints of its intervals. Two times lie in the same interval exactly when they are
above the same elements of `C`. In this form the modified modulus `modifiedModulus x t h` is
compared with bounds `b` without any indexing of the partition:
* `CutSets.bound`: a set of cuts with spacings at least `h` and oscillations at most `b` gives
  `modifiedModulus x t h ≤ b`;
* `CutSets.exists_finset_of_modifiedModulus_lt`: if `modifiedModulus x t h < b`, such a set exists,
  with a bound `a < b` for the oscillations;
* `CutSets.modifiedModulus_zero`: the modified modulus vanishes at `t = 0`. -/

@[expose] public section

open scoped ENNReal NNReal

namespace Kallenberg.Internal.FunctionalConvergence.CutSets

/-- The finite set `C` is the set of the left endpoints of a partition of `[0, t)` into intervals of
length at least `h`, except that the last one may be shorter: `C` contains `0`, its elements are
smaller than `t`, and distinct elements are at distance at least `h`. -/
def Fits (t : ℝ≥0) (h : ℝ) (C : Finset ℝ≥0) : Prop :=
  0 ∈ C ∧ (∀ c ∈ C, c < t) ∧ ∀ a ∈ C, ∀ b ∈ C, a < b → h ≤ (b : ℝ) - a

/-- The path `x` oscillates by at most `b` between two times of `[0, t)` that no element of `C`
separates. -/
def Quiet {S : Type*} [PseudoMetricSpace S] (x : ℝ≥0 → S) (t : ℝ≥0) (C : Finset ℝ≥0) (b : ℝ≥0∞) : Prop :=
  ∀ r s : ℝ≥0, r < t → s < t → (∀ c ∈ C, c ≤ r ↔ c ≤ s) → edist (x r) (x s) ≤ b

variable {S : Type*} [PseudoMetricSpace S] {x : ℝ≥0 → S} {t : ℝ≥0} {h : ℝ} {b : ℝ≥0∞}

/-- A set of cuts of `[0, t)` with spacings at least `h`, between which the path oscillates by at
most `b`, bounds the modified modulus by `b`. -/
theorem bound {C : Finset ℝ≥0} (hc : Fits t h C) (hq : Quiet x t C b) : modifiedModulus x t h ≤ b := by
  obtain ⟨h0, hlt, hsep⟩ := hc
  have hcard : (insert t C).card = C.card + 1 := Finset.card_insert_of_notMem fun ht ↦ (hlt t ht).false
  set u := (insert t C).orderEmbOfFin hcard with hu
  have hmem (i) : u i = t ∨ u i ∈ C := Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ hcard i)
  have hle (i) : u i ≤ t := (hmem i).elim (fun e ↦ e.le) fun hi ↦ (hlt _ hi).le
  have hex {c : ℝ≥0} (hcm : c ∈ insert t C) : ∃ i, u i = c := by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hcard] at hcm
    exact hcm
  have hzero : u 0 = 0 := by
    obtain ⟨i, hi⟩ := hex (Finset.mem_insert_of_mem h0)
    exact le_antisymm (hi ▸ u.monotone (Fin.zero_le i)) zero_le
  have hlast : u (Fin.last _) = t := by
    obtain ⟨i, hi⟩ := hex (Finset.mem_insert_self t C)
    exact le_antisymm (hle _) (hi ▸ u.monotone (Fin.le_last i))
  have hleft (k : Fin C.card) : u k.castSucc ∈ C :=
    (hmem _).resolve_left ((u.strictMono k.castSucc_lt_succ).trans_le (hle _)).ne
  refine iInf_le_of_le C.card <| iInf_le_of_le u <| iInf_le_of_le ⟨u.strictMono, hzero, hlast, fun k hk ↦ ?_⟩ ?_
  · exact hsep _ (hleft k) _ ((hmem _).resolve_left hk.ne) (u.strictMono k.castSucc_lt_succ)
  · refine iSup_le fun k ↦ iSup₂_le fun r hr ↦ iSup₂_le fun s hs ↦
      hq r s (hr.2.trans_le (hle _)) (hs.2.trans_le (hle _)) fun c hcC ↦ ?_
    obtain ⟨j, rfl⟩ := hex (Finset.mem_insert_of_mem hcC)
    rcases le_or_gt j k.castSucc with hj | hj
    · exact iff_of_true ((u.monotone hj).trans hr.1) ((u.monotone hj).trans hs.1)
    · have hj' : u k.succ ≤ u j := u.monotone (Fin.castSucc_lt_iff_succ_le.1 hj)
      exact iff_of_false (hr.2.trans_le hj').not_ge (hs.2.trans_le hj').not_ge

/-- Every time before the last point of a finite increasing sequence that starts at `0` lies in one
of its intervals. -/
private theorem exists_cell {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hzero : u 0 = 0) {r : ℝ≥0}
    (hr : r < u (Fin.last n)) : ∃ k : Fin n, r ∈ Set.Ico (u k.castSucc) (u k.succ) := by
  by_contra hne
  have key (i : Fin (n + 1)) : u i ≤ r := by
    induction i using Fin.induction with
    | zero => exact hzero.trans_le zero_le
    | succ k ih => exact not_lt.1 fun hk ↦ hne ⟨k, ih, hk⟩
  exact (key _).not_gt hr

/-- If the modified modulus is smaller than `b`, some set of cuts of `[0, t)` has spacings at least
`h`, and the path oscillates between its cuts by at most some `a < b`. -/
theorem exists_finset_of_modifiedModulus_lt (ht : 0 < t) (hm : modifiedModulus x t h < b) : ∃ C, Fits t h C ∧ ∃ a < b, Quiet x t C a := by
  simp only [modifiedModulus, iInf_lt_iff] at hm
  obtain ⟨n, u, ⟨hu, hzero, hlast, hsep⟩, hb⟩ := hm
  have hltt (i : Fin n) : u i.castSucc < t := hlast ▸ hu i.castSucc_lt_last
  refine ⟨Finset.univ.image fun i : Fin n ↦ u i.castSucc, ⟨?_, ?_, ?_⟩, _, hb, fun r s hr hs hrs ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_cell hzero (hlast.symm ▸ ht)
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, le_antisymm hk.1 zero_le⟩
  · simpa using hltt
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    intro i j hij
    have hle : u i.succ ≤ u j.castSucc := hu.monotone (Fin.castSucc_lt_iff_succ_le.1 (hu.lt_iff_lt.1 hij))
    have hle' : (u i.succ : ℝ) ≤ u j.castSucc := hle
    linarith [hsep i (hle.trans_lt (hltt j))]
  · obtain ⟨k, hk⟩ := exists_cell hzero (hlast.symm ▸ hr)
    obtain ⟨l, hl⟩ := exists_cell hzero (hlast.symm ▸ hs)
    have hkl : k = l := by
      have h1 : u k.castSucc ≤ s := (hrs _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1 hk.1
      have h2 : u l.castSucc ≤ r := (hrs _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).2 hl.1
      have h3 := hu.lt_iff_lt.1 (h1.trans_lt hl.2)
      have h4 := hu.lt_iff_lt.1 (h2.trans_lt hk.2)
      rw [Fin.castSucc_lt_succ_iff] at h3 h4
      exact le_antisymm h3 h4
    subst hkl
    exact le_iSup_of_le k <| le_iSup₂_of_le r hk <| le_iSup₂_of_le s hl le_rfl

/-- The modified modulus on the empty interval `[0, 0)` vanishes. -/
theorem modifiedModulus_zero (x : ℝ≥0 → S) (h : ℝ) : modifiedModulus x 0 h = 0 := by
  refine nonpos_iff_eq_zero.1 <| iInf_le_of_le 0 <| iInf_le_of_le (fun _ ↦ 0) <|
    iInf_le_of_le ⟨Subsingleton.strictMono (α := Fin 1) _, rfl, rfl, fun k ↦ k.elim0⟩ ?_
  exact iSup_le fun k ↦ k.elim0

end Kallenberg.Internal.FunctionalConvergence.CutSets
