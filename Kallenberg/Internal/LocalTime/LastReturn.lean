/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapObservations
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.LocalTime.RegenerativeLaws
public import Kallenberg.LocalTime.RegenerativeSets
public import Kallenberg.LocalTime.FiveTypes
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Probability.Process.Stopping
import all Kallenberg.Internal.LocalTime.GapPaths

/-! # Auxiliary results: Existence dichotomy and terminal mark

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LongExcursionRows`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

universe u v

/-! ### Deterministic facts on entry times and gaps -/

/-- If the long gap start set is empty and `0` belongs to the visit set, then the visit set is
unbounded. -/
private lemma exists_gt_of_longGapStarts_empty {C : Set ℝ≥0} {h : ℝ≥0} (h0 : (0 : ℝ≥0) ∈ C)
    (hZ : longGapStarts C h = ∅) (T : ℝ≥0) : ∃ t ∈ C, T < t := by
  by_contra hb
  push Not at hb
  have hCsub : C ⊆ Set.Iic T := fun t ht ↦ hb t ht
  have hclsub : closure C ⊆ Set.Iic T := closure_minimal hCsub isClosed_Iic
  have hnonempty : (closure C).Nonempty := ⟨0, subset_closure h0⟩
  have hbdd : BddAbove (closure C) := ⟨T, fun x hx ↦ hclsub hx⟩
  let M : ℝ≥0 := sSup (closure C)
  have hMcl : M ∈ closure C := isClosed_closure.csSup_mem hnonempty hbdd
  have hMle : ∀ t ∈ C, t ≤ M := fun t ht ↦ le_csSup hbdd (subset_closure ht)
  have hgap : gapEnd C M = ⊤ := by
    unfold gapEnd
    have hempty : {t : ℝ≥0 | M < t ∧ t ∈ C} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht
      exact not_lt_of_ge (hMle t ht.2) ht.1
    rw [hempty]
    simp
  have hMlong : M ∈ longGapStarts C h := by
    refine ⟨⟨hMcl, ?_⟩, ?_⟩
    · rw [hgap]
      exact ENNReal.coe_lt_top
    · rw [hgap]
      exact ENNReal.coe_lt_top
  rw [hZ] at hMlong
  simp at hMlong

/-- An unbounded set has finite entry time after any time. -/
private lemma entryTime_ne_top_of_unbounded {C : Set ℝ≥0} (hC : ∀ T : ℝ≥0, ∃ t ∈ C, T < t)
    (r : ℝ≥0) : entryTime C r ≠ ⊤ := by
  obtain ⟨t, htC, hrt⟩ := hC r
  have hle : entryTime C r ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, ⟨hrt.le, htC⟩, rfl⟩
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hle

/-- A set of gap starts up to `t` is finite when the visit set is locally finite and contains `0`.
-/
private lemma finite_gapStarts_Iic_of_finite_inter {C : Set ℝ≥0}
    (hC : ∀ t, (C ∩ Set.Iic t).Finite) (h0 : (0 : ℝ≥0) ∈ C) (t : ℝ≥0) :
    (gapStarts C ∩ Set.Iic t).Finite := by
  classical
  let S : Set ℝ≥0 := gapStarts C ∩ Set.Iic t
  have hno_right : ∀ s : ℝ≥0, s ∈ gapStarts C →
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ C, s < u → s + δ ≤ u := by
    intro s hs
    rcases eq_or_ne (gapEnd C s) ⊤ with htop | hne
    · refine ⟨1, zero_lt_one, fun u hu hsu ↦ ?_⟩
      have hle : gapEnd C s ≤ (u : ℝ≥0∞) := sInf_le ⟨u, ⟨hsu, hu⟩, rfl⟩
      rw [htop] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top u))
    · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hne
      have hsg : s < g := ENNReal.coe_lt_coe.mp (by simpa [← hg] using hs.2)
      obtain ⟨u0, hsu0, hu0g⟩ := exists_between hsg
      refine ⟨u0 - s, tsub_pos_of_lt hsu0, fun u hu hsu ↦ ?_⟩
      have hle : gapEnd C s ≤ (u : ℝ≥0∞) := sInf_le ⟨u, ⟨hsu, hu⟩, rfl⟩
      rw [← hg] at hle
      have hgu : g ≤ u := ENNReal.coe_le_coe.mp hle
      have hsum : s + (u0 - s) = u0 := add_tsub_cancel_of_le hsu0.le
      rw [hsum]
      exact hu0g.le.trans hgu
  have hne : ∀ s ∈ S, (C ∩ Set.Iic s).Nonempty := by
    intro s hs
    by_cases hsC : s ∈ C
    · exact ⟨s, hsC, le_rfl⟩
    · obtain ⟨δ, hδpos, hδ⟩ := hno_right s hs.1
      have hscl : s ∈ closure C := hs.1.1
      have hs0 : 0 < s := by
        by_contra hle0
        have hzero : s = 0 := le_antisymm (not_lt.mp hle0) zero_le
        exact hsC (hzero ▸ h0)
      obtain ⟨u, huIoo, huC⟩ := mem_closure_iff.1 hscl (Set.Ioo (s - δ) (s + δ)) isOpen_Ioo
        ⟨tsub_lt_self hs0 hδpos, lt_add_of_pos_right s hδpos⟩
      refine ⟨u, huC, ?_⟩
      have hus : u < s := by
        by_contra hge
        have hsu : s < u := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (by
          rintro rfl; exact hsC huC))
        have h1 := hδ u huC hsu
        exact (not_lt_of_ge h1) huIoo.2
      exact hus.le
  let f : ℝ≥0 → ℝ≥0 := fun s ↦ sSup (C ∩ Set.Iic s)
  have hf_mem : ∀ s ∈ S, f s ∈ C ∩ Set.Iic s := by
    intro s hs
    have hfin : (C ∩ Set.Iic s).Finite := (hC s).subset (fun _ hx ↦ ⟨hx.1, hx.2⟩)
    exact (hne s hs).csSup_mem hfin
  have hf_inj : Set.InjOn f S := by
    intro s hs s' hs' hfeq
    rcases lt_trichotomy s s' with hlt | heq | hgt
    · exfalso
      have hfs_mem : f s ∈ C ∩ Set.Iic s' := ⟨(hf_mem s hs).1, le_trans (hf_mem s hs).2 hlt.le⟩
      have hfs'_max : ∀ u ∈ C ∩ Set.Iic s', u ≤ f s' := fun u hu ↦ le_csSup
        ⟨s', fun v hv ↦ hv.2⟩ hu
      have hmax : ∀ u ∈ C ∩ Set.Iic s', u ≤ f s := fun u hu ↦ by
        have := hfs'_max u hu
        rwa [← hfeq] at this
      have hs'notC : s' ∉ C := by
        intro hs'C
        have hle := hmax s' ⟨hs'C, le_rfl⟩
        have hlt2 : f s < s' := lt_of_le_of_lt (hf_mem s hs).2 hlt
        exact not_le_of_gt hlt2 hle
      obtain ⟨δ, hδpos, hδ⟩ := hno_right s' hs'.1
      have hdisj : C ∩ Set.Ioo (f s) (s' + δ) = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨huC, hfu, hus'δ⟩
        by_cases hus' : u ≤ s'
        · have hle := hmax u ⟨huC, hus'⟩
          exact not_lt_of_ge hle hfu
        · have hs'u : s' < u := lt_of_not_ge hus'
          have hge := hδ u huC hs'u
          exact not_lt_of_ge hge hus'δ
      obtain ⟨u, huIoo, huC⟩ := mem_closure_iff.1 hs'.1.1 (Set.Ioo (f s) (s' + δ)) isOpen_Ioo
        ⟨lt_of_le_of_lt (hf_mem s hs).2 hlt, lt_add_of_pos_right s' hδpos⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hdisj u ⟨huC, huIoo⟩)
    · exact heq
    · exfalso
      have hfs'_mem : f s' ∈ C ∩ Set.Iic s := ⟨(hf_mem s' hs').1, le_trans (hf_mem s' hs').2 hgt.le⟩
      have hfs_max : ∀ u ∈ C ∩ Set.Iic s, u ≤ f s := fun u hu ↦ le_csSup
        ⟨s, fun v hv ↦ hv.2⟩ hu
      have hmax : ∀ u ∈ C ∩ Set.Iic s, u ≤ f s' := fun u hu ↦ by
        have := hfs_max u hu
        rwa [hfeq] at this
      have hsnotC : s ∉ C := by
        intro hsC
        have hle := hmax s ⟨hsC, le_rfl⟩
        have hlt2 : f s' < s := lt_of_le_of_lt (hf_mem s' hs').2 hgt
        exact not_le_of_gt hlt2 hle
      obtain ⟨δ, hδpos, hδ⟩ := hno_right s hs.1
      have hdisj : C ∩ Set.Ioo (f s') (s + δ) = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨huC, hfu, husδ⟩
        by_cases hus : u ≤ s
        · have hle := hmax u ⟨huC, hus⟩
          exact not_lt_of_ge hle hfu
        · have hsu : s < u := lt_of_not_ge hus
          have hge := hδ u huC hsu
          exact not_lt_of_ge hge husδ
      obtain ⟨u, huIoo, huC⟩ := mem_closure_iff.1 hs.1.1 (Set.Ioo (f s') (s + δ)) isOpen_Ioo
        ⟨lt_of_le_of_lt (hf_mem s' hs').2 hgt, lt_add_of_pos_right s hδpos⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hdisj u ⟨huC, huIoo⟩)
  have hTfin : (C ∩ Set.Iic t).Finite := hC t
  have hmaps : Set.MapsTo f S (C ∩ Set.Iic t) := by
    intro s hs
    refine ⟨(hf_mem s hs).1, le_trans (hf_mem s hs).2 hs.2⟩
  exact Set.Finite.of_injOn hmaps hf_inj hTfin

/-- If visits occur arbitrarily close to the right of `s`, the gap after `s` has right end at most
`s`. -/
private lemma gapEnd_le_of_forall_exists_between {C : Set ℝ≥0} {s : ℝ≥0}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ t ∈ C, s < t ∧ t < s + ε) :
    gapEnd C s ≤ (s : ℝ≥0∞) := by
  by_contra hnot
  have hslt : (s : ℝ≥0∞) < gapEnd C s := lt_of_not_ge hnot
  rcases eq_or_ne (gapEnd C s) ⊤ with htop | hne
  · obtain ⟨t, htC, hst, -⟩ := h 1 zero_lt_one
    have hle : gapEnd C s ≤ (t : ℝ≥0∞) := sInf_le ⟨t, ⟨hst, htC⟩, rfl⟩
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top t))
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hne
    have hsg : s < g := ENNReal.coe_lt_coe.mp (by simpa [← hg] using hslt)
    obtain ⟨t, htC, hst, htlt⟩ := h (g - s) (tsub_pos_of_lt hsg)
    have hle : gapEnd C s ≤ (t : ℝ≥0∞) := sInf_le ⟨t, ⟨hst, htC⟩, rfl⟩
    have htg : t < g := by
      have hsum : s + (g - s) = g := add_tsub_cancel_of_le hsg.le
      rwa [hsum] at htlt
    rw [← hg] at hle
    exact absurd hle (not_le_of_gt (ENNReal.coe_lt_coe.mpr htg))

/-- The right endpoints of the intervals of an exponential-interval representation are locally
finite. -/
private lemma finite_gapStarts_Iic_of_intervals {C : Set ℝ≥0} {σ : ℕ → WithTop ℝ≥0} {γ : ℕ → ℝ≥0}
    (htop : Tendsto σ atTop (𝓝 ⊤))
    (hC : C = {t : ℝ≥0 | ∃ n, σ n ≤ (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) < σ n + (γ n : WithTop ℝ≥0)})
    (t : ℝ≥0) : (gapStarts C ∩ Set.Iic t).Finite := by
  have hkey : ∀ s : ℝ≥0, s ∈ gapStarts C → ∃ n, σ n ≠ ⊤ ∧
      (s : WithTop ℝ≥0) = σ n + (γ n : WithTop ℝ≥0) := by
    intro s hs
    have hscl : s ∈ closure C := hs.1
    have hslt : (s : ℝ≥0∞) < gapEnd C s := hs.2
    have hev : ∀ᶠ n in atTop, ((s + 1 : ℝ≥0) : WithTop ℝ≥0) < σ n :=
      htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (s + 1)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    let U : Set ℝ≥0 := Set.Iio (s + 1)
    have hU : IsOpen U := isOpen_Iio
    have hsU : s ∈ U := lt_add_of_pos_right s zero_lt_one
    have hsclU : s ∈ closure (C ∩ U) := by
      rw [mem_closure_iff]
      intro o ho hso
      obtain ⟨u, huO, huCU⟩ := mem_closure_iff.1 hscl (o ∩ U) (ho.inter hU) ⟨hso, hsU⟩
      exact ⟨u, huO.1, ⟨huCU, huO.2⟩⟩
    let J : ℕ → Set ℝ≥0 := fun n ↦
      {x : ℝ≥0 | σ n ≤ (x : WithTop ℝ≥0) ∧
        (x : WithTop ℝ≥0) ≤ σ n + (γ n : WithTop ℝ≥0)}
    have hJclosed : ∀ n, IsClosed (J n) := by
      intro n
      have h1 : IsClosed {x : ℝ≥0 | σ n ≤ (x : WithTop ℝ≥0)} :=
        isClosed_le continuous_const WithTop.continuous_coe
      have h2 : IsClosed {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ σ n + (γ n : WithTop ℝ≥0)} :=
        isClosed_le WithTop.continuous_coe continuous_const
      exact h1.inter h2
    have hJfin_closed : IsClosed (⋃ n ∈ Finset.range N, J n) :=
      isClosed_biUnion_finset fun n _ ↦ hJclosed n
    have hsub : C ∩ U ⊆ ⋃ n ∈ Finset.range N, J n := by
      rintro x ⟨hxC, hxU⟩
      rw [hC] at hxC
      obtain ⟨n, hnx, hnxlt⟩ := hxC
      have hxlt : (x : WithTop ℝ≥0) < ((s + 1 : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_lt_coe.mpr hxU
      have hlt : σ n < ((s + 1 : ℝ≥0) : WithTop ℝ≥0) := lt_of_le_of_lt hnx hxlt
      have hnlt : n < N := by
        by_contra hge
        exact absurd hlt (not_lt_of_ge (hN n (not_lt.mp hge)).le)
      exact Set.mem_biUnion (Finset.mem_range.mpr hnlt) ⟨hnx, hnxlt.le⟩
    have hsJ : s ∈ ⋃ n ∈ Finset.range N, J n := closure_minimal hsub hJfin_closed hsclU
    simp only [Set.mem_iUnion, Finset.mem_range] at hsJ
    obtain ⟨n, hnN, hsn⟩ := hsJ
    change σ n ≤ (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ σ n + (γ n : WithTop ℝ≥0) at hsn
    have hσne : σ n ≠ ⊤ := by
      intro htopn
      rw [htopn] at hsn
      exact absurd hsn.1 (not_le_of_gt (WithTop.coe_lt_top s))
    set a : ℝ≥0 := (σ n).untopD 0 with ha
    have hσco : σ n = (a : WithTop ℝ≥0) := by
      rw [ha]
      exact eq_coe_untopD hσne
    have hsn' : a ≤ s ∧ s ≤ a + γ n := by
      rw [hσco] at hsn
      constructor
      · exact WithTop.coe_le_coe.mp hsn.1
      · have hle := hsn.2
        rw [← WithTop.coe_add] at hle
        exact WithTop.coe_le_coe.mp hle
    have hseq : s = a + γ n := by
      by_contra hne
      have hslt2 : s < a + γ n := lt_of_le_of_ne hsn'.2 hne
      have hgap : gapEnd C s ≤ (s : ℝ≥0∞) := by
        apply gapEnd_le_of_forall_exists_between
        intro ε hε
        obtain ⟨u, hsu, huε⟩ := exists_between (lt_min (lt_add_of_pos_right s hε) hslt2)
        refine ⟨u, ?_, hsu, lt_of_lt_of_le huε (min_le_left _ _)⟩
        rw [hC]
        refine ⟨n, ?_, ?_⟩
        · rw [hσco]; exact WithTop.coe_le_coe.mpr (le_trans hsn'.1 hsu.le)
        · rw [hσco, ← WithTop.coe_add]
          exact WithTop.coe_lt_coe.mpr (lt_of_lt_of_le huε (min_le_right _ _))
      exact absurd hslt (not_lt_of_ge hgap)
    have hseqW : (s : WithTop ℝ≥0) = σ n + (γ n : WithTop ℝ≥0) := by
      rw [hseq, hσco]
      simp [WithTop.coe_add]
    exact ⟨n, hσne, hseqW⟩
  -- Now bound the rank of the right endpoint.
  have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < σ n :=
    htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  let F : Set ℝ≥0 := {((σ n + (γ n : WithTop ℝ≥0)).untopD 0) | n ∈ Finset.range N}
  have hFfin : F.Finite := (Finset.finite_toSet (Finset.range N)).image _
  refine hFfin.subset ?_
  rintro s ⟨hs, hst⟩
  obtain ⟨n, hσne, hseq⟩ := hkey s hs
  have hσle : σ n ≤ (t : WithTop ℝ≥0) := by
    calc σ n ≤ σ n + (γ n : WithTop ℝ≥0) := le_add_right le_rfl
      _ = (s : WithTop ℝ≥0) := hseq.symm
      _ ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hst
  have hnlt : n < N := by
    by_contra hge
    exact absurd hσle (not_le_of_gt (hN n (not_lt.mp hge)))
  refine ⟨n, Finset.mem_range.mpr hnlt, ?_⟩
  rw [← hseq]
  exact (WithTop.untopD_coe 0 s).symm

/-- `0` is the infimum of the coerced nonnegative reals in `A` if `A` contains arbitrary small
positive elements. -/
private lemma sInf_coe_eq_zero_of_forall_lt {A : Set ℝ≥0}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ t ∈ A, t < ε) :
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A) = 0 := by
  apply le_antisymm ?_ bot_le
  by_contra hne
  have hpos : (0 : WithTop ℝ≥0) < sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A) :=
    lt_of_not_ge hne
  cases hval : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A) with
  | top =>
      obtain ⟨t, ht, -⟩ := h 1 zero_lt_one
      have hle : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A) ≤ (t : WithTop ℝ≥0) :=
        sInf_le ⟨t, ht, rfl⟩
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top t))
  | coe r =>
      rw [hval] at hpos
      have hr : 0 < r := WithTop.coe_lt_coe.mp hpos
      obtain ⟨t, ht, htr⟩ := h r hr
      have hle : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A) ≤ (t : WithTop ℝ≥0) :=
        sInf_le ⟨t, ht, rfl⟩
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_coe.mpr htr))

/-- For `h = 0`, the long gap starts are all gap starts. -/
private lemma longGapStarts_zero {C : Set ℝ≥0} : longGapStarts C 0 = gapStarts C := by
  ext s
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, by simpa [gapStarts] using h.2⟩

/-- The whole time line has no gap starts. -/
private lemma gapStarts_univ_eq_empty : gapStarts (Set.univ : Set ℝ≥0) = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  have hle : gapEnd (Set.univ : Set ℝ≥0) s ≤ (s : ℝ≥0∞) := by
    apply gapEnd_le_of_forall_exists_between
    intro ε hε
    refine ⟨s + ε / 2, trivial, lt_add_of_pos_right s (half_pos hε), ?_⟩
    exact add_lt_add_right (half_lt_self hε) s
  exact not_lt_of_ge hle hs.2

/-- If `0` is in the visit set and the set is nowhere dense, then the exit time is `0`. -/
private lemma exitTime_eq_zero_of_nowhereDense {S : Type*} [TopologicalSpace S] {a : S}
    {x : ℝ≥0 → S} (hnd : IsNowhereDense {t | x t = a}) : exitTime a x = 0 := by
  apply sInf_coe_eq_zero_of_forall_lt
  intro ε hε
  have hnonempty : (Set.Ioo (0 : ℝ≥0) ε).Nonempty := Set.nonempty_Ioo.mpr hε
  have hnotsub : ¬ (Set.Ioo (0 : ℝ≥0) ε ⊆ closure {t | x t = a}) := by
    intro hsub
    have hint : Set.Ioo (0 : ℝ≥0) ε ⊆ interior (closure {t | x t = a}) :=
      interior_maximal hsub isOpen_Ioo
    rw [IsNowhereDense] at hnd
    rw [hnd] at hint
    obtain ⟨t, ht⟩ := hnonempty
    exact absurd (hint ht) (by simp)
  obtain ⟨t, htIoo, htnotcl⟩ := Set.not_subset.mp hnotsub
  have hxt : x t ≠ a := by
    intro hxa
    exact htnotcl (subset_closure (show t ∈ {t | x t = a} from hxa))
  exact ⟨t, ⟨htIoo.1, hxt⟩, htIoo.2⟩

/-- If `0` is a visit and the visit set is nowhere dense and preperfect, then the recurrence time
is `0`. -/
theorem LastReturn.returnTime_eq_zero_of_nowhereDense_preperfect {S : Type*} [TopologicalSpace S]
    {a : S} {x : ℝ≥0 → S} (h0 : x 0 = a)
    (hnd : IsNowhereDense {t | x t = a}) (hpre : Preperfect {t | x t = a}) :
    returnTime a x = 0 := by
  have hexit := exitTime_eq_zero_of_nowhereDense hnd
  unfold returnTime
  have hset : {t : ℝ≥0 | exitTime a x < (t : WithTop ℝ≥0) ∧ x t = a} =
      {t : ℝ≥0 | 0 < t ∧ x t = a} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [hexit]
    constructor
    · rintro ⟨hlt, hxa⟩
      exact ⟨WithTop.coe_lt_coe.mp (by simpa using hlt), hxa⟩
    · rintro ⟨hpos, hxa⟩
      exact ⟨WithTop.coe_lt_coe.mpr hpos, hxa⟩
  rw [hset]
  apply sInf_coe_eq_zero_of_forall_lt
  intro ε hε
  have h0mem : (0 : ℝ≥0) ∈ {t | x t = a} := h0
  obtain ⟨y, ⟨hyU, hyC⟩, hyne⟩ :=
    (preperfect_iff_nhds.1 hpre) 0 h0mem (Set.Iio ε) (isOpen_Iio.mem_nhds hε)
  have hy0 : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hyne)
  exact ⟨y, ⟨hy0, hyC⟩, hyU⟩

section LastReturn

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
  {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

omit [IsProbabilityMeasure P] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- Under `0 ∈ Ξ`, the visit set cannot be both nowhere dense and preperfect when the
recurrence time is almost surely positive. -/
theorem LastReturn.ae_not_nowhereDense_preperfect_of_pos_returnTime
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∀ᵐ ω ∂P, ¬ (IsNowhereDense ((X ω).timesAt a) ∧ Preperfect ((X ω).timesAt a)) := by
  filter_upwards [h0, hret] with ω h0ω hretω h
  have hrt := LastReturn.returnTime_eq_zero_of_nowhereDense_preperfect (a := a) (x := (X ω).1)
    (by simpa [CadlagPath.timesAt] using h0ω) h.1 h.2
  rw [hrt] at hretω
  exact (lt_irrefl (0 : WithTop ℝ≥0) hretω).elim

/-- Untopped value of an extended nonnegative real, with default `0`. -/
private noncomputable def untop0 (x : WithTop ℝ≥0) : ℝ≥0 := WithTop.untopD 0 x

/-- When either `h > 0` or the recurrence time is almost surely positive, there are almost surely
only finitely many long gaps starting before any fixed time. -/
theorem LastReturn.ae_locallyFinite [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (longGapStarts ((X ω).timesAt a) h ∩ Set.Iic t).Finite := by
  rcases hh with hh | hret
  · filter_upwards with ω t
    exact GapRanks.finite_longGapStarts_Iic hh t
  · rcases eq_or_ne h 0 with rfl | hne
    · have hΞ : IsRegenerativeSet (fun ω ↦ (X ω).timesAt a) 𝓕
          (P.map fun ω ↦ entryTime ((X ω).timesAt a)) P :=
        isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0
      obtain ⟨hex, -⟩ := existsUnique_regenerativeSetCase_of_isRegenerativeAt h𝓕 hX h0
      obtain ⟨i, hi, -⟩ := hex
      have h0' : ∀ᵐ ω ∂P, (0 : ℝ≥0) ∈ (X ω).timesAt a := by
        filter_upwards [h0] with ω hω
        simpa [CadlagPath.timesAt] using hω
      match i with
      | 0 =>
          filter_upwards [hi, h0'] with ω hfin h0ω
          intro t
          have hgap := finite_gapStarts_Iic_of_finite_inter (C := (X ω).timesAt a)
            (fun s ↦ hfin s) h0ω t
          rwa [longGapStarts_zero]
      | 1 =>
          filter_upwards [hi] with ω hω
          intro t
          rw [longGapStarts_zero]
          change (gapStarts {t : ℝ≥0 | (X ω).1 t = a} ∩ Set.Iic t).Finite
          rw [hω, gapStarts_univ_eq_empty]
          simp
      | 2 =>
          rcases hi with ⟨c, σ, γ, hc, hσm, hγm, hae, hlaw⟩
          filter_upwards [hae] with ω hω
          intro t
          have hrep : (X ω).timesAt a = {r : ℝ≥0 | ∃ n, σ n ω ≤ (r : WithTop ℝ≥0) ∧
              (r : WithTop ℝ≥0) < σ n ω + (γ n ω : WithTop ℝ≥0)} := by
            simpa [CadlagPath.timesAt] using hω.2.2.2
          rw [longGapStarts_zero]
          exact finite_gapStarts_Iic_of_intervals (C := (X ω).timesAt a)
            (σ := fun n ↦ σ n ω) (γ := fun n ↦ γ n ω) hω.2.2.1 hrep t
      | 3 =>
          filter_upwards [hi, hret, h0] with ω hω hretω h0ω
          have hrt : returnTime a (X ω).1 = 0 :=
            LastReturn.returnTime_eq_zero_of_nowhereDense_preperfect (a := a) (x := (X ω).1)
              (by simpa [CadlagPath.timesAt] using h0ω) hω.1 hω.2.1
          rw [hrt] at hretω
          exact (lt_irrefl (0 : WithTop ℝ≥0) hretω).elim
      | 4 =>
          filter_upwards [hi, hret, h0] with ω hω hretω h0ω
          have hrt : returnTime a (X ω).1 = 0 :=
            LastReturn.returnTime_eq_zero_of_nowhereDense_preperfect (a := a) (x := (X ω).1)
              (by simpa [CadlagPath.timesAt] using h0ω) hω.1 hω.2.1
          rw [hrt] at hretω
          exact (lt_irrefl (0 : WithTop ℝ≥0) hretω).elim
    · have hpos : 0 < h := pos_iff_ne_zero.mpr hne
      filter_upwards with ω t
      exact GapRanks.finite_longGapStarts_Iic hpos t

/-! ### The zero-count event and strong regeneration -/

/-- The entry time after the natural number `n`. -/
private noncomputable def entryN (a : S) (X : Ω → CadlagPath S) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  entryTime ((X ω).timesAt a) (n : ℝ≥0)

/-- The event that the entry time after `n` is finite and no long gap is completed by then. -/
private def noLongCompleted (a : S) (X : Ω → CadlagPath S) (h : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | entryN a X n ω ≠ ⊤ ∧
    ¬ ∃ s ∈ longGapStarts ((X ω).timesAt a) h,
      gapEnd ((X ω).timesAt a) s ≤ (untop0 (entryN a X n ω) : ℝ≥0∞)}

/-- The path-space event that there is no excursion longer than `h`. -/
private def zeroLongCountPath (a : S) (h : ℝ≥0) : Set (CadlagPath S) :=
  {x | x.longExcursionCount a h = 0}

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- On a right-closed visit set, the zero-count event is the intersection of the events
`noLongCompleted n`. -/
private lemma zeroCount_iff_all_noLongCompleted {x : CadlagPath S} {h : ℝ≥0}
    (h0 : x.1 0 = a)
    (hright : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ x.timesAt a) → t ∈ x.timesAt a) :
    x.longExcursionCount a h = 0 ↔
      ∀ n : ℕ, entryTime (x.timesAt a) (n : ℝ≥0) ≠ ⊤ ∧
        ¬ ∃ s ∈ longGapStarts (x.timesAt a) h,
          gapEnd (x.timesAt a) s ≤ (untop0 (entryTime (x.timesAt a) (n : ℝ≥0)) : ℝ≥0∞) := by
  let C : Set ℝ≥0 := x.timesAt a
  constructor
  · intro hZ n
    have hzero : (longGapStarts C h).encard = 0 := by
      rw [← longExcursionCount_eq_encard x h]
      exact hZ
    have hempty : longGapStarts C h = ∅ := Set.encard_eq_zero.mp hzero
    have h0C : (0 : ℝ≥0) ∈ C := by simpa [C, CadlagPath.timesAt] using h0
    have hne : entryTime C (n : ℝ≥0) ≠ ⊤ :=
      entryTime_ne_top_of_unbounded (exists_gt_of_longGapStarts_empty h0C hempty) (n : ℝ≥0)
    refine ⟨hne, ?_⟩
    rintro ⟨s, hs, -⟩
    rw [hempty] at hs
    exact absurd hs (by simp)
  · intro hE
    by_contra hZ
    have hnecard : (longGapStarts C h).encard ≠ 0 := by
      intro hzero
      exact hZ (by rw [longExcursionCount_eq_encard]; exact hzero)
    have hneempty : (longGapStarts C h).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      exact hnecard (by rw [hempty]; simp)
    obtain ⟨s, hs⟩ := hneempty
    obtain ⟨n, hsn⟩ := exists_nat_gt s
    obtain ⟨hTne, hno⟩ := hE n
    have hTmem : (entryTime C (n : ℝ≥0)).untopD 0 ∈ C := by
      have hco := eq_coe_untopD hTne
      exact (entryTime_mem_and_eq_self_iff hright (n : ℝ≥0)).1 _ hco
    have hsltT : s < (entryTime C (n : ℝ≥0)).untopD 0 := by
      have hle : (n : WithTop ℝ≥0) ≤ entryTime C (n : ℝ≥0) := le_entryTime C n
      have hcoe : (n : WithTop ℝ≥0) ≤
          (untop0 (entryTime C (n : ℝ≥0)) : WithTop ℝ≥0) := by
        rwa [eq_coe_untopD hTne] at hle
      have hns : (n : ℝ≥0) ≤ untop0 (entryTime C (n : ℝ≥0)) :=
        WithTop.coe_le_coe.mp hcoe
      exact lt_of_lt_of_le hsn hns
    exact hno ⟨s, hs, gapEnd_le_of_lt_of_mem hsltT hTmem⟩

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- On the event that no long gap is completed at a visit `u`, having no long excursion is
equivalent to having no long excursion after shifting at `u`. -/
private lemma zeroCount_iff_shift_zero_of_noLongCompleted {x : CadlagPath S} {h : ℝ≥0} {u : ℝ≥0}
    (hu : u ∈ x.timesAt a)
    (hno : ¬ ∃ s ∈ longGapStarts (x.timesAt a) h, gapEnd (x.timesAt a) s ≤ (u : ℝ≥0∞)) :
    x.longExcursionCount a h = 0 ↔ (x.shift u).longExcursionCount a h = 0 := by
  let C : Set ℝ≥0 := x.timesAt a
  have hu' : x.1 u = a := hu
  have hsh := shift_gaps (a := a) (x := x) (u := u) hu'
  constructor
  · intro hZ
    have hzero : (longGapStarts C h).encard = 0 := by
      rw [← longExcursionCount_eq_encard x h]
      exact hZ
    have hempty : longGapStarts C h = ∅ := Set.encard_eq_zero.mp hzero
    have hempty' : longGapStarts ((x.shift u).timesAt a) h = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hr
      obtain ⟨hgs, hlt⟩ := hr
      have hgsC : u + r ∈ gapStarts C := (hsh.2.1 r).mp hgs
      have hend := (hsh.2.2.1 r hgs).1
      have hlongC : u + r ∈ longGapStarts C h := by
        refine ⟨hgsC, ?_⟩
        have hlt' := ENNReal.add_lt_add_left (a := (u : ℝ≥0∞)) (by simp) hlt
        rw [← hend] at hlt'
        have hleft : (u : ℝ≥0∞) + ((r : ℝ≥0∞) + (h : ℝ≥0∞)) =
            ((u + r : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞) := by
          simp [ENNReal.coe_add, add_assoc]
        rwa [hleft] at hlt'
      rw [hempty] at hlongC
      exact absurd hlongC (by simp)
    have hzero' : (longGapStarts ((x.shift u).timesAt a) h).encard = 0 := by
      rw [hempty']; simp
    rw [longExcursionCount_eq_encard]
    exact hzero'
  · intro hZ
    have hzero : (longGapStarts ((x.shift u).timesAt a) h).encard = 0 := by
      rw [← longExcursionCount_eq_encard]
      exact hZ
    have hempty : longGapStarts ((x.shift u).timesAt a) h = ∅ := Set.encard_eq_zero.mp hzero
    have hemptyC : longGapStarts C h = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      by_cases hsu : s < u
      · exact hno ⟨s, hs, hsh.1 s hs.1 hsu⟩
      · have hle : u ≤ s := le_of_not_gt hsu
        let r : ℝ≥0 := s - u
        have hur : u + r = s := add_tsub_cancel_of_le hle
        have hgsC : s ∈ gapStarts C := hs.1
        have hgsS : r ∈ gapStarts ((x.shift u).timesAt a) := by
          rw [hsh.2.1 r, hur]
          exact hgsC
        have hlongS : r ∈ longGapStarts ((x.shift u).timesAt a) h := by
          refine ⟨hgsS, ?_⟩
          have hend := (hsh.2.2.1 r hgsS).1
          have hlt := hs.2
          rw [← hur] at hlt
          rw [hend] at hlt
          have hleft : (u : ℝ≥0∞) + ((r : ℝ≥0∞) + (h : ℝ≥0∞)) =
              ((u + r : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞) := by
            simp [ENNReal.coe_add, add_assoc]
          rw [← hleft] at hlt
          have hcancel := (ENNReal.add_lt_add_iff_left (a := (u : ℝ≥0∞))
            (b := (r : ℝ≥0∞) + (h : ℝ≥0∞))
            (c := gapEnd ((x.shift u).timesAt a) r) (by simp)).mp hlt
          simpa only [ENNReal.coe_add] using hcancel
        rw [hempty] at hlongS
        exact absurd hlongS (by simp)
    have hzeroC : (longGapStarts C h).encard = 0 := by
      rw [hemptyC]; simp
    rw [longExcursionCount_eq_encard]
    exact hzeroC

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- For a good path, zero long excursions is equivalent to `noLongCompleted n` and zero long
excursions after shifting at the entry time `n`. -/
private lemma zeroCount_iff_noLongCompleted_inter_shift {x : CadlagPath S} {h : ℝ≥0} (n : ℕ)
    (h0 : x.1 0 = a)
    (hright : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ x.timesAt a) → t ∈ x.timesAt a) :
    x.longExcursionCount a h = 0 ↔
      ((entryTime (x.timesAt a) (n : ℝ≥0) ≠ ⊤ ∧
        ¬ ∃ s ∈ longGapStarts (x.timesAt a) h,
          gapEnd (x.timesAt a) s ≤ (untop0 (entryTime (x.timesAt a) (n : ℝ≥0)) : ℝ≥0∞)) ∧
        (x.shift ((entryTime (x.timesAt a) (n : ℝ≥0)).untopD 0)).longExcursionCount a h = 0) := by
  let C : Set ℝ≥0 := x.timesAt a
  have hTmem : entryTime C (n : ℝ≥0) ≠ ⊤ → (entryTime C (n : ℝ≥0)).untopD 0 ∈ C := by
    intro hne
    have hco := eq_coe_untopD hne
    exact (entryTime_mem_and_eq_self_iff hright (n : ℝ≥0)).1 _ hco
  constructor
  · intro hZ
    obtain ⟨hTne, hno⟩ := (zeroCount_iff_all_noLongCompleted (a := a) (x := x) (h := h) h0 hright).mp hZ n
    refine ⟨⟨hTne, hno⟩, ?_⟩
    exact (zeroCount_iff_shift_zero_of_noLongCompleted (a := a) (x := x) (h := h)
      (hTmem hTne) hno).mp hZ
  · rintro ⟨⟨hTne, hno⟩, hshZ⟩
    exact (zeroCount_iff_shift_zero_of_noLongCompleted (a := a) (x := x) (h := h)
      (hTmem hTne) hno).mpr hshZ

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- The events `noLongCompleted n` decrease with `n`. -/
private lemma antitone_noLongCompleted (a : S) (X : Ω → CadlagPath S) (h : ℝ≥0) :
    Antitone (fun n : ℕ ↦ noLongCompleted a X h n) := by
  intro n m hnm ω hω
  have hTle : entryN a X n ω ≤ entryN a X m ω :=
    entryTime_mono (C := (X ω).timesAt a) (r := (n : ℝ≥0)) (s := (m : ℝ≥0))
      (by exact_mod_cast hnm)
  have hTn : entryN a X n ω ≠ ⊤ := ne_top_of_le_ne_top hω.1 hTle
  refine ⟨hTn, ?_⟩
  rintro ⟨s, hs, hgap⟩
  apply hω.2
  refine ⟨s, hs, ?_⟩
  have hle : untop0 (entryN a X n ω) ≤ untop0 (entryN a X m ω) := by
    have hnco : entryN a X n ω = (untop0 (entryN a X n ω) : WithTop ℝ≥0) := eq_coe_untopD hTn
    have hmco : entryN a X m ω = (untop0 (entryN a X m ω) : WithTop ℝ≥0) := eq_coe_untopD hω.1
    have hle' := hTle
    rw [hnco, hmco] at hle'
    exact WithTop.coe_le_coe.mp hle'
  exact hgap.trans (ENNReal.coe_le_coe.mpr hle)

/-- The event `noLongCompleted n` is known at the corresponding entry time. -/
private lemma measurableSet_noLongCompleted [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (n : ℕ) :
    MeasurableSet[(isStoppingTime_entryTime h𝓕 (isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0)
      (n : ℝ≥0)).ambientSpace] (noLongCompleted a X h n) := by
  have hΞ : IsRegenerativeSet (fun ω ↦ (X ω).timesAt a) 𝓕
      (P.map fun ω ↦ entryTime ((X ω).timesAt a)) P :=
    isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0
  let T : Ω → WithTop ℝ≥0 := entryN a X n
  let hT : IsStoppingTime 𝓕 T := isStoppingTime_entryTime h𝓕 hΞ (n : ℝ≥0)
  let E : Set Ω := noLongCompleted a X h n
  have hsub : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (E ∩ {ω | T ω ≤ (t : WithTop ℝ≥0)}) := by
    intro t
    let r : Ω → ℝ≥0 := fun ω ↦ (min (T ω) (t : WithTop ℝ≥0)).untopD 0
    have hTmin : IsStoppingTime 𝓕 fun ω ↦ min (T ω) (t : WithTop ℝ≥0) := hT.min_const t
    have hTmin_meas : Measurable[𝓕 t] fun ω ↦ min (T ω) (t : WithTop ℝ≥0) :=
      hTmin.measurable_of_le (fun _ ↦ min_le_right _ _)
    have hr : Measurable[𝓕 t] r :=
      (WithTop.measurable_untopD 0).comp hTmin_meas
    have hrle : ∀ ω, r ω ≤ t := by
      intro ω
      have hmin : min (T ω) (t : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := min_le_right _ _
      have hne : min (T ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top) hmin
      have hco := eq_coe_untopD hne
      rw [hco] at hmin
      exact WithTop.coe_le_coe.mp hmin
    have hcompleted := GapObservations.measurable_completed_before (a := a) h𝓕 hX.adapted h t hr hrle
    have hset : E ∩ {ω | T ω ≤ (t : WithTop ℝ≥0)} =
        {ω | T ω ≤ (t : WithTop ℝ≥0)} ∩
          {ω | ∃ s ∈ longGapStarts ((X ω).timesAt a) h,
            gapEnd ((X ω).timesAt a) s ≤ ((r ω : ℝ≥0) : ℝ≥0∞)}ᶜ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hne, hno⟩, hle⟩
        refine ⟨hle, ?_⟩
        rintro ⟨s, hs, hgap⟩
        apply hno
        refine ⟨s, hs, ?_⟩
        have hmin : min (entryN a X n ω) (t : WithTop ℝ≥0) = entryN a X n ω :=
          min_eq_left hle
        have hrT : r ω = untop0 (entryN a X n ω) := by
          dsimp only [r, untop0]
          rw [hmin]
        rw [hrT] at hgap
        exact hgap
      · rintro ⟨hle, hno⟩
        have hTne : T ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
        refine ⟨⟨hTne, ?_⟩, hle⟩
        intro hcontra
        apply hno
        obtain ⟨s, hs, hgap⟩ := hcontra
        have hmin : min (entryN a X n ω) (t : WithTop ℝ≥0) = entryN a X n ω :=
          min_eq_left hle
        have hrT : r ω = untop0 (entryN a X n ω) := by
          dsimp only [r, untop0]
          rw [hmin]
        rw [← hrT] at hgap
        exact ⟨s, hs, hgap⟩
    rw [hset]
    exact (hT.measurableSet_le t).inter hcompleted.compl
  have hm : MeasurableSet[m] E := by
    have hEeq : E = ⋃ k : ℕ, E ∩ {ω | T ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hω
        obtain ⟨k, hk⟩ := exists_nat_ge (untop0 (T ω))
        refine ⟨k, hω, ?_⟩
        have hco : T ω = (untop0 (T ω) : WithTop ℝ≥0) := eq_coe_untopD hω.1
        rw [hco]
        exact WithTop.coe_le_coe.mpr hk
      · rintro ⟨_, hω, -⟩
        exact hω
    rw [hEeq]
    exact MeasurableSet.iUnion fun k : ℕ ↦
      (𝓕.le (k : ℝ≥0)) _ (hsub (k : ℝ≥0))
  exact ⟨hm, hsub⟩

omit [IsProbabilityMeasure P] in
/-- A path shifted at a measurable finite time is measurable. -/
private lemma measurable_shift_at (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω ↦ (X ω).shift ((τ ω).untopD 0) := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let σ : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  have hσ : Measurable σ := (WithTop.measurable_untopD 0).comp hτ
  have hXcoord : ∀ t : ℝ≥0, Measurable fun ω ↦ (X ω).1 t := fun t ↦
    (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXrc : ∀ ω, IsRightContinuous fun t : ℝ≥0 ↦ (X ω).1 t := fun ω ↦
    (hX.isCadlag ω).isRightContinuous
  have hshiftVal : Measurable fun ω ↦ shiftPath (σ ω) (fun t ↦ (X ω).1 t) :=
    Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hXcoord hXrc hσ
  exact Measurable.subtype_mk (p := IsCadlag) hshiftVal
    (h := fun ω ↦ (CadlagPath.shift (σ ω) (X ω)).2)

/-- The probability of zero long excursions satisfies the regeneration equation. -/
private lemma measure_zeroCount_eq_mul [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (n : ℕ) :
    P {ω | (X ω).longExcursionCount a h = 0} =
      P (noLongCompleted a X h n) * P {ω | (X ω).longExcursionCount a h = 0} := by
  have hΞ : IsRegenerativeSet (fun ω ↦ (X ω).timesAt a) 𝓕
      (P.map fun ω ↦ entryTime ((X ω).timesAt a)) P :=
    isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0
  let T : Ω → WithTop ℝ≥0 := entryN a X n
  let hT : IsStoppingTime 𝓕 T := isStoppingTime_entryTime h𝓕 hΞ (n : ℝ≥0)
  let E : Set Ω := noLongCompleted a X h n
  have hEamb : MeasurableSet[hT.ambientSpace] E :=
    measurableSet_noLongCompleted h𝓕 hX h0 n
  have hEm : MeasurableSet E := hEamb.1
  have hτmem : ∀ᵐ ω ∂P, T ω ≠ ⊤ → (T ω).untopD 0 ∈ (X ω).timesAt a :=
    ae_untopD_entryTime_mem hΞ (n : ℝ≥0)
  have hv : ∀ᵐ ω ∂P, ω ∈ E → T ω ≠ ⊤ ∧ (X ω).1 ((T ω).untopD 0) = a := by
    filter_upwards [hτmem] with ω hω hEω
    refine ⟨hEω.1, ?_⟩
    exact hω hEω.1
  have hshift_eq := map_shift_restrict h𝓕 hX h0 hT hEamb hv
  let F : Ω → CadlagPath S := fun ω ↦ (X ω).shift ((T ω).untopD 0)
  have hTmeas : Measurable T := hT.measurable'
  have hFmeas : Measurable F := measurable_shift_at hX hTmeas
  let Zpath : Set (CadlagPath S) := zeroLongCountPath a h
  have hXm : Measurable X := measurable_path hX.adapted
  have hZm : NullMeasurableSet Zpath (P.map X) := by
    have hae : AEMeasurable (fun x : CadlagPath S ↦ x.longExcursionCount a h) (P.map X) :=
      GapObservations.aemeasurable_longCount (P := P.map X) (X := id) aemeasurable_id h ⊤
    exact hae.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hZshift : NullMeasurableSet Zpath ((P.restrict E).map F) := by
    change NullMeasurableSet Zpath ((P.restrict E).map (fun ω ↦ (X ω).shift ((T ω).untopD 0)))
    rw [hshift_eq]
    exact hZm.smul_measure (P E)
  have hmapapply := Measure.map_apply₀ (μ := P.restrict E) hFmeas.aemeasurable hZshift
  have hL : (P.restrict E).map F Zpath = P E * (P.map X) Zpath := by
    change ((P.restrict E).map (fun ω ↦ (X ω).shift ((T ω).untopD 0))) Zpath = _
    rw [hshift_eq, Measure.smul_apply, smul_eq_mul]
  have hZeq : {ω | (X ω).longExcursionCount a h = 0} =ᵐ[P]
      (E ∩ F ⁻¹' Zpath) := by
    filter_upwards [h0, hΞ.mem_of_frequently] with ω h0ω hrightω
    have hiff := zeroCount_iff_noLongCompleted_inter_shift (a := a) (x := X ω) (h := h) n
      (by simpa [CadlagPath.timesAt] using h0ω) hrightω
    exact propext (by simpa [E, F, Zpath, T, entryN, noLongCompleted, zeroLongCountPath] using hiff)
  have hmapZ : (P.map X) Zpath = P {ω | (X ω).longExcursionCount a h = 0} := by
    have hpre : X ⁻¹' Zpath = {ω | (X ω).longExcursionCount a h = 0} := rfl
    rw [← hpre]
    exact Measure.map_apply₀ hXm.aemeasurable hZm
  calc
    P {ω | (X ω).longExcursionCount a h = 0}
        = P (E ∩ F ⁻¹' Zpath) := measure_congr hZeq
    _ = (P.restrict E) (F ⁻¹' Zpath) := by
          rw [Measure.restrict_apply₀' hEm.nullMeasurableSet, Set.inter_comm]
    _ = (P.restrict E).map F Zpath := hmapapply.symm
    _ = P E * (P.map X) Zpath := hL
    _ = P E * P {ω | (X ω).longExcursionCount a h = 0} := by rw [hmapZ]

/-- The zero-count event agrees almost surely with the intersection of the events
`noLongCompleted n`. -/
private lemma ae_zeroCount_iff_all_noLongCompleted [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} :
    ∀ᵐ ω ∂P, ((X ω).longExcursionCount a h = 0 ↔
      ∀ n : ℕ, ω ∈ noLongCompleted a X h n) := by
  have hΞ : IsRegenerativeSet (fun ω ↦ (X ω).timesAt a) 𝓕
      (P.map fun ω ↦ entryTime ((X ω).timesAt a)) P :=
    isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0
  filter_upwards [h0, hΞ.mem_of_frequently] with ω h0ω hrightω
  exact zeroCount_iff_all_noLongCompleted (a := a) (x := X ω) (h := h)
    (by simpa [CadlagPath.timesAt] using h0ω) hrightω

/-- The zero-count event has probability `0` or `1`. -/
private lemma measure_zeroCount_eq_zero_or_one [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} :
    P {ω | (X ω).longExcursionCount a h = 0} = 0 ∨
      P {ω | (X ω).longExcursionCount a h = 0} = 1 := by
  let Z : Set Ω := {ω | (X ω).longExcursionCount a h = 0}
  let E : ℕ → Set Ω := fun n ↦ noLongCompleted a X h n
  have hanti : Antitone E := antitone_noLongCompleted a X h
  have hEmeas : ∀ n, NullMeasurableSet (E n) P := fun n ↦
    (measurableSet_noLongCompleted h𝓕 hX h0 n).1.nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := E) hEmeas hanti
    ⟨0, measure_ne_top P _⟩
  have hZeq : Z =ᵐ[P] (⋂ n, E n) := by
    have hae := ae_zeroCount_iff_all_noLongCompleted h𝓕 hX h0 (h := h)
    filter_upwards [hae] with ω hω
    exact propext (by simpa [Z, E, Set.mem_iInter] using hω)
  have hinter : P (⋂ n, E n) = P Z := measure_congr hZeq.symm
  by_cases hZ0 : P Z = 0
  · exact Or.inl hZ0
  · right
    have hE1 : ∀ n, P (E n) = 1 := by
      intro n
      have heq : P (E n) * P Z = 1 * P Z := by
        rw [one_mul]
        exact (measure_zeroCount_eq_mul h𝓕 hX h0 n).symm
      exact (ENNReal.mul_left_inj (h0 := hZ0) (hinf := measure_ne_top P Z)).mp heq
    have hlim1 : Tendsto (fun n ↦ P (E n)) atTop (𝓝 1) := by
      simp_rw [hE1]
      exact tendsto_const_nhds
    have hlimval : P (⋂ n, E n) = 1 := tendsto_nhds_unique hlim hlim1
    rw [← hinter]
    exact hlimval

/-- If long excursions do not vanish almost surely, then almost surely there is at least one. -/
theorem LastReturn.ae_pos_count [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∀ᵐ ω ∂P, 0 < (X ω).longExcursionCount a h := by
  let Z : Set Ω := {ω | (X ω).longExcursionCount a h = 0}
  have hZ01 := measure_zeroCount_eq_zero_or_one h𝓕 hX h0 (h := h)
  have hP0 : P Z = 0 := by
    rcases hZ01 with h0' | h1'
    · exact h0'
    · exfalso
      apply hκ
      have : P.IsComplete := h𝓕.isComplete
      have hZm : NullMeasurableSet Z P := by
        have hXm : Measurable X := measurable_path hX.adapted
        have hae : AEMeasurable (fun ω ↦ (X ω).longExcursionCount a h) P :=
          GapObservations.aemeasurable_longCount hXm.aemeasurable h ⊤
        exact hae.nullMeasurableSet_preimage (measurableSet_singleton 0)
      have hZmeas : MeasurableSet Z := hZm.measurable_of_complete
      have hcompl : P Zᶜ = 0 := by
        have := measure_compl hZmeas (measure_ne_top P Z)
        rw [h1', measure_univ] at this
        simpa using this
      rw [ae_iff]
      convert hcompl using 2
      ext ω
      simp [Z]
  rw [ae_iff]
  have hP0' : P {ω | ¬ (0 < (X ω).longExcursionCount a h)} = 0 := by
    convert hP0 using 2 with ω
    simp [Z]
  exact hP0'

/-! ### Right ends of long gaps and their stopping-time structure -/

/-- Convert an extended nonnegative real to `WithTop ℝ≥0`, preserving `⊤`. -/
noncomputable def LastReturn.toWithTopNNReal (g : ℝ≥0∞) : WithTop ℝ≥0 :=
  if g = ∞ then ⊤ else (g.toNNReal : WithTop ℝ≥0)

private lemma toWithTopNNReal_eq_top (g : ℝ≥0∞) :
    LastReturn.toWithTopNNReal g = ⊤ ↔ g = ∞ := by
  unfold LastReturn.toWithTopNNReal
  by_cases h : g = ∞
  · simp [h]
  · rw [ite_eq_right h]
    constructor
    · intro h1
      exact absurd h1 WithTop.coe_ne_top
    · intro h2
      exact (h h2).elim

private lemma toWithTopNNReal_le_coe (g : ℝ≥0∞) (t : ℝ≥0) :
    LastReturn.toWithTopNNReal g ≤ (t : WithTop ℝ≥0) ↔ g ≤ (t : ℝ≥0∞) := by
  unfold LastReturn.toWithTopNNReal
  by_cases h : g = ∞
  · simp [h]
    exact not_le_of_gt (WithTop.coe_lt_top t)
  · rw [ite_eq_right h]
    have hco : ((g.toNNReal : ℝ≥0) : ℝ≥0∞) = g := ENNReal.coe_toNNReal h
    rw [← hco, ENNReal.coe_le_coe]
    exact WithTop.coe_le_coe

private lemma toWithTopNNReal_untopD (g : ℝ≥0∞) :
    (LastReturn.toWithTopNNReal g).untopD 0 = g.toNNReal := by
  unfold LastReturn.toWithTopNNReal
  by_cases h : g = ∞
  · simp [h]
  · rw [ite_eq_right h]
    rfl

/-- The right end of the gap of rank `n` among the gaps longer than `h`, equal to `⊤` if the gap
does not exist or has infinite right end. -/
noncomputable def LastReturn.endTime (a : S) (h : ℝ≥0) (n : ℕ) (x : CadlagPath S) : WithTop ℝ≥0 :=
  if nthLongGapStart (x.timesAt a) h n = ⊤ then ⊤
  else LastReturn.toWithTopNNReal (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal)

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- If the `n`-th long gap exists, its right end is the corresponding gap end. -/
private lemma endTime_eq_gapEnd_of_ne_top {x : CadlagPath S} {h : ℝ≥0} {n : ℕ}
    (hs : nthLongGapStart (x.timesAt a) h n ≠ ⊤) :
    LastReturn.endTime a h n x =
      LastReturn.toWithTopNNReal (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal) := by
  unfold LastReturn.endTime
  simp only [hs, ite_false]

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- Characterization of `endTime` being infinite. -/
private lemma endTime_eq_top_iff {x : CadlagPath S} {h : ℝ≥0} {n : ℕ} :
    LastReturn.endTime a h n x = ⊤ ↔
      nthLongGapStart (x.timesAt a) h n = ⊤ ∨
        gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal = ⊤ := by
  unfold LastReturn.endTime
  by_cases hs : nthLongGapStart (x.timesAt a) h n = ⊤
  · rw [ite_eq_left hs]
    simp [hs]
  · rw [ite_eq_right hs, toWithTopNNReal_eq_top]
    simp [hs]

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- Characterization of `endTime` being bounded by a finite time. -/
private lemma endTime_le_iff {x : CadlagPath S} {h : ℝ≥0} {n : ℕ} {t : ℝ≥0} :
    LastReturn.endTime a h n x ≤ (t : WithTop ℝ≥0) ↔
      nthLongGapStart (x.timesAt a) h n ≠ ⊤ ∧
        gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal ≤ (t : ℝ≥0∞) := by
  unfold LastReturn.endTime
  by_cases hs : nthLongGapStart (x.timesAt a) h n = ⊤
  · rw [ite_eq_left hs]
    simp [hs]
    exact not_le_of_gt (WithTop.coe_lt_top t)
  · rw [ite_eq_right hs, toWithTopNNReal_le_coe]
    simp [hs]

omit [MeasurableSpace S] [BorelSpace S] in
/-- At the finite right end of a long gap, the path is at `a`. -/
private lemma endTime_untopD_eq_of_ne_top {x : CadlagPath S} {h : ℝ≥0} {n : ℕ}
    (hτ : LastReturn.endTime a h n x ≠ ⊤) :
    x.1 ((LastReturn.endTime a h n x).untopD 0) = a := by
  by_cases hs : nthLongGapStart (x.timesAt a) h n = ⊤
  · exact absurd ((endTime_eq_top_iff).mpr (Or.inl hs)) hτ
  · have heq := endTime_eq_gapEnd_of_ne_top (a := a) (x := x) (h := h) (n := n) hs
    set s : ℝ≥0 := (nthLongGapStart (x.timesAt a) h n).toNNReal
    have hgne : gapEnd (x.timesAt a) s ≠ ⊤ := by
      intro hg
      have htop : LastReturn.endTime a h n x = ⊤ := (endTime_eq_top_iff).mpr (Or.inr hg)
      exact hτ htop
    have hmemlong : s ∈ longGapStarts (x.timesAt a) h := by
      have hstart : nthLongGapStart (x.timesAt a) h n = (s : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hs).symm
      exact (GapRanks.nth_eq_coe_iff.mp hstart).1
    rw [heq, toWithTopNNReal_untopD]
    exact timesAt_gapEnd_toNNReal (a := a) (x := x) hmemlong.1 hgne

/-- The right end of the `n`-th long gap is a stopping time, with value `⊤` if the gap does not
exist. -/
theorem LastReturn.stopping_end (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) {h : ℝ≥0} (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ LastReturn.endTime a h n (X ω) := by
  intro t
  have hset : {ω | LastReturn.endTime a h n (X ω) ≤ (t : WithTop ℝ≥0)} =
      {ω | nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤ ∧
        gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ≤
          (t : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact endTime_le_iff
  rw [hset]
  convert GapObservations.measurable_rank_completed (a := a) h𝓕 hX h t n
    (B := Set.univ) MeasurableSet.univ (E := Set.univ) MeasurableSet.univ
    (A := Set.univ) MeasurableSet.univ using 1
  ext ω
  simp

/-- On finite completion of the `n`-th long gap, its start in a Borel set and its excursion in a
Borel set are known at its stopping time. -/
theorem LastReturn.measurable_completed_pair (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) {h : ℝ≥0} (n : ℕ)
    {B : Set ℝ≥0} (hB : MeasurableSet B) {A : Set (CadlagPath S)} (hA : MeasurableSet A) :
    MeasurableSet[(LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted n).ambientSpace]
      {ω | LastReturn.endTime a h n (X ω) ≠ ⊤ ∧
        (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈ B ∧
        (X ω).nthLongExcursion a h n ∈ A} := by
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ LastReturn.endTime a h n (X ω)
  let hτ : IsStoppingTime 𝓕 τ := LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted n
  let Sset : Set Ω := {ω | LastReturn.endTime a h n (X ω) ≠ ⊤ ∧
    (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈ B ∧
    (X ω).nthLongExcursion a h n ∈ A}
  have hp : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (Sset ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
    intro t
    have hset : Sset ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤ ∧
          gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ≤
            (t : ℝ≥0∞) ∧
          (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈ B ∧
          gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈
            (Set.univ : Set ℝ≥0∞) ∧
          (X ω).nthLongExcursion a h n ∈ A} := by
      ext ω
      simp only [Sset, τ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
      rw [endTime_le_iff]
      constructor
      · rintro ⟨⟨hne, hB, hA⟩, ⟨hsne, hle⟩⟩
        have hgne : gapEnd ((X ω).timesAt a)
            (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ≠ ⊤ := by
          intro hg
          rw [hg] at hle
          exact absurd hle (not_le_of_gt (WithTop.coe_lt_top t))
        refine ⟨hsne, hle, hB, ?_⟩
        simpa using hA
      · rintro ⟨hsne, hle, hB, hA⟩
        refine ⟨⟨?_, hB, hA⟩, ⟨hsne, hle⟩⟩
        intro htop
        rcases endTime_eq_top_iff.mp htop with h | h
        · exact hsne h
        · exact absurd hle (not_le_of_gt (by rw [h]; exact WithTop.coe_lt_top t))
    rw [hset]
    exact GapObservations.measurable_rank_completed (a := a) h𝓕 hX.adapted h t n hB
      MeasurableSet.univ hA
  have hm : MeasurableSet[m] Sset := by
    have hEeq : Sset = ⋃ k : ℕ, Sset ∩ {ω | τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hω
        obtain ⟨k, hk⟩ := exists_nat_ge (untop0 (τ ω))
        refine ⟨k, hω, ?_⟩
        have hco : τ ω = (untop0 (τ ω) : WithTop ℝ≥0) := eq_coe_untopD hω.1
        rw [hco]
        exact WithTop.coe_le_coe.mpr hk
      · rintro ⟨_, hω, -⟩
        exact hω
    rw [hEeq]
    exact MeasurableSet.iUnion fun k : ℕ ↦ (𝓕.le (k : ℝ≥0)) _ (hp (k : ℝ≥0))
  exact ⟨hm, hp⟩

/-! ### The last long excursion and its infinite length -/

omit [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- If the `n`-th long gap exists, the untopped right end equals the numerical gap end. -/
private lemma untopD_endTime_eq_toNNReal {x : CadlagPath S} {h : ℝ≥0} {n : ℕ}
    (hτ : LastReturn.endTime a h n x ≠ ⊤) :
    (LastReturn.endTime a h n x).untopD 0 =
      (gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal).toNNReal := by
  by_cases hs : nthLongGapStart (x.timesAt a) h n = ⊤
  · exact absurd ((endTime_eq_top_iff).mpr (Or.inl hs)) hτ
  · have heq := endTime_eq_gapEnd_of_ne_top (a := a) (x := x) (h := h) (n := n) hs
    have hgne : gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal ≠ ⊤ := by
      intro hg
      exact hτ ((endTime_eq_top_iff).mpr (Or.inr hg))
    rw [heq]
    unfold LastReturn.toWithTopNNReal
    rw [ite_eq_right hgne]
    rfl

omit [IsProbabilityMeasure P] [MeasurableSpace S] [BorelSpace S] in
/-- If there are exactly `n + 1` long gaps and the `n`-th one has finite right end, then after
shifting there are no long gaps left. -/
private lemma shift_zeroLongExcursionCount_of_count_eq_succ {x : CadlagPath S} {h : ℝ≥0} {n : ℕ}
    (hloc : ∀ t : ℝ≥0, (longGapStarts (x.timesAt a) h ∩ Set.Iic t).Finite)
    (hκ : x.longExcursionCount a h = (n + 1 : ℕ))
    (hτ : LastReturn.endTime a h n x ≠ ⊤) :
    (x.shift ((LastReturn.endTime a h n x).untopD 0)).longExcursionCount a h = 0 := by
  let C : Set ℝ≥0 := x.timesAt a
  let A : Set ℝ≥0 := longGapStarts C h
  have hAcard : A.encard = ((n + 1 : ℕ) : ℕ∞) := by
    rw [← longExcursionCount_eq_encard x h]
    exact hκ
  have hsne : nthLongGapStart C h n ≠ ⊤ := by
    rw [GapRanks.nth_ne_top_iff hloc, hAcard]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
  set s : ℝ≥0 := (nthLongGapStart C h n).toNNReal
  have hs_coe : (s : ℝ≥0∞) = nthLongGapStart C h n := ENNReal.coe_toNNReal hsne
  obtain ⟨hslong, hsrank⟩ := GapRanks.nth_eq_coe_iff.mp hs_coe.symm
  set u : ℝ≥0 := (LastReturn.endTime a h n x).untopD 0
  have hu_eq : u = (gapEnd C s).toNNReal := by
    have h := untopD_endTime_eq_toNNReal (a := a) (x := x) (h := h) (n := n) hτ
    simpa [C, s, u] using h
  have hgne : gapEnd C s ≠ ⊤ := by
    intro hg
    have htop : LastReturn.endTime a h n x = ⊤ :=
      (endTime_eq_top_iff).mpr (Or.inr (by simpa [C, s] using hg))
    exact hτ htop
  have hu_gap : (u : ℝ≥0∞) = gapEnd C s := by
    rw [hu_eq]
    exact ENNReal.coe_toNNReal hgne
  have huC : x.1 u = a := by
    have h := endTime_untopD_eq_of_ne_top (a := a) (x := x) (h := h) (n := n) hτ
    simpa [u] using h
  have hsh := shift_gaps (a := a) (x := x) (u := u) huC
  have hempty : longGapStarts ((x.shift u).timesAt a) h = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hr
    obtain ⟨hgs, hlt⟩ := hr
    have hgsC : u + r ∈ gapStarts C := (hsh.2.1 r).mp hgs
    have hend := (hsh.2.2.1 r hgs).1
    have hlongC : u + r ∈ A := by
      refine ⟨hgsC, ?_⟩
      have hlt' := ENNReal.add_lt_add_left (a := (u : ℝ≥0∞)) (by simp) hlt
      rw [← hend] at hlt'
      have hleft : (u : ℝ≥0∞) + ((r : ℝ≥0∞) + (h : ℝ≥0∞)) =
          ((u + r : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞) := by
        simp [ENNReal.coe_add, add_assoc]
      rwa [hleft] at hlt'
    have hst : s < u + r := by
      have hsltu : s < u := by
        have hsu : (s : ℝ≥0∞) < (u : ℝ≥0∞) := by
          rw [hu_gap]
          exact hslong.1.2
        exact ENNReal.coe_lt_coe.mp hsu
      exact lt_of_lt_of_le hsltu (le_self_add)
    have hcard_le : ((n + 1 : ℕ) : ℕ∞) ≤ (A ∩ Set.Iio (u + r)).encard := by
      have hsub : A ∩ Set.Iic s ⊆ A ∩ Set.Iio (u + r) :=
        fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hst⟩
      have hcard_s : (A ∩ Set.Iic s).encard = ((n + 1 : ℕ) : ℕ∞) := by
        have hdisj : Disjoint (A ∩ Set.Iio s) ({s} : Set ℝ≥0) := by
          rw [Set.disjoint_left]
          intro y hy hys
          rw [Set.mem_singleton_iff] at hys
          exact absurd hys (ne_of_lt hy.2)
        have hunion : A ∩ Set.Iic s = (A ∩ Set.Iio s) ∪ {s} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio, Set.mem_union,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hyA, hys⟩
            rcases lt_or_eq_of_le hys with hlt | heq
            · exact Or.inl ⟨hyA, hlt⟩
            · exact Or.inr heq
          · rintro (⟨hyA, hlt⟩ | heq)
            · exact ⟨hyA, hlt.le⟩
            · exact ⟨heq.symm ▸ hslong, heq.le⟩
        rw [hunion, Set.encard_union_eq hdisj, Set.encard_singleton, hsrank]
        rw [Nat.cast_add, Nat.cast_one]
      rw [← hcard_s]
      exact Set.encard_mono hsub
    have hfinIio : (A ∩ Set.Iio (u + r)).Finite :=
      (hloc (u + r)).subset (fun y hy ↦ ⟨hy.1, le_of_lt hy.2⟩)
    have hproper : A ∩ Set.Iio (u + r) ⊂ A := by
      refine ⟨Set.inter_subset_left, ?_⟩
      intro hsub
      exact lt_irrefl (u + r) ((hsub hlongC).2)
    have hltcard : (A ∩ Set.Iio (u + r)).encard < A.encard :=
      hfinIio.encard_lt_encard hproper
    rw [hAcard] at hltcard
    exact absurd hltcard (not_lt_of_ge hcard_le)
  have hzero : (longGapStarts ((x.shift u).timesAt a) h).encard = 0 := by
    rw [hempty]; simp
  rw [longExcursionCount_eq_encard]
  exact hzero

/-- Under `¬ a.e. κ_h = 0`, the zero-count event has probability zero. -/
private lemma measure_zeroCount_eq_zero_of_not_ae_zero [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    P {ω | (X ω).longExcursionCount a h = 0} = 0 := by
  let Z : Set Ω := {ω | (X ω).longExcursionCount a h = 0}
  rcases measure_zeroCount_eq_zero_or_one h𝓕 hX h0 (h := h) with hcase | hcase
  · exact hcase
  · exfalso
    apply hκ
    have : P.IsComplete := h𝓕.isComplete
    have hZm : NullMeasurableSet Z P := by
      have hXm : Measurable X := measurable_path hX.adapted
      have hae : AEMeasurable (fun ω ↦ (X ω).longExcursionCount a h) P :=
        GapObservations.aemeasurable_longCount hXm.aemeasurable h ⊤
      exact hae.nullMeasurableSet_preimage (measurableSet_singleton 0)
    have hZmeas : MeasurableSet Z := hZm.measurable_of_complete
    have hcompl : P Zᶜ = 0 := by
      have := measure_compl hZmeas (measure_ne_top P Z)
      rw [hcase, measure_univ] at this
      simpa using this
    rw [ae_iff]
    convert hcompl using 2
    ext ω
    simp [Z]

/-- [kallenberg2021], Lemma 29.9, closing clause: almost surely, if the number `κ_h` of the
excursions longer than `h` is finite and not `0`, then the last one has infinite length. In the case
(iii) of the lemma, `κ_h` is almost surely finite and at least `1`. -/
theorem ae_excursionLength_nthLongExcursion_eq_top [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (X ω).longExcursionCount a h = (n + 1 : ℕ) →
      ((X ω).nthLongExcursion a h n).excursionLength a = ⊤ := by
  have hloc_ae := LastReturn.ae_locallyFinite h𝓕 hX h0 hh
  by_cases hZ : ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0
  · filter_upwards [hZ] with ω hω n hn
    rw [hω] at hn
    exact absurd (ENat.natCast_inj.mp hn.symm) (Nat.succ_ne_zero n)
  · have hPZ0 : P {ω | (X ω).longExcursionCount a h = 0} = 0 :=
      measure_zeroCount_eq_zero_of_not_ae_zero h𝓕 hX h0 hZ
    have hXm : Measurable X := measurable_path hX.adapted
    let Zpath : Set (CadlagPath S) := zeroLongCountPath a h
    have hZm : NullMeasurableSet Zpath (P.map X) := by
      have hae : AEMeasurable (fun x : CadlagPath S ↦ x.longExcursionCount a h) (P.map X) :=
        GapObservations.aemeasurable_longCount (P := P.map X) (X := id) aemeasurable_id h ⊤
      exact hae.nullMeasurableSet_preimage (measurableSet_singleton 0)
    have hmapZ : (P.map X) Zpath = 0 := by
      rw [Measure.map_apply₀ hXm.aemeasurable hZm]
      exact hPZ0
    have hnull (n : ℕ) :
        P {ω | (X ω).longExcursionCount a h = (n + 1 : ℕ) ∧
          LastReturn.endTime a h n (X ω) ≠ ⊤} = 0 := by
      let τ : Ω → WithTop ℝ≥0 := fun ω ↦ LastReturn.endTime a h n (X ω)
      let hτ : IsStoppingTime 𝓕 τ := LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted n
      let Eτ : Set Ω := {ω | τ ω ≠ ⊤}
      have hEτ_amb : MeasurableSet[hτ.ambientSpace] Eτ := by
        refine ⟨?_, ?_⟩
        · exact (hτ.measurableSet_eq_top).compl
        · intro t
          have hset : Eτ ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
              {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
            ext ω
            simp only [Eτ, Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · intro h
              exact h.2
            · intro hle
              exact ⟨ne_top_of_le_ne_top (WithTop.coe_ne_top) hle, hle⟩
          rw [hset]
          exact hτ.measurableSet_le t
      have hvτ : ∀ᵐ ω ∂P, ω ∈ Eτ → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a :=
        ae_of_all _ fun ω hω ↦ ⟨hω, endTime_untopD_eq_of_ne_top hω⟩
      have hshift_eq := map_shift_restrict h𝓕 hX h0 hτ hEτ_amb hvτ
      let F : Ω → CadlagPath S := fun ω ↦ (X ω).shift ((τ ω).untopD 0)
      have hFmeas : Measurable F := measurable_shift_at hX hτ.measurable'
      have hZshift : NullMeasurableSet Zpath ((P.restrict Eτ).map F) := by
        change NullMeasurableSet Zpath
          ((P.restrict Eτ).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0)))
        rw [hshift_eq]
        exact hZm.smul_measure (P Eτ)
      have happly := Measure.map_apply₀ (μ := P.restrict Eτ) hFmeas.aemeasurable hZshift
      have hmap_zero : (P.restrict Eτ).map F Zpath = 0 := by
        change ((P.restrict Eτ).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0))) Zpath = 0
        rw [hshift_eq, Measure.smul_apply, smul_eq_mul, hmapZ, mul_zero]
      have hpre_zero : (P.restrict Eτ) (F ⁻¹' Zpath) = 0 := by
        rw [← happly]
        exact hmap_zero
      have hinter_zero : P (Eτ ∩ F ⁻¹' Zpath) = 0 := by
        have := hpre_zero
        rw [Measure.restrict_apply₀' hEτ_amb.1.nullMeasurableSet] at this
        rwa [Set.inter_comm] at this
      let S : Set Ω := {ω | (X ω).longExcursionCount a h = (n + 1 : ℕ) ∧ τ ω ≠ ⊤}
      have hsub_ae : S ≤ᵐ[P] (Eτ ∩ F ⁻¹' Zpath) := by
        filter_upwards [hloc_ae] with ω hlocω hSω
        refine ⟨hSω.2, ?_⟩
        exact shift_zeroLongExcursionCount_of_count_eq_succ (a := a) (x := X ω) (h := h) (n := n)
          hlocω hSω.1 hSω.2
      exact measure_mono_null_ae hsub_ae hinter_zero
    have hnull_ae : ∀ᵐ ω ∂P, ∀ n : ℕ,
        ¬ ((X ω).longExcursionCount a h = (n + 1 : ℕ) ∧
          LastReturn.endTime a h n (X ω) ≠ ⊤) := by
      rw [ae_all_iff]
      intro n
      rw [ae_iff]
      convert hnull n using 2
      ext ω
      simp
    filter_upwards [hloc_ae, hnull_ae] with ω hlocω hnullω n hκ
    let C : Set ℝ≥0 := (X ω).timesAt a
    let A : Set ℝ≥0 := longGapStarts C h
    have hAcard : A.encard = ((n + 1 : ℕ) : ℕ∞) := by
      rw [← longExcursionCount_eq_encard (X ω) h]
      exact hκ
    have hsne : nthLongGapStart C h n ≠ ⊤ := by
      rw [GapRanks.nth_ne_top_iff hlocω, hAcard]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
    set s : ℝ≥0 := (nthLongGapStart C h n).toNNReal
    have hs_coe : (s : ℝ≥0∞) = nthLongGapStart C h n := ENNReal.coe_toNNReal hsne
    obtain ⟨hslong, -⟩ := GapRanks.nth_eq_coe_iff.mp hs_coe.symm
    have hτtop : LastReturn.endTime a h n (X ω) = ⊤ := by
      by_contra hne
      exact hnullω n ⟨hκ, hne⟩
    have hgap_top : gapEnd C s = ⊤ := by
      rcases endTime_eq_top_iff.mp hτtop with h | h
      · exact absurd h hsne
      · simpa [C, s] using h
    have hsum : (s : ℝ≥0∞) + ((X ω).excursionFrom a s).excursionLength a = ⊤ := by
      have hlen := (excursionFrom_mem_excursionPaths (a := a) (x := X ω) hslong.1).2
      rw [hlen, hgap_top]
    have hL : ((X ω).excursionFrom a s).excursionLength a = ⊤ := by
      rcases ENNReal.add_eq_top.mp hsum with h | h
      · exact absurd h ENNReal.coe_ne_top
      · exact h
    simpa [s, CadlagPath.nthLongExcursion] using hL

end LastReturn

end Kallenberg.Internal.LocalTime
