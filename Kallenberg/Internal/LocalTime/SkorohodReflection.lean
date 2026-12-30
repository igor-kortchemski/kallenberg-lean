/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.Compensator.DefinitionChecks
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Bases

/-! # Auxiliary results: The reflection lemma of Skorohod

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.Reflection`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The interval `Set.Iic t` of `ℝ≥0` is compact. -/
theorem isCompact_Iic_nnreal (t : ℝ≥0) : IsCompact (Set.Iic t) := by
  have h : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by ext x; simp
  rw [h]
  exact isCompact_Icc

/-- The image of `s ↦ max (-f s) 0` on `Set.Iic t` is bounded above when `f` is continuous. -/
private lemma bddAbove_max_neg_Iic {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    BddAbove ((fun s : ℝ≥0 => max (-f s) 0) '' Set.Iic t) := by
  obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal t).bddBelow_image hf.continuousOn
  refine ⟨max (-C) 0, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact max_le_max (neg_le_neg (hC ⟨s, hs, rfl⟩)) le_rfl

/-- The image of `s ↦ -f s` on `Set.Iic t` is bounded above when `f` is continuous. -/
private lemma bddAbove_neg_Iic {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    BddAbove ((fun s : ℝ≥0 => -f s) '' Set.Iic t) := by
  obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal t).bddBelow_image hf.continuousOn
  refine ⟨-C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact neg_le_neg (hC ⟨s, hs, rfl⟩)

/-- The image of `f` on `Set.Iic t` is bounded below when `f` is continuous. -/
private lemma bddBelow_f_Iic {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    BddBelow (f '' Set.Iic t) :=
  (isCompact_Iic_nnreal t).bddBelow_image hf.continuousOn

/-- The image of `s ↦ min (f s) 0` on `Set.Iic t` is bounded below when `f` is continuous. -/
private lemma bddBelow_min_f_Iic {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    BddBelow ((fun s : ℝ≥0 => min (f s) 0) '' Set.Iic t) := by
  obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal t).bddBelow_image hf.continuousOn
  refine ⟨min C 0, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact min_le_min (hC ⟨s, hs, rfl⟩) le_rfl

/-- [kallenberg2021], Lemma 29.2, the two formulas for `g`:
`-inf_{s ≤ t} (f_s ∧ 0) = sup_{s ≤ t} ((-f_s) ∨ 0)`, and the minimum and the maximum with `0` may
also be taken outside. -/
theorem neg_iInf_min_eq_iSup_max {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    -(⨅ s : Set.Iic t, min (f s) 0) = ⨆ s : Set.Iic t, max (-f s) 0 ∧
      -min (⨅ s : Set.Iic t, f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 ∧
        max (⨆ s : Set.Iic t, -f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 := by
  have hbdd_min : BddBelow ((fun s : ℝ≥0 => min (f s) 0) '' Set.Iic t) :=
    bddBelow_min_f_Iic hf t
  have hbdd_f : BddBelow (f '' Set.Iic t) := bddBelow_f_Iic hf t
  have hbdd_neg : BddAbove ((fun s : ℝ≥0 => -f s) '' Set.Iic t) := bddAbove_neg_Iic hf t
  have hbdd_max : BddAbove ((fun s : ℝ≥0 => max (-f s) 0) '' Set.Iic t) :=
    bddAbove_max_neg_Iic hf t
  have hInf_min_le_zero : (⨅ s : Set.Iic t, min (f s) 0) ≤ 0 := by
    have h0 : min (f (0 : ℝ≥0)) 0 ≤ 0 := min_le_right _ _
    exact (ciInf_set_le (f := fun s : ℝ≥0 => min (f s) 0) hbdd_min (c := (0 : ℝ≥0)) (by simp)).trans h0
  have hmax_eq : ∀ s : Set.Iic t, -(min (f s) 0) = max (-f s) 0 := fun s => by
    simpa using (max_neg_neg (f s) 0).symm
  have hpart1 : -(⨅ s : Set.Iic t, min (f s) 0) = ⨆ s : Set.Iic t, max (-f s) 0 := by
    apply le_antisymm
    · have hcont_min : Continuous fun s : ℝ≥0 => min (f s) 0 := hf.min continuous_const
      obtain ⟨s0, hs0, hmin_eq⟩ := (isCompact_Iic_nnreal t).exists_sInf_image_eq
        (⟨0, by simp⟩ : (Set.Iic t).Nonempty) hcont_min.continuousOn
      have hInf_eq : (⨅ s : Set.Iic t, min (f s) 0) = min (f s0) 0 :=
        (sInf_image' (f := fun s : ℝ≥0 => min (f s) 0)).symm.trans hmin_eq
      rw [hInf_eq, hmax_eq ⟨s0, hs0⟩]
      exact le_ciSup_set (f := fun s : ℝ≥0 => max (-f s) 0) hbdd_max hs0
    · refine Real.iSup_le ?_ (by linarith [hInf_min_le_zero])
      intro s
      have hle : (⨅ j : Set.Iic t, min (f j) 0) ≤ min (f s) 0 :=
        ciInf_set_le (f := fun j : ℝ≥0 => min (f j) 0) hbdd_min s.2
      rw [← hmax_eq s]
      exact neg_le_neg hle
  have hmin_comm : min (⨅ s : Set.Iic t, f s) 0 = ⨅ s : Set.Iic t, min (f s) 0 := by
    apply le_antisymm
    · refine Real.le_iInf ?_ (min_le_right _ _)
      intro s
      have hle : (⨅ j : Set.Iic t, f j) ≤ f s :=
        ciInf_set_le (f := f) hbdd_f s.2
      exact min_le_min hle le_rfl
    · have hle_f : (⨅ s : Set.Iic t, min (f s) 0) ≤ ⨅ s : Set.Iic t, f s := by
        refine Real.le_iInf ?_ hInf_min_le_zero
        intro s
        exact le_trans (ciInf_set_le (f := fun j : ℝ≥0 => min (f j) 0) hbdd_min s.2) (min_le_left _ _)
      exact le_min hle_f hInf_min_le_zero
  have hpart2 : -min (⨅ s : Set.Iic t, f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 := by
    rw [hmin_comm]
    exact hpart1
  have hpart3 : max (⨆ s : Set.Iic t, -f s) 0 = ⨆ s : Set.Iic t, max (-f s) 0 := by
    apply le_antisymm
    · apply max_le
      · refine Real.iSup_le ?_ (Real.iSup_nonneg (fun _ => le_max_right _ _))
        intro s
        exact le_trans (le_max_left _ _)
          (le_ciSup_set (f := fun s : ℝ≥0 => max (-f s) 0) hbdd_max s.2)
      · exact Real.iSup_nonneg (fun _ => le_max_right _ _)
    · refine Real.iSup_le ?_ (le_max_right _ _)
      intro s
      apply max_le
      · exact le_trans (le_ciSup_set (f := fun s : ℝ≥0 => -f s) hbdd_neg s.2) (le_max_left _ _)
      · exact le_max_right _ _
  exact ⟨hpart1, hpart2, hpart3⟩

/-- The running supremum `t ↦ sup_{s ≤ t} max (-f s) 0` of the reflection lemma of Skorohod. -/
private noncomputable def skorohodSup (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ⨆ s : Set.Iic t, max (-f s) 0

/-- The running supremum `skorohodSup f` is nondecreasing. -/
private lemma skorohodSup_mono {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Monotone (skorohodSup f) := by
  intro a b hab
  refine Real.iSup_le ?_ (Real.iSup_nonneg (fun _ => le_max_right _ _))
  intro s
  exact le_ciSup_set (f := fun s : ℝ≥0 => max (-f s) 0) (bddAbove_max_neg_Iic hf b)
    (Set.mem_Iic.mpr (le_trans s.2 hab))

/-- The running supremum vanishes at `0` when `f 0 ≥ 0`. -/
private lemma skorohodSup_zero {f : ℝ≥0 → ℝ} (h0 : 0 ≤ f 0) : skorohodSup f 0 = 0 := by
  apply le_antisymm
  · refine Real.iSup_le ?_ le_rfl
    intro s
    have hs : s.1 = 0 := le_antisymm s.2 (zero_le : (0 : ℝ≥0) ≤ s.1)
    rw [hs]
    exact (max_eq_right (neg_nonpos.mpr h0)).le
  · exact Real.iSup_nonneg (fun _ => le_max_right _ _)

/-- The path `f + skorohodSup f` is nonnegative. -/
private lemma nonneg_add_skorohodSup {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    0 ≤ f t + skorohodSup f t := by
  have hle : max (-f t) 0 ≤ skorohodSup f t :=
    le_ciSup_set (f := fun s : ℝ≥0 => max (-f s) 0) (bddAbove_max_neg_Iic hf t)
      (c := t) (by simp)
  have h : -f t ≤ skorohodSup f t := le_trans (le_max_left _ _) hle
  linarith

/-- Multiplication by `t : ℝ≥0` maps `[0, 1]` onto `[0, t]`. -/
private lemma mul_Icc_zero_one_eq_Icc (t : ℝ≥0) :
    (fun u : ℝ≥0 => t * u) '' Set.Icc 0 1 = Set.Icc 0 t := by
  ext s
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_nonneg (zero_le : (0 : ℝ≥0) ≤ t) hu.1,
      mul_le_of_le_one_right (zero_le : (0 : ℝ≥0) ≤ t) hu.2⟩
  · rintro ⟨hs0, hst⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have hs : s = 0 := le_antisymm hst hs0
      exact ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ 1)⟩, by simp [hs]⟩
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      refine ⟨s / t, ⟨(zero_le : (0 : ℝ≥0) ≤ s / t), ?_⟩, ?_⟩
      · exact (div_le_one htpos).mpr hst
      · exact mul_div_cancel₀ s ht

/-- The running supremum `skorohodSup f` is continuous when `f` is continuous. -/
private lemma continuous_skorohodSup {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous (skorohodSup f) := by
  let Φ : ℝ≥0 → ℝ≥0 → ℝ := fun t u => max (-f (t * u)) 0
  have hΦ : Continuous (Function.uncurry Φ) :=
    (hf.comp (continuous_fst.mul continuous_snd)).neg.max continuous_const
  have hcont := IsCompact.continuous_sSup (f := Φ) (K := Set.Icc (0 : ℝ≥0) 1) isCompact_Icc hΦ
  convert hcont using 1
  funext t
  change skorohodSup f t = sSup (Φ t '' Set.Icc (0 : ℝ≥0) 1)
  rw [skorohodSup, ← sSup_image' (f := fun s : ℝ≥0 => max (-f s) 0)]
  congr 1
  have hIcc : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by ext x; simp
  change (fun s : ℝ≥0 => max (-f s) 0) '' Set.Iic t =
    ((fun s : ℝ≥0 => max (-f s) 0) ∘ fun u : ℝ≥0 => t * u) '' Set.Icc (0 : ℝ≥0) 1
  rw [Set.image_comp, mul_Icc_zero_one_eq_Icc, ← hIcc]

/-- If `f + skorohodSup f` is positive on `[p, q]`, then `skorohodSup f` is constant there. -/
private lemma skorohodSup_eq_of_pos_Icc {f : ℝ≥0 → ℝ} (hf : Continuous f) {p q : ℝ≥0} (hpq : p < q)
    (hpos : ∀ r ∈ Set.Icc p q, 0 < f r + skorohodSup f r) :
    skorohodSup f p = skorohodSup f q := by
  have hle : skorohodSup f p ≤ skorohodSup f q := skorohodSup_mono hf hpq.le
  refine le_antisymm hle ?_
  by_contra hnot
  have hlt : skorohodSup f p < skorohodSup f q := lt_of_not_ge hnot
  have hFcont : Continuous fun s : ℝ≥0 => max (-f s) 0 :=
    hf.neg.max continuous_const
  have hne : (Set.Iic q).Nonempty := ⟨0, by simp⟩
  obtain ⟨s, hsq, hsup_eq⟩ :=
    (isCompact_Iic_nnreal q).exists_sSup_image_eq hne hFcont.continuousOn
  have hGq_eq : skorohodSup f q = max (-f s) 0 :=
    (sSup_image' (f := fun r : ℝ≥0 => max (-f r) 0)).symm.trans hsup_eq
  have hps : p < s := by
    refine lt_of_not_ge fun hsp => ?_
    have hFs_le : max (-f s) 0 ≤ skorohodSup f p :=
      le_ciSup_set (f := fun s : ℝ≥0 => max (-f s) 0) (bddAbove_max_neg_Iic hf p)
        (Set.mem_Iic.mpr hsp)
    linarith [hGq_eq, hFs_le]
  have hspos : 0 < f s + skorohodSup f s := hpos s ⟨hps.le, hsq⟩
  have hGs_le : skorohodSup f s ≤ skorohodSup f q := skorohodSup_mono hf hsq
  have hGp_nonneg : 0 ≤ skorohodSup f p := Real.iSup_nonneg (fun _ => le_max_right _ _)
  have hGq_pos : 0 < skorohodSup f q := lt_of_le_of_lt hGp_nonneg hlt
  have hnegfs : -f s = skorohodSup f q := by
    have hFs_pos : 0 < max (-f s) 0 := by linarith [hGq_eq, hGq_pos]
    have hneg_pos : 0 < -f s := by
      by_contra hle0
      have hF_eq0 : max (-f s) 0 = 0 := max_eq_right (le_of_not_gt hle0)
      linarith [hFs_pos, hF_eq0]
    rw [hGq_eq]
    exact (max_eq_left hneg_pos.le).symm
  linarith [hspos, hGs_le, hnegfs]

/-- The path measure of the running supremum gives no mass to the set where `f + skorohodSup f` is
positive. -/
private lemma pathMeasure_skorohodSup_eq_zero {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    pathMeasure (skorohodSup f) {t | 0 < f t + skorohodSup f t} = 0 := by
  let U : Set ℝ≥0 := {t | 0 < f t + skorohodSup f t}
  have hUopen : IsOpen U := by
    have hcont : Continuous fun t : ℝ≥0 => f t + skorohodSup f t :=
      hf.add (continuous_skorohodSup hf)
    simpa [U, Set.preimage, Set.Ioi] using IsOpen.preimage hcont isOpen_Ioi
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let P : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ∈ D ∧ p.2 ∈ D ∧ Set.Icc p.1 p.2 ⊆ U}
  have hPcount : P.Countable := by
    refine Set.Countable.mono ?_ (hDcount.prod hDcount)
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hcover : U \ {0} ⊆ ⋃ p ∈ P, Set.Ioc p.1 p.2 := by
    intro t ht
    have hmemU : t ∈ U := ht.1
    have htne : t ≠ 0 := by
      intro h; exact ht.2 (Set.mem_singleton_iff.mpr h)
    have ht0 : 0 < t := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm htne)
    obtain ⟨l, u, htlu, hlu_sub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' (a := t) (s := U) ⟨0, ht0⟩ ⟨t + 1, lt_add_one t⟩).mp
        (hUopen.mem_nhds hmemU)
    obtain ⟨hl_t, ht_u⟩ := Set.mem_Ioo.mp htlu
    obtain ⟨p, ⟨hpIoo, hpD⟩⟩ :=
      hDdense.inter_open_nonempty (Set.Ioo l t) isOpen_Ioo (Set.nonempty_Ioo.mpr hl_t)
    obtain ⟨q, ⟨hqIoo, hqD⟩⟩ :=
      hDdense.inter_open_nonempty (Set.Ioo t u) isOpen_Ioo (Set.nonempty_Ioo.mpr ht_u)
    obtain ⟨hlp, hpt⟩ := Set.mem_Ioo.mp hpIoo
    obtain ⟨htq, hqu⟩ := Set.mem_Ioo.mp hqIoo
    have hIcc_sub_U : Set.Icc p q ⊆ U := by
      intro r hr
      obtain ⟨hpr, hrq⟩ := Set.mem_Icc.mp hr
      exact hlu_sub (Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hlp hpr, lt_of_le_of_lt hrq hqu⟩)
    refine Set.mem_iUnion.mpr ⟨(p, q), ?_⟩
    refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
    · exact ⟨hpD, hqD, hIcc_sub_U⟩
    · exact Set.mem_Ioc.mpr ⟨hpt, htq.le⟩
  have hnull_each : ∀ p ∈ P, pathMeasure (skorohodSup f) (Set.Ioc p.1 p.2) = 0 := by
    intro p hp
    by_cases hpq : p.1 < p.2
    · have hpos : ∀ r ∈ Set.Icc p.1 p.2, 0 < f r + skorohodSup f r := fun r hr => hp.2.2 hr
      have heq : skorohodSup f p.1 = skorohodSup f p.2 :=
        skorohodSup_eq_of_pos_Icc hf hpq hpos
      have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec (skorohodSup_mono hf)
        (continuous_skorohodSup hf).isRightContinuous).1 p.1 p.2
      rw [hspec]
      simp [heq]
    · have hempty : Set.Ioc p.1 p.2 = ∅ := Set.Ioc_eq_empty_iff.mpr hpq
      rw [hempty]
      exact measure_empty
  have hUnionNull : pathMeasure (skorohodSup f) (⋃ p ∈ P, Set.Ioc p.1 p.2) = 0 := by
    rw [measure_biUnion_null_iff hPcount]
    exact hnull_each
  have hZeroNull : pathMeasure (skorohodSup f) ({0} : Set ℝ≥0) = 0 := by
    have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec (skorohodSup_mono hf)
      (continuous_skorohodSup hf).isRightContinuous).2.1 0
    simp [hspec, Kallenberg.Internal.Compensator.pathJump_zero]
  have hU_sub : U ⊆ (⋃ p ∈ P, Set.Ioc p.1 p.2) ∪ {0} := by
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inr (Set.mem_singleton_iff.mpr ht0)
    · exact Or.inl (hcover ⟨ht, by simpa using ht0⟩)
  exact measure_mono_null hU_sub (measure_union_null hUnionNull hZeroNull)

/-- A solution of the reflection problem is the running supremum `skorohodSup f`. -/
private lemma eq_skorohodSup_of_isSkorohodReflectionTerm {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : IsSkorohodReflectionTerm f g) (t : ℝ≥0) :
    g t = skorohodSup f t := by
  have h0t : 0 ≤ g t := by
    have h := hg.mono (show (0 : ℝ≥0) ≤ t from zero_le)
    rwa [hg.zero] at h
  have hle : skorohodSup f t ≤ g t := by
    refine Real.iSup_le ?_ h0t
    intro s
    have hgs : -f s ≤ g s := by
      have hnonneg := hg.nonneg s.1
      linarith
    exact max_le (le_trans hgs (hg.mono s.2)) h0t
  refine le_antisymm ?_ hle
  by_cases hgt : g t = 0
  · rw [hgt]
    exact Real.iSup_nonneg (fun _ => le_max_right _ _)
  · have hgt_pos : 0 < g t := lt_of_le_of_ne h0t (Ne.symm hgt)
    let Z : Set ℝ≥0 := {s | s ≤ t ∧ f s + g s = 0}
    have hZne : Z.Nonempty := by
      by_contra hZemp
      have hZeq : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hZemp
      have hIoc_sub_U : Set.Ioc 0 t ⊆ {u : ℝ≥0 | 0 < f u + g u} := by
        intro u hu
        have hle : u ≤ t := hu.2
        have hnotZ : u ∉ Z := by rw [hZeq]; exact Set.notMem_empty u
        have hne : f u + g u ≠ 0 := fun hzero => hnotZ ⟨hle, hzero⟩
        exact lt_of_le_of_ne (hg.nonneg u) (Ne.symm hne)
      have hnull : pathMeasure g (Set.Ioc 0 t) = 0 :=
        measure_mono_null hIoc_sub_U hg.pathMeasure_eq_zero
      have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec hg.mono
        hg.continuous.isRightContinuous).1 0 t
      rw [hspec, hg.zero, sub_zero] at hnull
      have hle0 : g t ≤ 0 := by
        have := ENNReal.ofReal_eq_zero.mp hnull
        linarith
      linarith
    have hZclosed : IsClosed Z := by
      have hcont : Continuous fun s : ℝ≥0 => f s + g s := hf.add hg.continuous
      have hclosed_eq : IsClosed {s : ℝ≥0 | f s + g s = 0} :=
        IsClosed.preimage hcont isClosed_singleton
      have hZeq : Z = Set.Iic t ∩ {s : ℝ≥0 | f s + g s = 0} := by
        ext x; simp [Z]
      rw [hZeq]
      exact isClosed_Iic.inter hclosed_eq
    have hZcompact : IsCompact Z :=
      (isCompact_Iic_nnreal t).of_isClosed_subset hZclosed (fun x hx => Set.mem_Iic.mpr hx.1)
    obtain ⟨s, hsmax⟩ := hZcompact.exists_isGreatest hZne
    have hsle : s ≤ t := hsmax.1.1
    have hfs_gs : f s + g s = 0 := hsmax.1.2
    have hIoc_sub_U : Set.Ioc s t ⊆ {u : ℝ≥0 | 0 < f u + g u} := by
      intro u hu
      have hut : u ≤ t := hu.2
      have hnotZ : u ∉ Z := fun huZ => not_le_of_gt hu.1 (hsmax.2 huZ)
      have hne : f u + g u ≠ 0 := fun hzero => hnotZ ⟨hut, hzero⟩
      exact lt_of_le_of_ne (hg.nonneg u) (Ne.symm hne)
    have hnull : pathMeasure g (Set.Ioc s t) = 0 :=
      measure_mono_null hIoc_sub_U hg.pathMeasure_eq_zero
    have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec hg.mono
      hg.continuous.isRightContinuous).1 s t
    rw [hspec] at hnull
    have hle_s : g t ≤ g s := by
      have := ENNReal.ofReal_eq_zero.mp hnull
      linarith
    have hge_s : g s ≤ g t := hg.mono hsle
    have hgt_eq_gs : g t = g s := le_antisymm hle_s hge_s
    have hgs_eq : g s = -f s := by linarith [hfs_gs]
    have hmax_le : -f s ≤ skorohodSup f t := by
      have hF : max (-f s) 0 ≤ skorohodSup f t :=
        le_ciSup_set (f := fun r : ℝ≥0 => max (-f r) 0) (bddAbove_max_neg_Iic hf t)
          (Set.mem_Iic.mpr hsle)
      exact le_trans (le_max_left _ _) hF
    linarith [hgt_eq_gs, hgs_eq, hmax_le]

/-- [kallenberg2021], Lemma 29.2 (Skorohod): a solution `g` of the reflection problem for `f` is the
running supremum `g_t = max (-inf_{s ≤ t} f_s) 0`. -/
theorem isSkorohodReflectionTerm_eq_max_neg_iInf {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : IsSkorohodReflectionTerm f g) (t : ℝ≥0) :
    g t = max (-(⨅ s : Set.Iic t, f s)) 0 := by
  have h := eq_skorohodSup_of_isSkorohodReflectionTerm hf hg t
  rw [h, skorohodSup]
  rw [← (neg_iInf_min_eq_iSup_max hf t).2.1]
  simpa using (max_neg_neg (⨅ s : Set.Iic t, f s) 0).symm

/-- [kallenberg2021], Lemma 29.2 (Skorohod): for a continuous `f` with `f 0 ≥ 0`, the function
`g_t = sup_{s ≤ t} (-f_s) ∨ 0` is the unique nondecreasing continuous function with `g 0 = 0`,
`f + g ≥ 0` and `∫ 1 {f + g > 0} dg = 0`. The equivalence contains both the existence and the
uniqueness. The suprema are over nonempty bounded sets. -/
theorem isSkorohodReflectionTerm_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : 0 ≤ f 0) (g : ℝ≥0 → ℝ) :
    IsSkorohodReflectionTerm f g ↔ ∀ t, g t = ⨆ s : Set.Iic t, max (-f s) 0 := by
  constructor
  · intro hg t
    have h := eq_skorohodSup_of_isSkorohodReflectionTerm hf hg t
    simpa [skorohodSup] using h
  · intro hg
    have hgeq : g = skorohodSup f := by
      funext t
      exact hg t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hgeq]
      exact skorohodSup_mono hf
    · rw [hgeq]
      exact continuous_skorohodSup hf
    · rw [hgeq]
      exact skorohodSup_zero h0
    · intro t
      rw [hgeq]
      exact nonneg_add_skorohodSup hf t
    · rw [hgeq]
      exact pathMeasure_skorohodSup_eq_zero hf

end Kallenberg.Internal.LocalTime
