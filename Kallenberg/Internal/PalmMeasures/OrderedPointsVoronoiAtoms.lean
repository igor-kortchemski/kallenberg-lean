/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion

/-! # Auxiliary results

Ordered points on the line, Voronoi cell of one point, atoms on the integers.

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.CampbellMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The set of measures having a positive atom in a fixed set of integers is measurable. -/
private lemma measurableSet_exists_atom_positive_int (U : Set ℤ) :
    MeasurableSet {μ : Measure ℤ | ∃ n ∈ U, 0 < μ {n}} := by
  have heq : {μ : Measure ℤ | ∃ n ∈ U, 0 < μ {n}} =
      ⋃ n : ℤ, {μ : Measure ℤ | n ∈ U ∧ 0 < μ {n}} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : n ∈ U
  · have hset : {μ : Measure ℤ | n ∈ U ∧ 0 < μ {n}} = {μ : Measure ℤ | 0 < μ {n}} := by
      ext μ
      simp [hn]
    rw [hset]
    exact measurableSet_lt measurable_const (Measure.measurable_coe (measurableSet_singleton n))
  · have hset : {μ : Measure ℤ | n ∈ U ∧ 0 < μ {n}} = ∅ := by
      ext μ
      simp [hn]
    rw [hset]
    exact MeasurableSet.empty

/-- The set of measures hitting every member of a finite family of sets of integers is measurable.
-/
private lemma measurableSet_hit_all_int (F : Finset (Set ℤ)) :
    MeasurableSet {μ : Measure ℤ | ∀ U ∈ F, ∃ n ∈ U, 0 < μ {n}} := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert U F hU ih =>
      have heq : {μ : Measure ℤ | ∀ V ∈ insert U F, ∃ n ∈ V, 0 < μ {n}} =
          {μ : Measure ℤ | ∃ n ∈ U, 0 < μ {n}} ∩
            {μ : Measure ℤ | ∀ V ∈ F, ∃ n ∈ V, 0 < μ {n}} := by
        ext μ
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨h U (Or.inl rfl), fun V hV ↦ h V (Or.inr hV)⟩
        · rintro ⟨hU', hF'⟩ V (rfl | hV)
          · exact hU'
          · exact hF' V hV
      rw [heq]
      exact (measurableSet_exists_atom_positive_int U).inter ih

/-- A set of integers intersects the atoms of a measure if it contains an atom. -/
private lemma nonempty_inter_atoms_iff {Ω : Type*} (ζ : Ω → Measure ℤ) (ω : Ω) (U : Set ℤ) :
    (({n : ℤ | 0 < ζ ω {n}}) ∩ U).Nonempty ↔ ∃ n ∈ U, 0 < ζ ω {n} := by
  constructor
  · rintro ⟨n, hn, hnU⟩
    exact ⟨n, hnU, hn⟩
  · rintro ⟨n, hnU, hn⟩
    exact ⟨n, hn, hnU⟩

/-- The mass of a singleton under the translation of a measure by a negative integer. -/
private lemma map_add_neg_apply_singleton (μ : Measure ℤ) (r m : ℤ) :
    (μ.map (fun n : ℤ ↦ -r + n)) {m} = μ {m + r} := by
  have hmeas : Measurable (fun n : ℤ ↦ -r + n) := measurable_const.add measurable_id
  rw [Measure.map_apply hmeas (measurableSet_singleton m)]
  congr 1
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor <;> intro h <;> omega

/-- Check of `IsStationaryRandomClosedSet` and `IsTranslationStationary`: the set of the atoms of a
stationary random measure on `ℤ` is a stationary random closed set. -/
theorem isStationaryRandomClosedSet_atoms_int {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ζ : Ω → Measure ℤ} (hζ : Measurable ζ) (hst : IsTranslationStationary ζ P) :
    IsStationaryRandomClosedSet (fun ω ↦ {n : ℤ | 0 < ζ ω {n}}) P := by
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω ↦ isClosed_discrete _
  · intro U _
    have heq : {ω | (({n : ℤ | 0 < ζ ω {n}}) ∩ U).Nonempty} =
        ζ ⁻¹' {μ : Measure ℤ | ∃ n ∈ U, 0 < μ {n}} := by
      ext ω
      exact nonempty_inter_atoms_iff ζ ω U
    rw [heq]
    exact (measurableSet_exists_atom_positive_int U).preimage hζ
  · intro r F _
    have hS := measurableSet_hit_all_int F
    have h1 := (hst (-r)).measure_mem_eq hS
    have hR : {ω | ∀ U ∈ F, (({n : ℤ | 0 < ζ ω {n}}) ∩ U).Nonempty} =
        ζ ⁻¹' {μ : Measure ℤ | ∀ U ∈ F, ∃ n ∈ U, 0 < μ {n}} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h U hU
        exact (nonempty_inter_atoms_iff ζ ω U).1 (h U hU)
      · intro h U hU
        exact (nonempty_inter_atoms_iff ζ ω U).2 (h U hU)
    have hL : {ω | ∀ U ∈ F, (({n : ℤ | 0 < ζ ω {n}}) ∩ (fun n : ℤ ↦ r + n) '' U).Nonempty} =
        (fun ω ↦ (ζ ω).map (fun n : ℤ ↦ -r + n)) ⁻¹'
          {μ : Measure ℤ | ∀ U ∈ F, ∃ n ∈ U, 0 < μ {n}} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hshift : ∀ U : Set ℤ,
          (({n : ℤ | 0 < ζ ω {n}}) ∩ (fun n : ℤ ↦ r + n) '' U).Nonempty ↔
            ∃ n ∈ U, 0 < ζ ω {n + r} := by
        intro U
        constructor
        · rintro ⟨m, hm, ⟨n, hnU, rfl⟩⟩
          exact ⟨n, hnU, by rwa [add_comm]⟩
        · rintro ⟨n, hnU, hn⟩
          exact ⟨r + n, by rwa [add_comm] at hn, ⟨n, hnU, rfl⟩⟩
      constructor
      · intro h U hU
        obtain ⟨n, hnU, hn⟩ := (hshift U).1 (h U hU)
        exact ⟨n, hnU, by rwa [map_add_neg_apply_singleton]⟩
      · intro h U hU
        rw [hshift U]
        obtain ⟨n, hnU, hn⟩ := h U hU
        exact ⟨n, hnU, by rwa [map_add_neg_apply_singleton] at hn⟩
    rw [hL, hR, h1]

/-- For a positive integer `k`, the natural number `k - 1` is strictly smaller than `k`. -/
private lemma not_toNat_le_pred_toNat {k : ℤ} (hk : 0 < k) :
    ¬ (k.toNat ≤ (k - 1).toNat) := by omega

/-- A strictly increasing sequence of reals indexed by `ℤ`, nonpositive at `0` and positive at `1`,
is positive exactly at the positive indices. -/
private lemma strictMono_pos_iff {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0) (h1 : 0 < a 1)
    (k : ℤ) :
    0 < a k ↔ 0 < k := by
  constructor
  · intro hk
    by_contra h
    have hle : a k ≤ 0 := le_trans (ha.monotone (le_of_not_gt h)) h0
    linarith
  · intro hk
    have hle : a 1 ≤ a k := ha.monotone (by omega : (1 : ℤ) ≤ k)
    linarith

/-- A strictly increasing sequence of reals indexed by `ℤ`, nonpositive at `0` and positive at `1`,
is nonpositive exactly at the nonpositive indices. -/
private lemma strictMono_nonpos_iff {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0) (h1 : 0 < a 1)
    (k : ℤ) :
    a k ≤ 0 ↔ k ≤ 0 := by
  constructor
  · intro hk
    by_contra h
    have hk1 : (1 : ℤ) ≤ k := by omega
    have hle : a 1 ≤ a k := ha.monotone hk1
    linarith
  · intro hk
    exact le_trans (ha.monotone hk) h0

/-- For a positive index, the number of points of the enumeration in `(0, t]` is at least `n`
exactly when `a n ≤ t`. -/
private lemma sum_dirac_mass_Ioc_le_iff {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0)
    (h1 : 0 < a 1) {n : ℤ} (hn : 0 < n) (t : ℝ) :
    (n.toNat : ℝ≥0∞) ≤ (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Ioc 0 t) ↔ a n ≤ t := by
  have hpos := strictMono_pos_iff ha h0 h1
  have hmass : (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Ioc (0 : ℝ) t) =
      (({k : ℤ | 0 < a k ∧ a k ≤ t} : Set ℤ).encard : ℝ≥0∞) := by
    rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard a measurableSet_Ioc]
    rfl
  rw [hmass]
  constructor
  · intro h
    by_contra hnot
    have hlt : t < a n := lt_of_not_ge hnot
    have hsub : ({k : ℤ | 0 < a k ∧ a k ≤ t} : Set ℤ) ⊆
        ((Finset.Ico (1 : ℤ) n : Finset ℤ) : Set ℤ) := by
      intro k hk
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico] at hk ⊢
      have hklt : k < n := by
        by_contra hge
        have hle : a n ≤ a k := ha.monotone (le_of_not_gt hge)
        linarith [hk.2]
      exact ⟨by have := (hpos k).1 hk.1; omega, hklt⟩
    have hle_enc : ({k : ℤ | 0 < a k ∧ a k ≤ t} : Set ℤ).encard ≤
        ((Finset.Ico (1 : ℤ) n : Finset ℤ) : Set ℤ).encard :=
      Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Ico] at hle_enc
    have hle2 : (n.toNat : ℝ≥0∞) ≤ ((n - 1).toNat : ℝ≥0∞) :=
      le_trans h (by exact_mod_cast hle_enc)
    have hle3 : n.toNat ≤ (n - 1).toNat := by exact_mod_cast hle2
    exact not_toNat_le_pred_toNat hn hle3
  · intro hle
    have hsub : ((Finset.Icc (1 : ℤ) n : Finset ℤ) : Set ℤ) ⊆
        {k : ℤ | 0 < a k ∧ a k ≤ t} := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨(hpos k).2 (by omega), le_trans (ha.monotone hk.2) hle⟩
    have hle_enc : ((Finset.Icc (1 : ℤ) n : Finset ℤ) : Set ℤ).encard ≤
        ({k : ℤ | 0 < a k ∧ a k ≤ t} : Set ℤ).encard :=
      Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle_enc
    have hcast : (n + 1 - 1).toNat = n.toNat := by congr 1; ring
    rw [hcast] at hle_enc
    exact_mod_cast hle_enc

/-- For a nonpositive index, the number of points of the enumeration in `[t, 0]` is at least
`1 - n` exactly when `t ≤ a n`. -/
private lemma sum_dirac_mass_Icc_le_iff {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0)
    (h1 : 0 < a 1) {n : ℤ} (hn : n ≤ 0) (t : ℝ) :
    ((1 - n).toNat : ℝ≥0∞) ≤ (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Icc t 0) ↔
      t ≤ a n := by
  have hnonpos := strictMono_nonpos_iff ha h0 h1
  have hmass : (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Icc t (0 : ℝ)) =
      (({k : ℤ | t ≤ a k ∧ k ≤ 0} : Set ℤ).encard : ℝ≥0∞) := by
    rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard a measurableSet_Icc]
    congr 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hk
      simp only [Set.mem_Icc] at hk
      exact ⟨hk.1, (hnonpos k).1 hk.2⟩
    · intro hk
      simp only [Set.mem_Icc]
      exact ⟨hk.1, (hnonpos k).2 hk.2⟩
  rw [hmass]
  constructor
  · intro h
    by_contra hnot
    have hlt : a n < t := lt_of_not_ge hnot
    have hsub : ({k : ℤ | t ≤ a k ∧ k ≤ 0} : Set ℤ) ⊆
        ((Finset.Icc (n + 1) 0 : Finset ℤ) : Set ℤ) := by
      intro k hk
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hk ⊢
      have hkgt : n < k := by
        by_contra hle
        have ha' : a k ≤ a n := ha.monotone (le_of_not_gt hle)
        linarith [hk.1]
      exact ⟨by omega, hk.2⟩
    have hle_enc : ({k : ℤ | t ≤ a k ∧ k ≤ 0} : Set ℤ).encard ≤
        ((Finset.Icc (n + 1) 0 : Finset ℤ) : Set ℤ).encard :=
      Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle_enc
    have hcast : (0 + 1 - (n + 1)).toNat = ((1 - n) - 1).toNat := by congr 1; ring
    rw [hcast] at hle_enc
    have hle2 : ((1 - n).toNat : ℝ≥0∞) ≤ (((1 - n) - 1).toNat : ℝ≥0∞) :=
      le_trans h (by exact_mod_cast hle_enc)
    have hle3 : (1 - n).toNat ≤ ((1 - n) - 1).toNat := by exact_mod_cast hle2
    exact not_toNat_le_pred_toNat (by omega : (0 : ℤ) < 1 - n) hle3
  · intro hle
    have hsub : ((Finset.Icc n 0 : Finset ℤ) : Set ℤ) ⊆
        {k : ℤ | t ≤ a k ∧ k ≤ 0} := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨le_trans hle (ha.monotone hk.1), hk.2⟩
    have hle_enc : ((Finset.Icc n 0 : Finset ℤ) : Set ℤ).encard ≤
        ({k : ℤ | t ≤ a k ∧ k ≤ 0} : Set ℤ).encard :=
      Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle_enc
    exact_mod_cast hle_enc

/-- Check of `orderedPoint`, [kallenberg2021], before Theorem 31.3: for points
`… < a (-1) < a 0 ≤ 0 < a 1 < …`, it gives back the enumeration `a`. -/
theorem orderedPoint_sum_dirac {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0) (h1 : 0 < a 1)
    (n : ℤ) :
    orderedPoint (Measure.sum fun k ↦ Measure.dirac (a k)) n = a n := by
  classical
  by_cases hn : 0 < n
  · rw [orderedPoint, ite_eq_left hn]
    have hposAn : (0 : ℝ) < a n := (strictMono_pos_iff ha h0 h1 n).2 hn
    have hS : {t : ℝ | 0 < t ∧
        (n.toNat : ℝ≥0∞) ≤ (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Ioc 0 t)} =
        Set.Ici (a n) := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · intro h
        exact (sum_dirac_mass_Ioc_le_iff ha h0 h1 hn t).1 h.2
      · intro hle
        exact ⟨lt_of_lt_of_le hposAn hle, (sum_dirac_mass_Ioc_le_iff ha h0 h1 hn t).2 hle⟩
    rw [hS]
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨a n, Set.mem_Ici.2 le_rfl, rfl⟩
    · refine le_sInf fun y hy ↦ ?_
      obtain ⟨t, ht, rfl⟩ := hy
      exact EReal.coe_le_coe_iff.mpr (show a n ≤ t from ht)
  · rw [orderedPoint, ite_eq_right hn]
    have hnonpos : n ≤ 0 := le_of_not_gt hn
    have hnonposAn : a n ≤ 0 := (strictMono_nonpos_iff ha h0 h1 n).2 hnonpos
    have hS : {t : ℝ | t ≤ 0 ∧
        ((1 - n).toNat : ℝ≥0∞) ≤ (Measure.sum fun k ↦ Measure.dirac (a k)) (Set.Icc t 0)} =
        Set.Iic (a n) := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor
      · intro h
        exact (sum_dirac_mass_Icc_le_iff ha h0 h1 hnonpos t).1 h.2
      · intro hle
        exact ⟨le_trans hle hnonposAn, (sum_dirac_mass_Icc_le_iff ha h0 h1 hnonpos t).2 hle⟩
    rw [hS]
    refine le_antisymm ?_ ?_
    · refine sSup_le fun y hy ↦ ?_
      obtain ⟨t, ht, rfl⟩ := hy
      exact EReal.coe_le_coe_iff.mpr (show t ≤ a n from ht)
    · exact le_sSup ⟨a n, Set.mem_Iic.2 le_rfl, rfl⟩

/-- Check of `voronoiCell`: if `0` is the only point, its cell is the whole space. -/
theorem voronoiCell_dirac_zero {d : ℕ} :
    voronoiCell (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) = Set.univ := by
  ext x
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [Measure.dirac_apply' _ measurableSet_ball]
  have hx : (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.ball x ‖x‖ := by
    simp [Metric.mem_ball, dist_eq_norm]
  simp [hx]

/-- Used for the measurability of `orderedPoint`: for `n > 0`, the `n`-th ordered point lies below
`b` exactly when some rational level in `(0, b)` carries `n` points. -/
theorem orderedPoint_lt_iff_exists_rat {μ : Measure ℝ} {n : ℤ} (hn : 0 < n) {b : ℝ} :
    orderedPoint μ n < (b : EReal) ↔
      ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < b ∧
        (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 (q : ℝ)) := by
  rw [orderedPoint, ite_eq_left hn]
  constructor
  · intro h
    obtain ⟨y, hy, hyb⟩ := sInf_lt_iff.1 h
    obtain ⟨t, ht, rfl⟩ := hy
    have htb : t < b := EReal.coe_lt_coe_iff.1 hyb
    obtain ⟨q, hqt, hqb⟩ := exists_rat_btwn htb
    refine ⟨q, lt_trans ht.1 hqt, hqb, ?_⟩
    exact le_trans ht.2 (measure_mono (Set.Ioc_subset_Ioc_right hqt.le))
  · rintro ⟨q, hq0, hqb, hq⟩
    have hmem : (q : ℝ) ∈ {t : ℝ | 0 < t ∧
        (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 t)} := ⟨hq0, hq⟩
    calc sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 0 < t ∧
          (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 t)})
        ≤ ((q : ℝ) : EReal) := sInf_le (a := ((q : ℝ) : EReal)) ⟨(q : ℝ), hmem, rfl⟩
      _ < (b : EReal) := EReal.coe_lt_coe_iff.2 hqb

/-- Used for the measurability of `orderedPoint`: for `n ≤ 0`, the `n`-th ordered point lies above
`b` exactly when some rational level in `(b, 0]` carries `1 - n` points. -/
theorem lt_orderedPoint_iff_exists_rat {μ : Measure ℝ} {n : ℤ} (hn : n ≤ 0) {b : ℝ} :
    (b : EReal) < orderedPoint μ n ↔
      ∃ q : ℚ, (q : ℝ) ≤ 0 ∧ b < (q : ℝ) ∧
        ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc (q : ℝ) 0) := by
  rw [orderedPoint, ite_eq_right (not_lt.2 hn)]
  constructor
  · intro h
    obtain ⟨y, hy, hby⟩ := lt_sSup_iff.1 h
    obtain ⟨t, ht, rfl⟩ := hy
    have hbt : b < t := EReal.coe_lt_coe_iff.1 hby
    obtain ⟨q, hbq, hqt⟩ := exists_rat_btwn hbt
    refine ⟨q, le_of_lt (lt_of_lt_of_le hqt ht.1), hbq, ?_⟩
    exact le_trans ht.2 (measure_mono (Set.Icc_subset_Icc_left hqt.le))
  · rintro ⟨q, hq0, hbq, hq⟩
    have hmem : (q : ℝ) ∈ {t : ℝ | t ≤ 0 ∧
        ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc t 0)} := ⟨hq0, hq⟩
    calc (b : EReal) < ((q : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hbq
      _ ≤ sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | t ≤ 0 ∧
            ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc t 0)}) :=
        le_sSup (a := ((q : ℝ) : EReal)) ⟨(q : ℝ), hmem, rfl⟩

/-- Used for Theorems 31.3 (iii) and 31.4 of [kallenberg2021]: `μ ↦ orderedPoint μ n` is measurable
on the space of all measures on `ℝ`. -/
theorem measurable_orderedPoint (n : ℤ) :
    Measurable fun μ : Measure ℝ ↦ orderedPoint μ n := by
  by_cases hn : 0 < n
  · refine measurable_of_Iio fun x ↦ ?_
    by_cases hbot : x = ⊥
    · rw [hbot]
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Iio (⊥ : EReal) = ∅ := by
        ext μ
        simp
      rw [hset]
      exact MeasurableSet.empty
    by_cases htop : x = ⊤
    · rw [htop]
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Iio (⊤ : EReal) =
          ⋃ q : ℚ, (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Iio ((q : ℝ) : EReal) := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
        constructor
        · intro h
          have hne : orderedPoint μ n ≠ ⊤ := ne_of_lt h
          by_cases hb : orderedPoint μ n = ⊥
          · exact ⟨0, by simp [hb]⟩
          · lift orderedPoint μ n to ℝ using ⟨hne, hb⟩ with a
            obtain ⟨q, hq⟩ := exists_rat_gt a
            exact ⟨q, by rw [show ((q : ℝ) : EReal) = (q : ℝ) from rfl]; exact_mod_cast hq⟩
        · rintro ⟨q, hq⟩
          exact lt_of_lt_of_le hq le_top
      rw [hset]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hsetq : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Iio ((q : ℝ) : EReal) =
          ⋃ r : {r : ℚ // 0 < (r : ℝ) ∧ (r : ℝ) < (q : ℝ)},
            {μ : Measure ℝ | (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 (r : ℝ))} := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨r, hr0, hrq, hr⟩ := (orderedPoint_lt_iff_exists_rat hn).1 h
          exact ⟨⟨r, hr0, hrq⟩, hr⟩
        · rintro ⟨⟨r, hr0, hrq⟩, hr⟩
          exact (orderedPoint_lt_iff_exists_rat hn).2 ⟨r, hr0, hrq, hr⟩
      rw [hsetq]
      exact MeasurableSet.iUnion fun r ↦
        measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Ioc)
    · lift x to ℝ using ⟨htop, hbot⟩ with b
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Iio (b : EReal) =
          ⋃ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < b},
            {μ : Measure ℝ | (n.toNat : ℝ≥0∞) ≤ μ (Set.Ioc 0 (q : ℝ))} := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨q, hq0, hqb, hq⟩ := (orderedPoint_lt_iff_exists_rat hn).1 h
          exact ⟨⟨q, hq0, hqb⟩, hq⟩
        · rintro ⟨⟨q, hq0, hqb⟩, hq⟩
          exact (orderedPoint_lt_iff_exists_rat hn).2 ⟨q, hq0, hqb, hq⟩
      rw [hset]
      exact MeasurableSet.iUnion fun q ↦
        measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Ioc)
  · have hn' : n ≤ 0 := le_of_not_gt hn
    refine measurable_of_Ioi fun x ↦ ?_
    by_cases htop : x = ⊤
    · rw [htop]
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by
        ext μ
        simp
      rw [hset]
      exact MeasurableSet.empty
    by_cases hbot : x = ⊥
    · rw [hbot]
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Ioi (⊥ : EReal) =
          ⋃ q : ℚ, (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Ioi ((q : ℝ) : EReal) := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion]
        constructor
        · intro h
          have hne : orderedPoint μ n ≠ ⊥ := ne_of_gt h
          by_cases ht : orderedPoint μ n = ⊤
          · exact ⟨0, by simp [ht]⟩
          · lift orderedPoint μ n to ℝ using ⟨ht, hne⟩ with a
            obtain ⟨q, hq⟩ := exists_rat_lt a
            exact ⟨q, EReal.coe_lt_coe_iff.2 hq⟩
        · rintro ⟨q, hq⟩
          exact lt_of_le_of_lt bot_le hq
      rw [hset]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hsetq : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Ioi ((q : ℝ) : EReal) =
          ⋃ r : {r : ℚ // (r : ℝ) ≤ 0 ∧ (q : ℝ) < (r : ℝ)},
            {μ : Measure ℝ | ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc (r : ℝ) 0)} := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨r, hr0, hqr, hr⟩ := (lt_orderedPoint_iff_exists_rat hn').1 h
          exact ⟨⟨r, hr0, hqr⟩, hr⟩
        · rintro ⟨⟨r, hr0, hqr⟩, hr⟩
          exact (lt_orderedPoint_iff_exists_rat hn').2 ⟨r, hr0, hqr, hr⟩
      rw [hsetq]
      exact MeasurableSet.iUnion fun r ↦
        measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Icc)
    · lift x to ℝ using ⟨htop, hbot⟩ with b
      have hset : (fun μ : Measure ℝ ↦ orderedPoint μ n) ⁻¹' Set.Ioi (b : EReal) =
          ⋃ q : {q : ℚ // (q : ℝ) ≤ 0 ∧ b < (q : ℝ)},
            {μ : Measure ℝ | ((1 - n).toNat : ℝ≥0∞) ≤ μ (Set.Icc (q : ℝ) 0)} := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨q, hq0, hbq, hq⟩ := (lt_orderedPoint_iff_exists_rat hn').1 h
          exact ⟨⟨q, hq0, hbq⟩, hq⟩
        · rintro ⟨⟨q, hq0, hbq⟩, hq⟩
          exact (lt_orderedPoint_iff_exists_rat hn').2 ⟨q, hq0, hbq, hq⟩
      rw [hset]
      exact MeasurableSet.iUnion fun q ↦
        measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Icc)

/-- A simple real point measure is counting measure restricted to its atoms. -/
private lemma eq_count_restrict_atoms_real_of_isSimplePointMeasure {μ : Measure ℝ} (hs : μ.IsSimplePointMeasure) :
    μ = Measure.count.restrict μ.atoms := by
  have hspec := Kallenberg.Internal.PointProcesses.simpleVersion_spec hs.1
  exact (hspec.2.2.2 hs).symm.trans hspec.1

/-- Bounded intervals contain finitely many atoms of a boundedly finite simple point measure. -/
private lemma finite_inter_atoms_real {μ : Measure ℝ} (hbf : μ.IsBoundedlyFinite)
    (hs : μ.IsSimplePointMeasure) (a b : ℝ) : (Set.Icc a b ∩ μ.atoms).Finite := by
  rw [← Set.not_infinite]
  intro hinf
  have htop : μ (Set.Icc a b) = ∞ := by
    rw [eq_count_restrict_atoms_real_of_isSimplePointMeasure hs, Measure.restrict_apply measurableSet_Icc,
      Measure.count_apply_eq_top]
    exact hinf
  exact hbf.measure_lt_top_of_isBounded (Metric.isBounded_Icc a b) |>.ne htop

/-- Infinite mass on the positive half-line gives infinitely many positive atoms. -/
private lemma infinite_Ioi_inter_atoms_real {μ : Measure ℝ} (hs : μ.IsSimplePointMeasure)
    (hpos : μ (Set.Ioi 0) = ∞) : (Set.Ioi 0 ∩ μ.atoms).Infinite := by
  rw [← Measure.count_apply_eq_top]
  rw [← Measure.restrict_apply measurableSet_Ioi, ← eq_count_restrict_atoms_real_of_isSimplePointMeasure hs]
  exact hpos

/-- Infinite mass on the nonpositive half-line gives infinitely many nonpositive atoms. -/
private lemma infinite_Iic_inter_atoms_real {μ : Measure ℝ} (hs : μ.IsSimplePointMeasure)
    (hneg : μ (Set.Iic 0) = ∞) : (Set.Iic 0 ∩ μ.atoms).Infinite := by
  rw [← Measure.count_apply_eq_top]
  rw [← Measure.restrict_apply measurableSet_Iic, ← eq_count_restrict_atoms_real_of_isSimplePointMeasure hs]
  exact hneg

/-- An injective sum of Dirac masses is counting measure on its range. -/
private lemma sum_dirac_eq_count_restrict_range {a : ℤ → ℝ} (ha : Function.Injective a) :
    (Measure.sum fun k ↦ Measure.dirac (a k)) = Measure.count.restrict (Set.range a) := by
  ext B hB
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard a hB, Measure.restrict_apply hB,
    Measure.count_apply (hB.inter (Set.countable_range a).measurableSet)]
  have himage : a '' {k | a k ∈ B} = B ∩ Set.range a := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, ⟨k, rfl⟩⟩
    · rintro ⟨hxB, k, rfl⟩
      exact ⟨k, hxB, rfl⟩
  rw [← himage, ha.encard_image]

/-- Step for Theorems 31.3 (iii) and 31.4 of [kallenberg2021]: the points of a boundedly finite
simple point measure on `ℝ`, with infinite mass on both half-lines, can be enumerated in increasing
order by `ℤ`, with `a 0 ≤ 0 < a 1`. The enumeration tends to `±∞` at `±∞`. -/
theorem exists_strictMono_sum_dirac_of_isSimplePointMeasure {μ : Measure ℝ} (hbf : μ.IsBoundedlyFinite)
    (hs : μ.IsSimplePointMeasure) (hpos : μ (Set.Ioi 0) = ∞) (hneg : μ (Set.Iic 0) = ∞) :
    ∃ a : ℤ → ℝ, StrictMono a ∧ a 0 ≤ 0 ∧ 0 < a 1 ∧
      Tendsto a atTop atTop ∧ Tendsto a atBot atBot ∧
      μ = Measure.sum fun k ↦ Measure.dirac (a k) := by
  classical
  have hfin := finite_inter_atoms_real hbf hs
  have hinfpos := infinite_Ioi_inter_atoms_real hs hpos
  have hinfneg := infinite_Iic_inter_atoms_real hs hneg
  have hunbdAbove : ¬ BddAbove μ.atoms := by
    rintro ⟨M, hM⟩
    apply hinfpos
    apply (hfin 0 M).subset
    intro x hx
    exact ⟨⟨le_of_lt hx.1, hM hx.2⟩, hx.2⟩
  have hunbdBelow : ¬ BddBelow μ.atoms := by
    rintro ⟨M, hM⟩
    apply hinfneg
    apply (hfin M 0).subset
    intro x hx
    exact ⟨⟨hM hx.2, hx.1⟩, hx.2⟩
  have hnonempty : Nonempty μ.atoms := by
    obtain ⟨x, hx⟩ := hinfpos.nonempty
    exact ⟨⟨x, hx.2⟩⟩
  let _ : LocallyFiniteOrder μ.atoms := LocallyFiniteOrder.ofFiniteIcc fun x y ↦ by
    apply Set.Finite.of_finite_image (f := fun z : μ.atoms ↦ (z : ℝ)) ?_
      (fun _ _ _ _ h ↦ Subtype.ext h)
    convert hfin x.1 y.1 using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property⟩
    · rintro ⟨hz, hzA⟩
      exact ⟨⟨z, hzA⟩, hz, rfl⟩
  let _ : SuccOrder μ.atoms := LinearLocallyFiniteOrder.succOrder _
  let _ : PredOrder μ.atoms := LinearLocallyFiniteOrder.predOrder _
  let _ : NoMaxOrder μ.atoms := ⟨fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hunbdAbove x.1
    exact ⟨⟨y, hy⟩, hxy⟩⟩
  let _ : NoMinOrder μ.atoms := ⟨fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hunbdBelow x.1
    exact ⟨⟨y, hy⟩, hyx⟩⟩
  let e : μ.atoms ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  obtain ⟨x, hx0, hxA⟩ : ∃ x : ℝ, x ≤ 0 ∧ x ∈ μ.atoms := by
    obtain ⟨x, hx⟩ := hinfneg.nonempty
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨y, hy0, hyA⟩ : ∃ y : ℝ, 0 < y ∧ y ∈ μ.atoms := by
    obtain ⟨y, hy⟩ := hinfpos.nonempty
    exact ⟨y, hy.1, hy.2⟩
  let T : Set ℝ := Set.Icc x y ∩ μ.atoms ∩ Set.Iic 0
  have hTfin : T.Finite := (hfin x y).subset (by intro z hz; exact hz.1)
  have hTne : T.Nonempty := ⟨x, ⟨⟨le_rfl, le_trans hx0 hy0.le⟩, hxA⟩, hx0⟩
  obtain ⟨z, hzT, hzmax⟩ := hTfin.exists_maximalFor id T hTne
  have hzA : z ∈ μ.atoms := hzT.1.2
  have hz0 : z ≤ 0 := hzT.2
  have hz_greatest : ∀ w ∈ μ.atoms, w ≤ 0 → w ≤ z := by
    intro w hwA hw0
    by_contra hzw
    have hxw : x ≤ w := le_trans hzT.1.1.1 (le_of_not_ge hzw)
    have hwy : w ≤ y := le_trans hw0 hy0.le
    have hwT : w ∈ T := ⟨⟨⟨hxw, hwy⟩, hwA⟩, hw0⟩
    exact hzw (hzmax hwT (le_of_not_ge hzw))
  let m : ℤ := e ⟨z, hzA⟩
  let a : ℤ → ℝ := fun n ↦ (e.symm (n + m) : ℝ)
  have ha : StrictMono a := by
    intro i j hij
    exact e.symm.strictMono (by omega)
  have ha0 : a 0 = z := by
    simp [a, m]
  have hRange : Set.range a = μ.atoms := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩
      exact (e.symm (n + m)).property
    · intro hw
      refine ⟨e ⟨w, hw⟩ - m, ?_⟩
      simp [a]
  have ha1 : 0 < a 1 := by
    have hza : z < a 1 := by
      rw [← ha0]
      exact ha (by omega)
    exact lt_of_not_ge fun ha1neg ↦ (not_lt.2 (hz_greatest (a 1) (by rw [← hRange]; exact ⟨1, rfl⟩) ha1neg)) hza
  have htop : Tendsto a atTop atTop := by
    refine tendsto_atTop_atTop.2 fun B ↦ ?_
    obtain ⟨w, hwA, hBw⟩ := not_bddAbove_iff.1 hunbdAbove B
    rw [← hRange] at hwA
    obtain ⟨j, rfl⟩ := hwA
    exact ⟨j, fun k hjk ↦ le_trans hBw.le (ha.monotone hjk)⟩
  have hbot : Tendsto a atBot atBot := by
    refine tendsto_atBot_atBot.2 fun B ↦ ?_
    obtain ⟨w, hwA, hwB⟩ := not_bddBelow_iff.1 hunbdBelow B
    rw [← hRange] at hwA
    obtain ⟨j, rfl⟩ := hwA
    exact ⟨j, fun k hkj ↦ le_trans (ha.monotone hkj) hwB.le⟩
  refine ⟨a, ha, ha0 ▸ hz0, ha1, htop, hbot, ?_⟩
  rw [eq_count_restrict_atoms_real_of_isSimplePointMeasure hs, sum_dirac_eq_count_restrict_range ha.injective, hRange]

/-- Step for Theorem 31.4 of [kallenberg2021]: translating a strictly increasing Dirac
enumeration by `-a k` shifts both its points and its ordered-point indices. -/
theorem orderedPoint_map_add_neg_sum_dirac {a : ℤ → ℝ} (ha : StrictMono a) (k n : ℤ) :
    orderedPoint ((Measure.sum fun j ↦ Measure.dirac (a j)).map (fun x ↦ -a k + x)) n =
      ((a (n + k) - a k : ℝ) : EReal) := by
  let b : ℤ → ℝ := fun j ↦ a (j + k) - a k
  have hb : StrictMono b := by
    intro i j hij
    have h := ha (show i + k < j + k by omega)
    dsimp only [b]
    linarith
  have hb0 : b 0 ≤ 0 := by simp [b]
  have hb1 : 0 < b 1 := by
    have h := ha (show k < 1 + k by omega)
    dsimp only [b]
    linarith
  have hmap : (Measure.sum fun j ↦ Measure.dirac (a j)).map (fun x ↦ -a k + x) =
      Measure.sum fun j ↦ Measure.dirac (b j) := by
    have hmeas : Measurable (fun x : ℝ ↦ -a k + x) := measurable_const.add measurable_id
    rw [Measure.map_sum hmeas.aemeasurable]
    calc
      (Measure.sum fun j ↦ Measure.map (fun x ↦ -a k + x) (Measure.dirac (a j))) =
          Measure.sum fun j ↦ Measure.dirac (a j - a k) := by
        apply congrArg Measure.sum
        funext j
        rw [Measure.map_dirac]
        congr 1
        ring
      _ = Measure.sum fun j ↦ Measure.dirac (b j) := by
        rw [← Measure.sum_comp_equiv (Equiv.addRight k)
          (fun j : ℤ ↦ Measure.dirac (a j - a k))]
        apply congrArg Measure.sum
        funext j
        congr 1
  rw [hmap, orderedPoint_sum_dirac hb hb0 hb1 n]

/-- If a strictly increasing Dirac enumeration with `a 0 ≤ 0 < a 1` has mass one at zero,
then its zeroth point is zero. -/
theorem eq_zero_of_sum_dirac_singleton_zero_eq_one {a : ℤ → ℝ} (ha : StrictMono a)
    (h0 : a 0 ≤ 0) (h1 : 0 < a 1)
    (hz : (Measure.sum fun k ↦ Measure.dirac (a k)) {0} = 1) : a 0 = 0 := by
  by_contra hne
  have ha0 : a 0 < 0 := lt_of_le_of_ne h0 hne
  have hk0 : ∀ k, a k ≠ 0 := by
    intro k hk
    by_cases hkle : k ≤ 0
    · have hle := ha.monotone hkle
      rw [hk] at hle
      linarith
    · have hle := ha.monotone (show (1 : ℤ) ≤ k by omega)
      rw [hk] at hle
      linarith
  have hset : {k | a k ∈ ({0} : Set ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro k hk
    exact hk0 k hk
  have hmass := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard a (measurableSet_singleton 0)
  rw [hset] at hmass
  simp only [Set.encard_empty, ENat.toENNReal_zero] at hmass
  rw [hmass] at hz
  exact zero_ne_one hz

/-- The adjacent gaps of a strictly increasing `ℤ`-enumeration are pairwise disjoint. -/
theorem pairwise_disjoint_Ioc_succ {a : ℤ → ℝ} (ha : StrictMono a) :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ioc (a n) (a (n + 1))) := by
  intro i j hij
  change Disjoint (Set.Ioc (a i) (a (i + 1))) (Set.Ioc (a j) (a (j + 1)))
  rcases lt_or_gt_of_ne hij with h | h
  · apply Set.Ioc_disjoint_Ioc.2
    calc
      min (a (i + 1)) (a (j + 1)) ≤ a (i + 1) := min_le_left _ _
      _ ≤ a j := ha.monotone (by omega)
      _ ≤ max (a i) (a j) := le_max_right _ _
  · rw [disjoint_comm]
    apply Set.Ioc_disjoint_Ioc.2
    calc
      min (a (j + 1)) (a (i + 1)) ≤ a (j + 1) := min_le_left _ _
      _ ≤ a i := ha.monotone (by omega)
      _ ≤ max (a j) (a i) := le_max_right _ _

/-- The adjacent gaps of a strictly increasing `ℤ`-enumeration tending to `±∞` cover the
real line. -/
theorem iUnion_Ioc_succ_eq_univ {a : ℤ → ℝ} (ha : StrictMono a)
    (htop : Tendsto a atTop atTop) (hbot : Tendsto a atBot atBot) :
    (⋃ n : ℤ, Set.Ioc (a n) (a (n + 1))) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ : ∃ i : ℤ, a i < x := by
    obtain ⟨i, hi⟩ := tendsto_atBot_atBot.1 hbot (x - 1)
    exact ⟨i, by have := hi i le_rfl; linarith⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, x ≤ a j := by
    obtain ⟨j, hj⟩ := tendsto_atTop_atTop.1 htop x
    exact ⟨j, hj j le_rfl⟩
  have hij : i < j := by
    by_contra h
    have hle := ha.monotone (le_of_not_gt h)
    linarith
  let S : Finset ℤ := (Finset.Icc i j).filter fun k ↦ a k < x
  have hSne : S.Nonempty := ⟨i, by simp [S, hij.le, hi]⟩
  let n : ℤ := S.max' hSne
  have hnS : n ∈ S := Finset.max'_mem S hSne
  have hnIcc : n ∈ Finset.Icc i j := (Finset.mem_filter.1 hnS).1
  have hnlt : a n < x := (Finset.mem_filter.1 hnS).2
  refine ⟨n, hnlt, ?_⟩
  have hnj : n < j := by
    by_contra h
    have hn_eq : n = j := le_antisymm (Finset.mem_Icc.1 hnIcc).2 (le_of_not_gt h)
    rw [hn_eq] at hnlt
    exact (not_lt.2 hj) hnlt
  by_contra hnot
  have hnext : a (n + 1) < x := lt_of_not_ge hnot
  have hmem : n + 1 ∈ S := by
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hnext⟩
    · exact le_trans (Finset.mem_Icc.1 hnIcc).1 (by omega)
    · omega
  have hle := Finset.le_max' S (n + 1) hmem
  change n + 1 ≤ n at hle
  omega

end Kallenberg.Internal.PalmMeasures
