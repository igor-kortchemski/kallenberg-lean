/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Kallenberg.Internal.Measure.Topology
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-! # Auxiliary results: Universal measurability and length tests

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- [kallenberg2021], Lemma 29.9: the Borel proxy for the excursion length at `a`, equal to the
supremum of the test times `denseSeq ℝ≥0 n` at which the path is not at `a`, a failed test
contributing `0`. On `excursionPaths a` it equals `CadlagPath.excursionLength`; see
`lifetime_eq_excursionLength`. -/
noncomputable def lifetime {S : Type*} [TopologicalSpace S] (a : S) (x : CadlagPath S) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ (_ : x.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a),
    (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞)

/-- The Borel proxy lifetime `lifetime a` is measurable on the path space. -/
theorem measurable_lifetime {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (a : S) :
    Measurable fun x : CadlagPath S ↦ lifetime a x := by
  classical
  unfold lifetime
  refine Measurable.iSup fun n ↦ ?_
  have hq : Measurable fun x : CadlagPath S ↦ x.1 (TopologicalSpace.denseSeq ℝ≥0 n) :=
    (measurable_pi_apply (TopologicalSpace.denseSeq ℝ≥0 n)).comp measurable_subtype_coe
  have hset : MeasurableSet {x : CadlagPath S | x.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a} :=
    (measurableSet_singleton a).compl.preimage hq
  have hfun : (fun x : CadlagPath S ↦ ⨆ (_ : x.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a),
      ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞)) =
      fun x : CadlagPath S ↦ if x.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a
        then ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞) else 0 := by
    funext x
    by_cases hx : x.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a <;> simp [hx]
  rw [hfun]
  exact Measurable.ite hset measurable_const measurable_const

/-- If there is no visit to `a` at a positive time followed by a departure from `a`, every test
time at which the path differs from `a` is at most the excursion length. -/
private lemma lifetime_le_excursionLength_of_no_early_visit {S : Type*} [TopologicalSpace S]
    {a : S} {u : CadlagPath S}
    (hno : ∀ s t : ℝ≥0, 0 < s → s < t → u.1 s = a → u.1 t = a) :
    lifetime a u ≤ u.excursionLength a := by
  refine iSup_le fun n ↦ iSup_le fun hne ↦ ?_
  by_contra hle
  have hLq : u.excursionLength a < (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) := lt_of_not_ge hle
  unfold CadlagPath.excursionLength gapEnd at hLq
  obtain ⟨b, hb, hbq⟩ := sInf_lt_iff.mp hLq
  obtain ⟨s, ⟨hs0, hus⟩, rfl⟩ := hb
  have hsq : s < TopologicalSpace.denseSeq ℝ≥0 n := ENNReal.coe_lt_coe.mp hbq
  exact hne (hno s (TopologicalSpace.denseSeq ℝ≥0 n) hs0 hsq hus)

/-- The excursion length is at most the proxy lifetime: every test time strictly below the length
misses the path's visits to `a`. -/
private lemma excursionLength_le_lifetime {S : Type*} [TopologicalSpace S]
    {a : S} {u : CadlagPath S} :
    u.excursionLength a ≤ lifetime a u := by
  let L := u.excursionLength a
  by_cases hL0 : L = 0
  · simp [L, hL0]
  · refine le_of_forall_lt fun c hcL ↦ ?_
    have hctop : c ≠ ⊤ := ne_top_of_lt hcL
    let r : ℝ≥0 := c.toNNReal
    have hrco : (r : ℝ≥0∞) = c := ENNReal.coe_toNNReal hctop
    have hrL : (r : ℝ≥0∞) < L := by rwa [hrco]
    let b : ℝ≥0 := if L = ⊤ then r + 1 else L.toNNReal
    have hrb : r < b := by
      by_cases hLtop : L = ⊤
      · simp [b, hLtop]
      · have hLco : (L.toNNReal : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
        have hco : (r : ℝ≥0∞) < (L.toNNReal : ℝ≥0∞) := by rwa [hLco]
        simpa [b, hLtop] using ENNReal.coe_lt_coe.mp hco
    obtain ⟨q, hqrange, hrq, hqb⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between hrb
    obtain ⟨n, hn⟩ := hqrange
    have hqL : (q : ℝ≥0∞) < L := by
      by_cases hLtop : L = ⊤
      · simp [hLtop]
      · have hLco : (L.toNNReal : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
        have hqle : q < L.toNNReal := by
          simpa [b, hLtop] using hqb
        exact hLco ▸ ENNReal.coe_lt_coe.mpr hqle
    have hqne : u.1 q ≠ a := by
      intro huq
      have hqpos : 0 < q := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ r) hrq
      have hle : L ≤ (q : ℝ≥0∞) := by
        dsimp [L, CadlagPath.excursionLength, gapEnd]
        exact sInf_le ⟨q, ⟨hqpos, huq⟩, rfl⟩
      exact (not_lt_of_ge hle) hqL
    have hq_le : (q : ℝ≥0∞) ≤ lifetime a u := by
      dsimp [lifetime]
      calc (q : ℝ≥0∞)
          = (⨆ (_ : u.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a),
              ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞)) := by
                rw [hn]; simp [hqne]
        _ ≤ ⨆ n : ℕ, ⨆ (_ : u.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a),
              ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞) :=
                le_iSup (fun n : ℕ => ⨆ (_ : u.1 (TopologicalSpace.denseSeq ℝ≥0 n) ≠ a),
                  ((TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞)) n
    rw [← hrco]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrq) hq_le

/-- Used for [kallenberg2021], Lemma 29.9: on the excursion space `excursionPaths a`, the proxy
lifetime `lifetime a u` equals the excursion length `u.excursionLength a`, including infinite
lengths. -/
theorem lifetime_eq_excursionLength {S : Type*} [TopologicalSpace S] {a : S} {u : CadlagPath S}
    (hu : u ∈ excursionPaths a) : lifetime a u = u.excursionLength a := by
  refine le_antisymm ?_ excursionLength_le_lifetime
  refine iSup_le fun n ↦ iSup_le fun hne ↦ ?_
  by_contra hle
  have hlt : u.excursionLength a < (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) := lt_of_not_ge hle
  have huq : u.1 (TopologicalSpace.denseSeq ℝ≥0 n) = a := hu.2 _ hlt.le
  exact hne huq

/-- If there is no visit to `a` at a positive time followed by a departure from `a`, the proxy
lifetime equals the excursion length. -/
private lemma lifetime_eq_excursionLength_of_no_early_visit {S : Type*} [TopologicalSpace S]
    {a : S} {u : CadlagPath S}
    (hno : ∀ s t : ℝ≥0, 0 < s → s < t → u.1 s = a → u.1 t = a) :
    lifetime a u = u.excursionLength a :=
  le_antisymm (lifetime_le_excursionLength_of_no_early_visit hno) excursionLength_le_lifetime

/-- A positive visit to `a` strictly below a given bound exists whenever the excursion length is
strictly below that bound. -/
private lemma exists_visit_lt_of_excursionLength_lt {S : Type*} [TopologicalSpace S]
    {a : S} {u : CadlagPath S} {r : ℝ≥0∞}
    (h : u.excursionLength a < r) :
    ∃ s : ℝ≥0, 0 < s ∧ u.1 s = a ∧ (s : ℝ≥0∞) < r := by
  unfold CadlagPath.excursionLength gapEnd at h
  obtain ⟨b, hb, hbr⟩ := sInf_lt_iff.mp h
  obtain ⟨s, ⟨hs0, hus⟩, rfl⟩ := hb
  exact ⟨s, hs0, hus, hbr⟩

/-- Used for [kallenberg2021], Lemma 29.9: a path is an excursion longer than `h` iff its proxy
lifetime exceeds `h` and there is no pair `0 < s < t` with `u s = a` and `u t ≠ a`. -/
theorem mem_longExcursions_iff {S : Type*} [TopologicalSpace S] [T1Space S] {a : S} {h : ℝ≥0}
    {u : CadlagPath S} :
    u ∈ longExcursions a h ↔ (h : ℝ≥0∞) < lifetime a u ∧
      ∀ s t : ℝ≥0, 0 < s → s < t → u.1 s = a → u.1 t = a := by
  constructor
  · rintro ⟨hu, hhL⟩
    refine ⟨?_, ?_⟩
    · rw [lifetime_eq_excursionLength (a := a) hu]
      exact hhL
    · intro s t hs0 hst hus
      have hLs : u.excursionLength a ≤ (s : ℝ≥0∞) := by
        dsimp [CadlagPath.excursionLength, gapEnd]
        exact sInf_le ⟨s, ⟨hs0, hus⟩, rfl⟩
      have hLt : u.excursionLength a ≤ (t : ℝ≥0∞) := hLs.trans (ENNReal.coe_le_coe.mpr hst.le)
      exact hu.2 t hLt
  · rintro ⟨hlt, hno⟩
    have hlen : lifetime a u = u.excursionLength a :=
      lifetime_eq_excursionLength_of_no_early_visit hno
    have hhL : (h : ℝ≥0∞) < u.excursionLength a := by rwa [hlen] at hlt
    have hLpos : 0 < u.excursionLength a := lt_of_le_of_lt bot_le hhL
    refine ⟨⟨hLpos, ?_⟩, hhL⟩
    intro t ht
    let L := u.excursionLength a
    by_cases hLtop : L = ⊤
    · simp [L, hLtop] at ht
    · have hLco : (L.toNNReal : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
      have ht_ge : L.toNNReal ≤ t := by
        have h1 : (L.toNNReal : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by rwa [hLco]
        exact ENNReal.coe_le_coe.mp h1
      rcases lt_or_eq_of_le ht_ge with hlt_t | heq_t
      · have hLt : L < (t : ℝ≥0∞) := by
          rw [← hLco]
          exact ENNReal.coe_lt_coe.mpr hlt_t
        obtain ⟨s, hs0, hus, hst⟩ := exists_visit_lt_of_excursionLength_lt (a := a) (u := u) hLt
        exact hno s t hs0 (ENNReal.coe_lt_coe.mp hst) hus
      · by_contra hne
        have ht_eq : t = L.toNNReal := heq_t.symm
        have hLt_upper : ∀ n : ℕ,
            L < (((t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
          rw [← hLco, heq_t]
          exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t (by positivity))
        have hex (n : ℕ) : ∃ s : ℝ≥0, 0 < s ∧ u.1 s = a ∧
            (s : ℝ≥0∞) < (((t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ≥0∞) :=
          exists_visit_lt_of_excursionLength_lt (a := a) (u := u) (hLt_upper n)
        choose q hq_pos hq_visit hq_lt using hex
        have hq_ge (n : ℕ) : t ≤ q n := by
          have hLle : L ≤ (q n : ℝ≥0∞) := by
            have hmem : ((q n : ℝ≥0) : ℝ≥0∞) ∈ (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) ''
                {s : ℝ≥0 | 0 < s ∧ s ∈ u.timesAt a} := ⟨q n, ⟨hq_pos n, hq_visit n⟩, rfl⟩
            dsimp [L, CadlagPath.excursionLength, gapEnd]
            exact sInf_le hmem
          have h1 : (L.toNNReal : ℝ≥0∞) ≤ (q n : ℝ≥0∞) := by rwa [hLco]
          exact ENNReal.coe_le_coe.mp (by simpa [heq_t] using h1)
        have hq_gt (n : ℕ) : t < q n := by
          refine lt_of_le_of_ne (hq_ge n) ?_
          intro hEq
          apply hne
          rw [hEq]
          exact hq_visit n
        have hq_upper (n : ℕ) : q n < t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1) :=
          ENNReal.coe_lt_coe.mp (hq_lt n)
        have hlim : Tendsto (fun n : ℕ ↦ t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
          have h := (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
          rwa [add_zero] at h
        have hq_tendsto : Tendsto q atTop (𝓝[>] t) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hq_gt⟩
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
            (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_upper n).le)
        have hcomp : Tendsto (fun n ↦ u.1 (q n)) atTop (𝓝 (u.1 t)) :=
          (show Tendsto u.1 (𝓝[Set.Ioi t] t) (𝓝 (u.1 t)) from u.2.isRightContinuous t).comp hq_tendsto
        have hconst : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 (u.1 t)) := by
          simpa [hq_visit] using hcomp
        exact hne (tendsto_const_nhds_iff.mp hconst).symm

/-- The set of paths with a pair `0 < s < t` at which the path is at `a` at `s` and different
from `a` at `t` is null-measurable for every finite measure. -/
private lemma nullMeasurableSet_bad_early_visit
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (a : S) (μ : Measure (CadlagPath S)) [IsFiniteMeasure μ] :
    NullMeasurableSet {u : CadlagPath S | ∃ s t : ℝ≥0,
      0 < s ∧ s < t ∧ u.1 s = a ∧ u.1 t ≠ a} μ := by
  classical
  let A : Set (CadlagPath S × (ℝ≥0 × ℝ≥0)) :=
    {p | 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.1.1 p.2.1 = a ∧ p.1.1 p.2.2 ≠ a}
  have heval : Measurable fun p : CadlagPath S × ℝ≥0 ↦ (p.1 : ℝ≥0 → S) p.2 :=
    (Kallenberg.isMeasurablePathSpace_continuous_and_isCadlag (S := S)).2.measurable_eval
  have hq1 : Measurable fun p : CadlagPath S × (ℝ≥0 × ℝ≥0) ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hq2 : Measurable fun p : CadlagPath S × (ℝ≥0 × ℝ≥0) ↦ p.2.2 :=
    measurable_snd.comp measurable_snd
  have heval1 : Measurable fun p : CadlagPath S × (ℝ≥0 × ℝ≥0) ↦ p.1.1 p.2.1 :=
    heval.comp (measurable_fst.prodMk hq1)
  have heval2 : Measurable fun p : CadlagPath S × (ℝ≥0 × ℝ≥0) ↦ p.1.1 p.2.2 :=
    heval.comp (measurable_fst.prodMk hq2)
  have h1 : MeasurableSet {p : CadlagPath S × (ℝ≥0 × ℝ≥0) | 0 < p.2.1} :=
    measurableSet_lt measurable_const hq1
  have h2 : MeasurableSet {p : CadlagPath S × (ℝ≥0 × ℝ≥0) | p.2.1 < p.2.2} :=
    measurableSet_lt hq1 hq2
  have h3 : MeasurableSet {p : CadlagPath S × (ℝ≥0 × ℝ≥0) | p.1.1 p.2.1 = a} :=
    (measurableSet_singleton a).preimage heval1
  have h4 : MeasurableSet {p : CadlagPath S × (ℝ≥0 × ℝ≥0) | p.1.1 p.2.2 ≠ a} :=
    ((measurableSet_singleton a).preimage heval2).compl
  have hA : MeasurableSet A := by
    dsimp [A]
    exact h1.inter (h2.inter (h3.inter h4))
  have himg : Prod.fst '' A = {u : CadlagPath S | ∃ s t : ℝ≥0,
      0 < s ∧ s < t ∧ u.1 s = a ∧ u.1 t ≠ a} := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.1, p.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · rintro ⟨s, t, hs0, hst, hus, hut⟩
      exact ⟨(u, (s, t)), ⟨hs0, hst, hus, hut⟩, rfl⟩
  rw [← himg]
  exact nullMeasurableSet_fst_image_of_standardBorelSpace hA μ

/-- `longExcursions a h` is null-measurable for every finite measure on the path space. -/
private lemma nullMeasurableSet_longExcursions_of_isFiniteMeasure
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} (h : ℝ≥0) (μ : Measure (CadlagPath S)) [IsFiniteMeasure μ] :
    NullMeasurableSet (longExcursions a h) μ := by
  have hlong : longExcursions a h = {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u ∧
      ∀ s t : ℝ≥0, 0 < s → s < t → u.1 s = a → u.1 t = a} := by
    ext u
    exact mem_longExcursions_iff (a := a) (h := h) (u := u)
  have hset : {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u ∧
      ∀ s t : ℝ≥0, 0 < s → s < t → u.1 s = a → u.1 t = a} =
      {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} ∩
        {u : CadlagPath S | ∃ s t : ℝ≥0, 0 < s ∧ s < t ∧ u.1 s = a ∧ u.1 t ≠ a}ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists, not_and]
    constructor
    · rintro ⟨hlt, hno⟩
      exact ⟨hlt, fun s t hs0 hst hus hut ↦ hut (hno s t hs0 hst hus)⟩
    · rintro ⟨hlt, hno⟩
      exact ⟨hlt, fun s t hs0 hst hus ↦ by_contra fun hut => hno s t hs0 hst hus hut⟩
  rw [hlong, hset]
  have hE : MeasurableSet {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} :=
    measurableSet_lt measurable_const (measurable_lifetime a)
  exact hE.nullMeasurableSet.inter (nullMeasurableSet_bad_early_visit a μ).compl

/-- [kallenberg2021], Lemma 29.9: the set `D_h` of excursion paths longer than `h` is measurable
for the completion of every s-finite measure on the path space. -/
theorem nullMeasurableSet_longExcursions {S : Type*} [TopologicalSpace S] {a : S}
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (h : ℝ≥0) (ν : Measure (CadlagPath S)) [SFinite ν] :
    NullMeasurableSet (longExcursions a h) ν := by
  obtain ⟨μ, hμfin, hνμ, _⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  have : IsFiniteMeasure μ := hμfin
  exact (nullMeasurableSet_longExcursions_of_isFiniteMeasure h μ).mono_ac hνμ

end Kallenberg.Internal.LocalTime
