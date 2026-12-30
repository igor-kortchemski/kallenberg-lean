/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.RegenerativeEntryTimes
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Monotone
import all Kallenberg.Internal.LocalTime.GapIntervals
import all Kallenberg.Internal.LocalTime.GapPaths

/-! # Auxiliary results: Counting measures and entry codes

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

namespace MarkMeasure

/-- A countable sum of Dirac masses evaluated at an arbitrary set is the cardinality of the
indices whose image lies in the set. Repeated marks are counted with multiplicity. -/
theorem sum_dirac_all {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {ι : Type*} [Countable ι] (s : ι → S) (A : Set S) :
    (Measure.sum fun i ↦ Measure.dirac (s i)) A = ({i | s i ∈ A} : Set ι).encard := by
  rw [Measure.sum_apply_of_countable (fun i ↦ Measure.dirac (s i)) A]
  have h : ∀ i, (Measure.dirac (s i)) A =
      ({i | s i ∈ A} : Set ι).indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
    intro i
    rw [Measure.dirac_apply]
    by_cases hi : s i ∈ A <;> simp [hi]
  simp_rw [h]
  rw [← tsum_subtype]
  exact ENNReal.tsum_set_one _

/-- The mass of a rectangle under the excursion point measure is the cardinality of the gaps of
whose starts the level lies in the level set and the excursion lies in the mark set. -/
theorem excursionPointMeasure_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSingletonClass (CadlagPath S)] (a : S) (x : CadlagPath S) (L : ℝ≥0 → ℝ)
    (B : Set ℝ≥0) (A : Set (CadlagPath S)) :
    (x.excursionPointMeasure a L) (B ×ˢ A) =
      ({s ∈ gapStarts (x.timesAt a) | (L s).toNNReal ∈ B ∧ x.excursionFrom a s ∈ A} :
        Set ℝ≥0).encard := by
  classical
  have : Countable (gapStarts (x.timesAt a)) := (countable_gapStarts (x.timesAt a)).to_subtype
  have h := sum_dirac_all (S := ℝ≥0 × CadlagPath S)
    (fun s : gapStarts (x.timesAt a) ↦ ((L s.1).toNNReal, x.excursionFrom a s.1)) (B ×ˢ A)
  have h' : (x.excursionPointMeasure a L) (B ×ˢ A) =
      ({s : gapStarts (x.timesAt a) |
        (L s.1).toNNReal ∈ B ∧ x.excursionFrom a s.1 ∈ A} :
          Set (gapStarts (x.timesAt a))).encard := by
    simpa [CadlagPath.excursionPointMeasure, Set.mem_prod] using h
  rw [h']
  have heq : ({s : gapStarts (x.timesAt a) |
      (L s.1).toNNReal ∈ B ∧ x.excursionFrom a s.1 ∈ A} :
        Set (gapStarts (x.timesAt a))).encard =
      ({s ∈ gapStarts (x.timesAt a) | (L s).toNNReal ∈ B ∧ x.excursionFrom a s ∈ A} :
        Set ℝ≥0).encard := by
    refine Set.encard_congr ?_
    exact { toFun := fun s ↦ ⟨s.1.1, s.1.2, s.2⟩
            invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
  exact congrArg ENat.toENNReal heq

end MarkMeasure

section CheckPaths

variable {S : Type*} [TopologicalSpace S] {a : S}
variable [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], before Proposition 29.12: `A ↦ η_t A` is a measure on `D₀`, for every
`t ∈ [0, ∞]`. The equality is for all sets `A`, not only for the measurable ones. -/
theorem exists_measure_eq_excursionCount (x : CadlagPath S) (t : ℝ≥0∞) :
    ∃ η : Measure (CadlagPath S), η (excursionPaths a)ᶜ = 0 ∧
      ∀ A, η A = x.excursionCount a t A := by
  classical
  have : StandardBorelSpace (CadlagPath S) :=
    (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : Countable (gapStarts (x.timesAt a)) := (countable_gapStarts (x.timesAt a)).to_subtype
  let I : Type _ := {s : gapStarts (x.timesAt a) // gapEnd (x.timesAt a) s.1 ≤ t}
  have : Countable I := inferInstance
  let η : Measure (CadlagPath S) :=
    Measure.sum fun s : I ↦ Measure.dirac (x.excursionFrom a s.1.1)
  refine ⟨η, ?_, ?_⟩
  · have h := MarkMeasure.sum_dirac_all (fun s : I ↦ x.excursionFrom a s.1.1) (excursionPaths a)ᶜ
    rw [show η = Measure.sum (fun s : I ↦ Measure.dirac (x.excursionFrom a s.1.1)) from rfl, h]
    have hempty : ({s : I | x.excursionFrom a s.1.1 ∈ (excursionPaths a)ᶜ} : Set I) = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact (excursionFrom_mem_excursionPaths s.1.2).1
    rw [hempty, Set.encard_empty]
    simp
  · intro A
    have h := MarkMeasure.sum_dirac_all (fun s : I ↦ x.excursionFrom a s.1.1) A
    rw [h]
    unfold CadlagPath.excursionCount
    have heq : ({s : I | x.excursionFrom a s.1.1 ∈ A} : Set I).encard =
        ({s ∈ gapStarts (x.timesAt a) |
          gapEnd (x.timesAt a) s ≤ t ∧ x.excursionFrom a s ∈ A} : Set ℝ≥0).encard := by
      refine Set.encard_congr ?_
      exact { toFun := fun s ↦ ⟨s.1.1.1, s.1.1.2, s.1.2, s.2⟩
              invFun := fun s ↦ ⟨⟨⟨s.1, s.2.1⟩, s.2.2.1⟩, s.2.2.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
    exact congrArg ENat.toENNReal heq

end CheckPaths

namespace MarkMeasure

/-! ### Entry codes for gaps -/

/-- A strictly positive dense sequence of query times in `[0, ∞)`. It is the fixed dense
sequence of `ℝ≥0`, with `0` replaced by `1`. -/
noncomputable def query : ℕ → ℝ≥0 :=
  fun n ↦ if TopologicalSpace.denseSeq ℝ≥0 n = 0 then 1 else TopologicalSpace.denseSeq ℝ≥0 n

/-- The entries of the query sequence are strictly positive. -/
theorem query_pos (n : ℕ) : 0 < query n := by
  unfold query
  split_ifs with h
  · exact zero_lt_one
  · exact pos_iff_ne_zero.mpr h

/-- The positive query sequence is dense in `[0, ∞)`. -/
theorem denseRange_query : DenseRange query := by
  rw [Metric.denseRange_iff]
  intro x r hr
  let U : Set ℝ≥0 := Metric.ball x r ∩ Set.Ioi (0 : ℝ≥0)
  have hUopen : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioi
  let ε : ℝ≥0 := Real.toNNReal (r / 2)
  have hεpos : 0 < ε := Real.toNNReal_pos.mpr (half_pos hr)
  have hε_lt : (ε : ℝ) < r := by
    rw [Real.coe_toNNReal _ (half_pos hr).le]
    linarith
  let δ : ℝ≥0 := min ε 1
  have hδpos : 0 < δ := lt_min hεpos zero_lt_one
  have hδ_lt : (δ : ℝ) < r :=
    lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_left _ _)) hε_lt
  let y : ℝ≥0 := x + δ
  have hy_pos : 0 < y := by positivity
  have hdist : dist x y < r := by
    rw [NNReal.dist_eq]
    have hxy : (x : ℝ) - (y : ℝ) = -(δ : ℝ) := by
      dsimp [y]
      ring
    rw [hxy, abs_neg, abs_of_nonneg (NNReal.coe_nonneg δ)]
    exact hδ_lt
  have hy_ball : y ∈ Metric.ball x r := by rw [Metric.mem_ball]; rwa [dist_comm]
  have hy_mem : y ∈ U := ⟨hy_ball, hy_pos⟩
  have hUne : U.Nonempty := ⟨y, hy_mem⟩
  have hdense : DenseRange (TopologicalSpace.denseSeq ℝ≥0) :=
    TopologicalSpace.denseRange_denseSeq ℝ≥0
  obtain ⟨m, hmU⟩ := hdense.exists_mem_open hUopen hUne
  have hm_pos : 0 < TopologicalSpace.denseSeq ℝ≥0 m := hmU.2
  have hm_ne : TopologicalSpace.denseSeq ℝ≥0 m ≠ 0 := ne_of_gt hm_pos
  refine ⟨m, ?_⟩
  rw [query]
  split_ifs with h
  · exact absurd h hm_ne
  · simpa [dist_comm] using hmU.1

/-- The `k`-th earlier query: the query `0` at `k = 0`, and `query m` at `k = m + 1`. -/
noncomputable def earlierQuery (k : ℕ) : ℝ≥0 :=
  match k with
  | 0 => 0
  | m + 1 => query m

/-- The contribution of the `k`-th earlier query to the supremum defining `start e i`. -/
noncomputable def earlierContribution (e : ℝ≥0 → WithTop ℝ≥0) (i k : ℕ) : ℝ≥0 :=
  if earlierQuery k < query i ∧ e (earlierQuery k) < (query i : WithTop ℝ≥0) then
    (e (earlierQuery k)).untopD 0
  else 0

/-- The left endpoint of the gap containing the `i`-th query, reconstructed from the entry vector
`e` as the supremum of the entries strictly before the query and strictly below it. -/
noncomputable def start (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) : ℝ≥0 :=
  ⨆ k : ℕ, earlierContribution e i k

/-- The right endpoint of the gap containing the `i`-th query, read from the entry vector `e`;
the value `⊤` is kept as `∞`. -/
noncomputable def finish (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  e (query i)

/-- The basic test for the `i`-th query: there is at least one earlier entry before it, the
reconstructed left endpoint is strictly below the query, and the next entry is strictly above it. -/
def entryCodeBasic (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) : Prop :=
  e 0 < (query i : WithTop ℝ≥0) ∧ start e i < query i ∧
    (query i : WithTop ℝ≥0) < e (query i)

/-- The `i`-th query is the least passing index with its reconstructed left endpoint. -/
def valid (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) : Prop :=
  entryCodeBasic e i ∧ ∀ j < i, entryCodeBasic e j → start e j ≠ start e i

/-- The number of valid long gaps of the entry vector `e` completed by `t`: its value is the
cardinality of the valid indices whose gap has length greater than `h` and right endpoint at most
`t`. -/
noncomputable def longCount (e : ℝ≥0 → WithTop ℝ≥0) (h : ℝ≥0) (t : ℝ≥0∞) : ℕ∞ :=
  ({i : ℕ | valid e i ∧ ((start e i + h : ℝ≥0) : ℝ≥0∞) < finish e i ∧
    finish e i ≤ t} : Set ℕ).encard

/-- Every contribution to `start e i` is at most the `i`-th query. -/
private lemma earlierContribution_le_query (e : ℝ≥0 → WithTop ℝ≥0) (i k : ℕ) :
    earlierContribution e i k ≤ query i := by
  unfold earlierContribution
  split_ifs with h
  · have hlt : e (earlierQuery k) < (query i : WithTop ℝ≥0) := h.2
    have hne : e (earlierQuery k) ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hr_lt : r < query i := by
      rw [← hr] at hlt
      exact WithTop.coe_lt_coe.mp hlt
    have huntop : (e (earlierQuery k)).untopD 0 = r := by
      rw [← hr]
      exact WithTop.untopD_coe 0 r
    rw [huntop]
    exact le_of_lt hr_lt
  · exact bot_le

private lemma bddAbove_earlierContribution (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) :
    BddAbove (Set.range fun k : ℕ ↦ earlierContribution e i k) :=
  ⟨query i, by rintro _ ⟨k, rfl⟩; exact earlierContribution_le_query e i k⟩

private lemma start_le_query (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) :
    start e i ≤ query i := by
  unfold start
  exact ciSup_le fun k ↦ earlierContribution_le_query e i k

/-- The set of finite entry values before the `i`-th query and strictly below it. -/
private def earlierEntries (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) : Set ℝ≥0 :=
  {r : ℝ≥0 | ∃ k : ℕ, earlierQuery k < query i ∧
    e (earlierQuery k) = (r : WithTop ℝ≥0) ∧ r < query i}

private lemma start_eq_sSup_earlierEntries (e : ℝ≥0 → WithTop ℝ≥0) (i : ℕ) :
    start e i = sSup (earlierEntries e i) := by
  apply le_antisymm
  · unfold start
    refine ciSup_le fun k ↦ ?_
    unfold earlierContribution
    split_ifs with h
    · have hlt : e (earlierQuery k) < (query i : WithTop ℝ≥0) := h.2
      have hne : e (earlierQuery k) ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hr_lt : r < query i := by
        rw [← hr] at hlt
        exact WithTop.coe_lt_coe.mp hlt
      have huntop : (e (earlierQuery k)).untopD 0 = r := by
        rw [← hr]
        exact WithTop.untopD_coe 0 r
      rw [huntop]
      exact le_csSup ⟨query i, by rintro _ ⟨k', -, -, hk_lt⟩; exact le_of_lt hk_lt⟩
        ⟨k, h.1, hr.symm, hr_lt⟩
    · exact bot_le
  · by_cases hne : (earlierEntries e i).Nonempty
    · refine csSup_le hne ?_
      rintro b ⟨k, hqk, hrk, hr_lt⟩
      have hlt : e (earlierQuery k) < (query i : WithTop ℝ≥0) := by
        rw [hrk]
        exact WithTop.coe_lt_coe.mpr hr_lt
      have hval : earlierContribution e i k = b := by
        unfold earlierContribution
        rw [ite_eq_left ⟨hqk, hlt⟩, hrk]
        exact WithTop.untopD_coe 0 b
      rw [← hval]
      exact le_ciSup (bddAbove_earlierContribution e i) k
    · have hzero : ∀ k : ℕ, earlierContribution e i k = 0 := by
        intro k
        unfold earlierContribution
        by_cases h : earlierQuery k < query i ∧ e (earlierQuery k) < (query i : WithTop ℝ≥0)
        · rw [ite_eq_left h]
          have hne_top : e (earlierQuery k) ≠ ⊤ := ne_top_of_lt h.2
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_top
          have hr_lt : r < query i := by
            rw [← hr] at h
            exact WithTop.coe_lt_coe.mp h.2
          have huntop : (e (earlierQuery k)).untopD 0 = r := by
            rw [← hr]
            exact WithTop.untopD_coe 0 r
          rw [huntop]
          exfalso
          apply hne
          refine ⟨r, k, h.1, ?_, hr_lt⟩
          exact hr.symm
        · exact ite_eq_right h
      have hempty : earlierEntries e i = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hstart0 : start e i = 0 := by
        unfold start
        simp [hzero]
      rw [hstart0, hempty]
      simp

/-! ### Measurability of the entry code -/

private lemma measurable_earlierContribution (i k : ℕ) :
    Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ earlierContribution e i k := by
  unfold earlierContribution
  have heval : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ e (earlierQuery k) :=
    measurable_pi_apply (earlierQuery k)
  have hcond : MeasurableSet {e : ℝ≥0 → WithTop ℝ≥0 |
      earlierQuery k < query i ∧ e (earlierQuery k) < (query i : WithTop ℝ≥0)} := by
    by_cases hq : earlierQuery k < query i
    · have hset : {e : ℝ≥0 → WithTop ℝ≥0 |
          earlierQuery k < query i ∧ e (earlierQuery k) < (query i : WithTop ℝ≥0)} =
          {e : ℝ≥0 → WithTop ℝ≥0 | e (earlierQuery k) < (query i : WithTop ℝ≥0)} := by
        ext e
        simp [hq]
      rw [hset]
      exact measurableSet_lt heval measurable_const
    · have hset : {e : ℝ≥0 → WithTop ℝ≥0 |
          earlierQuery k < query i ∧ e (earlierQuery k) < (query i : WithTop ℝ≥0)} = ∅ := by
        ext e
        simp [hq]
      rw [hset]
      exact MeasurableSet.empty
  exact Measurable.ite hcond (heval.untopD 0) measurable_const

/-- The reconstructed left endpoint `start e i` is a measurable function of the entry vector. -/
theorem measurable_start (i : ℕ) :
    Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ start e i :=
  Measurable.iSup fun k ↦ measurable_earlierContribution i k

/-- The right endpoint `finish e i` is a measurable function of the entry vector. -/
theorem measurable_finish (i : ℕ) :
    Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ finish e i := by
  change Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ e (query i)
  exact measurable_pi_apply (query i)

private lemma measurableSet_basic (i : ℕ) :
    MeasurableSet {e : ℝ≥0 → WithTop ℝ≥0 | entryCodeBasic e i} := by
  rw [measurableSet_setOfPred]
  unfold entryCodeBasic
  have h1 : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ e 0 < (query i : WithTop ℝ≥0) :=
    (measurableSet_lt (measurable_pi_apply 0) measurable_const).mem
  have h2 : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ start e i < query i :=
    (measurableSet_lt (measurable_start i) measurable_const).mem
  have h3 : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
      (query i : WithTop ℝ≥0) < e (query i) :=
    (measurableSet_lt measurable_const (measurable_pi_apply (query i))).mem
  exact h1.and (h2.and h3)

/-- Validity of the `i`-th entry code is a Borel property of the entry vector. -/
theorem measurableSet_valid (i : ℕ) :
    MeasurableSet {e : ℝ≥0 → WithTop ℝ≥0 | valid e i} := by
  rw [measurableSet_setOfPred]
  unfold valid
  have hbasic_i : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ entryCodeBasic e i :=
    (measurableSet_basic i).mem
  have hleast : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
      ∀ j < i, entryCodeBasic e j → start e j ≠ start e i := by
    have h : ∀ j : ℕ, Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
        (j < i → (entryCodeBasic e j → start e j ≠ start e i)) := by
      intro j
      by_cases hj : j < i
      · have hb : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ entryCodeBasic e j :=
          (measurableSet_basic j).mem
        have heq : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ start e j = start e i :=
          (measurableSet_eq_fun (measurable_start j) (measurable_start i)).mem
        simpa [hj] using hb.imp heq.not
      · simp [hj]
    exact Measurable.forall h
  exact hbasic_i.and hleast

/-- The completed long-gap count `longCount e h t` is a measurable function of the entry vector
`e`. -/
theorem measurable_longCount (h : ℝ≥0) (t : ℝ≥0∞) :
    Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ longCount e h t := by
  unfold longCount
  refine measurable_encard.comp ?_
  rw [measurable_set_iff]
  intro i
  change Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
    valid e i ∧ ((start e i + h : ℝ≥0) : ℝ≥0∞) < finish e i ∧ finish e i ≤ t
  have hvalid : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ valid e i :=
    (measurableSet_valid i).mem
  have hlong : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
      ((start e i + h : ℝ≥0) : ℝ≥0∞) < finish e i := by
    have hcont : Continuous fun x : ℝ≥0 ↦ x + h := continuous_id.add continuous_const
    have hcoet : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦
        ((start e i + h : ℝ≥0) : ℝ≥0∞) :=
      WithTop.measurable_coe.comp (hcont.measurable.comp (measurable_start i))
    exact (measurableSet_lt hcoet (measurable_finish i)).mem
  have hcomp : Measurable fun e : ℝ≥0 → WithTop ℝ≥0 ↦ finish e i ≤ t :=
    (measurableSet_le (measurable_finish i) measurable_const).mem
  exact hvalid.and (hlong.and hcomp)

/-! ### Characterization of the entry code -/

/-- The entry time after `r` is at least `r`. -/
private lemma coe_le_entryTime (C : Set ℝ≥0) (r : ℝ≥0) :
    (r : WithTop ℝ≥0) ≤ entryTime C r := by
  unfold entryTime
  apply le_sInf
  rintro _ ⟨t, ⟨hrt, -⟩, rfl⟩
  exact WithTop.coe_le_coe.mpr hrt

/-- No member of `C` lies in `[q, t)` when `t` precedes the entry time after `q`. -/
private lemma notMem_of_lt_entryTime {C : Set ℝ≥0} {q t : ℝ≥0}
    (hqt : q ≤ t) (ht : (t : WithTop ℝ≥0) < entryTime C q) : t ∉ C := by
  intro htC
  have hle : entryTime C q ≤ (t : WithTop ℝ≥0) := by
    unfold entryTime
    exact sInf_le ⟨t, ⟨hqt, htC⟩, rfl⟩
  exact (not_lt_of_ge hle) ht

/-- Between a query and its next entry time, the closure of a right-closed set is empty. -/
private lemma notMem_closure_between_query_and_entryTime {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {q t : ℝ≥0}
    (hqt : q < t) (ht : (t : WithTop ℝ≥0) < entryTime C q) : t ∉ closure C := by
  intro hcl
  have hnotC : t ∉ C := notMem_of_lt_entryTime hqt.le ht
  have hnotFreq : ¬ ∃ᶠ s in 𝓝[>] t, s ∈ C := fun hf ↦ hnotC (hC t hf)
  have hev : ∀ᶠ s in 𝓝[>] t, s ∉ C := Filter.not_frequently.mp hnotFreq
  rw [(nhdsGT_basis t).eventually_iff] at hev
  obtain ⟨u, htu, hu⟩ := hev
  have hWopen : IsOpen (Set.Ioo q u) := isOpen_Ioo
  have htW : t ∈ Set.Ioo q u := ⟨hqt, htu⟩
  obtain ⟨s, hsW, hsC⟩ := (mem_closure_iff.mp hcl) (Set.Ioo q u) hWopen htW
  have hqs : q < s := hsW.1
  have hsu : s < u := hsW.2
  have hle_t : s ≤ t := by
    by_contra hst
    have hts : t < s := lt_of_not_ge hst
    exact (hu ⟨hts, hsu⟩) hsC
  have hne : s ≠ t := fun hst ↦ hnotC (hst ▸ hsC)
  have hlt_t : s < t := lt_of_le_of_ne hle_t hne
  exact notMem_of_lt_entryTime (le_of_lt hqs)
    (lt_trans (WithTop.coe_lt_coe.mpr hlt_t) ht) hsC

/-- The entry time after `q` is at most any later member of `C`. -/
private lemma entryTime_le_of_mem {C : Set ℝ≥0} {q t : ℝ≥0} (hqt : q ≤ t) (htC : t ∈ C) :
    entryTime C q ≤ (t : WithTop ℝ≥0) := by
  unfold entryTime
  exact sInf_le ⟨t, ⟨hqt, htC⟩, rfl⟩

/-- The first entry time is at most the left endpoint of any gap, even if `0` is not in `C`. -/
private lemma entryTime_zero_le_of_mem_gapStarts {C : Set ℝ≥0} {s : ℝ≥0}
    (hs : s ∈ gapStarts C) :
    entryTime C 0 ≤ (s : WithTop ℝ≥0) := by
  by_cases hs0 : s = 0
  · subst hs0
    have h0C : 0 ∈ C := by
      by_contra h0not
      have hgap0 : gapEnd C 0 = 0 := by
        apply le_antisymm _ bot_le
        by_contra hne
        have hr : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) ≤ gapEnd C 0 := by
          cases h : gapEnd C 0 with
          | top => exact ⟨1, zero_lt_one, by simp⟩
          | coe r =>
            have hrpos : 0 < r := pos_iff_ne_zero.mpr fun h0 ↦ hne (by simp [h, h0])
            exact ⟨r, hrpos, le_rfl⟩
        obtain ⟨r, hrpos, hrle⟩ := hr
        obtain ⟨t, htC, hdist⟩ :=
          Metric.mem_closure_iff.mp hs.1 (r : ℝ) (NNReal.coe_pos.mpr hrpos)
        have htr : t < r := by
          have h0t : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
          have hdist' : (t : ℝ) < (r : ℝ) := by
            rw [NNReal.dist_eq, abs_sub_comm] at hdist
            simpa [NNReal.coe_zero, abs_of_nonneg h0t] using hdist
          exact NNReal.coe_lt_coe.mp hdist'
        have ht0 : 0 < t := lt_of_le_of_ne bot_le fun ht0 ↦ h0not (ht0 ▸ htC)
        have hle : gapEnd C 0 ≤ (t : ℝ≥0∞) := gapEnd_le_of_lt_of_mem ht0 htC
        exact (not_lt_of_ge hle) (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr htr) hrle)
      have hcontra : (0 : ℝ≥0∞) < gapEnd C 0 := hs.2
      rw [hgap0] at hcontra
      exact (lt_irrefl 0) hcontra
    have hle : entryTime C 0 ≤ (0 : WithTop ℝ≥0) := by
      unfold entryTime
      exact sInf_le ⟨0, ⟨le_rfl, h0C⟩, rfl⟩
    simpa using hle
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    by_cases hsC : s ∈ C
    · exact entryTime_le_of_mem bot_le hsC
    · obtain ⟨a, hsa, hag⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs.2
      have hsa' : s < a := ENNReal.coe_lt_coe.mp hsa
      have hWopen : IsOpen (Set.Ioo 0 a) := isOpen_Ioo
      have hsW : s ∈ Set.Ioo (0 : ℝ≥0) a := ⟨hspos, hsa'⟩
      obtain ⟨r, hrW, hrC⟩ := (mem_closure_iff.mp hs.1) (Set.Ioo 0 a) hWopen hsW
      have hr_lt_s : r < s := by
        by_contra hrs
        have hsr : s ≤ r := le_of_not_gt hrs
        have hne : s ≠ r := fun h ↦ hsC (h ▸ hrC)
        have hs_lt_r : s < r := lt_of_le_of_ne hsr hne
        have hle : gapEnd C s ≤ (r : ℝ≥0∞) := gapEnd_le_of_lt_of_mem hs_lt_r hrC
        exact (not_lt_of_ge hle) (lt_trans (ENNReal.coe_lt_coe.mpr hrW.2) hag)
      have hle : entryTime C 0 ≤ (r : WithTop ℝ≥0) := entryTime_le_of_mem bot_le hrC
      exact hle.trans (WithTop.coe_le_coe.mpr (le_of_lt hr_lt_s))

/-- The entry time strictly inside a gap is the right endpoint of that gap. -/
private lemma entryTime_eq_gapEnd_of_mem_gap {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    {s q : ℝ≥0} (hs : s ∈ gapStarts C) (hsq : s < q)
    (hq : (q : ℝ≥0∞) < gapEnd C s) :
    entryTime C q = gapEnd C s := by
  have hnoC : ∀ r : ℝ≥0, s < r → (r : ℝ≥0∞) < gapEnd C s → r ∉ C := by
    intro r hsr hrgap hrC
    exact (not_lt_of_ge (gapEnd_le_of_lt_of_mem hsr hrC)) hrgap
  rcases eq_or_ne (gapEnd C s) ⊤ with htop | hne_top
  · rw [htop]
    by_contra hne
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle : entryTime C q ≤ (t : WithTop ℝ≥0) := by rw [ht]
    obtain ⟨r, ⟨hqr, hrt⟩, hrC⟩ := (entryTime_le_iff hC q t).mp hle
    exact hnoC r (lt_of_lt_of_le hsq hqr)
      (by rw [htop]; exact ENNReal.coe_lt_top) hrC
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have htC : t ∈ C := by
      by_contra htnot
      have hnotFreq : ¬ ∃ᶠ r in 𝓝[>] t, r ∈ C := fun hf ↦ htnot (hC t hf)
      have hev : ∀ᶠ r in 𝓝[>] t, r ∉ C := Filter.not_frequently.mp hnotFreq
      rw [(nhdsGT_basis t).eventually_iff] at hev
      obtain ⟨u, htu, hu⟩ := hev
      have htcl : t ∈ closure C := gapEnd_mem_closure t ht.symm
      have hst : s < t := by
        have hs2 := hs.2
        rw [← ht] at hs2
        exact ENNReal.coe_lt_coe.mp hs2
      have hWopen : IsOpen (Set.Ioo s u) := isOpen_Ioo
      have htW : t ∈ Set.Ioo s u := ⟨hst, htu⟩
      obtain ⟨r, hrW, hrC⟩ := (mem_closure_iff.mp htcl) (Set.Ioo s u) hWopen htW
      have hr_lt_t : r < t := by
        by_contra hrt
        have htr : t ≤ r := le_of_not_gt hrt
        have hne : t ≠ r := fun h ↦ htnot (h ▸ hrC)
        have ht_lt_r : t < r := lt_of_le_of_ne htr hne
        exact (hu ⟨ht_lt_r, hrW.2⟩) hrC
      exact hnoC r hrW.1 (by rw [← ht]; exact ENNReal.coe_lt_coe.mpr hr_lt_t) hrC
    have hq' : (q : ℝ≥0∞) < (t : ℝ≥0∞) := by
      rwa [← ht] at hq
    have hqt : q < t := ENNReal.coe_lt_coe.mp hq'
    apply le_antisymm
    · rw [← ht]
      exact entryTime_le_of_mem (le_of_lt hqt) htC
    · apply le_of_not_gt
      intro hlt
      obtain ⟨x, hxmem, hxlt⟩ := sInf_lt_iff.mp (by simpa [entryTime] using hlt)
      obtain ⟨r, ⟨hqr, hrC⟩, rfl⟩ := hxmem
      exact hnoC r (lt_of_lt_of_le hsq hqr) hxlt hrC

/-- The left endpoint reconstructed from the entry times is the left endpoint of the gap
containing the query. -/
private lemma start_entryTime_eq_of_mem_gap {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    {s : ℝ≥0} (hs : s ∈ gapStarts C) {i : ℕ}
    (hsq : s < query i) (hq : (query i : ℝ≥0∞) < gapEnd C s) :
    start (entryTime C) i = s := by
  have hfin : entryTime C (query i) = gapEnd C s :=
    entryTime_eq_gapEnd_of_mem_gap hC hs hsq hq
  apply le_antisymm
  · unfold start
    refine ciSup_le fun k ↦ ?_
    unfold earlierContribution
    by_cases hcond : earlierQuery k < query i ∧
        entryTime C (earlierQuery k) < (query i : WithTop ℝ≥0)
    · rw [ite_eq_left hcond]
      have hne : entryTime C (earlierQuery k) ≠ ⊤ := ne_top_of_lt hcond.2
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hr_lt_q : r < query i := by
        rw [← hr] at hcond
        exact WithTop.coe_lt_coe.mp hcond.2
      have hrC : r ∈ C := (entryTime_mem_and_eq_self_iff hC (earlierQuery k)).1 r hr.symm
      have hle_s : r ≤ s := by
        by_contra hrs
        have hsr : s < r := lt_of_not_ge hrs
        have hrq : (r : ℝ≥0∞) < gapEnd C s :=
          lt_trans (ENNReal.coe_lt_coe.mpr hr_lt_q) hq
        exact (not_lt_of_ge (gapEnd_le_of_lt_of_mem hsr hrC)) hrq
      have huntop : (entryTime C (earlierQuery k)).untopD 0 = r := by
        rw [← hr]
        exact WithTop.untopD_coe 0 r
      rw [huntop]
      exact hle_s
    · rw [ite_eq_right hcond]
      exact bot_le
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨a', haa', ha's⟩ := exists_between ha
    have hex : ∃ m : ℕ, a' < query m ∧ query m < s ∧
        entryTime C (query m) < (query i : WithTop ℝ≥0) ∧
        a < (entryTime C (query m)).untopD 0 := by
      by_cases hsC : s ∈ C
      · obtain ⟨m, hm⟩ := denseRange_query.exists_mem_open (s := Set.Ioo a' s) isOpen_Ioo
          (Set.nonempty_Ioo.mpr ha's)
        have htm_gt : a' < query m := hm.1
        have htm_lt : query m < s := hm.2
        have hle_s : entryTime C (query m) ≤ (s : WithTop ℝ≥0) :=
          entryTime_le_of_mem (le_of_lt htm_lt) hsC
        have hlt_q : entryTime C (query m) < (query i : WithTop ℝ≥0) :=
          lt_of_le_of_lt hle_s (WithTop.coe_lt_coe.mpr hsq)
        have hne : entryTime C (query m) ≠ ⊤ := ne_top_of_lt hlt_q
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
        have hr_gt : a' < r := by
          have hge := coe_le_entryTime C (query m)
          rw [← hr] at hge
          exact lt_of_lt_of_le htm_gt (WithTop.coe_le_coe.mp hge)
        have huntop : (entryTime C (query m)).untopD 0 = r := by
          rw [← hr]
          exact WithTop.untopD_coe 0 r
        exact ⟨m, htm_gt, htm_lt, hlt_q, by rw [huntop]; exact lt_trans haa' hr_gt⟩
      · have hnotFreq : ¬ ∃ᶠ t in 𝓝[>] s, t ∈ C := fun hf ↦ hsC (hC s hf)
        have hev : ∀ᶠ t in 𝓝[>] s, t ∉ C := Filter.not_frequently.mp hnotFreq
        rw [(nhdsGT_basis s).eventually_iff] at hev
        obtain ⟨u, hsu, hu⟩ := hev
        have hWopen : IsOpen (Set.Ioo a' u) := isOpen_Ioo
        have hsW : s ∈ Set.Ioo a' u := ⟨ha's, hsu⟩
        obtain ⟨r, hrW, hrC⟩ := (mem_closure_iff.mp hs.1) (Set.Ioo a' u) hWopen hsW
        have hr_lt_s : r < s := by
          by_contra hrs
          have hsr : s ≤ r := le_of_not_gt hrs
          have hne : s ≠ r := fun h ↦ hsC (h ▸ hrC)
          have hs_lt_r : s < r := lt_of_le_of_ne hsr hne
          exact (hu ⟨hs_lt_r, hrW.2⟩) hrC
        have hr_gt : a' < r := hrW.1
        obtain ⟨m, hm⟩ := denseRange_query.exists_mem_open (s := Set.Ioo a' r) isOpen_Ioo
          (Set.nonempty_Ioo.mpr hr_gt)
        have htm_gt : a' < query m := hm.1
        have htm_lt : query m < r := hm.2
        have hle_r : entryTime C (query m) ≤ (r : WithTop ℝ≥0) :=
          entryTime_le_of_mem (le_of_lt htm_lt) hrC
        have hlt_q : entryTime C (query m) < (query i : WithTop ℝ≥0) :=
          lt_of_le_of_lt hle_r (WithTop.coe_lt_coe.mpr (lt_trans hr_lt_s hsq))
        have hne : entryTime C (query m) ≠ ⊤ := ne_top_of_lt hlt_q
        obtain ⟨r0, hr0⟩ := WithTop.ne_top_iff_exists.mp hne
        have hr0_gt : a' < r0 := by
          have hge := coe_le_entryTime C (query m)
          rw [← hr0] at hge
          exact lt_of_lt_of_le htm_gt (WithTop.coe_le_coe.mp hge)
        have huntop : (entryTime C (query m)).untopD 0 = r0 := by
          rw [← hr0]
          exact WithTop.untopD_coe 0 r0
        exact ⟨m, htm_gt, lt_trans htm_lt hr_lt_s, hlt_q,
          by rw [huntop]; exact lt_trans haa' hr0_gt⟩
    obtain ⟨m, _hgt_a', hlt_s, hlt_q, hgt_a⟩ := hex
    let k : ℕ := m + 1
    have hk : earlierQuery k = query m := rfl
    have hcond : earlierQuery k < query i ∧
        entryTime C (earlierQuery k) < (query i : WithTop ℝ≥0) := by
      refine ⟨?_, ?_⟩
      · rw [hk]
        exact lt_trans hlt_s hsq
      · rw [hk]
        exact hlt_q
    have hval : earlierContribution (entryTime C) i k =
        (entryTime C (query m)).untopD 0 := by
      unfold earlierContribution
      rw [← hk]
      rw [ite_eq_left hcond]
    have hle : earlierContribution (entryTime C) i k ≤ start (entryTime C) i :=
      le_ciSup (bddAbove_earlierContribution (entryTime C) i) k
    calc
      a < (entryTime C (query m)).untopD 0 := hgt_a
      _ = earlierContribution (entryTime C) i k := hval.symm
      _ ≤ start (entryTime C) i := hle

/-- A valid index has its query strictly after the reconstructed left endpoint. -/
theorem valid_start_lt_query {e : ℝ≥0 → WithTop ℝ≥0} {i : ℕ} (h : valid e i) :
    start e i < query i :=
  h.1.2.1

/-- A valid index has its query strictly before its right endpoint. -/
theorem valid_query_lt_finish {e : ℝ≥0 → WithTop ℝ≥0} {i : ℕ} (h : valid e i) :
    (query i : ℝ≥0∞) < finish e i := by
  unfold finish
  exact h.1.2.2

/-- A valid index represents a nondegenerate gap. -/
theorem valid_start_lt_finish {e : ℝ≥0 → WithTop ℝ≥0} {i : ℕ} (h : valid e i) :
    (start e i : ℝ≥0∞) < finish e i :=
  lt_trans (ENNReal.coe_lt_coe.mpr (valid_start_lt_query h)) (valid_query_lt_finish h)

/-- Every valid representative of a completed gap lies strictly before its completion time. -/
theorem valid_query_lt_of_finish_le {e : ℝ≥0 → WithTop ℝ≥0} {i : ℕ} {t : ℝ≥0∞}
    (h : valid e i) (ht : finish e i ≤ t) : (query i : ℝ≥0∞) < t :=
  lt_of_lt_of_le (valid_query_lt_finish h) ht

/-- A query strictly inside a gap of `C` passes the basic test of the entry code. -/
theorem entryTime_basic_of_mem_gap {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    {s : ℝ≥0} (hs : s ∈ gapStarts C) {i : ℕ}
    (hsq : s < query i) (hq : (query i : ℝ≥0∞) < gapEnd C s) :
    entryCodeBasic (entryTime C) i ∧ start (entryTime C) i = s ∧
      finish (entryTime C) i = gapEnd C s := by
  have he0 : entryTime C 0 ≤ (s : WithTop ℝ≥0) := entryTime_zero_le_of_mem_gapStarts hs
  have hstart : start (entryTime C) i = s := start_entryTime_eq_of_mem_gap hC hs hsq hq
  have hfin : finish (entryTime C) i = gapEnd C s := by
    unfold finish
    exact entryTime_eq_gapEnd_of_mem_gap hC hs hsq hq
  have hbasic : entryCodeBasic (entryTime C) i := by
    refine ⟨lt_of_le_of_lt he0 (WithTop.coe_lt_coe.mpr hsq), ?_, ?_⟩
    · rw [hstart]
      exact hsq
    · rw [entryTime_eq_gapEnd_of_mem_gap hC hs hsq hq]
      exact hq
  exact ⟨hbasic, hstart, hfin⟩

/-- A passing basic test for `entryTime C` identifies a genuine gap of `C`. -/
theorem basic_entryTime_imp {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {i : ℕ}
    (hbasic : entryCodeBasic (entryTime C) i) :
    start (entryTime C) i ∈ gapStarts C ∧
      finish (entryTime C) i = gapEnd C (start (entryTime C) i) ∧
      start (entryTime C) i < query i ∧
      (query i : ℝ≥0∞) < finish (entryTime C) i := by
  let d : ℝ≥0 := start (entryTime C) i
  have he0 : entryTime C 0 < (query i : WithTop ℝ≥0) := hbasic.1
  have hdq : d < query i := hbasic.2.1
  have hqb : (query i : WithTop ℝ≥0) < entryTime C (query i) := hbasic.2.2
  have hnoC' : ∀ t : ℝ≥0, d < t → (t : WithTop ℝ≥0) < entryTime C (query i) →
      t ∉ C := by
    intro t hdt hteq htC
    by_cases hqt : query i < t
    · exact (notMem_closure_between_query_and_entryTime hC hqt hteq) (subset_closure htC)
    · have htq : t ≤ query i := le_of_not_gt hqt
      obtain ⟨m, hm⟩ := denseRange_query.exists_mem_open (s := Set.Ioo d t) isOpen_Ioo
        (Set.nonempty_Ioo.mpr hdt)
      have hds : d < query m := hm.1
      have hst : query m < t := hm.2
      have hsq : query m < query i := lt_of_lt_of_le hst htq
      have ht_lt_q : t < query i := lt_of_le_of_ne htq fun hEq ↦ by
        have hqC : query i ∈ C := hEq ▸ htC
        have hqeq : entryTime C (query i) = (query i : WithTop ℝ≥0) :=
          (entryTime_mem_and_eq_self_iff hC (query i)).2.mpr hqC
        exact (not_lt_of_ge (le_of_eq hqeq)) hqb
      have hle : entryTime C (query m) ≤ (t : WithTop ℝ≥0) :=
        entryTime_le_of_mem (le_of_lt hst) htC
      have hlt_q : entryTime C (query m) < (query i : WithTop ℝ≥0) :=
        lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr ht_lt_q)
      have hne : entryTime C (query m) ≠ ⊤ := ne_top_of_lt hlt_q
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hr_ge : (query m : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := by
        have hge := coe_le_entryTime C (query m)
        rwa [← hr] at hge
      have hr_gt_d : d < r := lt_of_lt_of_le hds (WithTop.coe_le_coe.mp hr_ge)
      have hr_lt_q : r < query i := by
        rw [← hr] at hlt_q
        exact WithTop.coe_lt_coe.mp hlt_q
      have hmem : r ∈ earlierEntries (entryTime C) i := by
        refine ⟨m + 1, ?_, hr.symm, hr_lt_q⟩
        simpa [earlierQuery] using hsq
      have hle_d : r ≤ d := by
        have hbdd : BddAbove (earlierEntries (entryTime C) i) :=
          ⟨query i, by rintro _ ⟨k', -, -, hk_lt⟩; exact le_of_lt hk_lt⟩
        have h := le_csSup hbdd hmem
        rwa [← start_eq_sSup_earlierEntries] at h
      exact (not_lt_of_ge hle_d) hr_gt_d
  have hdcl : d ∈ closure C := by
    have hbdd : BddAbove (earlierEntries (entryTime C) i) :=
      ⟨query i, by rintro _ ⟨k', -, -, hk_lt⟩; exact le_of_lt hk_lt⟩
    have hne : (earlierEntries (entryTime C) i).Nonempty := by
      have hne_top : entryTime C 0 ≠ ⊤ := ne_top_of_lt he0
      obtain ⟨r0, hr0⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hr0_lt : r0 < query i := by
        rw [← hr0] at he0
        exact WithTop.coe_lt_coe.mp he0
      refine ⟨r0, 0, ?_, hr0.symm, hr0_lt⟩
      simpa [earlierQuery] using query_pos i
    have hsub : earlierEntries (entryTime C) i ⊆ C := by
      rintro r ⟨k, -, hrk, -⟩
      exact (entryTime_mem_and_eq_self_iff hC (earlierQuery k)).1 r hrk
    have hmemcl : sSup (earlierEntries (entryTime C) i) ∈ closure C := by
      have hcl := csSup_mem_closure hne hbdd
      exact closure_mono hsub hcl
    rwa [← start_eq_sSup_earlierEntries] at hmemcl
  have hgapEnd : finish (entryTime C) i = gapEnd C d := by
    unfold finish
    change (entryTime C (query i) : ℝ≥0∞) = gapEnd C d
    rcases eq_or_ne (entryTime C (query i)) ⊤ with htop | hne_top
    · have htopE : (entryTime C (query i) : ℝ≥0∞) = ⊤ := htop
      have hempty : ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | d < t ∧ t ∈ C}) = ∅ := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, ⟨hdt, htC⟩, rfl⟩
        exact hnoC' t hdt (by rw [htop]; exact ENNReal.coe_lt_top) htC
      unfold gapEnd
      rw [hempty, sInf_empty]
      exact htopE
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hbE : (b : ℝ≥0∞) = (entryTime C (query i) : ℝ≥0∞) := hb
      have hdb : d < b := by
        have hb' : (query i : WithTop ℝ≥0) < (b : WithTop ℝ≥0) := by
          rwa [← hb] at hqb
        exact lt_trans hdq (WithTop.coe_lt_coe.mp hb')
      have hbC : b ∈ C := (entryTime_mem_and_eq_self_iff hC (query i)).1 b hb.symm
      apply le_antisymm
      · rw [← hbE]
        apply le_of_not_gt
        intro hlt
        unfold gapEnd at hlt
        obtain ⟨x, hxmem, hxlt⟩ := sInf_lt_iff.mp hlt
        obtain ⟨t, ⟨hdt, htC⟩, rfl⟩ := hxmem
        have hbt : (t : ℝ≥0∞) < (b : ℝ≥0∞) := hxlt
        have hteq : (t : WithTop ℝ≥0) < entryTime C (query i) := by
          rw [← hbE]
          exact hbt
        exact hnoC' t hdt hteq htC
      · rw [← hbE]
        exact gapEnd_le_of_lt_of_mem hdb hbC
  have hdgs : d ∈ gapStarts C := by
    refine ⟨hdcl, ?_⟩
    have hdlt : (d : ℝ≥0∞) < gapEnd C d := by
      rw [← hgapEnd]
      exact lt_trans (ENNReal.coe_lt_coe.mpr hdq) hqb
    exact hdlt
  refine ⟨hdgs, hgapEnd, hdq, ?_⟩
  show (query i : ℝ≥0∞) < finish (entryTime C) i
  unfold finish
  exact hqb

/-- A basic entry code corresponds to a query strictly inside a gap of `C`. -/
theorem basic_entryTime_iff {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (i : ℕ) :
    entryCodeBasic (entryTime C) i ↔
      ∃ s ∈ gapStarts C, s < query i ∧ (query i : ℝ≥0∞) < gapEnd C s ∧
        start (entryTime C) i = s ∧ finish (entryTime C) i = gapEnd C s := by
  constructor
  · intro h
    obtain ⟨hgs, hfin, hlt, hgt⟩ := basic_entryTime_imp hC h
    refine ⟨start (entryTime C) i, hgs, hlt, ?_, rfl, hfin⟩
    rw [← hfin]
    exact hgt
  · rintro ⟨s, hs, hsq, hq, -, -⟩
    exact (entryTime_basic_of_mem_gap hC hs hsq hq).1

/-- A valid entry code of `entryTime C` is the least query strictly inside a gap of `C`. -/
theorem valid_entryTime_iff {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (i : ℕ) :
    valid (entryTime C) i ↔
      ∃ s ∈ gapStarts C, s < query i ∧ (query i : ℝ≥0∞) < gapEnd C s ∧
        (∀ j < i, ¬ (s < query j ∧ (query j : ℝ≥0∞) < gapEnd C s)) ∧
        start (entryTime C) i = s ∧ finish (entryTime C) i = gapEnd C s := by
  constructor
  · intro hvalid
    obtain ⟨s, hs, hsq, hq, hstart, hfin⟩ := (basic_entryTime_iff hC i).mp hvalid.1
    refine ⟨s, hs, hsq, hq, ?_, hstart, hfin⟩
    intro j hj hmem
    have hbj : entryCodeBasic (entryTime C) j := (entryTime_basic_of_mem_gap hC hs hmem.1 hmem.2).1
    have hsj : start (entryTime C) j = s :=
      (entryTime_basic_of_mem_gap hC hs hmem.1 hmem.2).2.1
    exact hvalid.2 j hj hbj (by rw [hsj, hstart])
  · rintro ⟨s, hs, hsq, hq, hleast, hstart, hfin⟩
    have hbasic : entryCodeBasic (entryTime C) i := (entryTime_basic_of_mem_gap hC hs hsq hq).1
    refine ⟨hbasic, ?_⟩
    intro j hj hbj
    obtain ⟨t, ht, htq, hqg, hstartj, hfinj⟩ := (basic_entryTime_iff hC j).mp hbj
    intro hseq
    have ht_eq_s : t = s := hstartj.symm.trans (hseq.trans hstart)
    have hmem : s < query j ∧ (query j : ℝ≥0∞) < gapEnd C s := by
      rw [← ht_eq_s]
      exact ⟨htq, hqg⟩
    exact hleast j hj hmem

/-- The reconstructed left endpoint of a valid entry code of `entryTime C` is a gap start of
`C`. -/
theorem valid_entryTime_start_mem_gapStarts {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {i : ℕ}
    (h : valid (entryTime C) i) :
    start (entryTime C) i ∈ gapStarts C :=
  (basic_entryTime_imp hC h.1).1

/-- The right endpoint of a valid entry code of `entryTime C` is the right end of the gap. -/
theorem valid_entryTime_finish_eq_gapEnd {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {i : ℕ}
    (h : valid (entryTime C) i) :
    finish (entryTime C) i = gapEnd C (start (entryTime C) i) :=
  (basic_entryTime_imp hC h.1).2.1

/-- Every gap contains some query. -/
theorem exists_query_mem_gap {C : Set ℝ≥0} {s : gapStarts C} :
    ∃ i : ℕ, s.1 < query i ∧ (query i : ℝ≥0∞) < gapEnd C s.1 := by
  have hgap : ∃ t : ℝ≥0, s.1 < t ∧ (t : ℝ≥0∞) < gapEnd C s.1 := by
    by_cases htop : gapEnd C s.1 = ⊤
    · refine ⟨s.1 + 1, lt_add_one s.1, ?_⟩
      simp [htop]
    · obtain ⟨t, hst, htgap⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp s.2.2
      exact ⟨t, ENNReal.coe_lt_coe.mp hst, htgap⟩
  obtain ⟨t, hst, htgap⟩ := hgap
  obtain ⟨i, hi⟩ := denseRange_query.exists_mem_open (s := Set.Ioo s.1 t) isOpen_Ioo
    (Set.nonempty_Ioo.mpr hst)
  refine ⟨i, hi.1, ?_⟩
  exact lt_trans (ENNReal.coe_lt_coe.mpr hi.2) htgap

/-- The valid entry codes are in bijection with the gaps of a right-closed set of times. -/
noncomputable def validEquivGapStarts {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    {i : ℕ // valid (entryTime C) i} ≃ gapStarts C where
  toFun i :=
    ⟨start (entryTime C) i.1, (basic_entryTime_imp hC i.2.1).1⟩
  invFun s :=
    ⟨Nat.find (exists_query_mem_gap (C := C) (s := s)), by
      have hspec := Nat.find_spec (exists_query_mem_gap (C := C) (s := s))
      have hbasic := entryTime_basic_of_mem_gap hC s.2 hspec.1 hspec.2
      refine ⟨hbasic.1, ?_⟩
      intro j hj hbj hseq
      obtain ⟨t, ht, htq, hqg, hstartj, hfinj⟩ := (basic_entryTime_iff hC j).mp hbj
      have ht_eq_s : t = s.1 := by
        have hsj : start (entryTime C) j = s.1 := by
          rw [hseq]
          exact hbasic.2.1
        exact hstartj.symm.trans hsj
      have hmem : s.1 < query j ∧ (query j : ℝ≥0∞) < gapEnd C s.1 := by
        rw [← ht_eq_s]
        exact ⟨htq, hqg⟩
      exact Nat.find_min (exists_query_mem_gap (C := C) (s := s)) hj hmem⟩
  left_inv i := by
    apply Subtype.ext
    set s' : gapStarts C :=
      ⟨start (entryTime C) i.1, (basic_entryTime_imp hC i.2.1).1⟩
    change Nat.find (exists_query_mem_gap (C := C) (s := s')) = i.1
    have hspec : ∃ j : ℕ, s'.1 < query j ∧ (query j : ℝ≥0∞) < gapEnd C s'.1 :=
      exists_query_mem_gap (C := C) (s := s')
    have hmem : s'.1 < query i.1 ∧ (query i.1 : ℝ≥0∞) < gapEnd C s'.1 := by
      obtain ⟨hsgs, hfin, hlt, hgt⟩ := basic_entryTime_imp hC i.2.1
      refine ⟨hlt, ?_⟩
      change (query i.1 : ℝ≥0∞) < gapEnd C (start (entryTime C) i.1)
      rw [← hfin]
      exact hgt
    have hle : Nat.find hspec ≤ i.1 := Nat.find_min' hspec hmem
    have hge : i.1 ≤ Nat.find hspec := by
      by_contra hnot
      have hlt : Nat.find hspec < i.1 := lt_of_not_ge hnot
      have hfind_spec := Nat.find_spec hspec
      obtain ⟨s, hs, hsq, hqg, hleast, hstart, hfin⟩ :=
        (valid_entryTime_iff hC i.1).mp i.2
      have hs_eq : s = s'.1 := by
        dsimp [s']
        rw [← hstart]
      have hmem_j : s < query (Nat.find hspec) ∧
          (query (Nat.find hspec) : ℝ≥0∞) < gapEnd C s := by
        rw [hs_eq]
        exact hfind_spec
      exact hleast (Nat.find hspec) hlt hmem_j
    exact le_antisymm hle hge
  right_inv s := by
    apply Subtype.ext
    dsimp
    have hspec := Nat.find_spec (exists_query_mem_gap (C := C) (s := s))
    exact (entryTime_basic_of_mem_gap hC s.2 hspec.1 hspec.2).2.1

/-- The cardinality of a set defined by a conjunction equals the cardinality of the
corresponding subset of a subtype. -/
private lemma encard_and_subtype {α : Type*} (p q : α → Prop) :
    ({x : α | p x ∧ q x} : Set α).encard =
      ({x : {x // p x} | q x.1} : Set {x // p x}).encard := by
  refine Set.encard_congr ?_
  exact { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }

/-- The completed long-gap count computed from the entry vector equals the number of long gaps
of `C` completed by `t`. -/
theorem longCount_entryTime {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (h : ℝ≥0) (t : ℝ≥0∞) :
    longCount (entryTime C) h t =
      ({s ∈ longGapStarts C h | gapEnd C s ≤ t} : Set ℝ≥0).encard := by
  let P : ℕ → Prop := fun i ↦
    ((start (entryTime C) i + h : ℝ≥0) : ℝ≥0∞) < finish (entryTime C) i ∧
      finish (entryTime C) i ≤ t
  let Q : ℝ≥0 → Prop := fun s ↦
    ((s + h : ℝ≥0) : ℝ≥0∞) < gapEnd C s ∧ gapEnd C s ≤ t
  have hleft : longCount (entryTime C) h t =
      ({i : {i : ℕ // valid (entryTime C) i} | P i.1} : Set _).encard := by
    unfold longCount
    rw [encard_and_subtype (valid (entryTime C)) P]
  have hright : ({s ∈ longGapStarts C h | gapEnd C s ≤ t} : Set ℝ≥0).encard =
      ({s : gapStarts C | Q s.1} : Set (gapStarts C)).encard := by
    have hset : ({s ∈ longGapStarts C h | gapEnd C s ≤ t} : Set ℝ≥0) =
        {s : ℝ≥0 | s ∈ gapStarts C ∧ Q s} := by
      ext s
      simp only [Set.mem_ofPred_eq, longGapStarts, Q, ENNReal.coe_add]
      tauto
    rw [hset]
    exact encard_and_subtype (fun s : ℝ≥0 ↦ s ∈ gapStarts C) Q
  have hpred : ∀ i : {i : ℕ // valid (entryTime C) i},
      P i.1 ↔ Q (validEquivGapStarts hC i).1 := by
    intro i
    have hfin : finish (entryTime C) i.1 =
        gapEnd C (start (entryTime C) i.1) :=
      (basic_entryTime_imp hC i.2.1).2.1
    have hval : (validEquivGapStarts hC i).1 = start (entryTime C) i.1 := rfl
    dsimp [P, Q]
    rw [hval, ← hfin]
  have hmid : ({i : {i : ℕ // valid (entryTime C) i} | P i.1} : Set _).encard =
      ({s : gapStarts C | Q s.1} : Set (gapStarts C)).encard :=
    Set.encard_congr (Equiv.subtypeEquiv (validEquivGapStarts hC) hpred)
  exact hleft.trans (hmid.trans hright.symm)

/-- The excursion of a gap is longer than `h` iff the gap length is greater than `h`. -/
private lemma excursionFrom_mem_longExcursions_iff {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a)) (h : ℝ≥0) :
    x.excursionFrom a s ∈ longExcursions a h ↔
      ((s + h : ℝ≥0) : ℝ≥0∞) < gapEnd (x.timesAt a) s := by
  have hmem := excursionFrom_mem_excursionPaths hs
  constructor
  · intro hlong
    have hlt := ENNReal.add_lt_add_left (by simp : (s : ℝ≥0∞) ≠ ⊤) hlong.2
    rw [hmem.2] at hlt
    simpa [ENNReal.coe_add] using hlt
  · intro hlt
    refine ⟨hmem.1, ?_⟩
    have hlt' : (s : ℝ≥0∞) + (h : ℝ≥0∞) <
        (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a := by
      rw [hmem.2, ← ENNReal.coe_add]
      exact hlt
    exact (ENNReal.add_lt_add_iff_left (by simp : (s : ℝ≥0∞) ≠ ⊤)).mp hlt'

/-- The number of long excursions of a path completed by `t` equals the completed long-gap count
computed from its entry vector. -/
theorem excursionCount_longExcursions_eq_longCount {S : Type*} [TopologicalSpace S] [T1Space S]
    {a : S} (x : CadlagPath S) (h : ℝ≥0) (t : ℝ≥0∞) :
    x.excursionCount a t (longExcursions a h) =
      longCount (entryTime (x.timesAt a)) h t := by
  classical
  let C : Set ℝ≥0 := x.timesAt a
  have hC : ∀ τ, (∃ᶠ s in 𝓝[>] τ, s ∈ C) → τ ∈ C := by
    intro τ hfreq
    by_contra hne
    have hcont : Tendsto x.1 (𝓝[>] τ) (𝓝 (x.1 τ)) := x.2.isRightContinuous τ
    have hopen : IsOpen ({a}ᶜ : Set S) := isOpen_compl_singleton
    have hev : ∀ᶠ s in 𝓝[>] τ, x.1 s ≠ a := hcont.eventually (hopen.mem_nhds hne)
    have hnot : ¬ ∃ᶠ s in 𝓝[>] τ, x.1 s = a := by
      rw [Filter.not_frequently]
      exact hev
    exact hnot hfreq
  unfold CadlagPath.excursionCount
  rw [longCount_entryTime hC h t]
  have hset : {s ∈ gapStarts C | gapEnd C s ≤ t ∧ x.excursionFrom a s ∈ longExcursions a h} =
      {s ∈ longGapStarts C h | gapEnd C s ≤ t} := by
    ext s
    simp only [Set.mem_ofPred_eq, longGapStarts]
    constructor
    · rintro ⟨hs, ht, hlong⟩
      exact ⟨⟨hs, (excursionFrom_mem_longExcursions_iff hs h).mp hlong⟩, ht⟩
    · rintro ⟨⟨hs, hlong⟩, ht⟩
      exact ⟨hs, ht, (excursionFrom_mem_longExcursions_iff hs h).mpr hlong⟩
  rw [hset]

/-- The total number of long excursions is the completed long-gap count at `∞`. -/
theorem longExcursionCount_eq_longCount {S : Type*} [TopologicalSpace S] [T1Space S]
    {a : S} (x : CadlagPath S) (h : ℝ≥0) :
    x.longExcursionCount a h = longCount (entryTime (x.timesAt a)) h ⊤ := by
  unfold CadlagPath.longExcursionCount
  exact excursionCount_longExcursions_eq_longCount x h ⊤

end MarkMeasure

end Kallenberg.Internal.LocalTime
