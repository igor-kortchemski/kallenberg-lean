/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.PathVersions
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IsLUB

/-! # Auxiliary results: Capped successive exits on the raw filtration

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.ExitChain

section Path

variable {S : Type*} [PseudoMetricSpace S]

/-- The first time after `a` at which the path `x` is at distance more than `e` from `x a`,
capped at `t`. -/
private noncomputable def next (x : ℝ≥0 → S) (t : ℝ≥0) (e : ℝ≥0∞) (a : ℝ≥0) : ℝ≥0 :=
  sInf (insert t {r | a < r ∧ e < edist (x a) (x r)})

private lemma next_le (x : ℝ≥0 → S) (t : ℝ≥0) (e : ℝ≥0∞) (a : ℝ≥0) : next x t e a ≤ t :=
  csInf_le' (Set.mem_insert _ _)

private lemma le_next (x : ℝ≥0 → S) {t : ℝ≥0} (e : ℝ≥0∞) {a : ℝ≥0} (ha : a ≤ t) :
    a ≤ next x t e a := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | hr)
  · exact ha
  · exact hr.1.le

private lemma edist_le_of_mem_Ico (x : ℝ≥0 → S) {t : ℝ≥0} {e : ℝ≥0∞} {a r : ℝ≥0}
    (hr : r ∈ Set.Ico a (next x t e a)) : edist (x a) (x r) ≤ e := by
  rcases hr.1.eq_or_lt with rfl | har
  · simp
  · by_contra! h
    exact hr.2.not_ge (csInf_le' (Set.mem_insert_of_mem _ ⟨har, h⟩))

private lemma le_edist_next {x : ℝ≥0 → S} (hx : IsCadlag x) {t : ℝ≥0} {e : ℝ≥0∞} {a : ℝ≥0}
    (h : next x t e a < t) : e ≤ edist (x a) (x (next x t e a)) := by
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf
    (Set.insert_nonempty t {r | a < r ∧ e < edist (x a) (x r)}) (OrderBot.bddBelow _)
  have hu' : Tendsto u atTop (𝓝[≥] (next x t e a)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu, .of_forall fun n => csInf_le' (hmem n)⟩
  have hlim := (Kallenberg.Internal.LevyProcesses.tendsto_nhdsGE_of_isCadlag hx _).comp hu'
  refine ge_of_tendsto (tendsto_const_nhds.edist hlim) ?_
  filter_upwards [hu.eventually_lt_const h] with n hn
  rcases hmem n with h' | h'
  · exact absurd h' hn.ne
  · exact h'.2.le

/-- The capped exit happens before `u ≤ t` exactly when a rational time before `u` detects it. -/
private lemma next_lt_iff {x : ℝ≥0 → S} (hx : IsCadlag x) {t : ℝ≥0} {e : ℝ≥0∞} {a u : ℝ≥0}
    (hu : u ≤ t) : next x t e a < u ↔
      ∃ q : ℚ, Real.toNNReal q < u ∧ a < Real.toNNReal q ∧
        e < edist (x (min a (Real.toNNReal q))) (x (Real.toNNReal q)) := by
  constructor
  · intro h
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases hr with rfl | ⟨har, hr⟩
    · exact absurd hru hu.not_gt
    have hev : ∀ᶠ s in 𝓝[>] r, e < edist (x a) (x s) :=
      ((tendsto_const_nhds (x := x a)).edist (hx.isRightContinuous r)).eventually_const_lt hr
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hru).1
      (inter_mem hev (Ioo_mem_nhdsGT hru))
    obtain ⟨q, -, hrq, hqv⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hv
    have hq := hsub ⟨hrq, hqv⟩
    have haq := har.trans hrq
    refine ⟨q, hq.2.2, haq, ?_⟩
    rw [min_eq_left haq.le]
    exact hq.1
  · rintro ⟨q, hqu, haq, hq⟩
    rw [min_eq_left haq.le] at hq
    have hle : next x t e a ≤ Real.toNNReal q := csInf_le' (Set.mem_insert_of_mem _ ⟨haq, hq⟩)
    exact hle.trans_lt hqu

end Path

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*} [PseudoMetricSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {X : Ω → CadlagMap ℝ≥0 S}

/-- A weakly optional time clipped at `q` is measurable with respect to the past of `q`. -/
private lemma measurable_min {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (h : IsWeaklyOptional F (fun ω => (τ ω : WithTop ℝ≥0))) (q : ℝ≥0) :
    Measurable[F q] fun ω => min (τ ω) q := by
  refine measurable_of_Iio (mδ := F q) fun y => ?_
  rcases le_or_gt y q with hy | hy
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with rfl | hy0
    · have : (fun ω => min (τ ω) q) ⁻¹' Set.Iio 0 = ∅ := by ext ω; simp
      rw [this]
      exact @MeasurableSet.empty _ (F q)
    · have : (fun ω => min (τ ω) q) ⁻¹' Set.Iio y =
          {ω | (τ ω : WithTop ℝ≥0) < (y : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, WithTop.coe_lt_coe,
          min_lt_iff, hy.not_gt, or_false]
      rw [this]
      exact F.mono hy _ (h y hy0)
  · have : (fun ω => min (τ ω) q) ⁻¹' Set.Iio y = Set.univ := by
      ext ω
      simp [hy]
    rw [this]
    exact @MeasurableSet.univ _ (F q)

omit [SecondCountableTopology S] in
/-- The process at a weakly optional time clipped at `q` is measurable with respect to the past
of `q`. -/
private lemma measurable_eval_min (hx : Measurable X) {τ : Ω → ℝ≥0}
    (h : IsWeaklyOptional (CadlagMap.inducedFiltration X hx) (fun ω => (τ ω : WithTop ℝ≥0)))
    (q : ℝ≥0) :
    Measurable[CadlagMap.inducedFiltration X hx q] fun ω => X ω (min (τ ω) q) := by
  have hY : ∀ s, Measurable[CadlagMap.inducedFiltration X hx q] fun ω => X ω (min s q) :=
    fun s => ((adapted_inducedFiltration_and_le hx).1 (min s q)).mono
      ((CadlagMap.inducedFiltration X hx).mono (min_le_right s q)) le_rfl
  have hr : ∀ ω, IsRightContinuous fun s => X ω (min s q) := by
    intro ω a
    refine (Kallenberg.Internal.LevyProcesses.tendsto_nhdsGE_of_isCadlag (X ω).isCadlag (min a q)).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.min continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs => min_le_min_right q (le_of_lt hs)
  have hs := @TimeRounding.measurable_eval_of_isRightContinuous Ω
    (CadlagMap.inducedFiltration X hx q) (fun ω => min (τ ω) q) S _ _ _
    (fun s ω => X ω (min s q)) hY hr (measurable_min h q)
  simpa only [min_assoc, min_self] using hs

/-- The capped exit after a weakly optional time is weakly optional. -/
private lemma isWeaklyOptional_next (hx : Measurable X) {τ : Ω → ℝ≥0}
    (h : IsWeaklyOptional (CadlagMap.inducedFiltration X hx) (fun ω => (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (e : ℝ≥0∞) :
    IsWeaklyOptional (CadlagMap.inducedFiltration X hx)
      (fun ω => (next (X ω) t e (τ ω) : WithTop ℝ≥0)) := by
  intro u hu
  simp only [WithTop.coe_lt_coe]
  rcases le_or_gt u t with hut | hut
  · have hset : {ω | next (X ω) t e (τ ω) < u} =
        ⋃ q : ℚ, {ω | Real.toNNReal q < u ∧ τ ω < Real.toNNReal q ∧
          e < edist (X ω (min (τ ω) (Real.toNNReal q))) (X ω (Real.toNNReal q))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact next_lt_iff (X ω).isCadlag hut
    rw [hset]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : Real.toNNReal q < u
    · refine (CadlagMap.inducedFiltration X hx).mono hq.le _ ?_
      simp only [hq, true_and]
      have h1 : MeasurableSet[CadlagMap.inducedFiltration X hx (Real.toNNReal q)]
          {ω | τ ω < Real.toNNReal q} := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ Real.toNNReal q) with h0 | h0
        · simp [← h0]
        · simpa only [WithTop.coe_lt_coe] using h _ h0
      have h2 : Measurable[CadlagMap.inducedFiltration X hx (Real.toNNReal q)]
          fun ω => edist (X ω (min (τ ω) (Real.toNNReal q))) (X ω (Real.toNNReal q)) :=
        measurable_edist.comp
          ((measurable_eval_min hx h _).prodMk ((adapted_inducedFiltration_and_le hx).1 _))
      exact h1.inter (h2 measurableSet_Ioi)
    · simp [hq]
  · have : {ω | next (X ω) t e (τ ω) < u} = Set.univ := by
      ext ω
      simp [(next_le (X ω) t e (τ ω)).trans_lt hut]
    rw [this]
    exact MeasurableSet.univ

/-- Successive exits of a càdlàg process, capped at a time `t > 0`. The times start at `0`,
are weakly optional for the raw induced filtration, increase and stay below `t`. At each exit
before `t` the process is at distance at least `e` from its value at the preceding time, and
between two successive times it stays at distance at most `e` from its value at the first one. -/
theorem exists_successive_exits {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hx : Measurable X) {t : ℝ≥0} (ht : 0 < t) (e : ℝ≥0∞) :
    ∃ σ : ℕ → Ω → ℝ≥0, (∀ ω, σ 0 ω = 0) ∧
      (∀ k, IsWeaklyOptional (CadlagMap.inducedFiltration X hx)
        (fun ω => (σ k ω : WithTop ℝ≥0))) ∧
      ∀ k ω, σ k ω ≤ σ (k + 1) ω ∧ σ (k + 1) ω ≤ t ∧
        (σ (k + 1) ω < t → e ≤ edist (X ω (σ k ω)) (X ω (σ (k + 1) ω))) ∧
        ∀ r ∈ Set.Ico (σ k ω) (σ (k + 1) ω), edist (X ω (σ k ω)) (X ω r) ≤ e := by
  let σ : ℕ → Ω → ℝ≥0 := fun k => Nat.rec (fun _ => 0) (fun _ s ω => next (X ω) t e (s ω)) k
  have hσt : ∀ k ω, σ k ω ≤ t := by
    intro k ω
    cases k with
    | zero => exact ht.le
    | succ k => exact next_le _ _ _ _
  refine ⟨σ, fun _ => rfl, fun k => ?_, fun k ω => ⟨le_next _ _ (hσt k ω), hσt (k + 1) ω,
    fun h => le_edist_next (X ω).isCadlag h, fun r hr => edist_le_of_mem_Ico _ hr⟩⟩
  induction k with
  | zero =>
    intro u hu
    have h0 : ∀ ω, (WithTop.some (σ 0 ω) : WithTop ℝ≥0) < WithTop.some u :=
      fun ω => WithTop.coe_lt_coe.2 hu
    have huniv : {ω : Ω | (WithTop.some (σ 0 ω) : WithTop ℝ≥0) < WithTop.some u} = Set.univ :=
      Set.eq_univ_of_forall h0
    rw [huniv]
    exact MeasurableSet.univ
  | succ k ih => exact isWeaklyOptional_next hx ih t e

end Process

end Kallenberg.Internal.FunctionalConvergence.ExitChain
