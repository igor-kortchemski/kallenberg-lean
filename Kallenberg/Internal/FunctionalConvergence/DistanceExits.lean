/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.ModulusMeasurable
-- `import all` for the private `quiet`, `bound` and `modifiedModulus_zero_gen`
import all Kallenberg.Internal.FunctionalConvergence.ModulusMeasurable
public import Kallenberg.Internal.FunctionalConvergence.ExitChain
-- `import all` for the private `measurable_min`
import all Kallenberg.Internal.FunctionalConvergence.ExitChain
public import Kallenberg.Internal.FunctionalConvergence.ExitControl
-- `import all` for the private `card_short_of_exitChain`
import all Kallenberg.Internal.FunctionalConvergence.ExitControl
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Kallenberg.Internal.FunctionalConvergence.CutSets
-- `import all` for the private `measurable_edist_comp`
import all Kallenberg.Internal.FunctionalConvergence.JointDistance
import Kallenberg.Internal.FunctionalConvergence.PathVersions
import Kallenberg.Internal.FunctionalConvergence.TimeRounding
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IsLUB

/-! # Auxiliary results: Exit times and small modulus when the distances are adapted

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.MeasurableDistanceCriteria`.

The state space need not be separable, so the value of a process at a random time need not be
measurable. Only the distances between two values are used: `DistanceExits.measurable_edist_min`
gives their measurability for the past. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace DistanceExits

section Path

variable {S : Type*} [PseudoEMetricSpace S]

/-- The first time after `a` at which the path `x` is at distance more than `e` from `x a`, capped
at `t`. -/
private noncomputable def next (x : ℝ≥0 → S) (t : ℝ≥0) (e : ℝ≥0∞) (a : ℝ≥0) : ℝ≥0 :=
  sInf (insert t {r | a < r ∧ e < edist (x a) (x r)})

private lemma next_le (x : ℝ≥0 → S) (t : ℝ≥0) (e : ℝ≥0∞) (a : ℝ≥0) : next x t e a ≤ t :=
  csInf_le' (Set.mem_insert _ _)

private lemma le_next (x : ℝ≥0 → S) {t : ℝ≥0} (e : ℝ≥0∞) {a : ℝ≥0} (ha : a ≤ t) : a ≤ next x t e a := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | hr)
  · exact ha
  · exact hr.1.le

private lemma edist_le_of_mem_Ico (x : ℝ≥0 → S) {t : ℝ≥0} {e : ℝ≥0∞} {a r : ℝ≥0} (hr : r ∈ Set.Ico a (next x t e a)) :
    edist (x a) (x r) ≤ e := by
  rcases hr.1.eq_or_lt with rfl | har
  · simp
  · by_contra! h
    exact hr.2.not_ge (csInf_le' (Set.mem_insert_of_mem _ ⟨har, h⟩))

private lemma le_edist_next {x : ℝ≥0 → S} (hx : IsCadlag x) {t : ℝ≥0} {e : ℝ≥0∞} {a : ℝ≥0} (h : next x t e a < t) :
    e ≤ edist (x a) (x (next x t e a)) := by
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf (Set.insert_nonempty t {r | a < r ∧ e < edist (x a) (x r)}) (OrderBot.bddBelow _)
  have hu' : Tendsto u atTop (𝓝[≥] (next x t e a)) := tendsto_nhdsWithin_iff.2 ⟨hu, .of_forall fun n ↦ csInf_le' (hmem n)⟩
  have hlim := (Kallenberg.Internal.LevyProcesses.tendsto_nhdsGE_of_isCadlag hx _).comp hu'
  refine ge_of_tendsto (tendsto_const_nhds.edist hlim) ?_
  filter_upwards [hu.eventually_lt_const h] with n hn
  rcases hmem n with h' | h'
  · exact absurd h' hn.ne
  · exact h'.2.le

/-- The capped exit happens before `u ≤ t` exactly when a rational time before `u` detects it. -/
private lemma next_lt_iff {x : ℝ≥0 → S} (hx : IsCadlag x) {t : ℝ≥0} {e : ℝ≥0∞} {a u : ℝ≥0} (hu : u ≤ t) :
    next x t e a < u ↔ ∃ q : ℚ, Real.toNNReal q < u ∧ a < Real.toNNReal q ∧
      e < edist (x (min a (Real.toNNReal q))) (x (Real.toNNReal q)) := by
  constructor
  · intro h
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases hr with rfl | ⟨har, hr⟩
    · exact absurd hru hu.not_gt
    have hev : ∀ᶠ s in 𝓝[>] r, e < edist (x a) (x s) :=
      ((tendsto_const_nhds (x := x a)).edist (hx.isRightContinuous r)).eventually_const_lt hr
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hru).1 (inter_mem hev (Ioo_mem_nhdsGT hru))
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

/-- If `m` successive exits lead to `t`, and none of the spacings between those before `t` is
shorter than `δ`, then the modified modulus is at most twice the threshold of the exits, for every
mesh `h ≤ δ`. -/
private lemma modifiedModulus_le_of_exitChain {x : ℝ≥0 → S} {σ : ℕ → ℝ≥0} {t δ : ℝ≥0} {e : ℝ≥0∞} {m : ℕ} {h : ℝ} (ht : 0 < t)
    (h0 : σ 0 = 0) (hmono : ∀ k, σ k ≤ σ (k + 1)) (hosc : ∀ k, ∀ r ∈ Set.Ico (σ k) (σ (k + 1)), edist (x (σ k)) (x r) ≤ e)
    (hm : t ≤ σ m) (hδ : ∀ k < m, ¬ (σ (k + 1) < t ∧ σ (k + 1) < σ k + δ)) (hhδ : h ≤ (δ : ℝ)) :
    modifiedModulus x t h ≤ 2 * e := by
  classical
  have hmono' : Monotone σ := monotone_nat_of_le_succ hmono
  -- every time before `t` lies between two successive exits
  have cell : ∀ r < t, ∃ k < m, r ∈ Set.Ico (σ k) (σ (k + 1)) := by
    intro r hr
    have hex : ∃ j, r < σ j := ⟨m, hr.trans_le hm⟩
    have h1 := Nat.find_spec hex
    have h2 := Nat.find_min' hex (hr.trans_le hm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h ↦ by
      rw [h, h0] at h1
      exact not_lt_zero h1
    rw [hk] at h1
    exact ⟨k, by omega, not_lt.1 (Nat.find_min hex (by omega)), h1⟩
  have hmem {k : ℕ} (hk : k < m) (hkt : σ k < t) : σ k ∈ ((Finset.range m).filter (fun k ↦ σ k < t)).image σ :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hkt⟩)
  refine ModulusMeasurable.bound (C := ((Finset.range m).filter (fun k ↦ σ k < t)).image σ) ⟨?_, ?_, ?_⟩ ?_
  · obtain ⟨k, hk, -⟩ := cell 0 ht
    have h := hmem (Nat.zero_lt_of_lt hk) (h0 ▸ ht)
    rwa [h0] at h
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    exact (Finset.mem_filter.1 hk).2
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hjm, hjt⟩ := Finset.mem_filter.1 hj
    have hij : i < j := hmono'.reflect_lt hab
    have hle : σ (i + 1) ≤ σ j := hmono' hij
    have hgap : σ i + δ ≤ σ j :=
      (not_lt.1 fun hlt ↦ hδ i (hij.trans (Finset.mem_range.1 hjm)) ⟨hle.trans_lt hjt, hlt⟩).trans hle
    have hgap' : (σ i : ℝ) + δ ≤ σ j := by exact_mod_cast hgap
    linarith
  · intro r s hr hs hrs
    obtain ⟨k, hkm, hk⟩ := cell r hr
    obtain ⟨l, hlm, hl⟩ := cell s hs
    have h1 : σ k ≤ s := (hrs _ (hmem hkm (hk.1.trans_lt hr))).1 hk.1
    have h2 : σ l ≤ r := (hrs _ (hmem hlm (hl.1.trans_lt hs))).2 hl.1
    have h3 := hmono'.reflect_lt (h1.trans_lt hl.2)
    have h4 := hmono'.reflect_lt (h2.trans_lt hk.2)
    obtain rfl : k = l := by omega
    calc edist (x r) (x s) ≤ edist (x r) (x (σ k)) + edist (x (σ k)) (x s) := edist_triangle _ _ _
      _ ≤ e + e := add_le_add (by rw [edist_comm]; exact hosc k r hk) (hosc k s hl)
      _ = 2 * e := (two_mul e).symm

end Path

section Process

variable {Ω S : Type*} {m : MeasurableSpace Ω} [PseudoEMetricSpace S] {X : Ω → CadlagMap ℝ≥0 S}

/-- If the distances of a càdlàg process between deterministic times are adapted to a filtration,
then the distance between its values at two weakly optional times, both clipped at `q`, is
measurable for the past at `q`. The values themselves need not be measurable. -/
theorem measurable_edist_min {F : Filtration ℝ≥0 m} (hd : ∀ s t : ℝ≥0, s ≤ t → Measurable[F t] fun ω ↦ edist (X ω s) (X ω t))
    {σ τ : Ω → ℝ≥0} (hσ : IsWeaklyOptional F fun ω ↦ (σ ω : WithTop ℝ≥0)) (hτ : IsWeaklyOptional F fun ω ↦ (τ ω : WithTop ℝ≥0))
    (q : ℝ≥0) : Measurable[F q] fun ω ↦ edist (X ω (min (σ ω) q)) (X ω (min (τ ω) q)) := by
  let Y : Ω → CadlagMap ℝ≥0 S := fun ω ↦ ⟨fun s ↦ X ω (min s q),
    isCadlag_comp_of_monotone (X ω).isCadlag (continuous_id.min continuous_const) (monotone_id.min monotone_const)⟩
  have hY : ∀ s t : ℝ≥0, Measurable[F q] fun ω ↦ edist (Y ω s) (Y ω t) := by
    intro s t
    change Measurable[F q] fun ω ↦ edist (X ω (min s q)) (X ω (min t q))
    rcases le_total (min s q) (min t q) with h | h
    · exact (hd _ _ h).mono (F.mono (min_le_right _ _)) le_rfl
    · rw [show (fun ω ↦ edist (X ω (min s q)) (X ω (min t q))) = fun ω ↦ edist (X ω (min t q)) (X ω (min s q)) from
        funext fun _ ↦ edist_comm _ _]
      exact (hd _ _ h).mono (F.mono (min_le_right _ _)) le_rfl
  have h := @JointDistance.measurable_edist_comp Ω (F q) S _ Y (@JointDistance.measurable_edist_joint Ω (F q) S _ Y hY) _ _
    (ExitChain.measurable_min hσ q) (ExitChain.measurable_min hτ q)
  simpa only [Y, CadlagMap.coe_mk, min_assoc, min_self] using h

/-- The capped exit after a weakly optional time is weakly optional. -/
private lemma isWeaklyOptional_next {F : Filtration ℝ≥0 m}
    (hd : ∀ s t : ℝ≥0, s ≤ t → Measurable[F t] fun ω ↦ edist (X ω s) (X ω t)) {τ : Ω → ℝ≥0}
    (h : IsWeaklyOptional F fun ω ↦ (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) (e : ℝ≥0∞) :
    IsWeaklyOptional F fun ω ↦ (next (X ω) t e (τ ω) : WithTop ℝ≥0) := by
  intro u hu
  simp only [WithTop.coe_lt_coe]
  rcases le_or_gt u t with hut | hut
  · have hset : {ω | next (X ω) t e (τ ω) < u} = ⋃ q : ℚ, {ω | Real.toNNReal q < u ∧ τ ω < Real.toNNReal q ∧
        e < edist (X ω (min (τ ω) (Real.toNNReal q))) (X ω (Real.toNNReal q))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact next_lt_iff (X ω).isCadlag hut
    rw [hset]
    refine MeasurableSet.iUnion fun q ↦ ?_
    by_cases hq : Real.toNNReal q < u
    · refine F.mono hq.le _ ?_
      simp only [hq, true_and]
      have h1 : MeasurableSet[F (Real.toNNReal q)] {ω | τ ω < Real.toNNReal q} := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ Real.toNNReal q) with h0 | h0
        · simp [← h0]
        · simpa only [WithTop.coe_lt_coe] using h _ h0
      have h2 : Measurable[F (Real.toNNReal q)]
          fun ω ↦ edist (X ω (min (τ ω) (Real.toNNReal q))) (X ω (Real.toNNReal q)) := by
        have hc : IsWeaklyOptional F fun _ : Ω ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) := fun u _ ↦ MeasurableSet.const _
        simpa only [min_self] using measurable_edist_min hd h hc (Real.toNNReal q)
      exact h1.inter (h2 measurableSet_Ioi)
    · simp [hq]
  · have : {ω | next (X ω) t e (τ ω) < u} = Set.univ := by
      ext ω
      simp [(next_le (X ω) t e (τ ω)).trans_lt hut]
    rw [this]
    exact MeasurableSet.univ

/-- Successive exits of a càdlàg process, capped at a time `t > 0`, in a space that need not be
separable. The distances of the process between deterministic times are assumed adapted to the
filtration `F`. The times start at `0`, are weakly optional for `F`, increase and stay below `t`. At
each exit before `t` the process is at distance at least `e` from its value at the preceding time,
and between two successive times it stays at distance at most `e` from its value at the first one.
-/
theorem exists_successive_exits {F : Filtration ℝ≥0 m} (hd : ∀ s t : ℝ≥0, s ≤ t → Measurable[F t] fun ω ↦ edist (X ω s) (X ω t))
    {t : ℝ≥0} (ht : 0 < t) (e : ℝ≥0∞) :
    ∃ σ : ℕ → Ω → ℝ≥0, (∀ ω, σ 0 ω = 0) ∧ (∀ k, IsWeaklyOptional F fun ω ↦ (σ k ω : WithTop ℝ≥0)) ∧
      ∀ k ω, σ k ω ≤ σ (k + 1) ω ∧ σ (k + 1) ω ≤ t ∧ (σ (k + 1) ω < t → e ≤ edist (X ω (σ k ω)) (X ω (σ (k + 1) ω))) ∧
        ∀ r ∈ Set.Ico (σ k ω) (σ (k + 1) ω), edist (X ω (σ k ω)) (X ω r) ≤ e := by
  let σ : ℕ → Ω → ℝ≥0 := fun k ↦ Nat.rec (fun _ ↦ 0) (fun _ s ω ↦ next (X ω) t e (s ω)) k
  have hσt : ∀ k ω, σ k ω ≤ t := by
    intro k ω
    cases k with
    | zero => exact ht.le
    | succ k => exact next_le _ _ _ _
  refine ⟨σ, fun _ ↦ rfl, fun k ↦ ?_, fun k ω ↦ ⟨le_next _ _ (hσt k ω), hσt (k + 1) ω,
    fun h ↦ le_edist_next (X ω).isCadlag h, fun r hr ↦ edist_le_of_mem_Ico _ hr⟩⟩
  induction k with
  | zero =>
    intro u _
    change MeasurableSet[F u] {_ω : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < u}
    exact MeasurableSet.const _
  | succ k ih => exact isWeaklyOptional_next hd ih t e

/-- If each short spacing before `t` has probability at most `e`, then `m` exits happen before `t`
with probability at most `2 * e`, provided `m * d > 2 * t`: at least half of the first `m` spacings
are then short. -/
private lemma measure_exit_lt_le_two_mul (P : Measure Ω) {t d : ℝ≥0} {e : ℝ≥0∞} {N : ℕ} {σ : ℕ → Ω → ℝ≥0} (hdpos : 0 < d)
    (hσ : ∀ k, Measurable (σ k)) (h0 : ∀ ω, σ 0 ω = 0) (hmono : ∀ k ω, σ k ω ≤ σ (k + 1) ω) (hNd : 2 * (t : ℝ) < (N : ℝ) * (d : ℝ))
    (hshort : ∀ k, P {ω | σ (k + 1) ω < t ∧ σ (k + 1) ω < σ k ω + d} ≤ e) : P {ω | σ N ω < t} ≤ 2 * e := by
  classical
  have hN : (N : ℝ≥0∞) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h, Nat.cast_zero, zero_mul] at hNd
    linarith [t.coe_nonneg]
  let B : ℕ → Set Ω := fun k ↦ {ω | σ (k + 1) ω < t ∧ σ (k + 1) ω < σ k ω + d}
  have hB (k : ℕ) : MeasurableSet (B k) :=
    (measurableSet_lt (α := ℝ≥0) (hσ _) measurable_const).inter (measurableSet_lt (α := ℝ≥0) (hσ _) ((hσ k).add measurable_const))
  have hE : MeasurableSet {ω | σ N ω < t} := measurableSet_lt (α := ℝ≥0) (hσ N) measurable_const
  refine (ENNReal.mul_le_mul_iff_right hN (ENNReal.natCast_ne_top N)).1 ?_
  calc (N : ℝ≥0∞) * P {ω | σ N ω < t} = ∫⁻ ω, {ω | σ N ω < t}.indicator (fun _ ↦ (N : ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_const hE _).symm
    _ ≤ ∫⁻ ω, 2 * ∑ k ∈ Finset.range N, (B k).indicator (1 : Ω → ℝ≥0∞) ω ∂P := lintegral_mono fun ω ↦ by
        by_cases hω : ω ∈ {ω | σ N ω < t}
        · rw [Set.indicator_of_mem hω]
          have hcard := card_short_of_exitChain (σ := fun k ↦ σ k ω) hdpos (h0 ω) (fun k ↦ hmono k ω) hNd hω
          simp only [Set.indicator_apply, Pi.one_apply, B, Set.mem_ofPred_eq, Finset.sum_boole]
          exact_mod_cast hcard
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
    _ = 2 * ∑ k ∈ Finset.range N, P (B k) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ measurable_one.indicator (hB k)),
          lintegral_finsetSum _ fun k _ ↦ measurable_one.indicator (hB k)]
        simp only [lintegral_indicator_one (hB _)]
    _ ≤ 2 * ∑ _k ∈ Finset.range N, e := by
        gcongr with k
        exact hshort k
    _ = (N : ℝ≥0∞) * (2 * e) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end Process

section Sequence

variable {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [PseudoEMetricSpace S]
  {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {F : ∀ n, Filtration ℝ≥0 (m n)}

/-- Uniform bound on short gaps, in a space that need not be separable. Let the càdlàg processes
`X n` satisfy the equicontinuity condition at the times that are weakly optional for the filtrations
`F n`, with random variables as distances between deterministic times. For `t > 0`, `0 < e ≤ 1` and
`b > 0` there is `d > 0` such that eventually in `n`, every pair `σ ≤ τ ≤ t` of weakly optional
times with `e ≤ ρ (X n σ, X n τ)` on `{τ < t}` satisfies `P n {τ < t, τ < σ + d} ≤ b`. -/
theorem exists_short_gap_bound (hd : ∀ n (s t : ℝ≥0), Measurable fun ω ↦ edist (X n ω s) (X n ω t))
    (hc : IsEquicontinuousAtTimes X P fun n ↦ {τ | IsWeaklyOptional (F n) fun ω ↦ (τ ω : WithTop ℝ≥0)})
    {t : ℝ≥0} (ht : 0 < t) {e b : ℝ≥0∞} (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop, ∀ σ τ : Ω n → ℝ≥0,
      IsWeaklyOptional (F n) (fun ω ↦ (σ ω : WithTop ℝ≥0)) → IsWeaklyOptional (F n) (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ t ∧ (τ ω < t → e ≤ edist (X n ω (σ ω)) (X n ω (τ ω)))) →
      P n {ω | τ ω < t ∧ τ ω < σ ω + d} ≤ b := by
  obtain ⟨d, hlt, hdpos⟩ := (((tendsto_order.1 (hc t ht)).2 (e * b) (ENNReal.mul_pos he.ne' hb.ne')).and
    self_mem_nhdsWithin).exists
  have hdpos : 0 < d := hdpos
  refine ⟨d, hdpos, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn σ τ hσ hτ hστ
  have hρ : IsWeaklyOptional (F n) fun ω ↦ ((min (τ ω) (σ ω + d) : ℝ≥0) : WithTop ℝ≥0) := by
    intro u hu
    have hset : {ω | ((min (τ ω) (σ ω + d) : ℝ≥0) : WithTop ℝ≥0) < u} =
        {ω | (τ ω : WithTop ℝ≥0) < u} ∪ {ω | (σ ω : WithTop ℝ≥0) + (d : WithTop ℝ≥0) < u} := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, ← WithTop.coe_add, WithTop.coe_lt_coe, min_lt_iff]
    rw [hset]
    exact (hτ u hu).union ((hσ.isStoppingTime_add hdpos).measurableSet_lt u)
  have hmeas : Measurable fun ω ↦ min (edist (X n ω (σ ω)) (X n ω (min (τ ω) (σ ω + d)))) 1 :=
    (JointDistance.measurable_edist_comp (JointDistance.measurable_edist_joint (hd n)) (TimeRounding.measurable_of_isWeaklyOptional hσ)
      (TimeRounding.measurable_of_isWeaklyOptional hρ)).min measurable_const
  have hpair : ∀ ω, σ ω ≤ min (τ ω) (σ ω + d) ∧ min (τ ω) (σ ω + d) ≤ σ ω + d ∧ min (τ ω) (σ ω + d) ≤ t := fun ω ↦
    ⟨le_min (hστ ω).1 (le_add_of_nonneg_right zero_le), min_le_right _ _, (min_le_left _ _).trans (hστ ω).2.1⟩
  refine ((ENNReal.mul_lt_mul_iff_right he.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top he')).1 ?_).le
  calc e * P n {ω | τ ω < t ∧ τ ω < σ ω + d}
      ≤ e * P n {ω | e ≤ min (edist (X n ω (σ ω)) (X n ω (min (τ ω) (σ ω + d)))) 1} := by
        refine mul_le_mul_right (measure_mono ?_) e
        rintro ω ⟨h1, h2⟩
        refine le_min ?_ he'
        rw [min_eq_left h2.le]
        exact (hστ ω).2.2 h1
    _ ≤ ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (min (τ ω) (σ ω + d)))) 1 ∂P n := mul_meas_ge_le_lintegral₀ hmeas.aemeasurable e
    _ ≤ _ := by
        refine le_iSup₂_of_le σ hσ <| le_iSup₂_of_le (fun ω ↦ min (τ ω) (σ ω + d)) hρ ?_
        beta_reduce
        rw [iSup_pos hpair]
    _ < e * b := hn

/-- The equicontinuity condition at weakly optional times makes the modified modulus small, in a
space that need not be separable. The processes `X n` are càdlàg, and their distances between
deterministic times are adapted to the filtrations `F n`. If the condition holds for the times that
are weakly optional for `F n`, then `limsup_n E (w̃_t (X n, h) ∧ 1) → 0` as `h → 0`, for every `t`.
-/
theorem tendsto_limsup_lintegral_modifiedModulus_of_isEquicontinuousAtTimes [∀ n, IsProbabilityMeasure (P n)]
    (hd : ∀ n (s t : ℝ≥0), s ≤ t → Measurable[F n t] fun ω ↦ edist (X n ω s) (X n ω t))
    (hc : IsEquicontinuousAtTimes X P fun n ↦ {τ | IsWeaklyOptional (F n) fun ω ↦ (τ ω : WithTop ℝ≥0)}) (t : ℝ≥0) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · simp [ModulusMeasurable.modifiedModulus_zero_gen]
  have hd' : ∀ n (s t : ℝ≥0), Measurable fun ω ↦ edist (X n ω s) (X n ω t) := by
    intro n s t
    rcases le_total s t with h | h
    · exact (hd n s t h).mono ((F n).le t) le_rfl
    · simp only [edist_comm (X n _ s)]
      exact (hd n t s h).mono ((F n).le s) le_rfl
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨e, he, he1, hea⟩ : ∃ e : ℝ≥0∞, 0 < e ∧ e ≤ 1 ∧ 5 * e ≤ a :=
    ⟨min 1 (a / 5), lt_min one_pos (ENNReal.div_pos ha.ne' (by simp)), min_le_left _ _,
      (mul_le_mul_right (min_le_right _ _) _).trans ENNReal.mul_div_le⟩
  choose σ hσ0 hσopt hσ using fun n ↦ exists_successive_exits (hd n) ht e
  have hσm (n k) : Measurable (σ n k) := TimeRounding.measurable_of_isWeaklyOptional (hσopt n k)
  -- all short spacings of the exits are unlikely, uniformly
  have short {b : ℝ≥0∞} (hb : 0 < b) : ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop, ∀ k,
      P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + d} ≤ b := by
    obtain ⟨d, hdpos, h⟩ := exists_short_gap_bound hd' hc ht he he1 hb
    refine ⟨d, hdpos, h.mono fun n hn k ↦ hn _ _ (hσopt n k) (hσopt n (k + 1)) fun ω ↦ ?_⟩
    exact ⟨(hσ n k ω).1, (hσ n k ω).2.1, (hσ n k ω).2.2.1⟩
  -- few exits happen before `t`
  obtain ⟨d, hdpos, hdshort⟩ := short he
  have hdR : (0 : ℝ) < d := hdpos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (t : ℝ) / d)
  rw [div_lt_iff₀ hdR] at hN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [Nat.cast_eq_zero.1 h, Nat.cast_zero, zero_mul] at hN
    linarith [t.coe_nonneg]
  -- the first exits are well separated
  obtain ⟨δ, hδpos, hδshort⟩ := short (ENNReal.div_pos he.ne' (ENNReal.natCast_ne_top N))
  have hδR : (0 : ℝ) < δ := hδpos
  filter_upwards [Ioo_mem_nhdsGT hδR] with h hh
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hea
  filter_upwards [hdshort, hδshort] with n hn1 hn2
  let B : ℕ → Set (Ω n) := fun k ↦ {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ}
  let A : Set (Ω n) := {ω | σ n N ω < t} ∪ ⋃ k ∈ Finset.range N, B k
  have hA : MeasurableSet A := (measurableSet_lt (α := ℝ≥0) (hσm n N) measurable_const).union <| Finset.measurableSet_biUnion _ fun k _ ↦
    (measurableSet_lt (α := ℝ≥0) (hσm n _) measurable_const).inter (measurableSet_lt (α := ℝ≥0) (hσm n _) ((hσm n k).add measurable_const))
  have hPA : P n A ≤ 2 * e + e := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact measure_exit_lt_le_two_mul (P n) hdpos (hσm n) (hσ0 n) (fun k ω ↦ (hσ n k ω).1) hN hn1
    · calc P n (⋃ k ∈ Finset.range N, B k) ≤ ∑ k ∈ Finset.range N, P n (B k) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, e / N := Finset.sum_le_sum fun k _ ↦ hn2 k
        _ = e := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.mul_div_cancel hN0 (ENNReal.natCast_ne_top N)]
  have hpoint (ω : Ω n) : min (modifiedModulus (X n ω) t h) 1 ≤ 2 * e + A.indicator (1 : Ω n → ℝ≥0∞) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact (min_le_right _ _).trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      refine (min_le_left _ _).trans <| modifiedModulus_le_of_exitChain (σ := fun k ↦ σ n k ω) (m := N) (δ := δ) ht (hσ0 n ω)
        (fun k ↦ (hσ n k ω).1) (fun k ↦ (hσ n k ω).2.2.2) (not_lt.1 fun h ↦ hω (.inl h)) (fun k hk h ↦ hω (.inr ?_)) hh.2.le
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) h
  calc ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n ≤ ∫⁻ ω, 2 * e + A.indicator (1 : Ω n → ℝ≥0∞) ω ∂P n := lintegral_mono hpoint
    _ = 2 * e + P n A := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_one hA, lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * e + (2 * e + e) := by gcongr
    _ = 5 * e := by ring

end Sequence

end DistanceExits

/-- [kallenberg2021], Theorem 23.11 (Aldous), with a hypothesis on the processes instead of the
space: the conclusion of
`tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist` holds as soon as,
for all `n` and all deterministic times `s ≤ t`, the distance `ρ (X n s, X n t)` is measurable for
the σ-field at time `t` of the filtration induced by `X n`. This always holds if the distance of `S`
is jointly measurable. It also holds, in any metric space with its Borel σ-field, if all the values
of each process lie in a separable set. The hypothesis is stronger than that of
`aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist`, where the distances are only
random variables on the sample space: here the infima of the successive sets of times at which the
distance exceeds `ε` must be weakly optional. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist_inducedFiltration {Ω : ℕ → Type*} {S : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n))
    (hd : ∀ n (s t : ℝ≥0), s ≤ t → Measurable[CadlagMap.inducedFiltration (X n) (hX n) t] fun ω ↦ edist (X n ω s) (X n ω t))
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    (t : ℝ≥0) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hd' : ∀ n (s t : ℝ≥0), Measurable fun ω ↦ edist (X n ω s) (X n ω t) := by
    intro n s t
    rcases le_total s t with h | h
    · exact (hd n s t h).mono ((CadlagMap.inducedFiltration (X n) (hX n)).le t) le_rfl
    · simp only [edist_comm (X n _ s)]
      exact (hd n t s h).mono ((CadlagMap.inducedFiltration (X n) (hX n)).le s) le_rfl
  exact DistanceExits.tendsto_limsup_lintegral_modifiedModulus_of_isEquicontinuousAtTimes hd
    (((aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist hX hd').out 1 6).1 hcond) t

/-- For [kallenberg2021], Theorem 23.11 (Aldous), let `X n` be measurable random càdlàg paths on
possibly different probability spaces with values in a pseudo-emetric space `S` whose extended
distance `ρ` is measurable for the product σ-field on `S × S`. Suppose that
`ρ (X n (τ n), X n (τ n + h n)) → 0` in probability for every sequence of finitely valued stopping
times `τ n` for the filtrations induced by `X n`, bounded pointwise by a common constant, and every
sequence of positive constants `h n → 0`. Then `limsup_n E (w̃_t (X n, h) ∧ 1) → 0` as `h ↓ 0` for
every `t ≥ 0`, with `E` denoting the lower integral under `P n`. At `t = 0` the modulus is zero. It
is enough to test finitely valued stopping times. The modulus is measurable by
`measurable_modifiedModulus_of_measurable_edist`. No further relation between the σ-field and the
topology of `S` is needed. A separable metric space with its Borel σ-field has jointly measurable
distance, as used in `tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition`. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist {Ω : ℕ → Type*} {S : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n)) (hd : Measurable fun p : S × S ↦ edist p.1 p.2)
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    (t : ℝ≥0) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist_inducedFiltration hX (fun n s t hst ↦ ?_) hcond t
  have h := (adapted_inducedFiltration_and_le (hX n)).1
  exact hd.comp (((h s).mono ((CadlagMap.inducedFiltration (X n) (hX n)).mono hst) le_rfl).prodMk (h t))

end Kallenberg.Internal.FunctionalConvergence
