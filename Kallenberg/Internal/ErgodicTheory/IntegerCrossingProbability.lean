/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: The conditional probability of crossing for integer sequences

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.BallotTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Deterministic counting along an orbit -/

/-- The sum `∑_{k < n} f(T^k x)` along the orbit of `x`. -/
private def orbitNatSum {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, f (T^[k] x)

/-- The sum `∑_{k < n} f(T^k x)`, as an integer. -/
private def orbitSum {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) : ℤ :=
  (orbitNatSum T f x n : ℤ)

/-- The deficit `n - ∑_{k < n} f(T^k x)`. -/
private def orbitDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) : ℤ :=
  (n : ℤ) - orbitSum T f x n

/-- The points `x` with `∑_{k < n} f(T^k x) < n` for every `n ≥ 1`. -/
private def noncrossing {S : Type*} (T : S → S) (f : S → ℕ) : Set S :=
  {x | ∀ n : ℕ, orbitNatSum T f x (n + 1) ≤ n}

/-- The number of the times `k < n` with `T^k x ∈ C`. -/
private noncomputable def visitCount {S : Type*} (T : S → S) (C : Set S) (x : S) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if T^[k] x ∈ C then 1 else 0

private lemma orbitNatSum_succ {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) :
    orbitNatSum T f x (n + 1) = orbitNatSum T f x n + f (T^[n] x) := by
  simp [orbitNatSum, Finset.sum_range_succ]

private lemma orbitNatSum_add_right {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (m n : ℕ) :
    orbitNatSum T f x (m + n) = orbitNatSum T f x m + orbitNatSum T f (T^[m] x) n := by
  unfold orbitNatSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_comm m k, Function.iterate_add_apply]

private lemma orbitSum_succ {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) :
    orbitSum T f x (n + 1) = orbitSum T f x n + (f (T^[n] x) : ℤ) := by
  simp [orbitSum, orbitNatSum_succ]

private lemma orbitSum_add_right {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (m n : ℕ) :
    orbitSum T f x (m + n) = orbitSum T f x m + orbitSum T f (T^[m] x) n := by
  simp [orbitSum, orbitNatSum_add_right]

private lemma orbitSum_mono {S : Type*} (T : S → S) (f : S → ℕ) (x : S) {m n : ℕ} (hmn : m ≤ n) :
    orbitSum T f x m ≤ orbitSum T f x n := by
  have h := orbitSum_add_right T f x m (n - m)
  rw [Nat.add_sub_cancel' hmn] at h
  rw [h]
  have hnonneg : 0 ≤ orbitSum T f (T^[m] x) (n - m) := by
    unfold orbitSum
    exact Nat.cast_nonneg _
  linarith

private lemma visitCount_succ {S : Type*} (T : S → S) (C : Set S) (x : S) (n : ℕ) :
    visitCount T C x (n + 1) = visitCount T C x n + (if T^[n] x ∈ C then 1 else 0) := by
  unfold visitCount
  rw [Finset.sum_range_succ]

/-- The infimum of the deficits at the times `j ≥ k`. -/
private noncomputable def minDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ) : ℤ :=
  sInf ((fun j => orbitDeficit T f x j) '' {j : ℕ | k ≤ j})

private lemma bddBelow_orbitDeficit_image {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    BddBelow ((fun j => orbitDeficit T f x j) '' {j : ℕ | k ≤ j}) := by
  obtain ⟨M, hM⟩ := hbd
  exact ⟨M, by rintro _ ⟨j, _, rfl⟩; exact hM ⟨j, rfl⟩⟩

private lemma minDeficit_le {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k j : ℕ)
    (hbd : BddBelow (Set.range fun i => orbitDeficit T f x i)) (hkj : k ≤ j) :
    minDeficit T f x k ≤ orbitDeficit T f x j := by
  unfold minDeficit
  exact csInf_le (bddBelow_orbitDeficit_image T f x k hbd) ⟨j, hkj, rfl⟩

private lemma le_minDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ) {b : ℤ}
    (hb : ∀ j : ℕ, k ≤ j → b ≤ orbitDeficit T f x j) :
    b ≤ minDeficit T f x k := by
  unfold minDeficit
  exact le_csInf ⟨orbitDeficit T f x k, ⟨k, by simp, rfl⟩⟩
    (by rintro _ ⟨j, hj, rfl⟩; exact hb j hj)

private lemma minDeficit_succ_le {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    minDeficit T f x k ≤ minDeficit T f x (k + 1) := by
  unfold minDeficit
  refine csInf_le_csInf (bddBelow_orbitDeficit_image T f x k hbd)
    ⟨orbitDeficit T f x (k + 1), ⟨k + 1, by simp, rfl⟩⟩ ?_
  rintro _ ⟨j, hj, rfl⟩
  have hj' : k + 1 ≤ j := hj
  exact ⟨j, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩

private lemma mem_noncrossing_iterate_iff {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ) :
    T^[k] x ∈ noncrossing T f ↔
      ∀ j : ℕ, k + 1 ≤ j → orbitDeficit T f x k + 1 ≤ orbitDeficit T f x j := by
  constructor
  · intro hk j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = k + (m + 1) := ⟨j - (k + 1), by omega⟩
    have h := hk m
    have hsum : (orbitNatSum T f (T^[k] x) (m + 1) : ℤ) =
        orbitSum T f x (k + (m + 1)) - orbitSum T f x k := by
      have hh := orbitSum_add_right T f x k (m + 1)
      simp only [orbitSum, orbitNatSum] at hh ⊢
      linarith
    have hle : (orbitNatSum T f (T^[k] x) (m + 1) : ℤ) ≤ (m : ℤ) := by exact_mod_cast h
    unfold orbitDeficit
    rw [hsum] at hle
    push_cast
    linarith
  · intro h j
    have hge := h (k + (j + 1)) (by omega)
    have hsum : (orbitNatSum T f (T^[k] x) (j + 1) : ℤ) =
        orbitSum T f x (k + (j + 1)) - orbitSum T f x k := by
      have hh := orbitSum_add_right T f x k (j + 1)
      simp only [orbitSum, orbitNatSum] at hh ⊢
      linarith
    have hle : (orbitNatSum T f (T^[k] x) (j + 1) : ℤ) ≤ (j : ℤ) := by
      unfold orbitDeficit at hge
      rw [hsum]
      push_cast at hge ⊢
      linarith
    exact_mod_cast hle

private lemma mem_noncrossing_iff_minDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    T^[k] x ∈ noncrossing T f ↔ orbitDeficit T f x k + 1 ≤ minDeficit T f x (k + 1) := by
  rw [mem_noncrossing_iterate_iff]
  constructor
  · intro h
    exact le_minDeficit T f x (k + 1) h
  · intro h j hj
    exact le_trans h (minDeficit_le T f x (k + 1) j hbd hj)

private lemma minDeficit_succ_sub {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    minDeficit T f x (k + 1) - minDeficit T f x k =
      if T^[k] x ∈ noncrossing T f then (1 : ℤ) else 0 := by
  have hiff := mem_noncrossing_iff_minDeficit T f x k hbd
  by_cases hk : T^[k] x ∈ noncrossing T f
  · have hge : orbitDeficit T f x k + 1 ≤ minDeficit T f x (k + 1) := hiff.1 hk
    have hle : minDeficit T f x (k + 1) ≤ orbitDeficit T f x (k + 1) :=
      minDeficit_le T f x (k + 1) (k + 1) hbd le_rfl
    have hd_succ : orbitDeficit T f x (k + 1) =
        orbitDeficit T f x k + 1 - (f (T^[k] x) : ℤ) := by
      unfold orbitDeficit
      rw [orbitSum_succ]
      push_cast
      ring
    have hf_nonneg : (0 : ℤ) ≤ (f (T^[k] x) : ℤ) := by positivity
    have h_eq : minDeficit T f x (k + 1) = orbitDeficit T f x k + 1 := by linarith
    have hak : minDeficit T f x k = orbitDeficit T f x k := by
      refine le_antisymm (minDeficit_le T f x k k hbd le_rfl) ?_
      refine le_minDeficit T f x k fun j hj => ?_
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hj1 : k + 1 ≤ j := by omega
        have hle' := le_trans hge (minDeficit_le T f x (k + 1) j hbd hj1)
        linarith
    simp [hk, h_eq, hak]
  · have hle' : minDeficit T f x (k + 1) ≤ orbitDeficit T f x k := by
      have hnot : ¬ orbitDeficit T f x k + 1 ≤ minDeficit T f x (k + 1) :=
        fun h => hk (hiff.2 h)
      omega
    have hle1 : minDeficit T f x k ≤ minDeficit T f x (k + 1) :=
      minDeficit_succ_le T f x k hbd
    have hle2 : minDeficit T f x (k + 1) ≤ minDeficit T f x k := by
      refine le_minDeficit T f x k fun j hj => ?_
      rcases eq_or_lt_of_le hj with rfl | hltj
      · exact hle'
      · exact minDeficit_le T f x (k + 1) j hbd (by omega)
    have heq : minDeficit T f x k = minDeficit T f x (k + 1) := le_antisymm hle1 hle2
    simp [hk, heq]

private lemma visitCount_eq_minDeficit_sub {S : Type*} (T : S → S) (f : S → ℕ) (x : S)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) (n : ℕ) :
    (visitCount T (noncrossing T f) x n : ℤ) =
      minDeficit T f x n - minDeficit T f x 0 := by
  induction n with
  | zero => simp [visitCount]
  | succ n ih =>
    rw [visitCount_succ]
    have hstep := minDeficit_succ_sub T f x n hbd
    by_cases hk : T^[n] x ∈ noncrossing T f
    · simp only [hk, ite_true] at hstep ⊢
      push_cast
      rw [ih]
      omega
    · simp only [hk, ite_false] at hstep ⊢
      push_cast
      rw [ih]
      omega

private lemma visitCount_le {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    (visitCount T (noncrossing T f) x n : ℤ) ≤
      (n : ℤ) - orbitSum T f x n - minDeficit T f x 0 := by
  rw [visitCount_eq_minDeficit_sub T f x hbd n]
  have h := minDeficit_le T f x n n hbd le_rfl
  unfold orbitDeficit at h
  linarith

private lemma orbitSum_le_sub_minDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    orbitSum T f x n ≤ (n : ℤ) - minDeficit T f x 0 := by
  have h := minDeficit_le T f x 0 n hbd (Nat.zero_le n)
  unfold orbitDeficit at h
  linarith

private lemma notMem_noncrossing_of_not_bddBelow {S : Type*} (T : S → S) (f : S → ℕ) (x : S)
    (hnot : ¬ BddBelow (Set.range fun j => orbitDeficit T f x j)) (k : ℕ) :
    T^[k] x ∉ noncrossing T f := by
  intro hk
  apply hnot
  refine ⟨- orbitSum T f x k, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hk_iff := (mem_noncrossing_iterate_iff T f x k).1 hk
  by_cases hjk : j ≤ k
  · have hle : orbitSum T f x j ≤ orbitSum T f x k := orbitSum_mono T f x hjk
    have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := by positivity
    unfold orbitDeficit
    linarith
  · have hj : k + 1 ≤ j := by omega
    have hge := hk_iff j hj
    have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := by positivity
    unfold orbitDeficit at hge ⊢
    linarith

private lemma measurable_orbitNatSum {S : Type*} [MeasurableSpace S] {T : S → S} (hT : Measurable T)
    {f : S → ℕ} (hf : Measurable f) (n : ℕ) :
    Measurable (orbitNatSum T f · n) :=
  Finset.measurable_fun_sum _ fun k _ => hf.comp (hT.iterate k)

private lemma measurableSet_noncrossing {S : Type*} [MeasurableSpace S] {T : S → S} (hT : Measurable T)
    {f : S → ℕ} (hf : Measurable f) : MeasurableSet (noncrossing T f) := by
  have hset : noncrossing T f = ⋂ n : ℕ, {x | orbitNatSum T f x (n + 1) ≤ n} := by
    ext x
    simp [noncrossing]
  rw [hset]
  refine MeasurableSet.iInter fun n => ?_
  exact measurableSet_le (measurable_orbitNatSum hT hf (n + 1)) measurable_const

private lemma sum_indicator_eq_visitCount {S : Type*} (T : S → S) (C : Set S) (x : S) (n : ℕ) :
    (∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)) =
      (visitCount T C x n : ℝ≥0∞) := by
  rw [visitCount]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : T^[k] x ∈ C <;> simp [Set.indicator, hk]

private lemma ennreal_inv_mul_natCast_eq_ofReal_div {n s : ℕ} (hn : n ≠ 0) :
    (n : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) = ENNReal.ofReal ((s : ℝ) / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_natCast s, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_div_of_pos hn']

private lemma ennreal_inv_mul_natCast_toReal {n s : ℕ} (hn : n ≠ 0) :
    ((n : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞)).toReal = (s : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [ennreal_inv_mul_natCast_eq_ofReal_div hn,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg s) hn'.le)]

private lemma sum_natCast_eq_orbitNatSum {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞)) = (orbitNatSum T f x n : ℝ≥0∞) := by
  rw [orbitNatSum, Nat.cast_sum]

private lemma exists_minDeficit {S : Type*} (T : S → S) (f : S → ℕ) (x : S) (k : ℕ)
    (hbd : BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    ∃ j : ℕ, k ≤ j ∧ minDeficit T f x k = orbitDeficit T f x j := by
  have hnonempty : ((fun j => orbitDeficit T f x j) '' {j : ℕ | k ≤ j}).Nonempty :=
    ⟨orbitDeficit T f x k, k, by simp, rfl⟩
  have hmem := Int.csInf_mem hnonempty (bddBelow_orbitDeficit_image T f x k hbd)
  rcases hmem with ⟨j, hj, hjeq⟩
  exact ⟨j, hj, hjeq.symm⟩

private lemma frequently_one_le_of_not_bddBelow {S : Type*} (T : S → S) (f : S → ℕ) (x : S)
    (hnot : ¬ BddBelow (Set.range fun j => orbitDeficit T f x j)) :
    ∃ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞)⁻¹ * (orbitNatSum T f x n : ℝ≥0∞) := by
  have hnot_ev : ¬ ∀ᶠ n : ℕ in atTop, (0 : ℤ) ≤ orbitDeficit T f x n := by
    intro hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    apply hnot
    refine ⟨- orbitSum T f x N, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j < N
    · have hle : orbitSum T f x j ≤ orbitSum T f x N := orbitSum_mono T f x hj.le
      have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := by positivity
      unfold orbitDeficit
      linarith
    · have hge := hN j (by omega)
      have hSN_nonneg : (0 : ℤ) ≤ orbitSum T f x N := Nat.cast_nonneg _
      linarith
  rw [Filter.not_eventually] at hnot_ev
  refine hnot_ev.mono fun n hn => ?_
  have hlt : orbitDeficit T f x n < 0 := by omega
  have hlt' : (n : ℤ) < orbitSum T f x n := by
    unfold orbitDeficit at hlt
    omega
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp [orbitSum, orbitNatSum] at hlt'
  have hnlt : n < orbitNatSum T f x n := by
    unfold orbitSum at hlt'
    exact_mod_cast hlt'
  rw [ennreal_inv_mul_natCast_eq_ofReal_div hn0, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_le_div (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0))]
  exact_mod_cast hnlt.le

/-- Step for [kallenberg2021], Corollary 25.28 (ii), for any measure-preserving map: let `T`
preserve the law of `ξ`, and let `f : S → ℕ` be measurable. The conditional probability, given the
invariant σ-field, that `∑_{k < n} f(T^k ξ) ≥ n` for some `n ≥ 1` is `E(f(ξ) | 𝓘_ξ) ∧ 1` almost
surely. -/
theorem condLExp_exists_le_sum_ae_eq_min_one_of_measurePreserving
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : Measurable ξ)
    {T : S → S} (hT : MeasurePreserving T (P.map ξ) (P.map ξ))
    {f : S → ℕ} (hf : Measurable f) :
    P⁻[fun ω ↦ ({x : S | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), f (T^[k] x)}.indicator 1) (ξ ω) |
        (MeasurableSpace.invariants T).comap ξ] =ᵐ[P]
      fun ω ↦ min (P⁻[fun ω ↦ (f (ξ ω) : ℝ≥0∞) | (MeasurableSpace.invariants T).comap ξ] ω) 1 := by
  classical
  let W : Set S := {x | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), f (T^[k] x)}
  let C : Set S := noncrossing T f
  have hWC : Cᶜ = W := by
    ext x
    simp only [C, W, noncrossing, orbitNatSum, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, by omega⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by omega⟩
  have hW_meas : MeasurableSet W := by
    rw [← hWC]
    exact (measurableSet_noncrossing hT.measurable hf).compl
  let 𝓖 : MeasurableSpace Ω := (MeasurableSpace.invariants T).comap ξ
  have h𝓖 : 𝓖 ≤ mΩ := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hξ ((MeasurableSpace.invariants_le T) J hJ)
  let g : Ω → ℝ≥0∞ := fun ω => (f (ξ ω) : ℝ≥0∞)
  let h : Ω → ℝ≥0∞ := fun ω => C.indicator (fun _ => (1 : ℝ≥0∞)) (ξ ω)
  let fbar : Ω → ℝ≥0∞ := P⁻[g | 𝓖]
  let pbar : Ω → ℝ≥0∞ := P⁻[h | 𝓖]
  have hf_enn : Measurable fun x : S => (f x : ℝ≥0∞) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hf
  have hg_meas : Measurable[mΩ] g := hf_enn.comp hξ
  have hC_meas : MeasurableSet C := measurableSet_noncrossing hT.measurable hf
  have hCind_meas : Measurable fun x : S => C.indicator (fun _ => (1 : ℝ≥0∞)) x :=
    measurable_const.indicator hC_meas
  have hh_meas : Measurable[mΩ] h := hCind_meas.comp hξ
  have hbirk_g : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, (f (T^[k] (ξ ω)) : ℝ≥0∞)) atTop
        (𝓝 (fbar ω)) := by
    simpa only [fbar, g, 𝓖] using
      (ae_tendsto_inv_mul_sum_condLExp_invariants (P := P) hξ hT hf_enn)
  have hbirk_h : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] (ξ ω))) atTop
        (𝓝 (pbar ω)) := by
    simpa only [pbar, h, 𝓖] using
      (ae_tendsto_inv_mul_sum_condLExp_invariants (P := P) hξ hT hCind_meas)
  have hp_le_one : ∀ᵐ ω ∂P, pbar ω ≤ 1 := by
    have hle : h ≤ᵐ[P] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards with ω
      by_cases hmem : ξ ω ∈ C <;> simp [h, Set.indicator, hmem]
    have hmono : pbar ≤ᵐ[P] P⁻[(fun _ : Ω => (1 : ℝ≥0∞)) | 𝓖] := by
      simpa only [pbar] using
        (condLExp_mono (P := P) (mΩ₀ := mΩ) (mΩ := 𝓖) hle)
    have hone : P⁻[(fun _ : Ω => (1 : ℝ≥0∞)) | 𝓖] = fun _ => 1 :=
      condLExp_one (mΩ := 𝓖) (mΩ₀ := mΩ) h𝓖 P
    filter_upwards [hmono] with ω hω
    simpa [hone] using hω
  have hp_eq : pbar =ᵐ[P] fun ω => 1 - min (fbar ω) 1 := by
    filter_upwards [hbirk_g, hbirk_h, hp_le_one] with ω hg_lim hh_lim hp_one
    set x : S := ξ ω
    set Fv : ℝ≥0∞ := fbar ω
    set Qv : ℝ≥0∞ := pbar ω
    have hg_lim' : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞)) atTop (𝓝 Fv) := by
      simpa [x, Fv] using hg_lim
    have hh_lim' : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)) atTop (𝓝 Qv) := by
      simpa [x, Qv] using hh_lim
    have hQ_le_one : Qv ≤ 1 := hp_one
    have hsum_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞)) =
        (orbitNatSum T f x n : ℝ≥0∞) := fun n => sum_natCast_eq_orbitNatSum T f x n
    have hcard_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)) =
        (visitCount T C x n : ℝ≥0∞) := fun n => sum_indicator_eq_visitCount T C x n
    have hQtop : Qv ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hQ_le_one
    have hv : Tendsto (fun n : ℕ => (visitCount T C x n : ℝ) / (n : ℝ)) atTop (𝓝 Qv.toReal) := by
      have h1 : Tendsto (fun n : ℕ =>
          ((n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)).toReal) atTop (𝓝 Qv.toReal) :=
        (ENNReal.tendsto_toReal hQtop).comp hh_lim'
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      rw [hcard_eq n]
      exact ennreal_inv_mul_natCast_toReal hn
    have hu_of_ne_top (hFtop : Fv ≠ ∞) :
        Tendsto (fun n : ℕ => (orbitNatSum T f x n : ℝ) / (n : ℝ)) atTop (𝓝 Fv.toReal) := by
      have h1 : Tendsto (fun n : ℕ =>
          ((n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞)).toReal) atTop (𝓝 Fv.toReal) :=
        (ENNReal.tendsto_toReal hFtop).comp hg_lim'
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      rw [hsum_eq n]
      exact ennreal_inv_mul_natCast_toReal hn
    by_cases hBdd : BddBelow (Set.range fun j => orbitDeficit T f x j)
    · let a0 : ℤ := minDeficit T f x 0
      have hF_le_one : Fv ≤ 1 := by
        have hbound : ∀ n : ℕ, n ≠ 0 → (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞) ≤
            ENNReal.ofReal (1 - (a0 : ℝ) / (n : ℝ)) := by
          intro n hn
          rw [hsum_eq n, ennreal_inv_mul_natCast_eq_ofReal_div hn]
          have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
          have hS := orbitSum_le_sub_minDeficit T f x n hBdd
          have hS_int : (orbitNatSum T f x n : ℤ) ≤ (n : ℤ) - a0 := by
            simpa [orbitSum, a0] using hS
          have hS_real : (orbitNatSum T f x n : ℝ) ≤ (n : ℝ) - (a0 : ℝ) := by exact_mod_cast hS_int
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hn']
          have hmul : (1 - (a0 : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (a0 : ℝ) := by
            field_simp [hn'.ne']
          rw [hmul]
          exact hS_real
        have hzero : Tendsto (fun n : ℕ => (a0 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat (a0 : ℝ)
        have hbound_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - (a0 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
          have hR : Tendsto (fun n : ℕ => 1 - (a0 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hzero
          simpa using ENNReal.tendsto_ofReal hR
        refine le_of_tendsto_of_tendsto hg_lim' hbound_lim ?_
        filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
        exact hbound n hn
      have hFtop : Fv ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hF_le_one
      have hu := hu_of_ne_top hFtop
      have hF_ofReal : Fv = ENNReal.ofReal Fv.toReal := (ENNReal.ofReal_toReal hFtop).symm
      have hQ_ofReal : Qv = ENNReal.ofReal Qv.toReal := (ENNReal.ofReal_toReal hQtop).symm
      have h1F : (1 : ℝ≥0∞) - Fv = ENNReal.ofReal (1 - Fv.toReal) := by
        conv_rhs => rw [ENNReal.ofReal_sub 1 (ENNReal.toReal_nonneg (a := Fv))]
        rw [ENNReal.ofReal_one, ← hF_ofReal]
      have hQ_le : Qv ≤ 1 - Fv := by
        have hV_le : ∀ᶠ n : ℕ in atTop,
            (visitCount T C x n : ℝ) / (n : ℝ) ≤
              1 - (orbitNatSum T f x n : ℝ) / (n : ℝ) - (a0 : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
          have hcard := visitCount_le T f x n hBdd
          have hcardR : (visitCount T C x n : ℝ) ≤
              (n : ℝ) - (orbitNatSum T f x n : ℝ) - (a0 : ℝ) := by
            have hcardZ : (visitCount T C x n : ℤ) ≤
                (n : ℤ) - (orbitNatSum T f x n : ℤ) - a0 := by
              simpa [orbitSum, a0] using hcard
            have hcardZR : ((visitCount T C x n : ℤ) : ℝ) ≤
                (((n : ℤ) - (orbitNatSum T f x n : ℤ) - a0 : ℤ) : ℝ) := by
              exact_mod_cast hcardZ
            push_cast at hcardZR
            exact hcardZR
          rw [div_le_iff₀ hn']
          have hmul : (1 - (orbitNatSum T f x n : ℝ) / (n : ℝ) - (a0 : ℝ) / (n : ℝ)) * (n : ℝ) =
              (n : ℝ) - (orbitNatSum T f x n : ℝ) - (a0 : ℝ) := by
            field_simp [hn'.ne']
          rw [hmul]
          exact hcardR
        have hzero : Tendsto (fun n : ℕ => (a0 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat (a0 : ℝ)
        have hlim : Tendsto (fun n : ℕ =>
            1 - (orbitNatSum T f x n : ℝ) / (n : ℝ) - (a0 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - Fv.toReal)) := by
          have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
          have hzero' : Tendsto (fun n : ℕ => 1 - (orbitNatSum T f x n : ℝ) / (n : ℝ) - (a0 : ℝ) / (n : ℝ))
              atTop (𝓝 (1 - Fv.toReal)) := by
            simpa using (hc1.sub hu).sub hzero
          exact hzero'
        have hreal : Qv.toReal ≤ 1 - Fv.toReal :=
          le_of_tendsto_of_tendsto hv hlim hV_le
        rw [hQ_ofReal, h1F]
        exact ENNReal.ofReal_le_ofReal hreal
      by_cases hFlt : Fv < 1
      · have hQ_ge : 1 - Fv ≤ Qv := by
          have hreal : 1 - Fv.toReal ≤ Qv.toReal := by
            refine le_of_forall_pos_le_add fun ε hε => ?_
            by_cases hδ : 0 < 1 - Fv.toReal - ε
            · have hδ_le : 1 - Fv.toReal - ε ≤ Qv.toReal := by
                set δ : ℝ := 1 - Fv.toReal - ε
                have hεevent : ∀ᶠ n : ℕ in atTop,
                    (orbitNatSum T f x n : ℝ) / (n : ℝ) < Fv.toReal + ε :=
                  hu.eventually_lt_const (show Fv.toReal < Fv.toReal + ε by linarith)
                obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hεevent
                have hvlim : Tendsto (fun n : ℕ => δ - (a0 : ℝ) / (n : ℝ)) atTop (𝓝 δ) := by
                  have hzero := tendsto_const_div_atTop_nhds_zero_nat (a0 : ℝ)
                  have hcδ : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ) := tendsto_const_nhds
                  simpa using hcδ.sub hzero
                have hev : ∀ᶠ n : ℕ in atTop,
                    δ - (a0 : ℝ) / (n : ℝ) ≤ (visitCount T C x n : ℝ) / (n : ℝ) := by
                  refine Filter.eventually_atTop.2 ⟨max N 1, ?_⟩
                  intro n hn
                  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
                  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
                  obtain ⟨j0, hj0n, ha_eq⟩ := exists_minDeficit T f x n hBdd
                  have hj0N : N ≤ j0 := le_trans hnN hj0n
                  have hj0pos : (0 : ℝ) < (j0 : ℝ) := Nat.cast_pos.2 (by omega)
                  have hratio : (orbitDeficit T f x j0 : ℝ) / (j0 : ℝ) =
                      1 - (orbitNatSum T f x j0 : ℝ) / (j0 : ℝ) := by
                    unfold orbitDeficit orbitSum
                    push_cast
                    field_simp [hj0pos.ne']
                  have hgt : δ < (orbitDeficit T f x j0 : ℝ) / (j0 : ℝ) := by
                    rw [hratio]
                    have hltj0 := hN j0 hj0N
                    linarith
                  have hprod : δ * (j0 : ℝ) < (orbitDeficit T f x j0 : ℝ) := by
                    rwa [lt_div_iff₀ hj0pos] at hgt
                  have hdelta_n : δ * (n : ℝ) ≤ (minDeficit T f x n : ℝ) := by
                    rw [ha_eq]
                    have hjn : (n : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hj0n
                    exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hjn hδ.le) hprod)
                  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
                  have hcount := visitCount_eq_minDeficit_sub T f x hBdd n
                  have hcountR : (visitCount T C x n : ℝ) =
                      (minDeficit T f x n : ℝ) - (a0 : ℝ) := by
                    have hcountZ : (visitCount T C x n : ℤ) =
                        minDeficit T f x n - minDeficit T f x 0 := hcount
                    have hcast : (visitCount T C x n : ℝ) =
                        ((minDeficit T f x n - minDeficit T f x 0 : ℤ) : ℝ) := by
                      exact_mod_cast hcountZ
                    simpa [a0] using hcast
                  have hdiv_a : δ ≤ (minDeficit T f x n : ℝ) / (n : ℝ) := by
                    rw [le_div_iff₀ hnpos]
                    exact hdelta_n
                  rw [hcountR, sub_div]
                  exact sub_le_sub_right hdiv_a _
                exact le_of_tendsto_of_tendsto hvlim hv hev
              linarith
            · have hQ_nonneg : 0 ≤ Qv.toReal := ENNReal.toReal_nonneg
              linarith
          rw [hQ_ofReal, h1F]
          exact ENNReal.ofReal_le_ofReal hreal
        have hmin : min Fv 1 = Fv := min_eq_left hFlt.le
        rw [hmin]
        exact le_antisymm hQ_le hQ_ge
      · have hFge : 1 ≤ Fv := le_of_not_gt hFlt
        have hF_eq_one : Fv = 1 := le_antisymm hF_le_one hFge
        have hmin : min Fv 1 = 1 := by simp [hF_eq_one]
        have hQ0 : Qv = 0 := by
          have hQle0 : Qv ≤ 0 := by simpa [hF_eq_one] using hQ_le
          exact le_antisymm hQle0 zero_le
        rw [hmin, hQ0]
        simp
    · have hno : ∀ k : ℕ, T^[k] x ∉ C :=
        fun k => notMem_noncrossing_of_not_bddBelow T f x hBdd k
      have hvisit0 : ∀ n : ℕ, visitCount T C x n = 0 := by
        intro n
        simp [visitCount, hno]
      have hQ0 : Qv = 0 := by
        have hzero_lim : Tendsto (fun n : ℕ =>
            (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)) atTop (𝓝 0) := by
          have heq : (fun _ : ℕ => (0 : ℝ≥0∞)) =ᶠ[atTop] (fun n : ℕ =>
              (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, C.indicator (fun _ => (1 : ℝ≥0∞)) (T^[k] x)) := by
            filter_upwards with n
            rw [hcard_eq n, hvisit0 n]
            simp
          exact tendsto_const_nhds.congr' heq
        exact (tendsto_nhds_unique hzero_lim hh_lim').symm
      have hfreq_sum : ∃ᶠ n : ℕ in atTop,
          (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, (f (T^[k] x) : ℝ≥0∞) :=
        (frequently_one_le_of_not_bddBelow T f x hBdd).mono fun n hn => by
          simpa [hsum_eq n] using hn
      have hFge : 1 ≤ Fv := ge_of_tendsto_of_frequently hg_lim' hfreq_sum
      by_cases hFlt : Fv < 1
      · exact (not_lt_of_ge hFge hFlt).elim
      · have hmin : min Fv 1 = 1 := min_eq_right hFge
        rw [hmin, hQ0]
        simp
  have hsum : P⁻[(fun ω => W.indicator (1 : S → ℝ≥0∞) (ξ ω)) | 𝓖] + pbar =ᵐ[P] fun _ => 1 := by
    let gW : Ω → ℝ≥0∞ := fun ω => W.indicator (1 : S → ℝ≥0∞) (ξ ω)
    have hadd : gW + h = fun _ => 1 := by
      funext ω
      have hcW : ξ ω ∈ W ↔ ξ ω ∉ C := by
        rw [← hWC]
        simp
      by_cases hc : ξ ω ∈ C <;> simp [gW, h, Set.indicator, hc, hcW]
    have hadd_exp : P⁻[gW + h | 𝓖] =ᵐ[P] P⁻[gW | 𝓖] + P⁻[h | 𝓖] :=
      condLExp_add_right (mΩ := 𝓖) (mΩ₀ := mΩ) (P := P) gW (hY := hh_meas.aemeasurable)
    have hsum_fun : P⁻[gW + h | 𝓖] =ᵐ[P] P⁻[(fun _ : Ω => (1 : ℝ≥0∞)) | 𝓖] := by
      refine condLExp_congr_ae (P := P) (mΩ := 𝓖) (mΩ₀ := mΩ) ?_
      filter_upwards with ω
      rw [hadd]
    have hone : P⁻[(fun _ : Ω => (1 : ℝ≥0∞)) | 𝓖] = fun _ => 1 :=
      condLExp_one (mΩ := 𝓖) (mΩ₀ := mΩ) h𝓖 P
    filter_upwards [hadd_exp, hsum_fun] with ω h1 h2
    change P⁻[gW | 𝓖] ω + P⁻[h | 𝓖] ω = 1
    rw [show P⁻[gW | 𝓖] ω + P⁻[h | 𝓖] ω = (P⁻[gW | 𝓖] + P⁻[h | 𝓖]) ω from rfl, ← h1, h2, hone]
  have hgoal : P⁻[(fun ω => W.indicator (1 : S → ℝ≥0∞) (ξ ω)) | 𝓖] =ᵐ[P]
      fun ω => min (fbar ω) 1 := by
    filter_upwards [hsum, hp_eq] with ω hs hq
    have hMle : min (fbar ω) 1 ≤ 1 := min_le_right _ _
    have hfin : (1 - min (fbar ω) 1) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have h1 : P⁻[(fun ω => W.indicator (1 : S → ℝ≥0∞) (ξ ω)) | 𝓖] ω =
        1 - (1 - min (fbar ω) 1) := by
      refine ENNReal.eq_sub_of_add_eq hfin ?_
      rw [← hq]
      exact hs
    rw [h1, ENNReal.sub_sub_cancel ENNReal.one_ne_top hMle]
  simpa [W, 𝓖, fbar, g] using hgoal

/-- [kallenberg2021], Corollary 25.28 (ii), for infinite sequences: let `ξ` be a stationary sequence
in `ℤ₊`, with `ξ̄ = E(ξ_1 | 𝓘_ξ)` in `[0, ∞]`. Then `P(sup_{n > 0} (S_n - n) ≥ 0 | 𝓘_ξ) = ξ̄ ∧ 1`
almost surely. Since the `S_n - n` are integers, the event says that `S_n ≥ n` for some `n > 0`. -/
theorem condLExp_exists_le_sum_ae_eq_min_one {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    P⁻[{ω | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω}.indicator 1 |
        (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℕ) → ℕ → ℕ)).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min (P⁻[fun ω ↦ (ξ 0 ω : ℝ≥0∞) | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℕ) → ℕ → ℕ)).comap fun ω k ↦ ξ k ω] ω)
        1 := by
  classical
  let path : Ω → ℕ → ℕ := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  have hT : MeasurePreserving (shiftPath 1 : (ℕ → ℕ) → ℕ → ℕ) (P.map path) (P.map path) :=
    IsStationaryProcess.measurePreserving_shiftPath hst
  have hgen := condLExp_exists_le_sum_ae_eq_min_one_of_measurePreserving (P := P) hpath hT
    (f := fun x : ℕ → ℕ => x 0) (measurable_pi_apply 0)
  have hsum_fun : ∀ (x : ℕ → ℕ) (n : ℕ),
      (∑ k ∈ Finset.range n, (fun y : ℕ → ℕ => y 0) ((shiftPath 1)^[k] x)) =
        ∑ k ∈ Finset.range n, x k := by
    intro x n
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [shiftPath_iterate]
    simp [shiftPath]
  have hL : (fun ω => ({x : ℕ → ℕ | ∃ n : ℕ, n + 1 ≤
      ∑ k ∈ Finset.range (n + 1), (fun y : ℕ → ℕ => y 0) ((shiftPath 1)^[k] x)}.indicator
        (1 : (ℕ → ℕ) → ℝ≥0∞)) (path ω)) =
      ({ω : Ω | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω}.indicator
        (1 : Ω → ℝ≥0∞)) := by
    funext ω
    by_cases h : ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω
    · have h' : path ω ∈ {x : ℕ → ℕ | ∃ n : ℕ, n + 1 ≤
          ∑ k ∈ Finset.range (n + 1), (fun y : ℕ → ℕ => y 0) ((shiftPath 1)^[k] x)} := by
        obtain ⟨n, hn⟩ := h
        refine ⟨n, ?_⟩
        rw [hsum_fun (path ω) (n + 1)]
        simpa [path] using hn
      rw [Set.indicator_of_mem h',
        Set.indicator_of_mem (show ω ∈ {ω : Ω | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω} from h)]
      rfl
    · have h' : path ω ∉ {x : ℕ → ℕ | ∃ n : ℕ, n + 1 ≤
          ∑ k ∈ Finset.range (n + 1), (fun y : ℕ → ℕ => y 0) ((shiftPath 1)^[k] x)} := by
        rintro ⟨n, hn⟩
        apply h
        refine ⟨n, ?_⟩
        rw [← hsum_fun (path ω) (n + 1)]
        simpa [path] using hn
      rw [Set.indicator_of_notMem h',
        Set.indicator_of_notMem (show ω ∉ {ω : Ω | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω} from h)]
  have hR : (fun ω => ((fun x : ℕ → ℕ => x 0) (path ω) : ℝ≥0∞)) =
      fun ω => (ξ 0 ω : ℝ≥0∞) := by
    funext ω
    simp [path]
  rw [hL, hR] at hgen
  simpa [path] using hgen
