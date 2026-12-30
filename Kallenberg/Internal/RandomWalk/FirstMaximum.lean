/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Internal.RandomWalk.Returns
import Kallenberg.Internal.Brownian.Suprema

/-! # Auxiliary results ([kallenberg2021], 12.12)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WaldReflection`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

/-! ### The first index of the maximum of a sequence -/

/-- Check of `firstMaxTime`: it is the first index at which the largest of `x 0, …, x n` is
attained. -/
theorem firstMaxTime_spec (x : ℕ → ℝ) (n : ℕ) :
    firstMaxTime x n ≤ n ∧ (∀ j ≤ n, x j ≤ x (firstMaxTime x n)) ∧
      ∀ j < firstMaxTime x n, x j < x (firstMaxTime x n) := by
  obtain ⟨k, hk, hkM⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) x
  have hkM' : x k = runningMax x n := hkM.symm
  have hle : firstMaxTime x n ≤ n :=
    (Nat.sInf_le (show k ∈ {k | x k = runningMax x n} from hkM')).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hM : x (firstMaxTime x n) = runningMax x n :=
    Nat.sInf_mem (s := {k | x k = runningMax x n}) ⟨k, hkM'⟩
  have hmax (j : ℕ) (hj : j ≤ n) : x j ≤ x (firstMaxTime x n) := by
    rw [hM]
    exact Finset.le_sup' x (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨hle, hmax, fun j hj ↦ lt_of_le_of_ne (hmax j (hj.le.trans hle)) fun h ↦ ?_⟩
  exact Nat.notMem_of_lt_sInf (s := {k | x k = runningMax x n}) hj (h.trans hM)

/-- The first index of the maximum of `x 0, …, x n` is `k` iff `x k` is larger than all earlier
terms and at least as large as the later ones. -/
theorem firstMaxTime_eq_iff (x : ℕ → ℝ) (n k : ℕ) :
    firstMaxTime x n = k ↔ k ≤ n ∧ (∀ j < k, x j < x k) ∧ ∀ i ≤ n - k, x (k + i) - x k ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := firstMaxTime_spec x n
  constructor
  · rintro rfl
    exact ⟨h1, h3, fun i hi ↦ sub_nonpos.2 (h2 _ (by omega))⟩
  · rintro ⟨hk, hlt, hle⟩
    rcases lt_trichotomy (firstMaxTime x n) k with h | h | h
    · exact absurd (hlt _ h) (not_lt.2 (h2 k hk))
    · exact h
    · have h4 := hle (firstMaxTime x n - k) (by omega)
      rw [Nat.add_sub_cancel' h.le] at h4
      exact absurd (h3 k h) (not_lt.2 (sub_nonpos.1 h4))

/-- The first index of the maximum is a measurable function of the sequence. -/
theorem measurable_firstMaxTime (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ firstMaxTime x n := by
  refine measurable_to_countable' fun k ↦ ?_
  have e : (fun x : ℕ → ℝ ↦ firstMaxTime x n) ⁻¹' {k} =
      {x | k ≤ n ∧ (∀ j < k, x j < x k) ∧ ∀ i ≤ n - k, x (k + i) - x k ≤ 0} :=
    Set.ext fun x ↦ firstMaxTime_eq_iff x n k
  rw [e]
  exact Measurable.setOf (by fun_prop)

/-- The last return is a measurable function of the sequence. -/
theorem measurable_halfLastReturn (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ halfLastReturn x n := by
  have h1 : Measurable fun (x : ℕ → ℝ) (i : Fin (n + 1)) ↦ x (2 * (i : ℕ)) = 0 :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (2 * (i : ℕ))).eq_const 0
  have h2 : Measurable fun p : Fin (n + 1) → Prop ↦ sSup {k | ∃ h : k < n + 1, p ⟨k, h⟩} :=
    measurable_of_countable _
  have e : (fun x : ℕ → ℝ ↦ halfLastReturn x n) =
      (fun p : Fin (n + 1) → Prop ↦ sSup {k | ∃ h : k < n + 1, p ⟨k, h⟩}) ∘
        fun (x : ℕ → ℝ) (i : Fin (n + 1)) ↦ x (2 * (i : ℕ)) = 0 := by
    funext x
    refine congrArg sSup (Set.ext fun k ↦ ?_)
    exact ⟨fun h ↦ ⟨Nat.lt_succ_of_le h.1, h.2⟩, fun ⟨h, h'⟩ ↦ ⟨Nat.lt_succ_iff.1 h, h'⟩⟩
  rw [e]
  exact h2.comp h1

/-! ### 12.12: the first maximum of a random walk -/

section FirstMaximum

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- A random walk, as a random sequence, is measurable up to null sets. -/
theorem aemeasurable_seq_of_isRandomWalk (hX : IsRandomWalk X P) : AEMeasurable (fun ω k ↦ X k ω) P :=
  aemeasurable_pi_iff.2 (aemeasurable_of_isRandomWalk hX)

/-- A random walk whose steps have a symmetric law has, as a random sequence, a symmetric law. -/
theorem identDistrib_neg_of_isRandomWalk (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) :
    IdentDistrib (fun ω k ↦ X k ω) (fun ω k ↦ -X k ω) P P := by
  have hs (n : ℕ) : IdentDistrib (fun ω ↦ X (n + 1) ω - X n ω) (fun ω ↦ -(X (n + 1) ω - X n ω)) P P :=
    ((identDistrib_step_one hX n).trans hsymm).trans
      ((identDistrib_step_one hX n).symm.comp measurable_neg)
  have hu : Measurable fun (x : ℕ → ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range n, x k :=
    Measurable.of_eval fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
  have h := (IdentDistrib.pi hs hX.iIndepFun_step
    (hX.iIndepFun_step.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)).comp hu
  refine (IdentDistrib.symm (.of_ae_eq h.aemeasurable_fst ?_)).trans
    (h.trans (.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
    funext n
    exact (hω n).symm
  · filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
    funext n
    change ∑ k ∈ Finset.range n, -(X (k + 1) ω - X k ω) = -X n ω
    rw [Finset.sum_neg_distrib, ← hω n]

variable [IsProbabilityMeasure P]

/-- If the steps of a real random walk have a law without atoms, then the walk is almost surely
never `0` after the time `0`. -/
theorem ae_forall_ne_zero_of_isRandomWalk (hX : IsRandomWalk X P)
    (hdiff : NullSingletonClass (P.map (X 1))) : ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω ≠ 0 := by
  refine ae_all_iff.2 fun n ↦ ?_
  have hind : IndepFun (fun ω ↦ X (n + 1) ω - X n ω) (fun ω ↦ -X n ω) P :=
    ((indepFun_past_future hX n 1).comp (φ := fun x : Fin (n + 1) → ℝ ↦ -x (Fin.last n))
      (ψ := fun y : Fin (1 + 1) → ℝ ↦ y (Fin.last 1)) (measurable_pi_apply _).neg
      (measurable_pi_apply _)).symm
  have hl := identDistrib_step_one hX n
  have h := Kallenberg.Internal.Brownian.ae_ne_of_indepFun_of_noAtoms hl.aemeasurable_fst
    (aemeasurable_of_isRandomWalk hX n).neg hind (by rw [hl.map_eq]; exact hdiff)
  filter_upwards [h] with ω hω h0
  exact hω (by rw [h0, zero_sub, Pi.neg_apply])

omit [IsProbabilityMeasure P] in
/-- The Markov property at the time `k`: a strict maximum at `k`, and then no larger value for `r`
steps. -/
private theorem measureReal_max_inter (hX : IsRandomWalk X P) (k r : ℕ) :
    P.real {ω | (∀ j < k, X j ω < X k ω) ∧ ∀ i ≤ r, X (k + i) ω - X k ω ≤ 0} =
      P.real {ω | ∀ j < k, X j ω < X k ω} * P.real {ω | ∀ i ≤ r, X i ω ≤ 0} := by
  have hA : MeasurableSet {x : Fin (k + 1) → ℝ | ∀ j : Fin k, x j.castSucc < x (Fin.last k)} :=
    Measurable.setOf (by fun_prop)
  have hB : MeasurableSet {y : Fin (r + 1) → ℝ | ∀ i, y i ≤ 0} := Measurable.setOf (by fun_prop)
  have hB' : MeasurableSet {y : ℕ → ℝ | ∀ i ≤ r, y i ≤ 0} := Measurable.setOf (by fun_prop)
  have h1 := (indepFun_past_future hX k r).measure_inter_preimage_eq_mul _ _ hA hB
  have h2 := (identDistrib_shift hX k).measure_mem_eq hB'
  have e1 : {ω | ∀ j < k, X j ω < X k ω} = (fun ω (i : Fin (k + 1)) ↦ X i ω) ⁻¹'
      {x | ∀ j : Fin k, x j.castSucc < x (Fin.last k)} :=
    Set.ext fun ω ↦ ⟨fun h j ↦ h j j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  have e2 : (fun ω (j : ℕ) ↦ X (k + j) ω - X k ω) ⁻¹' {y | ∀ i ≤ r, y i ≤ 0} =
      (fun ω (j : Fin (r + 1)) ↦ X (k + j) ω - X k ω) ⁻¹' {y | ∀ i, y i ≤ 0} :=
    Set.ext fun ω ↦ ⟨fun h j ↦ h j (Nat.lt_succ_iff.1 j.2), fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩
  rw [← e2, h2, ← e1] at h1
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h1

/-- By reversal of the steps, symmetry and absence of ties, the maximum of `X 0, …, X k` is attained
at the time `k` and not before with the same probability as it is attained at the time `0`. -/
theorem measureReal_forall_lt_eq_forall_nonpos (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1))) (k : ℕ) :
    P.real {ω | ∀ j < k, X j ω < X k ω} = P.real {ω | ∀ i ≤ k, X i ω ≤ 0} := by
  have hA : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := Measurable.setOf (by fun_prop)
  have hB : MeasurableSet {x : ℕ → ℝ | ∀ i < k, 0 < x (i + 1)} := Measurable.setOf (by fun_prop)
  have h1 := (identDistrib_reversed hX k).measure_mem_eq hA
  have h2 := (identDistrib_neg_of_isRandomWalk hX hsymm).measure_mem_eq hB
  have e1 : {ω | ∀ j < k, X j ω < X k ω} =
      (fun ω (i : Fin k) ↦ X k ω - X (k - 1 - (i : ℕ)) ω) ⁻¹' {x | ∀ i, 0 < x i} := by
    refine Set.ext fun ω ↦ ⟨fun h i ↦ sub_pos.2 (h _ (by omega)), fun h j hj ↦ ?_⟩
    have h' : 0 < X k ω - X (k - 1 - (k - 1 - j)) ω := h ⟨k - 1 - j, by omega⟩
    rwa [show k - 1 - (k - 1 - j) = j by omega, sub_pos] at h'
  have e2 : (fun ω (i : Fin k) ↦ X ((i : ℕ) + 1) ω) ⁻¹' {x | ∀ i, 0 < x i} =
      (fun ω j ↦ X j ω) ⁻¹' {x | ∀ i < k, 0 < x (i + 1)} :=
    Set.ext fun ω ↦ ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i i.2⟩
  have h3 : P ((fun ω j ↦ -X j ω) ⁻¹' {x | ∀ i < k, 0 < x (i + 1)}) = P {ω | ∀ i ≤ k, X i ω ≤ 0} := by
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hX.zero_ae, ae_forall_ne_zero_of_isRandomWalk hX hdiff] with ω h0 hne
    constructor
    · intro h i hi
      cases i with
      | zero => exact h0.le
      | succ i => exact (neg_pos.1 (h i hi)).le
    · exact fun h i hi ↦ neg_pos.2 (lt_of_le_of_ne (h (i + 1) hi) (hne i))
  rw [measureReal_def, measureReal_def, e1, ← h1, e2, h2, h3]

/-- The law of the first index of the maximum, from the probabilities that the walk stays
nonpositive. -/
private theorem measureReal_firstMaxTime_eq_mul (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1))) {k n : ℕ}
    (hk : k ≤ n) :
    P.real {ω | firstMaxTime (fun j ↦ X j ω) n = k} =
      P.real {ω | ∀ i ≤ k, X i ω ≤ 0} * P.real {ω | ∀ i ≤ n - k, X i ω ≤ 0} := by
  rw [← measureReal_forall_lt_eq_forall_nonpos hX hsymm hdiff k, ← measureReal_max_inter hX]
  exact congrArg P.real (Set.ext fun ω ↦
    (firstMaxTime_eq_iff (fun j ↦ X j ω) n k).trans (and_iff_right hk))

/-- The first index of the maximum takes one of the values `0, …, n`. -/
private theorem sum_measureReal_firstMaxTime (hX : IsRandomWalk X P) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P.real {ω | firstMaxTime (fun j ↦ X j ω) n = k} = 1 := by
  have hm : AEMeasurable (fun ω ↦ firstMaxTime (fun j ↦ X j ω) n) P :=
    (measurable_firstMaxTime n).comp_aemeasurable (aemeasurable_seq_of_isRandomWalk hX)
  have hreal (s : Set ℕ) : (P.map fun ω ↦ firstMaxTime (fun j ↦ X j ω) n).real s =
      P.real ((fun ω ↦ firstMaxTime (fun j ↦ X j ω) n) ⁻¹' s) :=
    congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hm (.of_discrete))
  have h := sum_measureReal_singleton (μ := P.map fun ω ↦ firstMaxTime (fun j ↦ X j ω) n)
    (Finset.range (n + 1))
  have hu : (fun ω ↦ firstMaxTime (fun j ↦ X j ω) n) ⁻¹' (Finset.range (n + 1) : Set ℕ) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (firstMaxTime_spec _ n).1))
  rw [hreal, hu, probReal_univ] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ (hreal {k}).symm

/-- [kallenberg2021], in the proof of Theorem 12.12: a real random walk whose steps have a symmetric
law without atoms stays nonpositive up to the time `n` with probability `u_n`. -/
theorem measureReal_forall_nonpos_eq_returnProb (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1))) (n : ℕ) :
    P.real {ω | ∀ i ≤ n, X i ω ≤ 0} = returnProb n := by
  have hu0 : returnProb 0 = 1 := by simp [returnProb]
  have hv0 : P.real {ω | ∀ i ≤ 0, X i ω ≤ 0} = 1 := by
    rw [← probReal_univ (μ := P)]
    refine congrArg ENNReal.toReal (measure_congr (eventuallyEqSet_iff.2 ?_))
    filter_upwards [hX.zero_ae] with ω h0
    refine ⟨fun _ ↦ trivial, fun _ i hi ↦ ?_⟩
    rw [Nat.le_zero.1 hi, h0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hv0, hu0]
    | succ n =>
      have h1 := sum_measureReal_firstMaxTime hX (n + 1)
      rw [Finset.sum_congr rfl fun k hk ↦ measureReal_firstMaxTime_eq_mul hX hsymm hdiff
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
        ← sum_returnProb_mul (n + 1), Finset.sum_range_succ, Finset.sum_range_succ',
        Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n,
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.1 hk
          rw [ih (k + 1) (by omega), ih (n + 1 - (k + 1)) (by omega)]] at h1
      simp only [Nat.sub_self, Nat.sub_zero, hv0, hu0, one_mul, mul_one] at h1
      linarith

/-- [kallenberg2021], Theorem 12.12 combined with Theorem 12.10, without a second random walk:
`P(τ_n = k) = u_k u_{n-k}` for `0 ≤ k ≤ n`. -/
theorem measureReal_firstMaxTime_eq (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1))) {k n : ℕ}
    (hk : k ≤ n) :
    P.real {ω | firstMaxTime (fun j ↦ X j ω) n = k} = returnProb k * returnProb (n - k) := by
  rw [measureReal_firstMaxTime_eq_mul hX hsymm hdiff hk,
    measureReal_forall_nonpos_eq_returnProb hX hsymm hdiff,
    measureReal_forall_nonpos_eq_returnProb hX hsymm hdiff]

variable {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- [kallenberg2021], Theorem 12.12 (Sparre Andersen): let `X` be a real random walk whose steps
have a symmetric law without atoms, and let `τ_n` be the first index at which `max_{k ≤ n} X_k` is
attained. Let `σ_n` be the last return of Theorem 12.10 for a simple, symmetric random walk `Y`,
possibly on another probability space. Then `τ_n` and `σ_n` have the same law, for each `n ≥ 0`. -/
theorem identDistrib_firstMaxTime_halfLastReturn (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1)))
    {Y : ℕ → Ω' → ℝ} (hY : IsSimpleSymmetricWalk Y P') (n : ℕ) :
    IdentDistrib (fun ω ↦ firstMaxTime (fun k ↦ X k ω) n) (fun ω ↦ halfLastReturn (fun k ↦ Y k ω) n) P P' := by
  have hm : AEMeasurable (fun ω ↦ firstMaxTime (fun j ↦ X j ω) n) P :=
    (measurable_firstMaxTime n).comp_aemeasurable (aemeasurable_seq_of_isRandomWalk hX)
  have hm' : AEMeasurable (fun ω ↦ halfLastReturn (fun j ↦ Y j ω) n) P' :=
    (measurable_halfLastReturn n).comp_aemeasurable (aemeasurable_seq_of_isRandomWalk hY.isRandomWalk)
  refine ⟨hm, hm', Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton k),
    Measure.map_apply_of_aemeasurable hm' (measurableSet_singleton k)]
  change P {ω | firstMaxTime (fun j ↦ X j ω) n = k} = P' {ω | halfLastReturn (fun j ↦ Y j ω) n = k}
  by_cases hk : k ≤ n
  · refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    exact (measureReal_firstMaxTime_eq hX hsymm hdiff hk).trans (measureReal_halfLastReturn_eq hY hk).symm
  · have h1 : {ω | firstMaxTime (fun j ↦ X j ω) n = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ hk (h ▸ (firstMaxTime_spec _ n).1)
    have h2 : P' {ω | halfLastReturn (fun j ↦ Y j ω) n = k} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hY.isRandomWalk.zero_ae] with ω h0 h
      exact hk (h ▸ (isGreatest_halfLastReturn (x := fun j ↦ Y j ω) h0 n).1.1)
    rw [h1, h2, measure_empty]

end FirstMaximum

end Kallenberg.Internal.RandomWalk
