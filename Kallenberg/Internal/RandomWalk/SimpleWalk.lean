/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
import Mathlib.Analysis.PSeries
import Kallenberg.Internal.Markov.MarkovProperty
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.Internal.Markov.Recurrence
import Kallenberg.Internal.Markov.Visits
import Kallenberg.Internal.RandomWalk.LadderTimes
import Kallenberg.Internal.RandomWalk.LowDimension
import Kallenberg.Internal.RandomWalk.Occupation
import Kallenberg.Internal.RandomWalk.Returns
import Kallenberg.Internal.RandomWalk.Walks

/-! # Auxiliary results: the simple symmetric walk, after 12.13

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.LadderTimes`.

* The walk visits every integer infinitely often: its steps have mean zero, so it is recurrent, and
  its recurrence set is a group that contains `1`.
* Visits to `k` before the return to `0`: by reversal of the steps, the probability of such a visit
  at the time `n` is the probability that the first visit to `k` is at the time `n`. The sum over
  `n` is the probability to visit `k`.
* Mean return time: the probability of no return up to the time `2n` is `u_n ≥ 1 / (2n)`, and
  `∑ u_n = ∞`.
* The chain on `ℤ`: the path law from `i` is the law of `i + Y`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

/-! ### Hitting times -/

section HitTime

/-- The hitting time is after `n` iff there is no visit at the times `1, …, n`. -/
private theorem coe_lt_hitTime_iff {S : Type*} (y : S) (x : ℕ → S) (n : ℕ) :
    (n : ℕ∞) < hitTime y x ↔ ∀ j, 1 ≤ j → j ≤ n → x j ≠ y := by
  rw [← not_le, Internal.Markov.hitTime_le_coe_iff]
  push Not
  rfl

/-- The hitting time depends only on the set of the times of the visits. -/
private theorem hitTime_congr {S S' : Type*} {y : S} {y' : S'} {x : ℕ → S} {x' : ℕ → S'}
    (h : ∀ n, x n = y ↔ x' n = y') : hitTime y x = hitTime y' x' := by
  have key (a b : ℕ∞) (hab : ∀ n : ℕ, a ≤ n → b ≤ n) : b ≤ a := by
    induction a using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact hab n le_rfl
  have h' (n : ℕ) : hitTime y x ≤ n ↔ hitTime y' x' ≤ n := by
    simp only [Internal.Markov.hitTime_le_coe_iff, h]
  exact le_antisymm (key _ _ fun n ↦ (h' n).2) (key _ _ fun n ↦ (h' n).1)

/-- The hitting time of a measurable point is measurable on the space of sequences. -/
private theorem measurable_hitTime {S : Type*} [MeasurableSpace S] {y : S} (hy : MeasurableSet {y}) :
    Measurable (hitTime y) := by
  have h (t : ℕ) : MeasurableSet {w : ℕ → S | hitTime y w = t} :=
    Filtration.piLE.le t _ ((Internal.Markov.isStoppingTime_hitTimeIter hy).1.measurableSet_eq t)
  refine measurable_to_countable' fun c ↦ ?_
  induction c using ENat.recTopCoe with
  | coe t => exact h t
  | top =>
    have he : hitTime y ⁻¹' {⊤} = (⋃ t : ℕ, {w : ℕ → S | hitTime y w = t})ᶜ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      rw [← not_iff_not, not_not, ← ne_eq, ENat.ne_top_iff_exists]
      exact exists_congr fun _ ↦ eq_comm
    rw [he]
    exact (MeasurableSet.iUnion h).compl

/-- The number of the `n` with `2n < T` is at most `T`. -/
private theorem tsum_two_mul_lt_le (T : ℕ∞) :
    ∑' n : ℕ, {n : ℕ | ((2 * n : ℕ) : ℕ∞) < T}.indicator (1 : ℕ → ℝ≥0∞) n ≤ T := by
  induction T using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have e : ∑' n : ℕ, {n : ℕ | ((2 * n : ℕ) : ℕ∞) < (m : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) n =
        ({n : ℕ | ((2 * n : ℕ) : ℕ∞) < (m : ℕ∞)}.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ ↦ (1 : ℝ≥0∞)]
      rfl
    have hs : {n : ℕ | ((2 * n : ℕ) : ℕ∞) < (m : ℕ∞)} ⊆ (Finset.range m : Set ℕ) := by
      intro n hn
      have hn' : 2 * n < m := Nat.cast_lt.1 (show ((2 * n : ℕ) : ℕ∞) < (m : ℕ∞) from hn)
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
    have hc := Set.encard_le_encard hs
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hc
    rw [e]
    exact ENat.toENNReal_le.2 hc

end HitTime

/-! ### The numbers `u_n` have an infinite sum -/

/-- The bound `u_n ≥ 1 / (2n)`. -/
private theorem inv_two_mul_le_returnProb {n : ℕ} (hn : 0 < n) : 2⁻¹ * (n : ℝ)⁻¹ ≤ returnProb n := by
  have h : (4 : ℝ) ^ n ≤ 2 * n * n.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have hu : returnProb n = (n.centralBinom : ℝ) / 4 ^ n := by
    rw [returnProb, pow_mul, Nat.centralBinom_eq_two_mul_choose, div_eq_inv_mul, ← inv_pow]
    norm_num
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [hu, ← mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact h

/-- The numbers `u_n` have an infinite sum. -/
theorem tsum_ofReal_returnProb : ∑' n, ENNReal.ofReal (returnProb n) = ∞ := by
  by_contra h
  have h0 (n : ℕ) : 0 ≤ returnProb n := by
    rw [returnProb]
    positivity
  have hs : Summable returnProb :=
    (ENNReal.summable_toReal h).congr fun n ↦ ENNReal.toReal_ofReal (h0 n)
  have h1 : Summable fun n : ℕ ↦ 2⁻¹ * (n : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h0 0
    · exact inv_two_mul_le_returnProb hn
  exact Real.not_summable_natCast_inv ((summable_mul_left_iff (by norm_num)).1 h1)

/-! ### The simple, symmetric random walk -/

section SimpleWalk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Almost surely, the value at time `n` of a simple, symmetric random walk is an integer with the
parity of `n`. -/
theorem ae_forall_exists_eq_two_mul_add (hX : IsSimpleSymmetricWalk X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ z : ℤ, X n ω = 2 * z + n := by
  have hstep (n : ℕ) : ∀ᵐ ω ∂P, X (n + 1) ω - X n ω = 1 ∨ X (n + 1) ω - X n ω = -1 := by
    refine (identDistrib_step_one hX.isRandomWalk n).symm.ae_snd (p := fun y ↦ y = 1 ∨ y = -1)
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))) ?_
    filter_upwards [hX.abs_eq_one] with ω h using eq_or_eq_neg_of_abs_eq h
  filter_upwards [hX.isRandomWalk.zero_ae, ae_all_iff.2 hstep] with ω h0 h n
  induction n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rcases h n with h1 | h1
    · exact ⟨z, by push_cast; linarith⟩
    · exact ⟨z - 1, by push_cast; linarith⟩

/-- A simple, symmetric random walk almost surely visits every integer infinitely often. -/
theorem ae_frequently_eq_intCast (hX : IsSimpleSymmetricWalk X P) (k : ℤ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω = k := by
  have hW := hX.isRandomWalk
  have hm := aemeasurable_of_isRandomWalk hW
  -- the walk is recurrent, since its steps have mean zero
  have hint : Integrable (X 1) P := by
    refine Integrable.of_bound (hm 1).aestronglyMeasurable 1 ?_
    filter_upwards [hX.abs_eq_one] with ω h
    rw [Real.norm_eq_abs, h]
  have hmean : ∫ ω, X 1 ω ∂P = 0 := by
    have h := hX.symmetric.integral_eq
    rw [integral_neg] at h
    linarith
  have hrec := (tendstoInMeasure_div_and_isRecurrentWalk_of_integral_eq_zero hW hint hmean).2
  -- its recurrence set is a group that contains `1`
  obtain ⟨hsupp, G, hG, -⟩ : recurrenceSet X P = (occupationIntensity X P).support ∧
      ∃ G : AddSubgroup ℝ, (G : Set ℝ) = recurrenceSet X P ∧ IsClosed (G : Set ℝ) := by
    rcases recurrence_dichotomy hW with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.2
    · exact ((isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hW).1.1 h.1 hrec).elim
  have h1 : (1 : ℝ) ∈ G := by
    rw [← SetLike.mem_coe, hG, hsupp, Measure.mem_support_iff_forall]
    intro U hU
    have h2 : P {ω | X 1 ω = 1} ≤ occupationIntensity X P U := by
      rw [(lintegral_occupationIntensity hm).2]
      calc P {ω | X 1 ω = 1} = P.map (X 1) {1} :=
            (Measure.map_apply_of_aemeasurable (hm 1) (measurableSet_singleton 1)).symm
        _ ≤ P.map (X 1) U := measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU))
        _ ≤ Measure.sum (fun n ↦ P.map (X n)) U := Measure.le_sum (fun n ↦ P.map (X n)) 1 U
    refine lt_of_lt_of_le ?_ h2
    rw [(measure_eq_one_and_neg_one_of_isSimpleSymmetricWalk hX).1]
    simp
  have hk : (k : ℝ) ∈ recurrenceSet X P := by
    rw [← hG, SetLike.mem_coe]
    simpa using G.zsmul_mem h1 k
  filter_upwards [hk 1 one_pos, ae_forall_exists_eq_two_mul_add hX] with ω h hz
  rw [occupationMeasure_apply X ω Metric.isOpen_ball.measurableSet, ENat.toENNReal_eq_top,
    Set.encard_eq_top_iff, ← Nat.frequently_atTop_iff_infinite] at h
  refine h.mono fun n hn ↦ ?_
  obtain ⟨z, hz⟩ := hz n
  rw [Metric.mem_ball, Real.dist_eq, hz] at hn
  have h3 : |2 * z + (n : ℤ) - k| < 1 := by exact_mod_cast hn
  have h4 : 2 * z + (n : ℤ) = k := sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)
  rw [hz]
  exact_mod_cast h4

/-- A simple, symmetric random walk almost surely visits every integer after the time `0`. -/
theorem ae_hitTime_intCast_lt_top (hX : IsSimpleSymmetricWalk X P) (k : ℤ) :
    ∀ᵐ ω ∂P, hitTime (k : ℝ) (fun n ↦ X n ω) < ⊤ := by
  filter_upwards [ae_frequently_eq_intCast hX k] with ω h
  obtain ⟨n, hn, hk⟩ := frequently_atTop.1 h 1
  exact (Internal.Markov.hitTime_lt_top_iff _ _).2 ⟨n, hn, hk⟩

omit [IsProbabilityMeasure P] in
/-- The event that the hitting time of `y` is after `n`, for a random walk, is measurable up to a
null set. -/
private theorem nullMeasurableSet_lt_hitTime (hX : IsRandomWalk X P) (y : ℝ) (n : ℕ) :
    NullMeasurableSet {ω | (n : ℕ∞) < hitTime y fun n ↦ X n ω} P :=
  (AEMeasurable.of_eval fun i ↦ aemeasurable_of_isRandomWalk hX i :
    AEMeasurable (fun ω k ↦ X k ω) P).nullMeasurableSet_preimage
      (measurable_hitTime (measurableSet_singleton y) (MeasurableSet.of_discrete (s := Set.Ioi (n : ℕ∞))))

/-- The probability of no return to `0` up to the time `2n` is `u_n`. -/
theorem measure_two_mul_lt_hitTime (hX : IsSimpleSymmetricWalk X P) (n : ℕ) :
    P {ω | ((2 * n : ℕ) : ℕ∞) < hitTime 0 fun n ↦ X n ω} = ENNReal.ofReal (returnProb n) := by
  rw [← measureReal_forall_ne_zero_eq_returnProb hX n, ofReal_measureReal]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_forall_exists_eq_two_mul_add hX] with ω hz
  refine (coe_lt_hitTime_iff _ _ _).trans ⟨fun h i h1 hi ↦ h (2 * i) (by omega) (by omega), fun h j h1 hj ↦ ?_⟩
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · exact h i (by omega) (by omega)
  · intro h0
    obtain ⟨z, hz⟩ := hz (2 * i + 1)
    rw [h0] at hz
    have h2 : (0 : ℤ) = 2 * z + ((2 * i + 1 : ℕ) : ℤ) := by exact_mod_cast hz
    omega

/-- [kallenberg2021], after Lemma 12.13: a simple, symmetric random walk almost surely returns to
`0`, and the mean of the time of its first return is infinite. -/
theorem ae_hitTime_lt_top_and_lintegral_eq_top (hX : IsSimpleSymmetricWalk X P) :
    (∀ᵐ ω ∂P, hitTime 0 (fun n ↦ X n ω) < ⊤) ∧
      ∫⁻ ω, (hitTime 0 (fun n ↦ X n ω) : ℝ≥0∞) ∂P = ∞ := by
  refine ⟨by simpa using ae_hitTime_intCast_lt_top hX 0, top_le_iff.1 ?_⟩
  have hn (n : ℕ) := nullMeasurableSet_lt_hitTime hX.isRandomWalk 0 (2 * n)
  calc ∞ = ∑' n : ℕ, P {ω | ((2 * n : ℕ) : ℕ∞) < hitTime 0 fun n ↦ X n ω} := by
        simp_rw [measure_two_mul_lt_hitTime hX]
        exact tsum_ofReal_returnProb.symm
    _ = ∫⁻ ω, ∑' n : ℕ, {ω | ((2 * n : ℕ) : ℕ∞) < hitTime 0 fun n ↦ X n ω}.indicator (fun _ ↦ 1) ω ∂P := by
        rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hn n)]
        exact tsum_congr fun n ↦ (lintegral_indicator_one₀ (hn n)).symm
    _ ≤ ∫⁻ ω, (hitTime 0 (fun n ↦ X n ω) : ℝ≥0∞) ∂P :=
        lintegral_mono fun ω ↦ tsum_two_mul_lt_le (hitTime 0 fun n ↦ X n ω)

/-! ### Visits to `k` before the return to `0` -/

/-- Reversal of the steps: for `k ≠ 0`, the probability to be at `k` at the time `n`, before the
return to `0`, is the probability that the first visit to `k` is at the time `n`. -/
private theorem measure_lt_hitTime_and_eq (hX : IsRandomWalk X P) {k : ℝ} (hk : k ≠ 0) (n : ℕ) :
    P {ω | (n : ℕ∞) < hitTime 0 (fun n ↦ X n ω) ∧ X n ω = k} =
      P {ω | hitTime k (fun n ↦ X n ω) = n} := by
  cases n with
  | zero =>
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hX.zero_ae] with ω h0
    constructor
    · rintro ⟨-, h⟩
      exact (hk (h.symm.trans h0)).elim
    · intro h
      exact absurd ((Internal.Markov.hitTime_eq_coe_iff _ _ 0).1 h).1 (by omega)
  | succ n =>
    let D : Set (Fin (n + 1) → ℝ) := (⋂ i, (fun y ↦ y i) ⁻¹' {0}ᶜ) ∩ (fun y ↦ y (Fin.last n)) ⁻¹' {k}
    have hD : MeasurableSet D := (MeasurableSet.iInter fun i ↦
      measurable_pi_apply i (measurableSet_singleton 0).compl).inter
        (measurable_pi_apply _ (measurableSet_singleton k))
    have hDm (y : Fin (n + 1) → ℝ) : y ∈ D ↔ (∀ i, y i ≠ 0) ∧ y (Fin.last n) = k := by simp [D]
    have e1 : {ω | ((n + 1 : ℕ) : ℕ∞) < hitTime 0 (fun n ↦ X n ω) ∧ X (n + 1) ω = k} =
        (fun ω (i : Fin (n + 1)) ↦ X ((i : ℕ) + 1) ω) ⁻¹' D := by
      ext ω
      rw [Set.mem_preimage, hDm]
      refine and_congr ((coe_lt_hitTime_iff _ _ _).trans
        ⟨fun h i ↦ h _ (by omega) (by omega), fun h j h1 hj ↦ ?_⟩) Iff.rfl
      have h' := h ⟨j - 1, by omega⟩
      rwa [show j - 1 + 1 = j by omega] at h'
    rw [e1, (identDistrib_reversed hX (n + 1)).measure_mem_eq hD]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hX.zero_ae] with ω h0
    rw [Set.mem_preimage, hDm]
    refine Iff.trans ?_ (Internal.Markov.hitTime_eq_coe_iff _ _ _).symm
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, h0, sub_zero]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨by omega, hn, fun j _ hj hjk ↦ ?_⟩
      have h' := h ⟨n - j, by omega⟩
      rw [show n - (n - j) = j by omega, hn, hjk, sub_self] at h'
      exact h' rfl
    · rintro ⟨-, hn, h⟩
      refine ⟨fun i ↦ ?_, hn⟩
      rw [hn, sub_ne_zero]
      rcases Nat.eq_zero_or_pos (n - (i : ℕ)) with hi | hi
      · rw [hi, h0]
        exact hk
      · exact (h _ hi (by omega)).symm

/-- [kallenberg2021], after Lemma 12.13: for a simple, symmetric random walk and an integer `k ≠ 0`,
the expected number of visits to `k` before the first return to `0` is `1`. The first return is at a
time `n ≥ 1`. -/
theorem lintegral_occupationBefore_return_eq_one (hX : IsSimpleSymmetricWalk X P) {k : ℤ} (hk : k ≠ 0) :
    ∫⁻ ω, occupationBefore (fun n ↦ X n ω) (hitTime 0 fun n ↦ X n ω) {(k : ℝ)} ∂P = 1 := by
  have hW := hX.isRandomWalk
  have hX' : AEMeasurable (fun ω k ↦ X k ω) P :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_of_isRandomWalk hW i
  let E : ℕ → Set Ω := fun n ↦ {ω | (n : ℕ∞) < hitTime 0 (fun n ↦ X n ω) ∧ X n ω = k}
  have hE (n : ℕ) : NullMeasurableSet (E n) P := (nullMeasurableSet_lt_hitTime hW 0 n).inter
    ((aemeasurable_of_isRandomWalk hW n).nullMeasurableSet_preimage (measurableSet_singleton (k : ℝ)))
  have hF (n : ℕ) : NullMeasurableSet {ω | hitTime (k : ℝ) (fun n ↦ X n ω) = n} P :=
    hX'.nullMeasurableSet_preimage
      (measurable_hitTime (measurableSet_singleton (k : ℝ)) (measurableSet_singleton (n : ℕ∞)))
  have e (ω : Ω) : occupationBefore (fun n ↦ X n ω) (hitTime 0 fun n ↦ X n ω) {(k : ℝ)} =
      ∑' n, (E n).indicator (fun _ ↦ 1) ω := by
    rw [(occupation_apply (· < ·) (fun n ↦ X n ω) _ (measurableSet_singleton (k : ℝ))).2,
      ← ENNReal.tsum_set_one, tsum_subtype _ fun _ ↦ (1 : ℝ≥0∞)]
    rfl
  calc ∫⁻ ω, occupationBefore (fun n ↦ X n ω) (hitTime 0 fun n ↦ X n ω) {(k : ℝ)} ∂P
      = ∑' n, P (E n) := by
        simp_rw [e]
        rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hE n)]
        exact tsum_congr fun n ↦ lintegral_indicator_one₀ (hE n)
    _ = ∑' n : ℕ, P {ω | hitTime (k : ℝ) (fun n ↦ X n ω) = n} :=
        tsum_congr fun n ↦ measure_lt_hitTime_and_eq hW (Int.cast_ne_zero.2 hk) n
    _ = P (⋃ n : ℕ, {ω | hitTime (k : ℝ) (fun n ↦ X n ω) = n}) := by
        refine (measure_iUnion₀ (fun i j hij ↦ Disjoint.aedisjoint (Set.disjoint_left.2 ?_)) hF).symm
        exact fun ω hi hj ↦ hij (Nat.cast_injective (R := ℕ∞) (Eq.trans (Eq.symm hi) hj))
    _ = P Set.univ := by
        refine measure_congr (eventuallyEqSet_iff.2 ?_)
        filter_upwards [ae_hitTime_intCast_lt_top hX k] with ω h
        refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.2 ?_⟩
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
        exact ⟨n, hn.symm⟩
    _ = 1 := measure_univ

end SimpleWalk

/-! ### The path law of a random walk -/

section PathLaw

-- the σ-field `𝓖` comes before `m`, so that `m` is the default one
variable {Ω E : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- If `U` is `𝓖`-measurable and `V` is independent of `𝓖`, the translations of the law of `V` give
the conditional probabilities of `U + V` given `𝓖`. -/
private theorem condProb_add_of_indep (h𝓖 : 𝓖 ≤ m) {U V : Ω → E}
    (hU : Measurable[𝓖] U) (hV : Measurable V)
    (h : Indep 𝓖 (MeasurableSpace.comap V inferInstance) P) (κ : Kernel E E) [IsMarkovKernel κ]
    (hκ : ∀ z, κ z = (P.map V).map (z + ·)) {B : Set E} (hB : MeasurableSet B) :
    P⟦(fun ω ↦ U ω + V ω) ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (κ (U ω)).real B := by
  have hUm : Measurable U := hU.mono h𝓖 le_rfl
  refine (Internal.Markov.condProb_ae_eq_iff_map_restrict h𝓖 hU (hUm.add hV) κ).2
    (fun A hA ↦ Measure.ext fun B hB ↦ ?_) hB
  have hprod : ((P.restrict A).map U).prod (P.map V) = (P.restrict A).map fun ω ↦ (U ω, V ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    rw [Measure.map_apply (hUm.prodMk hV) (ha.prod hb), Measure.map_apply hUm ha,
      Measure.map_apply hV hb, Measure.restrict_apply ((hUm.prodMk hV) (ha.prod hb)),
      Measure.restrict_apply (hUm ha),
      ← (Indep_iff _ _ _).1 h _ _ (MeasurableSet.inter (hU ha) hA) ⟨b, hb, rfl⟩]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hS : MeasurableSet ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B) := measurable_add hB
  have h1 := congrArg (fun ν : Measure (E × E) ↦ ν ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B)) hprod
  simp only [Measure.prod_apply hS, Measure.map_apply (hUm.prodMk hV) hS] at h1
  rw [Measure.bind_apply hB κ.aemeasurable, Measure.map_apply (hUm.add hV) hB]
  refine h1.symm.trans (lintegral_congr fun z ↦ ?_)
  rw [hκ, Measure.map_apply (measurable_const_add z) hB]
  rfl

/-- A random walk `Y` started at `i` is a Markov chain: if the kernel `κ` sends every `i` to the law
of `i + Y 1`, the law of the sequence `i + Y n` is the path law of the chain with kernel `κ` started
at `i`. -/
theorem map_const_add_eq_pathKernel [MeasurableSub₂ E] {Y : ℕ → Ω → E} (hY : IsRandomWalk Y P)
    (κ : Kernel E E) [IsMarkovKernel κ] (hκ : ∀ i, κ i = P.map fun ω ↦ i + Y 1 ω) (i : E) :
    P.map (fun ω n ↦ i + Y n ω) = κ.pathKernel i := by
  -- a version of the walk with measurable variables
  have hm := aemeasurable_of_isRandomWalk hY
  let Z : ℕ → Ω → E := fun n ↦ (hm n).mk (Y n)
  have hZm (n : ℕ) : Measurable (Z n) := (hm n).measurable_mk
  have hYZ (n : ℕ) : Y n =ᵐ[P] Z n := (hm n).ae_eq_mk
  have hstep (n : ℕ) : (fun ω ↦ Y (n + 1) ω - Y n ω) =ᵐ[P] fun ω ↦ Z (n + 1) ω - Z n ω := by
    filter_upwards [hYZ n, hYZ (n + 1)] with ω h1 h2
    rw [h1, h2]
  have hZ : IsRandomWalk Z P := by
    refine ⟨?_, hY.iIndepFun_step.congr hstep,
      fun n ↦ identDistrib_congr_ae (hY.identDistrib_step n) (hstep n) (hstep 0)⟩
    filter_upwards [hY.zero_ae, hYZ 0] with ω h1 h2
    rw [← h2, h1]
  have hZF := isRandomWalkFor_induced hZm hZ
  have hT : HasTransitionKernels (fun n ω ↦ i + Z n ω) (Filtration.induced Z hZm)
      (fun s t ↦ κ ^ (t - s)) P := by
    refine (Internal.Markov.hasTransitionKernels_pow_iff κ).2
      ⟨fun n ↦ (hZF.adapted n).const_add i, fun n B hB ↦ ?_⟩
    have hV : Measurable fun ω ↦ Z (n + 1) ω - Z n ω := (hZm (n + 1)).sub (hZm n)
    have hκ' (z : E) : κ z = (P.map fun ω ↦ Z (n + 1) ω - Z n ω).map (z + ·) := by
      have h1 : P.map (fun ω ↦ Z (n + 1) ω - Z n ω) = P.map (Y 1) :=
        (Measure.map_congr (hstep n)).symm.trans (identDistrib_step_one hY n).map_eq
      rw [hκ, h1, AEMeasurable.map_map_of_aemeasurable (measurable_const_add z).aemeasurable (hm 1)]
      rfl
    have h := condProb_add_of_indep ((Filtration.induced Z hZm).le n) ((hZF.adapted n).const_add i) hV
      (hZF.indep_step n) κ hκ' hB
    have e : (fun ω ↦ i + Z n ω + (Z (n + 1) ω - Z n ω)) = fun ω ↦ i + Z (n + 1) ω :=
      funext fun ω ↦ by rw [add_assoc, add_sub_cancel]
    rwa [e] at h
  have h0 : P.map (fun ω ↦ i + Z 0 ω) = Measure.dirac i := by
    have h : (fun ω ↦ i + Z 0 ω) =ᵐ[P] fun _ ↦ i := by
      filter_upwards [hZ.zero_ae] with ω h
      rw [h, add_zero]
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  have hlaw := Internal.Markov.map_path_eq_bind_pathKernel hT
  rw [h0, Measure.dirac_bind (Kernel.measurable _)] at hlaw
  rw [← hlaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 hYZ] with ω h
  funext n
  rw [h n]

end PathLaw

/-! ### The Markov chain on `ℤ` -/

section Chain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], after Lemma 12.13: as a Markov chain on `ℤ`, a simple, symmetric random walk
is null-recurrent. Its transition kernel `κ` sends `i` to the law of `i + Y 1`. Every state is
recurrent, in the sense of Chapter 11, and has an infinite mean recurrence time. -/
theorem isRecurrentState_and_meanReturnTime_eq_top {Y : ℕ → Ω → ℤ}
    (hY : IsSimpleSymmetricWalk (fun n ω ↦ (Y n ω : ℝ)) P) (κ : Kernel ℤ ℤ) [IsMarkovKernel κ]
    (hκ : ∀ i, κ i = P.map fun ω ↦ i + Y 1 ω) (i : ℤ) :
    κ.IsRecurrentState i ∧ κ.meanReturnTime i = ∞ := by
  have hW : IsRandomWalk Y P := isRandomWalk_intCast_iff.1 hY.isRandomWalk
  have hlaw := map_const_add_eq_pathKernel hW κ hκ i
  have hm : AEMeasurable (fun ω n ↦ i + Y n ω) P :=
    AEMeasurable.of_eval fun n ↦ (aemeasurable_of_isRandomWalk hW n).const_add i
  have hτ := measurable_hitTime (measurableSet_singleton i)
  -- the return time to `i` of `i + Y` is the return time to `0` of `Y`
  have e (ω : Ω) : hitTime i (fun n ↦ i + Y n ω) = hitTime 0 fun n ↦ (Y n ω : ℝ) :=
    hitTime_congr fun n ↦ by rw [add_eq_left, Int.cast_eq_zero]
  obtain ⟨h1, h2⟩ := ae_hitTime_lt_top_and_lintegral_eq_top hY
  have hS : MeasurableSet {w : ℕ → ℤ | hitTime i w < ⊤} :=
    hτ (MeasurableSet.of_discrete (s := Set.Iio (⊤ : ℕ∞)))
  have hf : Measurable fun w : ℕ → ℤ ↦ (hitTime i w : ℝ≥0∞) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp hτ
  constructor
  · rw [Kernel.IsRecurrentState, Kernel.hitProb, ← hlaw, Measure.map_apply_of_aemeasurable hm hS,
      ← measure_univ (μ := P)]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1] with ω h
    exact ⟨fun _ ↦ trivial, fun _ ↦ show hitTime i (fun n ↦ i + Y n ω) < ⊤ from (e ω).symm ▸ h⟩
  · rw [Kernel.meanReturnTime, ← hlaw, lintegral_map' hf.aemeasurable hm, ← h2]
    exact lintegral_congr fun ω ↦ congrArg ENat.toENNReal (e ω)

end Chain

end Kallenberg.Internal.RandomWalk
