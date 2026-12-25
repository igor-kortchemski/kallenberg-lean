/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

/-! # Auxiliary results: binary digits and Bernoulli sequences (4.20)

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4.

* Deterministic facts on `Real.digits x 2` and `Real.ofDigits` (base `2`): the digit sequence of
  `Real.ofDigits r` is `r` as soon as `r` has infinitely many zeros, and vanishes eventually when
  `r` is eventually `1`.
* The prefix cylinders `{x ∈ [0, 1] | ∀ i < n, digit i x = k i}` have Lebesgue measure `2⁻¹ ^ n`, so
  the binary digits of a uniform variable are i.i.d. fair bits.
* A sequence of independent variables in a countable space, with one-dimensional probabilities
  bounded by `q < 1`, is eventually constant with probability `0`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace Kallenberg.Internal.Process

/-- The natural number `∑_{i < n} r i * 2 ^ (n - 1 - i)` written in base `2` by the first `n`
digits of `r`. -/
@[expose] def binaryPrefix (r : ℕ → Fin 2) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryPrefix r n + r n

/-- No digit writes the number `0`. -/
@[simp] lemma binaryPrefix_zero (r : ℕ → Fin 2) : binaryPrefix r 0 = 0 := rfl

/-- Appending the digit `r n` doubles the number and adds `r n`. -/
lemma binaryPrefix_succ (r : ℕ → Fin 2) (n : ℕ) :
    binaryPrefix r (n + 1) = 2 * binaryPrefix r n + r n := rfl

/-- The number written by `n` binary digits is `< 2 ^ n`. -/
lemma binaryPrefix_lt (r : ℕ → Fin 2) (n : ℕ) : binaryPrefix r n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (r n).isLt
    rw [binaryPrefix_succ, pow_succ]
    omega

/-- Two digit sequences write the same number with their first `n` digits iff these digits
agree. -/
lemma binaryPrefix_eq_iff {r s : ℕ → Fin 2} {n : ℕ} :
    binaryPrefix r n = binaryPrefix s n ↔ ∀ i < n, r i = s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := (r n).isLt
    have hs := (s n).isLt
    rw [binaryPrefix_succ, binaryPrefix_succ]
    constructor
    · intro h i hi
      have h1 : binaryPrefix r n = binaryPrefix s n := by omega
      have h2 : (r n : ℕ) = s n := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih.1 h1 i hi
      · exact Fin.ext h2
    · intro h
      rw [ih.2 fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

end Kallenberg.Internal.Process

namespace Real

open Kallenberg.Internal.Process

/-- Each digit map `x ↦ Real.digits x b n` is measurable. -/
theorem measurable_digits (b : ℕ) [NeZero b] (n : ℕ) :
    Measurable fun x : ℝ ↦ digits x b n := by
  have h : Measurable fun x : ℝ ↦ ⌊x * (b : ℝ) ^ (n + 1)⌋₊ :=
    (measurable_id.mul_const _).nat_floor
  exact (measurable_from_nat (f := fun k : ℕ ↦ (Fin.ofNat b k : Fin b))).comp h

/-- The value of the `n`-th binary digit as the parity of `⌊x * 2 ^ (n + 1)⌋₊`. -/
theorem val_digits_two (x : ℝ) (n : ℕ) :
    (digits x 2 n : ℕ) = ⌊x * 2 ^ (n + 1)⌋₊ % 2 := by
  simp [digits]

/-- Binary digits and floors: `⌊x * 2 ^ (n + 1)⌋₊ = 2 * ⌊x * 2 ^ n⌋₊ + digits x 2 n`. -/
theorem floor_mul_two_pow_succ (x : ℝ) (n : ℕ) :
    ⌊x * 2 ^ (n + 1)⌋₊ = 2 * ⌊x * 2 ^ n⌋₊ + (digits x 2 n : ℕ) := by
  have h1 : ⌊x * 2 ^ (n + 1)⌋₊ / 2 = ⌊x * 2 ^ n⌋₊ := by
    rw [← Nat.floor_div_natCast (x * 2 ^ (n + 1)) 2]
    congr 1
    push_cast
    ring
  rw [val_digits_two, ← h1, Nat.div_add_mod]

/-- For `x ∈ [0, 1)`, `⌊x * 2 ^ n⌋₊` is the number written by the first `n` binary digits
of `x`. -/
theorem floor_mul_two_pow_eq_binaryPrefix {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    ⌊x * 2 ^ n⌋₊ = binaryPrefix (digits x 2) n := by
  induction n with
  | zero => simpa [Nat.floor_eq_zero] using hx.2
  | succ n ih => rw [floor_mul_two_pow_succ, ih, binaryPrefix_succ]

/-- `2 ^ n` times the sum of the first `n` terms of `ofDigits r` is the number written by the
first `n` digits of `r`. -/
theorem two_pow_mul_sum_ofDigitsTerm (r : ℕ → Fin 2) (n : ℕ) :
    (2 : ℝ) ^ n * ∑ i ∈ Finset.range n, ofDigitsTerm r i = binaryPrefix r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, binaryPrefix_succ]
    have h : (2 : ℝ) ^ (n + 1) * ∑ i ∈ Finset.range n, ofDigitsTerm r i =
        2 * binaryPrefix r n := by
      rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, ih]
    rw [mul_add, h]
    simp only [ofDigitsTerm]
    push_cast
    field_simp

/-- In base `2`, the sequence of ones has value `1`. -/
theorem ofDigits_two_const_one : ofDigits (fun _ : ℕ ↦ (1 : Fin 2)) = 1 :=
  ofDigits_const_last_eq_one 1

/-- In base `2`, a digit sequence with a zero digit has value `< 1`. -/
theorem ofDigits_two_lt_one {r : ℕ → Fin 2} {i : ℕ} (hi : r i = 0) : ofDigits r < 1 := by
  rw [← ofDigits_two_const_one]
  show ∑' n, ofDigitsTerm r n < ∑' n, ofDigitsTerm (fun _ : ℕ ↦ (1 : Fin 2)) n
  refine Summable.tsum_lt_tsum (i := i) (fun n ↦ ?_) ?_ summable_ofDigitsTerm
    summable_ofDigitsTerm
  · simp only [ofDigitsTerm]
    gcongr
    have := (r n).isLt
    have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    exact_mod_cast (show (r n : ℕ) ≤ ((1 : Fin 2) : ℕ) by omega)
  · simp [ofDigitsTerm, hi]

/-- If infinitely many digits of `r` are `0`, then `r` is the binary digit sequence of
`ofDigits r`. -/
theorem digits_two_ofDigits_of_infinite {r : ℕ → Fin 2} (hr : {n | r n = 0}.Infinite) :
    digits (ofDigits r) 2 = r := by
  funext n
  obtain ⟨j, hj0, hj⟩ := hr.exists_gt n
  have hsplit := ofDigits_eq_sum_add_ofDigits r (n + 1)
  have htail : ofDigits (fun i ↦ r (i + (n + 1))) < 1 :=
    ofDigits_two_lt_one (i := j - (n + 1)) (by simpa [Nat.sub_add_cancel hj] using hj0)
  have htail0 := ofDigits_nonneg (fun i ↦ r (i + (n + 1)))
  have hS := two_pow_mul_sum_ofDigitsTerm r (n + 1)
  have hx : ofDigits r * 2 ^ (n + 1) =
      binaryPrefix r (n + 1) + ofDigits (fun i ↦ r (i + (n + 1))) := by
    rw [← hS, hsplit]
    push_cast
    field_simp
  have hfloor : ⌊ofDigits r * 2 ^ (n + 1)⌋₊ = binaryPrefix r (n + 1) := by
    rw [Nat.floor_eq_iff (mul_nonneg (ofDigits_nonneg r) (by positivity)), hx]
    constructor <;> linarith
  apply Fin.ext
  rw [val_digits_two, hfloor, binaryPrefix_succ]
  have := (r n).isLt
  omega

/-- If the digits of `r` are all `1` from `N` on, then the binary digit sequence of `ofDigits r`
vanishes from `N` on (terminating expansion of a dyadic rational). -/
theorem digits_two_ofDigits_eq_zero {r : ℕ → Fin 2} {N : ℕ} (hN : ∀ n, N ≤ n → r n = 1)
    {n : ℕ} (hn : N ≤ n) : digits (ofDigits r) 2 n = 0 := by
  have hsplit := ofDigits_eq_sum_add_ofDigits r N
  have htail : ofDigits (fun i ↦ r (i + N)) = 1 := by
    have h1 : (fun i ↦ r (i + N)) = fun _ ↦ (1 : Fin 2) :=
      funext fun i ↦ hN _ (Nat.le_add_left N i)
    rw [h1, ofDigits_two_const_one]
  have hS := two_pow_mul_sum_ofDigitsTerm r N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hx : ofDigits r * 2 ^ (N + m + 1) =
      ((2 * ((binaryPrefix r N + 1) * 2 ^ m) : ℕ) : ℝ) := by
    rw [hsplit, htail]
    push_cast
    rw [← hS]
    field_simp
    ring
  apply Fin.ext
  rw [val_digits_two, hx, Nat.floor_natCast, Nat.mul_mod_right]
  rfl

/-- The binary digit sequence of `1` (Mathlib's convention) is `0`. -/
theorem digits_two_one (n : ℕ) : digits 1 2 n = 0 := by
  have h := digits_two_ofDigits_eq_zero (r := fun _ ↦ (1 : Fin 2)) (N := 0) (fun _ _ ↦ rfl)
    (Nat.zero_le n)
  rwa [ofDigits_two_const_one] at h

/-- Deterministic bridge between binary expansions: if `r` or the binary digit sequence of
`ofDigits r` is not eventually constant, then `r` is the binary digit sequence of
`ofDigits r`. -/
theorem digits_two_ofDigits_eq_of_not_eventuallyConst {r : ℕ → Fin 2}
    (hnc : ¬ EventuallyConst r atTop ∨ ¬ EventuallyConst (digits (ofDigits r) 2) atTop) :
    digits (ofDigits r) 2 = r := by
  by_cases h : {n | r n = 0}.Infinite
  · exact digits_two_ofDigits_of_infinite h
  · exfalso
    obtain ⟨M, hM⟩ := (Set.not_infinite.mp h).bddAbove
    have hN : ∀ n, M + 1 ≤ n → r n = 1 := by
      intro n hn
      have h0 : r n ≠ 0 := fun h0 ↦ by
        have : n ≤ M := hM h0
        omega
      revert h0
      generalize r n = a
      fin_cases a <;> simp
    rcases hnc with h1 | h1
    · exact h1 (eventuallyConst_atTop.2 ⟨M + 1, fun j hj ↦ (hN j hj).trans (hN _ le_rfl).symm⟩)
    · exact h1 (eventuallyConst_atTop.2 ⟨M + 1, fun j hj ↦
        (digits_two_ofDigits_eq_zero hN hj).trans (digits_two_ofDigits_eq_zero hN le_rfl).symm⟩)

end Real

namespace MeasureTheory.Measure

/-- The prefix cylinder `{r | ∀ i < n, r i = k i}` as a box. -/
lemma setOf_forall_lt_eq_pi {X : Type*} (n : ℕ) (k : ℕ → X) :
    {r : ℕ → X | ∀ i < n, r i = k i} = Set.pi (Finset.range n : Set ℕ) fun i ↦ {k i} := by
  ext r
  simp

/-- Prefix cylinders are measurable. -/
lemma measurableSet_setOf_forall_lt_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (n : ℕ) (k : ℕ → X) :
    MeasurableSet {r : ℕ → X | ∀ i < n, r i = k i} := by
  rw [setOf_forall_lt_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ measurableSet_singleton _

/-- Two finite measures on `ℕ → X`, with `X` countable with measurable singletons, which agree
on all prefix cylinders `{r | ∀ i < n, r i = k i}` are equal. -/
theorem ext_of_forall_lt_eq {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [Nonempty X] {μ ν : Measure (ℕ → X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n (k : ℕ → X), μ {r | ∀ i < n, r i = k i} = ν {r | ∀ i < n, r i = k i}) :
    μ = ν := by
  classical
  have hrange : ∀ n, μ.map (Finset.range n).restrict = ν.map (Finset.range n).restrict := by
    intro n
    refine Measure.ext_of_singleton fun k' ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ → X, ∀ i (hi : i ∈ Finset.range n), k i = k' ⟨i, hi⟩ :=
      ⟨fun i ↦ if hi : i ∈ Finset.range n then k' ⟨i, hi⟩ else Classical.arbitrary X,
        fun i hi ↦ by simp [hi]⟩
    have hset : (Finset.range n).restrict (π := fun _ ↦ X) ⁻¹' {k'} =
        {r : ℕ → X | ∀ i < n, r i = k i} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hr i hi
        rw [hk i (Finset.mem_range.2 hi), ← hr]
        rfl
      · intro hr
        funext ⟨i, hi⟩
        rw [← hk i hi]
        exact hr i (Finset.mem_range.1 hi)
    rw [map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
      map_apply (Finset.measurable_restrict _) (measurableSet_singleton _), hset, h]
  have hμ : IsProjectiveLimit μ (fun J : Finset ℕ ↦ μ.map J.restrict) := fun _ ↦ rfl
  have hν : IsProjectiveLimit ν (fun J : Finset ℕ ↦ μ.map J.restrict) := by
    intro J
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range J
    simp only
    rw [← Finset.restrict₂_comp_restrict hn, ← map_map (Finset.measurable_restrict₂ hn)
      (Finset.measurable_restrict _), ← map_map (Finset.measurable_restrict₂ hn)
      (Finset.measurable_restrict _), hrange]
  exact hμ.unique hν

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- A sequence of independent random variables in a countable space, whose one-dimensional
probabilities `P {η n = c}` are bounded by `q < 1`, is eventually constant with probability
`0`. -/
theorem measure_setOf_eventuallyConst_eq_zero_of_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] {P : Measure Ω}
    {η : ℕ → Ω → β} (hind : iIndepFun η P) {q : ℝ≥0∞} (hq : q < 1)
    (hle : ∀ n c, P {ω | η n ω = c} ≤ q) :
    P {ω | EventuallyConst (fun n ↦ η n ω) atTop} = 0 := by
  have hsub : {ω | EventuallyConst (fun n ↦ η n ω) atTop} ⊆
      ⋃ N, ⋃ c, {ω | ∀ n, N ≤ n → η n ω = c} := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventuallyConst_atTop.1 hω
    exact Set.mem_iUnion₂.2 ⟨N, η N ω, hN⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ measure_iUnion_null fun c ↦ ?_)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    fun m ↦ ?_) bot_le
  calc P {ω | ∀ n, N ≤ n → η n ω = c}
      ≤ P (⋂ i ∈ Finset.Ico N (N + m), η i ⁻¹' {c}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_Ico]
        exact fun i hi ↦ hω i hi.1
    _ = ∏ i ∈ Finset.Ico N (N + m), P (η i ⁻¹' {c}) :=
        hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_singleton c
    _ ≤ q ^ m := by
        refine (Finset.prod_le_pow_card _ _ _ fun i _ ↦ hle i c).trans_eq ?_
        simp

end ProbabilityTheory

namespace unitInterval

open Kallenberg.Internal.Process

/-- The binary digit map of `[0, 1]` is measurable. -/
theorem measurable_digits_two : Measurable fun (x : I) (n : ℕ) ↦ Real.digits (x : ℝ) 2 n :=
  Measurable.of_eval fun n ↦ (Real.measurable_digits 2 n).comp measurable_subtype_coe

/-- The set of `x ∈ [0, 1]` whose first `n` binary digits are `k 0, …, k (n - 1)` has Lebesgue
measure `2⁻¹ ^ n`. -/
theorem volume_setOf_digits_two_eq (n : ℕ) (k : ℕ → Fin 2) :
    volume {x : I | ∀ i < n, Real.digits (x : ℝ) 2 i = k i} = 2⁻¹ ^ n := by
  have hN : binaryPrefix k n + 1 ≤ 2 ^ n := binaryPrefix_lt k n
  have ha : (0 : ℝ) ≤ binaryPrefix k n / 2 ^ n := by positivity
  have hb : ((binaryPrefix k n : ℝ) + 1) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hN
  have hset : {x : I | ∀ i < n, Real.digits (x : ℝ) 2 i = k i} \ {1} =
      (Subtype.val ⁻¹' Set.Ico ((binaryPrefix k n : ℝ) / 2 ^ n)
        (((binaryPrefix k n : ℝ) + 1) / 2 ^ n)) \ {1} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_left fun hx1 ↦ ?_
    have hx : (x : ℝ) ∈ Set.Ico 0 1 :=
      ⟨x.2.1, lt_of_le_of_ne x.2.2 fun h ↦ hx1 (Subtype.ext h)⟩
    rw [← @binaryPrefix_eq_iff (Real.digits (x : ℝ) 2) k n,
      ← Real.floor_mul_two_pow_eq_binaryPrefix hx,
      Nat.floor_eq_iff (mul_nonneg hx.1 (by positivity)), Set.mem_Ico,
      div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  have hvol : volume (Subtype.val ⁻¹' Set.Ico ((binaryPrefix k n : ℝ) / 2 ^ n)
        (((binaryPrefix k n : ℝ) + 1) / 2 ^ n) : Set I) = 2⁻¹ ^ n := by
    rw [measurePreserving_coe.measure_preimage measurableSet_Ico.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
      Real.volume_Ico,
      show ((binaryPrefix k n : ℝ) + 1) / 2 ^ n - binaryPrefix k n / 2 ^ n = (2⁻¹ : ℝ) ^ n by
        rw [div_sub_div_same, add_sub_cancel_left, one_div, inv_pow],
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have h1 : volume ({1} : Set I) = 0 := measure_singleton _
  rw [← measure_sdiff_null h1, hset, measure_sdiff_null h1, hvol]

/-- Under Lebesgue measure on `[0, 1]`, the binary digits are independent fair bits: their joint
law is the infinite product of uniform laws on `Fin 2`. -/
theorem map_digits_two_volume :
    (volume : Measure I).map (fun (x : I) (n : ℕ) ↦ Real.digits (x : ℝ) 2 n) =
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 2)) := by
  refine Measure.ext_of_forall_lt_eq fun n k ↦ ?_
  have hpre : (fun (x : I) (n : ℕ) ↦ Real.digits (x : ℝ) 2 n) ⁻¹'
      {r : ℕ → Fin 2 | ∀ i < n, r i = k i} =
      {x : I | ∀ i < n, Real.digits (x : ℝ) 2 i = k i} := rfl
  rw [Measure.map_apply measurable_digits_two (Measure.measurableSet_setOf_forall_lt_eq n k),
    hpre, volume_setOf_digits_two_eq, Measure.setOf_forall_lt_eq_pi,
    Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton _)]
  simp [uniformOn_univ]

/-- Lebesgue-almost every `x ∈ [0, 1]` differs from `1`. -/
theorem ae_coe_ne_one : ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) ≠ 1 := by
  rw [ae_iff]
  have : {x : I | ¬ (x : ℝ) ≠ 1} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by subst h; rfl⟩
  rw [this]
  exact measure_singleton _

end unitInterval

namespace Kallenberg.Internal.Process

/-- [kallenberg2021], Lemma 4.20, with Mathlib's binary digits `Real.digits x 2`: a random
variable `ξ` in `[0, 1]` is uniform iff its binary digits are independent fair bits. -/
theorem hasLaw_volume_iff_digits_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → I} (hξ : Measurable ξ) :
    HasLaw ξ volume P ↔
      iIndepFun (fun n ω ↦ Real.digits (ξ ω : ℝ) 2 n) P ∧
        ∀ n, P {ω | Real.digits (ξ ω : ℝ) 2 n = 1} = 1 / 2 ∧
          P {ω | Real.digits (ξ ω : ℝ) 2 n = 0} = 1 / 2 := by
  have hν : ∀ a : Fin 2, uniformOn (Set.univ : Set (Fin 2)) {a} = 1 / 2 := fun a ↦ by
    simp [uniformOn_univ]
  have hDm := unitInterval.measurable_digits_two
  have hD := unitInterval.map_digits_two_volume
  have hηm : ∀ n, Measurable fun ω ↦ Real.digits (ξ ω : ℝ) 2 n :=
    fun n ↦ (Real.measurable_digits 2 n).comp (measurable_subtype_coe.comp hξ)
  have hjm : Measurable fun ω n ↦ Real.digits (ξ ω : ℝ) 2 n := Measurable.of_eval hηm
  have hcomp : (fun ω n ↦ Real.digits (ξ ω : ℝ) 2 n) =
      (fun (x : I) (n : ℕ) ↦ Real.digits (x : ℝ) 2 n) ∘ ξ := rfl
  constructor
  · intro hlaw
    have hjoint : P.map (fun ω n ↦ Real.digits (ξ ω : ℝ) 2 n) =
        Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 2)) := by
      rw [hcomp, ← Measure.map_map hDm hξ, hlaw.map_eq, hD]
    have hmarg : ∀ n, P.map (fun ω ↦ Real.digits (ξ ω : ℝ) 2 n) =
        uniformOn (Set.univ : Set (Fin 2)) := by
      intro n
      have h : (fun ω ↦ Real.digits (ξ ω : ℝ) 2 n) =
          (fun r : ℕ → Fin 2 ↦ r n) ∘ fun ω n ↦ Real.digits (ξ ω : ℝ) 2 n := rfl
      rw [h, ← Measure.map_map (measurable_pi_apply n) hjm, hjoint,
        Measure.infinitePi_map_eval _ n]
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hηm).2 ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · rw [hjoint]
      exact congrArg _ (funext fun i ↦ (hmarg i).symm)
    · calc P {ω | Real.digits (ξ ω : ℝ) 2 n = 1}
          = P.map (fun ω ↦ Real.digits (ξ ω : ℝ) 2 n) {1} :=
            (Measure.map_apply (hηm n) (measurableSet_singleton _)).symm
        _ = 1 / 2 := by rw [hmarg n, hν]
    · calc P {ω | Real.digits (ξ ω : ℝ) 2 n = 0}
          = P.map (fun ω ↦ Real.digits (ξ ω : ℝ) 2 n) {0} :=
            (Measure.map_apply (hηm n) (measurableSet_singleton _)).symm
        _ = 1 / 2 := by rw [hmarg n, hν]
  · rintro ⟨hind, hfair⟩
    have hmarg : ∀ n, P.map (fun ω ↦ Real.digits (ξ ω : ℝ) 2 n) =
        uniformOn (Set.univ : Set (Fin 2)) := by
      intro n
      refine Measure.ext_of_singleton fun a ↦ ?_
      rw [Measure.map_apply (hηm n) (measurableSet_singleton _), hν]
      fin_cases a
      · exact (hfair n).2
      · exact (hfair n).1
    have hjoint : P.map (fun ω n ↦ Real.digits (ξ ω : ℝ) 2 n) =
        Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 2)) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hηm).1 hind]
      exact congrArg _ (funext hmarg)
    have hnull : P {ω | EventuallyConst (fun n ↦ Real.digits (ξ ω : ℝ) 2 n) atTop} = 0 := by
      refine measure_setOf_eventuallyConst_eq_zero_of_le hind (q := 2⁻¹)
        ENNReal.one_half_lt_one fun n c ↦ ?_
      fin_cases c
      · exact ((hfair n).2.trans (one_div 2)).le
      · exact ((hfair n).1.trans (one_div 2)).le
    have hae : ∀ᵐ ω ∂P, (ξ ω : ℝ) ≠ 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hnull
      have h1 : (ξ ω : ℝ) = 1 := not_not.1 hω
      show EventuallyConst (fun n ↦ Real.digits (ξ ω : ℝ) 2 n) atTop
      rw [h1]
      exact (EventuallyConst.const (0 : Fin 2)).congr
        (Eventually.of_forall fun n ↦ (Real.digits_two_one n).symm)
    let F : (ℕ → Fin 2) → I := fun r ↦
      ⟨Real.ofDigits r, Real.ofDigits_nonneg r, Real.ofDigits_le_one r⟩
    have hFm : Measurable F := (Real.continuous_ofDigits.subtype_mk
      fun r ↦ ⟨Real.ofDigits_nonneg r, Real.ofDigits_le_one r⟩).measurable
    have hFD : ∀ x : I, (x : ℝ) ≠ 1 → F (fun n ↦ Real.digits (x : ℝ) 2 n) = x := fun x hx ↦
      Subtype.ext (Real.ofDigits_digits (by norm_num) ⟨x.2.1, lt_of_le_of_ne x.2.2 hx⟩)
    have hvol : (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 2))).map F =
        (volume : Measure I) := by
      rw [← hD, Measure.map_map hFm hDm]
      calc (volume : Measure I).map (F ∘ fun (x : I) (n : ℕ) ↦ Real.digits (x : ℝ) 2 n)
          = (volume : Measure I).map id :=
            Measure.map_congr (unitInterval.ae_coe_ne_one.mono fun x hx ↦ hFD x hx)
        _ = volume := Measure.map_id
    refine ⟨hξ.aemeasurable, ?_⟩
    rw [← hvol, ← hjoint, Measure.map_map hFm hjm]
    exact Measure.map_congr (hae.mono fun ω hω ↦ (hFD (ξ ω) hω).symm)

end Kallenberg.Internal.Process
