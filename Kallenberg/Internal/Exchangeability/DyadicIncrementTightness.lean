/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Auxiliary results: tightness of the sums of squared dyadic increments

Let `X` be a process on `[0, 1]` with exchangeable increments, in a real inner product space, and
let `Q_n` be the sum of the squared norms of its `2 ^ n` dyadic increments. The laws of the `Q_n`
are tight, with an explicit tail bound that is uniform in `n` and does not depend on the dimension.

The proof compares `Q_n` with `H = 2 X_{1/2} - X_1 - X_0`, the difference between the sums of the
increments over the two halves of `[0, 1]`. By exchangeability, `H` keeps its law if one shifts the
second half cyclically and then exchanges some of the pairs of increments. The average over these
finitely many permutations is estimated for fixed values of the increments, by a second moment
bound. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Averages over signs -/

section Signs

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_pow_four_add_add_norm_pow_four_neg_add_le (x y : E) :
    ‖x + y‖ ^ 4 + ‖-x + y‖ ^ 4 ≤ 2 * (‖y‖ ^ 4 + 6 * (‖y‖ ^ 2 * ‖x‖ ^ 2) + ‖x‖ ^ 4) := by
  have h1 : ‖x + y‖ ^ 4 = (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by rw [← norm_add_sq_real]; ring
  have h2 : ‖-x + y‖ ^ 4 = (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by
    have := norm_add_sq_real (-x) y
    rw [inner_neg_left, norm_neg] at this
    rw [show ‖-x + y‖ ^ 4 = (‖-x + y‖ ^ 2) ^ 2 by ring, this]
    ring
  have h3 : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [h1, h2]
  nlinarith

variable [DecidableEq ι]

omit [InnerProductSpace ℝ E] in
private lemma sum_sign_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (t : Finset ι) (D : ι → E) :
    (∑ i ∈ insert a s, if i ∈ insert a t then D i else -D i) = D a + ∑ i ∈ s, if i ∈ t then D i else -D i := by
  rw [Finset.sum_insert ha, ite_eq_left (Finset.mem_insert_self a t)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
  simp [Finset.mem_insert, hia]

omit [InnerProductSpace ℝ E] in
private lemma sum_sign_insert_of_subset {a : ι} {s : Finset ι} (ha : a ∉ s) {t : Finset ι} (ht : t ⊆ s) (D : ι → E) :
    (∑ i ∈ insert a s, if i ∈ t then D i else -D i) = -D a + ∑ i ∈ s, if i ∈ t then D i else -D i := by
  rw [Finset.sum_insert ha, ite_eq_right fun h ↦ ha (ht h)]

/-- The second moment of a sum with independent uniform signs. -/
private lemma sum_powerset_norm_sq (D : ι → E) (s : Finset ι) :
    ∑ t ∈ s.powerset, ‖∑ i ∈ s, if i ∈ t then D i else -D i‖ ^ 2 = 2 ^ s.card * ∑ i ∈ s, ‖D i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have h : ∀ t ∈ s.powerset, ‖∑ i ∈ insert a s, if i ∈ t then D i else -D i‖ ^ 2 +
        ‖∑ i ∈ insert a s, if i ∈ insert a t then D i else -D i‖ ^ 2 =
        2 * ‖∑ i ∈ s, if i ∈ t then D i else -D i‖ ^ 2 + 2 * ‖D a‖ ^ 2 := by
      intro t ht
      rw [sum_sign_insert ha, sum_sign_insert_of_subset ha (Finset.mem_powerset.1 ht), add_comm, add_comm (D a), neg_add_eq_sub]
      linear_combination parallelogram_law_with_norm ℝ (∑ i ∈ s, if i ∈ t then D i else -D i) (D a)
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_powerset,
      Finset.card_insert_of_notMem ha, Finset.sum_insert ha, nsmul_eq_mul]
    push_cast
    ring

/-- The fourth moment of a sum with independent uniform signs. -/
private lemma sum_powerset_norm_pow_four_le (D : ι → E) (s : Finset ι) :
    ∑ t ∈ s.powerset, ‖∑ i ∈ s, if i ∈ t then D i else -D i‖ ^ 4 ≤ 3 * 2 ^ s.card * (∑ i ∈ s, ‖D i‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have h : ∀ t ∈ s.powerset, ‖∑ i ∈ insert a s, if i ∈ t then D i else -D i‖ ^ 4 +
        ‖∑ i ∈ insert a s, if i ∈ insert a t then D i else -D i‖ ^ 4 ≤
        2 * ‖∑ i ∈ s, if i ∈ t then D i else -D i‖ ^ 4 +
          12 * ‖D a‖ ^ 2 * ‖∑ i ∈ s, if i ∈ t then D i else -D i‖ ^ 2 + 2 * ‖D a‖ ^ 4 := by
      intro t ht
      rw [sum_sign_insert ha, sum_sign_insert_of_subset ha (Finset.mem_powerset.1 ht), add_comm]
      refine (norm_pow_four_add_add_norm_pow_four_neg_add_le _ _).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_powerset_norm_sq, Finset.sum_const,
      Finset.card_powerset, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, nsmul_eq_mul]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ s.card * ‖D a‖ ^ 4 := by positivity
    rw [pow_succ 2 s.card]
    nlinarith

end Signs

/-! ### Average over the shifts and the signs -/

section Average

variable {K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype K]

private lemma sum_sum_norm_sub_sq (a b : K → E) :
    ∑ i, ∑ j, ‖a i - b j‖ ^ 2 =
      Fintype.card K * (∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) - 2 * ⟪∑ i, a i, ∑ j, b j⟫ := by
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← sum_inner,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

omit [InnerProductSpace ℝ E] in
private lemma sum_sum_norm_sub_shift_sq [AddGroup K] (a b : K → E) :
    ∑ k, ∑ i, ‖a i - b (i + k)‖ ^ 2 = ∑ i, ∑ j, ‖a i - b j‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp (Equiv.addLeft i) fun j ↦ ‖a i - b j‖ ^ 2

private lemma sum_norm_sub_shift_sq_le [AddGroup K] (a b : K → E) (k : K) :
    ∑ i, ‖a i - b (i + k)‖ ^ 2 ≤ 2 * (∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) := by
  rw [← Equiv.sum_comp (Equiv.addRight k) fun j ↦ ‖b j‖ ^ 2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := parallelogram_law_with_norm ℝ (a i) (b (i + k))
  simp only [Equiv.coe_addRight]
  nlinarith [mul_self_nonneg ‖a i + b (i + k)‖]

open Classical in
/-- For centered values `(a, b)`, a proportion at least `1 / 21` of the shifts and of the signs
gives a large squared norm. -/
private lemma card_le_of_sum_eq_zero [AddGroup K] (a b : K → E) (h0 : ∑ i, a i + ∑ i, b i = 0)
    (hR : 0 < ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) :
    Fintype.card (K × Finset K) ≤ 21 * (Finset.univ.filter fun p : K × Finset K ↦ (∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) / 2 <
      ‖∑ i, if i ∈ p.2 then a i - b (i + p.1) else -(a i - b (i + p.1))‖ ^ 2).card := by
  set R := ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 with hRdef
  set y : K × Finset K → ℝ := fun p ↦ ‖∑ i, if i ∈ p.2 then a i - b (i + p.1) else -(a i - b (i + p.1))‖ ^ 2 with hy
  set V : K → ℝ := fun k ↦ ∑ i, ‖a i - b (i + k)‖ ^ 2 with hV
  set h : ℝ := (Fintype.card K : ℝ)
  set c : ℝ := 2 ^ Fintype.card K
  have hc0 : 0 < c := by positivity
  have hV0 : ∀ k, 0 ≤ V k := fun k ↦ Finset.sum_nonneg fun i _ ↦ by positivity
  have hV2 : ∀ k, V k ≤ 2 * R := fun k ↦ sum_norm_sub_shift_sq_le a b k
  have hT : h * R ≤ ∑ k, V k := by
    rw [hV, sum_sum_norm_sub_shift_sq, sum_sum_norm_sub_sq, eq_neg_of_add_eq_zero_right h0, inner_neg_right,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖∑ i, a i‖]
  have hsum1 : ∑ p, y p = c * ∑ k, V k := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := sum_powerset_norm_sq (fun i ↦ a i - b (i + k)) Finset.univ
    rwa [Finset.powerset_univ, Finset.card_univ] at this
  have hsum2 : ∑ p, y p ^ 2 ≤ 6 * c * R * ∑ k, V k := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have := sum_powerset_norm_pow_four_le (fun i ↦ a i - b (i + k)) Finset.univ
    rw [Finset.powerset_univ, Finset.card_univ] at this
    have h4 : ∑ t, y (k, t) ^ 2 ≤ 3 * c * V k ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)) this
      rw [hy]
      ring
    refine h4.trans ?_
    have h5 : V k ^ 2 ≤ 2 * R * V k := by nlinarith [hV0 k, hV2 k]
    nlinarith
  have hcard : (Fintype.card (K × Finset K) : ℝ) = h * c := by
    rw [Fintype.card_prod, Fintype.card_finset]
    push_cast
    rfl
  -- the pointwise inequality behind the second moment bound
  have hpt : ∀ p, 22 * R * y p - y p ^ 2 - 43 / 4 * R ^ 2 ≤ if R / 2 < y p then 441 / 4 * R ^ 2 else 0 := by
    intro p
    split_ifs with hp
    · nlinarith [sq_nonneg (y p - 11 * R)]
    · have h1 : 0 ≤ R / 2 - y p := by linarith
      have h2 : 0 ≤ 43 / 2 * R - y p := by linarith
      nlinarith [mul_nonneg h1 h2]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hsum1] at hsum
  have hfin : (h * c) * R ^ 2 ≤ (21 * (Finset.univ.filter fun p ↦ R / 2 < y p).card : ℝ) * R ^ 2 := by
    have h6 : c * R * (h * R) ≤ c * R * ∑ k, V k := by gcongr
    nlinarith
  have := le_of_mul_le_mul_right hfin (by positivity)
  rw [← hcard] at this
  exact_mod_cast this

end Average

/-! ### Exchangeable families indexed by two halves -/

section Halves

variable {Ω K E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If every point of `A` is in a proportion at least `1 / c` of the events `B g`, which have the
same measure `p`, then `P A ≤ c p`. -/
private lemma measure_le_mul_of_card_le {G : Type*} [Fintype G] [Nonempty G] {A : Set Ω} {B : G → Set Ω}
    (hB : ∀ g, NullMeasurableSet (B g) P) {p : ℝ≥0∞} (hp : ∀ g, P (B g) = p) {c : ℝ≥0∞}
    (h : ∀ ω ∈ A, (Fintype.card G : ℝ≥0∞) ≤ c * ∑ g, (B g).indicator 1 ω) : P A ≤ c * p := by
  have hmeas : ∀ g, AEMeasurable ((B g).indicator (1 : Ω → ℝ≥0∞)) P := fun g ↦ aemeasurable_one.indicator₀ (hB g)
  have hsum : AEMeasurable (fun ω ↦ ∑ g, (B g).indicator (1 : Ω → ℝ≥0∞) ω) P := Finset.aemeasurable_fun_sum _ fun g _ ↦ hmeas g
  have h1 : (Fintype.card G : ℝ≥0∞) * P A ≤ Fintype.card G * (c * p) := by
    calc (Fintype.card G : ℝ≥0∞) * P A
        ≤ Fintype.card G * P {ω | (Fintype.card G : ℝ≥0∞) ≤ c * ∑ g, (B g).indicator 1 ω} := by gcongr; exact h
      _ ≤ ∫⁻ ω, c * ∑ g, (B g).indicator 1 ω ∂P := mul_meas_ge_le_lintegral₀ (hsum.const_mul c) _
      _ = c * ∑ g, P (B g) := by
        rw [lintegral_const_mul'' c hsum, lintegral_finsetSum' _ fun g _ ↦ hmeas g]
        congr 1
        exact Finset.sum_congr rfl fun g _ ↦ lintegral_indicator_one₀ (hB g)
      _ = Fintype.card G * (c * p) := by
        simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hG0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 := mul_le_mul_right h1 (Fintype.card G : ℝ≥0∞)⁻¹
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hG0 (ENNReal.natCast_ne_top _), one_mul] using h2

variable [NormedAddCommGroup E]

/-- A shift of the second half, followed by exchanges of pairs, as a permutation of the indices. -/
private lemma exists_perm_sum_sub [Fintype K] [AddGroup K] [DecidableEq K] (k : K) (A : Finset K) :
    ∃ π : Equiv.Perm (K ⊕ K), ∀ x : K ⊕ K → E, ∑ i, (x (π (Sum.inl i)) - x (π (Sum.inr i))) =
      ∑ i, if i ∈ A then x (Sum.inl i) - x (Sum.inr (i + k)) else -(x (Sum.inl i) - x (Sum.inr (i + k))) := by
  let f : K ⊕ K → K ⊕ K := Sum.elim (fun i ↦ if i ∈ A then Sum.inl i else Sum.inr i) fun i ↦ if i ∈ A then Sum.inr i else Sum.inl i
  have hf : Function.Involutive f := by
    rintro (i | i) <;> by_cases hi : i ∈ A <;> simp [f, hi]
  refine ⟨hf.toPerm.trans (Equiv.sumCongr (Equiv.refl K) (Equiv.addRight k)), fun x ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
  by_cases hi : i ∈ A <;> simp [f, hi]

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma measure_centered_gt_le [Fintype K] [AddGroup K] {ξ : K ⊕ K → Ω → E} (hξ : IsExchangeable ξ P) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | 2 * r < ∑ j, ‖ξ j ω - (Fintype.card (K ⊕ K) : ℝ)⁻¹ • ∑ i, ξ i ω‖ ^ 2} ≤
      21 * P {ω | r < ‖∑ i, (ξ (Sum.inl i) ω - ξ (Sum.inr i) ω)‖ ^ 2} := by
  classical
  let Φ : (K ⊕ K → E) → ℝ := fun x ↦ ‖∑ i, (x (Sum.inl i) - x (Sum.inr i))‖ ^ 2
  have hΦ : Measurable Φ := by fun_prop
  choose π hπ using fun p : K × Finset K ↦ exists_perm_sum_sub (E := E) p.1 p.2
  have hid : ∀ p, IdentDistrib (fun ω i ↦ ξ (π p i) ω) (fun ω i ↦ ξ i ω) P P := fun p ↦
    hξ _ ⟨π p, rfl⟩ _ ⟨Equiv.refl _, rfl⟩
  refine measure_le_mul_of_card_le (B := fun p : K × Finset K ↦ {ω | r < Φ fun i ↦ ξ (π p i) ω}) (fun p ↦ ?_) (fun p ↦ ?_) fun ω hω ↦ ?_
  · exact (hΦ.comp_aemeasurable (hid p).aemeasurable_fst).nullMeasurable measurableSet_Ioi
  · exact ((hid p).comp hΦ).measure_mem_eq measurableSet_Ioi
  · set c := (Fintype.card (K ⊕ K) : ℝ)⁻¹ • ∑ i, ξ i ω with hc
    have hω' : 2 * r < ∑ i, ‖ξ (Sum.inl i) ω - c‖ ^ 2 + ∑ i, ‖ξ (Sum.inr i) ω - c‖ ^ 2 := by
      rw [← Fintype.sum_sum_type fun j ↦ ‖ξ j ω - c‖ ^ 2]
      exact hω
    have h0 : ∑ i, (ξ (Sum.inl i) ω - c) + ∑ i, (ξ (Sum.inr i) ω - c) = 0 := by
      have hne : (Fintype.card (K ⊕ K) : ℝ) ≠ 0 := by
        have : Nonempty (K ⊕ K) := ⟨Sum.inl 0⟩
        exact_mod_cast Fintype.card_ne_zero
      rw [← Fintype.sum_sum_type fun j ↦ ξ j ω - c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        hc, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]
    have hcard := card_le_of_sum_eq_zero _ _ h0 (by linarith)
    have hle : (Finset.univ.filter fun p : K × Finset K ↦
        (∑ i, ‖ξ (Sum.inl i) ω - c‖ ^ 2 + ∑ i, ‖ξ (Sum.inr i) ω - c‖ ^ 2) / 2 <
          ‖∑ i, if i ∈ p.2 then ξ (Sum.inl i) ω - c - (ξ (Sum.inr (i + p.1)) ω - c)
            else -(ξ (Sum.inl i) ω - c - (ξ (Sum.inr (i + p.1)) ω - c))‖ ^ 2).card ≤
        (Finset.univ.filter fun p : K × Finset K ↦ r < Φ fun i ↦ ξ (π p i) ω).card := by
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_sub_sub_cancel_right] at hp ⊢
      have h3 : Φ (fun i ↦ ξ (π p i) ω) = ‖∑ i, if i ∈ p.2 then ξ (Sum.inl i) ω - ξ (Sum.inr (i + p.1)) ω
            else -(ξ (Sum.inl i) ω - ξ (Sum.inr (i + p.1)) ω)‖ ^ 2 := by
        rw [← hπ p fun i ↦ ξ i ω]
      rw [h3]
      linarith
    have hind : ∑ p : K × Finset K, {ω | r < Φ fun i ↦ ξ (π p i) ω}.indicator (1 : Ω → ℝ≥0∞) ω =
        (Finset.univ.filter fun p : K × Finset K ↦ r < Φ fun i ↦ ξ (π p i) ω).card := by
      simp [Set.indicator_apply, Finset.sum_boole]
    rw [hind]
    exact_mod_cast hcard.trans (Nat.mul_le_mul_left 21 hle)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The decomposition of a sum of squares around the mean. -/
private lemma sum_norm_sq_eq_centered_add {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → E) :
    ∑ j, ‖x j‖ ^ 2 = ∑ j, ‖x j - (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, x i‖ ^ 2 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- Tail bound for the sum of the squared norms of an exchangeable family `ξ`, indexed by two copies
of the same finite set `K`: it is controlled by the sum of the family and by the difference of the
sums over the two halves, with a constant that does not depend on `K`. -/
theorem measure_sum_norm_sq_gt_le_of_isExchangeable [Fintype K] [Nonempty K] {ξ : K ⊕ K → Ω → E} (hξ : IsExchangeable ξ P) {r : ℝ}
    (hr : 0 ≤ r) :
    P {ω | 3 * r < ∑ j, ‖ξ j ω‖ ^ 2} ≤
      21 * P {ω | r < ‖∑ i, ξ (Sum.inl i) ω - ∑ i, ξ (Sum.inr i) ω‖ ^ 2} + P {ω | r < ‖∑ j, ξ j ω‖ ^ 2} := by
  have : NeZero (Fintype.card K) := ⟨Fintype.card_ne_zero⟩
  let _ : AddGroup K := (Fintype.equivFin K).addGroup
  simp_rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add_left (measure_centered_gt_le hξ hr) _)
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hω
  have h1 : (Fintype.card (K ⊕ K) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have h2 : (Fintype.card (K ⊕ K) : ℝ)⁻¹ * ‖∑ i, ξ i ω‖ ^ 2 ≤ 1 * ‖∑ i, ξ i ω‖ ^ 2 := by gcongr
  rw [sum_norm_sq_eq_centered_add fun j ↦ ξ j ω] at hω
  linarith [hcon.1, hcon.2]

end Halves

/-! ### Processes with exchangeable increments on `[0, 1]` -/

section Process

/-- The intervals `(j / N, (j + 1) / N]`, `j < N`, of `[0, 1]` are disjoint and have the same
length. The points `j / N` are given by any function `t : ℕ → [0, 1]` with these values for `j ≤ N`.
-/
theorem isDisjointEqualLength_grid {N : ℕ} {t : ℕ → I} (ht : ∀ j ≤ N, (t j : ℝ) = j / N) :
    IsDisjointEqualLength (fun j : Fin N ↦ t j) (fun j : Fin N ↦ t (j + 1)) (1 / N) := by
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ N → t i ≤ t j := fun i j hij hj ↦ by
    rw [← Subtype.coe_le_coe, ht i (hij.trans hj), ht j hj]
    gcongr
  have hdisj : ∀ i j : Fin N, i < j → Disjoint (Set.Ioc (t i) (t (i + 1))) (Set.Ioc (t j) (t (j + 1))) := fun i j hij ↦
    Set.disjoint_left.2 fun x hx hx' ↦ (hx.2.trans (hmono _ _ (Nat.succ_le_of_lt hij) j.2.le)).not_gt hx'.1
  refine ⟨fun i ↦ hmono _ _ (Nat.le_succ _) i.2, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Subtype.dist_eq, ht i i.2.le, ht (i + 1) i.2, dist_comm, Real.dist_eq, ← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj i j h
    · exact (hdisj j i h).symm

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]

omit [MeasurableSpace E] in
private lemma sum_fin_increments (t : ℕ → I) (X : I → Ω → E) (ω : Ω) (N : ℕ) :
    ∑ j : Fin N, (X (t (j + 1)) ω - X (t j) ω) = X (t N) ω - X (t 0) ω := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ X (t (j + 1)) ω - X (t j) ω) N, Finset.sum_range_sub fun j ↦ X (t j) ω]

/-- The increments of a process with exchangeable increments over the intervals
`(j / N, (j + 1) / N]` form an almost everywhere measurable family, even if nothing is assumed on
the measurability of the process. -/
theorem aemeasurable_increments_grid {X : I → Ω → E} (hX : HasExchangeableIncrements X P) {N : ℕ} {t : ℕ → I}
    (ht : ∀ j ≤ N, (t j : ℝ) = j / N) : AEMeasurable (fun ω (j : Fin N) ↦ X (t (j + 1)) ω - X (t j) ω) P :=
  (hX N _ _ _ (isDisjointEqualLength_grid ht) _ ⟨Equiv.refl _, rfl⟩ _ ⟨Equiv.refl _, rfl⟩).aemeasurable_fst

variable [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]

/-- Tail bound for the sum of the squared norms of the increments of `X` over the `N` intervals
`(j / N, (j + 1) / N]`, for an even `N ≠ 0`: it does not depend on `N`. The process `X` has
exchangeable increments; its paths and its measurability are arbitrary. -/
theorem measure_sum_norm_sq_increments_gt_le {X : I → Ω → E} (hX : HasExchangeableIncrements X P) {N : ℕ} (hN : Even N) (hN0 : N ≠ 0)
    {t : ℕ → I} (ht : ∀ j ≤ N, (t j : ℝ) = j / N) {u : I} (hu : (u : ℝ) = 1 / 2) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | 3 * r < ∑ j : Fin N, ‖X (t (j + 1)) ω - X (t j) ω‖ ^ 2} ≤
      21 * P {ω | r < ‖(2 : ℝ) • X u ω - X 1 ω - X 0 ω‖ ^ 2} + P {ω | r < ‖X 1 ω - X 0 ω‖ ^ 2} := by
  obtain ⟨h, rfl⟩ := hN
  have hh : h ≠ 0 := by rintro rfl; exact hN0 rfl
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have : Nonempty (Fin h) := ⟨⟨0, Nat.pos_of_ne_zero hh⟩⟩
  have t0 : t 0 = 0 := Subtype.ext (by simpa using ht 0 (Nat.zero_le _))
  have t1 : t (h + h) = 1 := Subtype.ext (by rw [ht _ le_rfl, div_self (by exact_mod_cast hN0)]; rfl)
  have tu : t h = u := Subtype.ext (by rw [ht _ (Nat.le_add_left h h), hu]; push_cast; field_simp; norm_num)
  let ξ : Fin h ⊕ Fin h → Ω → E := fun j ω ↦ X (t ((finSumFinEquiv j : Fin (h + h)) + 1)) ω - X (t (finSumFinEquiv j : Fin (h + h))) ω
  have hξ : IsExchangeable ξ P := by
    rintro _ ⟨π, rfl⟩ _ ⟨ρ, rfl⟩
    have h1 := hX (h + h) _ _ _ (isDisjointEqualLength_grid ht) _ ⟨(finSumFinEquiv.symm.trans π).trans finSumFinEquiv, rfl⟩ _
      ⟨(finSumFinEquiv.symm.trans ρ).trans finSumFinEquiv, rfl⟩
    have h2 := h1.comp (u := fun (x : Fin (h + h) → E) (j : Fin h ⊕ Fin h) ↦ x (finSumFinEquiv j))
      (by fun_prop)
    simpa [Function.comp_def, ξ] using h2
  have hall : ∀ ω, ∑ j, ξ j ω = X 1 ω - X 0 ω := fun ω ↦ by
    rw [← t0, ← t1, ← sum_fin_increments t X ω (h + h)]
    exact Equiv.sum_comp finSumFinEquiv fun j : Fin (h + h) ↦ X (t (j + 1)) ω - X (t j) ω
  have hsq : ∀ ω, ∑ j, ‖ξ j ω‖ ^ 2 = ∑ j : Fin (h + h), ‖X (t (j + 1)) ω - X (t j) ω‖ ^ 2 := fun ω ↦
    Equiv.sum_comp finSumFinEquiv fun j : Fin (h + h) ↦ ‖X (t (j + 1)) ω - X (t j) ω‖ ^ 2
  have hleft : ∀ ω, ∑ i, ξ (Sum.inl i) ω = X u ω - X 0 ω := fun ω ↦ by
    rw [← t0, ← tu, ← sum_fin_increments t X ω h]
    rfl
  have hdiff : ∀ ω, ∑ i, ξ (Sum.inl i) ω - ∑ i, ξ (Sum.inr i) ω = (2 : ℝ) • X u ω - X 1 ω - X 0 ω := fun ω ↦ by
    have h3 := hall ω
    rw [Fintype.sum_sum_type, hleft] at h3
    rw [hleft, eq_sub_of_add_eq' h3, two_smul]
    abel
  have key := measure_sum_norm_sq_gt_le_of_isExchangeable hξ hr
  simpa only [hall, hsq, hdiff] using key

/-- Tail bound for the sum `Q_n` of the squared norms of the `2 ^ n` dyadic increments of order `n`
of a process `X` on `[0, 1]` with exchangeable increments: for every `r ≥ 0`,
`P (Q_n > 3 r) ≤ 21 P (‖2 X_{1/2} - X_1 - X_0‖² > r) + P (‖X_1 - X_0‖² > r)`. The bound does not
depend on `n`. The points `j / 2 ^ n` are given by any function `t` with these values, and `u` is
the point `1 / 2`. -/
theorem measure_sum_norm_sq_dyadic_increments_gt_le {X : I → Ω → E} (hX : HasExchangeableIncrements X P) {n : ℕ} {t : ℕ → I}
    (ht : ∀ j ≤ 2 ^ n, (t j : ℝ) = j / 2 ^ n) {u : I} (hu : (u : ℝ) = 1 / 2) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | 3 * r < ∑ j : Fin (2 ^ n), ‖X (t (j + 1)) ω - X (t j) ω‖ ^ 2} ≤
      21 * P {ω | r < ‖(2 : ℝ) • X u ω - X 1 ω - X 0 ω‖ ^ 2} + P {ω | r < ‖X 1 ω - X 0 ω‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have t0 : t 0 = 0 := Subtype.ext (by simpa using ht 0 (Nat.zero_le _))
    have t1 : t 1 = 1 := Subtype.ext (by simpa using ht 1 (by simp))
    refine le_trans (measure_mono fun ω hω ↦ ?_) le_add_self
    have hω' : 3 * r < ‖X 1 ω - X 0 ω‖ ^ 2 := by simpa [t0, t1] using hω
    exact lt_of_le_of_lt (by linarith) hω'
  · exact measure_sum_norm_sq_increments_gt_le hX (even_two.pow_of_ne_zero hn.ne') (by positivity)
      (fun j hj ↦ by rw [ht j hj]; push_cast; rfl) hu hr

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
/-- The sum of the squared norms of the increments over the intervals `(j / N, (j + 1) / N]` is
almost everywhere measurable. -/
theorem aemeasurable_sum_norm_sq_increments {X : I → Ω → E} (hX : HasExchangeableIncrements X P) {N : ℕ} {t : ℕ → I}
    (ht : ∀ j ≤ N, (t j : ℝ) = j / N) : AEMeasurable (fun ω ↦ ∑ j : Fin N, ‖X (t (j + 1)) ω - X (t j) ω‖ ^ 2) P :=
  (show Measurable fun x : Fin N → E ↦ ∑ j, ‖x j‖ ^ 2 by fun_prop).comp_aemeasurable (aemeasurable_increments_grid hX ht)

private lemma tendsto_measure_gt_atTop [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    Tendsto (fun r : ℝ ↦ P {ω | r < Z ω}) atTop (𝓝 0) := by
  have h := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := P.map Z))
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun r ↦ ?_
  have hs : MeasurableSet {x : ℝ | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  beta_reduce
  rw [Measure.map_apply_of_aemeasurable hZ hs]
  exact measure_mono fun ω hω ↦ lt_of_lt_of_le hω (Real.le_norm_self _)

/-- Used for [kallenberg2021], Theorem 27.10: let `X` be a process on `[0, 1]` with exchangeable
increments, in a real inner product space, for example `ℝᵈ`. The laws of the sums `Q_n` of the
squared norms of its `2 ^ n` dyadic increments of order `n`, for `n ≥ 0`, are tight. The points
`j / 2 ^ n` are given by any function `t n` with these values. For a tail bound that is uniform in
`n`, see `measure_sum_norm_sq_dyadic_increments_gt_le`. -/
theorem isTightMeasureSet_map_sum_norm_sq_increments [IsFiniteMeasure P] {X : I → Ω → E} (hX : HasExchangeableIncrements X P)
    {t : ℕ → ℕ → I} (ht : ∀ n, ∀ j ≤ 2 ^ n, (t n j : ℝ) = j / 2 ^ n) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map fun ω ↦ ∑ j : Fin (2 ^ n), ‖X (t n (j + 1)) ω - X (t n j) ω‖ ^ 2) := by
  have ht' : ∀ n, ∀ j ≤ 2 ^ n, (t n j : ℝ) = j / (2 ^ n : ℕ) := fun n j hj ↦ by rw [ht n j hj]; push_cast; rfl
  have hu : (t 1 1 : ℝ) = 1 / 2 := by simpa using ht 1 1 (by norm_num)
  have h10 : t 1 0 = 0 := Subtype.ext (by simpa using ht 1 0 (by norm_num))
  have h12 : t 1 2 = 1 := Subtype.ext (by simpa using ht 1 2 (by norm_num))
  have hinc := aemeasurable_increments_grid hX (ht' 1)
  have hZ1 : AEMeasurable (fun ω ↦ ‖(2 : ℝ) • X (t 1 1) ω - X 1 ω - X 0 ω‖ ^ 2) P := by
    have h1 : AEMeasurable (fun ω ↦ ‖(X (t 1 1) ω - X (t 1 0) ω) - (X (t 1 2) ω - X (t 1 1) ω)‖ ^ 2) P :=
      (show Measurable fun x : Fin (2 ^ 1) → E ↦ ‖x ⟨0, by norm_num⟩ - x ⟨1, by norm_num⟩‖ ^ 2 by fun_prop).comp_aemeasurable hinc
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    rw [h10, h12, two_smul]
    congr 2
    abel
  have hZ2 : AEMeasurable (fun ω ↦ ‖X 1 ω - X 0 ω‖ ^ 2) P := by
    have h1 : AEMeasurable (fun ω ↦ ‖(X (t 1 1) ω - X (t 1 0) ω) + (X (t 1 2) ω - X (t 1 1) ω)‖ ^ 2) P :=
      (show Measurable fun x : Fin (2 ^ 1) → E ↦ ‖x ⟨0, by norm_num⟩ + x ⟨1, by norm_num⟩‖ ^ 2 by fun_prop).comp_aemeasurable hinc
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    rw [h10, h12]
    congr 2
    abel
  have hlim : Tendsto (fun r : ℝ ↦ 21 * P {ω | r / 3 < ‖(2 : ℝ) • X (t 1 1) ω - X 1 ω - X 0 ω‖ ^ 2} +
      P {ω | r / 3 < ‖X 1 ω - X 0 ω‖ ^ 2}) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun r : ℝ ↦ r / 3) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    have h1 := ENNReal.Tendsto.const_mul (a := 21) ((tendsto_measure_gt_atTop hZ1).comp hdiv) (Or.inr (by norm_num))
    simpa using h1.add ((tendsto_measure_gt_atTop hZ2).comp hdiv)
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  simp only [iSup_range]
  refine iSup_le fun n ↦ ?_
  have hs : MeasurableSet {x : ℝ | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_sum_norm_sq_increments hX (ht' n)) hs]
  refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_sum_norm_sq_dyadic_increments_gt_le hX (ht n) hu (div_nonneg hr zero_le_three))
  have hω' : r < ‖∑ j : Fin (2 ^ n), ‖X (t n (j + 1)) ω - X (t n j) ω‖ ^ 2‖ := hω
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)] at hω'
  change 3 * (r / 3) < _
  linarith

end Process

end Kallenberg.Internal.Exchangeability
