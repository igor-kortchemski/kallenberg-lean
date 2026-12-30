/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LimitTheorems.SkorohodCoupling
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeDyadic
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpPaths
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.CharacteristicProductLimits
public import Kallenberg.Internal.Exchangeability.DyadicIncrementTightness
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Auxiliary results: limit coefficients of an exchangeable process on `[0, 1]`, in `ℝᵈ`

The main result is `exists_limit_coefficients`: the characteristic functions of the increments of an
exchangeable process on `[0, 1]`, in `ℝᵈ`, are mixtures of those of the processes of formula (11),
with random coefficients that are limits in law of the dyadic increments. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- Check of `centeredJumpSum`, for real jumps: the terms are `β_j (1 {τ_j ≤ t} - t)`, and the sum
is `0` at the time `1`. -/
theorem centeredJumpSum_eq_sum_and_apply_one_eq_zero (β : ℕ → ℝ) (τ : ℕ → I) (n : ℕ) :
    (∀ t : I, centeredJumpSum β τ n t = ∑ j ∈ Finset.range n, β j * ((if τ j ≤ t then 1 else 0) - t)) ∧
      centeredJumpSum β τ n 1 = 0 := by
  constructor
  · intro t
    simp only [centeredJumpSum, Set.indicator_apply, Set.mem_Iic, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Set.indicator_of_mem (show τ j ∈ Set.Iic (1 : I) from unitInterval.le_one'), Set.Icc.coe_one, sub_self, zero_smul]

/-! ### The characteristic function of a finite sum of jumps at uniform times -/

/-- The indicator function of the interval `(t k, t (k + 1)]`. -/
private noncomputable def stepWeight {K : ℕ} (t : Fin (K + 1) → I) (k : Fin K) (r : I) : ℝ :=
  (Set.Iic (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) r - (Set.Iic (t k.castSucc)).indicator (fun _ ↦ (1 : ℝ)) r

private lemma measurable_stepWeight {K : ℕ} (t : Fin (K + 1) → I) (k : Fin K) : Measurable (stepWeight t k) :=
  (measurable_const.indicator measurableSet_Iic).sub (measurable_const.indicator measurableSet_Iic)

private lemma integral_stepWeight {K : ℕ} (t : Fin (K + 1) → I) (k : Fin K) :
    ∫ r, stepWeight t k r ∂(volume : Measure I) = bridgeWeight t k := by
  have hi : ∀ s : I, Integrable ((Set.Iic s).indicator fun _ ↦ (1 : ℝ)) (volume : Measure I) := fun s ↦
    (integrable_const _).indicator measurableSet_Iic
  simp only [stepWeight, bridgeWeight]
  rw [integral_sub (hi _) (hi _), integral_indicator_Iic_unitInterval, integral_indicator_Iic_unitInterval]

private lemma exists_stepWeight_eq {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (h1 : (t (Fin.last K) : ℝ) = 1) {r : I} (hr : r ≠ 0) : ∃ k₀, ∀ k, stepWeight t k r = if k = k₀ then 1 else 0 := by
  have hex : ∃ k₀ : Fin K, t k₀.castSucc < r ∧ r ≤ t k₀.succ := by
    by_contra! hcon
    have hall : ∀ k, t k < r := fun k ↦ by
      induction k using Fin.induction with
      | zero => exact lt_of_eq_of_lt (Subtype.ext h0) (unitInterval.pos_iff_ne_zero.2 hr)
      | succ k ih => exact hcon k ih
    exact absurd (hall (Fin.last K)) (not_lt.2 (by rw [show t (Fin.last K) = 1 from Subtype.ext h1]; exact unitInterval.le_one'))
  obtain ⟨k₀, ha, hb⟩ := hex
  refine ⟨k₀, fun k ↦ ?_⟩
  rcases lt_trichotomy k k₀ with hk | rfl | hk
  · have h2 : t k.succ < r := (ht (Fin.succ_le_castSucc_iff.2 hk)).trans_lt ha
    have h3 : t k.castSucc < r := (ht (Fin.castSucc_le_succ k)).trans_lt h2
    simp [stepWeight, h2.not_ge, h3.not_ge, hk.ne]
  · simp [stepWeight, ha.not_ge, hb]
  · have h2 : r ≤ t k.castSucc := hb.trans (ht (Fin.succ_le_castSucc_iff.2 hk))
    have h3 : r ≤ t k.succ := h2.trans (ht (Fin.castSucc_le_succ k))
    simp [stepWeight, h2, h3, hk.ne']

private lemma integral_exp_stepWeight {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (h1 : (t (Fin.last K) : ℝ) = 1) (a : Fin K → ℝ) :
    ∫ r, Complex.exp (Complex.I * ((∑ k, stepWeight t k r * a k : ℝ) : ℂ)) ∂(volume : Measure I) =
      ∑ k, (bridgeWeight t k : ℂ) * Complex.exp (Complex.I * (a k : ℂ)) := by
  have hae : ∀ᵐ r ∂(volume : Measure I), Complex.exp (Complex.I * ((∑ k, stepWeight t k r * a k : ℝ) : ℂ)) =
      ∑ k, (stepWeight t k r : ℂ) * Complex.exp (Complex.I * (a k : ℂ)) := by
    have hne : ∀ᵐ r ∂(volume : Measure I), r ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hr
    obtain ⟨k₀, hk₀⟩ := exists_stepWeight_eq ht h0 h1 hr
    have hc : ∀ k, (stepWeight t k r : ℂ) = if k = k₀ then 1 else 0 := fun k ↦ by
      rw [hk₀]
      split_ifs <;> simp
    simp only [hc]
    simp only [hk₀, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hint : ∀ k, Integrable (stepWeight t k) (volume : Measure I) := fun k ↦
    ((integrable_const _).indicator measurableSet_Iic).sub ((integrable_const _).indicator measurableSet_Iic)
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ (hint k).ofReal.mul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, integral_complex_ofReal, integral_stepWeight]

section Factor

variable {d K : ℕ} (t : Fin (K + 1) → I) (u : Fin K → EuclideanSpace ℝ (Fin d))

/-- The factor of one jump `b` in the characteristic function of the increments. -/
private noncomputable def jumpFactor (b : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, (bridgeWeight t k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, bridgeWeight t l • u l) b : ℝ) : ℂ))

private lemma continuous_jumpFactor : Continuous (jumpFactor t u) := by
  unfold jumpFactor
  fun_prop

variable {t}

private lemma norm_jumpFactor_le (ht : Monotone t) (h0 : (t 0 : ℝ) = 0) (h1 : (t (Fin.last K) : ℝ) = 1)
    (b : EuclideanSpace ℝ (Fin d)) : ‖jumpFactor t u b‖ ≤ 1 :=
  norm_sum_mul_exp_le_one (bridgeWeight_nonneg ht) (sum_bridgeWeight (Subtype.ext h0) (Subtype.ext h1)) _

private lemma jumpFactor_zero (h0 : (t 0 : ℝ) = 0) (h1 : (t (Fin.last K) : ℝ) = 1) : jumpFactor t u 0 = 1 := by
  simp only [jumpFactor, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, sum_bridgeWeight (Subtype.ext h0) (Subtype.ext h1), Complex.ofReal_one]

variable (t) in
private lemma sum_weight_mul_exp_eq (b : EuclideanSpace ℝ (Fin d)) :
    ∑ k, (bridgeWeight t k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k) b : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((inner ℝ (∑ l, bridgeWeight t l • u l) b : ℝ) : ℂ)) * jumpFactor t u b := by
  rw [jumpFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_left, add_sub_cancel]

/-- The characteristic function of the increments of `s ↦ ∑ j, 1 {τ j ≤ s} b j`, for independent
uniform times `τ j`. -/
private lemma integral_exp_sum_jumps (ht : Monotone t) (h0 : (t 0 : ℝ) = 0) (h1 : (t (Fin.last K) : ℝ) = 1) {N : ℕ}
    (b : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∫ τ, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (∑ j : Fin N, (Set.Iic (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) (τ j) • b j -
          ∑ j : Fin N, (Set.Iic (t k.castSucc)).indicator (fun _ ↦ (1 : ℝ)) (τ j) • b j) : ℝ) : ℂ))
        ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) =
      Complex.exp (Complex.I * ((inner ℝ (∑ l, bridgeWeight t l • u l) (∑ j, b j) : ℝ) : ℂ)) * ∏ j, jumpFactor t u (b j) := by
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let F : Fin N → I → ℂ := fun j r ↦ Complex.exp (Complex.I * ((∑ k, stepWeight t k r * inner ℝ (u k) (b j) : ℝ) : ℂ))
  have hF : ∀ j, Measurable (F j) := fun j ↦
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (Finset.measurable_fun_sum _ fun k _ ↦ (measurable_stepWeight t k).mul_const _)))
  have hlaw : HasLaw (fun (τ : ℕ → I) (j : Fin N) ↦ τ j) (Measure.pi fun _ : Fin N ↦ (volume : Measure I)) μ :=
    (isUniformFamily_infinitePi.iIndepFun.precomp (g := fun j : Fin N ↦ (j : ℕ)) Fin.val_injective).hasLaw_pi fun j ↦
      isUniformFamily_infinitePi.hasLaw j
  have hfun : ∀ τ : ℕ → I, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (∑ j : Fin N, (Set.Iic (t k.succ)).indicator (fun _ ↦ (1 : ℝ)) (τ j) • b j -
          ∑ j : Fin N, (Set.Iic (t k.castSucc)).indicator (fun _ ↦ (1 : ℝ)) (τ j) • b j) : ℝ) : ℂ)) = ∏ j : Fin N, F j (τ j) := by
    intro τ
    simp only [F]
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_comm]
    congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, real_inner_smul_right]
    rfl
  have hcomp := hlaw.integral_comp (f := fun x : Fin N → I ↦ ∏ j, F j (x j))
    (Finset.measurable_fun_prod _ fun j _ ↦ (hF j).comp (measurable_pi_apply j)).aestronglyMeasurable
  simp only [hfun]
  refine hcomp.trans ?_
  rw [integral_fintype_prod_eq_prod, inner_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← sum_weight_mul_exp_eq]
  exact integral_exp_stepWeight ht h0 h1 _

end Factor

/-! ### The dyadic approximation -/

section Dyadic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The dyadic increments of order `n` of `X`. -/
private noncomputable def dyadicInc (X : I → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) (j : Fin (2 ^ n)) : EuclideanSpace ℝ (Fin d) :=
  X (dyadicTime n (j + 1)) ω - X (dyadicTime n j) ω

private lemma sum_dyadicInc (X : I → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ∑ j, dyadicInc X n ω j = X 1 ω - X 0 ω := by
  rw [← dyadicTime_two_pow n, ← dyadicTime_zero n, ← Finset.sum_range_sub (fun j ↦ X (dyadicTime n j) ω) (2 ^ n),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ X (dyadicTime n (j + 1)) ω - X (dyadicTime n j) ω)]
  rfl

private lemma measurable_dyadicInc {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ s, Measurable (X s)) (n : ℕ) :
    Measurable (dyadicInc X n) :=
  measurable_pi_iff.2 fun _ ↦ (hXm _).sub (hXm _)

/-- The value at the time `s` of the approximation, whose jumps are the dyadic increments, at
uniform times. -/
private noncomputable def dyadicStep (X : I → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (s : I) (p : Ω × (ℕ → I)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin (2 ^ n), (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) (p.2 j) • dyadicInc X n p.1 j

private lemma measurable_dyadicStep {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ s, Measurable (X s)) (n : ℕ) (s : I) :
    Measurable (dyadicStep X n s) :=
  (measurable_pi_apply 0).comp (measurable_dyadicSumProcess hXm n 1 fun _ ↦ s)

private lemma tendsto_integral_cexp_dyadicStep [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s)) {ι : Type*} [Fintype ι] (t : ι → I)
    (c : ι → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ∫ p, Complex.exp (Complex.I * ((∑ i, inner ℝ (c i) (dyadicStep X n (t i) p) : ℝ) : ℂ))
        ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ i, inner ℝ (c i) (X (t i) ω) : ℝ) : ℂ)) ∂P)) := by
  classical
  let S : Finset I := Finset.univ.image t
  let t' : Fin S.card ↪o I := S.orderEmbOfFin rfl
  have hex : ∀ i, ∃ s, t' s = t i := fun i ↦ by
    have h : t i ∈ Set.range t' := by
      rw [Finset.range_orderEmbOfFin]
      simp [S]
    exact h
  choose e he using hex
  have hsum : ∀ Z : I → EuclideanSpace ℝ (Fin d),
      ∑ i, inner ℝ (c i) (Z (t i)) = ∑ s, inner ℝ (∑ i with e i = s, c i) (Z (t' s)) := fun Z ↦ by
    rw [← Finset.sum_fiberwise Finset.univ e]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← he i, (Finset.mem_filter.1 hi).2]
  have h := tendsto_integral_cexp_dyadicSum hX hXm t'.strictMono fun s ↦ ∑ i with e i = s, c i
  have h2 : ∀ ω, ∑ i, inner ℝ (c i) (X (t i) ω) = ∑ s, inner ℝ (∑ i with e i = s, c i) (X (t' s) ω) := fun ω ↦ hsum fun s ↦ X s ω
  have h3 : ∀ n p, ∑ i, inner ℝ (c i) (dyadicStep X n (t i) p) = ∑ s, inner ℝ (∑ i with e i = s, c i) (dyadicStep X n (t' s) p) :=
    fun n p ↦ hsum fun s ↦ dyadicStep X n s p
  simp only [h2, h3]
  exact h

private lemma tendsto_integral_cexp_increments [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s)) {K : ℕ} (t : Fin (K + 1) → I)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ∫ p, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (dyadicStep X n (t k.succ) p - dyadicStep X n (t k.castSucc) p) : ℝ) : ℂ))
        ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P)) := by
  have h := tendsto_integral_cexp_dyadicStep hX hXm (Sum.elim (fun k : Fin K ↦ t k.succ) fun k : Fin K ↦ t k.castSucc)
    (Sum.elim u fun k ↦ -u k)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inner_neg_left, ← Finset.sum_add_distrib, ← sub_eq_add_neg,
    ← inner_sub_right] at h
  exact h

private lemma integral_cexp_dyadicStep_increments [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ s, Measurable (X s)) {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (h1 : (t (Fin.last K) : ℝ) = 1) (u : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∫ p, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (dyadicStep X n (t k.succ) p - dyadicStep X n (t k.castSucc) p) : ℝ) : ℂ))
        ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) =
      ∫ ω, Complex.exp (Complex.I * ((inner ℝ (∑ l, bridgeWeight t l • u l) (X 1 ω - X 0 ω) : ℝ) : ℂ)) *
        ∏ j, jumpFactor t u (dyadicInc X n ω j) ∂P := by
  have hm : Measurable fun p : Ω × (ℕ → I) ↦ ∑ k, inner ℝ (u k) (dyadicStep X n (t k.succ) p - dyadicStep X n (t k.castSucc) p) :=
    Finset.measurable_fun_sum _ fun k _ ↦
      continuous_inner.measurable.comp (measurable_const.prodMk ((measurable_dyadicStep hXm n _).sub (measurable_dyadicStep hXm n _)))
  have hint : Integrable (fun p : Ω × (ℕ → I) ↦ Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
      (dyadicStep X n (t k.succ) p - dyadicStep X n (t k.castSucc) p) : ℝ) : ℂ)))
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) := by
    refine Integrable.of_bound (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h := integral_exp_sum_jumps u ht h0 h1 (dyadicInc X n ω)
  rw [sum_dyadicInc X n ω] at h
  simp only [dyadicStep]
  exact h

end Dyadic

/-! ### Rows in the order of nonincreasing norms -/

section Row

variable {d N : ℕ}

/-- The values of a finite family of vectors in the order of nonincreasing norms, completed by `0`.
-/
private noncomputable def sortedRow (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : j < N then x (Tuple.sort (fun i ↦ -‖x i‖) ⟨j, h⟩) else 0

private lemma sortedRow_of_le (x : Fin N → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : N ≤ j) : sortedRow x j = 0 :=
  dite_eq_right (not_lt.2 hj)

private lemma antitone_norm_sortedRow (x : Fin N → EuclideanSpace ℝ (Fin d)) : Antitone fun j ↦ ‖sortedRow x j‖ := by
  intro i j hij
  by_cases hj : j < N
  · have h := Tuple.monotone_sort (fun i ↦ -‖x i‖) (show (⟨i, hij.trans_lt hj⟩ : Fin N) ≤ ⟨j, hj⟩ from hij)
    simp only [Function.comp_apply, neg_le_neg_iff] at h
    simpa only [sortedRow, hj, hij.trans_lt hj, dite_true] using h
  · simp [sortedRow_of_le x (not_lt.1 hj)]

private lemma prod_sortedRow {M : Type*} [CommMonoid M] (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → M) :
    ∏ j ∈ Finset.range N, f (sortedRow x j) = ∏ i, f (x i) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ f (sortedRow x j)), ← Equiv.prod_comp (Tuple.sort fun i ↦ -‖x i‖) fun i ↦ f (x i)]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [sortedRow]

private lemma sum_sortedRow (x : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ j ∈ Finset.range N, f (sortedRow x j) = ∑ i, f (x i) :=
  prod_sortedRow (M := Multiplicative ℝ) x fun y ↦ Multiplicative.ofAdd (f y)

private lemma measurable_sortedRow : Measurable (sortedRow (d := d) (N := N)) := by
  classical
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases hj : j < N
  · let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    have hσ : Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ Tuple.sort fun i ↦ -‖x i‖ := by
      refine measurable_to_countable' fun π ↦ ?_
      have hset : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ Tuple.sort fun i ↦ -‖x i‖) ⁻¹' {π} =
          (⋂ (i) (l) (_ : i ≤ l), {x | -‖x (π i)‖ ≤ -‖x (π l)‖}) ∩
            ⋂ (i) (l) (_ : i < l) (_ : ¬ π i < π l), {x | ‖x (π i)‖ = ‖x (π l)‖}ᶜ := by
        ext x
        rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, Tuple.eq_sort_iff]
        simp only [Monotone, Function.comp_apply, neg_inj, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact and_congr Iff.rfl ⟨fun h i l hil hn he ↦ hn (h i l hil he), fun h i l hil he ↦ by_contra fun hn ↦ h i l hil hn he⟩
      rw [hset]
      refine MeasurableSet.inter ?_ ?_
      · exact .iInter fun i ↦ .iInter fun l ↦ .iInter fun _ ↦
          measurableSet_le (measurable_pi_apply _).norm.neg (measurable_pi_apply _).norm.neg
      · exact .iInter fun i ↦ .iInter fun l ↦ .iInter fun _ ↦ .iInter fun _ ↦
          (measurableSet_eq_fun (measurable_pi_apply _).norm (measurable_pi_apply _).norm).compl
    have hev : Measurable fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × Equiv.Perm (Fin N) ↦ q.1 (q.2 ⟨j, hj⟩) :=
      measurable_from_prod_countable_left fun π ↦
        show Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x (π ⟨j, hj⟩) from measurable_pi_apply _
    simp only [sortedRow, hj, dite_true]
    exact hev.comp (measurable_id.prodMk hσ)
  · simp only [sortedRow, hj, dite_false]
    exact measurable_const

end Row

/-! ### Tightness and coupling -/

/-- Prohorov's theorem and Skorohod's coupling together: a tight sequence of laws on a Polish space
has a subsequence that is realized by an almost surely convergent sequence. -/
private lemma exists_coupling_subseq {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ℕ → ProbabilityMeasure S) (hμ : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure S))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω'), IsProbabilityMeasure P' ∧
      ∃ (Y : ℕ → Ω' → S) (W : Ω' → S), (∀ n, Measurable (Y n)) ∧ Measurable W ∧ (∀ n, P'.map (Y n) = (μ (φ n) : Measure S)) ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω)) := by
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hset : {((ν : ProbabilityMeasure S) : Measure S) | ν ∈ Set.range μ} = Set.range fun n ↦ (μ n : Measure S) := by
    ext ν
    simp
  have hc : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet (by rw [hset]; exact hμ)
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨Ω', mΩ', P', hP', Y, W, hY, hW, -, hYl, hae⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_skorohod_coupling (fun n ↦ μ (φ n)) ν hlim
  exact ⟨φ, hφ, Ω', mΩ', P', hP', Y, W, hY, hW, hYl, hae⟩

/-- The space of the drift, of the sequence of the jumps and of the matrix of the second moments. -/
private abbrev CoefSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) × (Fin d → Fin d → ℝ)

/-- The jumps are `0` from the index `N` on, their norms are nonincreasing, and the matrix is that
of their second moments. -/
private def IsCoefRow {d : ℕ} (N : ℕ) (z : CoefSpace d) : Prop :=
  (∀ j, N ≤ j → z.2.1 j = 0) ∧ (Antitone fun j ↦ ‖z.2.1 j‖) ∧ ∀ i l, z.2.2 i l = ∑ j ∈ Finset.range N, z.2.1 j i * z.2.1 j l

private lemma measurableSet_isCoefRow {d : ℕ} (N : ℕ) : MeasurableSet {z : CoefSpace d | IsCoefRow N z} := by
  have hset : {z : CoefSpace d | IsCoefRow N z} = (⋂ (j) (_ : N ≤ j), {z | z.2.1 j = 0}) ∩
      ((⋂ (i) (j) (_ : i ≤ j), {z | ‖z.2.1 j‖ ≤ ‖z.2.1 i‖}) ∩
        ⋂ (i) (l), {z | z.2.2 i l = ∑ j ∈ Finset.range N, z.2.1 j i * z.2.1 j l}) := by
    ext z
    simp [IsCoefRow, Antitone]
  rw [hset]
  refine IsClosed.measurableSet (.inter ?_ (.inter ?_ ?_))
  · exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- What the convergence in `CoefSpace d` means for the rows and their second moments. -/
private lemma tendsto_coefs {d : ℕ} {y : ℕ → CoefSpace d} {N : ℕ → ℕ} {w : CoefSpace d} (hy : ∀ n, IsCoefRow (N n) (y n))
    (h : Tendsto y atTop (𝓝 w)) : (∀ n, ∃ M, ∀ j ≥ M, (y n).2.1 j = 0) ∧
      (∀ j, Tendsto (fun n ↦ (y n).2.1 j) atTop (𝓝 (w.2.1 j))) ∧
      ∀ i l, Tendsto (fun n ↦ ∑' j, (y n).2.1 j i * (y n).2.1 j l) atTop (𝓝 (Matrix.of w.2.2 i l)) := by
  refine ⟨fun n ↦ ⟨N n, (hy n).1⟩, fun j ↦ ?_, fun i l ↦ ?_⟩
  · exact ((show Continuous fun z : CoefSpace d ↦ z.2.1 j by fun_prop).tendsto w).comp h
  · have h1 := ((show Continuous fun z : CoefSpace d ↦ z.2.2 i l by fun_prop).tendsto w).comp h
    refine h1.congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (N n)) fun j hj ↦ by rw [(hy n).1 j (by simpa using hj)]; simp]
    exact (hy n).2.2 i l

section Coef

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The coefficients of the dyadic approximation of order `n` of `X`. -/
private noncomputable def coefVec (X : I → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : CoefSpace d :=
  (X 1 ω - X 0 ω, sortedRow (dyadicInc X n ω), fun i l ↦ ∑ j, dyadicInc X n ω j i * dyadicInc X n ω j l)

private lemma isCoefRow_coefVec (X : I → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : IsCoefRow (2 ^ n) (coefVec X n ω) :=
  ⟨fun _ hj ↦ sortedRow_of_le _ hj, antitone_norm_sortedRow _, fun i l ↦ (sum_sortedRow (dyadicInc X n ω) fun x ↦ x i * x l).symm⟩

private lemma measurable_coefVec {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ s, Measurable (X s)) (n : ℕ) :
    Measurable (coefVec X n) := by
  refine ((hXm 1).sub (hXm 0)).prodMk ((measurable_sortedRow.comp (measurable_dyadicInc hXm n)).prodMk ?_)
  have h : Measurable fun (x : Fin (2 ^ n) → EuclideanSpace ℝ (Fin d)) (i l : Fin d) ↦ ∑ j, x j i * x j l :=
    Continuous.measurable (by fun_prop)
  exact h.comp (measurable_dyadicInc hXm n)

private lemma isTightMeasureSet_map_coefVec [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s)) :
    IsTightMeasureSet (Set.range fun n ↦ P.map (coefVec X n)) := by
  have hQ := isTightMeasureSet_map_sum_norm_sq_increments hX.hasExchangeableIncrements (t := dyadicTime) fun n j hj ↦ coe_dyadicTime_of_le hj
  have hA := isTightMeasureSet_singleton (μ := P.map fun ω ↦ X 1 ω - X 0 ω)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQ hA ⊢
  intro ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := hQ (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂, h₂⟩ := hA (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨r₁, hr₁⟩ := hK₁.isBounded.subset_closedBall 0
  obtain ⟨r₂, hr₂⟩ := hK₂.isBounded.subset_closedBall 0
  set r := max 1 (max r₁ r₂)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hK : IsCompact ((Metric.closedBall 0 r ×ˢ (Set.univ.pi fun _ ↦ Metric.closedBall 0 r) ×ˢ Metric.closedBall 0 r : Set (CoefSpace d))) :=
    (isCompact_closedBall _ _).prod ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨_, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hQm : Measurable fun ω ↦ ∑ j : Fin (2 ^ n), ‖X (dyadicTime n (j + 1)) ω - X (dyadicTime n j) ω‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun j _ ↦ ((hXm _).sub (hXm _)).norm.pow_const 2
  have h₁' := h₁ _ ⟨n, rfl⟩
  have h₂' := h₂ _ rfl
  beta_reduce at h₁'
  rw [Measure.map_apply hQm hK₁.measurableSet.compl] at h₁'
  have hXd : Measurable fun ω ↦ X 1 ω - X 0 ω := (hXm 1).sub (hXm 0)
  rw [Measure.map_apply hXd hK₂.measurableSet.compl] at h₂'
  beta_reduce
  rw [Measure.map_apply (measurable_coefVec hXm n) hK.measurableSet.compl]
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans ((add_le_add h₁' h₂').trans_eq (ENNReal.add_halves ε)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hcon
  refine hω ?_
  have hq := (mem_closedBall_zero_iff.1 (hr₁ hcon.1)).trans ((le_max_left r₁ r₂).trans (le_max_right 1 _))
  have ha := (mem_closedBall_zero_iff.1 (hr₂ hcon.2)).trans ((le_max_right r₁ r₂).trans (le_max_right 1 _))
  have hq' : ∑ j, ‖dyadicInc X n ω j‖ ^ 2 ≤ r := (Real.le_norm_self _).trans hq
  refine ⟨mem_closedBall_zero_iff.2 ha, fun j _ ↦ mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
  · change ‖sortedRow (dyadicInc X n ω) j‖ ≤ r
    by_cases hj : j < 2 ^ n
    · have h3 : ‖sortedRow (dyadicInc X n ω) j‖ ^ 2 ≤ r := by
        refine le_trans ?_ ((sum_sortedRow (dyadicInc X n ω) fun x ↦ ‖x‖ ^ 2).le.trans hq')
        exact Finset.single_le_sum (f := fun j ↦ ‖sortedRow (dyadicInc X n ω) j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 hj)
      nlinarith [norm_nonneg (sortedRow (dyadicInc X n ω) j)]
    · rw [sortedRow_of_le _ (not_lt.1 hj), norm_zero]
      exact hr0
  · refine (pi_norm_le_iff_of_nonneg hr0).2 fun i ↦ (pi_norm_le_iff_of_nonneg hr0).2 fun l ↦ ?_
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans hq'
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le _ i) (PiLp.norm_apply_le _ l) (norm_nonneg _) (norm_nonneg _)

/-- Step for [kallenberg2021], Theorem 27.10: let `X` be an exchangeable process on `[0, 1]` in
`ℝᵈ`, with `X t` measurable for every `t`. There are random coefficients `α` (a vector),
`β 0, β 1, …` (vectors) and `D` (a matrix), on some probability space, with `∑ j, ‖β j‖² < ∞` and
`D` positive semidefinite almost surely, such that the characteristic function of the increments of
`X` over the intervals `(t k, t (k + 1)]` of any subdivision `0 = t 0 ≤ … ≤ t K = 1` is the
expectation of
`exp (i ⟪ū, α⟫) exp (-(1/2) ∑ k, p k ⟪v k, D (v k)⟫) ∏' j, ∑ k, p k exp (i ⟪v k, β j⟫)`. Here
`p k = t (k + 1) - t k` is `bridgeWeight t k`, `ū = ∑ k, p k u k` and `v k = u k - ū`. The product
converges absolutely, by `summable_norm_charAverage_sub_one`. This is the characteristic function
given by `integral_exp_drift_bridge_add_centeredJumpSum` for a matrix `σ` with `D = σ σᵀ`. -/
theorem exists_limit_coefficients [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (α : Ω' → EuclideanSpace ℝ (Fin d))
      (β : ℕ → Ω' → EuclideanSpace ℝ (Fin d)) (D : Ω' → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P' ∧ Measurable α ∧ (∀ j, Measurable (β j)) ∧ Measurable D ∧ (∀ᵐ ω ∂P', (D ω).PosSemidef) ∧
      (∀ᵐ ω ∂P', Summable fun j ↦ ‖β j ω‖ ^ 2) ∧
      ∀ (K : ℕ) (t : Fin (K + 1) → I), Monotone t → (t 0 : ℝ) = 0 → (t (Fin.last K) : ℝ) = 1 →
        ∀ u : Fin K → EuclideanSpace ℝ (Fin d),
        ∫ ω, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
          ∫ ω, Complex.exp (Complex.I * ((inner ℝ (∑ k, bridgeWeight t k • u k) (α ω) : ℝ) : ℂ)) *
            Complex.exp ((-(1 / 2) * ∑ k, bridgeWeight t k * inner ℝ (u k - ∑ l, bridgeWeight t l • u l)
              (Matrix.toEuclideanLin (D ω) (u k - ∑ l, bridgeWeight t l • u l)) : ℝ) : ℂ) *
            ∏' j, ∑ k, (bridgeWeight t k : ℂ) *
              Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, bridgeWeight t l • u l) (β j ω) : ℝ) : ℂ)) ∂P' := by
  have hZ := measurable_coefVec hXm
  obtain ⟨φ, hφ, Ω', mΩ', P', hP', Y, W, hY, hW, hYl, hae⟩ := exists_coupling_subseq
    (fun n ↦ ⟨P.map (coefVec X n), inferInstance⟩) (isTightMeasureSet_map_coefVec hX hXm)
  simp only [ProbabilityMeasure.coe_mk] at hYl
  have hrow : ∀ᵐ ω ∂P', ∀ n, IsCoefRow (2 ^ φ n) (Y n ω) := by
    rw [ae_all_iff]
    intro n
    have h : ∀ᵐ z ∂(P'.map (Y n)), IsCoefRow (2 ^ φ n) z := by
      rw [hYl n, ae_map_iff (hZ _).aemeasurable (measurableSet_isCoefRow _)]
      exact ae_of_all _ fun ω ↦ isCoefRow_coefVec X _ ω
    exact ae_of_ae_map (hY n).aemeasurable h
  have hβ : ∀ j, Measurable fun ω ↦ (W ω).2.1 j := fun j ↦ (measurable_pi_apply j).comp hW.snd.fst
  have hD : Measurable fun ω ↦ Matrix.of (W ω).2.2 - Matrix.of fun i l ↦ ∑' j, (W ω).2.1 j i * (W ω).2.1 j l := by
    refine Measurable.of_eval_matrix _ fun i l ↦ ?_
    have h1 : Measurable fun ω ↦ (W ω).2.2 i l := (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hW.snd.snd)
    have h2 : ∀ (i : Fin d) (j : ℕ), Measurable fun ω ↦ (W ω).2.1 j i := fun i j ↦
      (show Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i by fun_prop).measurable.comp (hβ j)
    exact h1.sub (Measurable.tsum fun j ↦ (h2 i j).mul (h2 l j))
  have hcoef : ∀ᵐ ω ∂P', (Summable fun j ↦ ‖(W ω).2.1 j‖ ^ 2) ∧
      (Matrix.of (W ω).2.2 - Matrix.of fun i l ↦ ∑' j, (W ω).2.1 j i * (W ω).2.1 j l).PosSemidef := by
    filter_upwards [hrow, hae] with ω h1 h2
    obtain ⟨h3, h4, h5⟩ := tendsto_coefs h1 h2
    exact summable_norm_sq_and_posSemidef_of_tendsto_coeffs _ _ _ h3 h4 h5
  refine ⟨Ω', mΩ', P', fun ω ↦ (W ω).1, fun j ω ↦ (W ω).2.1 j,
    fun ω ↦ Matrix.of (W ω).2.2 - Matrix.of fun i l ↦ ∑' j, (W ω).2.1 j i * (W ω).2.1 j l, hP', hW.fst, hβ, hD,
    hcoef.mono fun _ h ↦ h.2, hcoef.mono fun _ h ↦ h.1, fun K t ht h0 h1 u ↦ ?_⟩
  let Φ : ℕ → CoefSpace d → ℂ := fun N z ↦ Complex.exp (Complex.I * ((inner ℝ (∑ k, bridgeWeight t k • u k) z.1 : ℝ) : ℂ)) *
    ∏ j ∈ Finset.range N, jumpFactor t u (z.2.1 j)
  have hΦ : ∀ N, Continuous (Φ N) := fun N ↦ by
    refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun j _ ↦ (continuous_jumpFactor t u).comp (by fun_prop))
  have hΦb : ∀ N z, ‖Φ N z‖ ≤ 1 := fun N z ↦ by
    simp only [Φ]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_jumpFactor_le u ht h0 h1 _
  have hleft : ∀ n, ∫ p, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
      (dyadicStep X (φ n) (t k.succ) p - dyadicStep X (φ n) (t k.castSucc) p) : ℝ) : ℂ))
      ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) = ∫ ω, Φ (2 ^ φ n) (Y n ω) ∂P' := fun n ↦ by
    have e1 : ∫ z, Φ (2 ^ φ n) z ∂(P'.map (Y n)) = ∫ ω, Φ (2 ^ φ n) (Y n ω) ∂P' :=
      integral_map (hY n).aemeasurable (hΦ _).aestronglyMeasurable
    have e2 : ∫ z, Φ (2 ^ φ n) z ∂(P.map (coefVec X (φ n))) = ∫ ω, Φ (2 ^ φ n) (coefVec X (φ n) ω) ∂P :=
      integral_map (hZ _).aemeasurable (hΦ _).aestronglyMeasurable
    rw [integral_cexp_dyadicStep_increments hXm ht h0 h1 u (φ n), ← e1, hYl n, e2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Φ, coefVec, prod_sortedRow _ (jumpFactor t u)]
  refine tendsto_nhds_unique (((tendsto_integral_cexp_increments hX hXm t u).comp hφ.tendsto_atTop).congr hleft) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ((hΦ _).measurable.comp (hY n)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ hΦb _ _) ?_
  filter_upwards [hrow, hae] with ω h2 h3
  obtain ⟨h4, h5, h6⟩ := tendsto_coefs h2 h3
  have h7 := (tendsto_tprod_charAverage (fun k ↦ bridgeWeight_nonneg ht k) (sum_bridgeWeight (Subtype.ext h0) (Subtype.ext h1))
    (fun k ↦ u k - ∑ l, bridgeWeight t l • u l) (sum_smul_sub_sum_smul_eq_zero (sum_bridgeWeight (Subtype.ext h0) (Subtype.ext h1)) u) _ _ _ h4
    (fun n ↦ (h2 n).2.1) h5 h6).2
  have h8 : ∀ n, ∏' j, jumpFactor t u ((Y n ω).2.1 j) = ∏ j ∈ Finset.range (2 ^ φ n), jumpFactor t u ((Y n ω).2.1 j) := fun n ↦
    tprod_eq_prod fun j hj ↦ by rw [(h2 n).1 j (by simpa using hj), jumpFactor_zero u h0 h1]
  have h9 : Tendsto (fun n ↦ Complex.exp (Complex.I * ((inner ℝ (∑ k, bridgeWeight t k • u k) (Y n ω).1 : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I * ((inner ℝ (∑ k, bridgeWeight t k • u k) (W ω).1 : ℝ) : ℂ)))) :=
    ((show Continuous fun z : CoefSpace d ↦
      Complex.exp (Complex.I * ((inner ℝ (∑ k, bridgeWeight t k • u k) z.1 : ℝ) : ℂ)) by fun_prop).tendsto (W ω)).comp h3
  rw [mul_assoc]
  exact h9.mul (h7.congr h8)

end Coef

end Kallenberg.Internal.Exchangeability
