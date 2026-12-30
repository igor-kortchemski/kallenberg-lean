/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ExtendedIntegralChecks
public import Kallenberg.Internal.ErgodicTheory.SubadditiveLpConvergence
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks
public import Kallenberg.Internal.ErgodicTheory.SubadditiveArrayBounds

/-! # Auxiliary results ([kallenberg2021], 25.21: products of random matrices with positive entries)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SubadditiveProcesses`.

* `exists_integrable_ae_tendsto_and_tendsto_eLpNorm_inv_mul_log_list_prod`: the theorem of
  Furstenberg and Kesten.

The sub-additive ergodic theorem is used for one diagonal entry. The other entries are compared with
it: changing the row, or the column, of an entry of the product costs at most a factor that depends
only on the first, or on the last, matrix. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Products of matrices with positive entries -/

section Deterministic

variable {d : ℕ}

/-- The product `x 0 * ⋯ * x (n - 1)` of the first `n` matrices of a sequence. -/
private noncomputable def firstProd (x : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range n).map x).prod

/-- The sum of the absolute values of the logarithms of the entries of a matrix. -/
private noncomputable def logDev (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, |Real.log (A i j)|

private theorem firstProd_zero (x : ℕ → Matrix (Fin d) (Fin d) ℝ) : firstProd x 0 = 1 := by simp [firstProd]

private theorem firstProd_succ (x : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : firstProd x (n + 1) = firstProd x n * x n := by
  simp [firstProd, List.range_succ]

private theorem firstProd_add (x : ℕ → Matrix (Fin d) (Fin d) ℝ) (m n : ℕ) :
    firstProd x (m + n) = firstProd x m * firstProd (shiftPath m x) n := by
  induction n with
  | zero => simp [firstProd_zero]
  | succ n ih => rw [← add_assoc, firstProd_succ, ih, firstProd_succ, mul_assoc, shiftPath, add_comm n m]

private theorem firstProd_succ_left (x : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    firstProd x (n + 1) = x 0 * firstProd (shiftPath 1 x) n := by
  rw [add_comm, firstProd_add, ← zero_add 1, firstProd_succ, firstProd_zero, one_mul]

private theorem logDev_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ logDev A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_log_le_logDev (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : |Real.log (A i j)| ≤ logDev A :=
  (Finset.single_le_sum (f := fun j ↦ |Real.log (A i j)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |Real.log (A i j)|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i))

private theorem le_exp_logDev {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 < A i j) (i j : Fin d) : A i j ≤ Real.exp (logDev A) :=
  (Real.log_le_iff_le_exp (hA i j)).1 ((le_abs_self _).trans (abs_log_le_logDev A i j))

private theorem exp_neg_logDev_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 < A i j) (i j : Fin d) :
    Real.exp (-logDev A) ≤ A i j :=
  (Real.le_log_iff_exp_le (hA i j)).1 (neg_le.1 ((neg_le_abs _).trans (abs_log_le_logDev A i j)))

/-- Two entries of a matrix with positive entries have a ratio of at most `exp (2 * logDev A)`. -/
private theorem entry_le_exp_mul_entry {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 < A i j) (i j i' j' : Fin d) :
    A i j ≤ Real.exp (2 * logDev A) * A i' j' := by
  calc A i j ≤ Real.exp (logDev A) := le_exp_logDev hA i j
    _ = Real.exp (2 * logDev A) * Real.exp (-logDev A) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_logDev_le hA i' j') (Real.exp_pos _).le

/-- Changing the column of an entry of `C * B` costs at most the factor `exp (2 * logDev B)`. -/
private theorem mul_apply_le_exp_mul_right {B C : Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i j, 0 < B i j) (hC : ∀ i j, 0 ≤ C i j)
    (i j j' : Fin d) : (C * B) i j ≤ Real.exp (2 * logDev B) * (C * B) i j' := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (entry_le_exp_mul_entry hB b j b j') (hC i b)

/-- Changing the row of an entry of `B * C` costs at most the factor `exp (2 * logDev B)`. -/
private theorem mul_apply_le_exp_mul_left {B C : Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i j, 0 < B i j) (hC : ∀ i j, 0 ≤ C i j)
    (i i' j : Fin d) : (B * C) i j ≤ Real.exp (2 * logDev B) * (B * C) i' j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (entry_le_exp_mul_entry hB i b i' b) (hC b j)

private theorem mul_le_mul_apply {A B : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i o j : Fin d) :
    A i o * B o j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun b ↦ A i b * B b j) (fun b _ ↦ mul_nonneg (hA i b) (hB b j)) (Finset.mem_univ o)

variable {x : ℕ → Matrix (Fin d) (Fin d) ℝ}

private theorem firstProd_nonneg (hx : ∀ k i j, 0 < x k i j) (n : ℕ) (i j : Fin d) : 0 ≤ firstProd x n i j := by
  induction n generalizing i j with
  | zero =>
    rw [firstProd_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [firstProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (ih i b) (hx n b j).le

/-- The lower bound for a diagonal entry of a product. -/
private theorem exp_neg_sum_le_firstProd (hx : ∀ k i j, 0 < x k i j) (o : Fin d) (n : ℕ) :
    Real.exp (-∑ k ∈ Finset.range n, logDev (x k)) ≤ firstProd x n o o := by
  induction n with
  | zero => simp [firstProd_zero]
  | succ n ih =>
    rw [firstProd_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    exact (mul_le_mul ih (exp_neg_logDev_le (hx n) o o) (Real.exp_pos _).le (firstProd_nonneg hx n o o)).trans
      (mul_le_mul_apply (firstProd_nonneg hx n) (fun i j ↦ (hx n i j).le) o o o)

private theorem firstProd_diag_pos (hx : ∀ k i j, 0 < x k i j) (o : Fin d) (n : ℕ) : 0 < firstProd x n o o :=
  (Real.exp_pos _).trans_le (exp_neg_sum_le_firstProd hx o n)

/-- The upper bound for the entries of a product. -/
private theorem firstProd_le (hx : ∀ k i j, 0 < x k i j) (n : ℕ) (i j : Fin d) :
    firstProd x n i j ≤ (d : ℝ) ^ n * Real.exp (∑ k ∈ Finset.range n, logDev (x k)) := by
  induction n generalizing i j with
  | zero =>
    rw [firstProd_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [firstProd_succ, Matrix.mul_apply, Finset.sum_range_succ, Real.exp_add]
    calc ∑ b, firstProd x n i b * x n b j
        ≤ ∑ _b : Fin d, (d : ℝ) ^ n * Real.exp (∑ k ∈ Finset.range n, logDev (x k)) * Real.exp (logDev (x n)) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul (ih i b) (le_exp_logDev (hx n) b j) (hx n b j).le (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- The logarithm of a diagonal entry of a product grows at most linearly, up to the sum of the
`logDev` of the factors. -/
private theorem abs_log_firstProd_diag_le (hx : ∀ k i j, 0 < x k i j) (o : Fin d) (n : ℕ) :
    |Real.log (firstProd x n o o)| ≤ n * Real.log d + ∑ k ∈ Finset.range n, logDev (x k) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 o.pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast o.pos
  have hp := firstProd_diag_pos hx o n
  have h1 := (Real.le_log_iff_exp_le hp).2 (exp_neg_sum_le_firstProd hx o n)
  have h2 := Real.log_le_log hp (firstProd_le hx n o o)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h2
  have h3 : 0 ≤ (n : ℝ) * Real.log d := mul_nonneg n.cast_nonneg (Real.log_nonneg hd1)
  exact abs_le.2 ⟨by linarith, h2⟩

/-- Two entries of the product of the first `n + 1` matrices have a ratio of at most
`exp (2 * logDev (x 0) + 2 * logDev (x n))`. -/
private theorem firstProd_succ_le_exp_mul (hx : ∀ k i j, 0 < x k i j) (n : ℕ) (i j i' j' : Fin d) :
    firstProd x (n + 1) i j ≤ Real.exp (2 * logDev (x 0) + 2 * logDev (x n)) * firstProd x (n + 1) i' j' := by
  have h1 : firstProd x (n + 1) i j ≤ Real.exp (2 * logDev (x n)) * firstProd x (n + 1) i j' := by
    rw [firstProd_succ]
    exact mul_apply_le_exp_mul_right (hx n) (firstProd_nonneg hx n) i j j'
  have h2 : firstProd x (n + 1) i j' ≤ Real.exp (2 * logDev (x 0)) * firstProd x (n + 1) i' j' := by
    rw [firstProd_succ_left]
    exact mul_apply_le_exp_mul_left (hx 0) (firstProd_nonneg (fun k ↦ hx (k + 1)) n) i i' j'
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- The comparison of any entry of a product with a diagonal entry. -/
private theorem abs_log_firstProd_sub_le (hx : ∀ k i j, 0 < x k i j) (n : ℕ) (i j o : Fin d) :
    |Real.log (firstProd x (n + 1) i j) - Real.log (firstProd x (n + 1) o o)| ≤ 2 * logDev (x 0) + 2 * logDev (x n) := by
  have ho := firstProd_diag_pos hx o (n + 1)
  have hij : 0 < firstProd x (n + 1) i j :=
    pos_of_mul_pos_right (ho.trans_le (firstProd_succ_le_exp_mul hx n o o i j)) (Real.exp_pos _).le
  have h1 := Real.log_le_log hij (firstProd_succ_le_exp_mul hx n i j o o)
  have h2 := Real.log_le_log ho (firstProd_succ_le_exp_mul hx n o o i j)
  rw [Real.log_mul (Real.exp_pos _).ne' ho.ne', Real.log_exp] at h1
  rw [Real.log_mul (Real.exp_pos _).ne' hij.ne', Real.log_exp] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem measurable_firstProd (n : ℕ) (i j : Fin d) :
    Measurable fun x : ℕ → Matrix (Fin d) (Fin d) ℝ ↦ firstProd x n i j := by
  induction n generalizing i j with
  | zero => simp only [firstProd_zero, measurable_const]
  | succ n ih =>
    simp only [firstProd_succ, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun b _ ↦ (ih i b).mul (measurable_pi_apply n).eval_matrix

private theorem measurable_logDev : Measurable (logDev : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    continuous_abs.measurable.comp (Real.measurable_log.comp measurable_id.eval_matrix)

end Deterministic

/-! ### Stationary sequences of matrices -/

section Stationary

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem ae_forall_entry_pos (hX : IsStationaryProcess X P) (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j) :
    ∀ᵐ ω ∂P, ∀ k i j, 0 < X k ω i j := by
  simp only [ae_all_iff]
  intro k i j
  exact (IsStationaryProcess.identDistrib_apply_zero hX k).symm.ae_mem_snd (t := {A | 0 < A i j})
    (measurableSet_lt measurable_const measurable_id.eval_matrix) (hpos i j)

private theorem integrable_logDev (hX : IsStationaryProcess X P) (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) (k : ℕ) :
    Integrable (fun ω ↦ logDev (X k ω)) P := by
  refine ((IsStationaryProcess.identDistrib_apply_zero hX k).comp measurable_logDev).integrable_iff.2 ?_
  change Integrable (fun ω ↦ ∑ i, ∑ j, |Real.log (X 0 ω i j)|) P
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hlog i j).abs

/-- The array `-log (X j * ⋯ * X (k - 1))_{oo}`. -/
private noncomputable def negLogArray (X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (o : Fin d) (j k : ℕ) (ω : Ω) : ℝ :=
  -Real.log (firstProd (shiftPath j fun i ↦ X i ω) (k - j) o o)

private theorem negLogArray_zero (o : Fin d) (n : ℕ) (ω : Ω) :
    negLogArray X o 0 n ω = -Real.log (firstProd (fun i ↦ X i ω) n o o) := rfl

/-- Step for [kallenberg2021], Theorem 25.21: the logarithms of a diagonal entry of the products
form, up to the sign, a stationary sub-additive array. -/
private theorem isStationarySubadditiveArray_negLogArray (hX : IsStationaryProcess X P) (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j) (o : Fin d) :
    IsStationarySubadditiveArray (negLogArray X o) P := by
  refine isStationarySubadditiveArray_of_identDistrib_succ ?_ fun k n hk hkn ↦ ?_
  · have hF : Measurable fun (x : ℕ → Matrix (Fin d) (Fin d) ℝ) (q : {q : ℕ × ℕ // q.1 < q.2}) ↦
        -Real.log (firstProd (shiftPath q.1.1 x) (q.1.2 - q.1.1) o o) :=
      Measurable.of_eval fun q ↦
        (Real.measurable_log.comp ((measurable_firstProd _ o o).comp (measurable_shiftPath q.1.1))).neg
    convert (hX 1).comp hF using 1
    · funext ω q
      simp only [negLogArray, Nat.add_sub_add_right, Function.comp_apply]
      rfl
    · rfl
  · filter_upwards [ae_forall_entry_pos hX hpos] with ω hω
    have hω' : ∀ l i j, 0 < shiftPath k (fun i ↦ X i ω) l i j := fun l ↦ hω (l + k)
    have h1 := firstProd_diag_pos hω o k
    have h2 := firstProd_diag_pos hω' o (n - k)
    have h3 := Real.log_le_log (mul_pos h1 h2) (mul_le_mul_apply (firstProd_nonneg hω k) (firstProd_nonneg hω' (n - k)) o o o)
    rw [← firstProd_add, Nat.add_sub_cancel' hkn.le, Real.log_mul h1.ne' h2.ne'] at h3
    rw [negLogArray_zero, negLogArray_zero, negLogArray]
    linarith

private theorem integrable_negLogArray [IsProbabilityMeasure P] (hX : IsStationaryProcess X P) (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j)
    (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) (o : Fin d) (n : ℕ) : Integrable (negLogArray X o 0 n) P := by
  refine Integrable.mono' (g := fun ω ↦ n * Real.log d + ∑ k ∈ Finset.range n, logDev (X k ω))
    ((integrable_const _).add (integrable_finsetSum _ fun k _ ↦ integrable_logDev hX hlog k)) ?_ ?_
  · exact ((Real.measurable_log.comp (measurable_firstProd n o o)).neg.comp_aemeasurable
      (IsStationaryProcess.aemeasurable_path hX)).aestronglyMeasurable
  · filter_upwards [ae_forall_entry_pos hX hpos] with ω hω
    rw [negLogArray_zero, norm_neg]
    exact abs_log_firstProd_diag_le hω o n

/-- The means of the array decrease at most linearly. -/
private theorem neg_mul_le_integral_negLogArray [IsProbabilityMeasure P] (hX : IsStationaryProcess X P)
    (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j) (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) (o : Fin d) (n : ℕ) :
    -(Real.log d + ∫ ω, logDev (X 0 ω) ∂P) * n ≤ ∫ ω, negLogArray X o 0 n ω ∂P := by
  have hi : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, logDev (X k ω)) P :=
    integrable_finsetSum _ fun k _ ↦ integrable_logDev hX hlog k
  have h : ∫ ω, -(n * Real.log d + ∑ k ∈ Finset.range n, logDev (X k ω)) ∂P ≤ ∫ ω, negLogArray X o 0 n ω ∂P := by
    refine integral_mono_ae ((integrable_const _).add hi).neg (integrable_negLogArray hX hpos hlog o n) ?_
    filter_upwards [ae_forall_entry_pos hX hpos] with ω hω
    exact neg_le_neg ((le_abs_self _).trans (abs_log_firstProd_diag_le hω o n))
  refine le_trans (le_of_eq ?_) h
  have hk : ∀ k ∈ Finset.range n, ∫ ω, logDev (X k ω) ∂P = ∫ ω, logDev (X 0 ω) ∂P := fun k _ ↦
    ((IsStationaryProcess.identDistrib_apply_zero hX k).comp measurable_logDev).integral_eq
  rw [integral_neg, integral_add (integrable_const _) hi, integral_finsetSum _ fun k _ ↦ integrable_logDev hX hlog k,
    Finset.sum_congr rfl hk]
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The error terms `(2 * logDev (X 0) + 2 * logDev (X n)) / (n + 1)` of the comparison of the
entries tend to zero almost surely. -/
private theorem ae_tendsto_error [IsProbabilityMeasure P] (hX : IsStationaryProcess X P)
    (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))) atTop (𝓝 0) := by
  obtain ⟨Z, -, -, hZ, -⟩ := IsStationaryProcess.exists_tendsto_average hX measurable_logDev (integrable_logDev hX hlog 0)
  filter_upwards [hZ] with ω hω
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h3 := (h1.mul_const (2 * logDev (X 0 ω))).add (((hω.comp (tendsto_add_atTop_nat 1)).sub (h2.mul hω)).const_mul 2)
  simp only [zero_mul, one_mul, sub_self, mul_zero, add_zero] at h3
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The error terms `(2 * logDev (X 0) + 2 * logDev (X n)) / (n + 1)` of the comparison of the
entries tend to zero in `L¹`. -/
private theorem tendsto_eLpNorm_error (hX : IsStationaryProcess X P) (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))) 1 P) atTop (𝓝 0) := by
  have hi : ∀ n : ℕ, Integrable (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))) P := fun n ↦
    (((integrable_logDev hX hlog 0).const_mul 2).add ((integrable_logDev hX hlog n).const_mul 2)).const_mul _
  have h : ∀ n : ℕ, eLpNorm (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))) 1 P =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * (4 * ∫ ω, logDev (X 0 ω) ∂P)) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    congr 1
    have h0 : ∀ ω, ‖((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))‖ =
        ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω)) := fun ω ↦
      Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith [logDev_nonneg (X 0 ω), logDev_nonneg (X n ω)]))
    have hn : ∫ ω, logDev (X n ω) ∂P = ∫ ω, logDev (X 0 ω) ∂P := ((IsStationaryProcess.identDistrib_apply_zero hX n).comp measurable_logDev).integral_eq
    simp_rw [h0]
    rw [integral_const_mul, integral_add ((integrable_logDev hX hlog 0).const_mul 2) ((integrable_logDev hX hlog n).const_mul 2),
      integral_const_mul, integral_const_mul, hn]
    ring
  simp_rw [h]
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa using ENNReal.tendsto_ofReal (h1.mul_const (4 * ∫ ω, logDev (X 0 ω) ∂P))

end Stationary

/-! ### The theorem -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 25.21 (Furstenberg, Kesten): let `X^1, X^2, …` be a stationary
sequence of random `d × d` matrices whose entries are almost surely positive and have integrable
logarithms. Then there is an integrable variable `η` such that, for all `i, j`,
`n⁻¹ log (X^1 ⋯ X^n)_{ij} → η` almost surely and in `L¹`. The variable `η` does not depend on
`i, j`. The book's `X^k` is `X (k - 1)`. The hypotheses on the entries are only asked for the first
matrix; by stationarity they hold for all. -/
theorem exists_integrable_ae_tendsto_and_tendsto_eLpNorm_inv_mul_log_list_prod {d : ℕ} {X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsStationaryProcess X P)
    (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j) (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) :
    ∃ η : Ω → ℝ, Integrable η P ∧ ∀ i j,
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (((List.range n).map fun k ↦ X k ω).prod i j)) atTop (𝓝 (η ω))) ∧
        Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * Real.log (((List.range n).map fun k ↦ X k ω).prod i j) - η ω) 1 P) atTop
          (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ ↦ 0, integrable_zero _ _ _, fun i ↦ i.elim0⟩
  let o : Fin d := ⟨0, hd⟩
  have hint := integrable_negLogArray hX hpos hlog o
  have hc : ⊥ < ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (negLogArray X o 0 n ω : EReal)) P / (n : EReal) := by
    refine (EReal.bot_lt_coe (-(Real.log d + ∫ ω, logDev (X 0 ω) ∂P))).trans_le (le_iInf₂ fun n hn ↦ ?_)
    rw [extIntegral_coe_eq_integral_and_eq_extMean.1 (hint n), ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff,
      le_div_iff₀ (Nat.cast_pos.2 hn)]
    exact neg_mul_le_integral_negLogArray hX hpos hlog o n
  obtain ⟨η, hη, hae, hL1, -⟩ := exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray
    (isStationarySubadditiveArray_negLogArray hX hpos o) (hint 1).lintegral_lt_top hc
  refine ⟨fun ω ↦ -η ω, hη.neg, fun i j ↦ ?_⟩
  -- the comparison of the entries `(i, j)` and `(o, o)`
  have hcomp : ∀ᵐ ω ∂P, ∀ n : ℕ,
      |((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (((List.range (n + 1)).map fun k ↦ X k ω).prod i j) - -η ω| ≤
        |negLogArray X o 0 (n + 1) ω / (n + 1 : ℕ) - η ω| +
          ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω)) := by
    filter_upwards [ae_forall_entry_pos hX hpos] with ω hω n
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (abs_log_firstProd_sub_le hω n i j o) hn
    have h2 := abs_mul ((n + 1 : ℕ) : ℝ)⁻¹
      (Real.log (firstProd (fun k ↦ X k ω) (n + 1) i j) - Real.log (firstProd (fun k ↦ X k ω) (n + 1) o o))
    rw [abs_of_nonneg hn] at h2
    refine le_trans (le_of_eq_of_le ?_ (abs_add_le _ _)) (add_le_add (abs_neg _).le (h2.trans_le h1))
    rw [negLogArray_zero]
    congr 1
    change _ * Real.log (firstProd (fun k ↦ X k ω) (n + 1) i j) - _ = _
    ring
  constructor
  · filter_upwards [hcomp, hae, ae_tendsto_error hX hlog] with ω h1 h2 h3
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    have h4 := ((h2.comp (tendsto_add_atTop_nat 1)).sub_const (η ω)).abs.add h3
    simp only [sub_self, abs_zero, add_zero] at h4
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h1 h4
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h4 := (hL1.comp (tendsto_add_atTop_nat 1)).add (tendsto_eLpNorm_error hX hlog)
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le) fun n ↦ ?_
    have hm : AEStronglyMeasurable
        (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (((List.range (n + 1)).map fun k ↦ X k ω).prod i j) - -η ω) P :=
      (((Real.measurable_log.comp (measurable_firstProd (n + 1) i j)).comp_aemeasurable
        (IsStationaryProcess.aemeasurable_path hX)).const_mul _).aestronglyMeasurable.sub hη.neg.aestronglyMeasurable
    refine (eLpNorm_mono_ae_real (g := (fun ω ↦ |negLogArray X o 0 (n + 1) ω / (n + 1 : ℕ) - η ω|) +
      fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * logDev (X 0 ω) + 2 * logDev (X n ω))) hm (hcomp.mono fun ω h ↦ h n)).trans ?_
    refine (eLpNorm_add_le le_rfl).trans (add_le_add (le_of_eq ?_) le_rfl)
    exact eLpNorm_norm _ (((hint (n + 1)).div_const _).sub hη).aestronglyMeasurable

end Main

end Kallenberg.Internal.ErgodicTheory
