/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgeMomentChecks
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Auxiliary results: limits of products of averages of exponentials, for triangular arrays

Let `g x = ∑ k, p k * exp (i ⟪v k, x⟫)`, for weights `p k ≥ 0` of sum `1` and vectors `v k` in `ℝᵈ`
with `∑ k, p k • v k = 0`. The main result `tendsto_tprod_charAverage` gives the limit of the
products `∏' j, g (b n j)` for a triangular array `b` whose rows converge termwise and whose
matrices of second moments converge. -/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.Exchangeability

/-! ### The characteristic average and its quadratic form -/

private noncomputable def charAvg {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (v k) x : ℝ) : ℂ))

private noncomputable def charQuad {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k, p k * (inner ℝ (v k) x) ^ 2

private lemma continuous_charAvg {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Continuous (charAvg p v) := by
  unfold charAvg
  fun_prop

private lemma continuous_charQuad {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    Continuous (charQuad p v) := by
  unfold charQuad
  fun_prop

private lemma charAvg_zero {d K : ℕ} {p : Fin K → ℝ} (v : Fin K → EuclideanSpace ℝ (Fin d))
    (hp1 : ∑ k, p k = 1) : charAvg p v 0 = 1 := by
  simp only [charAvg, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]

private lemma charQuad_zero {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    charQuad p v 0 = 0 := by
  simp [charQuad]

private lemma charQuad_nonneg {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ charQuad p v x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp0 k) (sq_nonneg _)

private lemma norm_charAvg_le_one {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ‖charAvg p v x‖ ≤ 1 :=
  norm_sum_mul_exp_le_one hp0 hp1 fun k ↦ inner ℝ (v k) x

private lemma abs_inner_le {d K : ℕ} (v : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    |inner ℝ (v k) x| ≤ (∑ l, ‖v l‖) * ‖x‖ :=
  (abs_real_inner_le_norm (v k) x).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ norm_nonneg (v l)) (Finset.mem_univ k)) (norm_nonneg x))

private lemma sum_weight_mul_le {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) {f : Fin K → ℝ} {c : ℝ}
    (hf : ∀ k, f k ≤ c) : ∑ k, p k * f k ≤ c := by
  calc ∑ k, p k * f k ≤ ∑ k, p k * c := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf k) (hp0 k)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

private lemma charQuad_le {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    charQuad p v x ≤ ((∑ k, ‖v k‖) * ‖x‖) ^ 2 := by
  refine sum_weight_mul_le hp0 hp1 fun k ↦ ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le v x k) 2

/-! ### Taylor estimates -/

private lemma norm_exp_sub_quad_le {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2)‖ ≤ 3 * |t| ^ 3 := by
  have hz : ‖Complex.I * (t : ℂ)‖ = |t| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * (t : ℂ)) 3
  have hsum : (∑ m ∈ Finset.range 3, (Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ)) =
      1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [hsum, hz] at h
  have h3 : Real.exp |t| ≤ 3 :=
    (Real.exp_le_exp.2 ht).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  calc _ ≤ |t| ^ 3 * Real.exp |t| := h
    _ ≤ |t| ^ 3 * 3 := by gcongr
    _ = 3 * |t| ^ 3 := by ring

private lemma sum_weight_mul_inner {d K : ℕ} {p : Fin K → ℝ} {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hv0 : ∑ k, p k • v k = 0) (x : EuclideanSpace ℝ (Fin d)) : ∑ k, p k * inner ℝ (v k) x = 0 := by
  have h : inner ℝ (∑ k, p k • v k) x = 0 := by rw [hv0, inner_zero_left]
  rw [← h, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm

private lemma norm_charAvg_sub_quad_le {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : (∑ k, ‖v k‖) * ‖x‖ ≤ 1) :
    ‖charAvg p v x - ((1 - charQuad p v x / 2 : ℝ) : ℂ)‖ ≤ 3 * ((∑ k, ‖v k‖) * ‖x‖) ^ 3 := by
  have hpoly : ((1 - charQuad p v x / 2 : ℝ) : ℂ) =
      ∑ k, (p k : ℂ) * (1 + Complex.I * ((inner ℝ (v k) x : ℝ) : ℂ) - ((inner ℝ (v k) x : ℝ) : ℂ) ^ 2 / 2) := by
    have h1 : (∑ k, (p k : ℂ)) = 1 := by exact_mod_cast hp1
    have h2 : (∑ k, (p k : ℂ) * ((inner ℝ (v k) x : ℝ) : ℂ)) = 0 := by exact_mod_cast sum_weight_mul_inner hv0 x
    have h3 : ((charQuad p v x : ℝ) : ℂ) = ∑ k, (p k : ℂ) * ((inner ℝ (v k) x : ℝ) : ℂ) ^ 2 := by
      simp only [charQuad]
      push_cast
      rfl
    calc ((1 - charQuad p v x / 2 : ℝ) : ℂ)
        = (∑ k, (p k : ℂ)) + Complex.I * (∑ k, (p k : ℂ) * ((inner ℝ (v k) x : ℝ) : ℂ)) -
            (∑ k, (p k : ℂ) * ((inner ℝ (v k) x : ℝ) : ℂ) ^ 2) / 2 := by
          rw [h1, h2, ← h3]
          push_cast
          ring
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoly, charAvg, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
    (sum_weight_mul_le hp0 hp1 (f := fun k ↦ 3 * |inner ℝ (v k) x| ^ 3) fun k ↦ ?_)
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 k)]
    exact mul_le_mul_of_nonneg_left (norm_exp_sub_quad_le ((abs_inner_le v x k).trans hx)) (hp0 k)
  · have := pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le v x k) 3
    linarith

private lemma norm_charAvg_sub_exp_le {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : (∑ k, ‖v k‖) * ‖x‖ ≤ 1) :
    ‖charAvg p v x - Complex.exp ((-(1 / 2) * charQuad p v x : ℝ) : ℂ)‖ ≤ 4 * ((∑ k, ‖v k‖) * ‖x‖) ^ 3 := by
  set y := (∑ k, ‖v k‖) * ‖x‖
  have hy0 : 0 ≤ y := mul_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k)) (norm_nonneg x)
  have hq0 : 0 ≤ charQuad p v x := charQuad_nonneg hp0 v x
  have hq : charQuad p v x ≤ y ^ 2 := charQuad_le hp0 hp1 v x
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hx
  have h2 : ‖((1 - charQuad p v x / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 2) * charQuad p v x : ℝ) : ℂ)‖ ≤ y ^ 3 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(1 / 2) * charQuad p v x) (by
      rw [abs_le]; constructor <;> linarith)
    calc |Real.exp (-(1 / 2) * charQuad p v x) - (1 - charQuad p v x / 2)|
        = |Real.exp (-(1 / 2) * charQuad p v x) - 1 - (-(1 / 2) * charQuad p v x)| := by congr 1; ring
      _ ≤ (-(1 / 2) * charQuad p v x) ^ 2 := h
      _ ≤ (charQuad p v x) ^ 2 := by nlinarith [sq_nonneg (charQuad p v x)]
      _ ≤ (y ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hq 2
      _ = y ^ 3 * y := by ring
      _ ≤ y ^ 3 := mul_le_of_le_one_right (pow_nonneg hy0 3) hx
  have h1 := norm_charAvg_sub_quad_le hp0 hp1 v hv0 hx
  have h3 := norm_sub_le_norm_sub_add_norm_sub (charAvg p v x) ((1 - charQuad p v x / 2 : ℝ) : ℂ)
    (Complex.exp ((-(1 / 2) * charQuad p v x : ℝ) : ℂ))
  linarith

private lemma norm_charAvg_sub_one_le {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : (∑ k, ‖v k‖) * ‖x‖ ≤ 1) : ‖charAvg p v x - 1‖ ≤ 4 * (∑ k, ‖v k‖) ^ 2 * ‖x‖ ^ 2 := by
  set M := ∑ k, ‖v k‖
  have hy0 : 0 ≤ M * ‖x‖ := mul_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k)) (norm_nonneg x)
  have hq0 : 0 ≤ charQuad p v x := charQuad_nonneg hp0 v x
  have hq : charQuad p v x ≤ (M * ‖x‖) ^ 2 := charQuad_le hp0 hp1 v x
  have h1 := norm_charAvg_sub_quad_le hp0 hp1 v hv0 hx
  have h2 : ‖((1 - charQuad p v x / 2 : ℝ) : ℂ) - 1‖ = charQuad p v x / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring
  have h3 := norm_sub_le_norm_sub_add_norm_sub (charAvg p v x) ((1 - charQuad p v x / 2 : ℝ) : ℂ) 1
  have h4 : (M * ‖x‖) ^ 3 ≤ (M * ‖x‖) ^ 2 := pow_le_pow_of_le_one hy0 hx (by norm_num)
  have h5 : 4 * M ^ 2 * ‖x‖ ^ 2 = 4 * (M * ‖x‖) ^ 2 := by ring
  rw [h5]
  linarith

/-! ### Products and quadratic sums -/

private lemma hasSum_charQuad {d K : ℕ} (p : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (b : ℕ → EuclideanSpace ℝ (Fin d)) (hb : Summable fun j ↦ ‖b j‖ ^ 2) :
    HasSum (fun j ↦ charQuad p v (b j))
      (∑ k, p k * inner ℝ (v k) (Matrix.toEuclideanLin (Matrix.of fun i l ↦ ∑' j, b j i * b j l) (v k))) := by
  simp only [charQuad]
  exact hasSum_sum fun k _ ↦ (hasSum_sq_inner hb (v k)).mul_left (p k)

private lemma sum_tsum_coord_eq {d : ℕ} (b : ℕ → EuclideanSpace ℝ (Fin d)) (hb : Summable fun j ↦ ‖b j‖ ^ 2) :
    ∑ i, ∑' j, b j i * b j i = ∑' j, ‖b j‖ ^ 2 := by
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_coord_mul_coord hb i i]
  refine tsum_congr fun j ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-! ### The tail of a row and the limit -/

private lemma norm_tprod_sub_le {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0) (b : ℕ → EuclideanSpace ℝ (Fin d)) {N : ℕ}
    (hN : ∀ j ≥ N, b j = 0) (hanti : Antitone fun j ↦ ‖b j‖) {S δ : ℝ} (hS : ∑' j, ‖b j‖ ^ 2 ≤ S) (J : ℕ) (hδ0 : 0 ≤ δ)
    (hδ : S / ((J : ℝ) + 1) ≤ δ ^ 2) (hMδ : (∑ k, ‖v k‖) * δ ≤ 1) :
    ‖∏' j, charAvg p v (b j) - (∏ j ∈ Finset.range J, charAvg p v (b j)) *
        Complex.exp ((-(1 / 2) * (∑' j, charQuad p v (b j) - ∑ j ∈ Finset.range J, charQuad p v (b j)) : ℝ) : ℂ)‖ ≤
      4 * (∑ k, ‖v k‖) ^ 3 * δ * S := by
  set M := ∑ k, ‖v k‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k)
  have hzero : ∀ j ∉ Finset.range (J + N), b j = 0 := fun j hj ↦ hN j (by
    rw [Finset.mem_range] at hj; omega)
  have hsum : Summable fun j ↦ ‖b j‖ ^ 2 := summable_of_ne_finset_zero (s := Finset.range (J + N)) fun j hj ↦ by
    simp [hzero j hj]
  have hsmall : ∀ i, ‖b (J + i)‖ ≤ δ := by
    intro i
    have h1 : ((J : ℝ) + 1) * ‖b J‖ ^ 2 ≤ S := by
      calc ((J : ℝ) + 1) * ‖b J‖ ^ 2 = ∑ _j ∈ Finset.range (J + 1), ‖b J‖ ^ 2 := by simp
        _ ≤ ∑ j ∈ Finset.range (J + 1), ‖b j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hanti ?_) 2
            rw [Finset.mem_range] at hj
            omega
        _ ≤ ∑' j, ‖b j‖ ^ 2 := hsum.sum_le_tsum _ fun j _ ↦ sq_nonneg _
        _ ≤ S := hS
    have h2 : ‖b J‖ ^ 2 ≤ δ ^ 2 := by
      refine le_trans ?_ hδ
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (hanti (Nat.le_add_right J i)).trans ((sq_le_sq₀ (norm_nonneg _) hδ0).1 h2)
  have hprod : ∏' j, charAvg p v (b j) =
      (∏ j ∈ Finset.range J, charAvg p v (b j)) * ∏ i ∈ Finset.range N, charAvg p v (b (J + i)) := by
    rw [← Finset.prod_range_add]
    exact tprod_eq_prod fun j hj ↦ by rw [hzero j hj, charAvg_zero v hp1]
  have hquad : ∑' j, charQuad p v (b j) - ∑ j ∈ Finset.range J, charQuad p v (b j) =
      ∑ i ∈ Finset.range N, charQuad p v (b (J + i)) := by
    rw [tsum_eq_sum (s := Finset.range (J + N)) fun j hj ↦ by rw [hzero j hj, charQuad_zero], Finset.sum_range_add]
    ring
  have hexp : Complex.exp ((-(1 / 2) * ∑ i ∈ Finset.range N, charQuad p v (b (J + i)) : ℝ) : ℂ) =
      ∏ i ∈ Finset.range N, Complex.exp ((-(1 / 2) * charQuad p v (b (J + i)) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum]
  rw [hprod, hquad, hexp, ← mul_sub, norm_mul]
  have hP : ‖∏ j ∈ Finset.range J, charAvg p v (b j)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ norm_charAvg_le_one hp0 hp1 v _
  refine (mul_le_of_le_one_left (norm_nonneg _) hP).trans ?_
  refine (norm_prod_sub_prod_le_sum_norm_sub _ _ _ (fun i _ ↦ norm_charAvg_le_one hp0 hp1 v _) fun i _ ↦ ?_).trans ?_
  · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    linarith [charQuad_nonneg hp0 v (b (J + i))]
  calc ∑ i ∈ Finset.range N, ‖charAvg p v (b (J + i)) - Complex.exp ((-(1 / 2) * charQuad p v (b (J + i)) : ℝ) : ℂ)‖
      ≤ ∑ i ∈ Finset.range N, 4 * M ^ 3 * δ * ‖b (J + i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (norm_charAvg_sub_exp_le hp0 hp1 v hv0 ((mul_le_mul_of_nonneg_left (hsmall i) hM0).trans hMδ)).trans ?_
        calc 4 * (M * ‖b (J + i)‖) ^ 3 = 4 * M ^ 3 * ‖b (J + i)‖ * ‖b (J + i)‖ ^ 2 := by ring
          _ ≤ 4 * M ^ 3 * δ * ‖b (J + i)‖ ^ 2 := by
              have := hsmall i
              gcongr
    _ = 4 * M ^ 3 * δ * ∑ i ∈ Finset.range N, ‖b (J + i)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * M ^ 3 * δ * S := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hS) (by positivity)
        refine le_trans ?_ (hsum.sum_le_tsum (Finset.range (J + N)) fun j _ ↦ sq_nonneg _)
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

private lemma tendsto_of_uniform_tail {α : Type*} [PseudoMetricSpace α] (Q : ℕ → α) (F : ℕ → ℕ → α) (G : ℕ → α) (L : α) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hFG : ∀ J, Tendsto (fun n ↦ F n J) atTop (𝓝 (G J))) (hG : Tendsto G atTop (𝓝 L))
    (hFQ : ∀ᶠ J in atTop, ∀ᶠ n in atTop, dist (Q n) (F n J) ≤ ε J) : Tendsto Q atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hr3 : 0 < r / 3 := by linarith
  obtain ⟨J, h1, h2, h3⟩ := ((hε.eventually (Iio_mem_nhds hr3)).and
    ((Metric.tendsto_nhds.1 hG _ hr3).and hFQ)).exists
  filter_upwards [h3, Metric.tendsto_nhds.1 (hFG J) _ hr3] with n h4 h5
  have h6 := dist_triangle4 (Q n) (F n J) (G J) L
  have h7 : ε J < r / 3 := h1
  linarith

/-- The vectors `u k - ∑ l, p l • u l`, for weights `p` of sum `1`, have the weighted mean `0`. -/
theorem sum_smul_sub_sum_smul_eq_zero {d K : ℕ} {p : Fin K → ℝ} (hp1 : ∑ k, p k = 1) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k, p k • (u k - ∑ l, p l • u l) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp1, one_smul, sub_self]

/-- Let `g x = ∑ k, p k * exp (i ⟪v k, x⟫)`, for weights `p k ≥ 0` of sum `1` and vectors `v k` of
`ℝᵈ` with `∑ k, p k • v k = 0`. If `∑ j, ‖b₀ j‖²` is finite, then `∑ j, ‖g (b₀ j) - 1‖` is finite,
so that the product `∏' j, g (b₀ j)` converges absolutely. -/
theorem summable_norm_charAverage_sub_one {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0) (b₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (hb₀ : Summable fun j ↦ ‖b₀ j‖ ^ 2) :
    Summable fun j ↦ ‖∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (v k) (b₀ j) : ℝ) : ℂ)) - 1‖ := by
  change Summable fun j ↦ ‖charAvg p v (b₀ j) - 1‖
  have hnorm : Tendsto (fun j ↦ ‖b₀ j‖) atTop (𝓝 0) := by
    have h := hb₀.tendsto_atTop_zero.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h
  have hsmall : ∀ᶠ j in atTop, (∑ k, ‖v k‖) * ‖b₀ j‖ ≤ 1 := by
    have h := hnorm.const_mul (∑ k, ‖v k‖)
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (hb₀.mul_left (4 * (∑ k, ‖v k‖) ^ 2)) ?_
  filter_upwards [hsmall] with j hj
  rw [norm_norm]
  exact norm_charAvg_sub_one_le hp0 hp1 v hv0 hj

/-- Let `g x = ∑ k, p k * exp (i ⟪v k, x⟫)`, for weights `p k ≥ 0` of sum `1` and vectors `v k` of
`ℝᵈ` with `∑ k, p k • v k = 0`. Let the rows `b n` of a triangular array of vectors of `ℝᵈ` have
finitely many nonzero terms and nonincreasing norms, with `b n j → b₀ j` for every `j` and
`∑' j, b n j (b n j)ᵀ → C` entrywise. Then `∏' j, g (b₀ j)` converges, and
`∏' j, g (b n j) → exp (-(1/2) ∑ k, p k ⟪v k, D (v k)⟫) * ∏' j, g (b₀ j)`, where
`D = C - ∑' j, b₀ j (b₀ j)ᵀ`. That `∑ j, ‖b₀ j‖²` is finite and `D` positive semidefinite is
`summable_norm_sq_and_posSemidef_of_tendsto_coeffs`. Used for [kallenberg2021], Theorem 27.10. -/
theorem tendsto_tprod_charAverage {d K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv0 : ∑ k, p k • v k = 0)
    (b : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (b₀ : ℕ → EuclideanSpace ℝ (Fin d)) (C : Matrix (Fin d) (Fin d) ℝ)
    (hb_fin : ∀ n, ∃ N, ∀ j ≥ N, b n j = 0) (hb_anti : ∀ n, Antitone fun j ↦ ‖b n j‖)
    (hb_lim : ∀ j, Tendsto (fun n ↦ b n j) atTop (𝓝 (b₀ j)))
    (hC : ∀ i l, Tendsto (fun n ↦ ∑' j, b n j i * b n j l) atTop (𝓝 (C i l))) :
    Multipliable (fun j ↦ ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (v k) (b₀ j) : ℝ) : ℂ))) ∧
      Tendsto (fun n ↦ ∏' j, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (v k) (b n j) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp ((-(1 / 2) * ∑ k, p k * inner ℝ (v k)
            (Matrix.toEuclideanLin (C - Matrix.of fun i l ↦ ∑' j, b₀ j i * b₀ j l) (v k)) : ℝ) : ℂ) *
          ∏' j, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (v k) (b₀ j) : ℝ) : ℂ)))) := by
  have hb₀ : Summable fun j ↦ ‖b₀ j‖ ^ 2 := (summable_norm_sq_and_posSemidef_of_tendsto_coeffs b b₀ C hb_fin hb_lim hC).1
  have hmult : Multipliable fun j ↦ charAvg p v (b₀ j) := by
    have h := multipliable_one_add_of_summable (summable_norm_charAverage_sub_one hp0 hp1 v hv0 b₀ hb₀)
    simp only [add_sub_cancel] at h
    exact h
  refine ⟨hmult, ?_⟩
  change Tendsto (fun n ↦ ∏' j, charAvg p v (b n j)) atTop (𝓝 (_ * ∏' j, charAvg p v (b₀ j)))
  have hbsum : ∀ n, Summable fun j ↦ ‖b n j‖ ^ 2 := by
    intro n
    obtain ⟨N, hN⟩ := hb_fin n
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    rw [hN j (by simpa using hj)]
    simp
  -- the quadratic form of `C`, and the limits of the total quadratic sums and of the traces
  set T : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A ↦ ∑ k, p k * inner ℝ (v k) (Matrix.toEuclideanLin A (v k)) with hT
  have hTsub : ∀ A B, T (A - B) = T A - T B := by
    intro A B
    simp only [hT, map_sub, LinearMap.sub_apply, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have hq_lim : Tendsto (fun n ↦ ∑' j, charQuad p v (b n j)) atTop (𝓝 (T C)) := by
    have h : ∀ n, ∑' j, charQuad p v (b n j) = T (Matrix.of fun i l ↦ ∑' j, b n j i * b n j l) := fun n ↦
      (hasSum_charQuad p v (b n) (hbsum n)).tsum_eq
    simp only [h, hT, inner_toEuclideanLin_self_eq_sum, Matrix.of_apply]
    exact tendsto_finsetSum _ fun k _ ↦ (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun l _ ↦
      ((hC i l).const_mul _).mul_const _).const_mul _
  have htr : Tendsto (fun n ↦ ∑' j, ‖b n j‖ ^ 2) atTop (𝓝 (∑ i, C i i)) := by
    simp only [← fun n ↦ sum_tsum_coord_eq (b n) (hbsum n)]
    exact tendsto_finsetSum _ fun i _ ↦ hC i i
  set S : ℝ := |∑ i, C i i| + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have hSev : ∀ᶠ n in atTop, ∑' j, ‖b n j‖ ^ 2 ≤ S :=
    htr.eventually (Iic_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  set M := ∑ k, ‖v k‖
  -- the uniform bound of the terms of index at least `J`
  set δ : ℕ → ℝ := fun J ↦ √(S / ((J : ℝ) + 1)) with hδ
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun J : ℕ ↦ S / ((J : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h.sqrt
  refine tendsto_of_uniform_tail _
    (fun n J ↦ (∏ j ∈ Finset.range J, charAvg p v (b n j)) *
      Complex.exp ((-(1 / 2) * (∑' j, charQuad p v (b n j) - ∑ j ∈ Finset.range J, charQuad p v (b n j)) : ℝ) : ℂ))
    (fun J ↦ (∏ j ∈ Finset.range J, charAvg p v (b₀ j)) *
      Complex.exp ((-(1 / 2) * (T C - ∑ j ∈ Finset.range J, charQuad p v (b₀ j)) : ℝ) : ℂ))
    _ (fun J ↦ 4 * M ^ 3 * δ J * S) ?_ ?_ ?_ ?_
  · simpa using (hδ_lim.const_mul (4 * M ^ 3)).mul_const S
  · intro J
    refine Tendsto.mul ?_ ?_
    · exact tendsto_finsetProd _ fun j _ ↦ ((continuous_charAvg p v).tendsto _).comp (hb_lim j)
    · refine (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_))
      exact hq_lim.sub (tendsto_finsetSum _ fun j _ ↦ ((continuous_charQuad p v).tendsto _).comp (hb_lim j))
  · rw [mul_comm (Complex.exp _)]
    refine hmult.hasProd.tendsto_prod_nat.mul ?_
    refine (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_))
    have h := (hasSum_charQuad p v b₀ hb₀).tendsto_sum_nat.const_sub (T C)
    change Tendsto _ atTop (𝓝 (T _))
    rw [hTsub]
    exact h
  · have hMδ : ∀ᶠ J in atTop, M * δ J ≤ 1 := by
      have h := hδ_lim.const_mul M
      rw [mul_zero] at h
      exact h.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hMδ] with J hJ
    filter_upwards [hSev] with n hn
    obtain ⟨N, hN⟩ := hb_fin n
    rw [dist_eq_norm]
    exact norm_tprod_sub_le hp0 hp1 v hv0 (b n) hN (hb_anti n) hn J (Real.sqrt_nonneg _)
      (Real.sq_sqrt (by positivity)).ge hJ

end Kallenberg.Internal.Exchangeability
