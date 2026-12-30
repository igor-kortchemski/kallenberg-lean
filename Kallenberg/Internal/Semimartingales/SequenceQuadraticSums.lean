/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Quadratic sums and running maxima of a real sequence

For a real sequence `x`, the quadratic sum `q_n = x_0² + Σ_{k < n} (x_{k+1} - x_k)²`, the running
maximum `m_n` of `|x|`, their combination `D_n = √(q_n + m_n²)` and the weights `x_n / D_n`:
monotonicity, and bounds of sums over the steps where `D` is multiplied by at most `4`, or by more.
-/

@[expose] public section

open scoped Topology BigOperators

namespace Kallenberg.Internal.Semimartingales

namespace PathwiseDavis

/-- The increment `x_{n+1} - x_n` of a real sequence. -/
noncomputable def pathIncrement (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1) - x n

/-- The quadratic sum `q_n = x_0^2 + Σ_{k < n} (x_{k+1} - x_k)^2`. -/
noncomputable def pathQuadSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x 0 ^ 2 + ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2

/-- The running maximum `m_n = max_{k ≤ n} |x_k|`. -/
noncomputable def pathMax (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |x k|)

/-- The total square root `D_n = √(q_n + m_n^2)`. -/
noncomputable def pathTotal (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (pathQuadSum x n + (pathMax x n) ^ 2)

/-- The normalized weight `h_n = x_n / D_n`, with `h_n = 0` if `D_n = 0`. -/
noncomputable def pathWeight (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if pathTotal x n = 0 then 0 else x n / pathTotal x n

/-- The weighted sum `H = Σ_{n < N} h_n (x_{n+1} - x_n)`. -/
noncomputable def pathWeightedSum (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, pathWeight x n * pathIncrement x n

/-- The values up to `n` are at most the running maximum in absolute value. -/
theorem abs_le_pathMax {x : ℕ → ℝ} {k n : ℕ} (hk : k ≤ n) : |x k| ≤ pathMax x n := by
  unfold pathMax
  exact Finset.le_sup' (f := fun k => |x k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A bound of the absolute values up to `n` is a bound of the running maximum. -/
theorem pathMax_le_of_forall {x : ℕ → ℝ} {n : ℕ} {M : ℝ} (h : ∀ k ≤ n, |x k| ≤ M) :
    pathMax x n ≤ M := by
  unfold pathMax
  exact Finset.sup'_le (s := Finset.range (n + 1)) (f := fun k => |x k|) Finset.nonempty_range_add_one
    (fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- The running maximum is nonnegative. -/
theorem pathMax_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ pathMax x n :=
  le_trans (abs_nonneg (x 0)) (abs_le_pathMax (Nat.zero_le n))

/-- The running maximum is nondecreasing, in one step. -/
theorem pathMax_le_succ (x : ℕ → ℝ) (n : ℕ) : pathMax x n ≤ pathMax x (n + 1) := by
  apply pathMax_le_of_forall
  intro k hk
  exact abs_le_pathMax (Nat.le_succ_of_le hk)

/-- The quadratic sum is nonnegative. -/
theorem pathQuadSum_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ pathQuadSum x n := by
  unfold pathQuadSum
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The quadratic sum increases in one step by the square of the increment. -/
theorem pathQuadSum_succ (x : ℕ → ℝ) (n : ℕ) :
    pathQuadSum x (n + 1) = pathQuadSum x n + (x (n + 1) - x n) ^ 2 := by
  unfold pathQuadSum
  rw [Finset.sum_range_succ]
  ring

/-- The quadratic sum is nondecreasing, in one step. -/
theorem pathQuadSum_le_succ (x : ℕ → ℝ) (n : ℕ) :
    pathQuadSum x n ≤ pathQuadSum x (n + 1) := by
  rw [pathQuadSum_succ]
  nlinarith [sq_nonneg (x (n + 1) - x n)]

/-- The quadratic sum is nondecreasing. -/
theorem pathQuadSum_mono {x : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    pathQuadSum x m ≤ pathQuadSum x n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (pathQuadSum_le_succ x _)

/-- The total square root `D_n` is nonnegative. -/
theorem pathTotal_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ pathTotal x n :=
  Real.sqrt_nonneg _

/-- The square of `D_n` is `q_n + m_n^2`. -/
theorem pathTotal_sq (x : ℕ → ℝ) (n : ℕ) :
    (pathTotal x n) ^ 2 = pathQuadSum x n + (pathMax x n) ^ 2 := by
  unfold pathTotal
  rw [Real.sq_sqrt (by nlinarith [pathQuadSum_nonneg x n, sq_nonneg (pathMax x n)])]

/-- The running maximum is at most `D_n`. -/
theorem pathMax_le_pathTotal (x : ℕ → ℝ) (n : ℕ) : pathMax x n ≤ pathTotal x n := by
  have h : (pathMax x n) ^ 2 ≤ (pathTotal x n) ^ 2 := by
    rw [pathTotal_sq]
    nlinarith [pathQuadSum_nonneg x n]
  have h' := (sq_le_sq.mp h)
  simpa [abs_of_nonneg (pathMax_nonneg x n), abs_of_nonneg (pathTotal_nonneg x n)] using h'

/-- The total square root `D_n` is nondecreasing, in one step. -/
theorem pathTotal_le_succ (x : ℕ → ℝ) (n : ℕ) : pathTotal x n ≤ pathTotal x (n + 1) := by
  unfold pathTotal
  apply Real.sqrt_le_sqrt
  nlinarith [pathQuadSum_le_succ x n, pathMax_le_succ x n, pathMax_nonneg x n]

/-- The square root of the quadratic sum is at most `D_n`. -/
theorem sqrt_pathQuadSum_le_pathTotal (x : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (pathQuadSum x n) ≤ pathTotal x n := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (pathMax x n)]

/-- The weights `h_n` are in `[-1, 1]`. -/
theorem abs_pathWeight_le_one (x : ℕ → ℝ) (n : ℕ) : |pathWeight x n| ≤ 1 := by
  unfold pathWeight
  split_ifs with hD
  · simp
  · rw [abs_div]
    have hDpos : 0 < pathTotal x n := lt_of_le_of_ne (pathTotal_nonneg x n) (Ne.symm hD)
    rw [abs_of_pos hDpos]
    have hx_le : |x n| ≤ pathMax x n := abs_le_pathMax (le_refl n)
    have hm_le : pathMax x n ≤ pathTotal x n := pathMax_le_pathTotal x n
    exact (div_le_one hDpos).mpr (le_trans hx_le hm_le)

/-- The function equal to `s` for `s ≤ R` and to `2 R - R² / s` for `s > R`, used to bound the sum
over the small steps. -/
private noncomputable def pathAux (R s : ℝ) : ℝ :=
  if s ≤ R then s else 2 * R - R ^ 2 / s

private lemma pathAux_nonneg {R s : ℝ} (hR0 : 0 ≤ R) (hs : 0 ≤ s) : 0 ≤ pathAux R s := by
  unfold pathAux
  split_ifs with h
  · exact hs
  · have hRs : R < s := lt_of_not_ge h
    have hspos : 0 < s := lt_of_le_of_lt hR0 hRs
    have hdiv : R ^ 2 / s ≤ R := by
      rw [div_le_iff₀ hspos]
      nlinarith
    linarith

private lemma pathAux_le_two_mul {R s : ℝ} (hR0 : 0 ≤ R) (hs : 0 ≤ s) :
    pathAux R s ≤ 2 * R := by
  unfold pathAux
  split_ifs with h
  · linarith
  · have hRs : R < s := lt_of_not_ge h
    have hspos : 0 < s := lt_of_le_of_lt hR0 hRs
    have hdiv0 : 0 ≤ R ^ 2 / s := div_nonneg (sq_nonneg R) hs
    linarith

private lemma pathAux_mono {R s t : ℝ} (hR0 : 0 ≤ R) (hst : s ≤ t) :
    pathAux R s ≤ pathAux R t := by
  unfold pathAux
  split_ifs with h1 h2
  · exact hst
  · have hRt : R < t := lt_of_not_ge h2
    have htpos : 0 < t := lt_of_le_of_lt hR0 hRt
    have hdiv : R ^ 2 / t ≤ R := by
      rw [div_le_iff₀ htpos]
      nlinarith
    linarith
  · have hsR : R < s := lt_of_not_ge h1
    linarith
  · have hsR : R < s := lt_of_not_ge h1
    have hspos : 0 < s := lt_of_le_of_lt hR0 hsR
    have hdivle : R ^ 2 / t ≤ R ^ 2 / s :=
      div_le_div_of_nonneg_left (sq_nonneg R) hspos hst
    linarith

private lemma pathAux_eq_of_le {R D : ℝ} (hDpos : 0 < D) (hRD : R ≤ D) :
    pathAux R D = 2 * R - R ^ 2 / D := by
  unfold pathAux
  rcases eq_or_lt_of_le hRD with rfl | hlt
  · rw [ite_eq_left le_rfl]
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hlt)]

private lemma small_step_bound {R D D' u' : ℝ}
    (hR0 : 0 ≤ R) (hD0 : 0 ≤ D) (hD0' : 0 ≤ D')
    (hDle : D ≤ D') (hsmall : D' ≤ 4 * D)
    (hu' : u' ≤ 2 * min (R ^ 2) (D' ^ 2)) :
    u' * (1 / D - 1 / D') ≤ 32 * (pathAux R D' - pathAux R D) := by
  by_cases hD : D = 0
  · subst D
    have hD' : D' = 0 := le_antisymm (by simpa using hsmall) hD0'
    subst D'
    simp [pathAux]
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
    have hD'pos : 0 < D' := lt_of_lt_of_le hDpos hDle
    have hdiff : 1 / D - 1 / D' = (D' - D) / (D * D') := by
      field_simp
    have hnn : 0 ≤ 1 / D - 1 / D' := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hDle) (mul_nonneg hD0 hD0')
    by_cases hval : D' ≤ R
    · have hDleR : D ≤ R := le_trans hDle hval
      have hmin : min (R ^ 2) (D' ^ 2) = D' ^ 2 := by
        apply min_eq_right
        exact pow_le_pow_left₀ hD0' hval 2
      have hu'_le : u' ≤ 2 * D' ^ 2 := by simpa [hmin] using hu'
      have hF : pathAux R D' - pathAux R D = D' - D := by
        unfold pathAux
        rw [ite_eq_left hval, ite_eq_left hDleR]
      have hterm : u' * (1 / D - 1 / D') ≤ 2 * D' ^ 2 * (1 / D - 1 / D') :=
        mul_le_mul_of_nonneg_right hu'_le hnn
      have hstep : 2 * D' ^ 2 * (1 / D - 1 / D') ≤ 8 * (D' - D) := by
        rw [hdiff]
        have hD'div : D' / D ≤ 4 := (div_le_iff₀ hDpos).mpr (by linarith)
        have hcalc : 2 * D' ^ 2 * ((D' - D) / (D * D')) = 2 * (D' / D) * (D' - D) := by
          field_simp
        rw [hcalc]
        nlinarith
      rw [hF]
      nlinarith
    · have hRD' : R < D' := lt_of_not_ge hval
      by_cases hRleD : R ≤ D
      · have hFD : pathAux R D = 2 * R - R ^ 2 / D := pathAux_eq_of_le hDpos hRleD
        have hFD' : pathAux R D' = 2 * R - R ^ 2 / D' := pathAux_eq_of_le hD'pos hRD'.le
        have hF : pathAux R D' - pathAux R D = R ^ 2 * (1 / D - 1 / D') := by
          rw [hFD', hFD, hdiff]
          field_simp
          ring
        have hmin : min (R ^ 2) (D' ^ 2) = R ^ 2 := by
          apply min_eq_left
          have hle : R ≤ D' := hRD'.le
          exact pow_le_pow_left₀ hR0 hle 2
        have hu'_le : u' ≤ 2 * R ^ 2 := by simpa [hmin] using hu'
        have hterm : u' * (1 / D - 1 / D') ≤ 2 * R ^ 2 * (1 / D - 1 / D') :=
          mul_le_mul_of_nonneg_right hu'_le hnn
        have hmono : 0 ≤ pathAux R D' - pathAux R D :=
          sub_nonneg.mpr (pathAux_mono hR0 hDle)
        rw [hF] at hmono ⊢
        nlinarith
      · have hDltR : D < R := lt_of_not_ge hRleD
        have hFD : pathAux R D = D := by
          unfold pathAux
          rw [ite_eq_left hDltR.le]
        have hFD' : pathAux R D' = 2 * R - R ^ 2 / D' := by
          unfold pathAux
          rw [ite_eq_right (not_le.mpr hRD')]
        have hF : pathAux R D' - pathAux R D = (2 * R - R ^ 2 / D') - D := by
          rw [hFD', hFD]
        have hmin : min (R ^ 2) (D' ^ 2) = R ^ 2 := by
          apply min_eq_left
          exact pow_le_pow_left₀ hR0 hRD'.le 2
        have hu'_le : u' ≤ 2 * R ^ 2 := by simpa [hmin] using hu'
        have hterm : u' * (1 / D - 1 / D') ≤ 2 * R ^ 2 * (1 / D - 1 / D') :=
          mul_le_mul_of_nonneg_right hu'_le hnn
        have hmain : 2 * R ^ 2 * (1 / D - 1 / D') ≤ 32 * ((2 * R - R ^ 2 / D') - D) := by
          rw [hdiff]
          have hden : 0 < D * D' := mul_pos hDpos hD'pos
          have hlhs : 2 * R ^ 2 * ((D' - D) / (D * D')) = (2 * R ^ 2 * (D' - D)) / (D * D') := by
            ring
          rw [hlhs, div_le_iff₀ hden]
          have hrhs : 32 * ((2 * R - R ^ 2 / D') - D) * (D * D') =
              32 * D * ((2 * R - D) * D' - R ^ 2) := by
            field_simp
            ring
          rw [hrhs]
          have hRpos : 0 < R := lt_trans hDpos hDltR
          have hRD : R ≤ 4 * D := le_trans hRD'.le hsmall
          have h1 : 2 * R ^ 2 ≤ 32 * D * R := by nlinarith
          have h2 : R * (D' - D) ≤ (2 * R - D) * D' - R ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hDltR.le) (sub_nonneg.mpr hRD'.le)]
          have hD'D : 0 ≤ D' - D := sub_nonneg.mpr hDle
          have h3 : 2 * R ^ 2 * (D' - D) ≤ 32 * D * R * (D' - D) :=
            mul_le_mul_of_nonneg_right h1 hD'D
          have h4 : 32 * D * R * (D' - D) ≤ 32 * D * ((2 * R - D) * D' - R ^ 2) := by
            have hD0' : 0 ≤ 32 * D := by positivity
            have := mul_le_mul_of_nonneg_left h2 hD0'
            nlinarith
          linarith
        rw [hF]
        linarith

/-- Let `D` be nondecreasing, `R ≤ D N` and `0 ≤ u n ≤ 2 min (R², (D n)²)`. The sum of
`(u (n + 1) - u n) / D n` over the small steps, where `D (n + 1) ≤ 4 D n`, is at most `66 R` plus
twice the sum of `D (n + 1) + D n` over the other steps. -/
theorem sum_filter_not_four_mul_lt_sub_div_le {D u : ℕ → ℝ} {R : ℝ} {N : ℕ}
    (hR0 : 0 ≤ R)
    (hD0 : ∀ n ≤ N + 1, 0 ≤ D n)
    (hDmono : ∀ n, n < N → D n ≤ D (n + 1))
    (hRN : R ≤ D N)
    (hu0 : ∀ n ≤ N, 0 ≤ u n)
    (hu_bound : ∀ n ≤ N, u n ≤ 2 * min (R ^ 2) (D n ^ 2)) :
    ∑ n ∈ (Finset.range N).filter (fun n => ¬ 4 * D n < D (n + 1)),
        (u (n + 1) - u n) / D n
      ≤ 66 * R + 2 * ∑ n ∈ (Finset.range N).filter (fun n => 4 * D n < D (n + 1)),
        (D (n + 1) + D n) := by
  let P : ℕ → Prop := fun n => 4 * D n < D (n + 1)
  let small := (Finset.range N).filter (fun n => ¬ P n)
  let big := (Finset.range N).filter P
  let v : ℕ → ℝ := fun n => u n / D n
  have hsmallN : ∀ n ∈ small, n < N := by
    intro n hn
    exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hbigN : ∀ n ∈ big, n < N := by
    intro n hn
    exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hstep_id : ∀ n ∈ small, (u (n + 1) - u n) / D n =
      (v (n + 1) - v n) + u (n + 1) * (1 / D n - 1 / D (n + 1)) := by
    intro n hn
    have hnN := hsmallN n hn
    have hsmall : ¬ P n := (Finset.mem_filter.mp hn).2
    have hDle : D n ≤ D (n + 1) := hDmono n hnN
    have hDn0 := hD0 n (Nat.le_succ_of_le hnN.le)
    by_cases hzero : D n = 0
    · have hD' : D (n + 1) = 0 := by
        have h1 : D (n + 1) ≤ 4 * D n := le_of_not_gt hsmall
        rw [hzero] at h1
        have h0 := hD0 (n + 1) (Nat.succ_le_succ hnN.le)
        linarith
      have hu1 : u (n + 1) = 0 := by
        have hle := hu_bound (n + 1) (Nat.succ_le_of_lt hnN)
        have hmin0 : min (R ^ 2) (D (n + 1) ^ 2) = 0 := by
          rw [hD', show (0 : ℝ) ^ 2 = 0 by norm_num, min_eq_right (sq_nonneg R)]
        rw [hmin0, mul_zero] at hle
        linarith [hu0 (n + 1) (Nat.succ_le_of_lt hnN)]
      have hun : u n = 0 := by
        have hle := hu_bound n hnN.le
        have hmin0 : min (R ^ 2) (D n ^ 2) = 0 := by
          rw [hzero, show (0 : ℝ) ^ 2 = 0 by norm_num, min_eq_right (sq_nonneg R)]
        rw [hmin0, mul_zero] at hle
        linarith [hu0 n hnN.le]
      simp [v, hzero, hD', hu1, hun]
    · have hDpos : 0 < D n := lt_of_le_of_ne hDn0 (Ne.symm hzero)
      have hD'pos : 0 < D (n + 1) := lt_of_lt_of_le hDpos hDle
      simp only [v]
      field_simp
      ring
  have hS : ∑ n ∈ small, (u (n + 1) - u n) / D n =
      (∑ n ∈ small, (v (n + 1) - v n)) +
        ∑ n ∈ small, u (n + 1) * (1 / D n - 1 / D (n + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n hn => hstep_id n hn)
  have v_nonneg : ∀ n ≤ N, 0 ≤ v n := by
    intro n hn
    exact div_nonneg (hu0 n hn) (hD0 n (Nat.le_succ_of_le hn))
  have v_le : ∀ n ≤ N, v n ≤ 2 * D n := by
    intro n hn
    have hle := hu_bound n hn
    have h0n := hD0 n (Nat.le_succ_of_le hn)
    by_cases hz : D n = 0
    · simp [v, hz]
    · have hpos : 0 < D n := lt_of_le_of_ne h0n (Ne.symm hz)
      have hmin : min (R ^ 2) (D n ^ 2) ≤ D n ^ 2 := min_le_right _ _
      have hle' : u n ≤ 2 * D n ^ 2 := by nlinarith
      calc v n = u n / D n := rfl
        _ ≤ (2 * D n ^ 2) / D n := div_le_div_of_nonneg_right hle' h0n
        _ = 2 * D n := by field_simp
  have v_N : v N ≤ 2 * R := by
    have hle := hu_bound N le_rfl
    have h0N := hD0 N (Nat.le_succ N)
    have hmin : min (R ^ 2) (D N ^ 2) = R ^ 2 := by
      apply min_eq_left
      exact pow_le_pow_left₀ hR0 hRN 2
    have huN : u N ≤ 2 * R ^ 2 := by simpa [hmin] using hle
    by_cases hz : D N = 0
    · have hRz : R = 0 := le_antisymm (by simpa [hz] using hRN) hR0
      simp [v, hz, hRz]
    · have hpos : 0 < D N := lt_of_le_of_ne h0N (Ne.symm hz)
      calc v N = u N / D N := rfl
        _ ≤ (2 * R ^ 2) / D N := div_le_div_of_nonneg_right huN h0N
        _ ≤ 2 * R := by
          rw [div_le_iff₀ hpos]
          nlinarith [mul_le_mul_of_nonneg_left hRN hR0]
  have hA : ∑ n ∈ small, (v (n + 1) - v n) ≤ 2 * R + 2 * ∑ n ∈ big, (D (n + 1) + D n) := by
    have hsplit : ∑ n ∈ small, (v (n + 1) - v n) =
        ∑ n ∈ Finset.range N, (v (n + 1) - v n) - ∑ n ∈ big, (v (n + 1) - v n) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.range N) P (fun n => v (n + 1) - v n)
      dsimp [small, big] at h ⊢
      linarith
    have htot : ∑ n ∈ Finset.range N, (v (n + 1) - v n) = v N - v 0 := by
      exact Finset.sum_range_sub v N
    have hvN0 : v N - v 0 ≤ 2 * R := by
      have hv0 : 0 ≤ v 0 := v_nonneg 0 (Nat.zero_le N)
      linarith
    have hneg : - ∑ n ∈ big, (v (n + 1) - v n) ≤ 2 * ∑ n ∈ big, (D (n + 1) + D n) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ n ∈ big, -(v (n + 1) - v n)
          ≤ ∑ n ∈ big, (2 * D n + 2 * D (n + 1)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hnN := hbigN n hn
            have hv0 := v_nonneg n hnN.le
            have hv1 := v_nonneg (n + 1) (Nat.succ_le_of_lt hnN)
            have hle0 := v_le n hnN.le
            have hle1 := v_le (n + 1) (Nat.succ_le_of_lt hnN)
            linarith
        _ = 2 * ∑ n ∈ big, (D (n + 1) + D n) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            ring
    linarith
  have hB : ∑ n ∈ small, u (n + 1) * (1 / D n - 1 / D (n + 1)) ≤ 64 * R := by
    have hterm : ∀ n ∈ small, u (n + 1) * (1 / D n - 1 / D (n + 1)) ≤
        32 * (pathAux R (D (n + 1)) - pathAux R (D n)) := by
      intro n hn
      have hnN := hsmallN n hn
      have hsmall : ¬ P n := (Finset.mem_filter.mp hn).2
      have hDle : D n ≤ D (n + 1) := hDmono n hnN
      have hDs : D (n + 1) ≤ 4 * D n := le_of_not_gt hsmall
      exact small_step_bound hR0 (hD0 n (Nat.le_succ_of_le hnN.le))
        (hD0 (n + 1) (Nat.succ_le_succ hnN.le)) hDle hDs
        (hu_bound (n + 1) (Nat.succ_le_of_lt hnN))
    calc ∑ n ∈ small, u (n + 1) * (1 / D n - 1 / D (n + 1))
        ≤ ∑ n ∈ small, 32 * (pathAux R (D (n + 1)) - pathAux R (D n)) :=
          Finset.sum_le_sum hterm
      _ = 32 * ∑ n ∈ small, (pathAux R (D (n + 1)) - pathAux R (D n)) := by
          rw [Finset.mul_sum]
      _ ≤ 32 * ∑ n ∈ Finset.range N, (pathAux R (D (n + 1)) - pathAux R (D n)) := by
          have hnonneg : ∀ n ∈ Finset.range N, n ∉ small → 0 ≤ pathAux R (D (n + 1)) - pathAux R (D n) := by
            intro n hn _
            have hnN := Finset.mem_range.mp hn
            exact sub_nonneg.mpr (pathAux_mono hR0 (hDmono n hnN))
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) hnonneg
          nlinarith
      _ ≤ 32 * (2 * R) := by
          have htot : ∑ n ∈ Finset.range N, (pathAux R (D (n + 1)) - pathAux R (D n)) =
              pathAux R (D N) - pathAux R (D 0) := by
            exact Finset.sum_range_sub (fun n => pathAux R (D n)) N
          have hle : pathAux R (D N) - pathAux R (D 0) ≤ 2 * R := by
            have h1 : pathAux R (D N) ≤ 2 * R := pathAux_le_two_mul hR0 (hD0 N (Nat.le_succ N))
            have h2 : 0 ≤ pathAux R (D 0) := pathAux_nonneg hR0 (hD0 0 (Nat.zero_le (N + 1)))
            linarith
          calc 32 * ∑ n ∈ Finset.range N, (pathAux R (D (n + 1)) - pathAux R (D n))
              = 32 * (pathAux R (D N) - pathAux R (D 0)) := by rw [htot]
            _ ≤ 32 * (2 * R) := by nlinarith
      _ = 64 * R := by ring
  rw [hS]
  linarith

/-- An increment is at most `D_{n+1}` in absolute value. -/
theorem abs_pathIncrement_le_pathTotal_succ (x : ℕ → ℝ) (n : ℕ) :
    |pathIncrement x n| ≤ pathTotal x (n + 1) := by
  have hsq : (pathIncrement x n) ^ 2 ≤ (pathTotal x (n + 1)) ^ 2 := by
    unfold pathIncrement
    rw [pathTotal_sq, pathQuadSum_succ]
    nlinarith [pathQuadSum_nonneg x n, sq_nonneg (pathMax x (n + 1))]
  have h := sq_le_sq.mp hsq
  simpa [abs_of_nonneg (pathTotal_nonneg x (n + 1))] using h

/-- An increment is at most the square root of the next quadratic sum in absolute value. -/
theorem abs_pathIncrement_le_sqrt_pathQuadSum_succ (x : ℕ → ℝ) (n : ℕ) :
    |pathIncrement x n| ≤ Real.sqrt (pathQuadSum x (n + 1)) := by
  have hsq : (pathIncrement x n) ^ 2 ≤ (Real.sqrt (pathQuadSum x (n + 1))) ^ 2 := by
    unfold pathIncrement
    rw [Real.sq_sqrt (pathQuadSum_nonneg x (n + 1)), pathQuadSum_succ]
    nlinarith [pathQuadSum_nonneg x n]
  have h := sq_le_sq.mp hsq
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using h

private lemma abs_pathIncrement_le_two_mul_pathMax_succ (x : ℕ → ℝ) (n : ℕ) :
    |pathIncrement x n| ≤ 2 * pathMax x (n + 1) := by
  calc |pathIncrement x n| = |x (n + 1) - x n| := rfl
    _ ≤ |x (n + 1)| + |x n| := abs_sub _ _
    _ ≤ pathMax x (n + 1) + pathMax x (n + 1) := by
        gcongr
        · exact abs_le_pathMax (le_refl _)
        · exact abs_le_pathMax (Nat.le_succ n)
    _ = 2 * pathMax x (n + 1) := by ring

/-- The running maximum increases in one step by at most the size of the increment. -/
theorem pathMax_succ_le (x : ℕ → ℝ) (n : ℕ) :
    pathMax x (n + 1) ≤ pathMax x n + |pathIncrement x n| := by
  apply pathMax_le_of_forall
  intro k hk
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · have hk' : k ≤ n := Nat.lt_succ_iff.mp hlt
    have h1 : |x k| ≤ pathMax x n := abs_le_pathMax hk'
    have h2 : 0 ≤ |pathIncrement x n| := abs_nonneg _
    linarith
  · have h1 : |x (n + 1)| = |x n + pathIncrement x n| := by
      unfold pathIncrement
      ring_nf
    rw [h1]
    calc |x n + pathIncrement x n| ≤ |x n| + |pathIncrement x n| := abs_add_le _ _
      _ ≤ pathMax x n + |pathIncrement x n| := by
          gcongr
          exact abs_le_pathMax (le_refl n)

private lemma pathTotal_le_four_mul_pathMax_of_big (x : ℕ → ℝ) {n : ℕ}
    (hbig : 4 * pathTotal x n < pathTotal x (n + 1)) :
    pathTotal x (n + 1) ≤ 4 * pathMax x (n + 1) := by
  have hD'nonneg : 0 ≤ pathTotal x (n + 1) := pathTotal_nonneg x (n + 1)
  have hm'nonneg : 0 ≤ pathMax x (n + 1) := pathMax_nonneg x (n + 1)
  have hd : (x (n + 1) - x n) ^ 2 ≤ 4 * (pathMax x (n + 1)) ^ 2 := by
    have h1 : |pathIncrement x n| ≤ |2 * pathMax x (n + 1)| := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (pathMax_nonneg x (n + 1)))]
      exact abs_pathIncrement_le_two_mul_pathMax_succ x n
    have h2 := sq_le_sq.mpr h1
    have h3 : (pathIncrement x n) ^ 2 ≤ (2 * pathMax x (n + 1)) ^ 2 := by
      simpa [sq_abs] using h2
    have h3' : (x (n + 1) - x n) ^ 2 ≤ (2 * pathMax x (n + 1)) ^ 2 := by
      simpa [pathIncrement] using h3
    nlinarith [h3']
  have hD2 : (pathTotal x (n + 1)) ^ 2 ≤ (pathTotal x n) ^ 2 + 5 * (pathMax x (n + 1)) ^ 2 := by
    rw [pathTotal_sq, pathTotal_sq, pathQuadSum_succ]
    nlinarith
  have hDlt : (pathTotal x n) ^ 2 < (pathTotal x (n + 1)) ^ 2 / 16 := by
    have h1 : 0 < pathTotal x (n + 1) - 4 * pathTotal x n := by linarith
    have h2 : 0 < pathTotal x (n + 1) + 4 * pathTotal x n := by linarith [pathTotal_nonneg x n]
    have h3 : 0 < (pathTotal x (n + 1) - 4 * pathTotal x n) *
        (pathTotal x (n + 1) + 4 * pathTotal x n) := mul_pos h1 h2
    nlinarith
  have hsq : (pathTotal x (n + 1)) ^ 2 ≤ (4 * pathMax x (n + 1)) ^ 2 := by nlinarith
  have h := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hD'nonneg, abs_of_nonneg (by positivity : 0 ≤ 4 * pathMax x (n + 1))] using h

private lemma pathTotal_le_three_mul_sqrt_pathQuadSum_of_big (x : ℕ → ℝ) {n : ℕ}
    (hbig : 4 * pathTotal x n < pathTotal x (n + 1)) :
    pathTotal x (n + 1) ≤ 3 * Real.sqrt (pathQuadSum x (n + 1)) := by
  let y := Real.sqrt (pathQuadSum x (n + 1))
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hm_le : pathMax x n ≤ pathTotal x n := pathMax_le_pathTotal x n
  have hm_lt : pathMax x n < pathTotal x (n + 1) / 4 := by linarith
  have hD'nonneg : 0 ≤ pathTotal x (n + 1) := pathTotal_nonneg x (n + 1)
  have hd_le : |pathIncrement x n| ≤ y := abs_pathIncrement_le_sqrt_pathQuadSum_succ x n
  have hm' : pathMax x (n + 1) ≤ pathTotal x (n + 1) / 4 + y := by
    have := pathMax_succ_le x n
    linarith
  have hz0 : 0 ≤ pathTotal x (n + 1) / 4 + y := by linarith [hD'nonneg, hy0]
  have hm'sq : (pathMax x (n + 1)) ^ 2 ≤ (pathTotal x (n + 1) / 4 + y) ^ 2 := by
    have hsub : 0 ≤ pathTotal x (n + 1) / 4 + y - pathMax x (n + 1) := sub_nonneg.mpr hm'
    have hsum : 0 ≤ pathTotal x (n + 1) / 4 + y + pathMax x (n + 1) := by
      linarith [hz0, pathMax_nonneg x (n + 1)]
    have := mul_nonneg hsub hsum
    nlinarith
  have hsq : (pathTotal x (n + 1)) ^ 2 ≤ y ^ 2 + (pathTotal x (n + 1) / 4 + y) ^ 2 := by
    rw [pathTotal_sq, Real.sq_sqrt (pathQuadSum_nonneg x (n + 1))]
    nlinarith
  have hQ : 15 * (pathTotal x (n + 1)) ^ 2 - 8 * pathTotal x (n + 1) * y - 32 * y ^ 2 ≤ 0 := by
    nlinarith
  by_contra hle
  have hle' : 3 * y < pathTotal x (n + 1) := lt_of_not_ge hle
  have hu : 0 < pathTotal x (n + 1) - 3 * y := by linarith
  have hpos : 0 < 15 * (pathTotal x (n + 1)) ^ 2 - 8 * pathTotal x (n + 1) * y - 32 * y ^ 2 := by
    nlinarith [sq_pos_of_pos hu, mul_nonneg hu.le hy0, sq_nonneg y]
  linarith

/-- The sum of `D_{n+1}` over the big steps, where `4 D_n < D_{n+1}`, is at most a constant times
each of `D_N`, `m_N` and `√q_N`. -/
theorem sum_filter_four_mul_lt_pathTotal_le (x : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ (Finset.range N).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
        pathTotal x (n + 1)) ≤ (4 / 3) * pathTotal x N ∧
    (∑ n ∈ (Finset.range N).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
        pathTotal x (n + 1)) ≤ (16 / 3) * pathMax x N ∧
    (∑ n ∈ (Finset.range N).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
        pathTotal x (n + 1)) ≤ 4 * Real.sqrt (pathQuadSum x N) := by
  classical
  induction N with
  | zero =>
    have h0 : (∑ n ∈ (Finset.range 0).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
        pathTotal x (n + 1)) = 0 := by simp
    rw [h0]
    exact ⟨mul_nonneg (by norm_num) (pathTotal_nonneg x 0),
      mul_nonneg (by norm_num) (pathMax_nonneg x 0),
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)⟩
  | succ N ih =>
    rcases ih with ⟨hA, hB, hC⟩
    by_cases hbig : 4 * pathTotal x N < pathTotal x (N + 1)
    · have hS : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) =
          (∑ n ∈ (Finset.range N).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
            pathTotal x (n + 1)) + pathTotal x (N + 1) := by
        simp [Finset.sum_filter, Finset.sum_range_succ, hbig]
      have hA' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ (4 / 3) * pathTotal x (N + 1) := by
        rw [hS]
        have : (4 / 3) * pathTotal x N < (1 / 3) * pathTotal x (N + 1) := by linarith
        linarith
      have hB' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ (16 / 3) * pathMax x (N + 1) := by
        have hDle := pathTotal_le_four_mul_pathMax_of_big x hbig
        calc (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
              pathTotal x (n + 1))
            ≤ (4 / 3) * pathTotal x (N + 1) := hA'
          _ ≤ (4 / 3) * (4 * pathMax x (N + 1)) := by nlinarith
          _ = (16 / 3) * pathMax x (N + 1) := by ring
      have hC' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ 4 * Real.sqrt (pathQuadSum x (N + 1)) := by
        have hDle := pathTotal_le_three_mul_sqrt_pathQuadSum_of_big x hbig
        calc (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
              pathTotal x (n + 1))
            ≤ (4 / 3) * pathTotal x (N + 1) := hA'
          _ ≤ (4 / 3) * (3 * Real.sqrt (pathQuadSum x (N + 1))) := by nlinarith
          _ = 4 * Real.sqrt (pathQuadSum x (N + 1)) := by ring
      exact ⟨hA', hB', hC'⟩
    · have hS : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) =
          (∑ n ∈ (Finset.range N).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
            pathTotal x (n + 1)) := by
        simp [Finset.sum_filter, Finset.sum_range_succ, hbig]
      have hA' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ (4 / 3) * pathTotal x (N + 1) := by
        rw [hS]
        have := pathTotal_le_succ x N
        linarith
      have hB' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ (16 / 3) * pathMax x (N + 1) := by
        rw [hS]
        have := pathMax_le_succ x N
        linarith
      have hC' : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 4 * pathTotal x n < pathTotal x (n + 1)),
          pathTotal x (n + 1)) ≤ 4 * Real.sqrt (pathQuadSum x (N + 1)) := by
        rw [hS]
        have hsqrt : Real.sqrt (pathQuadSum x N) ≤ Real.sqrt (pathQuadSum x (N + 1)) :=
          Real.sqrt_le_sqrt (pathQuadSum_le_succ x N)
        linarith
      exact ⟨hA', hB', hC'⟩

/-- The running maximum at `0`. -/
theorem pathMax_zero (x : ℕ → ℝ) : pathMax x 0 = |x 0| := by
  unfold pathMax
  simp

private lemma pathMax_succ_eq_max (x : ℕ → ℝ) (n : ℕ) :
    pathMax x (n + 1) = max (pathMax x n) |x (n + 1)| := by
  apply le_antisymm
  · apply pathMax_le_of_forall
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact le_trans (abs_le_pathMax (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    · exact le_max_right _ _
  · apply max_le
    · exact pathMax_le_succ x n
    · exact abs_le_pathMax (le_refl _)

/-- If the running maximum increases, its new value is the size of the new term. -/
theorem pathMax_succ_eq_abs_of_lt {x : ℕ → ℝ} {n : ℕ}
    (h : pathMax x n < pathMax x (n + 1)) : pathMax x (n + 1) = |x (n + 1)| := by
  have h' : pathMax x n < max (pathMax x n) |x (n + 1)| := by
    simpa [pathMax_succ_eq_max] using h
  rw [pathMax_succ_eq_max]
  by_cases hle : pathMax x n ≤ |x (n + 1)|
  · exact max_eq_right hle
  · have hlt : |x (n + 1)| < pathMax x n := lt_of_not_ge hle
    rw [max_eq_left hlt.le] at h'
    exact absurd h' (lt_irrefl _)

/-- The running maximum is nondecreasing. -/
theorem pathMax_mono {x : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    pathMax x m ≤ pathMax x n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (pathMax_le_succ x _)

end PathwiseDavis

end Kallenberg.Internal.Semimartingales
