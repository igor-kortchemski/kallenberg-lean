/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.CDF
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries

/-! # Auxiliary results ([kallenberg2021], 5.23, 5.24)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.StrongLaws`: Kronecker's lemma,
elementary estimates on partial sums of `(k + 1) ^ (-s)`, the variance criterion for series of
independent centered variables (through martingale convergence), the Marcinkiewicz–Zygmund strong
laws and their converses, and the Glivenko–Cantelli theorem. -/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Real

/-- **Kronecker's lemma**: if `b` is positive, nondecreasing and tends to infinity, and the
series `∑ x k / b k` converges, then `(b n)⁻¹ * ∑_{k ≤ n} x k` tends to zero. -/
theorem tendsto_inv_mul_sum_range_succ_of_tendsto_sum_div {b x : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) {s : ℝ}
    (hs : Tendsto (fun n ↦ ∑ k ∈ range n, x k / b k) atTop (𝓝 s)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ range (n + 1), x k) atTop (𝓝 0) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ → ℝ, r = fun n ↦ ∑ k ∈ range n, x k / b k - s := ⟨_, rfl⟩
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [hr_def]
    simpa using hs.sub_const s
  have hx : ∀ k, x k = b k * (r (k + 1) - r k) := by
    intro k
    have : r (k + 1) - r k = x k / b k := by
      rw [hr_def]
      simp only [sum_range_succ]
      ring
    rw [this]
    field_simp [(hb_pos k).ne']
  have habel : ∀ n, ∑ k ∈ range (n + 1), x k =
      b n * r (n + 1) - ∑ k ∈ range n, (b (k + 1) - b k) * r (k + 1) - b 0 * r 0 := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, sum_range_one, sum_range_zero]
      rw [hx 0]
      ring
    | succ n ih =>
      rw [sum_range_succ x (n + 1), ih, hx (n + 1),
        sum_range_succ (fun k ↦ (b (k + 1) - b k) * r (k + 1)) n]
      ring
  have hg_nonneg : ∀ k, 0 ≤ b (k + 1) - b k := fun k ↦ sub_nonneg.2 (hb_mono (Nat.le_succ k))
  have hG : ∀ n, ∑ k ∈ range n, (b (k + 1) - b k) = b n - b 0 := fun n ↦ sum_range_sub b n
  have hmid : Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ range n, (b (k + 1) - b k) * r (k + 1))
      atTop (𝓝 0) := by
    have h1 : (fun k ↦ (b (k + 1) - b k) * r (k + 1)) =o[atTop]
        (fun k ↦ b (k + 1) - b k) := by
      have := (Asymptotics.isBigO_refl (fun k ↦ b (k + 1) - b k) atTop).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).2 (hr.comp (tendsto_add_atTop_nat 1)))
      simpa using this
    have h2 := h1.sum_range (fun k ↦ hg_nonneg k)
      (by simp_rw [hG]; exact tendsto_atTop_add_const_right _ _ hb_top)
    simp_rw [hG] at h2
    have h3 : (fun n ↦ b n - b 0) =O[atTop] b := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (sub_nonneg.2 (hb_mono (Nat.zero_le n))), abs_of_pos (hb_pos n)]
      linarith [hb_pos 0]
    refine (h2.trans_isBigO h3).tendsto_div_nhds_zero.congr fun n ↦ ?_
    rw [div_eq_inv_mul]
  have hlast : Tendsto (fun n ↦ (b n)⁻¹ * (b 0 * r 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hb_top).mul_const (b 0 * r 0)
  have hfirst : Tendsto (fun n ↦ (b n)⁻¹ * (b n * r (n + 1))) atTop (𝓝 0) := by
    refine (hr.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp [(hb_pos n).ne']
  have := (hfirst.sub hmid).sub hlast
  simp only [sub_zero] at this
  refine this.congr fun n ↦ ?_
  rw [habel n]
  ring

/-- Tail estimate for `∑ (k + 1) ^ (-s)` with `s > 1`, by comparison with an integral. -/
theorem sum_Ico_add_one_rpow_neg_le {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∑ k ∈ Ico M n, ((k : ℝ) + 1) ^ (-s) ≤ (M : ℝ) ^ (1 - s) / (s - 1) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have anti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Set.Icc (M : ℝ) n) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hM'.trans_le hx.1) hxy (by linarith)
  have h := anti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt (by linarith) hM')
    (fun t ht ↦ Real.rpow_nonneg (hM'.trans ht).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith) hM'] at h
  push_cast at h
  calc ∑ k ∈ Ico M n, ((k : ℝ) + 1) ^ (-s) ≤ -(M : ℝ) ^ (-s + 1) / (-s + 1) := h
    _ = (M : ℝ) ^ (1 - s) / (s - 1) := by
      rw [show -s + 1 = 1 - s by ring, show s - 1 = -(1 - s) by ring, div_neg, neg_div]

/-- Initial-segment estimate for `∑ (k + 1) ^ (-s)` with `0 ≤ s < 1`. -/
theorem sum_range_add_one_rpow_neg_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 1) ^ (-s) ≤ (K : ℝ) ^ (1 - s) / (1 - s) := by
  have anti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Set.Ioc (0 : ℝ) (0 + K)) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-s)) (Set.Icc (0 : ℝ) (0 + K)) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h := anti.sum_le_integral_of_integrableOn hint
  rw [zero_add, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero] at h
  simp only [zero_add] at h
  push_cast at h
  rwa [show -s + 1 = 1 - s by ring] at h

/-- For `s > 1` and `t ≥ 0`, the sum of `(k + 1) ^ (-s) * t ^ s` over the indices with
`t ≤ k + 1` is at most affine in `t`. -/
theorem sum_range_ite_le_rpow_neg_mul_rpow_le {s : ℝ} (hs : 1 < s) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) :
    ∑ k ∈ range n, (if t ≤ (k : ℝ) + 1 then ((k : ℝ) + 1) ^ (-s) * t ^ s else 0) ≤
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)) + 2 ^ s / (s - 1) * t := by
  classical
  obtain ⟨m, hm_def⟩ : ∃ m, m = ⌈t⌉₊ - 1 := ⟨_, rfl⟩
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) ^ (-s) := fun k ↦ Real.rpow_nonneg (by positivity) _
  have hsumm : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s)) := by
    have := (Real.summable_one_div_nat_add_rpow 1 s).2 hs
    refine this.congr fun k ↦ ?_
    rw [abs_of_nonneg (by positivity), one_div, Real.rpow_neg (by positivity)]
  have hZ : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s) := tsum_nonneg hterm_nonneg
  have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht _
  have hfilter : ∑ k ∈ range n, (if t ≤ (k : ℝ) + 1 then ((k : ℝ) + 1) ^ (-s) * t ^ s else 0) ≤
      t ^ s * ∑ k ∈ Ico m n, ((k : ℝ) + 1) ^ (-s) := by
    rw [← sum_filter, mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ by positivity).trans
      (le_of_eq (sum_congr rfl fun k _ ↦ mul_comm _ _))
    intro k hk
    simp only [mem_filter, mem_range] at hk
    have : ⌈t⌉₊ ≤ k + 1 := Nat.ceil_le.2 (by exact_mod_cast hk.2)
    simp only [mem_Ico]
    omega
  refine hfilter.trans ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- here `t ≤ 1`
    have ht1 : t ≤ 1 := by
      have : ⌈t⌉₊ ≤ 1 := by omega
      exact_mod_cast Nat.ceil_le.1 this
    have hts1 : t ^ s ≤ 1 := Real.rpow_le_one ht ht1 (by linarith)
    rw [hm, Nat.Ico_zero_eq_range]
    have h1 : ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-s) ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s) :=
      hsumm.sum_le_tsum _ (fun k _ ↦ hterm_nonneg k)
    have h2 : 0 ≤ ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-s) := sum_nonneg fun k _ ↦ hterm_nonneg k
    have h3 : 0 ≤ 2 ^ s / (s - 1) * t := by
      have : 0 < s - 1 := by linarith
      positivity
    nlinarith
  · have hceil : ⌈t⌉₊ = m + 1 := by omega
    have htm : t ≤ 2 * (m : ℝ) := by
      have h1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
      rw [hceil] at h1
      have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at h1
      linarith
    have hmt : (m : ℝ) ≤ t := by
      have h1 : m ≤ ⌊t⌋₊ := by
        have := Nat.ceil_le_floor_add_one t
        omega
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le ht)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have htail := sum_Ico_add_one_rpow_neg_le hs hm n
    have hs1 : 0 < s - 1 := by linarith
    calc t ^ s * ∑ k ∈ Ico m n, ((k : ℝ) + 1) ^ (-s)
        ≤ (2 * (m : ℝ)) ^ s * ((m : ℝ) ^ (1 - s) / (s - 1)) :=
          mul_le_mul (Real.rpow_le_rpow ht htm (by linarith)) htail
            (sum_nonneg fun k _ ↦ hterm_nonneg k) (Real.rpow_nonneg (by positivity) _)
      _ = 2 ^ s / (s - 1) * m := by
          rw [Real.mul_rpow (by norm_num) hm'.le, mul_div_assoc', mul_assoc,
            ← Real.rpow_add hm', show s + (1 - s) = 1 by ring, Real.rpow_one]
          ring
      _ ≤ (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)) + 2 ^ s / (s - 1) * t := by
          have : 2 ^ s / (s - 1) * (m : ℝ) ≤ 2 ^ s / (s - 1) * t := by gcongr
          linarith

/-- For `0 ≤ s < 1` and `t ≥ 0`, the sum of `(k + 1) ^ (-s) * t ^ s` over the indices with
`k + 1 < t` is at most `t / (1 - s)`. -/
theorem sum_range_ite_lt_rpow_neg_mul_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) :
    ∑ k ∈ range n, (if (k : ℝ) + 1 < t then ((k : ℝ) + 1) ^ (-s) * t ^ s else 0) ≤
      t / (1 - s) := by
  classical
  set K := ⌊t⌋₊ with hK_def
  have hfilter : ∑ k ∈ range n, (if (k : ℝ) + 1 < t then ((k : ℝ) + 1) ^ (-s) * t ^ s else 0) ≤
      t ^ s * ∑ k ∈ range K, ((k : ℝ) + 1) ^ (-s) := by
    rw [← sum_filter, mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ ?_).trans
      (le_of_eq (sum_congr rfl fun k _ ↦ mul_comm _ _))
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      have : k + 1 ≤ K := Nat.le_floor (by exact_mod_cast hk.2.le)
      simp only [mem_range]
      omega
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht _)
  refine hfilter.trans ?_
  rcases ht.eq_or_lt with ht0 | htpos
  · have hK0 : K = 0 := by rw [hK_def, ← ht0, Nat.floor_zero]
    rw [hK0, ← ht0]
    simp
  have hKt : (K : ℝ) ≤ t := Nat.floor_le ht
  have hs1 : 0 < 1 - s := by linarith
  calc t ^ s * ∑ k ∈ range K, ((k : ℝ) + 1) ^ (-s) ≤ t ^ s * ((K : ℝ) ^ (1 - s) / (1 - s)) := by
        gcongr
        exact sum_range_add_one_rpow_neg_le hs0 hs K
    _ ≤ t ^ s * (t ^ (1 - s) / (1 - s)) := by
        gcongr
    _ = t / (1 - s) := by
        rw [mul_div_assoc', ← Real.rpow_add htpos, show s + (1 - s) = 1 by ring, Real.rpow_one]

/-- If `n ^ (-q) * ∑_{k < n} a k` converges, then `n ^ (-q) * a n` tends to zero. -/
theorem tendsto_rpow_neg_mul_of_tendsto_rpow_neg_mul_sum {q : ℝ} {a : ℕ → ℝ}
    {l : ℝ} (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-q) * ∑ k ∈ range n, a k) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-q) * a n) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ q) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
    simpa using this.rpow_const (Or.inl one_ne_zero)
  have hlim := (hratio.mul (h.comp (tendsto_add_atTop_nat 1))).sub h
  rw [one_mul, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, sum_range_succ]
  have e : (1 + (n : ℝ)⁻¹) ^ q * ((n : ℝ) + 1) ^ (-q) = (n : ℝ) ^ (-q) := by
    rw [show 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) * (n : ℝ)⁻¹ by field_simp,
      Real.mul_rpow hn1.le (inv_nonneg.2 hn'.le), Real.inv_rpow hn'.le,
      Real.rpow_neg hn'.le, Real.rpow_neg hn1.le]
    field_simp
  rw [← mul_assoc, e]
  ring

/-- If `n⁻¹ * ∑_{k < n} y k` converges and `y ≥ 0`, then for every `ε > 0`, eventually every
`y k` with `k < n` is at most `ε * n`. -/
theorem eventually_forall_lt_le_mul_of_tendsto_inv_mul_sum {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    {c : ℝ} (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, y k) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, y k ≤ ε * n := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ)) * y n) atTop (𝓝 0) :=
    tendsto_rpow_neg_mul_of_tendsto_rpow_neg_mul_sum (by simpa [Real.rpow_neg_one] using h)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 1))
  set C := ∑ k ∈ range N, y k with hC
  have hC0 : 0 ≤ C := sum_nonneg fun k _ ↦ hy k
  obtain ⟨N', hN'⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max N N')] with n hn k hk
  have hnN' : (N' : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  by_cases hkN : k < N
  · have : y k ≤ C := single_le_sum (fun i _ ↦ hy i) (mem_range.2 hkN)
    have : C < ε * n := by
      rw [div_lt_iff₀ hε] at hN'
      nlinarith
    linarith
  · have hk' := hN k (by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'.2
    have hkpos : (0 : ℝ) < k := by linarith
    rw [Real.rpow_neg_one, inv_mul_lt_iff₀ hkpos] at hk'
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    nlinarith [hk'.1]

/-- **Marcinkiewicz–Zygmund, deterministic part for `p < 1`**: if `0 < p < 1` and the Cesàro
averages of `|a k| ^ p` converge, then `n ^ (-1/p) * ∑_{k < n} a k` tends to zero. -/
theorem tendsto_rpow_neg_inv_mul_sum_of_tendsto_inv_mul_sum_abs_rpow {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, |a k| ^ p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, a k) atTop (𝓝 0) := by
  set r := 1 / p - 1 with hr_def
  have hr : 0 < r := by
    rw [hr_def, sub_pos, lt_div_iff₀ hp, one_mul]
    exact hp1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- choose `ε` with `ε ^ r * (|c| + 1) < δ`
  have hcont : Tendsto (fun ε : ℝ ↦ ε ^ r * (|c| + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ ε ^ r) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hr.ne'] using
        (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto
    simpa using (this.mono_left nhdsWithin_le_nhds).mul_const (|c| + 1)
  obtain ⟨ε, hεδ, hε⟩ := ((hcont.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have hy : ∀ k, 0 ≤ |a k| ^ p := fun k ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hev := eventually_forall_lt_le_mul_of_tendsto_inv_mul_sum hy h hε
  have hbd : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ k ∈ range n, |a k| ^ p ≤ |c| + 1 := by
    filter_upwards [h.eventually (gt_mem_nhds (show c < |c| + 1 by
      linarith [le_abs_self c]))] with n hn using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hev.and hbd).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hle, hcb⟩, hn1⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero]
  have hnq : 0 ≤ (n : ℝ) ^ (-1 / p) := Real.rpow_nonneg hn'.le _
  have hk : ∀ k ∈ range n, |a k| ≤ (ε * n) ^ r * |a k| ^ p := by
    intro k hk
    have hyk := hle k (mem_range.1 hk)
    have e : |a k| = (|a k| ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    calc |a k| = (|a k| ^ p) ^ (1 / p) := e
      _ = (|a k| ^ p) ^ r * (|a k| ^ p) ^ (1 : ℝ) := by
          rw [← Real.rpow_add' (hy k) (by rw [hr_def]; ring_nf; positivity)]
          congr 1
          rw [hr_def]
          ring
      _ ≤ (ε * n) ^ r * |a k| ^ p := by
          rw [Real.rpow_one]
          gcongr
  calc |(n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, a k|
      ≤ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, |a k| := by
        rw [abs_mul, abs_of_nonneg hnq]
        gcongr
        exact abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, (ε * n) ^ r * |a k| ^ p := by
        gcongr with k hkn
        exact hk k hkn
    _ = (n : ℝ) ^ (-1 / p) * ((ε * n) ^ r * ∑ k ∈ range n, |a k| ^ p) := by
        rw [← mul_sum]
    _ = ε ^ r * ((n : ℝ)⁻¹ * ∑ k ∈ range n, |a k| ^ p) := by
        rw [Real.mul_rpow hε.le hn'.le]
        have e : (n : ℝ) ^ (-1 / p) * (n : ℝ) ^ r = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_add hn', hr_def, show -1 / p + (1 / p - 1) = -1 by ring,
            Real.rpow_neg_one]
        rw [← e]
        ring
    _ ≤ ε ^ r * (|c| + 1) := by
        gcongr
    _ < δ := hεδ

/-- Sequences that eventually agree have the same normalized partial-sum limits, for
normalizations tending to zero. -/
theorem tendsto_mul_sum_range_of_eventuallyEq {c a a' : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (ha : ∀ᶠ k in atTop, a k = a' k)
    (h : Tendsto (fun n ↦ c n * ∑ k ∈ range n, a' k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ c n * ∑ k ∈ range n, a k) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  set D := ∑ k ∈ range N, (a k - a' k)
  have := h.add (hc.mul_const D)
  rw [zero_mul, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsplit : ∑ k ∈ range n, (a k - a' k) = D := by
    rw [← sum_range_add_sum_Ico _ hn]
    rw [sum_eq_zero (s := Ico N n) fun k hk ↦ by rw [hN k (mem_Ico.1 hk).1, sub_self], add_zero]
  have : ∑ k ∈ range n, a k = ∑ k ∈ range n, a' k + D := by
    rw [← hsplit, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [this]
  ring

end Real

namespace ENNReal

/-- A real number `t` is at most the number of natural numbers below `t`. -/
theorem ofReal_le_tsum_ite_lt (t : ℝ) :
    ENNReal.ofReal t ≤ ∑' n : ℕ, (if (n : ℝ) < t then (1 : ℝ≥0∞) else 0) := by
  calc ENNReal.ofReal t ≤ ENNReal.ofReal (⌈t⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil t)
    _ = ∑ n ∈ range ⌈t⌉₊, (if (n : ℝ) < t then (1 : ℝ≥0∞) else 0) := by
        rw [ENNReal.ofReal_natCast]
        have h1 : ∀ n ∈ range ⌈t⌉₊, (if (n : ℝ) < t then (1 : ℝ≥0∞) else 0) = 1 :=
          fun n hn ↦ by simp [Nat.lt_ceil.1 (mem_range.1 hn)]
        rw [sum_congr rfl h1]
        simp
    _ ≤ _ := ENNReal.sum_le_tsum _

end ENNReal

namespace Real

/-- For `t ≥ 0`, the number of `k < n` with `k + 1 < t` is at most `t`. -/
theorem sum_range_ite_add_one_lt_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑ k ∈ range n, (if (k : ℝ) + 1 < t then (1 : ℝ) else 0) ≤ t := by
  simpa using sum_range_ite_lt_rpow_neg_mul_rpow_le le_rfl one_pos ht n

/-- Truncation at level `(k + 1) ^ (1 / p)`: weighted second moments of the truncations are
controlled by `|x| ^ p` when `0 < p < 2`. -/
theorem sum_range_rpow_neg_mul_indicator_sq_le {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (x : ℝ)
    (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-(2 / p)) *
        (Set.indicator {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} id x) ^ 2 ≤
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 / p))) + 2 ^ (2 / p) / (2 / p - 1) * |x| ^ p := by
  have hs : 1 < 2 / p := by rw [lt_div_iff₀ hp, one_mul]; exact hp2
  refine le_trans (le_of_eq ?_)
    (sum_range_ite_le_rpow_neg_mul_rpow_le hs (Real.rpow_nonneg (abs_nonneg x) p) n)
  refine sum_congr rfl fun k _ ↦ ?_
  have e : (|x| ^ p) ^ (2 / p) = x ^ 2 := by
    rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hp.ne', Real.rpow_two, sq_abs]
  by_cases h : |x| ^ p ≤ (k : ℝ) + 1
  · simp [Set.indicator, h, e]
  · simp [Set.indicator, h]

/-- Truncation at level `(k + 1) ^ (1 / p)`: weighted first moments of the truncation errors
are controlled by `|x| ^ p` when `p > 1`. -/
theorem sum_range_rpow_neg_mul_abs_sub_indicator_le {p : ℝ} (hp1 : 1 < p) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-(1 / p)) *
        |x - Set.indicator {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} id x| ≤ |x| ^ p / (1 - 1 / p) := by
  have hp : 0 < p := by linarith
  have hs : 1 / p < 1 := by rw [div_lt_one hp]; exact hp1
  refine le_trans (le_of_eq ?_) (sum_range_ite_lt_rpow_neg_mul_rpow_le (by positivity) hs
    (Real.rpow_nonneg (abs_nonneg x) p) n)
  refine sum_congr rfl fun k _ ↦ ?_
  have e : (|x| ^ p) ^ p⁻¹ = |x| := Real.rpow_rpow_inv (abs_nonneg x) hp.ne'
  by_cases h : |x| ^ p ≤ (k : ℝ) + 1
  · simp [Set.indicator, h, not_lt.2 h]
  · simp [Set.indicator, h, lt_of_not_ge h, e]

/-- The truncation at level `(k + 1) ^ (1 / p)` is bounded by that level. -/
theorem abs_indicator_le_rpow {p : ℝ} (hp : 0 < p) (k : ℕ) (x : ℝ) :
    |Set.indicator {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} id x| ≤ ((k : ℝ) + 1) ^ (1 / p) := by
  by_cases h : |x| ^ p ≤ (k : ℝ) + 1
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} from h), id]
    calc |x| = (|x| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((k : ℝ) + 1) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) p) h (by positivity)
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} from h), abs_zero]
    positivity

end Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Events defined through independent random variables are independent. -/
theorem iIndepFun.iIndepSet_preimage {ι β : Type*} [MeasurableSpace β] {X : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {B : ι → Set β}
    (hB : ∀ i, MeasurableSet (B i)) : iIndepSet (fun i ↦ X i ⁻¹' B i) P := by
  rw [iIndepSet_iff_meas_biInter fun i ↦ hX i (hB i)]
  intro s
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind s (sets := B) fun i _ ↦ hB i

/-- For a nonnegative integrable `Y`, the probabilities `P (k + 1 < Y)` are summable. -/
theorem tsum_measure_add_one_lt_ne_top {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hY : Integrable Y P) :
    ∑' k : ℕ, P {ω | (k : ℝ) + 1 < Y ω} ≠ ∞ := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ) + 1 < Y ω} := fun k ↦
    measurableSet_lt measurable_const hYm
  have h1 : ∑' k : ℕ, P {ω | (k : ℝ) + 1 < Y ω} =
      ∫⁻ ω, ∑' k : ℕ, {ω | (k : ℝ) + 1 < Y ω}.indicator 1 ω ∂P := by
    rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hmeas k)).aemeasurable]
    exact tsum_congr fun k ↦ (lintegral_indicator_one (hmeas k)).symm
  rw [h1]
  refine ne_top_of_le_ne_top hY.lintegral_lt_top.ne (lintegral_mono fun ω ↦ ?_)
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  have e : ∑ k ∈ range n, {ω | (k : ℝ) + 1 < Y ω}.indicator (1 : Ω → ℝ≥0∞) ω =
      ENNReal.ofReal (∑ k ∈ range n, if (k : ℝ) + 1 < Y ω then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> norm_num]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h : (k : ℝ) + 1 < Y ω <;> simp [Set.indicator, h]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (Real.sum_range_ite_add_one_lt_le (hY0 ω) n)

/-- The expectation of `Y` is at most the sum of the probabilities `P (n < Y)`. -/
theorem lintegral_ofReal_le_tsum_measure_lt {Y : Ω → ℝ} (hYm : Measurable Y) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ∑' n : ℕ, P {ω | (n : ℝ) < Y ω} := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < Y ω} := fun n ↦
    measurableSet_lt measurable_const hYm
  calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P
      ≤ ∫⁻ ω, ∑' n : ℕ, {ω | (n : ℝ) < Y ω}.indicator 1 ω ∂P := by
        refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_tsum_ite_lt (Y ω)).trans (le_of_eq ?_)
        refine tsum_congr fun n ↦ ?_
        by_cases h : (n : ℝ) < Y ω <;> simp [Set.indicator, h]
    _ = ∑' n : ℕ, P {ω | (n : ℝ) < Y ω} := by
        rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hmeas n)).aemeasurable]
        exact tsum_congr fun n ↦ lintegral_indicator_one (hmeas n)

/-- **Variance criterion** (Kolmogorov): partial sums of independent centered square-integrable
random variables with summable variances converge almost surely. The proof goes through the
almost sure convergence of `L²`-bounded martingales. -/
theorem ae_exists_tendsto_sum_of_summable_variance [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) (hL2 : ∀ k, MemLp (Y k) 2 P)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0) (hsum : Summable fun k ↦ variance (Y k) P) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n ↦ ∑ k ∈ range n, Y k ω) atTop (𝓝 c) := by
  have hYs : ∀ k, StronglyMeasurable (Y k) := fun k ↦ (hY k).stronglyMeasurable
  let ℱ : Filtration ℕ mΩ := Filtration.natural Y hYs
  let f : ℕ → Ω → ℝ := fun n ↦ ∑ k ∈ range (n + 1), Y k
  have hadp : StronglyAdapted ℱ f := by
    intro n
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    exact (Filtration.stronglyAdapted_natural hYs k).mono
      (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  have hint : ∀ n, Integrable (f n) P := fun n ↦
    integrable_finsetSum' _ fun k _ ↦ (hL2 k).integrable one_le_two
  have hmart : Martingale f ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun i ↦ ?_
    have hsub : f (i + 1) - f i = Y (i + 1) := by
      simp only [f]
      rw [sum_range_succ _ (i + 1)]
      abel
    rw [hsub]
    refine (iIndepFun.condExp_natural_ae_eq_of_lt hYs hind (Nat.lt_succ_self i)).trans ?_
    exact Eventually.of_forall fun ω ↦ by simp [hmean]
  set V := ∑' k, variance (Y k) P with hV
  have hbdd : ∀ n, eLpNorm (f n) 1 P ≤ (Real.toNNReal (√V) : ℝ≥0∞) := by
    intro n
    have hfL2 : MemLp (f n) 2 P := memLp_finsetSum' _ fun k _ ↦ hL2 k
    have hmean_f : ∫ ω, f n ω ∂P = 0 := by
      simp only [f, Finset.sum_apply]
      rw [integral_finsetSum _ fun k _ ↦ (hL2 k).integrable one_le_two]
      simp [hmean]
    have hvar : variance (f n) P = ∑ k ∈ range (n + 1), variance (Y k) P :=
      IndepFun.variance_sum (fun k _ ↦ hL2 k) (fun i _ j _ hij ↦ hind.indepFun hij)
    have hvarV : variance (f n) P ≤ V := by
      rw [hvar]
      exact hsum.sum_le_tsum _ (fun k _ ↦ variance_nonneg _ _)
    calc eLpNorm (f n) 1 P ≤ eLpNorm (f n) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ENNReal.ofReal (√(variance (f n) P)) := by
        rw [hfL2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          variance_of_integral_eq_zero hfL2.aemeasurable hmean_f]
        simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
          Real.sqrt_eq_rpow, one_div]
      _ ≤ ENNReal.ofReal (√V) := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hvarV)
      _ = (Real.toNNReal (√V) : ℝ≥0∞) := rfl
  have hconv := hmart.submartingale.exists_ae_tendsto_of_bdd hbdd
  filter_upwards [hconv] with ω ⟨c, hc⟩
  refine ⟨c, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  simpa [f, Finset.sum_apply] using hc

section Quantile

variable {μ : Measure ℝ} {c : ℝ}

/-- For `0 < c < 1`, the set where the distribution function is at least `c` is nonempty and
bounded below. -/
theorem bddBelow_and_nonempty_setOf_le_cdf (hc0 : 0 < c) (hc1 : c < 1) :
    BddBelow {y | c ≤ cdf μ y} ∧ {y | c ≤ cdf μ y}.Nonempty := by
  constructor
  · obtain ⟨y₀, hy₀⟩ := eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hc0))
    refine ⟨y₀, fun y hy ↦ ?_⟩
    by_contra h
    exact absurd (hy₀ y (le_of_not_ge h)) (not_lt.2 hy)
  · obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hc1)).exists
    exact ⟨y, hy.le⟩

/-- The quantile point `sInf {y | c ≤ F y}` lies to the left of every `y` with `c ≤ F y`. -/
theorem sInf_setOf_le_cdf_le (hc0 : 0 < c) (hc1 : c < 1) {y : ℝ} (hy : c ≤ cdf μ y) :
    sInf {y | c ≤ cdf μ y} ≤ y :=
  csInf_le (bddBelow_and_nonempty_setOf_le_cdf hc0 hc1).1 hy

/-- By right continuity, the distribution function at the quantile point `sInf {y | c ≤ F y}`
is at least `c`. -/
theorem le_cdf_sInf_setOf_le_cdf (hc0 : 0 < c) (hc1 : c < 1) :
    c ≤ cdf μ (sInf {y | c ≤ cdf μ y}) := by
  obtain ⟨-, hne⟩ := bddBelow_and_nonempty_setOf_le_cdf (μ := μ) hc0 hc1
  have hright : Tendsto (cdf μ) (𝓝[>] (sInf {y | c ≤ cdf μ y}))
      (𝓝 (cdf μ (sInf {y | c ≤ cdf μ y}))) :=
    ((cdf μ).right_continuous _).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  refine ge_of_tendsto hright (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
  exact le_trans hz ((monotone_cdf μ) hzy.le)

/-- The mass to the left of the quantile point `sInf {y | c ≤ F y}` is at most `c`. -/
theorem measureReal_Iio_sInf_setOf_le_cdf_le [IsProbabilityMeasure μ] (hc0 : 0 < c) (hc1 : c < 1) :
    μ.real (Set.Iio (sInf {y | c ≤ cdf μ y})) ≤ c := by
  have hlt : ∀ y < sInf {y | c ≤ cdf μ y}, cdf μ y < c := fun y hy ↦ by
    by_contra h
    exact absurd (sInf_setOf_le_cdf_le hc0 hc1 (not_lt.1 h)) (not_le.2 hy)
  have hleft : Function.leftLim (cdf μ) (sInf {y | c ≤ cdf μ y}) ≤ c :=
    le_of_tendsto ((monotone_cdf μ).tendsto_leftLim _)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hlt y hy).le)
  have hmeas := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) (sInf {y | c ≤ cdf μ y})
  rw [measure_cdf μ] at hmeas
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal']
  exact max_le (by linarith) hc0.le

end Quantile

end ProbabilityTheory

namespace Kallenberg.Internal.LimitTheorems

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- [kallenberg2021], Theorem 5.23, necessity of the moment condition: if the normalized sums
`n ^ (-1/p) * S n` of an i.i.d. sequence converge almost surely, then `|X 0| ^ p` is
integrable. Proof through the second Borel–Cantelli lemma. -/
theorem integrable_abs_rpow_of_ae_tendsto [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p)
    (h : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, X k ω) atTop (𝓝 l)) :
    Integrable (fun ω ↦ |X 0 ω| ^ p) P := by
  have hpow : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  let B : ℕ → Set ℝ := fun n ↦ {x | (n : ℝ) < |x| ^ p}
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ measurableSet_lt measurable_const hpow
  let A : ℕ → Set Ω := fun n ↦ X n ⁻¹' B n
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ hX n (hBm n)
  have hAind : iIndepSet A P := hind.iIndepSet_preimage hX hBm
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
    filter_upwards [h] with ω ⟨l, hl⟩
    have hl' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / p)) * ∑ k ∈ range n, X k ω) atTop
        (𝓝 l) := by
      rw [← neg_div]
      exact hl
    have h0 := Real.tendsto_rpow_neg_mul_of_tendsto_rpow_neg_mul_sum (a := fun k ↦ X k ω) hl'
    have h0' : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ (-(1 / p)) * X n ω|) atTop (𝓝 0) := by
      simpa using h0.abs
    filter_upwards [h0'.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : (n : ℝ) ^ (1 / p) * (n : ℝ) ^ (-(1 / p)) = 1 := by
      rw [← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]
    have hle : |X n ω| ≤ (n : ℝ) ^ (1 / p) := by
      have : |X n ω| = (n : ℝ) ^ (1 / p) * |(n : ℝ) ^ (-(1 / p)) * X n ω| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn'.le _), ← mul_assoc, e, one_mul]
      rw [this]
      calc (n : ℝ) ^ (1 / p) * |(n : ℝ) ^ (-(1 / p)) * X n ω| ≤ (n : ℝ) ^ (1 / p) * 1 := by
            gcongr
        _ = (n : ℝ) ^ (1 / p) := mul_one _
    simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq, not_lt]
    calc |X n ω| ^ p ≤ ((n : ℝ) ^ (1 / p)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hle hp.le
      _ = n := by rw [← Real.rpow_mul hn'.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hlim0 : P (limsup A atTop) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hev] with ω hω
    rw [mem_limsup_iff_frequently_mem]
    exact Filter.not_frequently.2 hω
  have hsum : ∑' n, P (A n) ≠ ∞ := by
    intro htop
    have := measure_limsup_eq_one hAm hAind htop
    rw [hlim0] at this
    exact zero_ne_one this
  have hlt : ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ p) ∂P < ∞ := by
    refine (lintegral_ofReal_le_tsum_measure_lt (Y := fun ω ↦ |X 0 ω| ^ p)
      (hpow.comp (hX 0))).trans_lt ?_
    have : ∀ n : ℕ, P {ω | (n : ℝ) < |X 0 ω| ^ p} = P (A n) := fun n ↦
      ((hid n).measure_mem_eq (hBm n)).symm
    rw [tsum_congr this]
    exact lt_top_iff_ne_top.2 hsum
  refine ⟨(hpow.comp (hX 0)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (abs_nonneg _) _)]
  exact hlt

/-- [kallenberg2021], Theorem 5.23 for `0 < p < 1`: under a finite `p`-th moment the
normalized sums `n ^ (-1/p) * S n` tend to zero almost surely. The proof applies the strong
law to `|X k| ^ p` and bounds `|X k| ≤ |X k| ^ p * (max_{j < n} |X j| ^ p) ^ (1/p - 1)`. -/
theorem ae_tendsto_rpow_neg_mul_sum_of_lt_one (X : ℕ → Ω → ℝ) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hmoment : Integrable (fun ω ↦ |X 0 ω| ^ p) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, X k ω) atTop (𝓝 0) := by
  have hpow : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  have hY := strong_law_ae (fun k ω ↦ |X k ω| ^ p) hmoment
    (fun i j hij ↦ (hind.comp (fun _ x ↦ |x| ^ p) (fun _ ↦ hpow)).indepFun hij)
    (fun i ↦ (hid i).comp hpow)
  filter_upwards [hY] with ω hω
  exact Real.tendsto_rpow_neg_inv_mul_sum_of_tendsto_inv_mul_sum_abs_rpow hp hp1
    (by simpa using hω)

/-- On a probability space, a finite `p`-th absolute moment with `p ≥ 1` implies
integrability. -/
theorem integrable_of_integrable_abs_rpow [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y P) {p : ℝ} (hp : 1 ≤ p)
    (hmoment : Integrable (fun ω ↦ |Y ω| ^ p) P) : Integrable Y P := by
  refine ((integrable_const (1 : ℝ)).add hmoment).mono' hY (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_total (|Y ω|) 1 with h | h
  · have : 0 ≤ |Y ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    simp only [Pi.add_apply]
    linarith
  · have : |Y ω| ≤ |Y ω| ^ p := Real.self_le_rpow_of_one_le h hp
    simp only [Pi.add_apply]
    linarith

/-- [kallenberg2021], Theorem 5.23 for `1 < p < 2`: under a finite `p`-th moment and zero mean
the normalized sums `n ^ (-1/p) * S n` tend to zero almost surely. Proof: truncation at
`(k + 1) ^ (1/p)`, Borel–Cantelli, the variance criterion and Kronecker's lemma. -/
theorem ae_tendsto_rpow_neg_mul_sum_of_one_lt [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hmoment : Integrable (fun ω ↦ |X 0 ω| ^ p) P) (hmean : ∫ ω, X 0 ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, X k ω) atTop (𝓝 0) := by
  have hp : 0 < p := by linarith
  set q := 1 / p with hq_def
  have hq0 : 0 < q := by positivity
  have hpow : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  -- truncation
  let g : ℕ → ℝ → ℝ := fun k ↦ Set.indicator {y : ℝ | |y| ^ p ≤ (k : ℝ) + 1} id
  have hgm : ∀ k, Measurable (g k) := fun k ↦
    measurable_id.indicator (measurableSet_le hpow measurable_const)
  have hgL2 : ∀ k n, MemLp (fun ω ↦ g k (X n ω)) 2 P := fun k n ↦
    MemLp.of_bound ((hgm k).comp (hX n)).aestronglyMeasurable (((k : ℝ) + 1) ^ q)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_indicator_le_rpow hp k (X n ω))
  have hgint : ∀ k n, Integrable (fun ω ↦ g k (X n ω)) P := fun k n ↦
    (hgL2 k n).integrable one_le_two
  let c : ℕ → ℝ := fun k ↦ ∫ ω, g k (X 0 ω) ∂P
  have hc : ∀ k, ∫ ω, g k (X k ω) ∂P = c k := fun k ↦ ((hid k).comp (hgm k)).integral_eq
  -- centered and normalized truncations
  let φ : ℕ → ℝ → ℝ := fun k x ↦ ((k : ℝ) + 1) ^ (-q) * (g k x - c k)
  have hφm : ∀ k, Measurable (φ k) := fun k ↦
    measurable_const.mul ((hgm k).sub measurable_const)
  let Z : ℕ → Ω → ℝ := fun k ↦ φ k ∘ X k
  have hZm : ∀ k, Measurable (Z k) := fun k ↦ (hφm k).comp (hX k)
  have hZind : iIndepFun Z P := hind.comp φ hφm
  have hZL2 : ∀ k, MemLp (Z k) 2 P := fun k ↦
    ((hgL2 k k).sub (memLp_const (c k))).const_mul (((k : ℝ) + 1) ^ (-q))
  have hZmean : ∀ k, ∫ ω, Z k ω ∂P = 0 := by
    intro k
    simp only [Z, φ, Function.comp_apply]
    rw [integral_const_mul, integral_sub (hgint k k) (integrable_const _), hc k,
      integral_const]
    simp
  -- summability of the variances
  let v : ℕ → ℝ := fun k ↦ ∫ ω, ((k : ℝ) + 1) ^ (-(2 / p)) * (g k (X 0 ω)) ^ 2 ∂P
  have hw : ∀ k : ℕ, (((k : ℝ) + 1) ^ (-q)) ^ 2 = ((k : ℝ) + 1) ^ (-(2 / p)) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hq_def]
    congr 1
    push_cast
    ring
  have hvarZ : ∀ k, variance (Z k) P ≤ v k := by
    intro k
    have h1 : variance (Z k) P = (((k : ℝ) + 1) ^ (-q)) ^ 2 *
        variance (fun ω ↦ g k (X k ω) - c k) P :=
      variance_const_mul _ _ _
    have h2 : variance (fun ω ↦ g k (X k ω) - c k) P = variance (fun ω ↦ g k (X k ω)) P :=
      variance_sub_const ((hgm k).comp (hX k)).aestronglyMeasurable _
    have h3 : variance (fun ω ↦ g k (X k ω)) P ≤ ∫ ω, (g k (X 0 ω)) ^ 2 ∂P := by
      refine (variance_le_expectation_sq ((hgm k).comp (hX k)).aestronglyMeasurable).trans_eq ?_
      exact ((hid k).comp ((hgm k).pow_const 2)).integral_eq
    have h5 : v k = ((k : ℝ) + 1) ^ (-(2 / p)) * ∫ ω, (g k (X 0 ω)) ^ 2 ∂P :=
      integral_const_mul _ _
    rw [h1, h2, h5, hw k]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦
    integral_nonneg fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hv_sum : Summable v := by
    refine summable_of_sum_range_le hv_nonneg (c := (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 / p))) +
      2 ^ (2 / p) / (2 / p - 1) * ∫ ω, |X 0 ω| ^ p ∂P) fun n ↦ ?_
    have hint_k : ∀ k ∈ range n, Integrable
        (fun ω ↦ ((k : ℝ) + 1) ^ (-(2 / p)) * (g k (X 0 ω)) ^ 2) P := fun k _ ↦
      (hgL2 k 0).integrable_sq.const_mul _
    rw [← integral_finsetSum _ hint_k]
    calc ∫ ω, ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-(2 / p)) * (g k (X 0 ω)) ^ 2 ∂P
        ≤ ∫ ω, ((∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 / p))) +
            2 ^ (2 / p) / (2 / p - 1) * |X 0 ω| ^ p) ∂P :=
          integral_mono (integrable_finsetSum _ hint_k)
            ((integrable_const _).add (hmoment.const_mul _)) fun ω ↦
            Real.sum_range_rpow_neg_mul_indicator_sq_le hp hp2 (X 0 ω) n
      _ = (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 / p))) +
            2 ^ (2 / p) / (2 / p - 1) * ∫ ω, |X 0 ω| ^ p ∂P := by
          rw [integral_add (integrable_const _) (hmoment.const_mul _), integral_const,
            integral_const_mul]
          simp
  have hZsum : Summable fun k ↦ variance (Z k) P :=
    Summable.of_nonneg_of_le (fun k ↦ variance_nonneg _ _) hvarZ hv_sum
  have hZconv := ae_exists_tendsto_sum_of_summable_variance hZm hZind hZL2 hZmean hZsum
  -- the series of the means converges
  have hX0int : Integrable (X 0) P :=
    integrable_of_integrable_abs_rpow (hX 0).aestronglyMeasurable hp1.le hmoment
  have hcbound : ∀ k, |c k| ≤ ∫ ω, |X 0 ω - g k (X 0 ω)| ∂P := by
    intro k
    have : c k = -∫ ω, (X 0 ω - g k (X 0 ω)) ∂P := by
      rw [integral_sub hX0int (hgint k 0), hmean]
      simp [c]
    rw [this, abs_neg]
    exact abs_integral_le_integral_abs
  have hmean_sum : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q) * c k := by
    refine Summable.of_abs (summable_of_sum_range_le (fun k ↦ abs_nonneg _)
      (c := (∫ ω, |X 0 ω| ^ p ∂P) / (1 - q)) fun n ↦ ?_)
    have hint_k : ∀ k ∈ range n, Integrable
        (fun ω ↦ ((k : ℝ) + 1) ^ (-q) * |X 0 ω - g k (X 0 ω)|) P := fun k _ ↦
      ((hX0int.sub (hgint k 0)).abs).const_mul _
    calc ∑ k ∈ range n, |((k : ℝ) + 1) ^ (-q) * c k|
        ≤ ∑ k ∈ range n, ∫ ω, ((k : ℝ) + 1) ^ (-q) * |X 0 ω - g k (X 0 ω)| ∂P := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity), integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hcbound k) (by positivity)
      _ = ∫ ω, ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-q) * |X 0 ω - g k (X 0 ω)| ∂P :=
          (integral_finsetSum _ hint_k).symm
      _ ≤ ∫ ω, |X 0 ω| ^ p / (1 - q) ∂P := by
          refine integral_mono (integrable_finsetSum _ hint_k) (hmoment.div_const _)
            fun ω ↦ ?_
          exact Real.sum_range_rpow_neg_mul_abs_sub_indicator_le hp1 (X 0 ω) n
      _ = (∫ ω, |X 0 ω| ^ p ∂P) / (1 - q) := integral_div _ _
  -- the truncated variables eventually agree with the original ones
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ {ω | (k : ℝ) + 1 < |X k ω| ^ p} := by
    refine ae_eventually_notMem ?_
    have : ∀ k : ℕ, P {ω | (k : ℝ) + 1 < |X k ω| ^ p} =
        P {ω | (k : ℝ) + 1 < |X 0 ω| ^ p} := fun k ↦
      (hid k).measure_mem_eq (measurableSet_lt measurable_const hpow)
    rw [tsum_congr this]
    exact tsum_measure_add_one_lt_ne_top (hpow.comp (hX 0))
      (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) hmoment
  -- conclusion
  have hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop hq0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hZconv, hBC] with ω ⟨s₀, hs₀⟩ hω
  refine Real.tendsto_mul_sum_range_of_eventuallyEq (a' := fun k ↦ g k (X k ω)) hnq ?_ ?_
  · filter_upwards [hω] with k hk
    simp only [not_lt] at hk
    simp [g, hk]
  -- Kronecker's lemma
  have hseries : Tendsto (fun n ↦ ∑ k ∈ range n, g k (X k ω) / ((k : ℝ) + 1) ^ q) atTop
      (𝓝 (s₀ + ∑' k : ℕ, ((k : ℝ) + 1) ^ (-q) * c k)) := by
    refine (hs₀.add hmean_sum.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Z, φ, Function.comp_apply]
    rw [div_eq_inv_mul, ← Real.rpow_neg (by positivity)]
    ring
  have hK := Real.tendsto_inv_mul_sum_range_succ_of_tendsto_sum_div
    (b := fun k : ℕ ↦ ((k : ℝ) + 1) ^ q) (fun n ↦ by positivity)
    (fun m n hmn ↦ Real.rpow_le_rpow (by positivity)
      (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith) hq0.le)
    ((tendsto_rpow_atTop hq0).comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)) hseries
  refine (tendsto_add_atTop_iff_nat 1).1 (hK.congr fun n ↦ ?_)
  push_cast
  rw [neg_div, Real.rpow_neg (by positivity)]

/-- [kallenberg2021], Theorem 5.23 for `p = 1`, necessity: almost sure convergence of the
sample averages of an i.i.d. sequence forces integrability. -/
theorem integrable_of_ae_tendsto_inv_mul_sum [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, X k ω) atTop (𝓝 l)) :
    Integrable (X 0) P := by
  have h' : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / (1 : ℝ)) * ∑ k ∈ range n, X k ω) atTop (𝓝 l) := by
    filter_upwards [h] with ω ⟨l, hl⟩
    refine ⟨l, hl.congr fun n ↦ ?_⟩
    rw [div_one, Real.rpow_neg_one]
  have hint := integrable_abs_rpow_of_ae_tendsto X hX hind hid one_pos h'
  have hnorm : Integrable (fun ω ↦ ‖X 0 ω‖) P :=
    hint.congr (Eventually.of_forall fun ω ↦ by simp only [Real.rpow_one, Real.norm_eq_abs])
  exact (integrable_norm_iff (hX 0).aestronglyMeasurable).1 hnorm

/-- [kallenberg2021], Theorem 5.23 for `p = 1`, sufficiency: the strong law of large numbers
gives almost sure convergence of the sample averages of an integrable i.i.d. sequence. -/
theorem ae_exists_tendsto_inv_mul_sum_of_integrable (X : ℕ → Ω → ℝ) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, X k ω) atTop (𝓝 l) := by
  filter_upwards [strong_law_ae X hint (fun _ _ h ↦ hind.indepFun h) hid] with ω hω
  exact ⟨∫ ω, X 0 ω ∂P, by simpa [smul_eq_mul] using hω⟩

/-- [kallenberg2021], Theorem 5.23 for `p > 1`, necessity of zero mean: if the normalized sums
`n ^ (-1/p) * S n` converge almost surely, then the common mean vanishes. -/
theorem integral_eq_zero_of_ae_tendsto_rpow_neg_mul_sum [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp1 : 1 < p)
    (h : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ range n, X k ω) atTop (𝓝 l)) :
    ∫ ω, X 0 ω ∂P = 0 := by
  have hmoment := integrable_abs_rpow_of_ae_tendsto X hX hind hid (zero_lt_one.trans hp1) h
  have hint : Integrable (X 0) P :=
    integrable_of_integrable_abs_rpow (hX 0).aestronglyMeasurable hp1.le hmoment
  have hslln := strong_law_ae X hint (fun _ _ h ↦ hind.indepFun h) hid
  obtain ⟨ω, ⟨l, hl⟩, hω⟩ := (h.and hslln).exists
  have hexp : 1 / p < 1 := by
    rw [div_lt_one (zero_lt_one.trans hp1)]
    exact hp1
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 - 1 / p) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, neg_sub]
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω) atTop (𝓝 0) := by
    have := hpow.mul hl
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_add hn', show 1 / p - 1 + -1 / p = -1 by ring,
      Real.rpow_neg_one]
  exact tendsto_nhds_unique hω h0

/-- Strong law of large numbers for the indicators `1_S (X k)` of an i.i.d. sequence. -/
theorem ae_tendsto_inv_mul_sum_indicator [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, S.indicator (1 : ℝ → ℝ) (X k ω))
      atTop (𝓝 ((P.map (X 0)).real S)) := by
  have hf : Measurable (S.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hS
  have hint : Integrable (fun ω ↦ S.indicator (1 : ℝ → ℝ) (X 0 ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' (hf.comp (hX 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : X 0 ω ∈ S <;> simp [h]
  have h := strong_law_ae (fun k ω ↦ S.indicator (1 : ℝ → ℝ) (X k ω)) hint
    (fun i j hij ↦ (hind.comp (fun _ ↦ S.indicator (1 : ℝ → ℝ)) (fun _ ↦ hf)).indepFun hij)
    (fun i ↦ (hid i).comp hf)
  have hlim : ∫ ω, S.indicator (1 : ℝ → ℝ) (X 0 ω) ∂P = (P.map (X 0)).real S := by
    rw [← integral_map (hX 0).aemeasurable hf.aestronglyMeasurable, integral_indicator_one hS]
  rw [← hlim]
  filter_upwards [h] with ω hω
  simpa using hω

/-- [kallenberg2021], Proposition 5.24 (**Glivenko–Cantelli**): the empirical distribution
functions of an i.i.d. sequence converge uniformly almost surely to the distribution function.
The proof uses the strong law at the quantile points `j / m` of the distribution function, for
both `≤` and `<`, and monotonicity. -/
theorem ae_tendsto_iSup_abs_inv_mul_sum_indicator_sub_cdf [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ⨆ x : ℝ,
      |(n : ℝ)⁻¹ * ∑ k ∈ range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X k ω) -
        cdf (P.map (X 0)) x|) atTop (𝓝 0) := by
  set μ := P.map (X 0) with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  let t : ℕ → ℕ → ℝ := fun m j ↦ sInf {y | (j : ℝ) / m ≤ cdf μ y}
  let Fh : ℕ → Ω → ℝ → ℝ := fun n ω x ↦
    (n : ℝ)⁻¹ * ∑ k ∈ range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X k ω)
  let Gh : ℕ → Ω → ℝ → ℝ := fun n ω x ↦
    (n : ℝ)⁻¹ * ∑ k ∈ range n, (Set.Iio x).indicator (1 : ℝ → ℝ) (X k ω)
  have hconv : ∀ᵐ ω ∂P, ∀ i : ℕ × ℕ,
      Tendsto (fun n ↦ Fh n ω (t i.1 i.2)) atTop (𝓝 (cdf μ (t i.1 i.2))) ∧
      Tendsto (fun n ↦ Gh n ω (t i.1 i.2)) atTop (𝓝 (μ.real (Set.Iio (t i.1 i.2)))) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_tendsto_inv_mul_sum_indicator X hX hind hid
        (measurableSet_Iic (a := t i.1 i.2)),
      ae_tendsto_inv_mul_sum_indicator X hX hind hid (measurableSet_Iio (a := t i.1 i.2))]
      with ω h1 h2
    refine ⟨?_, h2⟩
    rw [cdf_eq_real]
    exact h1
  filter_upwards [hconv] with ω hω
  have hind_nonneg : ∀ (S : Set ℝ) (y : ℝ), 0 ≤ S.indicator (1 : ℝ → ℝ) y := fun S y ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hFh_nonneg : ∀ n x, 0 ≤ Fh n ω x := fun n x ↦
    mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ hind_nonneg _ _)
  have hFh_le_one : ∀ n x, Fh n ω x ≤ 1 := by
    intro n x
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [Fh, hn]
    · have hsum : ∑ k ∈ range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X k ω) ≤ n := by
        calc ∑ k ∈ range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X k ω)
            ≤ ∑ k ∈ range n, (1 : ℝ) :=
              sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X k ω)
          _ = n := by simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc Fh n ω x ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hn'.ne'
  have hFh_mono : ∀ n {x y : ℝ}, x ≤ y → Fh n ω x ≤ Fh n ω y := fun n x y hxy ↦
    mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ Set.indicator_le_indicator_of_subset
      (Set.Iic_subset_Iic.2 hxy) (fun _ ↦ zero_le_one) _) (by positivity)
  have hFh_Gh : ∀ n {x y : ℝ}, x < y → Fh n ω x ≤ Gh n ω y := fun n x y hxy ↦
    mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ Set.indicator_le_indicator_of_subset
      (Set.Iic_subset_Iio.2 hxy) (fun _ ↦ zero_le_one) _) (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm_pos
    omega
  have hminv : 1 / (m : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hε] at hm
    linarith
  have hev : ∀ᶠ n in atTop, ∀ j ∈ range m,
      |Fh n ω (t m j) - cdf μ (t m j)| < ε / 4 ∧
      |Gh n ω (t m j) - μ.real (Set.Iio (t m j))| < ε / 4 := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨h1, h2⟩ := hω (m, j)
    filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity),
      Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)] with n hn1 hn2
    exact ⟨by simpa [Real.dist_eq] using hn1, by simpa [Real.dist_eq] using hn2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ∀ x, |Fh n ω x - cdf μ x| ≤ 1 / m + ε / 4 := by
    intro x
    have hF0 := cdf_nonneg μ x
    have hF1 := cdf_le_one μ x
    obtain ⟨a, ha⟩ : ∃ a, a = ⌊(m : ℝ) * cdf μ x⌋₊ := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = min a (m - 1) := ⟨_, rfl⟩
    have hjm : j < m := by
      have : j ≤ m - 1 := hj ▸ min_le_right _ _
      omega
    have hja : j ≤ a := hj ▸ min_le_left _ _
    have hjdiv : (j : ℝ) / m < 1 := by
      rw [div_lt_one hm_pos]
      exact_mod_cast hjm
    -- the bracket `j / m ≤ F x ≤ (j + 1) / m`, strict on the right when `j + 1 < m`
    have hi : (j : ℝ) / m ≤ cdf μ x := by
      rw [div_le_iff₀ hm_pos]
      have h1 : (j : ℝ) ≤ a := by exact_mod_cast hja
      have h2 : (a : ℝ) ≤ m * cdf μ x := by
        rw [ha]
        exact Nat.floor_le (by positivity)
      linarith
    have hii : cdf μ x * m ≤ (j : ℝ) + 1 ∧ (j + 1 < m → cdf μ x * m < (j : ℝ) + 1) := by
      by_cases hcase : a ≤ m - 1
      · have hjeq : j = a := by rw [hj]; exact min_eq_left hcase
        have hlt := Nat.lt_floor_add_one ((m : ℝ) * cdf μ x)
        rw [← ha, ← hjeq] at hlt
        exact ⟨by linarith, fun _ ↦ by linarith⟩
      · have hjeq : j + 1 = m := by
          have : j = m - 1 := by rw [hj]; exact min_eq_right (by omega)
          omega
        have hjR : (j : ℝ) + 1 = m := by exact_mod_cast hjeq
        refine ⟨by nlinarith, fun h ↦ absurd hjeq (by omega)⟩
    have hdiv : ((j : ℝ) + 1) / m = (j : ℝ) / m + 1 / m := add_div _ _ _
    -- lower bound for the empirical distribution function
    have hL : (j : ℝ) / m - ε / 4 ≤ Fh n ω x := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [hj0, Nat.cast_zero, zero_div]
        linarith [hFh_nonneg n x]
      · have hc0 : (0 : ℝ) < (j : ℝ) / m := div_pos (by exact_mod_cast hj0) hm_pos
        have htx : t m j ≤ x := sInf_setOf_le_cdf_le hc0 hjdiv hi
        have hFt : (j : ℝ) / m ≤ cdf μ (t m j) := le_cdf_sInf_setOf_le_cdf hc0 hjdiv
        have hN1 := (hN n hn j (mem_range.2 hjm)).1
        rw [abs_sub_lt_iff] at hN1
        linarith [hFh_mono n htx]
    -- upper bound for the empirical distribution function
    have hU : Fh n ω x ≤ ((j : ℝ) + 1) / m + ε / 4 := by
      by_cases hjm2 : j + 1 < m
      · have hc0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / m := div_pos (by positivity) hm_pos
        have hc1 : ((j + 1 : ℕ) : ℝ) / m < 1 := by
          rw [div_lt_one hm_pos]
          exact_mod_cast hjm2
        have hxt : x < t m (j + 1) := by
          by_contra h
          have h' : t m (j + 1) ≤ x := not_lt.1 h
          have hFt : ((j + 1 : ℕ) : ℝ) / m ≤ cdf μ (t m (j + 1)) :=
            le_cdf_sInf_setOf_le_cdf hc0 hc1
          have hmono := mul_le_mul_of_nonneg_right (monotone_cdf μ h') hm_pos.le
          have hstrict := hii.2 hjm2
          rw [div_le_iff₀ hm_pos] at hFt
          push_cast at hFt
          linarith
        have hG : μ.real (Set.Iio (t m (j + 1))) ≤ ((j + 1 : ℕ) : ℝ) / m :=
          measureReal_Iio_sInf_setOf_le_cdf_le hc0 hc1
        have hN2 := (hN n hn (j + 1) (mem_range.2 hjm2)).2
        rw [abs_sub_lt_iff] at hN2
        push_cast at hG
        linarith [hFh_Gh n hxt]
      · have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) / m := by
          rw [le_div_iff₀ hm_pos, one_mul]
          exact_mod_cast not_lt.1 hjm2
        linarith [hFh_le_one n x]
    have hF_up : cdf μ x ≤ ((j : ℝ) + 1) / m := by
      rw [le_div_iff₀ hm_pos]
      exact hii.1
    rw [abs_le]
    constructor <;> linarith
  have hsup_le : ⨆ x, |Fh n ω x - cdf μ x| ≤ 1 / m + ε / 4 :=
    Real.iSup_le hbound (by positivity)
  have hsup_nonneg : 0 ≤ ⨆ x, |Fh n ω x - cdf μ x| := Real.iSup_nonneg fun x ↦ abs_nonneg _
  show dist (⨆ x, |Fh n ω x - cdf μ x|) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

end Kallenberg.Internal.LimitTheorems
