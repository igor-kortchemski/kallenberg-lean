/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Markov.Ergodic
public import Kallenberg.Brownian.BridgeDefinitions

/-! # Auxiliary results ([kallenberg2021], 11.25 for any countable chain)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Supplements`.

If `p^n_{ij}` does not tend to `0`, then neither does `p^n_{jj}`, so that `j` has a finite period
`d`, and `j` is aperiodic for the kernel `κ ^ d`. By 11.26, `p^{nd}_{jj}` has a positive limit. The
averages of the rows `p^n_{j·}` then have a limit along an ultrafilter which charges `j`, and this
limit is invariant by Fatou's lemma. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Markov
open scoped ENNReal Topology

namespace Kallenberg.Internal.Supplements

section Return

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S}
  [IsMarkovKernel κ]

omit [MeasurableSingletonClass S] in
/-- The transition probabilities are at most `1`. -/
private theorem pow_apply_le_one (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) (i : S) (A : Set S) :
    (κ ^ n) i A ≤ 1 := by
  have := (isTransitionSemigroup_pow κ).isMarkovKernel n
  exact prob_le_one

/-- If `p^n_{jj} → 0`, then `p^n_{ij} → 0` for every state `i`. The space need not be countable. -/
theorem tendsto_pow_apply_singleton_zero {j : S}
    (h : Tendsto (fun n ↦ (κ ^ n) j {j}) atTop (𝓝 0)) (i : S) :
    Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0) := by
  have hfin : ∑' k, firstHitProb κ j k i ≠ ∞ := by
    rw [tsum_firstHitProb κ (measurableSet_singleton j) i]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hitProb_le_one i j)
  have h1 := tendsto_sum_range_mul (f := fun k ↦ firstHitProb κ j k i)
    (v := fun n ↦ (κ ^ n) j {j}) hfin (fun n ↦ pow_apply_le_one κ n j _) h
  rw [mul_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).1
    (h1.congr fun n ↦ (pow_succ_apply_singleton_eq_sum κ j n i).symm)

/-- A state of finite period `d` for the kernel `κ` is aperiodic for the kernel `κ ^ d`. -/
theorem isAperiodicState_pow_period {j : S} {d : ℕ} (hd : κ.period j = d) :
    (κ ^ d).IsAperiodicState j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_pow_mul_period_pos (measurableSet_singleton j) hd)
  have hpos (n : ℕ) (hn : N ≤ n) : 0 < ((κ ^ d) ^ n) j {j} := by
    rw [← pow_mul']
    exact hN n hn
  refine Eq.trans ((((period_eq_iff (κ ^ d) j).1 1).2 ⟨⟨N + 1, by omega, hpos _ (by omega)⟩,
    fun m ↦ ⟨fun hm n _ _ ↦ hm.trans (one_dvd n), fun hm ↦ ?_⟩⟩)) Nat.cast_one
  exact (Nat.dvd_add_right (hm (N + 1) (by omega) (hpos _ (by omega)))).1
    (hm (N + 1 + 1) (by omega) (hpos _ (by omega)))

/-- If `p^n_{jj}` does not tend to `0`, then `p^{nd}_{jj}` is bounded below by a positive constant
for large `n`, for some `d ≥ 1`, namely the period of `j`. -/
theorem exists_eventually_le_pow_mul_apply_self {j : S}
    (h : ¬ Tendsto (fun n ↦ (κ ^ n) j {j}) atTop (𝓝 0)) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ (κ ^ (n * d)) j {j} := by
  have htop : κ.period j ≠ ⊤ := fun htop ↦ by
    refine h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ((period_eq_iff κ j).2.1.1 htop n hn).symm
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 htop
  have hd1 : 1 ≤ d := by
    have h1 := (period_eq_iff κ j).2.2
    rw [← hd] at h1
    exact_mod_cast h1
  have hdvd := ((((period_eq_iff κ j).1 d).1 hd.symm).2 d).1 dvd_rfl
  have := (isTransitionSemigroup_pow κ).isMarkovKernel d
  have hlim := tendsto_pow_apply_self (isAperiodicState_pow_period hd.symm)
  simp only [← pow_mul'] at hlim
  have hne : ((κ ^ d).meanReturnTime j)⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0] at hlim
    refine h (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim.comp (Nat.tendsto_div_const_atTop (by omega : d ≠ 0)))
      (Eventually.of_forall fun n ↦ zero_le) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases eq_or_ne ((κ ^ n) j {j}) 0 with h1 | h1
    · rw [h1]
      exact zero_le
    · simp only [Function.comp_apply]
      rw [Nat.div_mul_cancel (hdvd n hn (pos_iff_ne_zero.2 h1))]
  obtain ⟨ε, hε, hεl⟩ := exists_between (pos_iff_ne_zero.2 hne)
  exact ⟨d, hd1, ε, hε, (hlim.eventually (lt_mem_nhds hεl)).mono fun n hn ↦ hn.le⟩

end Return

section Averages

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S}

/-- A nonzero finite family of weights `c` with `c = c p` gives an invariant distribution. -/
private theorem exists_isInvariantDistribution_of_tsum {c : S → ℝ≥0∞} (h0 : ∑' i, c i ≠ 0)
    (hfin : ∑' i, c i ≠ ∞) (hc : ∀ j, c j = ∑' i, c i * κ i {j}) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  let ν : Measure S := Measure.count.withDensity fun i ↦ (∑' i, c i)⁻¹ * c i
  have hν (i : S) : ν {i} = (∑' i, c i)⁻¹ * c i := by
    rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton, Measure.count_singleton,
      mul_one]
  refine ⟨ν, ⟨?_⟩, (invariant_iff_tsum κ ν).2 fun j ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel h0 hfin]
  · simp only [hν, mul_assoc, ENNReal.tsum_mul_left]
    rw [← hc]

/-- If the `d`-th terms of a sequence are at least `ε`, its first `N d` terms have sum at least
`N ε`. -/
private theorem mul_le_sum_range_mul {f : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ n, ε ≤ f (n * d)) (N : ℕ) : N * ε ≤ ∑ n ∈ Finset.range (N * d), f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add ih ((h N).trans ?_)
    exact Finset.single_le_sum (f := fun r ↦ f (N * d + r)) (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 hd)

/-- If `p^{nd}_{jj}` is bounded below by a positive constant for large `n`, then an invariant
distribution exists: a limit of the averages of the rows `p^n_{j·}`. -/
theorem exists_isInvariantDistribution_of_eventually_le [IsMarkovKernel κ] {j : S} {d : ℕ}
    (hd : 1 ≤ d) {ε : ℝ≥0∞} (hε : 0 < ε) (h : ∀ᶠ n in atTop, ε ≤ (κ ^ (n * d)) j {j}) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  have hm (x : S) : MeasurableSet {x} := measurableSet_singleton x
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  -- the averages of the rows, started at time `n₀ d`
  let M : ℕ → ℕ := fun N ↦ (N + 1) * d
  have hM0 (N : ℕ) : (M N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos N.succ_pos hd).ne'
  have hMtop (N : ℕ) : (M N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  let a : ℕ → S → ℝ≥0∞ := fun N x ↦
    (M N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range (M N), (κ ^ (n₀ * d + n)) j {x}
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let c : S → ℝ≥0∞ := fun x ↦ (U.map fun N ↦ a N x).lim
  have hc (x : S) : Tendsto (fun N ↦ a N x) U (𝓝 (c x)) := (U.map fun N ↦ a N x).le_nhds_lim
  have hMinv : Tendsto (fun N ↦ (M N : ℝ≥0∞)⁻¹) U (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_atTop_mono (fun N ↦ ?_) tendsto_id)).mono_left
      hU
    exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hd)
  -- the limit charges `j`
  have hcj : (d : ℝ≥0∞)⁻¹ * ε ≤ c j := by
    refine ge_of_tendsto' (hc j) fun N ↦ ?_
    have h1 : ((N + 1 : ℕ) : ℝ≥0∞) * ε ≤ ∑ n ∈ Finset.range (M N), (κ ^ (n₀ * d + n)) j {j} := by
      refine mul_le_sum_range_mul (f := fun n ↦ (κ ^ (n₀ * d + n)) j {j}) hd (fun n ↦ ?_) (N + 1)
      rw [← add_mul]
      exact hn₀ _ (Nat.le_add_right _ _)
    have h2 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 N.succ_ne_zero
    have h3 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc (d : ℝ≥0∞)⁻¹ * ε
        = (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞)) * ((d : ℝ≥0∞)⁻¹ * ε) := by
          rw [ENNReal.inv_mul_cancel h2 h3, one_mul]
      _ = (M N : ℝ≥0∞)⁻¹ * (((N + 1 : ℕ) : ℝ≥0∞) * ε) := by
          simp only [M]
          rw [Nat.cast_mul (N + 1) d, ENNReal.mul_inv (.inl h2) (.inl h3)]
          ring
      _ ≤ a N j := mul_le_mul_right h1 _
  have hc0 : ∑' x, c x ≠ 0 := fun h0 ↦ by
    have h1 := hcj.trans (ENNReal.tsum_eq_zero.1 h0 j).le
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top d)) hε.ne').not_ge h1
  -- its total mass is at most `1`
  have hc1 : ∑' x, c x ≤ 1 := by
    refine tsum_le_of_tendsto hc tendsto_const_nhds fun s ↦ Eventually.of_forall fun N ↦ ?_
    simp only [a]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ 1 fun n _ ↦ ?_) _).trans ?_
    · rw [sum_measure_singleton]
      exact pow_apply_le_one κ _ j _
    · rw [Finset.card_range, nsmul_one, ENNReal.inv_mul_cancel (hM0 N) (hMtop N)]
  have hcfin : ∑' x, c x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  -- `c p ≤ c`, by Fatou's lemma
  have hsub (y : S) : ∑' x, c x * κ x {y} ≤ c y := by
    have hB : Tendsto (fun N ↦ a N y + (M N : ℝ≥0∞)⁻¹) U (𝓝 (c y)) := by
      simpa using (hc y).add hMinv
    refine tsum_le_of_tendsto (a := fun N x ↦ a N x * κ x {y})
      (fun x ↦ ENNReal.Tendsto.mul_const (hc x) (.inr (measure_ne_top _ _))) hB
      fun s ↦ Eventually.of_forall fun N ↦ (ENNReal.sum_le_tsum s).trans ?_
    have hstep (n : ℕ) : ∑' x, (κ ^ (n₀ * d + n)) j {x} * κ x {y} =
        (κ ^ (n₀ * d + (n + 1))) j {y} := by
      rw [← add_assoc, Kernel.pow_succ_apply_eq_lintegral κ _ j (hm y), lintegral_countable']
      exact tsum_congr fun x ↦ mul_comm _ _
    calc ∑' x, a N x * κ x {y}
        = (M N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range (M N), (κ ^ (n₀ * d + (n + 1))) j {y} := by
          simp only [a, mul_assoc, ENNReal.tsum_mul_left, Finset.sum_mul]
          rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
          simp only [hstep]
      _ ≤ (M N : ℝ≥0∞)⁻¹ * (∑ n ∈ Finset.range (M N), (κ ^ (n₀ * d + n)) j {y} + 1) := by
          refine mul_le_mul_right ?_ _
          refine (le_add_right le_rfl).trans
            (Finset.sum_range_succ' (fun n ↦ (κ ^ (n₀ * d + n)) j {y}) (M N)).ge |>.trans ?_
          rw [Finset.sum_range_succ]
          exact add_le_add le_rfl (pow_apply_le_one κ _ j _)
      _ = a N y + (M N : ℝ≥0∞)⁻¹ := by rw [mul_add, mul_one]
  -- both sides have the same finite sum
  have hsum : ∑' y, ∑' x, c x * κ x {y} = ∑' x, c x := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x ↦ ?_
    have h1 : ∑' y, κ x {y} = 1 := by
      have h2 := lintegral_countable' (μ := κ x) (fun _ ↦ 1)
      simpa using h2.symm
    rw [ENNReal.tsum_mul_left, h1, mul_one]
  exact exists_isInvariantDistribution_of_tsum hc0 hcfin fun y ↦
    (eq_of_le_of_tsum_le hsub hsum.ge (hsum ▸ hcfin) y).symm

end Averages

/-- [kallenberg2021], Lemma 11.25, for any Markov chain in a countable space: if the convergence
`p^n_{ij} → 0` fails for some `i`, `j`, then an invariant distribution exists. The chain need be
neither irreducible nor aperiodic. -/
theorem exists_isInvariantDistribution_of_not_tendsto {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    (h : ¬ ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨d, hd, ε, hε, hle⟩ := exists_eventually_le_pow_mul_apply_self (κ := κ) (j := j)
    fun h0 ↦ hij (tendsto_pow_apply_singleton_zero h0 i)
  exact exists_isInvariantDistribution_of_eventually_le hd hε hle

end Kallenberg.Internal.Supplements
