/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.SliceEstimate
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticEquations.Definitions

/-! # Auxiliary results: Dyadic approximation of the stopped backward increment

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`.

The increment over `[s, T]` of the stopped backward value `u (T - t) (x t)` along a continuous path
is the limit, along dyadic partitions, of sums of increments of compensated primitives whose
parameter is held fixed at the left endpoint of each interval. The sums are bounded uniformly in the
partition. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace BackwardMesh

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.PotentialTheory.SliceEstimate

variable {E : Type} [TopologicalSpace E]

/-- The `k`-th point of the `n`-th dyadic partition of `[s, T]`. -/
noncomputable def grid (s T : ℝ≥0) (n k : ℕ) : ℝ≥0 := s + dyadicPartition (T - s) n k

/-- The sum, over the `n`-th dyadic partition of `[s, T]`, of the increments of the compensated
primitives of `u` along `x` stopped at `τ`, where the parameter on an interval `[p, q]` is `T - p`.
-/
noncomputable def total (u V : ℝ → E → ℝ) (x : C(ℝ≥0, E)) (s T τ : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    let p := grid s T n k
    let M := compensated u V x τ ((T : ℝ) - ↑p)
    M (grid s T n (k+1)) - M p

private lemma grid_zero (s T : ℝ≥0) (n : ℕ) : grid s T n 0 = s := by
  rw [grid, dyadicPartition_zero, add_zero]

private lemma grid_top {s T : ℝ≥0} (hs : s ≤ T) (n : ℕ) : grid s T n (2 ^ n) = T := by
  rw [grid, dyadicPartition_top, add_tsub_cancel_of_le hs]

private lemma le_grid (s T : ℝ≥0) (n k : ℕ) : s ≤ grid s T n k := le_self_add

private lemma grid_le_succ (s T : ℝ≥0) (n k : ℕ) : grid s T n k ≤ grid s T n (k + 1) :=
  add_le_add_right (dyadicPartition_mono _ n k.le_succ) s

private lemma grid_le_top {s T : ℝ≥0} (hs : s ≤ T) {n k : ℕ} (hk : k ≤ 2 ^ n) : grid s T n k ≤ T :=
  (add_le_add_right (dyadicPartition_le_top _ n hk) s).trans (add_tsub_cancel_of_le hs).le

private lemma grid_width (s T : ℝ≥0) (n k : ℕ) :
    (grid s T n (k + 1) : ℝ) - grid s T n k = ((T - s) / (2 : ℝ≥0) ^ n : ℝ≥0) := by
  rw [← NNReal.coe_sub (grid_le_succ s T n k), grid, grid, add_tsub_add_eq_tsub_left, dyadicPartition_sub_succ]

/-- If the oscillation of `V` along the path is at most `L` on every interval of one dyadic
partition, the sum over this partition differs from the increment of the backward value by at most
`L * (T - s)`. -/
private lemma abs_sub_total_le {u V : ℝ → E → ℝ} {ε L : ℝ}
    (hv : ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ))
    (hd : ∀ z ∈ Set.Icc 0 ε, ∀ y, HasDerivWithinAt (fun w ↦ u w y) (V z y) (Set.Icc 0 ε) z)
    (x : C(ℝ≥0, E)) {s T τ : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε) (hl : 0 ≤ L) (n : ℕ)
    (ho : ∀ k < 2 ^ n, ∀ z ∈ Set.Icc ((T : ℝ) - ↑(min (grid s T n (k + 1)) τ)) ((T : ℝ) - ↑(grid s T n k)),
      ∀ v ∈ Set.Ioc (grid s T n k : ℝ) ↑(min (grid s T n (k + 1)) τ),
        |V ((T : ℝ) - ↑(grid s T n k)) (x v.toNNReal) - V z (x (min (grid s T n (k + 1)) τ))| ≤ L) :
    |(backward u x s T τ T - backward u x s T τ s) - total u V x s T τ n| ≤ L * ((T : ℝ) - s) := by
  have hW : backward u x s T τ T - backward u x s T τ s =
      ∑ k ∈ Finset.range (2 ^ n),
        (backward u x s T τ (grid s T n (k + 1)) - backward u x s T τ (grid s T n k)) := by
    rw [Finset.sum_range_sub (fun k ↦ backward u x s T τ (grid s T n k)), grid_top hs, grid_zero]
  have hR : (T : ℝ) - s = ∑ k ∈ Finset.range (2 ^ n), ((grid s T n (k + 1) : ℝ) - grid s T n k) := by
    rw [Finset.sum_range_sub (fun k ↦ (grid s T n k : ℝ)), grid_top hs, grid_zero]
  rw [hW, hR, total, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk' : k < 2 ^ n := Finset.mem_range.1 hk
  exact cell hv hd x (le_grid s T n k) (grid_le_succ s T n k) (grid_le_top hs hk') he hl (ho k hk')

/-- The backward value is bounded by the bound of `u` at every time up to `T`. -/
private lemma abs_backward_le {u : ℝ → E → ℝ} {ε c : ℝ} (hb : ∀ z ∈ Set.Icc 0 ε, ∀ y, |u z y| ≤ c)
    (x : C(ℝ≥0, E)) {s T τ t : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε) (ht : t ≤ T) :
    |backward u x s T τ t| ≤ c := by
  have h1 : ((max s (min t τ) : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (max_le hs ((min_le_left _ _).trans ht))
  have h2 : (s : ℝ) ≤ (max s (min t τ) : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
  exact hb _ ⟨sub_nonneg.2 h1, by linarith⟩ _

/-- On a fine enough dyadic partition of `[s, T]`, the oscillation of `V` along the path is at most
`L` on every interval. -/
private lemma eventually_oscillation_le {V : ℝ → E → ℝ} {ε L : ℝ}
    (hv : ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ))
    (x : C(ℝ≥0, E)) {s T τ : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε) (hl : 0 < L) :
    ∀ᶠ n in atTop, ∀ k < 2 ^ n,
      ∀ z ∈ Set.Icc ((T : ℝ) - ↑(min (grid s T n (k + 1)) τ)) ((T : ℝ) - ↑(grid s T n k)),
      ∀ v ∈ Set.Ioc (grid s T n k : ℝ) ↑(min (grid s T n (k + 1)) τ),
        |V ((T : ℝ) - ↑(grid s T n k)) (x v.toNNReal) - V z (x (min (grid s T n (k + 1)) τ))| ≤ L := by
  have hc : ContinuousOn (fun a : ℝ × ℝ ↦ V a.1 (x a.2.toNNReal)) (Set.Icc 0 ε ×ˢ Set.Icc 0 (T : ℝ)) := by
    have hφ : Continuous fun a : ℝ × ℝ ↦ (a.1, x a.2.toNNReal) :=
      continuous_fst.prodMk (x.continuous.comp (continuous_real_toNNReal.comp continuous_snd))
    exact hv.comp hφ.continuousOn fun a ha ↦ ⟨ha.1, Set.mem_univ _⟩
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hδL⟩ := Metric.uniformContinuousOn_iff.1 huc L hl
  have hw : ∀ᶠ n : ℕ in atTop, (((T - s) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < δ :=
    (NNReal.tendsto_coe.2 (tendsto_dyadicPartition_width (T - s))).eventually_lt_const hδ
  filter_upwards [hw] with n hn k hk z hz v hvm
  set p := grid s T n k with hp
  set b := min (grid s T n (k + 1)) τ with hb
  have hsp : (s : ℝ) ≤ p := NNReal.coe_le_coe.2 (le_grid s T n k)
  have hbq : (b : ℝ) ≤ grid s T n (k + 1) := NNReal.coe_le_coe.2 (min_le_left _ _)
  have hqT : (grid s T n (k + 1) : ℝ) ≤ T := NNReal.coe_le_coe.2 (grid_le_top hs hk)
  have hqp : (grid s T n (k + 1) : ℝ) - p < δ := (grid_width s T n k).trans_lt hn
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hv1, hv2⟩ := hvm
  have h := hδL ((T : ℝ) - p, v) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    (z, (b : ℝ)) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩))
  rw [Real.dist_eq] at h
  simpa only [Real.toNNReal_coe] using h.le

/-- Let `|u(z, y)| ≤ c` on `[0, ε] × E`, with a time derivative `V` continuous there. Let `x` be a
continuous path and suppose `|V(z, x(v))| ≤ K` for all `z ∈ [0, ε]` and `v ∈ (0, τ]`, where `K ≥ 0`.
If `s ≤ T` and `T - s ≤ ε`, the dyadic sums of compensated increments with fixed parameter converge
to the increment over `[s, T]` of the stopped backward value of `u` along `x`. Each sum has absolute
value at most `2 * c + 2 * K * T`. -/
theorem limit {u V : ℝ → E → ℝ} {ε c K : ℝ}
    (hb : ∀ z ∈ Set.Icc 0 ε, ∀ y, |u z y| ≤ c)
    (hv : ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ))
    (hd : ∀ z ∈ Set.Icc 0 ε, ∀ y, HasDerivWithinAt (fun w ↦ u w y) (V z y) (Set.Icc 0 ε) z)
    (x : C(ℝ≥0, E)) {s T τ : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε)
    (hk : 0 ≤ K) (hK : ∀ z ∈ Set.Icc 0 ε, ∀ v ∈ Set.Ioc (0 : ℝ) (τ : ℝ), |V z (x v.toNNReal)| ≤ K) :
    let W := backward u x s T τ
    Tendsto (total u V x s T τ) atTop (𝓝 (W T - W s)) ∧
      ∀ n, |total u V x s T τ n| ≤ 2*c + 2*K*(T : ℝ) := by
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  refine ⟨Metric.tendsto_nhds.2 fun η hη ↦ ?_, fun n ↦ ?_⟩
  · have hT1 : (0 : ℝ) < T + 1 := by linarith
    have hl : 0 < η / ((T : ℝ) + 1) := div_pos hη hT1
    filter_upwards [eventually_oscillation_le (τ := τ) hv x hs he hl] with n hn
    have h := abs_sub_total_le hv hd x hs he hl.le n hn
    rw [dist_comm, Real.dist_eq]
    refine h.trans_lt ?_
    calc η / ((T : ℝ) + 1) * ((T : ℝ) - s) < η / ((T : ℝ) + 1) * ((T : ℝ) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hl
      _ = η := div_mul_cancel₀ η hT1.ne'
  · have h := abs_sub_total_le (τ := τ) (L := 2 * K) hv hd x hs he (by linarith) n (by
      intro k hkn z hz v hvm
      have hsp : (s : ℝ) ≤ grid s T n k := NNReal.coe_le_coe.2 (le_grid s T n k)
      have hbτ : ((min (grid s T n (k + 1)) τ : ℝ≥0) : ℝ) ≤ τ := NNReal.coe_le_coe.2 (min_le_right _ _)
      have hbq : ((min (grid s T n (k + 1)) τ : ℝ≥0) : ℝ) ≤ grid s T n (k + 1) :=
        NNReal.coe_le_coe.2 (min_le_left _ _)
      have hqT : (grid s T n (k + 1) : ℝ) ≤ T := NNReal.coe_le_coe.2 (grid_le_top hs hkn)
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨hv1, hv2⟩ := hvm
      have h1 := hK ((T : ℝ) - grid s T n k) ⟨by linarith, by linarith⟩ v ⟨by linarith, by linarith⟩
      have h2 := hK z ⟨by linarith, by linarith⟩ (min (grid s T n (k + 1)) τ : ℝ≥0) ⟨by linarith, hbτ⟩
      rw [Real.toNNReal_coe] at h2
      exact (abs_sub _ _).trans (by linarith))
    have hWT := abs_le.1 (abs_backward_le (τ := τ) hb x hs he le_rfl)
    have hWs := abs_le.1 (abs_backward_le (τ := τ) hb x hs he hs)
    have hKs : 0 ≤ 2 * K * (s : ℝ) := mul_nonneg (by linarith) hs0
    rw [mul_sub] at h
    have h' := abs_le.1 h
    exact abs_le.2 ⟨by linarith [hWT.1, hWs.2, h'.2], by linarith [hWT.2, hWs.1, h'.1]⟩

end BackwardMesh

end Kallenberg.Internal.PotentialTheory
