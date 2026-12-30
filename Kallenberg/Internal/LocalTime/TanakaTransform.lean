/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingBrownianPaths
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: Stopped transform for finitely many levels

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`.

* `TanakaTransform.transform`: the joint Laplace transform of the local times of a Brownian motion
  at finitely many levels in `[0, H]`, at the first time where the Brownian motion is at `H`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime.TanakaTransform

open Kallenberg.Internal.StochasticCalculus

/-! ### Sums along a partition, for one path -/

/-- The error of one step of the summation by parts. -/
private lemma abs_step_le {A v F F' d ε K : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hvε : v ≤ ε) (hF : 0 ≤ F') (hFK : F' ≤ K)
    (hd : |d - F' * v| ≤ ε * v) :
    |Real.exp (-A) * ((F' - F) - d) - (Real.exp (-(A + v)) * F' - Real.exp (-A) * F)| ≤ (K + 1) * ε * v := by
  have h1 : 0 ≤ Real.exp (-v) - 1 + v := by linarith [Real.add_one_le_exp (-v)]
  have h2 : Real.exp (-v) - 1 + v ≤ v * v := by
    have h3 : Real.exp (-v) * (1 + v) ≤ 1 := by
      calc Real.exp (-v) * (1 + v) ≤ Real.exp (-v) * Real.exp v :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_nonneg hv h1]
  have h3 : Real.exp (-A) * ((F' - F) - d) - (Real.exp (-(A + v)) * F' - Real.exp (-A) * F) =
      Real.exp (-A) * (-(F' * (Real.exp (-v) - 1 + v)) - (d - F' * v)) := by
    rw [neg_add, Real.exp_add]
    ring
  have h4 : |-(F' * (Real.exp (-v) - 1 + v)) - (d - F' * v)| ≤ (K + 1) * ε * v := by
    have h5 : F' * (Real.exp (-v) - 1 + v) ≤ K * (ε * v) :=
      mul_le_mul hFK (h2.trans (mul_le_mul_of_nonneg_right hvε hv)) h1 (hF.trans hFK)
    have h6 := mul_nonneg hF h1
    obtain ⟨h7, h8⟩ := abs_le.1 hd
    exact abs_le.2 ⟨by linarith, by nlinarith⟩
  rw [h3, abs_mul, Real.abs_exp]
  calc Real.exp (-A) * |-(F' * (Real.exp (-v) - 1 + v)) - (d - F' * v)|
      ≤ 1 * |-(F' * (Real.exp (-v) - 1 + v)) - (d - F' * v)| :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg _)
    _ ≤ (K + 1) * ε * v := by rwa [one_mul]

/-- The error of the summation by parts along a partition. -/
private lemma abs_sum_sub_le {S : Finset ℝ} {a b c : ℝ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ x ∈ S, b x = a x * c x)
    {F : ℕ → ℝ} {l : ℝ → ℕ → ℝ} {K ε : ℝ} (hl : ∀ x ∈ S, Monotone (l x)) (hl0 : ∀ x ∈ S, 0 ≤ l x 0)
    (hF : ∀ k, 0 ≤ F k) (hFK : ∀ k, F k ≤ K) (N : ℕ)
    (hstep : ∀ k < N, ∑ x ∈ S, a x * l x (k + 1) - ∑ x ∈ S, a x * l x k ≤ ε)
    (hvis : ∀ k < N, ∀ x ∈ S, l x k ≠ l x (k + 1) → |c x - F (k + 1)| ≤ ε) :
    |∑ k ∈ Finset.range N, Real.exp (-∑ x ∈ S, a x * l x k) *
        ((F (k + 1) - ∑ x ∈ S, b x * l x (k + 1)) - (F k - ∑ x ∈ S, b x * l x k)) -
      (Real.exp (-∑ x ∈ S, a x * l x N) * F N - Real.exp (-∑ x ∈ S, a x * l x 0) * F 0)| ≤
      (K + 1) * ε * (∑ x ∈ S, a x * l x N - ∑ x ∈ S, a x * l x 0) := by
  rw [← Finset.sum_range_sub (fun k ↦ Real.exp (-∑ x ∈ S, a x * l x k) * F k) N,
    ← Finset.sum_range_sub (fun k ↦ ∑ x ∈ S, a x * l x k) N, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkN := Finset.mem_range.1 hk
  have hA : 0 ≤ ∑ x ∈ S, a x * l x k :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (ha x hx) ((hl0 x hx).trans (hl x hx (Nat.zero_le k)))
  have hv : 0 ≤ ∑ x ∈ S, a x * l x (k + 1) - ∑ x ∈ S, a x * l x k :=
    sub_nonneg.2 (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hl x hx (Nat.le_succ k)) (ha x hx))
  have hd : |(∑ x ∈ S, b x * l x (k + 1) - ∑ x ∈ S, b x * l x k) -
      F (k + 1) * (∑ x ∈ S, a x * l x (k + 1) - ∑ x ∈ S, a x * l x k)| ≤
      ε * (∑ x ∈ S, a x * l x (k + 1) - ∑ x ∈ S, a x * l x k) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    have h1 : b x * l x (k + 1) - b x * l x k - F (k + 1) * (a x * l x (k + 1) - a x * l x k) =
        (c x - F (k + 1)) * (a x * (l x (k + 1) - l x k)) := by
      rw [hb x hx]; ring
    have h2 : 0 ≤ a x * (l x (k + 1) - l x k) :=
      mul_nonneg (ha x hx) (sub_nonneg.2 (hl x hx (Nat.le_succ k)))
    rw [h1, ← mul_sub, abs_mul, abs_of_nonneg h2]
    by_cases h : l x k = l x (k + 1)
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hvis k hkN x hx h) h2
  have h := abs_step_le (F := F k) hA hv (hstep k hkN) (hF (k + 1)) (hFK (k + 1)) hd
  rw [add_sub_cancel] at h
  convert h using 3
  ring

/-- Summation by parts: the sum of the increments of a bounded sequence, with antitone weights in
`[0, 1]`, is bounded. -/
private lemma abs_sum_mul_sub_le {u M : ℕ → ℝ} {C : ℝ} (hu : Antitone u) (hu0 : ∀ k, 0 ≤ u k) (hu1 : u 0 ≤ 1)
    (hM : ∀ k, |M k| ≤ C) (N : ℕ) : |∑ k ∈ Finset.range N, u k * (M (k + 1) - M k)| ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hM 0)
  have key : |∑ k ∈ Finset.range N, u k * (M (k + 1) - M k) - u N * M N| ≤ C * (2 * u 0 - u N) := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hu0 0)]
      nlinarith [mul_le_mul_of_nonneg_left (hM 0) (hu0 0)]
    | succ N ih =>
      have h1 : ∑ k ∈ Finset.range (N + 1), u k * (M (k + 1) - M k) - u (N + 1) * M (N + 1) =
          (∑ k ∈ Finset.range N, u k * (M (k + 1) - M k) - u N * M N) + (u N - u (N + 1)) * M (N + 1) := by
        rw [Finset.sum_range_succ]; ring
      have h2 : 0 ≤ u N - u (N + 1) := sub_nonneg.2 (hu (Nat.le_succ N))
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h2]
      nlinarith [mul_le_mul_of_nonneg_left (hM (N + 1)) h2]
  have h1 : |u N * M N| ≤ u N * C := by
    rw [abs_mul, abs_of_nonneg (hu0 N)]
    exact mul_le_mul_of_nonneg_left (hM N) (hu0 N)
  have h2 := abs_add_le (∑ k ∈ Finset.range N, u k * (M (k + 1) - M k) - u N * M N) (u N * M N)
  rw [sub_add_cancel] at h2
  nlinarith [mul_le_mul_of_nonneg_left hu1 hC]

/-- The properties of one path used in the proof: `F = 1 + M + ∑ b_x L_x`, where `L_x` is
nondecreasing and moves only at times when `F = c_x`. -/
private structure IsGoodPath (S : Finset ℝ) (b c : ℝ → ℝ) (F M : ℝ≥0 → ℝ) (L : ℝ → ℝ≥0 → ℝ) : Prop where
  continuous : Continuous F
  zero : F 0 = 1
  nonneg : ∀ t, 0 ≤ F t
  eq : ∀ t, F t = 1 + M t + ∑ x ∈ S, b x * L x t
  mono : ∀ x ∈ S, Monotone (L x)
  cont : ∀ x ∈ S, Continuous (L x)
  start : ∀ x ∈ S, L x 0 = 0
  visit : ∀ x ∈ S, ∀ s t, s ≤ t → L x s ≠ L x t → ∃ r ∈ Set.Icc s t, F r = c x

/-- The properties of a path are stable under a continuous nondecreasing change of time. -/
private lemma IsGoodPath.comp {S : Finset ℝ} {b c : ℝ → ℝ} {F M : ℝ≥0 → ℝ} {L : ℝ → ℝ≥0 → ℝ} (h : IsGoodPath S b c F M L)
    {g : ℝ≥0 → ℝ≥0} (hg : Continuous g) (hgm : Monotone g) (hg0 : g 0 = 0) :
    IsGoodPath S b c (fun t ↦ F (g t)) (fun t ↦ M (g t)) (fun x t ↦ L x (g t)) where
  continuous := h.continuous.comp hg
  zero := by rw [hg0, h.zero]
  nonneg t := h.nonneg _
  eq t := h.eq _
  mono x hx := (h.mono x hx).comp hgm
  cont x hx := (h.cont x hx).comp hg
  start x hx := by rw [hg0, h.start x hx]
  visit x hx s t hst hne := by
    obtain ⟨r, hr, hFr⟩ := h.visit x hx (g s) (g t) (hgm hst) hne
    obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc hst hg.continuousOn hr
    exact ⟨r', hr', hFr⟩

/-- The properties of a path are stable under stopping. -/
private lemma IsGoodPath.stopped {Ω : Type*} {S : Finset ℝ} {b c : ℝ → ℝ} {F M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : IsGoodPath S b c (fun t ↦ F t ω) (fun t ↦ M t ω) (fun x t ↦ L x t ω)) (τ : Ω → WithTop ℝ≥0) :
    IsGoodPath S b c (fun t ↦ stoppedProcess F τ t ω) (fun t ↦ stoppedProcess M τ t ω)
      (fun x t ↦ stoppedProcess (L x) τ t ω) := by
  simp only [stoppedProcess]
  cases τ ω with
  | top => simpa only [untopA_min_top] using h
  | coe T =>
    simp only [untopA_min_coe]
    exact h.comp (g := fun t ↦ min t T) (by fun_prop) (fun s t hst ↦ min_le_min_right _ hst) (by simp)

/-- A continuous path has small oscillation on the cells of fine dyadic partitions. -/
private lemma eventually_abs_sub_lt {G : ℝ≥0 → ℝ} (hG : Continuous G) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < 2 ^ n, ∀ r ∈ Set.Icc (dyadicPartition t n k) (dyadicPartition t n (k + 1)),
      |G r - G (dyadicPartition t n (k + 1))| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hG.continuousOn) ε hε
  have hw := (NNReal.tendsto_coe.2 (tendsto_dyadicPartition_width t)).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hw] with n hn k hk r hr
  have hk1 : dyadicPartition t n (k + 1) ≤ t := dyadicPartition_le_top t n hk
  refine h r ⟨zero_le, hr.2.trans hk1⟩ _ ⟨zero_le, hk1⟩ ?_
  have h1 : (dyadicPartition t n (k + 1) : ℝ) - dyadicPartition t n k = ((t / 2 ^ n : ℝ≥0) : ℝ) := by
    rw [← dyadicPartition_sub_succ t n k, NNReal.coe_sub (dyadicPartition_mono t n (Nat.le_succ k))]
  have h2 : (dyadicPartition t n k : ℝ) ≤ r := NNReal.coe_le_coe.2 hr.1
  have h3 : (r : ℝ) ≤ dyadicPartition t n (k + 1) := NNReal.coe_le_coe.2 hr.2
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- For one path, the sums `∑ exp (-A) ΔM` along the dyadic partitions converge to `exp (-A) F - 1`.
-/
private lemma IsGoodPath.tendsto_sum {S : Finset ℝ} {a b c : ℝ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ x ∈ S, b x = a x * c x)
    {F M : ℝ≥0 → ℝ} {L : ℝ → ℝ≥0 → ℝ} {K : ℝ} (h : IsGoodPath S b c F M L) (hK : ∀ t, F t ≤ K) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 ^ n), Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k)) *
      (M (dyadicPartition t n (k + 1)) - M (dyadicPartition t n k))) atTop
      (𝓝 (Real.exp (-∑ x ∈ S, a x * L x t) * F t - 1)) := by
  have hK0 : 0 ≤ K := (h.nonneg 0).trans (hK 0)
  have hAc : Continuous fun s ↦ ∑ x ∈ S, a x * L x s :=
    continuous_finsetSum _ fun x hx ↦ continuous_const.mul (h.cont x hx)
  have hA0 : ∑ x ∈ S, a x * L x 0 = 0 := Finset.sum_eq_zero fun x hx ↦ by rw [h.start x hx, mul_zero]
  have hAt : 0 ≤ ∑ x ∈ S, a x * L x t := Finset.sum_nonneg fun x hx ↦
    mul_nonneg (ha x hx) ((h.start x hx).symm.le.trans (h.mono x hx zero_le))
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨D, hD⟩ : ∃ D, D = (K + 1) * (∑ x ∈ S, a x * L x t + 1) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  have hε : 0 < η / (2 * D) := by positivity
  filter_upwards [eventually_abs_sub_lt h.continuous t hε, eventually_abs_sub_lt hAc t hε] with n hnF hnA
  have key := abs_sum_sub_le (F := fun k ↦ F (dyadicPartition t n k)) (l := fun x k ↦ L x (dyadicPartition t n k))
    (K := K) (ε := η / (2 * D)) ha hb (fun x hx i j hij ↦ h.mono x hx (dyadicPartition_mono t n hij))
    (fun x hx ↦ (h.start x hx).symm.le.trans (h.mono x hx zero_le)) (fun k ↦ h.nonneg _) (fun k ↦ hK _) (2 ^ n)
    (fun k hk ↦ ?_) (fun k hk x hx hne ↦ ?_)
  · simp only [dyadicPartition_top, dyadicPartition_zero, hA0, h.zero, neg_zero, Real.exp_zero, mul_one, sub_zero] at key
    have hsum : ∑ k ∈ Finset.range (2 ^ n), Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k)) *
        (M (dyadicPartition t n (k + 1)) - M (dyadicPartition t n k)) =
        ∑ k ∈ Finset.range (2 ^ n), Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k)) *
        ((F (dyadicPartition t n (k + 1)) - ∑ x ∈ S, b x * L x (dyadicPartition t n (k + 1))) -
          (F (dyadicPartition t n k) - ∑ x ∈ S, b x * L x (dyadicPartition t n k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h.eq (dyadicPartition t n (k + 1)), h.eq (dyadicPartition t n k)]
      ring
    rw [Real.dist_eq, hsum]
    refine key.trans_lt ?_
    have h1 : (K + 1) * (η / (2 * D)) * ∑ x ∈ S, a x * L x t ≤ η / (2 * D) * D := by
      have h2 : η / (2 * D) * D = (K + 1) * (η / (2 * D)) * (∑ x ∈ S, a x * L x t + 1) := by
        rw [hD]; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : η / (2 * D) * D = η / 2 := by field_simp
    linarith
  · have h1 := hnA k hk _ (Set.left_mem_Icc.2 (dyadicPartition_mono t n (Nat.le_succ k)))
    rw [abs_sub_comm] at h1
    exact (le_abs_self _).trans h1.le
  · obtain ⟨r, hr, hFr⟩ := h.visit x hx _ _ (dyadicPartition_mono t n (Nat.le_succ k)) hne
    rw [← hFr]
    exact (hnF k hk r hr).le

/-! ### The expectation -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- An increment of a martingale, multiplied by a bounded variable of the past, has mean `0`. -/
private lemma integrable_and_integral_mul_sub {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t) {U : Ω → ℝ}
    (hU : StronglyMeasurable[𝓕 s] U) {C : ℝ} (hC : ∀ᵐ ω ∂P, ‖U ω‖ ≤ C) :
    Integrable (fun ω ↦ U ω * (M t ω - M s ω)) P ∧ ∫ ω, U ω * (M t ω - M s ω) ∂P = 0 := by
  have hUm : AEStronglyMeasurable U P := (hU.mono (𝓕.le s)).aestronglyMeasurable
  have ht : Integrable (fun ω ↦ U ω * M t ω) P := (hM.integrable t).bdd_mul hUm hC
  have hs : Integrable (fun ω ↦ U ω * M s ω) P := (hM.integrable s).bdd_mul hUm hC
  have h1 : ∫ ω, U ω * M t ω ∂P = ∫ ω, U ω * M s ω ∂P := by
    rw [← integral_condExp (𝓕.le s) (f := fun ω ↦ U ω * M t ω)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) hU (hM.integrable t) C hC, hM.condExp_ae_eq hst]
      with ω h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2]
  simp only [mul_sub]
  exact ⟨ht.sub hs, by rw [integral_sub ht hs, h1, sub_self]⟩

/-- The identity `E exp (-A_t) F_t = 1` when the martingale part is a bounded martingale. -/
private lemma integral_eq_one_of_bounded {S : Finset ℝ} {a b c : ℝ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ x ∈ S, b x = a x * c x)
    {F M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {K C : ℝ} (hM : Martingale M 𝓕 P) (hC : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    (hL : ∀ x ∈ S, StronglyAdapted 𝓕 (L x))
    (hgood : ∀ᵐ ω ∂P, IsGoodPath S b c (fun t ↦ F t ω) (fun t ↦ M t ω) (fun x t ↦ L x t ω))
    (hK : ∀ᵐ ω ∂P, ∀ t, F t ω ≤ K) (t : ℝ≥0) :
    ∫ ω, Real.exp (-∑ x ∈ S, a x * L x t ω) * F t ω ∂P = 1 := by
  have hstep (n k : ℕ) := integrable_and_integral_mul_sub hM (dyadicPartition_mono t n (Nat.le_succ k))
    (U := fun ω ↦ Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k) ω)) (C := 1)
    (Real.continuous_exp.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum S fun x hx ↦ ((hL x hx _).const_mul (a x))).neg) (by
        filter_upwards [hgood] with ω hω
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun x hx ↦
          mul_nonneg (ha x hx) ((hω.start x hx).symm.le.trans (hω.mono x hx zero_le)))))
  have hsumi (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k) ω) *
        (M (dyadicPartition t n (k + 1)) ω - M (dyadicPartition t n k) ω)) P :=
    integrable_finsetSum _ fun k _ ↦ (hstep n k).1
  have hone (n : ℕ) : ∫ ω, (1 + ∑ k ∈ Finset.range (2 ^ n), Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k) ω) *
        (M (dyadicPartition t n (k + 1)) ω - M (dyadicPartition t n k) ω)) ∂P = 1 := by
    rw [integral_add (integrable_const _) (hsumi n), integral_finsetSum _ fun k _ ↦ (hstep n k).1,
      Finset.sum_eq_zero fun k _ ↦ (hstep n k).2]
    simp
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ 1 + 2 * C)
    (f := fun ω ↦ Real.exp (-∑ x ∈ S, a x * L x t ω) * F t ω)
    (fun n ↦ ((integrable_const (1 : ℝ)).add (hsumi n)).aestronglyMeasurable) (integrable_const _) (fun n ↦ by
      filter_upwards [hgood, hC] with ω hω hCω
      have h1 := abs_sum_mul_sub_le (u := fun k ↦ Real.exp (-∑ x ∈ S, a x * L x (dyadicPartition t n k) ω))
        (M := fun k ↦ M (dyadicPartition t n k) ω) (C := C)
        (fun i j hij ↦ Real.exp_le_exp.2 (neg_le_neg (Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left (hω.mono x hx (dyadicPartition_mono t n hij)) (ha x hx))))
        (fun k ↦ (Real.exp_pos _).le) (Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun x hx ↦
          mul_nonneg (ha x hx) ((hω.start x hx).symm.le.trans (hω.mono x hx zero_le))))) (fun k ↦ hCω _) (2 ^ n)
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, Real.norm_eq_abs]
      exact add_le_add le_rfl h1) (by
      filter_upwards [hgood, hK] with ω hω hKω
      have h1 := (hω.tendsto_sum ha hb hKω t).const_add 1
      rwa [add_sub_cancel] at h1)
  refine tendsto_nhds_unique hlim ?_
  simp only [Pi.add_apply, hone]
  exact tendsto_const_nhds

/-- The bound used for dominated convergence. -/
private lemma IsGoodPath.norm_le {S : Finset ℝ} {a b c : ℝ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x) {F M : ℝ≥0 → ℝ} {L : ℝ → ℝ≥0 → ℝ}
    {K : ℝ} (h : IsGoodPath S b c F M L) (hK : ∀ t, F t ≤ K) (t : ℝ≥0) :
    ‖Real.exp (-∑ x ∈ S, a x * L x t) * F t‖ ≤ K := by
  rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, abs_of_nonneg (h.nonneg t)]
  have h1 : Real.exp (-∑ x ∈ S, a x * L x t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun x hx ↦
    mul_nonneg (ha x hx) ((h.start x hx).symm.le.trans (h.mono x hx zero_le))))
  calc Real.exp (-∑ x ∈ S, a x * L x t) * F t ≤ 1 * F t := mul_le_mul_of_nonneg_right h1 (h.nonneg t)
    _ ≤ K := by rw [one_mul]; exact hK t

variable [𝓕.IsRightContinuous]

/-- The identity `E exp (-A_t) F_t = 1` when the martingale part is a continuous local martingale
and `F` is bounded. -/
private lemma integral_eq_one (h𝓕 : 𝓕.IsCompleteFor P) {S : Finset ℝ} {a b c : ℝ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x)
    (hb : ∀ x ∈ S, b x = a x * c x) {F M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : ∀ x ∈ S, StronglyAdapted 𝓕 (L x))
    (hgood : ∀ᵐ ω ∂P, IsGoodPath S b c (fun t ↦ F t ω) (fun t ↦ M t ω) (fun x t ↦ L x t ω))
    (hK : ∀ᵐ ω ∂P, ∀ t, F t ω ≤ K) (t : ℝ≥0) :
    ∫ ω, Real.exp (-∑ x ∈ S, a x * L x t ω) * F t ω ∂P = 1 := by
  obtain ⟨σ, hσ, hσM⟩ := Kallenberg.exists_isLocalizingSequence_bounded h𝓕 hM
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hgood] with ω hω
    have h1 := hω.eq 0
    rw [hω.zero, Finset.sum_eq_zero fun x hx ↦ by rw [hω.start x hx, mul_zero]] at h1
    linarith
  have hone (n : ℕ) : ∫ ω, Real.exp (-∑ x ∈ S, a x * stoppedProcess (L x) (σ n) t ω) * stoppedProcess F (σ n) t ω ∂P = 1 := by
    obtain ⟨hmart, C, hC⟩ := hσM n
    refine integral_eq_one_of_bounded (K := K) (L := fun x ↦ stoppedProcess (L x) (σ n)) ha hb hmart hC (fun x hx ↦ ?_) ?_ ?_ t
    · refine stronglyAdapted_stoppedProcess_of_rc h𝓕 (hL x hx) ?_ (hσ.isStoppingTime n)
      filter_upwards [hgood] with ω hω using (hω.cont x hx).isRightContinuous
    · filter_upwards [hgood, hM0] with ω hω h0
      simpa only [h0, sub_zero] using hω.stopped (σ n)
    · filter_upwards [hK] with ω hω s using hω _
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ K)
    (f := fun ω ↦ Real.exp (-∑ x ∈ S, a x * L x t ω) * F t ω)
    (fun n ↦ (integrable_of_integral_eq_one (hone n)).aestronglyMeasurable) (integrable_const _) (fun n ↦ by
      filter_upwards [hgood, hK] with ω hω hKω
      exact (hω.stopped (σ n)).norm_le ha (fun s ↦ hKω _) t) (by
      filter_upwards [hσ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      have h1 (X : ℝ≥0 → Ω → ℝ) : stoppedProcess X (σ n) t ω = X t ω := stoppedProcess_eq_of_le (le_of_lt hn)
      simp only [h1])
  refine tendsto_nhds_unique hlim ?_
  simp only [hone]
  exact tendsto_const_nhds

/-- A continuous path from `0` that exceeds `H > 0` has a first time where it is at `H`, and is at
most `H` before. -/
private lemma exists_first_hit {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {H : ℝ} (hH : 0 < H) (hc : Continuous fun t ↦ B t ω) (h0 : B 0 ω = 0)
    (hex : ∃ t, H < B t ω) : ∃ T : ℝ≥0, hittingPos B {H} ω = T ∧ B T ω = H ∧ ∀ s ≤ T, B s ω ≤ H := by
  have hivt (t : ℝ≥0) (ht : H < B t ω) : ∃ r ≤ t, B r ω = H := by
    obtain ⟨r, hr, hrH⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hc.continuousOn
      (show H ∈ Set.Icc (B 0 ω) (B t ω) from ⟨by rw [h0]; exact hH.le, ht.le⟩)
    exact ⟨r, hr.2, hrH⟩
  have hcl : IsClosed {t : ℝ≥0 | B t ω = H} := isClosed_eq hc continuous_const
  have hne : {t : ℝ≥0 | B t ω = H}.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    obtain ⟨r, -, hr⟩ := hivt t ht
    exact ⟨r, hr⟩
  have hmem : B (sInf {t : ℝ≥0 | B t ω = H}) ω = H := hcl.csInf_mem hne (OrderBot.bddBelow _)
  refine ⟨sInf {t : ℝ≥0 | B t ω = H}, le_antisymm (sInf_le ⟨_, ⟨?_, hmem⟩, rfl⟩) (le_sInf ?_), hmem, fun s hs ↦ ?_⟩
  · refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [h, h0] at hmem
    exact hH.ne hmem
  · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) ht)
  · by_contra! hlt
    obtain ⟨r, hrs, hr⟩ := hivt s hlt
    have h1 : sInf {t : ℝ≥0 | B t ω = H} ≤ r := csInf_le (OrderBot.bddBelow _) hr
    have h2 : r = s := le_antisymm hrs (hs.trans h1)
    rw [h2] at hr
    exact hlt.ne' hr

/-- [kallenberg2021], used for Lemma 29.16 and Theorem 29.17: the Laplace transform of the local
times `L x` of an `𝓕`-Brownian motion at finitely many levels `x ∈ S ⊆ [0, H]`, at the first time
`τ` where the Brownian motion is at `H > 0`. This time is almost surely finite. If the weights
`a ≥ 0` and `b ≥ 0` satisfy `b x = a x (1 + ∑ 2 b y (x - y)⁺)`, the sum being over `y ∈ S`, then
`E exp (-∑ a x L_τ^x) = (1 + ∑ 2 b x (H - x))⁻¹`. The level `H` itself is allowed. -/
theorem transform {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B)
    {H : ℝ} (hH : 0 < H) (S : Finset ℝ) (hx : ∀ x ∈ S, x ∈ Set.Icc 0 H)
    (a b : ℝ → ℝ) (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ x ∈ S, 0 ≤ b x)
    (he : ∀ x ∈ S, b x = a x * (1 + ∑ y ∈ S, 2 * b y * max (x - y) 0))
    {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : ∀ x ∈ S, IsSemimartingaleLocalTime 𝓕 P B x (L x)) :
    (∀ᵐ ω ∂P, hittingPos B {H} ω ≠ ⊤) ∧
      (∫ ω, Real.exp (-(∑ x ∈ S, a x * L x ((hittingPos B {H} ω).untopD 0) ω)) ∂P) =
        (1 + ∑ x ∈ S, 2 * b x * (H - x))⁻¹ := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ z, f z = 1 + ∑ y ∈ S, 2 * b y * max (z - y) 0 := ⟨_, fun _ ↦ rfl⟩
  have hfc : Continuous f := by
    rw [funext hf]
    fun_prop
  have hfm : Monotone f := fun z w hzw ↦ by
    rw [hf, hf]
    refine add_le_add le_rfl (Finset.sum_le_sum fun y hy ↦ ?_)
    exact mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) (mul_nonneg zero_le_two (hb y hy))
  have hf1 (z : ℝ) : 1 ≤ f z := by
    rw [hf]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (mul_nonneg zero_le_two (hb y hy)) (le_max_right _ _))
  have hfH : f H = 1 + ∑ x ∈ S, 2 * b x * (H - x) := by
    rw [hf]
    congr 1
    refine Finset.sum_congr rfl fun x hxS ↦ ?_
    rw [max_eq_left (sub_nonneg.2 (hx x hxS).2)]
  have hf0 : f 0 = 1 := by
    rw [hf, Finset.sum_eq_zero fun y hy ↦ ?_, add_zero]
    rw [max_eq_right (by linarith [(hx y hy).1]), mul_zero]
  have he' : ∀ x ∈ S, b x = a x * f x := fun x hxS ↦ by rw [hf]; exact he x hxS
  have hBM : IsContinuousLocalMartingale 𝓕 P B := (Kallenberg.isCovariation_brownian hB.1 hB.2).1
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hBX : IsContinuousSemimartingale 𝓕 P B := Kallenberg.isContinuousSemimartingale_examples.1 B hBM
  -- the local times and Tanaka's formula
  have hLreg : ∀ x ∈ S, StronglyAdapted 𝓕 (L x) ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ L x t ω) ∧ L x 0 ω = 0 := fun x hxS ↦ by
    obtain ⟨h1, h2⟩ := (Kallenberg.exists_isSemimartingaleLocalTime_and_unique hc hBX x).2.2 (L x) (hL x hxS)
    exact ⟨fun t ↦ (h1 t).stronglyMeasurable, h2⟩
  have hL' : ∀ x ∈ S, ∃ I : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P B (fun t ω ↦ Real.leftSign (B t ω - x)) I ∧
      Indistinguishable P (L x) fun t ω ↦ |B t ω - x| - |B 0 ω - x| - I t ω := hL
  choose! I hI hLI using hL'
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0 → Ω → ℝ, ∀ t ω, M t ω = ∑ x ∈ S, b x * (B t ω + I x t ω) := ⟨_, fun _ _ ↦ rfl⟩
  have hM : IsContinuousLocalMartingale 𝓕 P M := by
    have h1 := Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_finsetSum hc
      (M := fun (x : S) t ω ↦ B t ω + I x t ω) (fun x ↦ IsContinuousLocalMartingale.add hc hBM
        (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_of_isSemimartingaleIntegral hc hBM (hI x x.2)).1)
      S.attach (fun x ↦ b x)
    convert h1 using 1
    funext t ω
    rw [hMdef]
    exact (Finset.sum_attach S fun x ↦ b x * (B t ω + I x t ω)).symm
  have hgood : ∀ᵐ ω ∂P, IsGoodPath S b f (fun t ↦ f (B t ω)) (fun t ↦ M t ω) (fun x t ↦ L x t ω) := by
    filter_upwards [hBM.continuous, hB0, (eventually_all_finset S).2 fun x hxS ↦ (hLreg x hxS).2,
      (eventually_all_finset S).2 fun x hxS ↦ hLI x hxS,
      (eventually_all_finset S).2 fun x hxS ↦
        Kallenberg.ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime hc (hL x hxS),
      (eventually_all_finset S).2 fun x hxS ↦ ae_forall_eq_on_Icc_of_isSemimartingaleLocalTime_of_ne hc (hL x hxS)]
      with ω h1 h2 h3 h4 h5 h6
    refine ⟨hfc.comp h1, by rw [h2, hf0], fun t ↦ zero_le_one.trans (hf1 _), fun t ↦ ?_, fun x hxS ↦ (h5 x hxS).1,
      fun x hxS ↦ (h3 x hxS).1, fun x hxS ↦ (h3 x hxS).2, fun x hxS s t hst hne ↦ ?_⟩
    · rw [hf, hMdef, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x hxS ↦ ?_
      have h7 := h4 x hxS t
      rw [h2, zero_sub, abs_neg, abs_of_nonneg (hx x hxS).1] at h7
      have h8 : 2 * max (B t ω - x) 0 = |B t ω - x| + (B t ω - x) := by
        rcases le_total 0 (B t ω - x) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h, abs_of_nonpos h]; ring
      rw [h7, mul_right_comm, h8]
      ring
    · by_contra! hno
      exact hne (h6 x hxS s t hst (fun r hr hrx ↦ hno r hr (by rw [hrx])) t (Set.right_mem_Icc.2 hst)).symm
  -- the hitting time
  obtain ⟨Y, hY, hYc, hBY⟩ := exists_continuous_indistinguishable hc hBM.stronglyAdapted hBM.continuous
  have hτ : IsStoppingTime 𝓕 (hittingPos Y {H}) := by
    have h1 := Kallenberg.isWeaklyOptional_iff.1 (Kallenberg.isWeaklyOptional_hittingPos_of_isClosed
      (fun t ↦ (hY t).measurable) hYc (isClosed_singleton (x := H)))
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h1
  have hhit : ∀ᵐ ω ∂P, ∃ T : ℝ≥0, hittingPos Y {H} ω = T ∧ hittingPos B {H} ω = T ∧ B T ω = H ∧ ∀ s ≤ T, B s ω ≤ H := by
    filter_upwards [hBM.continuous, hB0, hBY, Kallenberg.Internal.FunctionalConvergence.ae_forall_exists_gt_of_isBrownianReal hB.1]
      with ω h1 h2 h3 h4
    obtain ⟨T, hT, hBT, hle⟩ := exists_first_hit hH h1 h2 (h4 H)
    refine ⟨T, ?_, hT, hBT, hle⟩
    rw [← hT]
    simp only [hittingPos, h3]
  refine ⟨hhit.mono fun ω ⟨T, _, hT, _⟩ ↦ by rw [hT]; exact WithTop.coe_ne_top, ?_⟩
  have hgood' := hgood.mono fun ω h ↦ h.stopped (F := fun t ω ↦ f (B t ω)) (M := M) (L := L) (hittingPos Y {H})
  have hK : ∀ᵐ ω ∂P, ∀ t, stoppedProcess (fun t ω ↦ f (B t ω)) (hittingPos Y {H}) t ω ≤ f H := by
    filter_upwards [hhit] with ω ⟨T, hT, _, _, hle⟩ t
    refine hfm (hle _ ?_)
    rw [hT, untopA_min_coe]
    exact min_le_right _ _
  have hone (t : ℝ≥0) := integral_eq_one hc ha he' (isContinuousLocalMartingale_stoppedProcess hc hM hτ)
    (L := fun x ↦ stoppedProcess (L x) (hittingPos Y {H}))
    (fun x hxS ↦ stronglyAdapted_stoppedProcess_of_rc hc (hLreg x hxS).1
      ((hLreg x hxS).2.mono fun ω h ↦ h.1.isRightContinuous) hτ) hgood' hK t
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ f H)
    (F := fun (n : ℕ) ω ↦ Real.exp (-∑ x ∈ S, a x * stoppedProcess (L x) (hittingPos Y {H}) n ω) *
      stoppedProcess (fun t ω ↦ f (B t ω)) (hittingPos Y {H}) n ω)
    (f := fun ω ↦ Real.exp (-(∑ x ∈ S, a x * L x ((hittingPos B {H} ω).untopD 0) ω)) * f H)
    (fun n ↦ (integrable_of_integral_eq_one (hone n)).aestronglyMeasurable) (integrable_const _) (fun n ↦ by
      filter_upwards [hgood', hK] with ω hω hKω
      exact hω.norm_le ha hKω n) (by
      filter_upwards [hhit] with ω ⟨T, hT, hT', hBT, _⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn
      simp only [stoppedProcess, hT, hT', untopA_min_coe, min_eq_right hn, hBT, WithTop.untopD_coe])
  simp only [hone] at hlim
  have h1 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [integral_mul_const] at h1
  rw [← hfH]
  exact eq_inv_of_mul_eq_one_left h1

end Stochastic

end Kallenberg.Internal.LocalTime.TanakaTransform
