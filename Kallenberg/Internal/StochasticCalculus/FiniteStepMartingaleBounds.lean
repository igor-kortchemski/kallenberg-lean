/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks

/-! # Auxiliary results ([kallenberg2021], 18.3 for finitely many steps)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SquareIntegrable`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Dyadic times from above, for one path -/

section Dyadic

/-- The dyadic time of level `n` strictly above `c`; it is `⊤` if `c` is. -/
private noncomputable def dyadicAbove (n : ℕ) (c : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  c.map fun r ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n

private lemma tendsto_dyadicAbove_coe (r : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) atTop (𝓝 r) := by
  have h1 : Tendsto (fun n : ℕ ↦ r + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le (a := (1 / 2 : ℝ≥0))) (by
        rw [← NNReal.coe_lt_coe]; norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ ?_) fun n ↦ ?_
  · have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
    beta_reduce
    rw [le_div_iff₀ h2, mul_comm]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
    beta_reduce
    have h3 : (1 / 2 * 2 : ℝ≥0) = 1 := by simp
    rw [div_le_iff₀ h2, add_mul, ← mul_pow, mul_comm r, h3, one_pow]
    push_cast
    exact add_le_add (Nat.floor_le zero_le) le_rfl

/-- The dyadic times from above, cut at `t`, converge. -/
private lemma tendsto_min_dyadicAbove (t : ℝ≥0) (c : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (min (t : WithTop ℝ≥0) (dyadicAbove n c)).untopA) atTop
      (𝓝 (min (t : WithTop ℝ≥0) c).untopA) := by
  cases c with
  | top => exact tendsto_const_nhds
  | coe r =>
    simp only [dyadicAbove, WithTop.map_coe, untopA_min_coe]
    exact tendsto_const_nhds.min (tendsto_dyadicAbove_coe r)

private lemma sum_ite_mul_sub (a : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ Finset.range n, (if i ≤ j then (1 : ℝ) else 0) * (a (j + 1) - a j) = a n - a (min n i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases le_or_gt i n with h | h
    · rw [ite_eq_left h, min_eq_right h, min_eq_right (h.trans n.le_succ)]
      ring
    · rw [ite_eq_right (not_le.2 h), min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      ring

/-- The increment of a path from the dyadic time above `c` to `t`, as a sum of increments on the
dyadic grid. -/
private lemma sum_ite_lt_mul_sub_grid (x : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) (c : WithTop ℝ≥0) :
    ∑ j ∈ Finset.range ⌈2 ^ n * t⌉₊, (if c < (((j : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0) *
      (x (min t (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n)) - x (min t ((j : ℝ≥0) / 2 ^ n))) =
        x t - x (min (t : WithTop ℝ≥0) (dyadicAbove n c)).untopA := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  cases c with
  | top =>
    have h1 : (min (t : WithTop ℝ≥0) (dyadicAbove n ⊤)).untopA = t := untopA_min_top t
    rw [h1, sub_self]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right not_top_lt, zero_mul]
  | coe r =>
    simp only [dyadicAbove, WithTop.map_coe, untopA_min_coe]
    have h1 (j : ℕ) : ((r : WithTop ℝ≥0) < (((j : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)) ↔ ⌊2 ^ n * r⌋₊ + 1 ≤ j := by
      rw [WithTop.coe_lt_coe, lt_div_iff₀ h2, mul_comm r, ← Nat.floor_lt zero_le, Nat.succ_le_iff]
    simp only [h1]
    have h3 : t ≤ (⌈2 ^ n * t⌉₊ : ℝ≥0) / 2 ^ n := by
      rw [le_div_iff₀ h2, mul_comm]
      exact Nat.le_ceil _
    rw [sum_ite_mul_sub (fun j : ℕ ↦ x (min t ((j : ℝ≥0) / 2 ^ n))), min_eq_left h3]
    rcases le_total ⌈2 ^ n * t⌉₊ (⌊2 ^ n * r⌋₊ + 1) with h | h
    · have h4 : t ≤ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
        refine h3.trans ?_
        gcongr
      rw [min_eq_left h, min_eq_left h3, min_eq_left h4]
    · rw [min_eq_right h]

end Dyadic

/-! ### Orthogonal increments -/

section Increments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The second moment of a sum of two orthogonal variables. -/
private lemma integral_add_sq_of_orthogonal {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (h : ∫ ω, X ω * Y ω ∂P = 0) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P := by
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have h1 : (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ (X ω ^ 2 + Y ω ^ 2) + 2 * (X ω * Y ω) := by
    funext ω
    ring
  have h2 : ∫ ω, (X ω ^ 2 + Y ω ^ 2) + 2 * (X ω * Y ω) ∂P =
      ∫ ω, (X ω ^ 2 + Y ω ^ 2) ∂P + ∫ ω, 2 * (X ω * Y ω) ∂P :=
    integral_add (hX.integrable_sq.add hY.integrable_sq) (hXY.const_mul 2)
  rw [h1, h2, integral_add hX.integrable_sq hY.integrable_sq, integral_const_mul, h, mul_zero, add_zero]

/-- Fatou's lemma for second moments. -/
private lemma memLp_and_integral_sq_le_of_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hB : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ B) (hg : AEStronglyMeasurable g P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) : MemLp g 2 P ∧ ∫ ω, g ω ^ 2 ∂P ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg fun ω ↦ sq_nonneg _).trans (hB 0)
  have h1 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (f n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hf n).integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hf n).integrable_sq (.of_forall fun ω ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hB n)
  have h2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    ⟨hg.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ sq_nonneg _)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hg).2 h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω ↦ sq_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 h1

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

/-- An increment of an `L²`-martingale is orthogonal to the square integrable variables of the past.
-/
theorem integral_mul_increment_eq_zero (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → ℝ} (hX : StronglyMeasurable[𝓕 s] X) (hX2 : MemLp X 2 P) :
    ∫ ω, X ω * (M t ω - M s ω) ∂P = 0 := by
  have hD : MemLp (M t - M s) 2 P := (hL2 t).sub (hL2 s)
  have hint : Integrable (X * (M t - M s)) P := hX2.integrable_mul hD
  have h0 : P[X * (M t - M s) | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hX hint ((hM.integrable t).sub (hM.integrable s)),
      condExp_sub (hM.integrable t) (hM.integrable s) (𝓕 s), hM.condExp_ae_eq hst] with ω h1 h2 h3
    rw [h1, Pi.mul_apply, h2, Pi.sub_apply, h3,
      condExp_of_stronglyMeasurable (𝓕.le s) (hM.stronglyAdapted s) (hM.integrable s), sub_self, mul_zero, Pi.zero_apply]
  calc ∫ ω, X ω * (M t ω - M s ω) ∂P = ∫ ω, (X * (M t - M s)) ω ∂P := rfl
    _ = ∫ ω, (P[X * (M t - M s) | 𝓕 s]) ω ∂P := (integral_condExp (𝓕.le s)).symm
    _ = 0 := by rw [integral_congr_ae h0]; simp

/-- For an `L²`-martingale, `E M_t² = E M_s² + E (M_t - M_s)²`. -/
theorem integral_sq_eq_add_integral_sub_sq (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P) {s t : ℝ≥0}
    (hst : s ≤ t) : ∫ ω, M t ω ^ 2 ∂P = ∫ ω, M s ω ^ 2 ∂P + ∫ ω, (M t ω - M s ω) ^ 2 ∂P := by
  rw [← integral_add_sq_of_orthogonal (Y := fun ω ↦ M t ω - M s ω) (hL2 s) ((hL2 t).sub (hL2 s))
    (integral_mul_increment_eq_zero hM hL2 hst (hM.stronglyAdapted s) (hL2 s))]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  beta_reduce
  ring

/-- Bounded coefficients of the past against the increments of an `L²`-martingale on a finite grid.
-/
private lemma integral_sq_sum_grid_le (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P) {u : ℕ → ℝ≥0}
    (hu : Monotone u) {v : ℕ → Ω → ℝ} {c : ℝ} {K : ℕ} (hv : ∀ j < K, StronglyMeasurable[𝓕 (u j)] (v j))
    (hvc : ∀ j, ∀ᵐ ω ∂P, |v j ω| ≤ c) (n : ℕ) (hn : n ≤ K) :
    StronglyMeasurable[𝓕 (u n)] (fun ω ↦ ∑ j ∈ Finset.range n, v j ω * (M (u (j + 1)) ω - M (u j) ω)) ∧
      MemLp (fun ω ↦ ∑ j ∈ Finset.range n, v j ω * (M (u (j + 1)) ω - M (u j) ω)) 2 P ∧
        ∫ ω, (∑ j ∈ Finset.range n, v j ω * (M (u (j + 1)) ω - M (u j) ω)) ^ 2 ∂P ≤
          c ^ 2 * ∫ ω, (M (u n) ω - M (u 0) ω) ^ 2 ∂P := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    exact ⟨stronglyMeasurable_const, memLp_const 0, by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hn)
    have hvn := hv n hn
    have hun : u n ≤ u (n + 1) := hu n.le_succ
    set S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, v j ω * (M (u (j + 1)) ω - M (u j) ω) with hS
    let D : Ω → ℝ := fun ω ↦ M (u (n + 1)) ω - M (u n) ω
    have hD : MemLp D 2 P := (hL2 _).sub (hL2 _)
    have hvm : AEStronglyMeasurable (v n) P := (hvn.mono (𝓕.le _)).aestronglyMeasurable
    have hvD : MemLp (fun ω ↦ v n ω * D ω) 2 P := by
      refine hD.of_le_mul (c := c) (hvm.mul hD.aestronglyMeasurable) ?_
      filter_upwards [hvc n] with ω hω
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    have hSv : MemLp (fun ω ↦ S ω * v n ω) 2 P := by
      refine h2.of_le_mul (c := c) (h2.aestronglyMeasurable.mul hvm) ?_
      filter_upwards [hvc n] with ω hω
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    have hsucc : (fun ω ↦ ∑ j ∈ Finset.range (n + 1), v j ω * (M (u (j + 1)) ω - M (u j) ω)) =
        fun ω ↦ S ω + v n ω * D ω := by
      funext ω
      rw [Finset.sum_range_succ]
    have hsucc' (ω : Ω) : ∑ j ∈ Finset.range (n + 1), v j ω * (M (u (j + 1)) ω - M (u j) ω) = S ω + v n ω * D ω :=
      congrFun hsucc ω
    refine ⟨?_, ?_, ?_⟩
    · rw [hsucc]
      exact (h1.mono (𝓕.mono hun)).add ((hvn.mono (𝓕.mono hun)).mul
        ((hM.stronglyAdapted _).sub ((hM.stronglyAdapted _).mono (𝓕.mono hun))))
    · rw [hsucc]
      exact h2.add hvD
    · simp only [hsucc']
      have h4 : ∫ ω, S ω * (v n ω * D ω) ∂P = 0 := by
        simp only [← mul_assoc]
        exact integral_mul_increment_eq_zero hM hL2 hun (h1.mul hvn) hSv
      have h5 : ∫ ω, (v n ω * D ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, D ω ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_mono_ae hvD.integrable_sq (hD.integrable_sq.const_mul _) ?_
        filter_upwards [hvc n] with ω hω
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2) (sq_nonneg _)
      have h6 : ∫ ω, (M (u (n + 1)) ω - M (u 0) ω) ^ 2 ∂P =
          ∫ ω, (M (u n) ω - M (u 0) ω) ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by
        have hX : MemLp (fun ω ↦ M (u n) ω - M (u 0) ω) 2 P := (hL2 _).sub (hL2 _)
        rw [← integral_add_sq_of_orthogonal hX hD (integral_mul_increment_eq_zero hM hL2 hun
          ((hM.stronglyAdapted _).sub ((hM.stronglyAdapted _).mono (𝓕.mono (hu (Nat.zero_le n))))) hX)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [D]
        ring
      rw [integral_add_sq_of_orthogonal h2 hvD h4, h6, mul_add]
      exact add_le_add h3 h5

end Increments

/-! ### Elementary integrals in sum form -/

section SumForm

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For `ξ` measurable for the σ-field at `τ`, the variable `ξ 1 {τ < t}` is measurable for `𝓕 t`.
-/
theorem measurable_indicator_lt_of_ambientSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) (t : ℝ≥0) :
    Measurable[𝓕 t] ({ω | τ ω < (t : WithTop ℝ≥0)}.indicator ξ) := by
  have h : {ω | τ ω < (t : WithTop ℝ≥0)}.indicator ξ =
      {ω | τ ω < (t : WithTop ℝ≥0)}.indicator ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator ξ) := by
    rw [Set.indicator_indicator, Set.inter_eq_left.2]
    exact fun ω (hω : τ ω < t) ↦ show τ ω ≤ t from hω.le
  rw [h]
  exact (measurable_indicator_le_of_ambientSpace hτ hξ t).indicator (hτ.measurableSet_lt t)

/-- Variant of [kallenberg2021], Lemma 18.3, in sum form: Let `M` be an `L²`-martingale with almost
surely continuous paths, `τ k` finitely many optional times, in any order, and `ξ k` almost surely
bounded and measurable for the σ-field at `τ k`. If almost surely `|∑_k ξ_k 1 {τ_k < s}| ≤ c` for
every `s`, then `N = ∑_k ξ_k (M - M^{τ_k})` is an `L²`-martingale, and
`E N_t² ≤ c² E (M_t - M_0)² ≤ c² E M_t²`. -/
theorem martingale_sum_mul_sub_and_sq_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P) {ι : Type*} [Fintype ι]
    {τ : ι → Ω → WithTop ℝ≥0} (hτ : ∀ k, IsStoppingTime 𝓕 (τ k)) {ξ : ι → Ω → ℝ}
    (hξ : ∀ k, Measurable[(hτ k).ambientSpace] (ξ k)) (hb : ∀ k, ∃ C : ℝ, ∀ᵐ ω ∂P, |ξ k ω| ≤ C) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |∑ k, {ω | τ k ω < s}.indicator (ξ k) ω| ≤ c) :
    Martingale (fun t ω ↦ ∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω)) 𝓕 P ∧
      ∀ t, MemLp (fun ω ↦ ∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω)) 2 P ∧
        ∫ ω, (∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω)) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ∧
          c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, M t ω ^ 2 ∂P := by
  classical
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω := hcont.mono fun ω hω a ↦ hω.continuousWithinAt
  have hmart : Martingale (fun t ω ↦ ∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω)) 𝓕 P := by
    have h (s : Finset ι) : Martingale (fun t ω ↦ ∑ k ∈ s, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω)) 𝓕 P := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact martingale_zero _ _ _
      | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        obtain ⟨C, hC⟩ := hb k
        exact (martingale_mul_sub_stoppedProcess_of_rc h𝓕 hM hrc (hτ k) (hξ k) hC).add ih
    exact h Finset.univ
  refine ⟨hmart, fun t ↦ ?_⟩
  -- the sums for the dyadic times
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k, ξ k ω * (M t ω - M (min (t : WithTop ℝ≥0) (dyadicAbove n (τ k ω))).untopA ω)
  let u : ℕ → ℕ → ℝ≥0 := fun n j ↦ min t ((j : ℝ≥0) / 2 ^ n)
  let v : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ ∑ k, {ω | τ k ω < (((j : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)}.indicator (ξ k) ω
  have hS (n : ℕ) : S n = fun ω ↦ ∑ j ∈ Finset.range ⌈2 ^ n * t⌉₊, v n j ω * (M (u n (j + 1)) ω - M (u n j) ω) := by
    funext ω
    simp only [S, v, u, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_ite_lt_mul_sub_grid (fun s ↦ M s ω) n t (τ k ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hbound (n : ℕ) : MemLp (S n) 2 P ∧ ∫ ω, S n ω ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P := by
    have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
    have hu : Monotone (u n) := by
      intro i j hij
      refine min_le_min le_rfl ?_
      gcongr
    have hv (j : ℕ) (hj : j < ⌈2 ^ n * t⌉₊) : StronglyMeasurable[𝓕 (u n j)] (v n j) := by
      have h3 : (j : ℝ≥0) / 2 ^ n ≤ t := by
        rw [div_le_iff₀ h2, mul_comm]
        exact (Nat.lt_ceil.1 hj).le
      have h4 : u n j = (j : ℝ≥0) / 2 ^ n := min_eq_right h3
      rw [h4]
      exact (Finset.measurable_sum _ fun k _ ↦ measurable_indicator_lt_of_ambientSpace (hτ k) (hξ k) _).stronglyMeasurable
    have hvc (j : ℕ) : ∀ᵐ ω ∂P, |v n j ω| ≤ c := hc.mono fun ω hω ↦ hω _
    obtain ⟨-, h3, h4⟩ := integral_sq_sum_grid_le hM hL2 hu hv hvc _ le_rfl
    have h5 : u n ⌈2 ^ n * t⌉₊ = t := by
      refine min_eq_left ?_
      rw [le_div_iff₀ h2, mul_comm]
      exact Nat.le_ceil _
    have h6 : u n 0 = 0 := by simp [u]
    rw [h5, h6] at h4
    rw [hS n]
    exact ⟨h3, h4⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop
      (𝓝 (∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω))) := by
    filter_upwards [hcont] with ω hω
    refine tendsto_finsetSum _ fun k _ ↦ Tendsto.const_mul _ (Tendsto.const_sub _ ?_)
    exact (hω.tendsto _).comp (tendsto_min_dyadicAbove t (τ k ω))
  obtain ⟨h1, h2⟩ := memLp_and_integral_sq_le_of_tendsto (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)
    (hmart.integrable t).aestronglyMeasurable hlim
  refine ⟨h1, h2, mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)⟩
  rw [integral_sq_eq_add_integral_sub_sq hM hL2 (zero_le (a := t))]
  exact le_add_of_nonneg_left (integral_nonneg fun ω ↦ sq_nonneg _)

end SumForm

/-! ### Step processes -/

section Steps

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Where `|V| ≤ c` at all times, the coefficient of each nonempty step is at most `c` in absolute
value. -/
theorem abs_coeff_le_of_time_lt (V : StepProcess 𝓕) {c : ℝ} {ω : Ω} (h : ∀ t, |V.toProcess t ω| ≤ c)
    {k : Fin V.length} (hk : V.time k.castSucc ω < V.time k.succ ω) : |V.coeff k ω| ≤ c := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ≥0, V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω := by
    cases hs : V.time k.succ ω with
    | coe b => exact ⟨b, hs ▸ hk, le_rfl⟩
    | top =>
      rw [hs] at hk
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hk.ne
      exact ⟨a + 1, by rw [← ha]; exact WithTop.coe_lt_coe.2 (lt_add_one a), le_top⟩
  have h1 : V.toProcess t ω = V.coeff k ω := by
    rw [StepProcess.toProcess, Finset.sum_eq_single k]
    · exact Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from ⟨ht1, ht2⟩) _
    · intro j _ hjk
      refine Set.indicator_of_notMem (fun hj ↦ ?_) _
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · have h2 : V.time j.succ ω ≤ V.time k.castSucc ω := V.mono ω (Fin.succ_le_castSucc_iff.2 hlt)
        exact absurd (hj.2.trans h2) (not_le.2 ht1)
      · have h2 : V.time k.succ ω ≤ V.time j.castSucc ω := V.mono ω (Fin.succ_le_castSucc_iff.2 hlt)
        exact absurd (ht2.trans h2) (not_le.2 hj.1)
    · exact fun hk' ↦ absurd (Finset.mem_univ k) hk'
  rw [← h1]
  exact h t

/-- The step process with the coefficients of `V` truncated at `c`. -/
private noncomputable def truncStep (V : StepProcess 𝓕) (c : ℝ) : StepProcess 𝓕 where
  length := V.length
  time := V.time
  coeff k ω := max (-c) (min c (V.coeff k ω))
  isStoppingTime := V.isStoppingTime
  mono := V.mono
  measurable_coeff k := measurable_const.max (measurable_const.min (V.measurable_coeff k))

private lemma truncStep_eq (V : StepProcess 𝓕) {c : ℝ} {ω : Ω} (h : ∀ t, |V.toProcess t ω| ≤ c) (k : Fin V.length) :
    V.time k.castSucc ω = V.time k.succ ω ∨ max (-c) (min c (V.coeff k ω)) = V.coeff k ω := by
  rcases (V.mono ω (Fin.castSucc_le_succ k)).eq_or_lt with h1 | h1
  · exact Or.inl h1
  · have h2 := abs_le.1 (abs_coeff_le_of_time_lt V h h1)
    refine Or.inr ?_
    rw [min_eq_right h2.2, max_eq_right h2.1]

variable {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Variant of [kallenberg2021], Lemma 18.3, for finitely many steps and a general bound: If `M` is
a continuous `L²`-martingale and `V` a step process with `|V| ≤ c`, then `V · M` is an
`L²`-martingale and `E (V · M)_t² ≤ c² E (M_t - M_0)² ≤ c² E M_t²`. -/
theorem martingale_stepProcess_integral_of_abs_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P) (V : StepProcess 𝓕) {c : ℝ}
    (hV : ∀ᵐ ω ∂P, ∀ t, |V.toProcess t ω| ≤ c) :
    Martingale (V.integral M) 𝓕 P ∧ ∀ t, MemLp (V.integral M t) 2 P ∧
      ∫ ω, V.integral M t ω ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ∧
        c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, M t ω ^ 2 ∂P := by
  obtain ⟨ω₀, hω₀⟩ := hV.exists
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hω₀ 0)
  let W := truncStep V c
  let τ : Fin V.length ⊕ Fin V.length → Ω → WithTop ℝ≥0 := Sum.elim (fun k ↦ V.time k.castSucc) fun k ↦ V.time k.succ
  let ξ : Fin V.length ⊕ Fin V.length → Ω → ℝ := Sum.elim (fun k ↦ W.coeff k) fun k ω ↦ -W.coeff k ω
  have hτ (k) : IsStoppingTime 𝓕 (τ k) := by
    rcases k with k | k
    · exact V.isStoppingTime k.castSucc
    · exact V.isStoppingTime k.succ
  have hξ (k) : Measurable[(hτ k).ambientSpace] (ξ k) := by
    rcases k with k | k
    · exact W.measurable_coeff k
    · exact ((W.measurable_coeff k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono (V.isStoppingTime k.castSucc) (V.isStoppingTime k.succ)
        fun ω ↦ V.mono ω (Fin.castSucc_le_succ k)) le_rfl).neg
  have hWc (k : Fin V.length) (ω : Ω) : |W.coeff k ω| ≤ c :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hb (k) : ∃ C : ℝ, ∀ᵐ ω ∂P, |ξ k ω| ≤ C := by
    refine ⟨c, .of_forall fun ω ↦ ?_⟩
    rcases k with k | k
    · exact hWc k ω
    · exact (abs_neg _).trans_le (hWc k ω)
  have hsum (s : ℝ≥0) (ω : Ω) : ∑ k, {ω | τ k ω < s}.indicator (ξ k) ω = W.toProcess s ω := by
    classical
    rw [toProcess_eq_sum_sub, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, τ, ξ, Sum.elim_inl, Sum.elim_inr]
    change _ = W.coeff k ω * ((if V.time k.castSucc ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) -
      (if V.time k.succ ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0))
    split_ifs <;> ring
  have hint (t : ℝ≥0) (ω : Ω) : ∑ k, ξ k ω * (M t ω - stoppedProcess M (τ k) t ω) = W.integral M t ω := by
    rw [integral_eq_sum_sub, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [τ, ξ, Sum.elim_inl, Sum.elim_inr]
    change _ = W.coeff k ω * ((M t ω - stoppedProcess M (V.time k.castSucc) t ω) -
      (M t ω - stoppedProcess M (V.time k.succ) t ω))
    ring
  have hWV : ∀ᵐ ω ∂P, ∀ s, W.toProcess s ω = V.toProcess s ω := by
    filter_upwards [hV] with ω hω s
    rw [toProcess_eq_sum_sub, toProcess_eq_sum_sub]
    change ∑ k : Fin V.length, max (-c) (min c (V.coeff k ω)) *
      ((if V.time k.castSucc ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) -
        (if V.time k.succ ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0)) = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases truncStep_eq V hω k with h | h
    · rw [h, sub_self, mul_zero, mul_zero]
    · rw [h]
  have hWVi : ∀ᵐ ω ∂P, ∀ t, W.integral M t ω = V.integral M t ω := by
    filter_upwards [hWV] with ω hω t using stepProcess_integral_congr W V M hω t
  have hbd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |∑ k, {ω | τ k ω < s}.indicator (ξ k) ω| ≤ c := by
    filter_upwards [hV, hWV] with ω h1 h2 s
    rw [hsum, h2]
    exact h1 s
  obtain ⟨h1, h2⟩ := martingale_sum_mul_sub_and_sq_le h𝓕 hM hcont hL2 hτ hξ hb hbd
  simp only [hint] at h1 h2
  have hae (t : ℝ≥0) : (fun ω ↦ W.integral M t ω) =ᵐ[P] V.integral M t := hWVi.mono fun ω hω ↦ hω t
  refine ⟨Martingale.congr_ae h𝓕 h1 hae, fun t ↦ ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 t
  refine ⟨h3.ae_eq (hae t), ?_, h5⟩
  have h6 : ∫ ω, W.integral M t ω ^ 2 ∂P = ∫ ω, V.integral M t ω ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae t] with ω hω
    rw [hω]
  rwa [← h6]

/-- [kallenberg2021], Lemma 18.3, for finitely many steps: if `M` is a continuous `L²`-martingale
and `V` a step process with `|V| ≤ 1`, then `V · M` is an `L²`-martingale and
`E (V · M)_t² ≤ E M_t²`. The book also assumes `M 0 = 0`, which is not needed. -/
theorem martingale_stepProcess_integral (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P) (V : StepProcess 𝓕)
    (hV : ∀ᵐ ω ∂P, ∀ t, |V.toProcess t ω| ≤ 1) :
    Martingale (V.integral M) 𝓕 P ∧ ∀ t, MemLp (V.integral M t) 2 P ∧
      ∫ ω, V.integral M t ω ^ 2 ∂P ≤ ∫ ω, M t ω ^ 2 ∂P := by
  obtain ⟨h1, h2⟩ := martingale_stepProcess_integral_of_abs_le h𝓕 hM hcont hL2 V hV
  refine ⟨h1, fun t ↦ ⟨(h2 t).1, ?_⟩⟩
  simpa using (h2 t).2.1.trans (h2 t).2.2

end Steps

end Kallenberg.Internal.StochasticCalculus
