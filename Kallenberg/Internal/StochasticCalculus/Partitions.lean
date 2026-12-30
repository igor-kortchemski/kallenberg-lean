/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Partitions and convergence in measure

Shared deterministic partitions and elementary algebra for real-valued convergence in measure. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- Adjacent monotonicity on a finite partition gives monotonicity between all its indices. -/
theorem monotone_partition {κ : ℕ} {s : ℕ → ℝ≥0}
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ κ → s a ≤ s b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ b hab ih =>
      intro hb
      exact (ih (Nat.le_of_succ_le hb)).trans (hmono b (Nat.lt_of_succ_le hb))

/-- Every point of a finite partition is bounded by its terminal point. -/
theorem partition_le_top {κ : ℕ} {s : ℕ → ℝ≥0} {t : ℝ≥0}
    (hst : s κ = t) (hmono : ∀ k < κ, s k ≤ s (k + 1)) {k : ℕ} (hk : k ≤ κ) :
    s k ≤ t := by
  rw [← hst]
  exact monotone_partition hmono hk le_rfl

/-- The left endpoint `k * t / 2^n` of the `n`-th dyadic partition of `[0, t]`. -/
noncomputable def dyadicPartition (t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * t / ((2 : ℝ≥0) ^ n)

/-- Every dyadic partition starts at `0`. -/
theorem dyadicPartition_zero (t : ℝ≥0) (n : ℕ) : dyadicPartition t n 0 = 0 := by
  simp [dyadicPartition]

/-- The `2^n`-th point of the `n`-th dyadic partition of `[0, t]` is `t`. -/
theorem dyadicPartition_top (t : ℝ≥0) (n : ℕ) : dyadicPartition t n (2 ^ n) = t := by
  simp only [dyadicPartition, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ t (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))]

/-- The points of a dyadic partition increase with their index. -/
theorem dyadicPartition_mono (t : ℝ≥0) (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    dyadicPartition t n k ≤ dyadicPartition t n l := by
  unfold dyadicPartition
  gcongr

/-- Every point up to index `2^n` of the dyadic partition of `[0, t]` is at most `t`. -/
theorem dyadicPartition_le_top (t : ℝ≥0) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicPartition t n k ≤ t :=
  (dyadicPartition_mono t n hk).trans (dyadicPartition_top t n).le

/-- Every interval of the `n`-th dyadic partition of `[0, t]` has length `t / 2^n`. -/
theorem dyadicPartition_sub_succ (t : ℝ≥0) (n k : ℕ) :
    dyadicPartition t n (k + 1) - dyadicPartition t n k = t / ((2 : ℝ≥0) ^ n) := by
  simp only [dyadicPartition, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
  exact add_tsub_cancel_left _ _

/-- The width `t / 2^n` of an interval in the `n`-th dyadic partition tends to zero. -/
theorem tendsto_dyadicPartition_width (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ t / ((2 : ℝ≥0) ^ n)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹)
      (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  have hmul := (tendsto_const_nhds (x := t)).mul hpow
  simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using hmul

/-- The largest increment between consecutive points of the `n`-th dyadic partition of `[0, t]`
tends to zero. -/
theorem tendsto_dyadicPartition_mesh (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (Finset.range (2 ^ n)).sup fun k ↦
      dyadicPartition t n (k + 1) - dyadicPartition t n k) atTop (𝓝 0) := by
  have hval : ∀ n : ℕ, (Finset.range (2 ^ n)).sup (fun k ↦
      dyadicPartition t n (k + 1) - dyadicPartition t n k) = t / ((2 : ℝ≥0) ^ n) := by
    intro n
    simp only [dyadicPartition_sub_succ]
    have hmem : 0 ∈ Finset.range (2 ^ n) :=
      Finset.mem_range.mpr (pow_pos (by norm_num : 0 < 2) n)
    refine le_antisymm (Finset.sup_le fun k _ ↦ le_rfl) ?_
    exact Finset.le_sup (f := fun _ : ℕ ↦ t / ((2 : ℝ≥0) ^ n)) hmem
  simp_rw [hval]
  exact tendsto_dyadicPartition_width t

section ConvergenceInMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Convergence to zero of real-valued sequences in measure is preserved under addition. -/
theorem tendstoInMeasure_zero_add_real {Z Z' : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0))
    (hZ' : TendstoInMeasure P Z' atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n ω + Z' n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hZ hZ' ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun n ↦
      P {ω | ε / 2 ≤ ‖Z n ω - 0‖} + P {ω | ε / 2 ≤ ‖Z' n ω - 0‖}) atTop (𝓝 0) := by
    simpa using (hZ (ε / 2) hε2).add (hZ' (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hlim (fun _ ↦ zero_le) (fun n ↦ ?_)
  calc P {ω | ε ≤ ‖(Z n ω + Z' n ω) - 0‖}
      ≤ P ({ω | ε / 2 ≤ ‖Z n ω - 0‖} ∪ {ω | ε / 2 ≤ ‖Z' n ω - 0‖}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra hnot
        have h1 : ‖Z n ω - 0‖ < ε / 2 := not_le.mp fun h ↦ hnot (Or.inl h)
        have h2 : ‖Z' n ω - 0‖ < ε / 2 := not_le.mp fun h ↦ hnot (Or.inr h)
        have htri : ‖(Z n ω + Z' n ω) - 0‖ ≤ ‖Z n ω - 0‖ + ‖Z' n ω - 0‖ := by
          simpa using norm_add_le (Z n ω) (Z' n ω)
        have hlt : ‖(Z n ω + Z' n ω) - 0‖ < ε / 2 + ε / 2 :=
          lt_of_le_of_lt htri (add_lt_add h1 h2)
        rw [add_halves] at hlt
        exact (not_lt_of_ge hω) hlt
    _ ≤ P {ω | ε / 2 ≤ ‖Z n ω - 0‖} + P {ω | ε / 2 ≤ ‖Z' n ω - 0‖} := measure_union_le _ _

/-- Convergence to zero of real-valued sequences in measure is preserved under negation. -/
theorem tendstoInMeasure_zero_neg_real {Z : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ -Z n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hZ ⊢
  intro ε hε
  simpa only [sub_zero, norm_neg] using hZ ε hε

/-- Convergence to zero of real-valued sequences in measure is preserved under subtraction. -/
theorem tendstoInMeasure_zero_sub_real {Z Z' : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0))
    (hZ' : TendstoInMeasure P Z' atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n ω - Z' n ω) atTop (fun _ ↦ 0) := by
  simpa only [sub_eq_add_neg] using
    tendstoInMeasure_zero_add_real hZ (tendstoInMeasure_zero_neg_real hZ')

/-- Convergence to zero in measure is preserved under constant real scalar multiplication. -/
theorem tendstoInMeasure_zero_const_mul_real (c : ℝ) {Z : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ c * Z n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hZ ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hzero : ∀ n : ℕ, P {ω : Ω | ε ≤ ‖(0 : ℝ) * Z n ω - 0‖} = 0 := by
      intro n
      have hempty : {ω : Ω | ε ≤ ‖(0 : ℝ) * Z n ω - 0‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, zero_mul, sub_zero,
          norm_zero]
        exact not_le_of_gt hε
      rw [hempty, measure_empty]
    have hfun : (fun n : ℕ => P {ω : Ω | ε ≤ ‖(0 : ℝ) * Z n ω - 0‖}) = fun _ => 0 := funext hzero
    rw [hfun]
    exact tendsto_const_nhds
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hη : 0 < ε / |c| := div_pos hε hcpos
    have hlim := hZ (ε / |c|) hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : ε ≤ |c| * ‖Z n ω - 0‖ := by
      calc ε ≤ ‖c * Z n ω - 0‖ := hω
        _ = |c| * ‖Z n ω - 0‖ := by rw [sub_zero, norm_mul, Real.norm_eq_abs, sub_zero]
    by_contra hnot
    have hlt : ‖Z n ω - 0‖ < ε / |c| := not_le.mp hnot
    have hmul : |c| * ‖Z n ω - 0‖ < ε := by
      calc |c| * ‖Z n ω - 0‖ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hlt hcpos
        _ = ε := mul_div_cancel₀ ε hcpos.ne'
    exact (not_lt_of_ge hω') hmul

/-- Convergence in measure of the differences to zero gives convergence to the target. -/
theorem tendstoInMeasure_of_sub_zero {Z : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure P (fun n ω ↦ Z n ω - g ω) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P Z atTop g := by
  intro ε hε
  have h' := h ε hε
  simpa only [sub_zero, edist_eq_enorm_sub] using h'

end ConvergenceInMeasure

end Kallenberg.Internal.StochasticCalculus
