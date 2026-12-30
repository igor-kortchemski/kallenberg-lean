/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonLaw

/-! Laplace-functional and second-moment identities for Poisson processes, including the
simple-function computation of the second moment. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

private lemma summable_poissonWeight (r : ℝ≥0) : Summable (poissonWeight r) :=
  (hasSum_poissonWeight r).summable

private lemma tsum_poissonWeight (r : ℝ≥0) : ∑' n : ℕ, poissonWeight r n = 1 :=
  (hasSum_poissonWeight r).tsum_eq

private lemma summable_poissonWeight_mul_id (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * (n : ℝ)) := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * (n : ℝ)
  have hshift : ∀ n, f (n + 1) = poissonWeight r n * (r : ℝ) := by
    intro n
    dsimp [f]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact poissonWeight_succ_mul r n
  have hsum_shift : Summable (fun n => f (n + 1)) := by
    have := (summable_poissonWeight r).mul_right (r : ℝ)
    simpa [hshift] using this
  exact (summable_nat_add_iff 1).mp hsum_shift

private lemma tsum_poissonWeight_mul_id (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * (n : ℝ) = r := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * (n : ℝ)
  have hshift : ∀ n, f (n + 1) = poissonWeight r n * (r : ℝ) := by
    intro n
    dsimp [f]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact poissonWeight_succ_mul r n
  have hsum_shift : Summable (fun n => f (n + 1)) := by
    have := (summable_poissonWeight r).mul_right (r : ℝ)
    simpa [hshift] using this
  have hsum_f : Summable f := (summable_nat_add_iff 1).mp hsum_shift
  have h := hsum_f.sum_add_tsum_nat_add 1
  have hf0 : f 0 = 0 := by simp [f]
  have htsum_shift : ∑' n, f (n + 1) = (r : ℝ) := by
    calc ∑' n, f (n + 1) = ∑' n, poissonWeight r n * (r : ℝ) := by simp_rw [hshift]
      _ = (∑' n, poissonWeight r n) * (r : ℝ) := tsum_mul_right
      _ = 1 * (r : ℝ) := by rw [tsum_poissonWeight]
      _ = (r : ℝ) := one_mul _
  simpa [Finset.sum_range_one, hf0, htsum_shift] using h.symm

private lemma poissonWeight_mul_pred_shift (r : ℝ≥0) (n : ℕ) :
    poissonWeight r (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 2 - 1)) =
      poissonWeight r n * (r : ℝ) ^ 2 := by
  unfold poissonWeight
  have h1 : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
  rw [h1]
  have hfac2 : (((n + 2).factorial : ℕ) : ℝ) =
      ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  rw [hfac2]
  have hpow : (r : ℝ) ^ (n + 2) = (r : ℝ) ^ n * (r : ℝ) ^ 2 := by rw [pow_add]
  rw [hpow]
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_poissonWeight_mul_pred (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))) := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))
  have hshift : ∀ n, f (n + 2) = poissonWeight r n * (r : ℝ) ^ 2 := by
    intro n
    dsimp [f]
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact poissonWeight_mul_pred_shift r n
  have hsum_shift : Summable (fun n => f (n + 2)) := by
    have := (summable_poissonWeight r).mul_right ((r : ℝ) ^ 2)
    simpa [hshift] using this
  exact (summable_nat_add_iff 2).mp hsum_shift

private lemma tsum_poissonWeight_mul_pred (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) = (r : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))
  have hshift : ∀ n, f (n + 2) = poissonWeight r n * (r : ℝ) ^ 2 := by
    intro n
    dsimp [f]
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact poissonWeight_mul_pred_shift r n
  have hsum_shift : Summable (fun n => f (n + 2)) := by
    have := (summable_poissonWeight r).mul_right ((r : ℝ) ^ 2)
    simpa [hshift] using this
  have hsum_f : Summable f := (summable_nat_add_iff 2).mp hsum_shift
  have h := hsum_f.sum_add_tsum_nat_add 2
  have htsum_shift : ∑' n, f (n + 2) = (r : ℝ) ^ 2 := by
    calc ∑' n, f (n + 2) = ∑' n, poissonWeight r n * (r : ℝ) ^ 2 := by simp_rw [hshift]
      _ = (∑' n, poissonWeight r n) * (r : ℝ) ^ 2 := tsum_mul_right
      _ = 1 * (r : ℝ) ^ 2 := by rw [tsum_poissonWeight]
      _ = (r : ℝ) ^ 2 := one_mul _
  have hrange : ∑ i ∈ Finset.range 2, f i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  rw [hrange, zero_add, htsum_shift] at h
  exact h.symm

private lemma summable_poissonWeight_mul_sq (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * ((n : ℝ) ^ 2)) := by
  have hsplit : (fun n : ℕ => poissonWeight r n * ((n : ℝ) ^ 2)) =
      fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ) := by
    funext n
    have : (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by ring
    rw [this, mul_add]
  rw [hsplit]
  exact (summable_poissonWeight_mul_pred r).add (summable_poissonWeight_mul_id r)

private lemma tsum_poissonWeight_mul_sq (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * ((n : ℝ) ^ 2) = r + (r : ℝ) ^ 2 := by
  have hsplit : ∀ n : ℕ, poissonWeight r n * ((n : ℝ) ^ 2) =
      poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ) := by
    intro n
    have : (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by ring
    rw [this, mul_add]
  calc ∑' n, poissonWeight r n * ((n : ℝ) ^ 2)
        = ∑' n, (poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ)) := by
          simp_rw [hsplit]
    _ = (∑' n, poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))) + ∑' n, poissonWeight r n * (n : ℝ) :=
          (summable_poissonWeight_mul_pred r).tsum_add (summable_poissonWeight_mul_id r)
    _ = (r : ℝ) ^ 2 + r := by rw [tsum_poissonWeight_mul_pred, tsum_poissonWeight_mul_id]
    _ = r + (r : ℝ) ^ 2 := add_comm _ _

private lemma lintegral_poisson_sq (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ^ 2 ∂poissonMeasure r = (r : ℝ≥0∞) + (r : ℝ≥0∞) ^ 2 := by
  rw [lintegral_poissonMeasure]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (poissonWeight r n) * (n : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (poissonWeight r n * ((n : ℝ) ^ 2)) := by
    intro n
    have hn : (n : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_pow (Nat.cast_nonneg n) 2).symm
    rw [hn, ← ENNReal.ofReal_mul (poissonWeight_nonneg r n)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (poissonWeight_nonneg r n) (sq_nonneg _))
    (summable_poissonWeight_mul_sq r)]
  rw [tsum_poissonWeight_mul_sq]
  have hr2 : ENNReal.ofReal ((r : ℝ) ^ 2) = (r : ℝ≥0∞) ^ 2 := by
    rw [show (r : ℝ) ^ 2 = ((r ^ 2 : ℝ≥0) : ℝ) by norm_cast, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  rw [ENNReal.ofReal_add (NNReal.coe_nonneg r) (sq_nonneg _), ENNReal.ofReal_coe_nnreal, hr2]

private lemma hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / ((n.factorial : ℕ) : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma summable_poissonWeight_mul_expNeg (r c : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * Real.exp (-(c : ℝ) * (n : ℝ))) := by
  have hbase := (hasSum_pow_div_factorial_exp ((r : ℝ) * Real.exp (-(c : ℝ)))).summable
  have hmul : Summable (fun n : ℕ => Real.exp (-(r : ℝ)) *
      (((r : ℝ) * Real.exp (-(c : ℝ))) ^ n / ((n.factorial : ℕ) : ℝ))) := hbase.mul_left _
  refine hmul.congr ?_
  intro n
  unfold poissonWeight
  rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (-(c : ℝ)) = -(c : ℝ) * (n : ℝ) by ring]
  ring

private lemma tsum_poissonWeight_mul_expNeg (r c : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * Real.exp (-(c : ℝ) * (n : ℝ)) =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-(c : ℝ)))) := by
  have hterm : ∀ n : ℕ, poissonWeight r n * Real.exp (-(c : ℝ) * (n : ℝ)) =
      Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp (-(c : ℝ))) ^ n / ((n.factorial : ℕ) : ℝ)) := by
    intro n
    unfold poissonWeight
    rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (-(c : ℝ)) = -(c : ℝ) * (n : ℝ) by ring]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  rw [(hasSum_pow_div_factorial_exp ((r : ℝ) * Real.exp (-(c : ℝ)))).tsum_eq]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma lintegral_expNeg_poisson (r c : ℝ≥0) :
    ∫⁻ n : ℕ, expNegENN ((c : ℝ≥0∞) * (n : ℝ≥0∞)) ∂poissonMeasure r =
      expNegENN ((r : ℝ≥0∞) * ENNReal.oneSubExpNeg (c : ℝ≥0∞)) := by
  rw [lintegral_poissonMeasure]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (poissonWeight r n) * expNegENN ((c : ℝ≥0∞) * (n : ℝ≥0∞)) =
      ENNReal.ofReal (poissonWeight r n * Real.exp (-(c : ℝ) * (n : ℝ))) := by
    intro n
    have hprod0 : (c : ℝ≥0∞) * (n : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := by
      rw [show (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) from (ENNReal.ofReal_coe_nnreal (p := c)).symm,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
    have hne : (c : ℝ≥0∞) * (n : ℝ≥0∞) ≠ ∞ := by rw [hprod0]; exact ENNReal.ofReal_ne_top
    rw [expNegENN_eq_ofReal_exp_of_ne_top hne]
    have hto : ((c : ℝ≥0∞) * (n : ℝ≥0∞)).toReal = (c : ℝ) * (n : ℝ) := by
      rw [hprod0, ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg c) (Nat.cast_nonneg n))]
    rw [hto, ← ENNReal.ofReal_mul (poissonWeight_nonneg r n),
      show -(c : ℝ) * (n : ℝ) = -((c : ℝ) * (n : ℝ)) by ring]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (poissonWeight_nonneg r n) (le_of_lt (Real.exp_pos _)))
    (summable_poissonWeight_mul_expNeg r c)]
  rw [tsum_poissonWeight_mul_expNeg]
  have hpsi : ENNReal.oneSubExpNeg (c : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
    change 1 - expNegENN (c : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-(c : ℝ)))
    rw [expNegENN_eq_ofReal_exp_of_ne_top ENNReal.coe_ne_top]
    have hto : ((c : ℝ≥0∞)).toReal = (c : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := c), ENNReal.toReal_ofReal (NNReal.coe_nonneg c)]
    rw [hto, ENNReal.ofReal_sub 1 (le_of_lt (Real.exp_pos _)), ENNReal.ofReal_one]
  have hprod : (r : ℝ≥0∞) * ENNReal.oneSubExpNeg (c : ℝ≥0∞) =
      ENNReal.ofReal ((r : ℝ) * (1 - Real.exp (-(c : ℝ)))) := by
    rw [hpsi, ← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
  have hne2 : (r : ℝ≥0∞) * ENNReal.oneSubExpNeg (c : ℝ≥0∞) ≠ ∞ := by
    rw [hprod]; exact ENNReal.ofReal_ne_top
  rw [expNegENN_eq_ofReal_exp_of_ne_top hne2]
  have hto2 : ((r : ℝ≥0∞) * ENNReal.oneSubExpNeg (c : ℝ≥0∞)).toReal =
      (r : ℝ) * (1 - Real.exp (-(c : ℝ))) := by
    rw [hprod, ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg r)
      (by have := Real.exp_le_one_iff.mpr (show -(c : ℝ) ≤ 0 by linarith [NNReal.coe_nonneg c]); linarith))]
  rw [hto2]
  congr 1
  congr 1
  ring

private lemma measurable_expNegENN : Measurable expNegENN :=
  expNegENN_antitone.measurable

private lemma lintegral_sq_apply_of_ne_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    (hξ : IsPoissonProcess ξ μ P) {B : Set S} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    ∫⁻ ω, (ξ ω B) ^ 2 ∂P = μ B + (μ B) ^ 2 := by
  let r : ℝ≥0 := (μ B).toNNReal
  have hr : (r : ℝ≥0∞) = μ B := ENNReal.coe_toNNReal hfin
  have h := hξ.hasLaw_apply B hB hfin
  have hm : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hf : Measurable (fun x : ℝ≥0∞ => x ^ 2) := by fun_prop
  calc ∫⁻ ω, (ξ ω B) ^ 2 ∂P
      = ∫⁻ x : ℝ≥0∞, x ^ 2 ∂((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) := by
        simpa using h.lintegral_comp (f := fun x : ℝ≥0∞ => x ^ 2) hf.aemeasurable
    _ = ∫⁻ n : ℕ, (n : ℝ≥0∞) ^ 2 ∂poissonMeasure r := lintegral_map hf hm
    _ = (r : ℝ≥0∞) + (r : ℝ≥0∞) ^ 2 := lintegral_poisson_sq r
    _ = μ B + (μ B) ^ 2 := by rw [hr]

private lemma SimpleFunc.lintegral_comp_eq_sum_erase_zero {α : Type*} [MeasurableSpace α]
    (φ : SimpleFunc α ℝ≥0∞) {g : ℝ≥0∞ → ℝ≥0∞} (hg : g 0 = 0) (ν : Measure α) :
    ∫⁻ s, g (φ s) ∂ν = ∑ y ∈ φ.range.erase 0, g y * ν (φ ⁻¹' {y}) := by
  change ∫⁻ s, (SimpleFunc.map g φ) s ∂ν = _
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral]
  rw [Finset.sum_erase φ.range (f := fun x => g x * ν (φ ⁻¹' {x})) (by rw [hg, zero_mul])]

private lemma lintegral_expNeg_apply_of_ne_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {B : Set S} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) {y : ℝ≥0∞} (hy : y ≠ ∞) :
    ∫⁻ ω, expNegENN (y * ξ ω B) ∂P =
      expNegENN ((μ B) * ENNReal.oneSubExpNeg y) := by
  let r : ℝ≥0 := (μ B).toNNReal
  let c : ℝ≥0 := y.toNNReal
  have hr : (r : ℝ≥0∞) = μ B := ENNReal.coe_toNNReal hfin
  have hc : (c : ℝ≥0∞) = y := ENNReal.coe_toNNReal hy
  have h := hξ.hasLaw_apply B hB hfin
  have hm : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hf : Measurable (fun x : ℝ≥0∞ => expNegENN (y * x)) :=
    measurable_expNegENN.comp (measurable_const.mul measurable_id)
  calc ∫⁻ ω, expNegENN (y * ξ ω B) ∂P
      = ∫⁻ x : ℝ≥0∞, expNegENN (y * x) ∂((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) := by
        simpa using h.lintegral_comp (f := fun x : ℝ≥0∞ => expNegENN (y * x)) hf.aemeasurable
    _ = ∫⁻ n : ℕ, expNegENN (y * (n : ℝ≥0∞)) ∂poissonMeasure r := lintegral_map hf hm
    _ = ∫⁻ n : ℕ, expNegENN ((c : ℝ≥0∞) * (n : ℝ≥0∞)) ∂poissonMeasure r := by rw [← hc]
    _ = expNegENN ((r : ℝ≥0∞) * ENNReal.oneSubExpNeg (c : ℝ≥0∞)) := lintegral_expNeg_poisson r c
    _ = expNegENN ((μ B) * ENNReal.oneSubExpNeg y) := by rw [hr, hc]

private lemma lintegral_expNeg_simple {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    (φ : SimpleFunc S ℝ≥0∞) (hφtop : ∀ y ∈ φ.range, y ≠ ∞)
    (hφfin : ∀ y ∈ φ.range, y ≠ 0 → μ (φ ⁻¹' {y}) < ∞) :
    ∫⁻ ω, expNegENN (∫⁻ s, φ s ∂ξ ω) ∂P =
      expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (φ s) ∂μ) := by
  set R := φ.range.erase 0
  let e : Fin R.card ≃ R := (Finset.equivFin R).symm
  let val : Fin R.card → ℝ≥0∞ := fun i => (e i : ℝ≥0∞)
  let B : Fin R.card → Set S := fun i => φ ⁻¹' {val i}
  have hmeasB : ∀ i, MeasurableSet (B i) := fun i => φ.measurableSet_preimage {val i}
  have hfinB : ∀ i, μ (B i) ≠ ∞ := by
    intro i
    have hmem := Finset.mem_erase.mp (e i).2
    exact ne_of_lt (hφfin (e i : ℝ≥0∞) hmem.2 hmem.1)
  have hdisjB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro s hs hs'
    simp only [B, val, Set.mem_preimage, Set.mem_singleton_iff] at hs hs'
    have hsub : e i = e j := Subtype.ext (hs.symm.trans hs')
    exact hij (e.injective hsub)
  have hind_fin := hξ.iIndepFun_apply R.card B hmeasB hfinB hdisjB
  have hY_fin : iIndepFun (fun i : Fin R.card => fun ω => expNegENN (val i * ξ ω (B i))) P := by
    refine hind_fin.comp (g := fun i x => expNegENN (val i * x)) ?_
    intro i
    exact measurable_expNegENN.comp (measurable_const.mul measurable_id)
  have hY : iIndepFun (fun y : R => fun ω => expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)}))) P := by
    refine iIndepFun.of_precomp (f := fun y : R => fun ω => expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)}))) (g := e) e.surjective ?_
    simpa [val, B] using hY_fin
  have hpoint : ∀ ω, expNegENN (∫⁻ s, φ s ∂ξ ω) =
      ∏ y : R, expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)})) := by
    intro ω
    rw [lintegral_eq_sum_erase_zero]
    have hsum : (∑ y ∈ R, y * ξ ω (φ ⁻¹' {y})) =
        ∑ y : R, (y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)}) := by
      rw [← Finset.sum_coe_sort R (fun y : ℝ≥0∞ => y * ξ ω (φ ⁻¹' {y}))]
    rw [hsum]
    rw [expNegENN_sum (Finset.univ : Finset R)]
  have hmeasY : ∀ y : R, Measurable (fun ω => expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)}))) := by
    intro y
    exact measurable_expNegENN.comp (measurable_const.mul
      ((Measure.measurable_coe (φ.measurableSet_preimage {(y : ℝ≥0∞)})).comp hξ.measurable))
  calc ∫⁻ ω, expNegENN (∫⁻ s, φ s ∂ξ ω) ∂P
      = ∫⁻ ω, ∏ y : R, expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)})) ∂P := by
        congr with ω
        exact hpoint ω
    _ = ∏ y : R, ∫⁻ ω, expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)})) ∂P :=
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
          (fun y : R => fun ω => expNegENN ((y : ℝ≥0∞) * ξ ω (φ ⁻¹' {(y : ℝ≥0∞)}))) hY hmeasY
    _ = ∏ y : R, expNegENN (μ (φ ⁻¹' {(y : ℝ≥0∞)}) * ENNReal.oneSubExpNeg (y : ℝ≥0∞)) := by
        refine Finset.prod_congr rfl ?_
        intro y _
        have hmem := Finset.mem_erase.mp y.2
        have hfin : μ (φ ⁻¹' {(y : ℝ≥0∞)}) ≠ ∞ := ne_of_lt (hφfin (y : ℝ≥0∞) hmem.2 hmem.1)
        exact lintegral_expNeg_apply_of_ne_top hξ (φ.measurableSet_preimage {(y : ℝ≥0∞)}) hfin
          (hφtop (y : ℝ≥0∞) hmem.2)
    _ = expNegENN (∑ y : R, μ (φ ⁻¹' {(y : ℝ≥0∞)}) * ENNReal.oneSubExpNeg (y : ℝ≥0∞)) := by
        rw [expNegENN_sum]
    _ = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (φ s) ∂μ) := by
        congr 1
        rw [SimpleFunc.lintegral_comp_eq_sum_erase_zero φ (g := ENNReal.oneSubExpNeg)
          (by change 1 - expNegENN 0 = 0; rw [expNegENN_zero]; simp) μ]
        rw [← Finset.sum_coe_sort R (fun y : ℝ≥0∞ => ENNReal.oneSubExpNeg y * μ (φ ⁻¹' {y}))]
        refine Finset.sum_congr rfl ?_
        intro y _
        exact mul_comm _ _

private lemma lintegral_expNeg_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (f : Ω → ℝ≥0∞)
    (hf1 : ∀ ω, f ω ≤ 1) : ∫⁻ ω, f ω ∂P ≤ 1 := by
  calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hf1
    _ = 1 := by simp

private lemma lintegral_expNeg_poisson_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P =
      expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have : SigmaFinite μ := hξ.sigmaFinite
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let A : ℕ → Set S := fun n => spanningSets μ n
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n => measurableSet_spanningSets μ n
  let φ : ℕ → SimpleFunc S ℝ≥0∞ := fun n => (SimpleFunc.eapprox f n).restrict (A n)
  have hφtop : ∀ n, ∀ y ∈ (φ n).range, y ≠ ∞ := by
    intro n y hy hyne
    have hr := (SimpleFunc.mem_restrict_range (f := SimpleFunc.eapprox f n) (s := A n)
      (measurableSet_spanningSets μ n)).mp hy
    rcases hr with ⟨h0, _⟩ | ⟨x, _, hx⟩
    · exact ENNReal.zero_ne_top (h0.symm.trans hyne)
    · exact ne_of_lt (SimpleFunc.eapprox_lt_top f n x) (hx.trans hyne)
  have hφfin : ∀ n, ∀ y ∈ (φ n).range, y ≠ 0 → μ ((φ n) ⁻¹' {y}) < ∞ := by
    intro n y _ hyne
    rw [show φ n = (SimpleFunc.eapprox f n).restrict (A n) from rfl,
      SimpleFunc.restrict_preimage_singleton (SimpleFunc.eapprox f n) (measurableSet_spanningSets μ n) hyne]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ n)
  have hφ_apply : ∀ n s, φ n s = (A n).indicator (fun x => (SimpleFunc.eapprox f n) x) s := by
    intro n s
    exact SimpleFunc.restrict_apply (SimpleFunc.eapprox f n) (hAmeas n) s
  have hφ_le_f : ∀ n s, φ n s ≤ f s := by
    intro n s
    rw [hφ_apply]
    by_cases hs : s ∈ A n
    · rw [Set.indicator_of_mem hs, ← SimpleFunc.iSup_eapprox_apply hf s]
      exact le_iSup (fun k => (SimpleFunc.eapprox f k) s) n
    · rw [Set.indicator_of_notMem hs]
      exact bot_le
  have hφ_mono : Monotone φ := by
    intro m n hmn s
    rw [hφ_apply, hφ_apply]
    by_cases hs : s ∈ A m
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (monotone_spanningSets μ hmn hs)]
      exact SimpleFunc.monotone_eapprox f hmn s
    · rw [Set.indicator_of_notMem hs]
      exact bot_le
  have hφ_sup : ∀ s, ⨆ n, φ n s = f s := by
    intro s
    refine le_antisymm (iSup_le fun n => hφ_le_f n s) ?_
    have hs : s ∈ ⋃ n, A n := by
      rw [show (⋃ n, A n) = Set.univ from iUnion_spanningSets μ]
      trivial
    obtain ⟨n0, hn0⟩ := Set.mem_iUnion.mp hs
    have hφn0 : φ n0 s = (SimpleFunc.eapprox f n0) s := by
      rw [hφ_apply, Set.indicator_of_mem hn0]
    rw [← SimpleFunc.iSup_eapprox_apply hf s]
    refine iSup_le fun n => ?_
    rcases le_total n n0 with h | h
    · calc (SimpleFunc.eapprox f n) s ≤ (SimpleFunc.eapprox f n0) s := SimpleFunc.monotone_eapprox f h s
        _ = φ n0 s := hφn0.symm
        _ ≤ ⨆ k, φ k s := le_iSup (fun k => φ k s) n0
    · have hφn : φ n s = (SimpleFunc.eapprox f n) s := by
        rw [hφ_apply, Set.indicator_of_mem (monotone_spanningSets μ h hn0)]
      rw [← hφn]
      exact le_iSup (fun k => φ k s) n
  let a : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ s, φ n s ∂ξ ω
  let b : ℕ → ℝ≥0∞ := fun n => ∫⁻ s, ENNReal.oneSubExpNeg (φ n s) ∂μ
  have ha_mono : Monotone a := fun m n hmn ω => lintegral_mono (hφ_mono hmn)
  have ha_sup : ∀ ω, ⨆ n, a n ω = ∫⁻ s, f s ∂ξ ω := by
    intro ω
    change ⨆ n, ∫⁻ s, φ n s ∂ξ ω = ∫⁻ s, f s ∂ξ ω
    rw [← lintegral_iSup (fun n => (φ n).measurable) (fun m n hmn s => hφ_mono hmn s)]
    congr 1
    funext s
    exact hφ_sup s
  have hb_mono : Monotone b := fun m n hmn =>
    lintegral_mono (fun s => oneSubExpNeg_mono (hφ_mono hmn s))
  have hb_sup : ⨆ n, b n = ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ := by
    change ⨆ n, ∫⁻ s, ENNReal.oneSubExpNeg (φ n s) ∂μ = ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ
    rw [show (fun s => ENNReal.oneSubExpNeg (f s)) =
        fun s => ⨆ n, ENNReal.oneSubExpNeg (φ n s) by
      funext s
      rw [← hφ_sup s]
      exact oneSubExpNeg_iSup (fun m n hmn => hφ_mono hmn s)]
    rw [lintegral_iSup (f := fun n s => ENNReal.oneSubExpNeg (φ n s))
      (fun n => oneSubExpNeg_mono.measurable.comp (φ n).measurable)
      (fun m n hmn s => oneSubExpNeg_mono (hφ_mono hmn s))]
  have ha_meas : ∀ n, Measurable (a n) := fun n =>
    (Measure.measurable_lintegral (φ n).measurable).comp hξ.measurable
  have hb_meas : ∀ n, Measurable (fun s => ENNReal.oneSubExpNeg (φ n s)) := fun n =>
    oneSubExpNeg_mono.measurable.comp (φ n).measurable
  have hstep : ∀ n, ∫⁻ ω, expNegENN (a n ω) ∂P = expNegENN (b n) := fun n =>
    lintegral_expNeg_simple hξ (φ n) (hφtop n) (hφfin n)
  have hpoint : ∀ ω, expNegENN (∫⁻ s, f s ∂ξ ω) = ⨅ n, expNegENN (a n ω) := by
    intro ω
    rw [← ha_sup ω]
    exact expNegENN_iSup (fun m n hmn => ha_mono hmn ω)
  have hFmeas : ∀ n, Measurable (fun ω => expNegENN (a n ω)) := fun n =>
    measurable_expNegENN.comp (ha_meas n)
  have hFanti : Antitone (fun n => fun ω => expNegENN (a n ω)) := fun m n hmn ω =>
    expNegENN_antitone (ha_mono hmn ω)
  have hFfin : ∫⁻ ω, expNegENN (a 0 ω) ∂P ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    exact lintegral_expNeg_le_one this _ (fun ω => expNegENN_le_one (a 0 ω))
  calc ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P
      = ∫⁻ ω, ⨅ n, expNegENN (a n ω) ∂P := by
        congr with ω
        exact hpoint ω
    _ = ⨅ n, ∫⁻ ω, expNegENN (a n ω) ∂P := lintegral_iInf hFmeas hFanti hFfin
    _ = ⨅ n, expNegENN (b n) := by
        congr with n
        exact hstep n
    _ = expNegENN (⨆ n, b n) := (expNegENN_iSup hb_mono).symm
    _ = expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by rw [hb_sup]

/-- [kallenberg2021], Lemma 15.22 (i): `E ψ(ξ f) = ψ (μ (ψ ∘ f))` with `ψ x = 1 - e^{-x}`, for a
Poisson process `ξ` with intensity `μ` and a measurable `f : S → [0, ∞]`. -/
theorem lintegral_oneSubExpNeg_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hFmeas : Measurable (fun ω => expNegENN (∫⁻ s, f s ∂ξ ω)) :=
    measurable_expNegENN.comp ((Measure.measurable_lintegral hf).comp hξ.measurable)
  have hFle : ∀ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ≤ 1 := fun ω => expNegENN_le_one _
  have hFfin : ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    exact lintegral_expNeg_le_one hP _ hFle
  calc ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P
      = ∫⁻ ω, (1 - expNegENN (∫⁻ s, f s ∂ξ ω)) ∂P := rfl
    _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P - ∫⁻ ω, expNegENN (∫⁻ s, f s ∂ξ ω) ∂P :=
        lintegral_sub hFmeas hFfin (Filter.Eventually.of_forall hFle)
    _ = 1 - expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
        rw [lintegral_expNeg_poisson_apply hξ hf]
        have hone : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P = 1 := by simp
        rw [hone]
    _ = ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := rfl

private lemma lintegral_indicator_top {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {B : Set α} (hB : MeasurableSet B) :
    ∫⁻ s, B.indicator (fun _ => (∞ : ℝ≥0∞)) s ∂ν = ∞ * ν B := by
  rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]

/-- [kallenberg2021], Lemma 15.22 (ii): `P {ξ B > 0} = ψ (μ B)` for every measurable set `B`, also
when `μ B = ∞`. -/
theorem measure_poisson_pos {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {B : Set S} (hB : MeasurableSet B) : P {ω | 0 < ξ ω B} = ENNReal.oneSubExpNeg (μ B) := by
  let f : S → ℝ≥0∞ := B.indicator (fun _ => ∞)
  have hf : Measurable f := measurable_const.indicator hB
  have h := lintegral_oneSubExpNeg_poisson hξ hf
  have hmeas_set : MeasurableSet {ω : Ω | 0 < ξ ω B} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hξ.measurable)
  have hL : ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P = P {ω | 0 < ξ ω B} := by
    have hPset : P {ω | 0 < ξ ω B} =
        ∫⁻ ω, {ω | 0 < ξ ω B}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator hmeas_set, lintegral_const, Measure.restrict_apply_univ]
      simp
    rw [hPset]
    congr with ω
    rw [lintegral_indicator_top (ξ ω) hB]
    by_cases hω : 0 < ξ ω B
    · have hmem : ω ∈ {ω : Ω | 0 < ξ ω B} := hω
      rw [Set.indicator_of_mem hmem, ENNReal.top_mul hω.ne', oneSubExpNeg_top]
    · have hnot : ω ∉ {ω : Ω | 0 < ξ ω B} := hω
      rw [Set.indicator_of_notMem hnot]
      have hzero : ξ ω B = 0 := le_antisymm (le_of_not_gt hω) bot_le
      rw [hzero, mul_zero, oneSubExpNeg_zero]
  have hR : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ = μ B := by
    have hfun : (fun s => ENNReal.oneSubExpNeg (f s)) = B.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ B
      · simp [f, Set.indicator_of_mem hs, oneSubExpNeg_top]
      · simp [f, Set.indicator_of_notMem hs, oneSubExpNeg_zero]
    rw [hfun, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
    simp
  rw [← hL, h, hR]

private lemma SimpleFunc.lintegral_comp_eq_sum_fin {α : Type*} [MeasurableSpace α]
    (φ : SimpleFunc α ℝ≥0∞) {g : ℝ≥0∞ → ℝ≥0∞} (hg : g 0 = 0) (ν : Measure α) {n : ℕ}
    (e : Fin n ≃ φ.range.erase 0) :
    ∫⁻ s, g (φ s) ∂ν =
      ∑ i : Fin n, g ((e i : ℝ≥0∞)) * ν (φ ⁻¹' {(e i : ℝ≥0∞)}) := by
  rw [SimpleFunc.lintegral_comp_eq_sum_erase_zero φ hg ν,
    ← Finset.sum_coe_sort (φ.range.erase 0) (fun y : ℝ≥0∞ => g y * ν (φ ⁻¹' {y})),
    ← Equiv.sum_comp e (fun y : (φ.range.erase 0) => g (y : ℝ≥0∞) * ν (φ ⁻¹' {(y : ℝ≥0∞)}))]

private lemma SimpleFunc.lintegral_eq_sum_fin {α : Type*} [MeasurableSpace α]
    (φ : SimpleFunc α ℝ≥0∞) (ν : Measure α) {n : ℕ} (e : Fin n ≃ φ.range.erase 0) :
    ∫⁻ s, φ s ∂ν =
      ∑ i : Fin n, ((e i : ℝ≥0∞)) * ν (φ ⁻¹' {(e i : ℝ≥0∞)}) :=
  SimpleFunc.lintegral_comp_eq_sum_fin φ (g := fun x => x) (by simp) ν e

/-- For a Poisson process `ξ`, the second moment of `∫ φ dξ` for a simple function `φ`
is `∫ φ² dμ + (∫ φ dμ)²`. -/
lemma lintegral_sq_simple_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    (φ : SimpleFunc S ℝ≥0∞) (hφtop : ∀ y ∈ φ.range, y ≠ ∞)
    (hφfin : ∀ y ∈ φ.range, y ≠ 0 → μ (φ ⁻¹' {y}) < ∞) :
    ∫⁻ ω, (∫⁻ s, φ s ∂ξ ω) ^ 2 ∂P =
      ∫⁻ s, (φ s) ^ 2 ∂μ + (∫⁻ s, φ s ∂μ) ^ 2 := by
  set R := φ.range.erase 0
  let e : Fin R.card ≃ R := (Finset.equivFin R).symm
  let val : Fin R.card → ℝ≥0∞ := fun i => (e i : ℝ≥0∞)
  let B : Fin R.card → Set S := fun i => φ ⁻¹' {val i}
  have hmemR : ∀ i, val i ∈ φ.range ∧ val i ≠ 0 := fun i => by
    have h := Finset.mem_erase.mp (e i).2
    exact ⟨h.2, h.1⟩
  have hval_ne_top : ∀ i, val i ≠ ∞ := fun i => hφtop (val i) (hmemR i).1
  have hBfin : ∀ i, μ (B i) < ∞ := fun i => hφfin (val i) (hmemR i).1 (hmemR i).2
  have hBfin_ne : ∀ i, μ (B i) ≠ ∞ := fun i => (hBfin i).ne
  have hmeasB : ∀ i, MeasurableSet (B i) := fun i => φ.measurableSet_preimage {val i}
  have hdisjB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro s hs hs'
    simp only [B, val, Set.mem_preimage, Set.mem_singleton_iff] at hs hs'
    have hsub : e i = e j := Subtype.ext (hs.symm.trans hs')
    exact hij (e.injective hsub)
  have hind_fin := hξ.iIndepFun_apply R.card B hmeasB hBfin_ne hdisjB
  let X : Fin R.card → Ω → ℝ≥0∞ := fun i ω => val i * ξ ω (B i)
  have hXmeas : ∀ i, Measurable (X i) := fun i => measurable_const.mul
    ((Measure.measurable_coe (hmeasB i)).comp hξ.measurable)
  have hXint : ∀ i, ∫⁻ ω, ξ ω (B i) ∂P = μ (B i) := fun i => lintegral_apply_of_isPoissonProcess hξ (hmeasB i)
  have hsum_ξ : ∀ ω, ∫⁻ s, φ s ∂ξ ω = ∑ i : Fin R.card, X i ω := fun ω =>
    SimpleFunc.lintegral_eq_sum_fin φ (ξ ω) (Finset.equivFin R).symm
  have hsum_μ : ∫⁻ s, φ s ∂μ = ∑ i : Fin R.card, val i * μ (B i) :=
    SimpleFunc.lintegral_eq_sum_fin φ μ (Finset.equivFin R).symm
  have hsum_sq_μ : ∫⁻ s, (φ s) ^ 2 ∂μ = ∑ i : Fin R.card, (val i) ^ 2 * μ (B i) := by
    have := SimpleFunc.lintegral_comp_eq_sum_fin (φ := φ) (g := fun x : ℝ≥0∞ => x ^ 2)
      (by simp) μ (Finset.equivFin R).symm
    simpa [B, val] using this
  have hI : ∀ i j : Fin R.card,
      ∫⁻ ω, X i ω * X j ω ∂P =
        val i * val j * (μ (B i) * μ (B j)) + if i = j then (val i) ^ 2 * μ (B i) else 0 := by
    intro i j
    have hrew : (fun ω => X i ω * X j ω) =
        fun ω => (val i * val j) * ((ξ ω (B i)) * (ξ ω (B j))) := by
      funext ω
      simp only [X]
      ring
    have hprod_meas : Measurable (fun ω => ξ ω (B i) * ξ ω (B j)) :=
      ((Measure.measurable_coe (hmeasB i)).comp hξ.measurable).mul
        ((Measure.measurable_coe (hmeasB j)).comp hξ.measurable)
    rw [hrew, lintegral_const_mul (val i * val j) hprod_meas]
    by_cases hij : i = j
    · subst hij
      have hsq : ∫⁻ ω, ξ ω (B i) * ξ ω (B i) ∂P = μ (B i) + (μ (B i)) ^ 2 := by
        simpa [sq] using lintegral_sq_apply_of_ne_top hξ (hmeasB i) (hBfin_ne i)
      rw [hsq]
      simp only [ite_true]
      ring
    · have hind := hind_fin.indepFun hij
      have hprod : ∫⁻ ω, ξ ω (B i) * ξ ω (B j) ∂P = μ (B i) * μ (B j) := by
        have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (f := fun ω => ξ ω (B i)) (g := fun ω => ξ ω (B j))
          ((Measure.measurable_coe (hmeasB i)).comp hξ.measurable)
          ((Measure.measurable_coe (hmeasB j)).comp hξ.measurable) hind
        simpa [hXint i, hXint j] using h
      rw [hprod]
      simp [hij]
  calc ∫⁻ ω, (∫⁻ s, φ s ∂ξ ω) ^ 2 ∂P
      = ∫⁻ ω, (∑ i : Fin R.card, X i ω) ^ 2 ∂P := by
        congr with ω
        rw [hsum_ξ ω]
    _ = ∫⁻ ω, ∑ i : Fin R.card, ∑ j : Fin R.card, X i ω * X j ω ∂P := by
        congr with ω
        rw [sq, Fintype.sum_mul_sum]
    _ = ∑ i : Fin R.card, ∫⁻ ω, ∑ j : Fin R.card, X i ω * X j ω ∂P := by
        rw [lintegral_finsetSum (Finset.univ : Finset (Fin R.card))]
        intro i _
        exact Finset.measurable_sum Finset.univ (fun j _ => (hXmeas i).mul (hXmeas j))
    _ = ∑ i : Fin R.card, ∑ j : Fin R.card, ∫⁻ ω, X i ω * X j ω ∂P := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [lintegral_finsetSum (Finset.univ : Finset (Fin R.card))]
        intro j _
        exact (hXmeas i).mul (hXmeas j)
    _ = ∑ i : Fin R.card, ∑ j : Fin R.card,
        (val i * val j * (μ (B i) * μ (B j)) + if i = j then (val i) ^ 2 * μ (B i) else 0) := by
        simp_rw [hI]
    _ = (∑ i : Fin R.card, val i * μ (B i)) * (∑ j : Fin R.card, val j * μ (B j)) +
          ∑ i : Fin R.card, (val i) ^ 2 * μ (B i) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Fintype.sum_mul_sum (fun i : Fin R.card => val i * μ (B i))
            (fun j : Fin R.card => val j * μ (B j))]
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        · refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            by_cases h : i = j
            · exact (hji h.symm).elim
            · simp [h]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
    _ = (∫⁻ s, φ s ∂μ) ^ 2 + ∫⁻ s, (φ s) ^ 2 ∂μ := by
        rw [hsum_μ, hsum_sq_μ, sq]
    _ = ∫⁻ s, (φ s) ^ 2 ∂μ + (∫⁻ s, φ s ∂μ) ^ 2 := add_comm _ _

end Kallenberg.Internal.PointProcesses
