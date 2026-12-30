/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationSampleMeans
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Field

/-! # Auxiliary results: Existence and convexity of the tail rate

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The tail probability `P {ω | x ≤ sampleMean ξ n ω}` of the first `n` sample means. -/
private noncomputable def sampleMeanTailMeasure {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  P {ω | x ≤ sampleMean ξ n ω}

private lemma indepFun_sum_range_Ico {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (m n : ℕ) :
    IndepFun (fun ω ↦ ∑ k ∈ Finset.range m, ξ k ω)
      (fun ω ↦ ∑ k ∈ Finset.Ico m (m + n), ξ k ω) P := by
  have hmeas : ∀ i : ℕ, AEMeasurable (ξ i) P := fun i ↦ (hident i).aemeasurable_fst
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + n)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  have hind := hξ.indepFun_finset₀ (Finset.range m) (Finset.Ico m (m + n)) hdisj hmeas
  have h1 : Measurable fun v : (↥(Finset.range m) → ℝ) ↦ ∑ i, v i := by fun_prop
  have h2 : Measurable fun v : (↥(Finset.Ico m (m + n)) → ℝ) ↦ ∑ i, v i := by fun_prop
  have hcomp := hind.comp h1 h2
  have h1' : (fun ω ↦ ∑ i : ↥(Finset.range m), ξ (i : ℕ) ω) =
      fun ω ↦ ∑ k ∈ Finset.range m, ξ k ω := by
    funext ω
    rw [Finset.sum_coe_sort (Finset.range m) (fun k ↦ ξ k ω)]
  have h2' : (fun ω ↦ ∑ i : ↥(Finset.Ico m (m + n)), ξ (i : ℕ) ω) =
      fun ω ↦ ∑ k ∈ Finset.Ico m (m + n), ξ k ω := by
    funext ω
    rw [Finset.sum_coe_sort (Finset.Ico m (m + n)) (fun k ↦ ξ k ω)]
  have hcomp' : IndepFun (fun ω ↦ ∑ i : ↥(Finset.range m), ξ (i : ℕ) ω)
      (fun ω ↦ ∑ i : ↥(Finset.Ico m (m + n)), ξ (i : ℕ) ω) P := by
    simpa [Function.comp_def] using hcomp
  exact hcomp'.congr (Filter.Eventually.of_forall fun ω ↦ congrFun h1' ω)
    (Filter.Eventually.of_forall fun ω ↦ congrFun h2' ω)

/-- For an identically distributed independent sequence, the block `(ξ (m + i))_{i < n}` has the
same joint law as the initial block `(ξ i)_{i < n}`. -/
theorem identDistrib_block_fin {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (m n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ ξ (m + i) ω) (fun ω (i : Fin n) ↦ ξ i ω) P P := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hXY : ∀ i : Fin n, IdentDistrib (fun ω ↦ ξ (m + i) ω) (fun ω ↦ ξ i ω) P P := fun i ↦
    (hident (m + (i : ℕ))).trans (hident (i : ℕ)).symm
  have hX : iIndepFun (fun i : Fin n ↦ fun ω ↦ ξ (m + i) ω) P :=
    hξ.precomp (g := fun i : Fin n ↦ m + (i : ℕ)) (by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel hij))
  have hY : iIndepFun (fun i : Fin n ↦ fun ω ↦ ξ i ω) P :=
    hξ.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
  exact IdentDistrib.pi hXY hX hY

/-- For independent, identically distributed variables, the tail probability of the sum over a
shifted block is that of the sum over the first block:
`P {a ≤ ξ m + ⋯ + ξ (m + n - 1)} = P {a ≤ ξ 0 + ⋯ + ξ (n - 1)}`. -/
private lemma measure_sum_Ico_eq_range {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (m n : ℕ) {a : ℝ} :
    P {ω | a ≤ ∑ k ∈ Finset.Ico m (m + n), ξ k ω} =
      P {ω | a ≤ ∑ k ∈ Finset.range n, ξ k ω} := by
  have hvec := identDistrib_block_fin hξ hident m n
  have hsum_meas : Measurable fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i := by fun_prop
  have hsum := hvec.comp hsum_meas
  have h1 : (fun ω ↦ ∑ i : Fin n, ξ (m + i) ω) =
      fun ω ↦ ∑ k ∈ Finset.Ico m (m + n), ξ k ω := by
    funext ω
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ (m + i) ω) n]
    rw [Finset.sum_Ico_eq_sum_range (fun k ↦ ξ k ω) m (m + n), Nat.add_sub_cancel_left]
  have h2 : (fun ω ↦ ∑ i : Fin n, ξ i ω) = fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n
  have hsum' : IdentDistrib (fun ω ↦ ∑ k ∈ Finset.Ico m (m + n), ξ k ω)
      (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) P P := by
    simpa [Function.comp_def, h1, h2] using hsum
  exact hsum'.measure_mem_eq measurableSet_Ici

/-- For an identically distributed independent sequence, at least `x` in the `m`-th and `n`-th
consecutive block sums implies at least `n x` in the total sum, so the block tail probabilities
multiply: `P_m(x) P_n(y) ≤ P_{m+n}(z)` whenever `(m+n) z ≤ m x + n y`. -/
theorem measure_le_sampleMean_mul_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x y z : ℝ}
    (hz : ((m + n : ℕ) : ℝ) * z ≤ (m : ℝ) * x + (n : ℝ) * y) :
    P {ω | x ≤ sampleMean ξ m ω} * P {ω | y ≤ sampleMean ξ n ω} ≤
      P {ω | z ≤ sampleMean ξ (m + n) ω} := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let S1 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, ξ k ω
  let S2 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico m (m + n), ξ k ω
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (m + n), ξ k ω
  have hA2 : P {ω | y ≤ sampleMean ξ n ω} = P {ω | (n : ℝ) * y ≤ S2 ω} := by
    rw [setOf_le_sampleMean_eq ξ hn y]
    exact (measure_sum_Ico_eq_range hξ hident m n (a := (n : ℝ) * y)).symm
  have hprod : P {ω | x ≤ sampleMean ξ m ω} * P {ω | y ≤ sampleMean ξ n ω} =
      P ({ω | (m : ℝ) * x ≤ S1 ω} ∩ {ω | (n : ℝ) * y ≤ S2 ω}) := by
    rw [setOf_le_sampleMean_eq ξ hm x, hA2]
    have hind := indepFun_sum_range_Ico hξ hident m n
    have h := hind.measure_inter_preimage_eq_mul (Set.Ici ((m : ℝ) * x)) (Set.Ici ((n : ℝ) * y))
      measurableSet_Ici measurableSet_Ici
    change P (S1 ⁻¹' Set.Ici ((m : ℝ) * x)) * P (S2 ⁻¹' Set.Ici ((n : ℝ) * y)) = _
    rw [← h]
    rfl
  have hsub : ({ω | (m : ℝ) * x ≤ S1 ω} ∩ {ω | (n : ℝ) * y ≤ S2 ω}) ⊆
      {ω | ((m + n : ℕ) : ℝ) * z ≤ S ω} := by
    rintro ω ⟨h1, h2⟩
    have hsum_eq : S1 ω + S2 ω = S ω := by
      have hIco : S2 ω = ∑ k ∈ Finset.range n, ξ (m + k) ω := by
        change (∑ k ∈ Finset.Ico m (m + n), ξ k ω) = _
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [hIco]
      change S1 ω + ∑ k ∈ Finset.range n, ξ (m + k) ω =
        ∑ x ∈ Finset.range (m + n), ξ x ω
      rw [Finset.sum_range_add (fun k ↦ ξ k ω) m n]
    calc ((m + n : ℕ) : ℝ) * z ≤ (m : ℝ) * x + (n : ℝ) * y := hz
      _ ≤ S1 ω + S2 ω := add_le_add h1 h2
      _ = S ω := hsum_eq
  calc P {ω | x ≤ sampleMean ξ m ω} * P {ω | y ≤ sampleMean ξ n ω}
      = P ({ω | (m : ℝ) * x ≤ S1 ω} ∩ {ω | (n : ℝ) * y ≤ S2 ω}) := hprod
    _ ≤ P {ω | ((m + n : ℕ) : ℝ) * z ≤ S ω} := measure_mono hsub
    _ = P {ω | z ≤ sampleMean ξ (m + n) ω} := by
        rw [setOf_le_sampleMean_eq ξ (by omega : 1 ≤ m + n) z]

private lemma measure_le_sampleMean_eq_zero_of_measure_le_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {x : ℝ} (hx : P {ω | x ≤ ξ 0 ω} = 0) {n : ℕ} (hn : 1 ≤ n) :
    P {ω | x ≤ sampleMean ξ n ω} = 0 := by
  have hP0 : ∀ k, P {ω | x ≤ ξ k ω} = 0 := fun k ↦ by
    have h := (hident k).measure_mem_eq (s := Set.Ici x) measurableSet_Ici
    simpa [Set.preimage, Set.mem_Ici] using h.trans hx
  have hsub : {ω | x ≤ sampleMean ξ n ω} ⊆
      ⋃ k ∈ Finset.range n, {ω | x ≤ ξ k ω} := by
    intro ω hω
    by_contra hnot
    have hlt : ∀ k ∈ Finset.range n, ξ k ω < x := by
      intro k hk
      by_contra hge
      have hge' : x ≤ ξ k ω := le_of_not_gt hge
      exact hnot (Set.mem_iUnion₂.mpr ⟨k, hk, hge'⟩)
    have hsum : ∑ k ∈ Finset.range n, ξ k ω < ∑ k ∈ Finset.range n, x :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hlt
    have hsumx : ∑ k ∈ Finset.range n, x = (n : ℝ) * x := by simp
    rw [hsumx] at hsum
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsample : sampleMean ξ n ω = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ξ k ω := by
      rw [sampleMean_eq_sum_div, div_eq_inv_mul]
    change x ≤ sampleMean ξ n ω at hω
    rw [hsample] at hω
    have hmul : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ξ k ω < (n : ℝ)⁻¹ * ((n : ℝ) * x) :=
      mul_lt_mul_of_pos_left hsum (inv_pos.mpr hnpos)
    rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul] at hmul
    exact (not_le.mpr hmul) hω
  refine le_antisymm ?_ zero_le
  calc P {ω | x ≤ sampleMean ξ n ω}
      ≤ P (⋃ k ∈ Finset.range n, {ω | x ≤ ξ k ω}) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range n, P {ω | x ≤ ξ k ω} := measure_biUnion_finset_le _ _
    _ = 0 := by simp [hP0]

private noncomputable def tailLogSequence {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (x : ℝ) : ℕ → ℝ :=
  fun n ↦ if n = 0 then 0 else -Real.log (sampleMeanTailMeasure P ξ n x).toReal

private lemma tailLogSequence_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) :
    0 ≤ tailLogSequence P ξ x n := by
  by_cases hn : n = 0
  · simp [tailLogSequence, hn]
  · simp only [tailLogSequence, hn, ite_false, neg_nonneg]
    exact Real.log_nonpos ENNReal.toReal_nonneg measureReal_le_one

private lemma subadditive_tailLogSequence {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (x : ℝ) :
    Subadditive (tailLogSequence P ξ x) := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  intro m n
  by_cases hm : m = 0
  · simp [tailLogSequence, hm]
  by_cases hn : n = 0
  · simp [tailLogSequence, hn]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hmn : m + n ≠ 0 := by omega
  have hnonneg_m := tailLogSequence_nonneg (P := P) ξ x m
  have hnonneg_n := tailLogSequence_nonneg (P := P) ξ x n
  by_cases hP1 : P {ω | x ≤ ξ 0 ω} = 0
  · have hPm : sampleMeanTailMeasure P ξ m x = 0 :=
      measure_le_sampleMean_eq_zero_of_measure_le_zero hident hP1 hm1
    have hPn : sampleMeanTailMeasure P ξ n x = 0 :=
      measure_le_sampleMean_eq_zero_of_measure_le_zero hident hP1 hn1
    have hPmn : sampleMeanTailMeasure P ξ (m + n) x = 0 :=
      measure_le_sampleMean_eq_zero_of_measure_le_zero hident hP1 (by omega)
    simp [tailLogSequence, hm, hn, hPm, hPn, hPmn]
  · have hP1pos : 0 < P {ω | x ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hP1)
    have hPm_pos : 0 < sampleMeanTailMeasure P ξ m x :=
      lt_of_lt_of_le (ENNReal.pow_pos hP1pos m)
        (pow_le_measure_le_sampleMean hξ hident hm1 x)
    have hPn_pos : 0 < sampleMeanTailMeasure P ξ n x :=
      lt_of_lt_of_le (ENNReal.pow_pos hP1pos n)
        (pow_le_measure_le_sampleMean hξ hident hn1 x)
    have hPmn_pos : 0 < sampleMeanTailMeasure P ξ (m + n) x :=
      lt_of_lt_of_le (ENNReal.pow_pos hP1pos (m + n))
        (pow_le_measure_le_sampleMean hξ hident (by omega) x)
    have hprod := measure_le_sampleMean_mul_le (x := x) (y := x) (z := x) hξ hident hm1 hn1
      (by push_cast; linarith)
    have hprod' : sampleMeanTailMeasure P ξ m x * sampleMeanTailMeasure P ξ n x ≤
        sampleMeanTailMeasure P ξ (m + n) x := hprod
    have hreal : (sampleMeanTailMeasure P ξ m x).toReal *
        (sampleMeanTailMeasure P ξ n x).toReal ≤
        (sampleMeanTailMeasure P ξ (m + n) x).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top P _) hprod'
    have hpos_m : 0 < (sampleMeanTailMeasure P ξ m x).toReal :=
      ENNReal.toReal_pos (ne_of_gt hPm_pos) (measure_ne_top P _)
    have hpos_n : 0 < (sampleMeanTailMeasure P ξ n x).toReal :=
      ENNReal.toReal_pos (ne_of_gt hPn_pos) (measure_ne_top P _)
    have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) hreal
    rw [Real.log_mul hpos_m.ne' hpos_n.ne'] at hlog
    simp only [tailLogSequence, hm, hn, hmn, ite_false]
    linarith

private lemma tailLogSequence_bddBelow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (x : ℝ) :
    BddBelow (Set.range fun n : ℕ ↦ tailLogSequence P ξ x n / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (tailLogSequence_nonneg (P := P) ξ x n) (Nat.cast_nonneg n)

private lemma tendsto_and_iSup_tailLogSequence_of_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : P {ω | x ≤ ξ 0 ω} = 0) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x))
      atTop (𝓝 (-(⊤ : EReal))) ∧
    (⨆ (n : ℕ) (_ : 1 ≤ n),
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x)) = -(⊤ : EReal) := by
  have hbot : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x) = ⊥ := by
    intro n hn
    have hzero : sampleMeanTailMeasure P ξ n x = 0 :=
      measure_le_sampleMean_eq_zero_of_measure_le_zero hident hx hn
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    rw [hzero, ENNReal.log_zero]
    exact EReal.coe_mul_bot_of_pos hnpos
  have hterm_bot : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x) = ⊥ :=
    eventually_atTop.2 ⟨1, hbot⟩
  have hevent : (fun _ : ℕ ↦ (⊥ : EReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x)) := by
    filter_upwards [hterm_bot] with n hn
    exact hn.symm
  constructor
  · rw [EReal.neg_top]
    exact Filter.Tendsto.congr' hevent tendsto_const_nhds
  · rw [EReal.neg_top]
    apply le_antisymm
    · refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
      rw [hbot n hn]
    · exact bot_le

private lemma tendsto_and_iSup_tailLogSequence_of_pos {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : P {ω | x ≤ ξ 0 ω} ≠ 0) :
    let L := (subadditive_tailLogSequence hξ hident x).lim
    Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x))
      atTop (𝓝 (-(ENNReal.ofReal L : EReal))) ∧
    (⨆ (n : ℕ) (_ : 1 ≤ n),
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x)) =
      -(ENNReal.ofReal L : EReal) := by
  intro L
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hxpos : 0 < P {ω | x ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hx)
  let a : ℕ → ℝ := tailLogSequence P ξ x
  have ha : Subadditive a := subadditive_tailLogSequence hξ hident x
  have ha_lim : ha.lim = L := rfl
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ a n / (n : ℝ)) :=
    tailLogSequence_bddBelow (P := P) ξ x
  have hlim : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
    rw [← ha_lim]
    exact ha.tendsto_lim hbdd
  have hL_nonneg : 0 ≤ L := by
    have hneg : Tendsto (fun n : ℕ ↦ -(a n / (n : ℝ))) atTop (𝓝 (-L)) := hlim.neg
    have hev : ∀ᶠ n : ℕ in atTop, -(a n / (n : ℝ)) ≤ 0 :=
      eventually_atTop.2 ⟨1, fun n _ ↦ by
        have hdiv : 0 ≤ a n / (n : ℝ) :=
          div_nonneg (tailLogSequence_nonneg (P := P) ξ x n) (Nat.cast_nonneg n)
        linarith⟩
    have := le_of_tendsto hneg hev
    linarith
  have hcoeeq : (ENNReal.ofReal L : EReal) = (L : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hL_nonneg]
  have hpos_n : ∀ n : ℕ, 1 ≤ n → 0 < sampleMeanTailMeasure P ξ n x := by
    intro n hn
    exact lt_of_lt_of_le (ENNReal.pow_pos hxpos n)
      (pow_le_measure_le_sampleMean hξ hident hn x)
  have hterm : ∀ (n : ℕ) (hn : 1 ≤ n),
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x) =
        ((-(a n / (n : ℝ)) : ℝ) : EReal) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hp_n : 0 < sampleMeanTailMeasure P ξ n x := hpos_n n hn
    have hne0 : sampleMeanTailMeasure P ξ n x ≠ 0 := ne_of_gt hp_n
    have hnetop := measure_ne_top P {ω | x ≤ sampleMean ξ n ω}
    have ha_n : a n = -Real.log (sampleMeanTailMeasure P ξ n x).toReal := by
      simp [a, tailLogSequence, hn0]
    calc (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sampleMeanTailMeasure P ξ n x)
        = (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ((Real.log (sampleMeanTailMeasure P ξ n x).toReal : ℝ) : EReal) := by
          rw [ENNReal.log_pos_real hne0 hnetop]
      _ = (((n : ℝ)⁻¹ * Real.log (sampleMeanTailMeasure P ξ n x).toReal : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
      _ = ((-(a n / (n : ℝ)) : ℝ) : EReal) := by
          congr 1
          rw [ha_n]
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          field_simp
  have hlimEReal : Tendsto (fun n : ℕ ↦ ((-(a n / (n : ℝ)) : ℝ) : EReal)) atTop
      (𝓝 (-(ENNReal.ofReal L : EReal))) := by
    rw [hcoeeq, ← EReal.coe_neg]
    exact EReal.tendsto_coe.mpr hlim.neg
  have hlimEReal' : Tendsto (fun n : ℕ ↦ ((-(a n / (n : ℝ)) : ℝ) : EReal)) atTop
      (𝓝 ((↑(-L) : ℝ) : EReal)) := by
    simpa [hcoeeq] using hlimEReal
  constructor
  · have hevent : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sampleMeanTailMeasure P ξ n x)) =ᶠ[atTop]
        (fun n : ℕ ↦ ((-(a n / (n : ℝ)) : ℝ) : EReal)) := by
      filter_upwards [eventually_atTop.2 ⟨1, fun n hn ↦ hn⟩] with n hn
      exact hterm n hn
    exact Filter.Tendsto.congr' hevent.symm hlimEReal
  · rw [hcoeeq, ← EReal.coe_neg]
    apply le_antisymm
    · refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
      rw [hterm n hn]
      exact EReal.coe_le_coe_iff.mpr (neg_le_neg (ha.lim_le_div hbdd (by omega : n ≠ 0)))
    · refine le_of_tendsto hlimEReal' ?_
      filter_upwards [eventually_atTop.2 ⟨1, fun n hn ↦ hn⟩] with n hn
      rw [← hterm n hn]
      exact le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sampleMeanTailMeasure P ξ n x)) n hn

private lemma tailRateLimit_convex_le_of_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {x y p q z : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q = 1) (hxy : x ≤ y)
    (hz_def : z = p * x + q * y)
    (hx : P {ω | x ≤ ξ 0 ω} ≠ 0) (hy : P {ω | y ≤ ξ 0 ω} ≠ 0) :
    (subadditive_tailLogSequence hξ hident z).lim ≤
      p * (subadditive_tailLogSequence hξ hident x).lim +
        q * (subadditive_tailLogSequence hξ hident y).lim := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hxpos : 0 < P {ω | x ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hx)
  have hypos : 0 < P {ω | y ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hy)
  have hz_le_y : z ≤ y := by
    rw [hz_def]
    calc p * x + q * y ≤ p * y + q * y := by gcongr
      _ = (p + q) * y := by ring
      _ = y := by rw [hpq, one_mul]
  have hzpos : 0 < P {ω | z ≤ ξ 0 ω} :=
    lt_of_lt_of_le hypos (measure_mono fun ω hω ↦ hz_le_y.trans hω)
  let Lx : ℝ := (subadditive_tailLogSequence hξ hident x).lim
  let Ly : ℝ := (subadditive_tailLogSequence hξ hident y).lim
  let Lz : ℝ := (subadditive_tailLogSequence hξ hident z).lim
  show Lz ≤ p * Lx + q * Ly
  let aX : ℕ → ℝ := tailLogSequence P ξ x
  let aY : ℕ → ℝ := tailLogSequence P ξ y
  let aZ : ℕ → ℝ := tailLogSequence P ξ z
  have haX : Subadditive aX := subadditive_tailLogSequence hξ hident x
  have haY : Subadditive aY := subadditive_tailLogSequence hξ hident y
  have haZ : Subadditive aZ := subadditive_tailLogSequence hξ hident z
  have hbX : BddBelow (Set.range fun n : ℕ ↦ aX n / (n : ℝ)) :=
    tailLogSequence_bddBelow (P := P) ξ x
  have hbY : BddBelow (Set.range fun n : ℕ ↦ aY n / (n : ℝ)) :=
    tailLogSequence_bddBelow (P := P) ξ y
  have hbZ : BddBelow (Set.range fun n : ℕ ↦ aZ n / (n : ℝ)) :=
    tailLogSequence_bddBelow (P := P) ξ z
  have hlimX : Tendsto (fun n : ℕ ↦ aX n / (n : ℝ)) atTop (𝓝 Lx) :=
    haX.tendsto_lim hbX
  have hlimY : Tendsto (fun n : ℕ ↦ aY n / (n : ℝ)) atTop (𝓝 Ly) :=
    haY.tendsto_lim hbY
  have hlimZ : Tendsto (fun n : ℕ ↦ aZ n / (n : ℝ)) atTop (𝓝 Lz) :=
    haZ.tendsto_lim hbZ
  let k : ℕ → ℕ := fun n ↦ ⌊p * (n : ℝ)⌋₊
  have hp_lt_one : p < 1 := by linarith
  have hk_tendsto : Tendsto k atTop atTop := tendsto_nat_floor_mul_atTop p hp0
  have hk_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ k n :=
    hk_tendsto.eventually (eventually_ge_atTop 1)
  have hk_le_n : ∀ᶠ n : ℕ in atTop, k n ≤ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_le : (k n : ℝ) ≤ p * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hp0.le (Nat.cast_nonneg n))
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : (k n : ℝ) ≤ (n : ℝ) := by
      calc (k n : ℝ) ≤ p * (n : ℝ) := hk_le
        _ ≤ 1 * (n : ℝ) := by gcongr
        _ = (n : ℝ) := one_mul _
    exact_mod_cast this
  have hnk_tendsto : Tendsto (fun n : ℕ ↦ n - k n) atTop atTop := by
    have hq_tendsto : Tendsto (fun n : ℕ ↦ q * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hq0 tendsto_natCast_atTop_atTop
    have hcast : Tendsto (fun n : ℕ ↦ ((n - k n : ℕ) : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_ hq_tendsto
      filter_upwards [eventually_ge_atTop 1, hk_le_n] with n hn hkn
      have hk_le : (k n : ℝ) ≤ p * (n : ℝ) :=
        Nat.floor_le (mul_nonneg hp0.le (Nat.cast_nonneg n))
      have hsub : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := by
        rw [Nat.cast_sub hkn]
      rw [hsub]
      have hq_eq : q = 1 - p := by linarith
      rw [hq_eq]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact tendsto_natCast_atTop_iff.mp hcast
  have hk_div : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
    have hreal : Tendsto (fun x : ℝ ↦ (⌊p * x⌋₊ : ℝ) / x) atTop (𝓝 p) :=
      tendsto_nat_floor_mul_div_atTop hp0.le
    simpa [k, Function.comp_def] using hreal.comp tendsto_natCast_atTop_atTop
  have hnk_div : Tendsto (fun n : ℕ ↦ (((n - k n : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 q) := by
    have hq_eq : q = 1 - p := by linarith
    rw [hq_eq]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hk_div
    have heq : (fun n : ℕ ↦ (((n - k n : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ ↦ (1 : ℝ) - (k n : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1, hk_le_n] with n hn hkn
      have hsub : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := by
        rw [Nat.cast_sub hkn]
      rw [hsub]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp
    exact Filter.Tendsto.congr' heq.symm h1
  have hineq : ∀ᶠ n : ℕ in atTop,
      aZ n / (n : ℝ) ≤
        ((k n : ℝ) / (n : ℝ)) * (aX (k n) / (k n : ℝ)) +
        (((n - k n : ℕ) : ℝ) / (n : ℝ)) *
          (aY (n - k n) / ((n - k n : ℕ) : ℝ)) := by
    filter_upwards [hk_ge_one, hk_le_n, hnk_tendsto.eventually (eventually_ge_atTop 1)]
      with n hk1 hkn hnk1
    set m : ℕ := k n
    set l : ℕ := n - k n
    have hm1 : 1 ≤ m := hk1
    have hl1 : 1 ≤ l := hnk1
    have hn1 : 1 ≤ n := by omega
    have hml_eq : m + l = n := by omega
    have hm_le : (m : ℝ) ≤ p * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hp0.le (Nat.cast_nonneg n))
    have hl_eq : (l : ℝ) = (n : ℝ) - (m : ℝ) := by
      dsimp [l]
      rw [Nat.cast_sub hkn]
    have hz_cond : ((m + l : ℕ) : ℝ) * z ≤ (m : ℝ) * x + (l : ℝ) * y := by
      rw [hml_eq, hl_eq, hz_def]
      have hdiff : (m : ℝ) * x + ((n : ℝ) - (m : ℝ)) * y - (n : ℝ) * (p * x + q * y)
          = (p * (n : ℝ) - (m : ℝ)) * (y - x) := by
        have hq1 : q = 1 - p := by linarith
        rw [hq1]
        ring
      have hprod : 0 ≤ (p * (n : ℝ) - (m : ℝ)) * (y - x) :=
        mul_nonneg (sub_nonneg.mpr hm_le) (sub_nonneg.mpr hxy)
      linarith
    have hprod := measure_le_sampleMean_mul_le (x := x) (y := y) (z := z) hξ hident hm1 hl1 hz_cond
    have hprod' : sampleMeanTailMeasure P ξ m x * sampleMeanTailMeasure P ξ l y ≤
        sampleMeanTailMeasure P ξ n z := by
      simpa [sampleMeanTailMeasure, hml_eq] using hprod
    have hposX : 0 < sampleMeanTailMeasure P ξ m x :=
      lt_of_lt_of_le (ENNReal.pow_pos hxpos m)
        (pow_le_measure_le_sampleMean hξ hident hm1 x)
    have hposY : 0 < sampleMeanTailMeasure P ξ l y :=
      lt_of_lt_of_le (ENNReal.pow_pos hypos l)
        (pow_le_measure_le_sampleMean hξ hident hl1 y)
    have hreal : (sampleMeanTailMeasure P ξ m x).toReal *
        (sampleMeanTailMeasure P ξ l y).toReal ≤
        (sampleMeanTailMeasure P ξ n z).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top P _) hprod'
    have hposX_real : 0 < (sampleMeanTailMeasure P ξ m x).toReal :=
      ENNReal.toReal_pos (ne_of_gt hposX) (measure_ne_top P _)
    have hposY_real : 0 < (sampleMeanTailMeasure P ξ l y).toReal :=
      ENNReal.toReal_pos (ne_of_gt hposY) (measure_ne_top P _)
    have hlog := Real.log_le_log (mul_pos hposX_real hposY_real) hreal
    rw [Real.log_mul hposX_real.ne' hposY_real.ne'] at hlog
    have hm0 : m ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have haZ_n : aZ n = -Real.log (sampleMeanTailMeasure P ξ n z).toReal := by
      simp [aZ, tailLogSequence, hn0]
    have haX_m : aX m = -Real.log (sampleMeanTailMeasure P ξ m x).toReal := by
      simp [aX, tailLogSequence, hm0]
    have haY_l : aY l = -Real.log (sampleMeanTailMeasure P ξ l y).toReal := by
      simp [aY, tailLogSequence, hl0]
    rw [haZ_n, haX_m, haY_l]
    have hX : (m : ℝ) / (n : ℝ) *
          (-Real.log (sampleMeanTailMeasure P ξ m x).toReal / (m : ℝ)) =
        -Real.log (sampleMeanTailMeasure P ξ m x).toReal / (n : ℝ) := by
      field_simp
    have hY : (l : ℝ) / (n : ℝ) *
          (-Real.log (sampleMeanTailMeasure P ξ l y).toReal / (l : ℝ)) =
        -Real.log (sampleMeanTailMeasure P ξ l y).toReal / (n : ℝ) := by
      field_simp
    rw [hX, hY, ← add_div, ← neg_add]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) hnpos.le
  have hcompX : Tendsto (fun n : ℕ ↦ aX (k n) / ((k n : ℕ) : ℝ)) atTop (𝓝 Lx) :=
    hlimX.comp hk_tendsto
  have hcompY : Tendsto (fun n : ℕ ↦ aY (n - k n) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 Ly) :=
    hlimY.comp hnk_tendsto
  have hrhs : Tendsto (fun n : ℕ ↦
      ((k n : ℝ) / (n : ℝ)) * (aX (k n) / (k n : ℝ)) +
      (((n - k n : ℕ) : ℝ) / (n : ℝ)) * (aY (n - k n) / ((n - k n : ℕ) : ℝ)))
      atTop (𝓝 (p * Lx + q * Ly)) :=
    (hk_div.mul hcompX).add (hnk_div.mul hcompY)
  exact le_of_tendsto_of_tendsto hlimZ hrhs hineq

private lemma tailRateLimit_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (x : ℝ) :
    0 ≤ (subadditive_tailLogSequence hξ hident x).lim := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hbdd := tailLogSequence_bddBelow (P := P) ξ x
  have hlim := (subadditive_tailLogSequence hξ hident x).tendsto_lim hbdd
  have hneg : Tendsto (fun n : ℕ ↦ -(tailLogSequence P ξ x n / (n : ℝ))) atTop
      (𝓝 (-(subadditive_tailLogSequence hξ hident x).lim)) := hlim.neg
  have hev : ∀ᶠ n : ℕ in atTop, -(tailLogSequence P ξ x n / (n : ℝ)) ≤ 0 :=
    eventually_atTop.2 ⟨1, fun n _ ↦ by
      have hdiv : 0 ≤ tailLogSequence P ξ x n / (n : ℝ) :=
        div_nonneg (tailLogSequence_nonneg (P := P) ξ x n) (Nat.cast_nonneg n)
      linarith⟩
  have h0 := le_of_tendsto hneg hev
  linarith

/-- [kallenberg2021], Lemma 24.1: for independent, identically distributed real variables there is a
function `h` with values in `[0, ∞]` such that (i) for every `x`,
`n⁻¹ log P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x}` tends to `-h x`, which is also its supremum over
`n ≥ 1`; (ii) `h` is nondecreasing and convex; (iii) `h x < ∞` iff `P {ξ 0 ≥ x} > 0`. By (i), `h` is
unique. Convexity is an inequality in `[0, ∞]`, with `0 · ∞ = 0`. -/
theorem exists_tendsto_log_measure_le_sampleMean {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) :
    ∃ h : ℝ → ℝ≥0∞,
      (∀ x, Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop (𝓝 (-(h x : EReal))) ∧
        (⨆ (n : ℕ) (_ : 1 ≤ n), (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) = -(h x : EReal)) ∧
      Monotone h ∧
      (∀ x y p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → h (p * x + q * y) ≤ ENNReal.ofReal p * h x + ENNReal.ofReal q * h y) ∧
      ∀ x, h x < ∞ ↔ 0 < P {ω | x ≤ ξ 0 ω} := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let L : ℝ → ℝ := fun x ↦ (subadditive_tailLogSequence hξ hident x).lim
  let h : ℝ → ℝ≥0∞ := fun x ↦
    if P {ω | x ≤ ξ 0 ω} = 0 then ⊤ else ENNReal.ofReal (L x)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx0 : P {ω | x ≤ ξ 0 ω} = 0
    · have hdeg := tendsto_and_iSup_tailLogSequence_of_eq_zero (P := P) hident (x := x) hx0
      have hh : h x = ⊤ := by simp [h, hx0]
      constructor
      · simpa [hh, sampleMeanTailMeasure] using hdeg.1
      · simpa [hh, sampleMeanTailMeasure] using hdeg.2
    · have hpos := tendsto_and_iSup_tailLogSequence_of_pos (P := P) hξ hident (x := x) hx0
      have hh : h x = ENNReal.ofReal (L x) := by simp [h, hx0]
      constructor
      · simpa [hh, L, sampleMeanTailMeasure] using hpos.1
      · simpa [hh, L, sampleMeanTailMeasure] using hpos.2
  · intro x y hxy
    by_cases hx0 : P {ω | x ≤ ξ 0 ω} = 0
    · have hy0 : P {ω | y ≤ ξ 0 ω} = 0 := by
        refine le_antisymm ?_ zero_le
        calc P {ω | y ≤ ξ 0 ω} ≤ P {ω | x ≤ ξ 0 ω} :=
              measure_mono fun ω hω ↦ hxy.trans hω
          _ = 0 := hx0
      simp [h, hx0, hy0]
    · by_cases hy0 : P {ω | y ≤ ξ 0 ω} = 0
      · have hhy : h y = ⊤ := by simp [h, hy0]
        rw [hhy]
        exact le_top
      · have hxpos : 0 < P {ω | x ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hx0)
        have hypos : 0 < P {ω | y ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hy0)
        have hLle : L x ≤ L y := by
          have hbX : BddBelow (Set.range fun n : ℕ ↦ tailLogSequence P ξ x n / (n : ℝ)) :=
            tailLogSequence_bddBelow (P := P) ξ x
          have hbY : BddBelow (Set.range fun n : ℕ ↦ tailLogSequence P ξ y n / (n : ℝ)) :=
            tailLogSequence_bddBelow (P := P) ξ y
          apply le_of_tendsto_of_tendsto'
            ((subadditive_tailLogSequence hξ hident x).tendsto_lim hbX)
            ((subadditive_tailLogSequence hξ hident y).tendsto_lim hbY)
          intro n
          by_cases hn0 : n = 0
          · simp [tailLogSequence, hn0]
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
            have hPxy : sampleMeanTailMeasure P ξ n y ≤ sampleMeanTailMeasure P ξ n x :=
              measure_mono fun ω hω ↦ hxy.trans hω
            have hpy_pos : 0 < sampleMeanTailMeasure P ξ n y :=
              lt_of_lt_of_le (ENNReal.pow_pos hypos n)
                (pow_le_measure_le_sampleMean hξ hident hn1 y)
            have hlog : Real.log (sampleMeanTailMeasure P ξ n y).toReal ≤
                Real.log (sampleMeanTailMeasure P ξ n x).toReal := by
              apply Real.log_le_log
                (ENNReal.toReal_pos (ne_of_gt hpy_pos) (measure_ne_top P _))
              exact ENNReal.toReal_mono (measure_ne_top P _) hPxy
            have hneg_log : -Real.log (sampleMeanTailMeasure P ξ n x).toReal ≤
                -Real.log (sampleMeanTailMeasure P ξ n y).toReal := neg_le_neg hlog
            simp only [tailLogSequence, hn0, ite_false]
            exact div_le_div_of_nonneg_right hneg_log (Nat.cast_nonneg n)
        have hhx : h x = ENNReal.ofReal (L x) := by simp [h, hx0]
        have hhy : h y = ENNReal.ofReal (L y) := by simp [h, hy0]
        rw [hhx, hhy]
        exact ENNReal.ofReal_le_ofReal hLle
  · intro x y p q hp hq hpq
    by_cases hp0' : p = 0
    · have hq1 : q = 1 := by linarith
      simp [hp0', hq1]
    by_cases hq0' : q = 0
    · have hp1 : p = 1 := by linarith
      simp [hq0', hp1]
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0')
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0')
    by_cases hx_top : h x = ⊤
    · rw [hx_top]
      have hofp : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      simp [ENNReal.mul_top hofp]
    by_cases hy_top : h y = ⊤
    · rw [hy_top]
      have hofq : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
      simp [ENNReal.mul_top hofq]
    have hx0 : P {ω | x ≤ ξ 0 ω} ≠ 0 := by
      intro h0
      exact hx_top (by simp [h, h0])
    have hy0 : P {ω | y ≤ ξ 0 ω} ≠ 0 := by
      intro h0
      exact hy_top (by simp [h, h0])
    let z := p * x + q * y
    have hz0 : P {ω | z ≤ ξ 0 ω} ≠ 0 := by
      have hposmax : 0 < P {ω | max x y ≤ ξ 0 ω} := by
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]
          exact lt_of_le_of_ne zero_le (Ne.symm hy0)
        · rw [max_eq_left hyx]
          exact lt_of_le_of_ne zero_le (Ne.symm hx0)
      have hle : max x y ≥ z := by
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]
          dsimp [z]
          calc p * x + q * y ≤ p * y + q * y := by gcongr
            _ = (p + q) * y := by ring
            _ = y := by rw [hpq, one_mul]
        · rw [max_eq_left hyx]
          dsimp [z]
          calc p * x + q * y ≤ p * x + q * x := by gcongr
            _ = (p + q) * x := by ring
            _ = x := by rw [hpq, one_mul]
      exact ne_of_gt (lt_of_lt_of_le hposmax (measure_mono fun ω hω ↦ hle.trans hω))
    have hhx : h x = ENNReal.ofReal (L x) := by simp [h, hx0]
    have hhy : h y = ENNReal.ofReal (L y) := by simp [h, hy0]
    have hhz : h z = ENNReal.ofReal (L z) := by simp [h, hz0]
    have hLconv : L z ≤ p * L x + q * L y := by
      rcases le_total x y with hxy | hyx
      · exact tailRateLimit_convex_le_of_le (z := z) hξ hident hp_pos hq_pos hpq hxy rfl hx0 hy0
      · have hconv := tailRateLimit_convex_le_of_le (x := y) (y := x) (p := q) (q := p) (z := z)
          hξ hident hq_pos hp_pos (by linarith) hyx (by dsimp [z]; ring) hy0 hx0
        linarith
    have hLx_nonneg : 0 ≤ L x := tailRateLimit_nonneg hξ hident x
    have hLy_nonneg : 0 ≤ L y := tailRateLimit_nonneg hξ hident y
    rw [hhz, hhx, hhy]
    calc ENNReal.ofReal (L z)
        ≤ ENNReal.ofReal (p * L x + q * L y) := ENNReal.ofReal_le_ofReal hLconv
      _ = ENNReal.ofReal (p * L x) + ENNReal.ofReal (q * L y) :=
          ENNReal.ofReal_add (mul_nonneg hp hLx_nonneg) (mul_nonneg hq hLy_nonneg)
      _ = ENNReal.ofReal p * ENNReal.ofReal (L x) + ENNReal.ofReal q * ENNReal.ofReal (L y) := by
          rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq]
  · intro x
    by_cases hx0 : P {ω | x ≤ ξ 0 ω} = 0
    · simp [h, hx0]
    · have hxpos : 0 < P {ω | x ≤ ξ 0 ω} := lt_of_le_of_ne zero_le (Ne.symm hx0)
      simp [h, hx0, hxpos, ENNReal.ofReal_lt_top]

end Kallenberg.Internal.LargeDeviations
