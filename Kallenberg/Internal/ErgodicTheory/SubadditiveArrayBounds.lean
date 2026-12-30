/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks

/-! # Auxiliary results

Checks of sub-additive arrays, finiteness of sup S_n/n, and the upper bound in 25.20.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.StationarySequences`.

* `ae_supAverage_lt_top`, `isStationarySubadditiveArray_sum`,
  `isStationarySubadditiveArray_of_identDistrib_succ`: checks of the definitions.
* `isStationaryProcess_block`, `ae_forall_le_sum_max_add_sum_max`,
  `exists_integrable_limsup_div_le`: the upper bound for sub-additive arrays, by the ergodic theorem
  for the truncated block sequences. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Checks of the definitions -/

/-- [kallenberg2021], before Proposition 25.10: for a stationary sequence of integrable variables,
`sup_n S_n / n` is almost surely finite. -/
theorem ae_supAverage_lt_top [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (hint : Integrable (ξ 0) P) :
    ∀ᵐ ω ∂P, supAverage ξ ω < ⊤ := by
  obtain ⟨Z, -, -, hZ, -⟩ := IsStationaryProcess.exists_tendsto_average hξ measurable_id hint
  filter_upwards [hZ] with ω hω
  obtain ⟨C, hC⟩ := hω.bddAbove_range
  refine lt_of_le_of_lt (iSup_le fun n ↦ EReal.coe_le_coe_iff.2 ?_) (EReal.coe_lt_top C)
  simpa using hC (Set.mem_range_self (n + 1))

/-- Check of `IsStationarySubadditiveArray`, [kallenberg2021], before Theorem 25.20: the sums
`η_{j+1} + ⋯ + η_k` of a stationary sequence satisfy the hypotheses (5) to (7). In Lean the sum is
over `j ≤ i < k`. -/
theorem isStationarySubadditiveArray_sum {η : ℕ → Ω → ℝ} (hη : IsStationaryProcess η P) :
    IsStationarySubadditiveArray (fun j k ω ↦ ∑ i ∈ Finset.Ico j k, η i ω) P where
  identDistrib_diagonal k _ := by
    have hf : Measurable fun (x : ℕ → ℝ) (j : ℕ) ↦ ∑ i ∈ Finset.Ico (j * k) ((j + 1) * k), x i :=
      Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
    convert (hη k).comp hf using 1
    · funext ω j
      change _ = ∑ i ∈ Finset.Ico (j * k) ((j + 1) * k), η (i + k) ω
      rw [Finset.sum_Ico_add' (fun i ↦ η i ω), ← Nat.succ_mul, ← Nat.succ_mul]
    · rfl
  identDistrib_row k _ := by
    have hf : Measurable fun (x : ℕ → ℝ) (n : ℕ) ↦ ∑ i ∈ Finset.Ico 0 (n + 1), x i :=
      Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
    convert (hη k).comp hf using 1
    · funext ω n
      change _ = ∑ i ∈ Finset.Ico 0 (n + 1), η (i + k) ω
      rw [Finset.sum_Ico_add' (fun i ↦ η i ω), zero_add, add_comm k]
    · rfl
  ae_le_add m n _ hmn := ae_of_all _ fun ω ↦ (Finset.sum_Ico_consecutive (fun i ↦ η i ω) m.zero_le hmn.le).ge

/-- The law of an array which is invariant under the simultaneous shift of the two indices by `1` is
invariant under the shift by `k`. -/
private theorem identDistrib_add_of_identDistrib_succ {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IdentDistrib (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ (q.1.1 + 1) (q.1.2 + 1) ω)
      (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ q.1.1 q.1.2 ω) P P) (k : ℕ) :
    IdentDistrib (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ (q.1.1 + k) (q.1.2 + k) ω)
      (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ q.1.1 q.1.2 ω) P P := by
  induction k with
  | zero => exact IdentDistrib.refl hξ.aemeasurable_snd
  | succ k ih =>
    have hσ : Measurable fun (x : {q : ℕ × ℕ // q.1 < q.2} → ℝ) (q : {q : ℕ × ℕ // q.1 < q.2}) ↦
        x ⟨(q.1.1 + 1, q.1.2 + 1), Nat.succ_lt_succ q.2⟩ :=
      Measurable.of_eval fun q ↦ measurable_pi_apply _
    convert (ih.comp hσ).trans hξ using 1
    funext ω q
    change _ = ξ (q.1.1 + 1 + k) (q.1.2 + 1 + k) ω
    rw [add_right_comm _ 1 k, add_right_comm _ 1 k]
    rfl

/-- Check of `IsStationarySubadditiveArray`, [kallenberg2021], before Theorem 25.20: a sub-additive
array whose law does not change under the simultaneous shift of the two indices satisfies the
hypotheses (5) to (7). -/
theorem isStationarySubadditiveArray_of_identDistrib_succ {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IdentDistrib (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ (q.1.1 + 1) (q.1.2 + 1) ω)
      (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ q.1.1 q.1.2 ω) P P)
    (hsub : ∀ m n, 0 < m → m < n → ∀ᵐ ω ∂P, ξ 0 n ω ≤ ξ 0 m ω + ξ m n ω) : IsStationarySubadditiveArray ξ P where
  identDistrib_diagonal k hk := by
    have hf : Measurable fun (x : {q : ℕ × ℕ // q.1 < q.2} → ℝ) (j : ℕ) ↦
        x ⟨(j * k, (j + 1) * k), Nat.mul_lt_mul_of_pos_right j.lt_succ_self hk⟩ :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    convert (identDistrib_add_of_identDistrib_succ hξ k).comp hf using 1
    · funext ω j
      change _ = ξ (j * k + k) ((j + 1) * k + k) ω
      rw [← Nat.succ_mul, ← Nat.succ_mul]
    · rfl
  identDistrib_row k _ := by
    have hf : Measurable fun (x : {q : ℕ × ℕ // q.1 < q.2} → ℝ) (n : ℕ) ↦ x ⟨(0, n + 1), n.succ_pos⟩ :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    convert (identDistrib_add_of_identDistrib_succ hξ k).comp hf using 1
    · funext ω n
      change _ = ξ (0 + k) (n + 1 + k) ω
      rw [zero_add, add_comm k]
    · rfl
  ae_le_add := hsub

/-! ### Blocks of a sub-additive array -/

section Blocks

variable {ξ : ℕ → ℕ → Ω → ℝ}

/-- [kallenberg2021], formula (5) of Chapter 25: for `k ≥ 1`, the sequence `ξ_{0,k}, ξ_{k,2k}, …` of
the blocks of length `k` of a sub-additive array is stationary. -/
theorem isStationaryProcess_block (hξ : IsStationarySubadditiveArray ξ P) {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryProcess (fun j ω ↦ ξ (j * k) ((j + 1) * k) ω) P :=
  isStationaryProcess_iff_identDistrib_succ.2 (hξ.identDistrib_diagonal k hk)

/-- The sequence `ξ_{0,1}, ξ_{1,2}, …` of the unit steps of a sub-additive array is stationary. -/
theorem isStationaryProcess_step (hξ : IsStationarySubadditiveArray ξ P) : IsStationaryProcess (fun i ω ↦ ξ i (i + 1) ω) P := by
  simpa only [mul_one] using isStationaryProcess_block hξ le_rfl

/-- The entries of the first row of a sub-additive array are almost everywhere measurable. -/
theorem aemeasurable_row (hξ : IsStationarySubadditiveArray ξ P) {n : ℕ} (hn : 1 ≤ n) : AEMeasurable (ξ 0 n) P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ((hξ.identDistrib_row 1 le_rfl).comp (measurable_pi_apply n)).aemeasurable_snd

/-- Step for [kallenberg2021], Theorem 25.20: almost surely, for all `k ≥ 1` and all `n ≥ k`, with
`q = ⌊n / k⌋`, the variable `ξ_{0,n}` is at most the sum of the first `q` blocks of length `k`,
truncated from below at any level `-K`, and of the positive parts of the unit steps from `q k` to
`n`. -/
theorem ae_forall_le_sum_max_add_sum_max (hξ : IsStationarySubadditiveArray ξ P) :
    ∀ᵐ ω ∂P, ∀ (n k : ℕ) (K : ℝ), 1 ≤ k → 1 ≤ n / k →
      ξ 0 n ω ≤ ∑ j ∈ Finset.range (n / k), max (ξ (j * k) ((j + 1) * k) ω) (-K) +
        ∑ i ∈ Finset.Ico (n / k * k) n, max (ξ i (i + 1) ω) 0 := by
  have h : ∀ᵐ ω ∂P, ∀ m n, 0 < m → m < n → ξ 0 n ω ≤ ξ 0 m ω + ξ m n ω := by
    simpa only [ae_all_iff] using hξ.ae_le_add
  filter_upwards [h] with ω hω n k K hk hq
  have hblock : ∀ q, 1 ≤ q → ξ 0 (q * k) ω ≤ ∑ j ∈ Finset.range q, max (ξ (j * k) ((j + 1) * k) ω) (-K) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      rw [Finset.sum_range_succ]
      exact (hω (q * k) ((q + 1) * k) (Nat.mul_pos hq hk) (Nat.mul_lt_mul_of_pos_right q.lt_succ_self hk)).trans
        (add_le_add ih (le_max_left _ _))
  have hstep : ∀ n', n / k * k ≤ n' → ξ 0 n' ω ≤ ξ 0 (n / k * k) ω + ∑ i ∈ Finset.Ico (n / k * k) n', max (ξ i (i + 1) ω) 0 := by
    intro n' hn'
    induction n', hn' using Nat.le_induction with
    | base => simp
    | succ n' hn' ih =>
      rw [Finset.sum_Ico_succ_top hn', ← add_assoc]
      exact (hω n' (n' + 1) ((Nat.mul_pos hq hk).trans_le hn') n'.lt_succ_self).trans (add_le_add ih (le_max_left _ _))
  exact (hstep n (Nat.div_mul_le_self n k)).trans (add_le_add_left (hblock _ hq) _)

/-- Almost surely, for all `n ≥ 1`, the variable `ξ_{0,n}` of a sub-additive array is at most the
sum of the positive parts of the first `n` unit steps. -/
theorem ae_forall_le_sum_max_zero (hξ : IsStationarySubadditiveArray ξ P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → ξ 0 n ω ≤ ∑ i ∈ Finset.range n, max (ξ i (i + 1) ω) 0 := by
  filter_upwards [ae_forall_le_sum_max_add_sum_max hξ] with ω hω n hn
  simpa using hω n 1 0 le_rfl (by simpa using hn)

/-- The positive parts of the unit steps of a sub-additive array with `E ξ_{0,1}⁺ < ∞` are
integrable. -/
theorem integrable_max_step (hξ : IsStationarySubadditiveArray ξ P) (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) (i : ℕ) :
    Integrable (fun ω ↦ max (ξ i (i + 1) ω) 0) P := by
  have h0 : Integrable (fun ω ↦ max (ξ 0 1 ω) 0) P := by
    have h : 0 ≤ᵐ[P] fun ω ↦ max (ξ 0 1 ω) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
    refine ⟨((aemeasurable_row hξ le_rfl).max aemeasurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h]
    simpa using hpos
  have h1 : IdentDistrib (fun ω ↦ ξ i (i + 1) ω) (ξ 0 1) P P :=
    IsStationaryProcess.identDistrib_apply_zero (isStationaryProcess_step hξ) i
  exact (h1.comp (measurable_id.max measurable_const)).integrable_iff.2 h0

/-- Step for [kallenberg2021], Theorem 25.20: `E ξ_{0,n}⁺ ≤ n E ξ_{0,1}⁺` for a sub-additive array
and `n ≥ 1`. -/
theorem lintegral_ofReal_row_le (hξ : IsStationarySubadditiveArray ξ P) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (ξ 0 n ω) ∂P ≤ n * ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P := by
  have h1 : ∀ i, IdentDistrib (fun ω ↦ ξ i (i + 1) ω) (ξ 0 1) P P :=
    IsStationaryProcess.identDistrib_apply_zero (isStationaryProcess_step hξ)
  calc ∫⁻ ω, ENNReal.ofReal (ξ 0 n ω) ∂P ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, ENNReal.ofReal (ξ i (i + 1) ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_forall_le_sum_max_zero hξ] with ω hω
        refine (ENNReal.ofReal_le_ofReal (hω n hn)).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_right _ _]
        simp
    _ = ∑ i ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (ξ i (i + 1) ω) ∂P :=
        lintegral_finsetSum' _ fun i _ ↦ (h1 i).aemeasurable_fst.ennreal_ofReal
    _ = ∑ i ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ ((h1 i).comp ENNReal.measurable_ofReal).lintegral_eq
    _ = n * ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The variables `ξ_{0,n}`, `n ≥ 1`, of a sub-additive array with `E ξ_{0,1}⁺ < ∞` are integrable
once truncated from below. -/
theorem integrable_max_row [IsFiniteMeasure P] (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) {n : ℕ} (hn : 1 ≤ n) (K : ℝ) : Integrable (fun ω ↦ max (ξ 0 n ω) (-K)) P := by
  have hm := aemeasurable_row hξ hn
  have h0 : Integrable (fun ω ↦ max (ξ 0 n ω) 0) P := by
    have h : 0 ≤ᵐ[P] fun ω ↦ max (ξ 0 n ω) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
    refine ⟨(hm.max aemeasurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h]
    simpa using (lintegral_ofReal_row_le hξ hn).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hpos)
  refine (h0.add (integrable_const |K|)).mono' (hm.max aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 := le_max_left (ξ 0 n ω) 0
  have h2 := le_max_right (ξ 0 n ω) 0
  have h3 := neg_abs_le K
  have h4 := le_abs_self K
  simp only [Pi.add_apply, Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, max_le ?_ ?_⟩
  · linarith [le_max_right (ξ 0 n ω) (-K)]
  · linarith [abs_nonneg K]
  · linarith

/-- Step for [kallenberg2021], Theorem 25.20, the upper bound: let the sub-additive array `ξ`
satisfy `E ξ_{0,1}⁺ < ∞`. For `k ≥ 1` and every real `K` there is an integrable `Z` with mean
`k⁻¹ E (ξ_{0,k} ∨ (-K))`, such that almost surely `limsup ξ_{0,n} / n ≤ Z`. If the sequence of the
blocks of length `k` is ergodic, then `Z` is almost surely equal to its mean. -/
theorem exists_integrable_limsup_div_le [IsProbabilityMeasure P] (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) {k : ℕ} (hk : 1 ≤ k) (K : ℝ) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧ ∫ ω, Z ω ∂P = (k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-K) ∂P ∧
      (∀ᵐ ω ∂P, limsup (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop ≤ (Z ω : EReal)) ∧
      (Ergodic (shiftPath 1) (P.map fun ω (j : ℕ) ↦ ξ (j * k) ((j + 1) * k) ω) →
        Z =ᵐ[P] fun _ ↦ (k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-K) ∂P) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨W, hWi, hWm, hW, -, hWe⟩ := IsStationaryProcess.exists_tendsto_average (isStationaryProcess_block hξ hk)
    (g := fun x ↦ max x (-K)) (measurable_id.max measurable_const) (by simpa using integrable_max_row hξ hpos hk K)
  obtain ⟨V, -, -, hV, -⟩ := IsStationaryProcess.exists_tendsto_average (isStationaryProcess_step hξ)
    (g := fun x ↦ max x 0) (measurable_id.max measurable_const) (integrable_max_step hξ hpos 0)
  simp only [zero_mul, zero_add, one_mul] at hWm hWe
  refine ⟨fun ω ↦ (k : ℝ)⁻¹ * W ω, hWi.const_mul _, by rw [integral_const_mul, hWm], ?_, fun he ↦ ?_⟩
  · -- the ratios `⌊n / k⌋ / n` and `⌊n / k⌋ k / n`
    have hq : Tendsto (fun n : ℕ ↦ n / k) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
    have hqk : Tendsto (fun n : ℕ ↦ n / k * k) atTop atTop := hq.atTop_mul_const' (by omega)
    have hr1 : Tendsto (fun n : ℕ ↦ ((n / k * k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h := (tendsto_mod_div_atTop_nhds_zero_nat (show 0 < k by omega)).const_sub 1
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h1 : ((n / k * k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) = n := by
        rw [← Nat.cast_add, Nat.div_add_mod']
      rw [eq_div_iff hn0, sub_mul, div_mul_cancel₀ _ hn0]
      linarith
    have hr : Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (k : ℝ)⁻¹) := by
      have h := hr1.mul_const (k : ℝ)⁻¹
      rw [one_mul] at h
      refine h.congr fun n ↦ ?_
      rw [Nat.cast_mul]
      field_simp
    filter_upwards [hW, hV, ae_forall_le_sum_max_add_sum_max hξ] with ω hWω hVω hle
    have hlim := (hr.mul (hWω.comp hq)).add (hVω.sub (hr1.mul (hVω.comp hqk)))
    rw [one_mul, sub_self, add_zero] at hlim
    have hlim' := (continuous_coe_real_ereal.tendsto _).comp hlim
    rw [← hlim'.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hq1 : 1 ≤ n / k := (Nat.one_le_div_iff (by omega)).2 hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hq0 : ((n / k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hqk0 : ((n / k * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hq1 hk).ne'
    refine EReal.coe_le_coe_iff.2 ((div_le_div_of_nonneg_right (hle n k K hk hq1) hn0.le).trans_eq ?_)
    rw [Finset.sum_Ico_eq_sub _ (Nat.div_mul_le_self n k)]
    simp only [Function.comp_apply]
    have h1 : ((n / k : ℕ) : ℝ) / n * ((n / k : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hq0, one_div]
    have h2 : ((n / k * k : ℕ) : ℝ) / n * ((n / k * k : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hqk0, one_div]
    rw [← mul_assoc, ← mul_assoc, h1, h2]
    ring
  · filter_upwards [hWe he] with ω hω
    rw [hω]

end Blocks

end Kallenberg.Internal.ErgodicTheory
