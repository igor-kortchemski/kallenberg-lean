/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.ExponentialCoefficientBounds
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # The norm comparison for p = 1, and uniform integrability

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.NormComparison`. The two
inequalities for `p = 1` come from a pathwise inequality for the values of a stopped martingale
along dyadic partitions, where the martingale transforms have mean `0`. The limit is taken by
Fatou's lemma, and, for the first inequality, after a truncation of the square root of the sum of
squares. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus PathwiseDavis

/-! ### Deterministic lemmas -/

section Deterministic

/-- The sum of the squared increments of a sequence bounded by `b` before the index where `p` stops,
and constant afterwards, is controlled by a constant, a multiple of the supremum `G`, and a
transform with bounded coefficients. -/
private lemma sum_sq_before_le {x : ℕ → ℝ} {p : ℕ → Prop} [DecidablePred p] {b G : ℝ} (hp : ∀ i, p (i + 1) → p i)
    (hb : ∀ i, p i → |x i| ≤ b) (hG : ∀ i, |x i| ≤ G) (hb0 : 0 ≤ b) (hG0 : 0 ≤ G) (N : ℕ) :
    ∑ i ∈ Finset.range N, (if p (i + 1) then (x (i + 1) - x i) ^ 2 else 0) +
      2 * ∑ i ∈ Finset.range N, (if p i then x i else 0) * (x (i + 1) - x i) ≤ b ^ 2 + 4 * b * G := by
  have key : ∑ i ∈ Finset.range N, (if p (i + 1) then (x (i + 1) - x i) ^ 2 else 0) +
      2 * ∑ i ∈ Finset.range N, (if p i then x i else 0) * (x (i + 1) - x i) ≤ if p N then x N ^ 2 else b ^ 2 + 4 * b * G := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      split_ifs <;> positivity
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases h1 : p (N + 1)
      · have h0 := hp N h1
        simp only [h1, h0, ite_true] at ih ⊢
        nlinarith
      · by_cases h0 : p N
        · simp only [h1, h0, ite_true, ite_false] at ih ⊢
          have h2 : x N ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 (hb N h0)).1 (abs_le.1 (hb N h0)).2
          have h3 : |x (N + 1) - x N| ≤ 2 * G := (abs_sub _ _).trans (by linarith [hG N, hG (N + 1)])
          have h4 : x N * (x (N + 1) - x N) ≤ b * (2 * G) :=
            (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul (hb N h0) h3 (abs_nonneg _) hb0))
          linarith
        · simp only [h1, h0, ite_false, zero_mul, add_zero] at ih ⊢
          exact ih
  refine key.trans ?_
  split_ifs with h
  · have h2 : x N ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 (hb N h)).1 (abs_le.1 (hb N h)).2
    nlinarith [mul_nonneg hb0 hG0]
  · exact le_rfl

/-- The squared increments from the index where `p` stops: there is one such increment only. -/
private lemma sum_sq_after_le {x : ℕ → ℝ} {p : ℕ → Prop} [DecidablePred p] {G : ℝ} (hp : ∀ i, p (i + 1) → p i)
    (hc : ∀ i, ¬ p i → x (i + 1) = x i) (hG : ∀ i, |x i| ≤ G) (N : ℕ) :
    ∑ i ∈ Finset.range N, (if p (i + 1) then 0 else (x (i + 1) - x i) ^ 2) ≤ 4 * G ^ 2 := by
  have key : ∑ i ∈ Finset.range N, (if p (i + 1) then 0 else (x (i + 1) - x i) ^ 2) ≤ if p N then 0 else 4 * G ^ 2 := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      split_ifs <;> positivity
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases h1 : p (N + 1)
      · have h0 := hp N h1
        simp only [h1, h0, ite_true, add_zero] at ih ⊢
        exact ih
      · by_cases h0 : p N
        · simp only [h1, h0, ite_true, ite_false] at ih ⊢
          have h3 : |x (N + 1) - x N| ≤ 2 * G := (abs_sub _ _).trans (by linarith [hG N, hG (N + 1)])
          have h4 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
          nlinarith
        · simp only [h1, h0, ite_false] at ih ⊢
          rw [hc N h0, sub_self]
          simpa using ih
  refine key.trans ?_
  split_ifs <;> [positivity; exact le_rfl]

/-- Truncation of a square root. -/
private lemma sqrt_le_min_add {S T G a : ℝ} (hT : 0 ≤ T) (hG : 0 ≤ G) (ha : 0 < a) (h : S ≤ T + 4 * G ^ 2) :
    √S ≤ min √S (a + 2 * G) + T / a := by
  have h1 : √S ≤ √T + 2 * G := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
    nlinarith [Real.sq_sqrt hT, mul_nonneg (Real.sqrt_nonneg T) hG]
  have h2 : √T ≤ a + T / a := by
    have h3 : T / a * a = T := div_mul_cancel₀ T ha.ne'
    have h4 := Real.sq_sqrt hT
    by_contra! h5
    nlinarith [mul_lt_mul_of_pos_right h5 ha, sq_nonneg (√T - a), Real.sqrt_nonneg T, sq_nonneg √T]
  have h3 : 0 ≤ T / a := by positivity
  rcases min_cases √S (a + 2 * G) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> linarith

/-- Every time `s ≤ t` has a point of the dyadic partition of `[0, t]` just after it. -/
private lemma exists_dyadicPartition_ge {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    ∃ k ≤ 2 ^ n, s ≤ dyadicPartition t n k ∧ dyadicPartition t n k ≤ s + t / 2 ^ n := by
  classical
  have hex : ∃ k, s ≤ dyadicPartition t n k := ⟨2 ^ n, by rwa [dyadicPartition_top]⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (by rwa [dyadicPartition_top]), Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
  · rw [h, dyadicPartition_zero]
    exact zero_le
  · have h1 : dyadicPartition t n (Nat.find hex).pred < s := not_le.1 (Nat.find_min hex (by omega))
    have h2 := dyadicPartition_sub_succ t n (Nat.find hex).pred
    rw [← Nat.succ_eq_add_one, ← h] at h2
    exact (tsub_le_iff_left.1 h2.le).trans (add_le_add h1.le le_rfl)

/-- For a right-continuous path, the supremum on `[0, t]` is at most the lower limit of the maxima
along dyadic partitions. -/
private lemma iSup_enorm_le_liminf_pathMax {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (t : ℝ≥0) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    ⨆ s ≤ t, ‖x s‖ₑ ≤ liminf (fun j ↦ ENNReal.ofReal (pathMax (fun k ↦ x (dyadicPartition t (v j) k)) (2 ^ v j))) atTop := by
  refine iSup₂_le fun s hs ↦ ?_
  choose k hk h1 h2 using fun j ↦ exists_dyadicPartition_ge hs (v j)
  have h3 : Tendsto (fun j ↦ dyadicPartition t (v j) (k j)) atTop (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h1 h2, .of_forall h1⟩
    simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := s)).add ((tendsto_dyadicPartition_width t).comp hv)
  have h4 : Tendsto (fun j ↦ ‖x (dyadicPartition t (v j) (k j))‖ₑ) atTop (𝓝 ‖x s‖ₑ) :=
    (continuous_enorm.tendsto _).comp ((continuousWithinAt_Ioi_iff_Ici.1 (hx s)).tendsto.comp h3)
  rw [← h4.liminf_eq]
  refine liminf_le_liminf (.of_forall fun j ↦ ?_)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_le_pathMax (x := fun k ↦ x (dyadicPartition t (v j) k)) (hk j))

end Deterministic

/-! ### Transforms along a partition -/

section Transform

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A martingale transform with bounded coefficients is integrable, with mean `0`. -/
private lemma integrable_and_integral_transform_eq_zero {L : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P) {s : ℕ → ℝ≥0} (hs : ∀ k, s k ≤ s (k + 1))
    {h : ℕ → Ω → ℝ} (hh : ∀ k, Measurable[𝓕 (s k)] (h k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |h k ω| ≤ C) (N : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range N, h k ω * (L (s (k + 1)) ω - L (s k) ω)) P ∧
      ∫ ω, ∑ k ∈ Finset.range N, h k ω * (L (s (k + 1)) ω - L (s k) ω) ∂P = 0 := by
  have hD (k : ℕ) : Integrable (L (s (k + 1)) - L (s k)) P := (hL.integrable _).sub (hL.integrable _)
  have hi (k : ℕ) : Integrable (h k * (L (s (k + 1)) - L (s k))) P :=
    (hD k).bdd_mul ((hh k).mono (𝓕.le _) le_rfl).aestronglyMeasurable (hC k)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hi k, ?_⟩
  refine (integral_finsetSum _ fun k _ ↦ hi k).trans (Finset.sum_eq_zero fun k _ ↦ ?_)
  have h1 : P[L (s (k + 1)) - L (s k) | 𝓕 (s k)] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hL.integrable (s (k + 1))) (hL.integrable (s k)) (𝓕 (s k)), hL.condExp_ae_eq (hs k),
      hL.condExp_ae_eq (le_refl (s k))] with ω h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, sub_self, Pi.zero_apply]
  have h2 : P[h k * (L (s (k + 1)) - L (s k)) | 𝓕 (s k)] =ᵐ[P] 0 := by
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (𝓕.le (s k)) (hh k).stronglyMeasurable (hD k) C (hC k), h1] with ω h3 h4
    rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]
  calc ∫ ω, h k ω * (L (s (k + 1)) ω - L (s k) ω) ∂P = ∫ ω, (P[h k * (L (s (k + 1)) - L (s k)) | 𝓕 (s k)]) ω ∂P :=
        (integral_condExp (𝓕.le (s k))).symm
    _ = 0 := by rw [integral_congr_ae h2]; simp

/-- The weight of the pathwise inequality at the index `n` depends on the first `n + 1` values only.
-/
private lemma measurable_pathWeight {m' : MeasurableSpace Ω} {x : ℕ → Ω → ℝ} {n : ℕ} (hx : ∀ k ≤ n, Measurable[m'] (x k)) :
    Measurable[m'] fun ω ↦ pathWeight (fun k ↦ x k ω) n := by
  have hq : Measurable[m'] fun ω ↦ pathQuadSum (fun k ↦ x k ω) n :=
    ((hx 0 (Nat.zero_le n)).pow_const 2).add (Finset.measurable_fun_sum _ fun k hk ↦
      ((hx _ (Finset.mem_range.1 hk)).sub (hx _ (Finset.mem_range.1 hk).le)).pow_const 2)
  have hm : Measurable[m'] fun ω ↦ pathMax (fun k ↦ x k ω) n :=
    Finset.measurable_range_sup'' (f := fun k ω ↦ |x k ω|) fun k hk ↦ continuous_abs.measurable.comp (hx k hk)
  have ht : Measurable[m'] fun ω ↦ pathTotal (fun k ↦ x k ω) n := (hq.add (hm.pow_const 2)).sqrt
  exact Measurable.ite (ht (measurableSet_singleton 0)) measurable_const ((hx n le_rfl).div ht)

end Transform

/-! ### The two inequalities for a martingale with an integrable supremum -/

section Core

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- An integrable supremum is a real dominating variable. -/
private lemma toReal_totalSup_spec {L : ℝ≥0 → Ω → ℝ} (hL : ∀ t, AEMeasurable (L t) P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω)
    (hsup : ∫⁻ ω, totalSup L ω ∂P < ∞) :
    Integrable (fun ω ↦ (totalSup L ω).toReal) P ∧ (∀ᵐ ω ∂P, ∀ t, |L t ω| ≤ (totalSup L ω).toReal) ∧
      ENNReal.ofReal (∫ ω, (totalSup L ω).toReal ∂P) = ∫⁻ ω, totalSup L ω ∂P := by
  have hm := aemeasurable_totalSup L hL hrc
  have hfin := ae_lt_top' hm hsup.ne
  have hi := integrable_toReal_of_lintegral_ne_top hm hsup.ne
  refine ⟨hi, ?_, ?_⟩
  · filter_upwards [hfin] with ω hω t
    have h1 := ENNReal.toReal_mono hω.ne (le_iSup (fun s ↦ ‖L s ω‖ₑ) t)
    rwa [toReal_enorm, Real.norm_eq_abs] at h1
  · rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hfin.mono fun ω hω ↦ ENNReal.ofReal_toReal hω.ne)

/-- The sum of the squared increments of `L` along the `n`-th dyadic partition of `[0, t]`. -/
private noncomputable def dyadicSquareSum (L : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (L (dyadicPartition t n (k + 1)) ω - L (dyadicPartition t n k) ω) ^ 2

omit [IsProbabilityMeasure P] in
private lemma measurable_dyadicSquareSum {L : ℝ≥0 → Ω → ℝ} (hL : ∀ t, Measurable (L t)) (t : ℝ≥0) (n : ℕ) :
    Measurable (dyadicSquareSum L t n) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ ((hL _).sub (hL _)).pow_const 2

private lemma pathQuadSum_dyadic_eq {L : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : L 0 ω = 0) (t : ℝ≥0) (n : ℕ) :
    pathQuadSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n) = dyadicSquareSum L t n ω := by
  simp only [pathQuadSum, dyadicSquareSum, dyadicPartition_zero, h0]
  ring

private lemma exists_subseq_dyadicSquareSum [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {L Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P L L Q) (t : ℝ≥0) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ ω ∂P, Tendsto (fun j ↦ dyadicSquareSum L t (v j) ω) atTop (𝓝 (Q t ω)) := by
  obtain ⟨v, hv, h⟩ := (tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 hQ (t := t) (κ := fun n ↦ 2 ^ n)
    (s := dyadicPartition t) (dyadicPartition_zero t) (dyadicPartition_top t) (fun n k _ ↦ dyadicPartition_mono t n k.le_succ)
    (tendsto_dyadicPartition_mesh t)).exists_seq_tendsto_ae
  refine ⟨v, hv, h.mono fun ω hω ↦ ?_⟩
  simpa only [dyadicSquareSum, sq] using hω

/-- The transform of the pathwise inequality along a dyadic partition is integrable, with mean `0`.
-/
private lemma integrable_and_integral_pathWeightedSum {L : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P)
    (hw : ∀ (x : ℕ → ℝ) (n : ℕ), |pathWeight x n| ≤ 1) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n)) P ∧
      ∫ ω, pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n) ∂P = 0 :=
  integrable_and_integral_transform_eq_zero hL (fun k ↦ dyadicPartition_mono t n k.le_succ)
    (h := fun k ω ↦ pathWeight (fun i ↦ L (dyadicPartition t n i) ω) k)
    (fun _ ↦ measurable_pathWeight (x := fun i ω ↦ L (dyadicPartition t n i) ω) fun _ hi ↦
      (hL.stronglyMeasurable _).measurable.mono (𝓕.mono (dyadicPartition_mono t n hi)) le_rfl)
    (C := 1) (fun k ↦ .of_forall fun _ ↦ hw _ k) (2 ^ n)

/-- The second inequality on `[0, t]`: `E [L]_t^{1/2} ≤ C E L*`. -/
private lemma lintegral_sqrt_le_totalSup [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ} (hC : 0 < C)
    (hw : ∀ (x : ℕ → ℝ) (n : ℕ), |pathWeight x n| ≤ 1)
    (hd : ∀ (x : ℕ → ℝ) (N : ℕ), √(pathQuadSum x N) ≤ C * pathMax x N - pathWeightedSum x N)
    {L Q : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω) (h0 : ∀ᵐ ω ∂P, L 0 ω = 0)
    (hQ : IsOptionalCovariation 𝓕 P L L Q) (hsup : ∫⁻ ω, totalSup L ω ∂P < ∞) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, totalSup L ω ∂P := by
  have hLm (t : ℝ≥0) : Measurable (L t) := (hL.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  obtain ⟨hGi, hG, hGe⟩ := toReal_totalSup_spec (fun t ↦ (hLm t).aemeasurable) hrc hsup
  have hn (n : ℕ) : ∫⁻ ω, ENNReal.ofReal √(dyadicSquareSum L t n ω) ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, totalSup L ω ∂P := by
    obtain ⟨hHi, hH0⟩ := integrable_and_integral_pathWeightedSum hL hw t n
    have h1 : ∀ᵐ ω ∂P, √(dyadicSquareSum L t n ω) ≤
        C * (totalSup L ω).toReal - pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n) := by
      filter_upwards [hG, h0] with ω h2 h3
      rw [← pathQuadSum_dyadic_eq h3]
      refine (hd _ _).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (pathMax_le_of_forall fun k _ ↦ h2 _) hC.le) _)
    have h2 := (hGi.const_mul C).sub hHi
    calc ∫⁻ ω, ENNReal.ofReal √(dyadicSquareSum L t n ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (C * (totalSup L ω).toReal - pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n)) ∂P :=
          lintegral_mono_ae (h1.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (∫ ω, (C * (totalSup L ω).toReal - pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal h2 (h1.mono fun ω h ↦ (Real.sqrt_nonneg _).trans h)).symm
      _ = ENNReal.ofReal C * ∫⁻ ω, totalSup L ω ∂P := by
          rw [integral_sub (hGi.const_mul C) hHi, hH0, sub_zero, integral_const_mul, ENNReal.ofReal_mul hC.le, hGe]
  obtain ⟨v, -, hv⟩ := exists_subseq_dyadicSquareSum h𝓕 hQ t
  calc ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P
      = ∫⁻ ω, liminf (fun j ↦ ENNReal.ofReal √(dyadicSquareSum L t (v j) ω)) atTop ∂P := by
        refine lintegral_congr_ae (hv.mono fun ω h ↦ ?_)
        exact ((ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto _).comp h)).liminf_eq).symm
    _ ≤ liminf (fun j ↦ ∫⁻ ω, ENNReal.ofReal √(dyadicSquareSum L t (v j) ω) ∂P) atTop :=
        lintegral_liminf_le' fun j ↦ (measurable_dyadicSquareSum hLm t (v j)).sqrt.ennreal_ofReal.aemeasurable
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal C * ∫⁻ ω, totalSup L ω ∂P) atTop := liminf_le_liminf (.of_forall fun j ↦ hn (v j))
    _ = _ := liminf_const _

/-- The maximum along a dyadic partition, for a martingale bounded by `b` before an optional time
`σ` and constant after `σ`: the square root of the sum of squares is truncated at the level
`a + 2 L*`. -/
private lemma lintegral_pathMax_le {C D : ℝ} (hC : 0 < C)
    (hw : ∀ (x : ℕ → ℝ) (n : ℕ), |pathWeight x n| ≤ 1)
    (hd : ∀ (x : ℕ → ℝ) (N : ℕ), pathMax x N ≤ C * √(pathQuadSum x N) + D * pathWeightedSum x N)
    {L : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω) (h0 : ∀ᵐ ω ∂P, L 0 ω = 0)
    (hsup : ∫⁻ ω, totalSup L ω ∂P < ∞) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < σ ω → |L s ω| ≤ b)
    (hc : ∀ᵐ ω ∂P, ∀ s u : ℝ≥0, σ ω ≤ s → s ≤ u → L u ω = L s ω) (t : ℝ≥0) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (pathMax (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n)) ∂P ≤
      ENNReal.ofReal (C * ∫ ω, min √(dyadicSquareSum L t n ω) (a + 2 * (totalSup L ω).toReal) ∂P +
        C * (b ^ 2 + 4 * b * ∫ ω, (totalSup L ω).toReal ∂P) / a) := by
  classical
  have hLm (t : ℝ≥0) : Measurable (L t) := (hL.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  obtain ⟨hGi, hG, -⟩ := toReal_totalSup_spec (fun t ↦ (hLm t).aemeasurable) hrc hsup
  obtain ⟨hHi, hH0⟩ := integrable_and_integral_pathWeightedSum hL hw t n
  obtain ⟨hAi, hA0⟩ := integrable_and_integral_transform_eq_zero hL (fun k ↦ dyadicPartition_mono t n k.le_succ)
    (h := fun k ω ↦ if (dyadicPartition t n k : WithTop ℝ≥0) < σ ω then L (dyadicPartition t n k) ω else 0)
    (fun k ↦ Measurable.ite (by simpa only [Set.compl_ofPred, not_le] using (hσ (dyadicPartition t n k)).compl)
      (hL.stronglyMeasurable _).measurable measurable_const) (C := b) (fun k ↦ hb.mono fun ω h ↦ by
        split_ifs with h1
        · exact h _ h1
        · rwa [abs_zero]) (2 ^ n)
  set H : Ω → ℝ := fun ω ↦ pathWeightedSum (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n) with hHdef
  set A : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
    (if (dyadicPartition t n k : WithTop ℝ≥0) < σ ω then L (dyadicPartition t n k) ω else 0) *
      (L (dyadicPartition t n (k + 1)) ω - L (dyadicPartition t n k) ω) with hAdef
  set G : Ω → ℝ := fun ω ↦ (totalSup L ω).toReal with hGdef
  set R : Ω → ℝ := fun ω ↦ min √(dyadicSquareSum L t n ω) (a + 2 * G ω) with hRdef
  have hG0 (ω : Ω) : 0 ≤ G ω := ENNReal.toReal_nonneg
  have hBi : Integrable (fun ω ↦ a + 2 * G ω) P := (integrable_const a).add (hGi.const_mul 2)
  have hRi : Integrable R P := by
    refine hBi.mono' ((measurable_dyadicSquareSum hLm t n).sqrt.aestronglyMeasurable.inf hBi.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ R ω := le_min (Real.sqrt_nonneg _) (by linarith [hG0 ω])
    rw [Real.norm_of_nonneg h1]
    exact min_le_right _ _
  have h1 : ∀ᵐ ω ∂P, pathMax (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n) ≤
      C * R ω + C / a * (b ^ 2 + 4 * b * G ω - 2 * A ω) + D * H ω := by
    filter_upwards [hG, h0, hb, hc] with ω h2 h3 h4 h5
    have hp (i : ℕ) (h : (dyadicPartition t n (i + 1) : WithTop ℝ≥0) < σ ω) : (dyadicPartition t n i : WithTop ℝ≥0) < σ ω :=
      (WithTop.coe_le_coe.2 (dyadicPartition_mono t n i.le_succ)).trans_lt h
    have h6 := sum_sq_before_le (x := fun k ↦ L (dyadicPartition t n k) ω) hp (fun i h ↦ h4 _ h) (fun i ↦ h2 _) hb0 (hG0 ω) (2 ^ n)
    have h7 := sum_sq_after_le (x := fun k ↦ L (dyadicPartition t n k) ω) hp
      (fun i h ↦ h5 _ _ (not_lt.1 h) (dyadicPartition_mono t n i.le_succ)) (fun i ↦ h2 _) (2 ^ n)
    set T : ℝ := ∑ i ∈ Finset.range (2 ^ n), (if (dyadicPartition t n (i + 1) : WithTop ℝ≥0) < σ ω then
      (L (dyadicPartition t n (i + 1)) ω - L (dyadicPartition t n i) ω) ^ 2 else 0) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    have h8 : dyadicSquareSum L t n ω ≤ T + 4 * G ω ^ 2 := by
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl h7)
      rw [hT, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have h9 := sqrt_le_min_add hT0 (hG0 ω) ha h8
    have h10 : T ≤ b ^ 2 + 4 * b * G ω - 2 * A ω := by linarith
    have h11 := hd (fun k ↦ L (dyadicPartition t n k) ω) (2 ^ n)
    rw [pathQuadSum_dyadic_eq h3] at h11
    have h12 : C * √(dyadicSquareSum L t n ω) ≤ C * (R ω + (b ^ 2 + 4 * b * G ω - 2 * A ω) / a) :=
      mul_le_mul_of_nonneg_left (h9.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h10 ha.le))) hC.le
    refine h11.trans ((add_le_add h12 le_rfl).trans (le_of_eq ?_))
    ring
  have i1 : Integrable (fun ω ↦ b ^ 2 + 4 * b * G ω) P := (integrable_const _).add (hGi.const_mul _)
  have i2 : Integrable (fun ω ↦ b ^ 2 + 4 * b * G ω - 2 * A ω) P := i1.sub (hAi.const_mul 2)
  have i3 : Integrable (fun ω ↦ C * R ω + C / a * (b ^ 2 + 4 * b * G ω - 2 * A ω)) P := (hRi.const_mul C).add (i2.const_mul _)
  have i4 : Integrable (fun ω ↦ C * R ω + C / a * (b ^ 2 + 4 * b * G ω - 2 * A ω) + D * H ω) P := i3.add (hHi.const_mul D)
  have hint : ∫ ω, (C * R ω + C / a * (b ^ 2 + 4 * b * G ω - 2 * A ω) + D * H ω) ∂P =
      C * ∫ ω, R ω ∂P + C * (b ^ 2 + 4 * b * ∫ ω, G ω ∂P) / a := by
    rw [integral_add i3 (hHi.const_mul D), integral_add (hRi.const_mul C) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub i1 (hAi.const_mul 2), integral_add (integrable_const _) (hGi.const_mul _), integral_const_mul,
      integral_const_mul, hA0, hH0, integral_const, probReal_univ, one_smul]
    ring
  rw [← hint, ofReal_integral_eq_lintegral_ofReal i4 (h1.mono fun ω h ↦
    ((abs_nonneg _).trans (abs_le_pathMax (x := fun k ↦ L (dyadicPartition t n k) ω) (Nat.zero_le _))).trans h)]
  exact lintegral_mono_ae (h1.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)

/-- The first inequality on `[0, t]`, for a martingale bounded by `b` before an optional time `σ`
and constant after `σ`: `E L*_t ≤ C E [L]_t^{1/2}`. -/
private lemma lintegral_runningSup_le_sqrt [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {C D : ℝ} (hC : 0 < C)
    (hw : ∀ (x : ℕ → ℝ) (n : ℕ), |pathWeight x n| ≤ 1)
    (hd : ∀ (x : ℕ → ℝ) (N : ℕ), pathMax x N ≤ C * √(pathQuadSum x N) + D * pathWeightedSum x N)
    {L Q : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω) (h0 : ∀ᵐ ω ∂P, L 0 ω = 0)
    (hQ : IsOptionalCovariation 𝓕 P L L Q) (hsup : ∫⁻ ω, totalSup L ω ∂P < ∞) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < σ ω → |L s ω| ≤ b)
    (hc : ∀ᵐ ω ∂P, ∀ s u : ℝ≥0, σ ω ≤ s → s ≤ u → L u ω = L s ω) (t : ℝ≥0) :
    ∫⁻ ω, runningSup L t ω ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P := by
  have hLm (t : ℝ≥0) : Measurable (L t) := (hL.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  obtain ⟨hGi, -, -⟩ := toReal_totalSup_spec (fun t ↦ (hLm t).aemeasurable) hrc hsup
  obtain ⟨v, hv, hvQ⟩ := exists_subseq_dyadicSquareSum h𝓕 hQ t
  set K : ℝ := C * (b ^ 2 + 4 * b * ∫ ω, (totalSup L ω).toReal ∂P) with hK
  have key (a : ℝ) (ha : 0 < a) :
      ∫⁻ ω, runningSup L t ω ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P + ENNReal.ofReal (K / a) := by
    have hBi : Integrable (fun ω ↦ a + 2 * (totalSup L ω).toReal) P := (integrable_const a).add (hGi.const_mul 2)
    have hnn (x : ℝ) (ω : Ω) : 0 ≤ min √x (a + 2 * (totalSup L ω).toReal) :=
      le_min (Real.sqrt_nonneg _) (by linarith [ENNReal.toReal_nonneg (a := totalSup L ω)])
    have hmin (j : ℕ) : AEStronglyMeasurable (fun ω ↦ min √(dyadicSquareSum L t (v j) ω) (a + 2 * (totalSup L ω).toReal)) P :=
      (measurable_dyadicSquareSum hLm t (v j)).sqrt.aestronglyMeasurable.inf hBi.aestronglyMeasurable
    have hbd (x : ℝ) (ω : Ω) : ‖min √x (a + 2 * (totalSup L ω).toReal)‖ ≤ a + 2 * (totalSup L ω).toReal := by
      rw [Real.norm_of_nonneg (hnn x ω)]
      exact min_le_right _ _
    have hae : ∀ᵐ ω ∂P, Tendsto (fun j ↦ min √(dyadicSquareSum L t (v j) ω) (a + 2 * (totalSup L ω).toReal)) atTop
        (𝓝 (min √(Q t ω) (a + 2 * (totalSup L ω).toReal))) :=
      hvQ.mono fun ω h ↦ ((Real.continuous_sqrt.tendsto _).comp h).min tendsto_const_nhds
    have hlim := tendsto_integral_of_dominated_convergence _ hmin hBi (fun j ↦ .of_forall fun ω ↦ hbd _ ω) hae
    have hQi : Integrable (fun ω ↦ min √(Q t ω) (a + 2 * (totalSup L ω).toReal)) P :=
      hBi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmin hae) (.of_forall fun ω ↦ hbd _ ω)
    calc ∫⁻ ω, runningSup L t ω ∂P
        ≤ ∫⁻ ω, liminf (fun j ↦ ENNReal.ofReal (pathMax (fun k ↦ L (dyadicPartition t (v j) k) ω) (2 ^ v j))) atTop ∂P :=
          lintegral_mono_ae (hrc.mono fun ω h ↦ iSup_enorm_le_liminf_pathMax h t hv.tendsto_atTop)
      _ ≤ liminf (fun j ↦ ∫⁻ ω, ENNReal.ofReal (pathMax (fun k ↦ L (dyadicPartition t (v j) k) ω) (2 ^ v j)) ∂P) atTop :=
          lintegral_liminf_le' fun j ↦ (Finset.measurable_range_sup'' (f := fun k ω ↦ |L (dyadicPartition t (v j) k) ω|)
            fun k _ ↦ continuous_abs.measurable.comp (hLm _)).ennreal_ofReal.aemeasurable
      _ ≤ liminf (fun j ↦ ENNReal.ofReal (C * ∫ ω, min √(dyadicSquareSum L t (v j) ω) (a + 2 * (totalSup L ω).toReal) ∂P + K / a)) atTop :=
          liminf_le_liminf (.of_forall fun j ↦ lintegral_pathMax_le hC hw hd hL hrc h0 hsup hσ hb0 hb hc t ha (v j))
      _ = ENNReal.ofReal (C * ∫ ω, min √(Q t ω) (a + 2 * (totalSup L ω).toReal) ∂P + K / a) :=
          (ENNReal.tendsto_ofReal ((hlim.const_mul C).add_const _)).liminf_eq
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (∫ ω, min √(Q t ω) (a + 2 * (totalSup L ω).toReal) ∂P) + ENNReal.ofReal (K / a) := by
          rw [← ENNReal.ofReal_mul hC.le]
          exact ENNReal.ofReal_add_le
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_right ?_ _) le_rfl
          rw [ofReal_integral_eq_lintegral_ofReal hQi (.of_forall fun ω ↦ hnn _ ω)]
          exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P + ENNReal.ofReal (K / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal √(Q t ω) ∂P + ENNReal.ofReal 0)) := by
    refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n ↦ key _ (by positivity)

end Core

/-! ### The norm comparison for `p = 1` -/

section NormOne

/-- Step for [kallenberg2021], Theorem 20.12 (Burkholder, Davis, Gundy), the case `p = 1`: there is
a constant `c` such that for every regular local martingale `M` starting at `0`, with `Q = [M]`,
`E M* ≤ c E [M]_∞^{1/2}` and `E [M]_∞^{1/2} ≤ c E M*`. The expectations are in `[0, ∞]`. -/
theorem exists_lintegral_totalSup_rpow_one_le_optionalCovariation :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) → IsOptionalCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ∧
            ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c * ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P := by
  obtain ⟨C, D, hC, -, hdav⟩ := exists_pathwise_davis_inequality
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC, fun Ω m P _ 𝓕 _ h𝓕 M Q hM hcad h0 hQ ↦ ?_⟩
  change _ ≤ ENNReal.ofReal C * _ ∧ _ ≤ ENNReal.ofReal C * _
  simp only [ENNReal.rpow_one]
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω := hcad.mono fun ω h ↦ h.isRightContinuous
  have hMad : Adapted 𝓕 M := fun t ↦ (hM.stronglyAdapted t).measurable
  -- the localizing sequence
  obtain ⟨ρ, hρ, hρn, hρm, hρs⟩ := exists_isLocalizingSequence_integrable_iSup h𝓕 hM hcad
  obtain ⟨hε, hεb⟩ := isLocalizingSequence_firstExit h𝓕 hMad hcad
  have hσ := hρ.min hε
  set σ : ℕ → Ω → WithTop ℝ≥0 := ρ ⊓ fun (n : ℕ) (ω : Ω) ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖M p.1 p.2‖} ω with hσdef
  have hσρ (n : ℕ) (ω : Ω) : σ n ω ≤ ρ n ω := inf_le_left
  have hσn (n : ℕ) (ω : Ω) : σ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := (hσρ n ω).trans (hρn n ω)
  let L : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ stoppedProcess M (σ n)
  have hLrc (n : ℕ) : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L n t ω := hrc.mono fun ω h ↦ isRightContinuous_stoppedProcess h (σ n)
  have hL0 (n : ℕ) : ∀ᵐ ω ∂P, L n 0 ω = 0 := h0.mono fun ω h ↦ (stoppedProcess_zero_time M (σ n) ω).trans h
  have hLm (n : ℕ) : Martingale (L n) 𝓕 P := by
    refine Martingale.congr_ae h𝓕 (martingale_stoppedProcess_sub_initial_of_le h𝓕 hrc (hρm n) (hσ.isStoppingTime n) (hσρ n)) fun t ↦ ?_
    filter_upwards [h0] with ω h
    rw [h, sub_zero]
  have hLt (n : ℕ) (t : ℝ≥0) : AEMeasurable (L n t) P := (((hLm n).stronglyMeasurable t).mono (𝓕.le t)).measurable.aemeasurable
  have hLQ (n : ℕ) : IsOptionalCovariation 𝓕 P (L n) (L n) (stoppedProcess Q (σ n)) :=
    (isOptionalCovariation_stoppedProcess h𝓕 hQ (hσ.isStoppingTime n)).2
  have hLM (n : ℕ) (ω : Ω) : totalSup (L n) ω ≤ totalSup M ω := iSup_le fun t ↦ le_iSup (fun s ↦ ‖M s ω‖ₑ) _
  have hLs (n : ℕ) : ∫⁻ ω, totalSup (L n) ω ∂P < ∞ := by
    refine (lintegral_mono_ae ?_).trans_lt (hρs n)
    filter_upwards [h0] with ω h
    refine iSup_le fun t ↦ ?_
    have h1 : L n t ω = stoppedProcess M (ρ n) (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω - M 0 ω := by
      rw [h, sub_zero, stoppedProcess_eq_of_le (by rw [coe_untopA_min]; exact (min_le_right _ _).trans (hσρ n ω))]
      rfl
    rw [h1]
    exact le_iSup (fun s ↦ ‖stoppedProcess M (ρ n) s ω - M 0 ω‖ₑ) _
  have hev : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ σ n ω := by
    filter_upwards [hσ.tendsto_top] with ω h t
    exact (h.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).mono fun n hn ↦ le_of_lt hn
  have hmono := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  constructor
  · -- the first inequality
    have hn (n : ℕ) : ∫⁻ ω, totalSup (L n) ω ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P := by
      have hcst (ω : Ω) (s u : ℝ≥0) (h1 : σ n ω ≤ s) (h2 : s ≤ u) : L n u ω = L n s ω :=
        (stoppedProcess_eq_of_ge (h1.trans (WithTop.coe_le_coe.2 h2))).trans (stoppedProcess_eq_of_ge h1).symm
      have h1 := lintegral_runningSup_le_sqrt h𝓕 hC (fun x k ↦ (hdav x 0).1 k) (fun x N ↦ (hdav x N).2.2) (hLm n) (hLrc n) (hL0 n) (hLQ n)
        (hLs n) (hσ.isStoppingTime n) (b := n) n.cast_nonneg ?_ (.of_forall hcst) (n : ℝ≥0)
      · calc ∫⁻ ω, totalSup (L n) ω ∂P ≤ ∫⁻ ω, runningSup (L n) (n : ℝ≥0) ω ∂P := by
              refine lintegral_mono fun ω ↦ iSup_le fun s ↦ ?_
              rcases le_total s (n : ℝ≥0) with h | h
              · exact le_iSup₂ (f := fun u (_ : u ≤ (n : ℝ≥0)) ↦ ‖L n u ω‖ₑ) s h
              · rw [hcst ω n s (hσn n ω) h]
                exact le_iSup₂ (f := fun u (_ : u ≤ (n : ℝ≥0)) ↦ ‖L n u ω‖ₑ) (n : ℝ≥0) le_rfl
          _ ≤ _ := h1
          _ ≤ _ := by
              refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
              rw [ofReal_sqrt_eq_rpow_half]
              exact ENNReal.rpow_le_rpow (le_iSup (fun s ↦ ENNReal.ofReal (Q s ω)) _) (by norm_num)
      · filter_upwards [hεb n] with ω h s hs
        have h2 : L n s ω = M s ω := stoppedProcess_eq_of_le hs.le
        rw [h2]
        exact h s (hs.trans_le inf_le_right)
    calc ∫⁻ ω, totalSup M ω ∂P ≤ ∫⁻ ω, liminf (fun n ↦ totalSup (L n) ω) atTop ∂P := by
          refine lintegral_mono_ae (hev.mono fun ω h ↦ iSup_le fun t ↦ le_liminf_of_le (by isBoundedDefault) ?_)
          filter_upwards [h t] with n hn
          rw [← stoppedProcess_eq_of_le (u := M) hn]
          exact le_iSup (fun s ↦ ‖L n s ω‖ₑ) t
      _ ≤ liminf (fun n ↦ ∫⁻ ω, totalSup (L n) ω ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ aemeasurable_totalSup _ (hLt n) (hLrc n)
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal C * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P) atTop := liminf_le_liminf (.of_forall hn)
      _ = _ := liminf_const _
  · -- the second inequality
    have hn (n : ℕ) : ∫⁻ ω, ENNReal.ofReal √(stoppedProcess Q (σ n) (n : ℝ≥0) ω) ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, totalSup M ω ∂P :=
      (lintegral_sqrt_le_totalSup h𝓕 hC (fun x k ↦ (hdav x 0).1 k) (fun x N ↦ (hdav x N).2.1) (hLm n) (hLrc n) (hL0 n) (hLQ n) (hLs n)
        (n : ℝ≥0)).trans (mul_le_mul_right (lintegral_mono (hLM n)) _)
    have hQad (n : ℕ) : Adapted 𝓕 (stoppedProcess Q (σ n)) :=
      ((exists_isOptionalCovariation_and_unique h𝓕 (isSemimartingale_of_isOptionalCovariation (hLQ n)).1
        (isSemimartingale_of_isOptionalCovariation (hLQ n)).1).2.2 _ (hLQ n)).1
    calc ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P
        ≤ ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal √(stoppedProcess Q (σ n) (n : ℝ≥0) ω)) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hev, hmono] with ω h h1
          refine ((ENNReal.orderIsoRpow (1 / 2) (by norm_num)).map_iSup _).le.trans ?_
          refine iSup_le fun t ↦ le_liminf_of_le (by isBoundedDefault) ?_
          have h2 : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
          filter_upwards [h t, h2] with n hn hn'
          refine (ofReal_sqrt_eq_rpow_half _).symm.le.trans ?_
          refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h1 ?_))
          rw [← WithTop.coe_le_coe, coe_untopA_min]
          exact le_min (WithTop.coe_le_coe.2 hn') hn
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal √(stoppedProcess Q (σ n) (n : ℝ≥0) ω) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ ((hQad n _).mono (𝓕.le _) le_rfl).sqrt.ennreal_ofReal.aemeasurable
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal C * ∫⁻ ω, totalSup M ω ∂P) atTop := liminf_le_liminf (.of_forall hn)
      _ = _ := liminf_const _

end NormOne

/-! ### Uniform integrability -/

section UniformIntegrability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A family of real functions dominated almost surely by one integrable function is uniformly
integrable. -/
private lemma uniformIntegrable_of_dominated {ι : Type*} {X : ι → Ω → ℝ} {H : Ω → ℝ} (hH : Integrable H P)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) P) (hbound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ H ω) : UniformIntegrable X 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hmeas fun ε hε ↦ ?_
  obtain ⟨B, hB⟩ := (memLp_one_iff_integrable.2 hH).eLpNorm_indicator_norm_ge_le hε
  refine ⟨B.toNNReal, fun i ↦ le_trans (eLpNorm_mono_ae_real
    ((hmeas i).indicator₀ (nullMeasurableSet_le aemeasurable_const (hmeas i).nnnorm.aemeasurable)) ?_) hB⟩
  filter_upwards [hbound i] with ω hω
  by_cases h : B.toNNReal ≤ ‖X i ω‖₊
  · have h1 : B ≤ ‖X i ω‖ := Real.toNNReal_le_iff_le_coe.1 h
    have h2 : ω ∈ {x | B ≤ (‖H x‖₊ : ℝ)} := h1.trans (hω.trans (le_abs_self _))
    rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem h2]
    exact hω
  · rw [Set.indicator_of_notMem (by exact h), norm_zero]
    exact Set.indicator_apply_nonneg fun _ ↦ (norm_nonneg _).trans hω

/-- [kallenberg2021], after Theorem 20.12: a regular local martingale `L`, `0` at time `0`, such
that `E L* < ∞` is a uniformly integrable martingale. -/
theorem martingale_and_uniformIntegrable_of_lintegral_totalSup_lt_top {L : ℝ≥0 → Ω → ℝ} (hL : IsLocalMartingale 𝓕 P L)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω) (h0 : ∀ᵐ ω ∂P, L 0 ω = 0) (hsup : ∫⁻ ω, totalSup L ω ∂P < ∞) :
    Martingale L 𝓕 P ∧ UniformIntegrable L 1 P := by
  have hLm (t : ℝ≥0) : AEStronglyMeasurable (L t) P := ((hL.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  obtain ⟨hGi, hG, -⟩ := toReal_totalSup_spec (fun t ↦ (hLm t).aemeasurable) (hcad.mono fun ω h ↦ h.isRightContinuous) hsup
  refine ⟨martingale_of_isLocalMartingale_of_abs_le_integrable hL hGi (hGi.mono' (hLm 0) (hG.mono fun ω h ↦ h 0)) ?_,
    uniformIntegrable_of_dominated hGi hLm fun t ↦ hG.mono fun ω h ↦ h t⟩
  filter_upwards [hG, h0] with ω h1 h2 t
  rw [h2, sub_zero]
  exact h1 t

/-- [kallenberg2021], after Theorem 20.12: a regular local martingale `M`, with `Q = [M]`, such that
`E (|M_0| + [M]_∞^{1/2}) < ∞` is a uniformly integrable martingale. The book has `M_0 = 0`. -/
theorem martingale_and_uniformIntegrable_of_lintegral_rpow_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hint : ∫⁻ ω, (‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ)) ∂P < ∞) : Martingale M 𝓕 P ∧ UniformIntegrable M 1 P := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  have hL : IsLocalMartingale 𝓕 P L := IsLocalMartingale.sub_initial hM
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := hcad.mono fun ω h ↦ h.fun_sub IsCadlag.const
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := .of_forall fun ω ↦ sub_self _
  have hs := (isSemimartingale_of_isOptionalCovariation hQ).1
  have h1 := (isOptionalCovariation_sub_initial_iff h𝓕 hs hs Q).1 hQ
  have hLQ : IsOptionalCovariation 𝓕 P L L Q := (isOptionalCovariation_sub_initial_iff h𝓕 hs
    (isSemimartingale_of_isOptionalCovariation h1).1 Q).1 (isOptionalCovariation_comm.1 h1)
  obtain ⟨c, -, hc⟩ := exists_lintegral_totalSup_rpow_one_le_optionalCovariation
  have h2 := (hc Ω m P 𝓕 h𝓕 L Q hL hLcad hL0 hLQ).1
  simp only [ENNReal.rpow_one] at h2
  have hsup : ∫⁻ ω, totalSup L ω ∂P < ∞ :=
    h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono fun ω ↦ le_add_self).trans_lt hint))
  have hLm := (martingale_and_uniformIntegrable_of_lintegral_totalSup_lt_top hL hLcad hL0 hsup).1
  obtain ⟨hGi, hG, -⟩ := toReal_totalSup_spec (fun t ↦ (hLm.integrable t).aestronglyMeasurable.aemeasurable)
    (hLcad.mono fun ω h ↦ h.isRightContinuous) hsup
  have hM0 : Integrable (M 0) P := ⟨((hM.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable,
    (lintegral_mono fun ω ↦ le_self_add).trans_lt hint⟩
  have hM0m : Martingale (fun (_ : ℝ≥0) ↦ M 0) 𝓕 P := martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) hM0
  refine ⟨(hLm.add hM0m).congr hM.stronglyAdapted fun t ↦ .of_forall fun ω ↦ sub_add_cancel (M t ω) (M 0 ω), ?_⟩
  refine uniformIntegrable_of_dominated (hGi.add hM0.norm) (fun t ↦ ((hM.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable)
    fun t ↦ hG.mono fun ω h ↦ ?_
  calc ‖M t ω‖ = ‖L t ω + M 0 ω‖ := congrArg norm (sub_add_cancel (M t ω) (M 0 ω)).symm
    _ ≤ ‖L t ω‖ + ‖M 0 ω‖ := norm_add_le _ _
    _ ≤ (totalSup L ω).toReal + ‖M 0 ω‖ := add_le_add (h t) le_rfl

end UniformIntegrability

end Kallenberg.Internal.Semimartingales
