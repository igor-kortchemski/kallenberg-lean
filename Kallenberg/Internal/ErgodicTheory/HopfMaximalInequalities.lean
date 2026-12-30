/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffMaximalChecks

/-! # Auxiliary results

[kallenberg2021], 26.3 (i) and (ii): the maximal inequalities on L¹, by a finite horizon.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.OperatorErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- The finite maximum of `0, S_1 f, …, S_N f` on `L¹`. -/
private noncomputable def hopfMax (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) :
    ℕ → Lp ℝ 1 μ
  | 0 => 0
  | N + 1 => hopfMax T f N ⊔ birkhoffSum T id (N + 1) f

/-- The finite maximal partial sum is nonnegative. -/
private lemma zero_le_hopfMax (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) :
    0 ≤ hopfMax T f N := by
  induction N with
  | zero => simp [hopfMax]
  | succ N ih => exact ih.trans le_sup_left

/-- Every partial sum of order at most `N` is below the finite maximum. -/
private lemma birkhoffSum_le_hopfMax_of_le (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ)
    {k N : ℕ} (hkN : k ≤ N) :
    birkhoffSum T id k f ≤ hopfMax T f N := by
  cases k with
  | zero =>
      have hzero : birkhoffSum T id 0 f = (0 : Lp ℝ 1 μ) := birkhoffSum_zero_apply T id f
      rw [hzero]
      exact zero_le_hopfMax T f N
  | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      clear hk1
      induction N with
      | zero => omega
      | succ N ih =>
          by_cases h : k + 1 ≤ N
          · exact (ih h).trans le_sup_left
          · have hk : k + 1 = N + 1 := by omega
            have hk' : k = N := Nat.succ.inj hk
            subst k
            exact le_sup_right

/-- Every partial sum of order at most `N` is almost everywhere below the finite maximum. -/
private lemma ae_birkhoffSum_le_hopfMax (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, ∀ k N : ℕ, k ≤ N →
      (birkhoffSum T id k f : Lp ℝ 1 μ) s ≤ (hopfMax T f N : Lp ℝ 1 μ) s := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro N
  by_cases hkN : k ≤ N
  · filter_upwards [(Lp.coeFn_le (birkhoffSum T id k f) (hopfMax T f N)).mpr
      (birkhoffSum_le_hopfMax_of_le (T := T) (f := f) hkN)] with s hs _
    exact hs
  · exact Eventually.of_forall fun s => by simp [hkN]

/-- Almost everywhere, the finite maximum is one of the positive partial sums when it is positive.
-/
private lemma ae_hopfMax_pos_eq_birkhoffSum (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) :
    ∀ᵐ s ∂μ, 0 < (hopfMax T f N : Lp ℝ 1 μ) s →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧
        (hopfMax T f N : Lp ℝ 1 μ) s = (birkhoffSum T id k f : Lp ℝ 1 μ) s := by
  induction N with
  | zero =>
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with s hzero
      have hs0 : (hopfMax T f 0 : Lp ℝ 1 μ) s = 0 := by
        simpa [hopfMax, Pi.zero_apply] using hzero
      intro hs
      linarith
  | succ N ih =>
      filter_upwards [ih, Lp.coeFn_sup (hopfMax T f N) (birkhoffSum T id (N + 1) f)]
        with s ihs hsup
      intro hs
      have hsup' : (hopfMax T f (N + 1) : Lp ℝ 1 μ) s =
          max ((hopfMax T f N : Lp ℝ 1 μ) s) ((birkhoffSum T id (N + 1) f : Lp ℝ 1 μ) s) := by
        simpa [hopfMax] using hsup
      rcases le_total ((birkhoffSum T id (N + 1) f : Lp ℝ 1 μ) s)
          ((hopfMax T f N : Lp ℝ 1 μ) s) with hle | hle
      · rw [hsup', max_eq_left hle] at hs
        obtain ⟨k, hk1, hkN, heq⟩ := ihs hs
        refine ⟨k, hk1, hkN.trans (Nat.le_succ N), ?_⟩
        rw [hsup', max_eq_left hle, heq]
      · rw [hsup', max_eq_right hle] at hs
        exact ⟨N + 1, Nat.succ_pos N, le_rfl, by rw [hsup', max_eq_right hle]⟩

/-- Almost everywhere, positivity of the finite maximum is equivalent to the positivity of a partial
sum. -/
private lemma ae_pos_hopfMax_iff (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) :
    ∀ᵐ s ∂μ, 0 < (hopfMax T f N : Lp ℝ 1 μ) s ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s := by
  filter_upwards [ae_hopfMax_pos_eq_birkhoffSum T f N, ae_birkhoffSum_le_hopfMax T f] with s hEq hLe
  constructor
  · intro hs
    obtain ⟨k, hk1, hkN, heq⟩ := hEq hs
    exact ⟨k, hk1, hkN, by rwa [heq] at hs⟩
  · rintro ⟨k, hk1, hkN, hSk⟩
    exact lt_of_lt_of_le hSk (hLe k N hkN)

/-- Almost everywhere, each partial sum of order at most `N` is bounded by `f + T (hopfMax N)`. -/
private lemma ae_birkhoffSum_le_f_add_map_hopfMax (hT : IsPositiveLpContraction T)
    (f : Lp ℝ 1 μ) :
    ∀ᵐ s ∂μ, ∀ k N : ℕ, 1 ≤ k → k ≤ N →
      (birkhoffSum T id k f : Lp ℝ 1 μ) s ≤
        f s + (T (hopfMax T f N) : Lp ℝ 1 μ) s := by
  have hpoint : ∀ k N : ℕ, 1 ≤ k → k ≤ N →
      ∀ᵐ s ∂μ, (birkhoffSum T id k f : Lp ℝ 1 μ) s ≤
        f s + (T (hopfMax T f N) : Lp ℝ 1 μ) s := by
    intro k N hk1 hkN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hrec : birkhoffSum T id (m + 1) f = f + T (birkhoffSum T id m f) :=
      birkhoffSum_succ_eq_add_map (T := T) f m
    have hmN : m ≤ N := by omega
    have hSm_le : birkhoffSum T id m f ≤ hopfMax T f N :=
      birkhoffSum_le_hopfMax_of_le (T := T) (f := f) hmN
    have hTmono : T (birkhoffSum T id m f) ≤ T (hopfMax T f N) := (monotone_iff_map_nonneg T).2 hT.nonneg hSm_le
    have hle_lp : birkhoffSum T id (m + 1) f ≤ f + T (hopfMax T f N) := by
      rw [hrec]
      exact add_le_add_right hTmono f
    filter_upwards [(Lp.coeFn_le _ _).mpr hle_lp,
      Lp.coeFn_add f (T (hopfMax T f N))] with s hle hadd
    rw [hadd] at hle
    exact hle
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro N
  by_cases hk1 : 1 ≤ k
  · by_cases hkN : k ≤ N
    · filter_upwards [hpoint k N hk1 hkN] with s hs _ _
      exact hs
    · exact Eventually.of_forall fun s => by simp [hkN]
  · exact Eventually.of_forall fun s => by simp [hk1]

/-- The finite-horizon maximal set `{∃ k ∈ [1, N], 0 < S_k f}`. -/
private def hopfSet (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) : Set S :=
  {s | ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s}

/-- The finite-horizon maximal set as a finite union. -/
private lemma hopfSet_eq_iUnion (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) :
    hopfSet T f N =
      ⋃ k ∈ Finset.Icc 1 N, {s | 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s} := by
  ext s
  constructor
  · intro hs
    simp only [hopfSet, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨k, hk1, hkN, hpos⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨k, ⟨hk1, hkN⟩, hpos⟩
  · intro hs
    simp only [Set.mem_iUnion, Finset.mem_Icc] at hs
    rcases hs with ⟨k, ⟨hk1, hkN⟩, hpos⟩
    simp only [hopfSet, Set.mem_ofPred_eq]
    exact ⟨k, hk1, hkN, hpos⟩

/-- The finite-horizon maximal sets are null measurable. -/
private lemma nullMeasurableSet_hopfSet (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) (N : ℕ) :
    NullMeasurableSet (hopfSet T f N) μ := by
  rw [hopfSet_eq_iUnion]
  refine Finset.nullMeasurableSet_biUnion (Finset.Icc 1 N) ?_
  intro k _
  exact (Lp.aestronglyMeasurable (birkhoffSum T id k f)).aemeasurable.nullMeasurableSet_preimage
    measurableSet_Ioi

/-- The finite-horizon maximal sets are monotone in the horizon. -/
private lemma monotone_hopfSet (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) :
    Monotone (hopfSet T f) := by
  intro N M hNM s hs
  rcases hs with ⟨k, hk1, hkN, hpos⟩
  exact ⟨k, hk1, hkN.trans hNM, hpos⟩

/-- The union of the finite-horizon maximal sets is the set where some partial sum is positive. -/
private lemma iUnion_hopfSet (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℝ 1 μ) :
    (⋃ N : ℕ, hopfSet T f N) =
      {s | ∃ k : ℕ, 1 ≤ k ∧ 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s} := by
  ext s
  simp only [Set.mem_iUnion, hopfSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, k, hk1, hkN, hpos⟩
    exact ⟨k, hk1, hpos⟩
  · rintro ⟨k, hk1, hpos⟩
    exact ⟨k, k, hk1, le_rfl, hpos⟩

/-- The finite-horizon Hopf inequality: the integral of `f` over `{∃ k ∈ [1, N], 0 < S_k f}` is
nonnegative. -/
private lemma setIntegral_hopfSet_nonneg (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) (N : ℕ) :
    0 ≤ ∫ s in hopfSet T f N, f s ∂μ := by
  let h : Lp ℝ 1 μ := hopfMax T f N
  let Th : Lp ℝ 1 μ := T h
  have h_nonneg : 0 ≤ h := zero_le_hopfMax T f N
  have hTh_nonneg : 0 ≤ Th := hT.nonneg h h_nonneg
  have h_int : Integrable (h : S → ℝ) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp h)
  have hTh_int : Integrable (Th : S → ℝ) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp Th)
  have hf_int : Integrable (f : S → ℝ) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp f)
  have h_diff_int : Integrable (fun s => h s - Th s) μ := h_int.sub hTh_int
  have hE_null : NullMeasurableSet (hopfSet T f N) μ := nullMeasurableSet_hopfSet T f N
  have h_ind_int : Integrable ((hopfSet T f N).indicator (f : S → ℝ)) μ :=
    (integrable_indicator_iff₀ hE_null).mpr hf_int.integrableOn
  have hpoint : (fun s => h s - Th s) ≤ᵐ[μ] (hopfSet T f N).indicator (f : S → ℝ) := by
    filter_upwards [ae_hopfMax_pos_eq_birkhoffSum T f N, ae_pos_hopfMax_iff T f N,
      ae_birkhoffSum_le_f_add_map_hopfMax hT f,
      (Lp.coeFn_nonneg Th).mpr hTh_nonneg] with s hEq hIff hBound hTh_nn
    have hTh_nn' : 0 ≤ Th s := by simpa using hTh_nn
    by_cases hsE : s ∈ hopfSet T f N
    · have hHpos : 0 < h s := hIff.mpr hsE
      obtain ⟨k, hk1, hkN, heq⟩ := hEq hHpos
      have hSk_le : (birkhoffSum T id k f : Lp ℝ 1 μ) s ≤ f s + Th s := hBound k N hk1 hkN
      have hSk_eq : (birkhoffSum T id k f : Lp ℝ 1 μ) s = h s := heq.symm
      rw [Set.indicator_of_mem hsE]
      linarith
    · have hHnonpos : h s ≤ 0 := le_of_not_gt fun hpos => hsE (hIff.mp hpos)
      rw [Set.indicator_of_notMem hsE]
      linarith
  have hint_le : ∫ s, (h s - Th s) ∂μ ≤
      ∫ s, (hopfSet T f N).indicator (f : S → ℝ) s ∂μ :=
    integral_mono_ae h_diff_int h_ind_int hpoint
  rw [integral_indicator₀ hE_null] at hint_le
  have hleft_nonneg : 0 ≤ ∫ s, (h s - Th s) ∂μ := by
    rw [integral_sub h_int hTh_int, integral_eq_norm_of_nonneg h h_nonneg, integral_eq_norm_of_nonneg Th hTh_nonneg]
    exact sub_nonneg.mpr (hT.norm_le h)
  exact hleft_nonneg.trans hint_le

/-- [kallenberg2021], Lemma 26.3 (i): for a positive `L¹`-contraction and `f` in `L¹`, one has
`μ(f ; M f > 0) ≥ 0`. -/
theorem setIntegral_maximalAverage_pos_nonneg (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) :
    0 ≤ ∫ s in {s | 0 < maximalAverage T f s}, f s ∂μ := by
  have hfinite : ∀ N : ℕ, 0 ≤ ∫ s in hopfSet T f N, f s ∂μ :=
    fun N => setIntegral_hopfSet_nonneg hT f N
  have hlim : Tendsto (fun N => ∫ s in hopfSet T f N, f s ∂μ) atTop
      (𝓝 (∫ s in ⋃ N, hopfSet T f N, f s ∂μ)) :=
    tendsto_setIntegral_of_monotone₀ (f := (f : S → ℝ))
      (fun N => nullMeasurableSet_hopfSet T f N) (monotone_hopfSet T f)
      (by
        have hf_int : Integrable (f : S → ℝ) μ :=
          memLp_one_iff_integrable.mp (Lp.memLp f)
        exact hf_int.integrableOn)
  have hU_nonneg : 0 ≤ ∫ s in ⋃ N, hopfSet T f N, f s ∂μ :=
    ge_of_tendsto' hlim hfinite
  rw [iUnion_hopfSet T f] at hU_nonneg
  have hVW : {s | ∃ k : ℕ, 1 ≤ k ∧ 0 < (birkhoffSum T id k f : Lp ℝ 1 μ) s} =ᵐ[μ]
      {s | 0 < maximalAverage T f s} := by
    filter_upwards [ae_maximalAverage_pos_iff (T := T) f] with s hs
    exact propext hs.1.symm
  rw [← setIntegral_congr_set hVW]
  exact hU_nonneg

end Kallenberg.Internal.ErgodicTheory
