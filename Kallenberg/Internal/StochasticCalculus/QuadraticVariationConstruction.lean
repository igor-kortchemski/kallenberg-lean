/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.InfiniteStepIntegrals
public import Kallenberg.Internal.StochasticCalculus.SquareIntegrableCompleteness
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales

/-! # Auxiliary results

[kallenberg2021], 18.5: existence of the covariation, and monotonicity of the quadratic variation.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.QuadraticVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

/-! ### The times at which a path has moved by `ε` -/

section Mesh

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} {ε : ℝ} {ω : Ω}

/-- The successive times at which the path of `M` has moved by `ε` since the previous time, starting
from `0`. -/
private noncomputable def meshTime (M : ℝ≥0 → Ω → ℝ) (ε : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ ↦ 0
  | k + 1 => debut {p : ℝ≥0 × Ω | ε ≤ |M p.1 p.2 - stoppedProcess M (meshTime M ε k) p.1 p.2|}

private lemma meshTime_zero (M : ℝ≥0 → Ω → ℝ) (ε : ℝ) (ω : Ω) : meshTime M ε 0 ω = 0 := by
  rw [meshTime]

private lemma continuous_abs_sub_stoppedProcess (hc : Continuous fun t ↦ M t ω) (τ : Ω → WithTop ℝ≥0) :
    Continuous fun t ↦ |M t ω - stoppedProcess M τ t ω| :=
  (hc.sub (continuous_stoppedProcess hc τ)).abs

private lemma isStoppingTime_meshTime [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t ↦ M t ω) (ε : ℝ) (k : ℕ) :
    IsStoppingTime 𝓕 (meshTime M ε k) := by
  induction k with
  | zero =>
    rw [meshTime]
    exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ k ih =>
    rw [meshTime]
    refine isStoppingTime_firstLevel (Y := fun t ω ↦ |M t ω - stoppedProcess M (meshTime M ε k) t ω|) h𝓕 (fun t ↦ ?_)
      (fun ω ↦ continuous_abs_sub_stoppedProcess (hc ω) _) ε
    exact continuous_abs.comp_stronglyMeasurable ((hM t).sub
      (stronglyAdapted_stoppedProcess_of_rc h𝓕 hM (.of_forall fun ω ↦ (hc ω).isRightContinuous) ih t))

private lemma meshTime_le_succ (hε : 0 < ε) (k : ℕ) : meshTime M ε k ω ≤ meshTime M ε (k + 1) ω := by
  rw [meshTime]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  by_contra! h
  have h1 : ε ≤ |M t ω - stoppedProcess M (meshTime M ε k) t ω| := ht
  rw [stoppedProcess_eq_of_le h.le, sub_self, abs_zero] at h1
  exact absurd hε (not_lt.2 h1)

private lemma monotone_meshTime (hε : 0 < ε) : Monotone fun k ↦ meshTime M ε k ω :=
  monotone_nat_of_le_succ fun k ↦ meshTime_le_succ hε k

private lemma abs_sub_le_of_le_meshTime (hc : Continuous fun t ↦ M t ω) (hε : 0 < ε) {k : ℕ} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ meshTime M ε (k + 1) ω) : |M t ω - stoppedProcess M (meshTime M ε k) t ω| ≤ ε := by
  rw [meshTime] at ht
  exact le_of_le_firstLevel (Y := fun t ω ↦ |M t ω - stoppedProcess M (meshTime M ε k) t ω|)
    (continuous_abs_sub_stoppedProcess hc _)
    (by simpa [stoppedProcess_zero_time] using hε.le) ht

private lemma le_abs_sub_of_meshTime_eq (hc : Continuous fun t ↦ M t ω) {k : ℕ} {b : ℝ≥0}
    (hb : meshTime M ε (k + 1) ω = b) : ε ≤ |M b ω - stoppedProcess M (meshTime M ε k) b ω| := by
  rw [meshTime, debut] at hb
  let S : Set ℝ≥0 := {t | ε ≤ |M t ω - stoppedProcess M (meshTime M ε k) t ω|}
  have hS : IsClosed S := isClosed_Ici.preimage (continuous_abs_sub_stoppedProcess hc _)
  have hb' : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) = b := hb
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, WithTop.sInf_empty] at hb'
    exact WithTop.top_ne_coe hb'
  rw [← WithTop.coe_sInf' hne (OrderBot.bddBelow S)] at hb'
  have h := hS.csInf_mem hne (OrderBot.bddBelow S)
  rwa [WithTop.coe_injective hb'] at h

private lemma tendsto_meshTime (hc : Continuous fun t ↦ M t ω) (hε : 0 < ε) :
    Tendsto (fun k ↦ meshTime M ε k ω) atTop (𝓝 ⊤) := by
  refine (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
  by_contra hcon
  have hle (k : ℕ) : meshTime M ε k ω ≤ T := by
    by_contra! h
    exact hcon ((eventually_ge_atTop k).mono fun n hn ↦ h.trans_le (monotone_meshTime hε hn))
  choose c hc' using fun k ↦ WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hle k))
  have hmono : Monotone c := fun i j hij ↦ by
    rw [← WithTop.coe_le_coe, hc' i, hc' j]
    exact monotone_meshTime hε hij
  have hbdd : BddAbove (Set.range c) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [← WithTop.coe_le_coe, hc' k]
    exact hle k
  have h1 := (hc.tendsto _).comp (tendsto_atTop_ciSup hmono hbdd)
  have h2 := ((h1.comp (tendsto_add_atTop_nat 1)).sub h1).abs
  rw [sub_self, abs_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (Iio_mem_nhds hε)).exists
  have h3 := le_abs_sub_of_meshTime_eq hc (hc' (k + 1)).symm
  have h4 : stoppedProcess M (meshTime M ε k) (c (k + 1)) ω = M (c k) ω := by
    simp only [stoppedProcess, ← hc' k, untopA_min_coe, min_eq_right (hmono (Nat.le_succ k))]
  rw [h4] at h3
  exact absurd hk (not_lt.2 h3)

end Mesh

/-! ### Algebra of the step sums of one path -/

section Algebra

variable {Ω : Type*} {M : ℝ≥0 → Ω → ℝ} {ω : Ω}

private lemma exists_step {a : ℕ → WithTop ℝ≥0} (h0 : a 0 = 0) {K : ℕ} {s : ℝ≥0} (hs : 0 < s) (hK : s ≤ a K) :
    ∃ j < K, a j < s ∧ s ≤ a (j + 1) := by
  induction K with
  | zero =>
    rw [h0] at hK
    exact absurd (WithTop.coe_pos.2 hs) (not_lt.2 hK)
  | succ K ih =>
    by_cases h : (s : WithTop ℝ≥0) ≤ a K
    · obtain ⟨j, hj, h1⟩ := ih h
      exact ⟨j, hj.trans (Nat.lt_succ_self K), h1⟩
    · exact ⟨K, Nat.lt_succ_self K, not_le.1 h, hK⟩

/-- The value at `s` of a step path is that of the step which contains `s`. -/
private lemma abs_sum_step_sub_le {a : ℕ → WithTop ℝ≥0} (ha : Monotone a) (h0 : a 0 = 0) {K : ℕ} {s : ℝ≥0} (hs : 0 < s)
    (hK : s ≤ a K) {y : ℕ → ℝ} {z ε : ℝ} (h : ∀ k, a k < s → s ≤ a (k + 1) → |y k - z| ≤ ε) :
    |∑ k ∈ Finset.range K, ((if a k < s then y k else 0) - if a (k + 1) < s then y k else 0) - z| ≤ ε := by
  obtain ⟨j, hj, h1, h2⟩ := exists_step h0 hs hK
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h2), sub_zero]
    exact h j h1 h2
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · have h3 : a (k + 1) < s := (ha hlt).trans_lt h1
      rw [ite_eq_left ((ha (Nat.le_succ k)).trans_lt h3), ite_eq_left h3, sub_self]
    · have h3 : (s : WithTop ℝ≥0) ≤ a k := h2.trans (ha hlt)
      rw [ite_eq_right (not_lt.2 h3), ite_eq_right (not_lt.2 (h3.trans (ha (Nat.le_succ k)))), sub_self]
  · intro hj'
    exact absurd (Finset.mem_range.2 hj) hj'

/-- The increment of the path `M` on the part before `t` of the step from `σ k` to `σ (k + 1)`. -/
private noncomputable def stepIncr (M : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0) (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess M (σ (k + 1)) t ω - stoppedProcess M (σ k) t ω

/-- The integral on `(0, t]` of the step process with value `M (σ k)` on `(σ k, σ (k + 1)]`. -/
private noncomputable def stepInt (M : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' k, stoppedValue M (σ k) ω * (stoppedProcess M (σ (k + 1)) t ω - stoppedProcess M (σ k) t ω)

private lemma stepIncr_eq_zero {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) {k : ℕ} {t : ℝ≥0}
    (h : t ≤ σ k ω) : stepIncr M σ k t ω = 0 := by
  rw [stepIncr, stoppedProcess_eq_of_le h, stoppedProcess_eq_of_le (h.trans (hσ (Nat.le_succ k))), sub_self]

private lemma stepInt_eq_sum {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) {K : ℕ} {t : ℝ≥0}
    (h : t ≤ σ K ω) : stepInt M σ t ω = ∑ k ∈ Finset.range K, stoppedValue M (σ k) ω * stepIncr M σ k t ω := by
  refine tsum_eq_sum fun k hk ↦ ?_
  have h1 : stepIncr M σ k t ω = 0 := stepIncr_eq_zero hσ (h.trans (hσ (by simpa using hk)))
  exact mul_eq_zero_of_right _ h1

private lemma stoppedValue_mul_stepIncr {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) (k : ℕ) (t : ℝ≥0) :
    stoppedValue M (σ k) ω * stepIncr M σ k t ω = stoppedProcess M (σ k) t ω * stepIncr M σ k t ω := by
  rcases le_total (t : WithTop ℝ≥0) (σ k ω) with h | h
  · rw [stepIncr_eq_zero hσ h, mul_zero, mul_zero]
  · rw [stoppedProcess_eq_of_ge h, stoppedValue]

private lemma sq_sub_two_mul_sum {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) (h0 : σ 0 ω = 0)
    (hM0 : M 0 ω = 0) (K : ℕ) (t : ℝ≥0) :
    stoppedProcess M (σ K) t ω ^ 2 - 2 * ∑ k ∈ Finset.range K, stoppedValue M (σ k) ω * stepIncr M σ k t ω =
      ∑ k ∈ Finset.range K, stepIncr M σ k t ω ^ 2 := by
  induction K with
  | zero =>
    have h : stoppedProcess M (σ 0) t ω = 0 := by
      rw [stoppedProcess_eq_of_ge (by rw [h0]; exact bot_le), h0]
      exact hM0
    simp [h]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, stoppedValue_mul_stepIncr hσ, stepIncr]
    ring

/-- `M_t² - 2 ∫ V dM` is a finite sum of squares of increments. -/
private lemma sq_sub_two_mul_stepInt {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) (h0 : σ 0 ω = 0)
    (hM0 : M 0 ω = 0) {K : ℕ} {t : ℝ≥0} (h : t ≤ σ K ω) :
    M t ω ^ 2 - 2 * stepInt M σ t ω = ∑ k ∈ Finset.range K, stepIncr M σ k t ω ^ 2 := by
  rw [stepInt_eq_sum hσ h, ← sq_sub_two_mul_sum hσ h0 hM0, stoppedProcess_eq_of_le h]

/-- The process `M² - 2 ∫ V dM` is nondecreasing up to an error `ε²`, for a mesh of oscillation at
most `ε`. -/
private lemma sq_sub_two_mul_stepInt_le {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) (h0 : σ 0 ω = 0)
    (htop : Tendsto (fun k ↦ σ k ω) atTop (𝓝 ⊤)) (hM0 : M 0 ω = 0) {ε : ℝ}
    (hosc : ∀ k (t : ℝ≥0), t ≤ σ (k + 1) ω → |M t ω - stoppedProcess M (σ k) t ω| ≤ ε) {s t : ℝ≥0} (hst : s ≤ t) :
    M s ω ^ 2 - 2 * stepInt M σ s ω ≤ M t ω ^ 2 - 2 * stepInt M σ t ω + ε ^ 2 := by
  obtain ⟨K, hK⟩ := ((WithTop.tendsto_nhds_top_iff _).1 htop t).exists
  have hKs : (s : WithTop ℝ≥0) ≤ σ K ω := (WithTop.coe_le_coe.2 hst).trans hK.le
  rw [sq_sub_two_mul_stepInt hσ h0 hM0 hK.le, sq_sub_two_mul_stepInt hσ h0 hM0 hKs]
  rcases eq_or_ne s 0 with rfl | hs
  · have h (k : ℕ) : stepIncr M σ k 0 ω = 0 := by
      simp [stepIncr, stoppedProcess_zero_time]
    simp only [h]
    have h1 : 0 ≤ ∑ k ∈ Finset.range K, stepIncr M σ k t ω ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    simpa using add_nonneg h1 (sq_nonneg ε)
  · obtain ⟨j, hj, h1, h2⟩ := exists_step (a := fun k ↦ σ k ω) h0 (pos_iff_ne_zero.2 hs) hKs
    have h3 : ∑ k ∈ Finset.range K, stepIncr M σ k s ω ^ 2 ≤
        ∑ k ∈ Finset.range K, (stepIncr M σ k t ω ^ 2 + if k = j then ε ^ 2 else 0) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases lt_trichotomy k j with hlt | rfl | hlt
      · have h4 : σ (k + 1) ω ≤ s := (hσ hlt).trans h1.le
        have h5 : σ k ω ≤ s := (hσ (Nat.le_succ k)).trans h4
        have h6 : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 hst
        rw [stepIncr, stepIncr, stoppedProcess_eq_of_ge h4, stoppedProcess_eq_of_ge h5,
          stoppedProcess_eq_of_ge (h4.trans h6), stoppedProcess_eq_of_ge (h5.trans h6), ite_eq_right hlt.ne, add_zero]
      · have h4 := hosc k s h2
        rw [ite_eq_left rfl, stepIncr, stoppedProcess_eq_of_le h2]
        exact (sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2).trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [stepIncr_eq_zero hσ (h2.trans (hσ hlt))]
        have : 0 ≤ if k = j then ε ^ 2 else 0 := by positivity
        have h5 := sq_nonneg (stepIncr M σ k t ω)
        linarith
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj)]

/-- Before `ρ`, the step sums do not change if all times are stopped at `ρ`. -/
private lemma sum_min_eq {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : Monotone fun k ↦ σ k ω) (ρ : Ω → WithTop ℝ≥0) {t : ℝ≥0}
    (h : t ≤ ρ ω) (K : ℕ) :
    ∑ k ∈ Finset.range K, stoppedValue M (fun ω ↦ min (σ k ω) (ρ ω)) ω * stepIncr M (fun k ω ↦ min (σ k ω) (ρ ω)) k t ω =
      ∑ k ∈ Finset.range K, stoppedValue M (σ k) ω * stepIncr M σ k t ω := by
  have h1 (k : ℕ) : stoppedProcess M (fun ω ↦ min (σ k ω) (ρ ω)) t ω = stoppedProcess M (σ k) t ω := by
    simp only [stoppedProcess]
    rw [min_comm (σ k ω), ← min_assoc, min_eq_left h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : stepIncr M (fun k ω ↦ min (σ k ω) (ρ ω)) k t ω = stepIncr M σ k t ω := by
    rw [stepIncr, stepIncr, h1, h1]
  rw [h2]
  rcases le_total (σ k ω) (ρ ω) with h3 | h3
  · simp only [stoppedValue, min_eq_left h3]
  · rw [stepIncr_eq_zero hσ (h.trans h3), mul_zero, mul_zero]

end Algebra

/-! ### Second moments -/

section SecondMoments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma eLpNorm_two_le_ofReal {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : MemLp f 2 P) (h : ∫ ω, f ω ^ 2 ∂P ≤ B ^ 2) :
    eLpNorm f 2 P ≤ ENNReal.ofReal B := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ ω, ‖f ω‖ ^ (2 : ℝ≥0∞).toReal ∂P = ∫ ω, f ω ^ 2 ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp
  rw [h1]
  calc (∫ ω, f ω ^ 2 ∂P) ^ (2 : ℝ≥0∞).toReal⁻¹ ≤ (B ^ 2) ^ (2 : ℝ≥0∞).toReal⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun ω ↦ sq_nonneg _) h (by simp)
    _ = B := by
        rw [ENNReal.toReal_ofNat]
        exact Real.pow_rpow_inv_natCast hB two_ne_zero

private lemma indicator_lt_eq (τ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    {ω | τ ω < (s : WithTop ℝ≥0)}.indicator ξ ω = if τ ω < s then ξ ω else 0 := by
  by_cases h : τ ω < s
  · rw [ite_eq_left h]
    exact Set.indicator_of_mem (s := {ω | τ ω < (s : WithTop ℝ≥0)}) h ξ
  · rw [ite_eq_right h]
    exact Set.indicator_of_notMem (s := {ω | τ ω < (s : WithTop ℝ≥0)}) h ξ

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} {C : ℝ}

private lemma measurable_stoppedValue_ambientSpace (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.ambientSpace] (stoppedValue M τ) :=
  (measurable_stoppedValue (isStronglyProgressive_of_isRightContinuous hM fun ω ↦ (hc ω).isRightContinuous) hτ).mono
    (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl

private lemma memLp_two_of_abs_le (hM : Martingale M 𝓕 P) (hb : ∀ t ω, |M t ω| ≤ C) (t : ℝ≥0) : MemLp (M t) 2 P :=
  MemLp.of_bound (hM.integrable t).aestronglyMeasurable C (.of_forall fun ω ↦ hb t ω)

private lemma integral_sq_le_of_abs_le (hM : Martingale M 𝓕 P) (hb : ∀ t ω, |M t ω| ≤ C) (t : ℝ≥0) :
    ∫ ω, M t ω ^ 2 ∂P ≤ C ^ 2 := by
  have h : ∫ ω, M t ω ^ 2 ∂P ≤ ∫ _, C ^ 2 ∂P := by
    refine integral_mono (memLp_two_of_abs_le hM hb t).integrable_sq (integrable_const _) fun ω ↦ ?_
    exact sq_le_sq' (abs_le.1 (hb t ω)).1 (abs_le.1 (hb t ω)).2
  simpa using h

variable [𝓕.IsRightContinuous]

/-- For two meshes of the same final time, of oscillations at most `ε` and `δ`, the integrals of the
two step processes against a martingale bounded by `C` are at distance at most `(ε + δ) C` in `L²`.
-/
private lemma integral_sq_sum_sub_sum_le (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (hb : ∀ t ω, |M t ω| ≤ C) {a b : ℕ → Ω → WithTop ℝ≥0}
    (ha : ∀ k, IsStoppingTime 𝓕 (a k)) (hb' : ∀ k, IsStoppingTime 𝓕 (b k)) (ham : ∀ ω, Monotone fun k ↦ a k ω)
    (hbm : ∀ ω, Monotone fun k ↦ b k ω) (ha0 : ∀ ω, a 0 ω = 0) (hb0 : ∀ ω, b 0 ω = 0) {K : ℕ}
    (hab : ∀ ω, a K ω = b K ω) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hosca : ∀ ω k (s : ℝ≥0), a k ω < s → s ≤ a (k + 1) ω → |stoppedValue M (a k) ω - M s ω| ≤ ε)
    (hoscb : ∀ ω k (s : ℝ≥0), b k ω < s → s ≤ b (k + 1) ω → |stoppedValue M (b k) ω - M s ω| ≤ δ) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range K, stoppedValue M (a k) ω * stepIncr M a k t ω -
        ∑ k ∈ Finset.range K, stoppedValue M (b k) ω * stepIncr M b k t ω) 2 P ∧
      ∫ ω, (∑ k ∈ Finset.range K, stoppedValue M (a k) ω * stepIncr M a k t ω -
        ∑ k ∈ Finset.range K, stoppedValue M (b k) ω * stepIncr M b k t ω) ^ 2 ∂P ≤ ((ε + δ) * C) ^ 2 := by
  let τ : (Fin K ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → Ω → WithTop ℝ≥0 :=
    Sum.elim (Sum.elim (fun k ↦ a k) fun k ↦ a (k + 1)) (Sum.elim (fun k ↦ b k) fun k ↦ b (k + 1))
  let ξ : (Fin K ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → Ω → ℝ :=
    Sum.elim (Sum.elim (fun k ↦ stoppedValue M (a k)) fun k ω ↦ -stoppedValue M (a k) ω)
      (Sum.elim (fun k ω ↦ -stoppedValue M (b k) ω) fun k ↦ stoppedValue M (b k))
  have hτ (i) : IsStoppingTime 𝓕 (τ i) := by
    rcases i with (k | k) | (k | k)
    · exact ha k
    · exact ha (k + 1)
    · exact hb' k
    · exact hb' (k + 1)
  have hma (k : ℕ) := measurable_stoppedValue_ambientSpace hM.stronglyAdapted hc (ha k)
  have hmb (k : ℕ) := measurable_stoppedValue_ambientSpace hM.stronglyAdapted hc (hb' k)
  have hξ (i) : Measurable[(hτ i).ambientSpace] (ξ i) := by
    rcases i with (k | k) | (k | k)
    · exact hma k
    · exact ((hma k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono (ha k) (ha (k + 1)) fun ω ↦ ham ω (Nat.le_succ _)) le_rfl).neg
    · exact (hmb k).neg
    · exact (hmb k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono (hb' k) (hb' (k + 1)) fun ω ↦ hbm ω (Nat.le_succ _)) le_rfl
  have hξb (i) : ∃ B : ℝ, ∀ᵐ ω ∂P, |ξ i ω| ≤ B := by
    refine ⟨C, .of_forall fun ω ↦ ?_⟩
    rcases i with (k | k) | (k | k)
    · exact hb _ ω
    · exact (abs_neg _).trans_le (hb _ ω)
    · exact (abs_neg _).trans_le (hb _ ω)
    · exact hb _ ω
  have hbound (ω : Ω) (s : ℝ≥0) : |∑ i, {ω | τ i ω < s}.indicator (ξ i) ω| ≤ ε + δ := by
    let A := ∑ k ∈ Finset.range K,
      ((if a k ω < s then stoppedValue M (a k) ω else 0) - if a (k + 1) ω < s then stoppedValue M (a k) ω else 0)
    let B := ∑ k ∈ Finset.range K,
      ((if b k ω < s then stoppedValue M (b k) ω else 0) - if b (k + 1) ω < s then stoppedValue M (b k) ω else 0)
    have hAB : ∑ i, {ω | τ i ω < s}.indicator (ξ i) ω = A - B := by
      have h1 (k : Fin K) : {ω | τ (.inl (.inl k)) ω < s}.indicator (ξ (.inl (.inl k))) ω =
          if a k ω < s then stoppedValue M (a k) ω else 0 := indicator_lt_eq (a k) _ s ω
      have h2 (k : Fin K) : {ω | τ (.inl (.inr k)) ω < s}.indicator (ξ (.inl (.inr k))) ω =
          -if a (k + 1) ω < s then stoppedValue M (a k) ω else 0 :=
        (indicator_lt_eq (a (k + 1)) (fun ω ↦ -stoppedValue M (a k) ω) s ω).trans (by split_ifs <;> simp)
      have h3 (k : Fin K) : {ω | τ (.inr (.inl k)) ω < s}.indicator (ξ (.inr (.inl k))) ω =
          -if b k ω < s then stoppedValue M (b k) ω else 0 :=
        (indicator_lt_eq (b k) (fun ω ↦ -stoppedValue M (b k) ω) s ω).trans (by split_ifs <;> simp)
      have h4 (k : Fin K) : {ω | τ (.inr (.inr k)) ω < s}.indicator (ξ (.inr (.inr k))) ω =
          if b (k + 1) ω < s then stoppedValue M (b k) ω else 0 := indicator_lt_eq (b (k + 1)) _ s ω
      simp only [A, B, Fintype.sum_sum_type, h1, h2, h3, h4, Finset.sum_range, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
      ring
    rw [hAB]
    rcases eq_or_ne s 0 with rfl | hs
    · have hA : A = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
      have hB : B = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
      rw [hA, hB, sub_zero, abs_zero]
      exact add_nonneg hε hδ
    · rcases le_or_gt (s : WithTop ℝ≥0) (a K ω) with h | h
      · have h1 : |A - M s ω| ≤ ε :=
          abs_sum_step_sub_le (ham ω) (ha0 ω) (pos_iff_ne_zero.2 hs) h fun k ↦ hosca ω k s
        have h2 : |B - M s ω| ≤ δ :=
          abs_sum_step_sub_le (hbm ω) (hb0 ω) (pos_iff_ne_zero.2 hs) (h.trans (hab ω).le) fun k ↦ hoscb ω k s
        calc |A - B| = |(A - M s ω) - (B - M s ω)| := by rw [sub_sub_sub_cancel_right]
          _ ≤ ε + δ := (abs_sub _ _).trans (add_le_add h1 h2)
      · have hA : A = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have h1 : a (k + 1) ω < s := (ham ω (Finset.mem_range.1 hk)).trans_lt h
          rw [ite_eq_left h1, ite_eq_left ((ham ω (Nat.le_succ k)).trans_lt h1), sub_self]
        have hB : B = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have h1 : b (k + 1) ω < s := (hbm ω (Finset.mem_range.1 hk)).trans_lt ((hab ω).symm.trans_lt h)
          rw [ite_eq_left h1, ite_eq_left ((hbm ω (Nat.le_succ k)).trans_lt h1), sub_self]
        rw [hA, hB, sub_zero, abs_zero]
        exact add_nonneg hε hδ
  obtain ⟨-, h⟩ := martingale_sum_mul_sub_and_sq_le h𝓕 hM (.of_forall hc) (memLp_two_of_abs_le hM hb) hτ hξ hξb
    (.of_forall hbound)
  have hfun (ω : Ω) : ∑ i, ξ i ω * (M t ω - stoppedProcess M (τ i) t ω) =
      ∑ k ∈ Finset.range K, stoppedValue M (a k) ω * stepIncr M a k t ω -
        ∑ k ∈ Finset.range K, stoppedValue M (b k) ω * stepIncr M b k t ω := by
    simp only [Fintype.sum_sum_type, Finset.sum_range, τ, ξ, Sum.elim_inl, Sum.elim_inr, stepIncr]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  obtain ⟨h1, h2, h3⟩ := h t
  simp only [hfun] at h1 h2
  refine ⟨h1, (h2.trans h3).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (integral_sq_le_of_abs_le hM hb t) (sq_nonneg _)

private lemma abs_stoppedValue_meshTime_sub_le (hc : ∀ ω, Continuous fun t ↦ M t ω) {ε : ℝ} (hε : 0 < ε)
    (ρ : Ω → WithTop ℝ≥0) (ω : Ω) (k : ℕ) (s : ℝ≥0) (h1 : min (meshTime M ε k ω) (ρ ω) < s)
    (h2 : s ≤ min (meshTime M ε (k + 1) ω) (ρ ω)) :
    |stoppedValue M (fun ω ↦ min (meshTime M ε k ω) (ρ ω)) ω - M s ω| ≤ ε := by
  have h3 : meshTime M ε k ω < s := by
    rcases min_lt_iff.1 h1 with h | h
    · exact h
    · exact absurd (h2.trans (min_le_right _ _)) (not_le.2 h)
  have h4 : meshTime M ε k ω ≤ ρ ω := h3.le.trans (h2.trans (min_le_right _ _))
  have h5 := abs_sub_le_of_le_meshTime (hc ω) hε (h2.trans (min_le_left _ _))
  rw [stoppedProcess_eq_of_ge h3.le, abs_sub_comm] at h5
  simpa only [stoppedValue, min_eq_left h4] using h5

/-- The `L²` distance between the integrals for the meshes `ε` and `δ`. -/
private lemma eLpNorm_stepInt_sub_le (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (hC : 0 ≤ C) (hb : ∀ t ω, |M t ω| ≤ C) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmε : ∀ t, AEStronglyMeasurable (stepInt M (meshTime M ε) t) P)
    (hmδ : ∀ t, AEStronglyMeasurable (stepInt M (meshTime M δ) t) P) (t : ℝ≥0) :
    eLpNorm (fun ω ↦ stepInt M (meshTime M ε) t ω - stepInt M (meshTime M δ) t ω) 2 P ≤
      ENNReal.ofReal ((ε + δ) * C) := by
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun K ω ↦ min (meshTime M ε K ω) (meshTime M δ K ω)
  let a : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun K k ω ↦ min (meshTime M ε k ω) (ρ K ω)
  let b : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun K k ω ↦ min (meshTime M δ k ω) (ρ K ω)
  have hsε := isStoppingTime_meshTime h𝓕 hM.stronglyAdapted hc ε
  have hsδ := isStoppingTime_meshTime h𝓕 hM.stronglyAdapted hc δ
  have hρ (K : ℕ) : IsStoppingTime 𝓕 (ρ K) := (hsε K).min (hsδ K)
  have key (K : ℕ) := integral_sq_sum_sub_sum_le (K := K) h𝓕 hM hc hb (a := a K) (b := b K)
    (fun k ↦ (hsε k).min (hρ K)) (fun k ↦ (hsδ k).min (hρ K))
    (fun ω i j hij ↦ min_le_min_right _ (monotone_meshTime hε hij))
    (fun ω i j hij ↦ min_le_min_right _ (monotone_meshTime hδ hij))
    (fun ω ↦ by simp only [a, meshTime_zero]; exact min_eq_left bot_le)
    (fun ω ↦ by simp only [b, meshTime_zero]; exact min_eq_left bot_le)
    (fun ω ↦ by simp only [a, b, ρ]; rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _)])
    hε.le hδ.le (abs_stoppedValue_meshTime_sub_le hc hε (ρ K)) (abs_stoppedValue_meshTime_sub_le hc hδ (ρ K)) t
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun K ↦ ∑ k ∈ Finset.range K, stoppedValue M (a K k) ω * stepIncr M (a K) k t ω -
      ∑ k ∈ Finset.range K, stoppedValue M (b K k) ω * stepIncr M (b K) k t ω) atTop
        (𝓝 (stepInt M (meshTime M ε) t ω - stepInt M (meshTime M δ) t ω)) := by
    refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [(WithTop.tendsto_nhds_top_iff _).1 (tendsto_meshTime (hc ω) hε) t,
      (WithTop.tendsto_nhds_top_iff _).1 (tendsto_meshTime (hc ω) hδ) t] with K h1 h2
    have h3 : (t : WithTop ℝ≥0) ≤ ρ K ω := le_min h1.le h2.le
    rw [stepInt_eq_sum (monotone_meshTime hε) h1.le, stepInt_eq_sum (monotone_meshTime hδ) h2.le]
    exact (congrArg₂ (· - ·) (sum_min_eq (monotone_meshTime hε) (ρ K) h3 K)
      (sum_min_eq (monotone_meshTime hδ) (ρ K) h3 K)).symm
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun K ↦ (key K).1.aestronglyMeasurable) _ ((hmε t).sub (hmδ t)) hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun K ↦
    eLpNorm_two_le_ofReal (mul_nonneg (add_nonneg hε.le hδ.le) hC) (key K).1 (key K).2)

end SecondMoments

/-! ### The quadratic variation of a bounded martingale -/

section Bounded

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ} {C : ℝ}

private lemma isL2BoundedContinuousMartingale_stepInt (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (hC : 0 ≤ C) (hb : ∀ t ω, |M t ω| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    IsL2BoundedContinuousMartingale 𝓕 P (stepInt M (meshTime M ε)) := by
  have hτ : IsLocalizingSequence 𝓕 (meshTime M ε) P :=
    { isStoppingTime := isStoppingTime_meshTime h𝓕 hM.stronglyAdapted hc ε
      tendsto_top := .of_forall fun ω ↦ tendsto_meshTime (hc ω) hε
      mono := .of_forall fun ω ↦ monotone_meshTime hε }
  have hV (ω : Ω) (t : ℝ≥0) : |∑' k, {ω | meshTime M ε k ω < t ∧ t ≤ meshTime M ε (k + 1) ω}.indicator
      (stoppedValue M (meshTime M ε k)) ω| ≤ C := by
    by_cases h : ∃ j, meshTime M ε j ω < t ∧ t ≤ meshTime M ε (j + 1) ω
    · obtain ⟨j, h1, h2⟩ := h
      rw [tsum_eq_single j]
      · rw [Set.indicator_of_mem (s := {ω | meshTime M ε j ω < t ∧ t ≤ meshTime M ε (j + 1) ω}) ⟨h1, h2⟩]
        exact hb _ ω
      · intro k hk
        refine Set.indicator_of_notMem (fun h3 ↦ ?_) _
        obtain ⟨h3, h4⟩ : meshTime M ε k ω < t ∧ t ≤ meshTime M ε (k + 1) ω := h3
        rcases lt_or_gt_of_ne hk with hlt | hlt
        · exact absurd (h4.trans (monotone_meshTime hε hlt)) (not_le.2 h1)
        · exact absurd (h2.trans (monotone_meshTime hε hlt)) (not_le.2 h3)
    · have h0 (k : ℕ) : {ω | meshTime M ε k ω < t ∧ t ≤ meshTime M ε (k + 1) ω}.indicator
          (stoppedValue M (meshTime M ε k)) ω = 0 :=
        Set.indicator_of_notMem (s := {ω | meshTime M ε k ω < t ∧ t ≤ meshTime M ε (k + 1) ω}) (fun h3 ↦ h ⟨k, h3⟩) _
      simp only [h0, tsum_zero, abs_zero, hC]
  obtain ⟨h1, h2⟩ := martingale_tsum_stepIntegral_of_abs_le h𝓕 hM (.of_forall hc) (memLp_two_of_abs_le hM hb) hτ
    (fun k ↦ measurable_stoppedValue_ambientSpace hM.stronglyAdapted hc _) hC (.of_forall hV)
  have h3 := ae_continuous_tsum_stepIntegral (P := P) (.of_forall hc) hτ fun k ↦ stoppedValue M (meshTime M ε k)
  refine ⟨h1, h3.mono fun ω h ↦ h.1, h3.mono fun ω h ↦ h.2.2, ?_⟩
  refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.ofReal_lt_top (r := C * C))
  obtain ⟨h4, h5, h6⟩ := h2 t
  refine eLpNorm_two_le_ofReal (mul_nonneg hC hC) h4 ((h5.trans h6).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (integral_sq_le_of_abs_le hM hb t) (sq_nonneg _)

/-- Convergence to `0` in `L²` of variables with values in `[0, ∞]` implies convergence in
probability. -/
private lemma tendstoInMeasure_zero_of_eLpNorm_two {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, AEMeasurable (S n) P)
    (h : Tendsto (fun n ↦ eLpNorm (S n) 2 P) atTop (𝓝 0)) : TendstoInMeasure P S atTop fun _ ↦ 0 := by
  have hle (n : ℕ) : ∫⁻ ω, S n ω ∂P ≤ eLpNorm (S n) 2 P := by
    calc ∫⁻ ω, S n ω ∂P = eLpNorm (S n) 1 P := (eLpNorm_one_eq_lintegral_enorm (hS n).aestronglyMeasurable).symm
      _ ≤ eLpNorm (S n) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h1 : Tendsto (fun n ↦ ∫⁻ ω, S n ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hle
  exact tendstoInMeasure_zero_of_lintegral hS h1

/-- If the total suprema of `N n - L` tend to `0` in `L²`, then along a subsequence, almost surely,
`N n` tends to `L` at all times. -/
private lemma exists_subseq_tendsto_of_totalSup {N : ℕ → ℝ≥0 → Ω → ℝ} {L : ℝ≥0 → Ω → ℝ}
    (hsm : ∀ n, AEMeasurable (totalSup fun t ω ↦ N n t ω - L t ω) P)
    (hsup : Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ N n t ω - L t ω) 2 P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ r, Tendsto (fun n ↦ N (φ n) r ω) atTop (𝓝 (L r ω)) := by
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_ae_tendsto_runningSup (Z := fun n t ω ↦ N n t ω - L t ω) (P := P) fun t ↦
    tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ iSup₂_le fun s _ ↦ le_iSup (fun s ↦ ‖N n s ω - L s ω‖ₑ) s)
      (tendstoInMeasure_zero_of_eLpNorm_two hsm hsup)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφlim] with ω hω r
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω r)
    (fun _ ↦ zero_le) fun n ↦ ?_)
  rw [edist_eq_enorm_sub]
  exact le_iSup₂_of_le (f := fun s (_ : s ≤ r) ↦ ‖N (φ n) s ω - L s ω‖ₑ) r le_rfl le_rfl

/-- A sequence in `𝓜²` which is Cauchy in `L²`, uniformly in time, has a limit in `𝓜²`; along a
subsequence, almost surely, the convergence holds at all times. -/
private lemma exists_subseq_tendsto_of_eLpNorm_sub_le (h𝓕 : 𝓕.IsCompleteFor P) {N : ℕ → ℝ≥0 → Ω → ℝ}
    (hN : ∀ n, IsL2BoundedContinuousMartingale 𝓕 P (N n)) {e : ℕ → ℝ} (he : Antitone e) (het : Tendsto e atTop (𝓝 0))
    (hNe : ∀ i j t, eLpNorm (fun ω ↦ N i t ω - N j t ω) 2 P ≤ ENNReal.ofReal (e i + e j)) :
    ∃ (L : ℝ≥0 → Ω → ℝ) (φ : ℕ → ℕ), IsL2BoundedContinuousMartingale 𝓕 P L ∧ StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ r, Tendsto (fun n ↦ N (φ n) r ω) atTop (𝓝 (L r ω)) := by
  have hNm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (N n t) P := ((hN n).martingale.integrable t).aestronglyMeasurable
  have hex (n : ℕ) : ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧ ∀ᵐ ω ∂P, Tendsto (fun t ↦ N n t ω) atTop (𝓝 (ξ ω)) := by
    obtain ⟨ξ, h1, h2, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale (hN n)
    exact ⟨ξ, h1, h2⟩
  choose ξ hξ2 hξ using hex
  have hdist (i j : ℕ) : eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P ≤ ENNReal.ofReal (e i + e j) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun (k : ℕ) ω ↦ N i k ω - N j k ω)
      (fun k ↦ (hNm i k).sub (hNm j k)) _ ((hξ2 i).aestronglyMeasurable.sub (hξ2 j).aestronglyMeasurable) ?_).trans ?_
    · filter_upwards [hξ i, hξ j] with ω h1 h2
      exact (h1.sub h2).comp tendsto_natCast_atTop_atTop
    · exact liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hNe i j k)
  have hcauchy (η : ℝ≥0∞) (hη : 0 < η) : ∃ K, ∀ i ≥ K, ∀ j ≥ K, eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < η := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (e n + e n)) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto _).comp (het.add het)
      rw [add_zero, ENNReal.ofReal_zero] at h
      exact h
    obtain ⟨K, hK⟩ := (h1.eventually (Iio_mem_nhds hη)).exists
    exact ⟨K, fun i hi j hj ↦
      (hdist i j).trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (add_le_add (he hi) (he hj))) hK)⟩
  obtain ⟨L, -, hL, -, -, -, hsup⟩ := exists_tendsto_of_cauchy_terminal h𝓕 hN hξ hcauchy
  have hsm (n : ℕ) : AEMeasurable (totalSup fun t ω ↦ N n t ω - L t ω) P := by
    refine aemeasurable_totalSup _
      (fun t ↦ ((hNm n t).sub (hL.martingale.integrable t).aestronglyMeasurable).aemeasurable) ?_
    filter_upwards [(hN n).continuous, hL.continuous] with ω h1 h2 using (h1.sub h2).isRightContinuous
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_tendsto_of_totalSup hsm hsup
  exact ⟨L, φ, hL, hφ, hφlim⟩

/-- For a bounded martingale with continuous paths, `0` at time `0`, there is a nondecreasing
quadratic variation. -/
private lemma exists_isCovariation_self_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (hM0 : ∀ ω, M 0 ω = 0) (hC : 0 ≤ C) (hb : ∀ t ω, |M t ω| ≤ C) :
    ∃ Q, IsCovariation 𝓕 P M M Q ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  obtain ⟨ε, hε, hεa, hεt⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨fun n ↦ (1 / 2) ^ n, fun n ↦ by positivity, fun i j hij ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hij,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → ℝ≥0 → Ω → ℝ, ∀ n, N n = stepInt M (meshTime M (ε n)) := ⟨_, fun _ ↦ rfl⟩
  have hN (n : ℕ) : IsL2BoundedContinuousMartingale 𝓕 P (N n) :=
    hNdef n ▸ isL2BoundedContinuousMartingale_stepInt h𝓕 hM hc hC hb (hε n)
  have hNe (i j : ℕ) (t : ℝ≥0) : eLpNorm (fun ω ↦ N i t ω - N j t ω) 2 P ≤ ENNReal.ofReal (ε i * C + ε j * C) := by
    have h (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (stepInt M (meshTime M (ε n)) t) P :=
      hNdef n ▸ ((hN n).martingale.integrable t).aestronglyMeasurable
    rw [hNdef i, hNdef j, ← add_mul]
    exact eLpNorm_stepInt_sub_le h𝓕 hM hc hC hb (hε i) (hε j) (h i) (h j) t
  obtain ⟨L, φ, hL, hφ, hφlim⟩ := exists_subseq_tendsto_of_eLpNorm_sub_le h𝓕 hN
    (fun i j hij ↦ mul_le_mul_of_nonneg_right (hεa hij) hC) (by simpa using hεt.mul_const C) hNe
  have hstep (n : ℕ) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
      M s ω ^ 2 - 2 * N n s ω ≤ M t ω ^ 2 - 2 * N n t ω + ε n ^ 2 := by
    rw [hNdef n]
    exact sq_sub_two_mul_stepInt_le (monotone_meshTime (hε n)) (meshTime_zero _ _ _) (tendsto_meshTime (hc ω) (hε n))
      (hM0 ω) (fun k r hr ↦ abs_sub_le_of_le_meshTime (hc ω) (hε n) hr) hst
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ M t ω * M t ω - 2 * L t ω := by
    filter_upwards [hφlim] with ω h1 s t hst
    have h2 (r : ℝ≥0) : Tendsto (fun n ↦ M r ω ^ 2 - 2 * N (φ n) r ω) atTop (𝓝 (M r ω ^ 2 - 2 * L r ω)) :=
      tendsto_const_nhds.sub ((h1 r).const_mul 2)
    have h3 : Tendsto (fun n ↦ M t ω ^ 2 - 2 * N (φ n) t ω + ε (φ n) ^ 2) atTop (𝓝 (M t ω ^ 2 - 2 * L t ω)) := by
      simpa using (h2 t).add ((hεt.comp hφ.tendsto_atTop).pow 2)
    have h4 := le_of_tendsto_of_tendsto' (h2 s) h3 fun n ↦ hstep (φ n) ω hst
    simpa only [pow_two] using h4
  refine ⟨fun t ω ↦ M t ω * M t ω - 2 * L t ω, ⟨?_, ?_, ?_, ?_⟩, hmono⟩
  · filter_upwards [hL.continuous] with ω h1 using ((hc ω).mul (hc ω)).sub (continuous_const.mul h1)
  · filter_upwards [hL.zero] with ω h1
    rw [h1, hM0 ω, mul_zero, mul_zero, sub_zero]
  · filter_upwards [hmono] with ω h1 using locallyBoundedVariationOn_of_monotone h1
  · simpa only [sub_sub_cancel] using IsLocalMartingale.const_mul (isLocalMartingale_of_martingale hL.martingale) 2

end Bounded

/-! ### Localization, polarization and regular versions -/

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A nondecreasing quadratic variation of `M`, stopped at `τ`, is one of `M` stopped at `τ`. -/
private lemma isCovariation_self_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hQ : IsCovariation 𝓕 P M M Q)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) (stoppedProcess Q τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hQ.continuous] with ω h using continuous_stoppedProcess h τ
  · filter_upwards [hQ.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  · filter_upwards [hmono] with ω h using locallyBoundedVariationOn_of_monotone (monotone_stoppedProcess (τ := τ) h)
  · refine isLocalMartingale_stoppedProcess h𝓕 hQ.isLocalMartingale ?_ hτ
    filter_upwards [hc, hQ.continuous] with ω h1 h2 using ((h1.mul h1).sub h2).isRightContinuous

/-- For a martingale almost surely bounded, continuous and `0` at time `0`, there is a nondecreasing
quadratic variation. -/
private lemma exists_isCovariation_self_of_ae_bounded (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ C) :
    ∃ Q, IsCovariation 𝓕 P X X Q ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  obtain ⟨Y, -, hYp, hXY⟩ := exists_indistinguishable_of_ae h𝓕 hX.stronglyAdapted
    (p := fun x ↦ Continuous x ∧ x 0 = 0 ∧ ∀ t, |x t| ≤ max C 0) ⟨continuous_const, rfl, fun _ ↦ by simp⟩ (by
      filter_upwards [hc, h0, hb] with ω h1 h2 h3 using ⟨h1, h2, fun t ↦ (h3 t).trans (le_max_left _ _)⟩)
  obtain ⟨Q, hQ, hmono⟩ := exists_isCovariation_self_of_bounded h𝓕
    (Martingale.congr_ae h𝓕 hX fun t ↦ hXY.ae_eq_eval t) (fun ω ↦ (hYp ω).1) (fun ω ↦ (hYp ω).2.1) (le_max_right C 0)
    fun t ω ↦ (hYp ω).2.2 t
  exact ⟨Q, IsCovariation.congr h𝓕 hQ hXY.symm hXY.symm (.of_forall fun _ _ ↦ rfl), hmono⟩

/-- A continuous local martingale has a quadratic variation which is almost surely nondecreasing. -/
theorem exists_isCovariation_self_monotone (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    ∃ Q : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P M M Q ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ≥0 → Ω → ℝ, X = fun t ω ↦ M t ω - M 0 ω := ⟨_, rfl⟩
  have hX : IsContinuousLocalMartingale 𝓕 P X := hXdef ▸ IsContinuousLocalMartingale.sub_initial hM
  suffices h : ∃ Q : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P X X Q ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω by
    obtain ⟨Q, hQ, hmono⟩ := h
    exact ⟨Q, (isCovariation_sub_initial_iff h𝓕 hM hM).2.2 (hXdef ▸ hQ), hmono⟩
  have hX0 (ω : Ω) : X 0 ω = 0 := by rw [hXdef]; exact sub_self _
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := hX.continuous.mono fun ω h ↦ h.isRightContinuous
  obtain ⟨τ, hτ, hm⟩ := exists_isLocalizingSequence_bounded h𝓕 hM
  have hXτ (n : ℕ) : (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) = stoppedProcess X (τ n) := by
    rw [hXdef]
    rfl
  have hXc (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess X (τ n) t ω :=
    hX.continuous.mono fun ω h ↦ continuous_stoppedProcess h (τ n)
  have hstep (n : ℕ) : ∃ Q : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P (stoppedProcess X (τ n)) (stoppedProcess X (τ n)) Q ∧
      ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
    obtain ⟨hmart, C, hC⟩ := hm n
    rw [hXτ n] at hmart
    refine exists_isCovariation_self_of_ae_bounded h𝓕 hmart (hXc n)
      (.of_forall fun ω ↦ by rw [stoppedProcess_zero_time, hX0]) (C := C) ?_
    filter_upwards [hC] with ω h t
    rw [← hXτ n]
    exact h t
  choose Q hQ hQm using hstep
  have hτle (n k : ℕ) (hnk : n ≤ k) :
      Indistinguishable P (stoppedProcess (stoppedProcess X (τ k)) (τ n)) (stoppedProcess X (τ n)) := by
    filter_upwards [hτ.mono] with ω h t
    rw [stoppedProcess_stoppedProcess]
    exact stoppedProcess_congr_time (show min (τ n ω) (τ k ω) = τ n ω from min_eq_left (h hnk)) t
  have hrefl (Z : ℝ≥0 → Ω → ℝ) : Indistinguishable P Z Z := .of_forall fun _ _ ↦ rfl
  have hQstop (n k : ℕ) (hnk : n ≤ k) : IsCovariation 𝓕 P (stoppedProcess X (τ n)) (stoppedProcess X (τ n))
      (stoppedProcess (Q k) (τ n)) :=
    IsCovariation.congr h𝓕 (isCovariation_self_stoppedProcess h𝓕 (hXc k) (hQ k) (hQm k) (hτ.isStoppingTime n))
      (hτle n k hnk) (hτle n k hnk) (hrefl _)
  have hXn (n : ℕ) : IsContinuousLocalMartingale 𝓕 P (stoppedProcess X (τ n)) :=
    ⟨isLocalMartingale_stoppedProcess h𝓕 hX.toIsLocalMartingale hXrc (hτ.isStoppingTime n), hXc n⟩
  obtain ⟨Y, hYstop, hYeq, -, hYc, -⟩ := exists_glue h𝓕 hτ (Z := Q) fun n ↦
    isCovariation_unique h𝓕 (hXn n) (hXn n) (hQstop n n le_rfl) (hQstop n (n + 1) (Nat.le_succ n))
  have hYcont := hYc fun n ↦ (hQ n).continuous
  have hYmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω := by
    filter_upwards [hYeq, hτ.tendsto_top, ae_all_iff.2 hQm] with ω h1 h2 h3 s t hst
    obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 h2 t).exists
    beta_reduce
    rw [h1 n s ((WithTop.coe_le_coe.2 hst).trans hn.le), h1 n t hn.le]
    exact h3 n hst
  refine ⟨Y, ⟨hYcont, ?_, ?_, ?_⟩, hYmono⟩
  · filter_upwards [hYeq, (hQ 0).zero] with ω h1 h2
    rw [h1 0 0 bot_le, h2]
  · filter_upwards [hYmono] with ω h using locallyBoundedVariationOn_of_monotone h
  · refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕 ?_ hτ).2 fun n ↦ ?_
    · filter_upwards [hX.continuous, hYcont] with ω h1 h2 using ((h1.mul h1).sub h2).isRightContinuous
    · refine IsLocalMartingale.congr_indistinguishable h𝓕 (hQstop n n le_rfl).isLocalMartingale ?_
      filter_upwards [hYstop n] with ω h t
      rw [← h t]
      rfl

/-- [kallenberg2021], Theorem 18.5, existence and (i): continuous local martingales `M` and `N` have
a covariation process, which may be taken continuous, `0` at time `0` and of locally finite
variation for every `ω`. -/
theorem exists_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P M N V ∧ ∀ ω, (Continuous fun t ↦ V t ω) ∧ V 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ V t ω) Set.univ := by
  have hsub : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω - N t ω := by
    convert IsContinuousLocalMartingale.add h𝓕 hM (IsContinuousLocalMartingale.const_mul hN (-1)) using 3
    ring
  obtain ⟨S, hS, -⟩ := exists_isCovariation_self_monotone h𝓕 (IsContinuousLocalMartingale.add h𝓕 hM hN)
  obtain ⟨D, hD, -⟩ := exists_isCovariation_self_monotone h𝓕 hsub
  have hW := isCovariation_polarization h𝓕 hM hN hS hD
  obtain ⟨V, -, hV, hWV⟩ := exists_continuous_indistinguishable_of_ae h𝓕
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hN.stronglyAdapted hW) hW.continuous
    (p := fun x ↦ x 0 = 0 ∧ LocallyBoundedVariationOn x Set.univ)
    ⟨rfl, locallyBoundedVariationOn_of_monotone monotone_const⟩ (hW.zero.and hW.hasLocallyFiniteVariation)
  exact ⟨V, IsCovariation.congr h𝓕 hW (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) hWV, hV⟩

/-- [kallenberg2021], Theorem 18.5 (v): the quadratic variation `[M] = [M, M]` is almost surely
nondecreasing. It has a version which is an increasing process with continuous paths for every `ω`.
-/
theorem isCovariation_self_monotone (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    (∀ V, IsCovariation 𝓕 P M M V → ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω) ∧
      ∃ V, IsCovariation 𝓕 P M M V ∧ IsIncreasingProcess 𝓕 V ∧ ∀ ω, Continuous fun t ↦ V t ω := by
  obtain ⟨Q, hQ, hmono⟩ := exists_isCovariation_self_monotone h𝓕 hM
  refine ⟨fun V hV ↦ ?_, ?_⟩
  · filter_upwards [isCovariation_unique h𝓕 hM hM hQ hV, hmono] with ω h1 h2 s t hst
    beta_reduce
    rw [← h1 s, ← h1 t]
    exact h2 hst
  · obtain ⟨V, hVad, hV, hQV⟩ := exists_continuous_indistinguishable_of_ae h𝓕
      (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ) hQ.continuous
      (p := fun x ↦ x 0 = 0 ∧ Monotone x) ⟨rfl, monotone_const⟩ (hQ.zero.and hmono)
    exact ⟨V, IsCovariation.congr h𝓕 hQ (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) hQV,
      { adapted := fun t ↦ (hVad t).measurable
        zero := fun ω ↦ (hV ω).2.1
        mono := fun ω ↦ (hV ω).2.2
        isRightContinuous := fun ω ↦ (hV ω).1.isRightContinuous }, fun ω ↦ (hV ω).1⟩

end General

end Kallenberg.Internal.StochasticCalculus
