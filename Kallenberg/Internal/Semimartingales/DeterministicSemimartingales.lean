/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.IntegralDominatedConvergence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # Non-random semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Quasimartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-! ### Elementary facts on real signs -/

/-- The real sign function has absolute value at most `1`. -/
private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- Multiplying a real number by its sign gives its absolute value. -/
private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

/-! ### Variations of deterministic paths -/

/-- If a deterministic path in `ℝ` does not have locally bounded variation on `ℝ≥0`, then its
variation on some interval `[0, T]` is infinite. -/
private lemma exists_eVariationOn_Icc_zero_eq_top_of_not_locallyBoundedVariationOn
    {x : ℝ≥0 → ℝ} (hx : ¬ LocallyBoundedVariationOn x Set.univ) :
    ∃ T : ℝ≥0, eVariationOn x (Set.Icc (0 : ℝ≥0) T) = ⊤ := by
  unfold LocallyBoundedVariationOn BoundedVariationOn at hx
  push Not at hx
  obtain ⟨a, b, _, _, hab⟩ := hx
  refine ⟨max a b, top_unique ?_⟩
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ≥0) (max a b) := by
    intro s hs
    exact ⟨le_trans zero_le hs.1, le_trans hs.2 (le_max_right a b)⟩
  have h1 : eVariationOn x (Set.Icc a b) = ⊤ := by
    simpa using hab
  exact h1 ▸ eVariationOn.mono x hsub

/-- For any level `N` and a path with infinite variation on `[0, T]`, some finite nondecreasing
sequence in `[0, T]` has variation sum at least `N`. -/
private lemma exists_variation_sum_gt
    {x : ℝ≥0 → ℝ} {T : ℝ≥0} (hvar : eVariationOn x (Set.Icc (0 : ℝ≥0) T) = ⊤) (N : ℝ) :
    ∃ (k : ℕ) (u : ℕ → ℝ≥0), Monotone u ∧ (∀ i, u i ∈ Set.Icc (0 : ℝ≥0) T) ∧
      N < ∑ i ∈ Finset.range k, |x (u (i + 1)) - x (u i)| := by
  have hN : ENNReal.ofReal N < eVariationOn x (Set.Icc (0 : ℝ≥0) T) := by
    rw [hvar]
    exact ENNReal.ofReal_lt_top
  rw [eVariationOn] at hN
  obtain ⟨⟨k, u, hu, humem⟩, hk⟩ := lt_iSup_iff.mp hN
  refine ⟨k, u, hu, humem, ?_⟩
  have hsum : (∑ i ∈ Finset.range k, edist (x (u (i + 1))) (x (u i))) =
      ENNReal.ofReal (∑ i ∈ Finset.range k, |x (u (i + 1)) - x (u i)|) := by
    simp only [edist_dist, Real.dist_eq]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  rw [hsum] at hk
  exact (ENNReal.ofReal_lt_ofReal_iff').1 hk |>.1

/-- The value of the stopped deterministic process at a fixed time. -/
private lemma stoppedProcess_deterministic_const_time {E : Type*} (x : ℝ≥0 → E) (T c : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun t _ ↦ x t) (fun _ : Ω ↦ (c : WithTop ℝ≥0)) T ω = x (min T c) := by
  simp only [stoppedProcess, ← WithTop.coe_min]
  rfl

/-! ### Deterministic step processes -/

/-- A step process with constant in `ω` nondecreasing stopping times and constant coefficients. -/
private noncomputable def variationStepProcess (𝓕 : Filtration ℝ≥0 m) {k : ℕ} (u : ℕ → ℝ≥0)
    (hu : Monotone u) (coeff : Fin k → ℝ) : StepProcess 𝓕 where
  length := k
  time := fun j _ ↦ (u j : WithTop ℝ≥0)
  coeff := fun i _ ↦ coeff i
  isStoppingTime := fun j ↦ isStoppingTime_const 𝓕 (u j)
  mono := fun _ ↦ fun _ _ hij ↦ WithTop.coe_le_coe.mpr (hu hij)
  measurable_coeff := fun _ ↦ measurable_const

/-- The value at a time `s` of a step process with constant times and coefficients. -/
private lemma variationStepProcess_toProcess (𝓕 : Filtration ℝ≥0 m) {k : ℕ} (u : ℕ → ℝ≥0) (hu : Monotone u)
    (coeff : Fin k → ℝ) (s : ℝ≥0) (ω : Ω) :
    (variationStepProcess 𝓕 u hu coeff).toProcess s ω =
      ∑ i : Fin k, if u i.val < s ∧ s ≤ u (i.val + 1) then coeff i else 0 := by
  simp only [variationStepProcess, StepProcess.toProcess, Set.indicator_apply, Set.mem_ofPred_eq,
    WithTop.coe_lt_coe, WithTop.coe_le_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_castSucc, Fin.val_succ]

/-- A finite sum of real numbers indexed by a predicate that holds for at most one index is bounded
by a common bound. -/
private lemma abs_sum_ite_le_of_atMostOne {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    {a : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, |a i| ≤ C)
    (hdisj : ∀ i j, i ≠ j → ¬ (p i ∧ p j)) :
    |∑ i : ι, (if p i then a i else (0 : ℝ))| ≤ C := by
  classical
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have hsum : ∑ j : ι, (if p j then a j else (0 : ℝ)) = a i := by
      have h1 := Finset.sum_eq_single_of_mem (s := Finset.univ)
        (f := fun j : ι ↦ if p j then a j else (0 : ℝ)) i (Finset.mem_univ i)
        (fun j _ hji ↦ by
          rw [ite_eq_right]
          exact fun hj ↦ hdisj j i hji ⟨hj, hi⟩)
      simpa [hi] using h1
    rw [hsum]
    exact ha i
  · push Not at h
    have hzero : ∑ i : ι, (if p i then a i else (0 : ℝ)) = 0 := by simp [h]
    rw [hzero, abs_zero]
    exact hC

/-- An absolute bound on the coefficients bounds the step process at every time and outcome. -/
private lemma variationStepProcess_toProcess_abs_le (𝓕 : Filtration ℝ≥0 m) {k : ℕ} (u : ℕ → ℝ≥0)
    (hu : Monotone u) (coeff : Fin k → ℝ) {C : ℝ} (hC : 0 ≤ C) (hcoeff : ∀ i, |coeff i| ≤ C)
    (s : ℝ≥0) (ω : Ω) :
    |(variationStepProcess 𝓕 u hu coeff).toProcess s ω| ≤ C := by
  classical
  rw [variationStepProcess_toProcess]
  refine abs_sum_ite_le_of_atMostOne hC hcoeff ?_
  intro i j hij hp
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : u (i.val + 1) ≤ u j.val := hu (Nat.succ_le_of_lt hlt)
    exact absurd (le_trans hp.1.2 hle) (not_le.mpr hp.2.1)
  · have hle : u (j.val + 1) ≤ u i.val := hu (Nat.succ_le_of_lt hgt)
    exact absurd (le_trans hp.2.2 hle) (not_le.mpr hp.1.1)

/-- The elementary integral of a deterministic step process at a time after all its steps. -/
private lemma variationStepProcess_integral_eq (𝓕 : Filtration ℝ≥0 m) {k : ℕ} (u : ℕ → ℝ≥0)
    (hu : Monotone u) (coeff : Fin k → ℝ) {x : ℝ≥0 → ℝ} {T : ℝ≥0} (huT : ∀ i, u i ≤ T) (ω : Ω) :
    (variationStepProcess 𝓕 u hu coeff).integral (fun t _ ↦ x t) T ω =
      ∑ i : Fin k, coeff i * (x (u (i.val + 1)) - x (u i.val)) := by
  simp only [variationStepProcess, StepProcess.integral, Fin.val_castSucc, Fin.val_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stoppedProcess_deterministic_const_time, stoppedProcess_deterministic_const_time,
    min_eq_right (huT (i.val + 1)), min_eq_right (huT i.val)]

/-! ### The real case -/

section RealCase

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A deterministic semi-martingale has locally bounded variation. -/
private lemma locallyBoundedVariationOn_of_isSemimartingale_deterministic
    (h𝓕 : 𝓕.IsCompleteFor P) {x : ℝ≥0 → ℝ}
    (hX : IsSemimartingale 𝓕 P (fun t _ ↦ x t)) :
    LocallyBoundedVariationOn x Set.univ := by
  by_contra hnot
  obtain ⟨T, hvar⟩ := exists_eVariationOn_Icc_zero_eq_top_of_not_locallyBoundedVariationOn hnot
  choose k u hu humem hv using fun n : ℕ ↦ exists_variation_sum_gt hvar ((n : ℝ) + 1)
  let v : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range (k n), |x (u n (i + 1)) - x (u n i)|
  let c : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (v n)
  let W : ℕ → StepProcess 𝓕 := fun n ↦
    variationStepProcess 𝓕 (k := k n) (u n) (hu n)
      (fun i ↦ c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val)))
  have hv_gt : ∀ n : ℕ, (n : ℝ) + 1 < v n := fun n ↦ hv n
  have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ by linarith [hv_gt n]
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    dsimp only [c]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hc_le_one : ∀ n : ℕ, c n ≤ 1 := fun n ↦ by
    have h1 : (1 : ℝ) ≤ Real.sqrt (v n) := Real.one_le_sqrt.mpr (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [hv_gt n])
    have h := one_div_le_one_div_of_le zero_lt_one h1
    simpa [c] using h
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hsqrt_nat : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hnat
    have hbound_tendsto : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp hsqrt_nat
      simpa [one_div, Function.comp_def] using h
    have hc_bound : ∀ n : ℕ, c n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := fun n ↦ by
      dsimp only [c]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (le_of_lt (hv_gt n)))
    exact squeeze_zero hc_nonneg hc_bound hbound_tendsto
  have hW_coeff_le_one : ∀ n : ℕ, ∀ i : Fin (k n),
      |c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val))| ≤ 1 := by
    intro n i
    calc
      |c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val))|
          = |c n| * |Real.sign (x (u n (i.val + 1)) - x (u n i.val))| := abs_mul _ _
      _ ≤ c n * 1 := by
          gcongr
          · rw [abs_of_nonneg (hc_nonneg n)]
          · exact abs_real_sign_le_one _
      _ = c n := mul_one _
      _ ≤ 1 := hc_le_one n
  have hW_abs_le_one : ∀ n : ℕ, ∀ s : ℝ≥0, ∀ ω : Ω, |(W n).toProcess s ω| ≤ 1 := by
    intro n s ω
    exact variationStepProcess_toProcess_abs_le 𝓕 (u n) (hu n) _ zero_le_one (hW_coeff_le_one n) s ω
  have hW_abs_le_c : ∀ n : ℕ, ∀ s : ℝ≥0, ∀ ω : Ω,
      |(W n).toProcess s ω| ≤ c n := by
    intro n s ω
    refine variationStepProcess_toProcess_abs_le 𝓕 (u n) (hu n) _ (hc_nonneg n) ?_ s ω
    intro i
    calc
      |c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val))|
          = |c n| * |Real.sign (x (u n (i.val + 1)) - x (u n i.val))| := abs_mul _ _
      _ ≤ c n * 1 := by
          gcongr
          · rw [abs_of_nonneg (hc_nonneg n)]
          · exact abs_real_sign_le_one _
      _ = c n := mul_one _
  have hW_tendsto : ∀ s : ℝ≥0, 0 < s → ∀ ω : Ω,
      Tendsto (fun n : ℕ ↦ (W n).toProcess s ω) atTop (𝓝 0) := by
    intro s _ ω
    have h_abs : Tendsto (fun n : ℕ ↦ |(W n).toProcess s ω|) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ hW_abs_le_c n s ω) hc_tendsto
    exact (tendsto_zero_iff_abs_tendsto_zero (fun n : ℕ ↦ (W n).toProcess s ω)).mpr
      (by simpa [Function.comp_def] using h_abs)
  have hInt_val : ∀ n : ℕ, ∀ ω : Ω,
      (W n).integral (fun t _ ↦ x t) T ω = Real.sqrt (v n) := by
    intro n ω
    change (variationStepProcess 𝓕 (k := k n) (u n) (hu n)
      (fun i ↦ c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val)))).integral
        (fun t _ ↦ x t) T ω = Real.sqrt (v n)
    rw [variationStepProcess_integral_eq 𝓕 (u n) (hu n) _ (fun j ↦ (humem n j).2) ω]
    have hterm : ∀ i : Fin (k n),
        (c n * Real.sign (x (u n (i.val + 1)) - x (u n i.val))) *
          (x (u n (i.val + 1)) - x (u n i.val)) =
        c n * |x (u n (i.val + 1)) - x (u n i.val)| := by
      intro i
      rw [mul_assoc, real_sign_mul_self]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hv_eq : (∑ i : Fin (k n), |x (u n (i.val + 1)) - x (u n i.val)|) = v n := by
      dsimp only [v]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ |x (u n (i + 1)) - x (u n i)|) (k n)]
    rw [hv_eq]
    have hsqrt_ne : Real.sqrt (v n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hv_pos n))
    have hsq : Real.sqrt (v n) * Real.sqrt (v n) = v n := Real.mul_self_sqrt (le_of_lt (hv_pos n))
    dsimp only [c]
    calc
      (1 / Real.sqrt (v n)) * v n
          = (1 / Real.sqrt (v n)) * (Real.sqrt (v n) * Real.sqrt (v n)) := by rw [hsq]
      _ = (1 / Real.sqrt (v n) * Real.sqrt (v n)) * Real.sqrt (v n) := by ring
      _ = 1 * Real.sqrt (v n) := by rw [one_div_mul_cancel hsqrt_ne]
      _ = Real.sqrt (v n) := one_mul _
  have h_ge_one : ∀ n : ℕ, ∀ ω : Ω,
      (1 : ℝ≥0∞) ≤ runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T ω := by
    intro n ω
    have hle : ‖(W n).integral (fun t _ ↦ x t) T ω‖ₑ ≤
        runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T ω :=
      le_iSup₂ (f := fun s _ ↦ ‖(W n).integral (fun t _ ↦ x t) s ω‖ₑ) T le_rfl
    refine le_trans ?_ hle
    rw [hInt_val n ω]
    have h1 : (1 : ℝ) ≤ Real.sqrt (v n) := Real.one_le_sqrt.mpr (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [hv_gt n])
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    simpa using ENNReal.ofReal_le_ofReal h1
  have hstep : ∀ n : ℕ, IsLocallyBoundedPredictable 𝓕 P (W n).toProcess ∧
      IsPredictableIntegral 𝓕 P (fun t _ ↦ x t) (W n).toProcess
        ((W n).integral (fun t _ ↦ x t)) :=
    fun n ↦ isPredictableIntegral_stepProcess h𝓕 hX (W n)
  have hconv : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T) atTop (fun _ ↦ 0) :=
    (tendstoInMeasure_runningSup_predictableIntegral h𝓕
      (isLocallyBoundedPredictable_const 1)
      (fun n ↦ (hstep n).1.isPredictableProcess)
      (Eventually.of_forall fun ω n s _ ↦ hW_abs_le_one n s ω)
      (Eventually.of_forall fun ω s hs ↦ hW_tendsto s hs ω)).2
      (fun n ↦ (W n).integral (fun t _ ↦ x t)) (fun n ↦ (hstep n).2) T
  have hcontra : Tendsto (fun n : ℕ ↦ P {ω | (1 : ℝ≥0∞) ≤
      edist (runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T ω) 0}) atTop (𝓝 0) :=
    hconv 1 (by simp)
  have hconst_fun : (fun n : ℕ ↦ P {ω | (1 : ℝ≥0∞) ≤
      edist (runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T ω) 0}) =
      fun _ ↦ (1 : ℝ≥0∞) := by
    funext n
    have hset : {ω | (1 : ℝ≥0∞) ≤
        edist (runningSup (fun s ω ↦ (W n).integral (fun t _ ↦ x t) s ω) T ω) 0} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      simp only [Set.mem_ofPred_eq, ENNReal.edist_zero_right]
      exact h_ge_one n ω
    rw [hset, measure_univ]
  rw [hconst_fun] at hcontra
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcontra)

/-- [kallenberg2021], Corollary 20.21, for a real process. -/
theorem isSemimartingale_deterministic_iff (h𝓕 : 𝓕.IsCompleteFor P) {x : ℝ≥0 → ℝ} :
    IsSemimartingale 𝓕 P (fun t _ ↦ x t) ↔ IsCadlag x ∧ LocallyBoundedVariationOn x Set.univ := by
  constructor
  · intro hX
    refine ⟨?_, locallyBoundedVariationOn_of_isSemimartingale_deterministic h𝓕 hX⟩
    obtain ⟨M, A, hdec⟩ := hX
    have hcad_ae : ∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 ↦ x t) := by
      filter_upwards [hdec.isCadlag_martingale, hdec.isCadlag_variation, hdec.indistinguishable] with ω hM hA hInd
      have hfun : (fun t : ℝ≥0 ↦ x t) = fun t ↦ M t ω + A t ω := by
        funext t
        exact hInd t
      rw [hfun]
      exact hM.fun_add hA
    exact hcad_ae.exists.choose_spec
  · rintro ⟨hcad, hvar⟩
    exact (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 (fun t _ ↦ x t)
      (fun t ↦ measurable_const) (.of_forall fun _ ↦ hcad) (.of_forall fun _ ↦ hvar)

end RealCase

/-! ### Vector-valued case -/

section VectorCase

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A path in a finite product of `ℝ` is càdlàg iff each coordinate is càdlàg. -/
private lemma isCadlag_pi_iff {ι : Type*} [Fintype ι] {x : ℝ≥0 → ι → ℝ} :
    IsCadlag x ↔ ∀ i, IsCadlag fun t ↦ x t i := by
  constructor
  · intro hx i
    exact hx.continuous_comp (continuous_apply i)
  · intro hx
    refine ⟨?_, ?_⟩
    · intro t
      exact tendsto_pi_nhds.2 fun i ↦ (hx i).isRightContinuous t
    · intro t
      choose l hl using fun i ↦ (hx i).tendsto_nhdsLT t
      exact ⟨l, tendsto_pi_nhds.2 hl⟩

/-- [kallenberg2021], Corollary 20.21: a non-random process `x` in `ℝ^d` is a semi-martingale iff it
is right-continuous with left limits, and of finite variation on every bounded interval. The second
condition does not involve the filtration, which may be any right-continuous and complete one. -/
theorem isVectorSemimartingale_deterministic_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} :
    IsVectorSemimartingale 𝓕 P (fun t _ ↦ x t) ↔ IsCadlag x ∧ LocallyBoundedVariationOn x Set.univ := by
  have hcoord : IsVectorSemimartingale 𝓕 P (fun t _ ↦ x t) ↔
      ∀ i, IsSemimartingale 𝓕 P (fun t _ ↦ x t i) := Iff.rfl
  rw [hcoord]
  simp_rw [isSemimartingale_deterministic_iff h𝓕]
  rw [isCadlag_pi_iff, locallyBoundedVariationOn_pi_iff]
  exact forall_and

end VectorCase

end Kallenberg.Internal.Semimartingales
