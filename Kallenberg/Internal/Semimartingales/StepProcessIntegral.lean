/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence

/-! # The integral of a step process

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. The
coefficients of a step process are finite but need not be bounded. They are cut at a level `n`; the
cut process and the elementary integral are unchanged up to a time `ρ n`, and the times `ρ n` are a
localizing sequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Cutting the coefficients of a step process -/

section Cut

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Finitely many localizing sequences have a common lower bound that is a localizing sequence. -/
private lemma exists_isLocalizingSequence_le_finset {ι : Type*} (S : Finset ι) {τ : ι → ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ i, IsLocalizingSequence 𝓕 (τ i) P) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧ ∀ i ∈ S, ∀ n ω, ρ n ω ≤ τ i n ω := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a S _ ih =>
    obtain ⟨ρ, hρ, hle⟩ := ih
    refine ⟨min (τ a) ρ, (hτ a).min hρ, fun i hi n ω ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi n ω)

/-- For a step process `V` there are localizing times `ρ n` such that every interval of `V` where
the coefficient exceeds `n` starts at `ρ n` or later. -/
private lemma exists_isLocalizingSequence_coeff (P : Measure Ω) (V : StepProcess 𝓕) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧
      ∀ (n : ℕ) ω k, (n : ℝ) < |V.coeff k ω| → ρ n ω ≤ V.time k.castSucc ω := by
  obtain ⟨ρ, hρ, hle⟩ := exists_isLocalizingSequence_le_finset Finset.univ fun k ↦
    isLocalizingSequence_restrictTime (P := P) (V.isStoppingTime (Fin.castSucc k)) (V.measurable_coeff k)
  refine ⟨ρ, hρ, fun n ω k hk ↦ (hle k (Finset.mem_univ k) n ω).trans (le_of_eq ?_)⟩
  exact ite_eq_left hk

/-- The step process `V` with the coefficients replaced by `0` where they exceed `n`. -/
private noncomputable def cutStepProcess (V : StepProcess 𝓕) (n : ℕ) : StepProcess 𝓕 where
  length := V.length
  time := V.time
  coeff k := (V.coeff k ⁻¹' {x | |x| ≤ n}).indicator (V.coeff k)
  isStoppingTime := V.isStoppingTime
  mono := V.mono
  measurable_coeff k := (V.measurable_coeff k).indicator
    (V.measurable_coeff k (measurableSet_le continuous_abs.measurable measurable_const))

private lemma cutStepProcess_coeff_of_le (V : StepProcess 𝓕) {n : ℕ} {k : Fin V.length} {ω : Ω} (h : |V.coeff k ω| ≤ n) :
    (cutStepProcess V n).coeff k ω = V.coeff k ω :=
  Set.indicator_of_mem (s := V.coeff k ⁻¹' {x | |x| ≤ n}) h _

private lemma abs_cutStepProcess_coeff_le (V : StepProcess 𝓕) (n : ℕ) (k : Fin V.length) (ω : Ω) :
    |(cutStepProcess V n).coeff k ω| ≤ n := by
  by_cases h : |V.coeff k ω| ≤ n
  · rwa [cutStepProcess_coeff_of_le V h]
  · have h1 : (cutStepProcess V n).coeff k ω = 0 := Set.indicator_of_notMem (s := V.coeff k ⁻¹' {x | |x| ≤ n}) h _
    rw [h1, abs_zero]
    exact n.cast_nonneg

/-- Up to a time before all large coefficients, cutting does not change the values. -/
private lemma cutStepProcess_toProcess (V : StepProcess 𝓕) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (h : ∀ k, (n : ℝ) < |V.coeff k ω| → t ≤ V.time k.castSucc ω) :
    (cutStepProcess V n).toProcess t ω = V.toProcess t ω := by
  change ∑ k : Fin V.length, {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω}.indicator ((cutStepProcess V n).coeff k) ω =
    ∑ k : Fin V.length, {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω}.indicator (V.coeff k) ω
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : |V.coeff k ω| ≤ n
  · rw [Set.indicator_apply, Set.indicator_apply, cutStepProcess_coeff_of_le V hk]
  · have h1 : ω ∉ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} := fun h2 ↦ (h k (not_le.1 hk)).not_gt h2.1
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]

/-- Up to a time before all large coefficients, cutting does not change the elementary integral. -/
private lemma cutStepProcess_integral (V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (h : ∀ k, (n : ℝ) < |V.coeff k ω| → t ≤ V.time k.castSucc ω) :
    (cutStepProcess V n).integral X t ω = V.integral X t ω := by
  change ∑ k : Fin V.length, (cutStepProcess V n).coeff k ω *
      (stoppedProcess X (V.time k.succ) t ω - stoppedProcess X (V.time k.castSucc) t ω) =
    ∑ k : Fin V.length, V.coeff k ω * (stoppedProcess X (V.time k.succ) t ω - stoppedProcess X (V.time k.castSucc) t ω)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : |V.coeff k ω| ≤ n
  · rw [cutStepProcess_coeff_of_le V hk]
  · have h1 := h k (not_le.1 hk)
    rw [stoppedProcess_eq_of_le h1, stoppedProcess_eq_of_le (h1.trans (V.mono ω k.castSucc_lt_succ.le)), sub_self, mul_zero, mul_zero]

/-- Used for [kallenberg2021], Theorem 20.4: a step process is locally bounded and predictable, even
if its coefficients are not bounded. -/
theorem isLocallyBoundedPredictable_stepProcess (P : Measure Ω) (V : StepProcess 𝓕) : IsLocallyBoundedPredictable 𝓕 P V.toProcess := by
  obtain ⟨ρ, hρ, hle⟩ := exists_isLocalizingSequence_coeff P V
  refine ⟨⟨_, (stepProcess_isStronglyPredictable_and_zero V).1, .of_forall fun _ _ ↦ rfl⟩, ρ, hρ,
    fun n ↦ ⟨∑ _k : Fin V.length, (n : ℝ), .of_forall fun ω t _ ht ↦ ?_⟩⟩
  rw [← cutStepProcess_toProcess V fun k hk ↦ ht.trans (hle n ω k hk)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Set.indicator_apply]
  split_ifs
  · exact abs_cutStepProcess_coeff_le V n k ω
  · rw [abs_zero]
    exact n.cast_nonneg

/-- The elementary integral is additive in the integrator and does not depend on the initial value:
if `x = y + a` along the path of `ω`, then `V · x = V · (y - y_0) + V · a`. -/
theorem stepProcess_integral_eq_add_of_path (V : StepProcess 𝓕) {X M A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ t, X t ω = M t ω + A t ω) (t : ℝ≥0) :
    V.integral X t ω = V.integral (fun t ω ↦ M t ω - M 0 ω) t ω + V.integral A t ω := by
  simp only [StepProcess.integral, stoppedProcess, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Cut

/-! ### The integral of a step process -/

section Integral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.2: for a local `L²`-martingale `M` and any step process
`V`, with optional times and coefficients that need not be bounded, the elementary integral is a
version of the integral `V · M`. -/
theorem isL2MartingaleIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (V : StepProcess 𝓕) : IsL2MartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 hM
    (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM (isLocallyBoundedPredictable_stepProcess P V))
  obtain ⟨ρ, hρ, hle⟩ := exists_isLocalizingSequence_coeff P V
  refine IsL2MartingaleIntegral.congr h𝓕 hI (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
  have key (n : ℕ) : Indistinguishable P (stoppedProcess I (ρ n)) (stoppedProcess ((cutStepProcess V n).integral M) (ρ n)) := by
    have h1 := (isL2MartingaleIntegral_stoppedProcess h𝓕 hI (hρ.isStoppingTime n)).2
    have h2 := (isL2MartingaleIntegral_stoppedProcess h𝓕 (isL2MartingaleIntegral_stepProcess_of_bounded h𝓕 hM (cutStepProcess V n)
      fun k ↦ ⟨n, abs_cutStepProcess_coeff_le V n k⟩) (hρ.isStoppingTime n)).2
    have h3 : (fun (t : ℝ≥0) ω ↦ {ω | (t : WithTop ℝ≥0) ≤ ρ n ω}.indicator ((cutStepProcess V n).toProcess t) ω) =
        fun (t : ℝ≥0) ω ↦ {ω | (t : WithTop ℝ≥0) ≤ ρ n ω}.indicator (V.toProcess t) ω := by
      funext t ω
      by_cases ht : (t : WithTop ℝ≥0) ≤ ρ n ω
      · have hω : ω ∈ {ω | (t : WithTop ℝ≥0) ≤ ρ n ω} := ht
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, cutStepProcess_toProcess V fun k hk ↦ ht.trans (hle n ω k hk)]
      · have hω : ω ∉ {ω | (t : WithTop ℝ≥0) ≤ ρ n ω} := ht
        rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    rw [h3] at h2
    exact isL2MartingaleIntegral_unique h𝓕 h1 h2
  filter_upwards [ae_all_iff.2 key, hρ.tendsto_top] with ω h1 h2 t
  obtain ⟨n, hn⟩ := (h2.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have ht : (t : WithTop ℝ≥0) ≤ ρ n ω := le_of_lt hn
  have h3 := h1 n t
  rwa [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht,
    cutStepProcess_integral V M fun k hk ↦ ht.trans (hle n ω k hk)] at h3

/-- [kallenberg2021], Theorem 20.4: the integral extends the elementary one. This holds for all step
processes, with steps at optional times and coefficients that need not be bounded. -/
theorem isPredictableIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (V : StepProcess 𝓕) :
    IsLocallyBoundedPredictable 𝓕 P V.toProcess ∧ IsPredictableIntegral 𝓕 P X V.toProcess (V.integral X) := by
  have hV := isLocallyBoundedPredictable_stepProcess P V
  refine ⟨hV, ?_⟩
  obtain ⟨M, A, hdec, hM⟩ := exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX
  refine (isPredictableIntegral_iff h𝓕 hdec hV (isL2MartingaleIntegral_stepProcess h𝓕 hM V) _).2 ?_
  filter_upwards [hdec.indistinguishable, hdec.hasLocallyFiniteVariation, hdec.isCadlag_variation] with ω h1 h2 h3 t
  rw [finiteVariationIntegral_toProcess V A h2 h3.isRightContinuous t]
  exact stepProcess_integral_eq_add_of_path V h1 t

/-- Step for [kallenberg2021], Theorem 20.4, one step: for an optional time `τ` and `ξ` measurable
for the σ-field at `τ`, the integral of `ξ 1_{(τ, ∞)}` with respect to `X` is `ξ (X - X^τ)`. The
time may be infinite, and `ξ` need not be bounded. -/
theorem isPredictableIntegral_indicator_Ioi (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ} (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsPredictableIntegral 𝓕 P X (fun t ω ↦ {ω | τ ω < t}.indicator ξ ω) fun t ω ↦ ξ ω * (X t ω - stoppedProcess X τ t ω) := by
  obtain ⟨V, h1, h2⟩ := exists_stepProcess_eq_sum (n := 1) (τ := fun _ ↦ τ) (fun _ ↦ hτ) (fun _ _ _ _ ↦ le_rfl) (ξ := fun _ ↦ ξ) fun _ ↦ hξ
  have h := (isPredictableIntegral_stepProcess h𝓕 hX V).2
  have e1 : V.toProcess = fun (t : ℝ≥0) ω ↦ {ω | τ ω < t}.indicator ξ ω := by
    funext t ω
    rw [h1, Fin.sum_univ_one]
  have e2 : V.integral X = fun t ω ↦ ξ ω * (X t ω - stoppedProcess X τ t ω) := by
    funext t ω
    rw [h2, Fin.sum_univ_one]
  rwa [e1, e2] at h

/-- Step for [kallenberg2021], Theorem 20.4, fixed times: for `t_0 ≤ ⋯ ≤ t_n` and an adapted process
`H`, the integral of `∑_k H_{t_k} 1_{(t_k, t_{k+1}]}` with respect to `X` is
`∑_k H_{t_k} (X^{t_{k+1}} - X^{t_k})`. -/
theorem isPredictableIntegral_sum_indicator_Ioc (h𝓕 : 𝓕.IsCompleteFor P) {X H : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hH : Adapted 𝓕 H) {n : ℕ} {t : ℕ → ℝ≥0} (ht : ∀ k < n, t k ≤ t (k + 1)) :
    IsPredictableIntegral 𝓕 P X (fun s ω ↦ ∑ k ∈ Finset.range n, (Set.Ioc (t k) (t (k + 1))).indicator (fun _ ↦ H (t k) ω) s)
      fun s ω ↦ ∑ k ∈ Finset.range n, H (t k) ω * (X (min s (t (k + 1))) ω - X (min s (t k)) ω) := by
  let V : StepProcess 𝓕 :=
    { length := n
      time := fun k _ ↦ (t k : WithTop ℝ≥0)
      coeff := fun k ↦ H (t k)
      isStoppingTime := fun k ↦ isStoppingTime_const 𝓕 (t k)
      mono := fun _ ↦ Fin.monotone_iff_le_succ.2 fun k ↦ WithTop.coe_le_coe.2 (ht k k.2)
      measurable_coeff := fun k ↦ by
        obtain ⟨_, h2⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (t k)
        exact (hH (t k)).mono h2.symm.le le_rfl }
  have h := (isPredictableIntegral_stepProcess h𝓕 hX V).2
  have e1 : V.toProcess = fun s ω ↦ ∑ k ∈ Finset.range n, (Set.Ioc (t k) (t (k + 1))).indicator (fun _ ↦ H (t k) ω) s := by
    classical
    funext s ω
    rw [← Fin.sum_univ_eq_sum_range fun k ↦ (Set.Ioc (t k) (t (k + 1))).indicator (fun _ ↦ H (t k) ω) s]
    change ∑ k : Fin n, {_ω : Ω | (t k : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ t (k + 1)}.indicator (H (t k)) ω = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  have hstop (c s : ℝ≥0) (ω : Ω) : stoppedProcess X (fun _ ↦ (c : WithTop ℝ≥0)) s ω = X (min s c) ω := by
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  have e2 : V.integral X = fun s ω ↦ ∑ k ∈ Finset.range n, H (t k) ω * (X (min s (t (k + 1))) ω - X (min s (t k)) ω) := by
    funext s ω
    rw [← Fin.sum_univ_eq_sum_range fun k ↦ H (t k) ω * (X (min s (t (k + 1))) ω - X (min s (t k)) ω)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [V, hstop, Fin.val_succ, Fin.val_castSucc]
  rwa [e1, e2] at h

end Integral

end Kallenberg.Internal.Semimartingales
