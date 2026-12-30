/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableCovariationAlgebra
public import Kallenberg.Internal.Semimartingales.SquareIntegrableIntegrands
public import Kallenberg.Internal.Semimartingales.LenglartMaximalInequality
public import Kallenberg.Internal.Semimartingales.StepProcesses

/-! # Uniqueness of the L² integral; elementary integrands

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Uniqueness, and the covariation of an integral with itself -/

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.2, last assertion: the integral `V · M` is almost surely determined
by (ii). -/
theorem isL2MartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hI' : IsL2MartingaleIntegral 𝓕 P M V I') : Indistinguishable P I I' := by
  have hJ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI'.isLocalL2Martingale).2 1 (-1)
  obtain ⟨C, hC⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hI.integrator hJ).1
  have h := isPredictableCovariation_linear h𝓕
    (hI.isPredictableCovariation _ C hJ hC) (hI'.isPredictableCovariation _ C hJ hC) 1 (-1)
  filter_upwards [indistinguishable_initial_of_predictableCovariation_zero h𝓕 hJ h (.of_forall fun ω t ↦ by ring),
    hI.zero, hI'.zero] with ω h1 h2 h3 t
  have h4 := h1 t
  rw [h2, h3] at h4
  linarith

/-- Step for [kallenberg2021], Theorem 20.2 (ii), with `N = V · M` and then `N = M`: if `I = V · M`,
then `⟨I⟩ = V² · ⟨M⟩`. -/
theorem isPredictableCovariation_l2Integral_self (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hQ : IsPredictableCovariation 𝓕 P M M Q) :
    IsPredictableCovariation 𝓕 P I I fun t ω ↦ (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω).toReal := by
  have hM := hI.integrator
  have h1 := isPredictableCovariation_comm.1 (hI.isPredictableCovariation M Q hM hQ)
  have h2 := hI.isPredictableCovariation I _ hI.isLocalL2Martingale h1
  refine IsPredictableCovariation.congr h𝓕 h2 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [ae_integrableOn_predictableCovariation h𝓕 hM hM hI.integrand hQ,
    ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hI.integrand hQ,
    ae_measurable_path_of_isPredictableProcess hI.integrand.isPredictableProcess,
    ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ, hQ.isCadlag_compensator,
    hQ.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h3 h4 h5 h6 h7 h8 t
  obtain ⟨h9, h10⟩ := (pathIntegral_spec h8 h7.isRightContinuous).2.2.2 h6
  have e (s : ℝ≥0) : ‖V s ω * V s ω‖ₑ = ‖V s ω‖ₑ ^ 2 := by rw [enorm_mul, sq]
  have h11 : IntegrableOn (fun s ↦ V s ω * V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ Q s ω) := by
    refine integrableOn_of_lintegral_lt_top (h5.mul h5) ?_
    rw [h9]
    simpa only [e, increasingIntegral] using h4 t
  change pathIntegral (fun s ↦ V s ω) (pathIntegral (fun s ↦ V s ω) fun s ↦ Q s ω) t = _
  rw [pathIntegral_pathIntegral h8 h7.isRightContinuous h3 h11, h10,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ mul_self_nonneg _) (h5.mul h5).aestronglyMeasurable,
    increasingIntegral]
  congr 1
  refine lintegral_congr fun s ↦ ?_
  rw [← e, Real.enorm_eq_ofReal (mul_self_nonneg _)]

end Uniqueness

/-! ### Step processes -/

section Steps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For a local `L²`-martingale `M`, an optional time `τ` and a bounded variable `ξ`, measurable for
the σ-field at `τ`, the process `ξ (M - M^τ)` is a local `L²`-martingale. -/
theorem isLocalL2Martingale_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) {C : ℝ} (hC : ∀ ω, |ξ ω| ≤ C) :
    IsLocalL2Martingale 𝓕 P fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.2.1.mono fun ω h ↦ h.isRightContinuous
  obtain ⟨σ, hσ, hL⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_mul_sub_stoppedProcess h𝓕 hM.stronglyAdapted hrc hτ hξ, σ, hσ, fun n ↦ ?_⟩
  have h1 : stoppedProcess (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) (σ n) =
      fun t ω ↦ ξ ω * (stoppedProcess M (σ n) t ω - stoppedProcess (stoppedProcess M (σ n)) τ t ω) := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    rfl
  have h2 := isL2BoundedMartingale_stoppedProcess h𝓕 (hL n) hτ
  have h3 := martingale_mul_sub_stoppedProcess_of_rc h𝓕 (hL n).martingale
    ((hL n).isCadlag.mono fun ω h ↦ h.isRightContinuous) hτ hξ (.of_forall hC)
  rw [h1]
  refine ⟨h3, ?_, ?_⟩
  · filter_upwards [(hL n).isCadlag, h2.isCadlag] with ω h4 h5
    exact (h4.fun_sub h5).continuous_comp (continuous_const.mul continuous_id)
  · refine lt_of_le_of_lt (iSup_le fun t ↦ ?_)
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) (ENNReal.add_lt_top.2 ⟨(hL n).bounded, h2.bounded⟩))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
      (g := stoppedProcess M (σ n) t - stoppedProcess (stoppedProcess M (σ n)) τ t)
      (h3.integrable t).aestronglyMeasurable (.of_forall fun ω ↦ ?_) 2).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
    · gcongr
      exact (eLpNorm_sub_le (by norm_num)).trans
        (add_le_add (le_iSup (fun t ↦ eLpNorm (stoppedProcess M (σ n) t) 2 P) t)
          (le_iSup (fun t ↦ eLpNorm (stoppedProcess (stoppedProcess M (σ n)) τ t) 2 P) t))

/-- A finite sum of local `L²`-martingales is a local `L²`-martingale, and its predictable
covariation with `N` is the sum of the covariations. -/
theorem isLocalL2Martingale_and_isPredictableCovariation_finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (S : Finset ι)
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, IsLocalL2Martingale 𝓕 P (X i)) :
    IsLocalL2Martingale 𝓕 P (fun t ω ↦ ∑ i ∈ S, X i t ω) ∧
      ∀ (N : ℝ≥0 → Ω → ℝ) (Z : ι → ℝ≥0 → Ω → ℝ), IsLocalL2Martingale 𝓕 P N →
        (∀ i, IsPredictableCovariation 𝓕 P (X i) N (Z i)) →
          IsPredictableCovariation 𝓕 P (fun t ω ↦ ∑ i ∈ S, X i t ω) N fun t ω ↦ ∑ i ∈ S, Z i t ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨(isLocalL2Martingale_const_iff (ξ := fun _ ↦ 0) measurable_const).2 (memLp_const 0), fun N Z hN hZ ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hN hN).1
    simpa only [zero_mul, add_zero] using isPredictableCovariation_linear h𝓕 hQ hQ 0 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨?_, fun N Z hN hZ ↦ ?_⟩
    · simpa only [one_mul] using (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 (hX a) ih.1).2 1 1
    · simpa only [one_mul] using isPredictableCovariation_linear h𝓕 (hZ a) (ih.2 N Z hN hZ) 1 1

omit [𝓕.IsRightContinuous] in
/-- One term of an elementary integral: `ξ (X^{τ'} - X^τ) = ξ (Y - Y^τ)` with `Y = X^{τ'}`, for
`τ ≤ τ'`. -/
private lemma integral_term_eq (V : StepProcess 𝓕) (k : Fin V.length) (X : ℝ≥0 → Ω → ℝ) :
    (fun t ω ↦ V.coeff k ω * (stoppedProcess X (V.time k.succ) t ω - stoppedProcess X (V.time k.castSucc) t ω)) =
      fun t ω ↦ V.coeff k ω * (stoppedProcess X (V.time k.succ) t ω -
        stoppedProcess (stoppedProcess X (V.time k.succ)) (V.time k.castSucc) t ω) := by
  rw [stoppedProcess_stoppedProcess_of_le_right fun ω ↦ V.mono ω k.castSucc_lt_succ.le]

/-- Step for [kallenberg2021], Theorem 20.2: for a step process `V` with optional times and bounded
coefficients, the elementary integral is a version of the integral `V · M`. -/
theorem isL2MartingaleIntegral_stepProcess_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (V : StepProcess 𝓕) (hV : ∀ k, ∃ C : ℝ, ∀ ω, |V.coeff k ω| ≤ C) :
    IsL2MartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  choose C hC using hV
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  have hstop (k : Fin V.length) := (isPredictableCovariation_stoppedProcess h𝓕 hM hM hQ (V.isStoppingTime k.succ)).1
  have hX (k : Fin V.length) : IsLocalL2Martingale 𝓕 P fun t ω ↦
      V.coeff k ω * (stoppedProcess M (V.time k.succ) t ω - stoppedProcess M (V.time k.castSucc) t ω) := by
    rw [integral_term_eq]
    exact isLocalL2Martingale_mul_sub_stoppedProcess h𝓕 (hstop k) (V.isStoppingTime k.castSucc) (V.measurable_coeff k) (hC k)
  have hsum := isLocalL2Martingale_and_isPredictableCovariation_finset_sum h𝓕 Finset.univ hX
  have hpred : IsLocallyBoundedPredictable 𝓕 P V.toProcess := by
    refine ⟨⟨_, (stepProcess_isStronglyPredictable_and_zero V).1, .of_forall fun _ _ ↦ rfl⟩, fun _ _ ↦ ⊤,
      isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ⟨∑ k, C k, .of_forall fun ω t _ _ ↦ ?_⟩⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs
    · exact hC k ω
    · simpa using (abs_nonneg _).trans (hC k ω)
  refine ⟨hM, isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM hpred, hsum.1,
    .of_forall fun ω ↦ (stepProcess_integral_basic V M ω).1, fun N D hN hD ↦ ?_⟩
  have h1 := hsum.2 N
    (fun k t ω ↦ V.coeff k ω * (stoppedProcess D (V.time k.succ) t ω - stoppedProcess D (V.time k.castSucc) t ω)) hN fun k ↦ by
      rw [integral_term_eq, integral_term_eq]
      exact isPredictableCovariation_mul_sub_stoppedProcess h𝓕 (hstop k) hN
        (isPredictableCovariation_stoppedProcess h𝓕 hM hN hD (V.isStoppingTime k.succ)).2.1
        (V.isStoppingTime k.castSucc) (V.measurable_coeff k)
  refine IsPredictableCovariation.congr h𝓕 h1 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [hD.isCadlag_compensator, hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h2 h3 t
  exact (finiteVariationIntegral_toProcess V D h3 h2.isRightContinuous t).symm

/-- Step for [kallenberg2021], Theorem 20.2: for a bounded step process `V` with optional times, the
elementary integral is a version of the integral `V · M`. The coefficients on the empty intervals
are arbitrary. -/
theorem isL2MartingaleIntegral_stepProcess_of_bounded_toProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (V : StepProcess 𝓕) {C : ℝ} (hV : ∀ t ω, |V.toProcess t ω| ≤ C) :
    IsL2MartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  let W : StepProcess 𝓕 :=
    { length := V.length
      time := V.time
      coeff := fun k ω ↦ max (-C) (min C (V.coeff k ω))
      isStoppingTime := V.isStoppingTime
      mono := V.mono
      measurable_coeff := fun k ↦ measurable_const.max (measurable_const.min (V.measurable_coeff k)) }
  have hW (k : Fin V.length) (ω : Ω) (h : V.time k.castSucc ω < V.time k.succ ω) :
      max (-C) (min C (V.coeff k ω)) = V.coeff k ω := by
    obtain ⟨t, ht⟩ := exists_toProcess_eq_coeff V k h
    have h1 := abs_le.1 (ht ▸ hV t ω)
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have h1 : W.toProcess = V.toProcess := by
    funext t ω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω
    · exact (Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from h) _).trans
        ((hW k ω (h.1.trans_le h.2)).trans
          (Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from h) _).symm)
    · exact (Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from h) _).trans
        (Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from h) _).symm
  have h2 : W.integral M = V.integral M := by
    funext t ω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change max (-C) (min C (V.coeff k ω)) * (stoppedProcess M (V.time k.succ) t ω - stoppedProcess M (V.time k.castSucc) t ω) = _
    rcases (V.mono ω k.castSucc_lt_succ.le).lt_or_eq with h | h
    · rw [hW k ω h]
    · rw [stoppedProcess_congr_time (M := M) h t, sub_self, mul_zero, mul_zero]
  rw [← h1, ← h2]
  refine isL2MartingaleIntegral_stepProcess_of_bounded h𝓕 hM W fun k ↦ ⟨|C|, fun ω ↦ ?_⟩
  change |max (-C) (min C (V.coeff k ω))| ≤ |C|
  rw [abs_le]
  exact ⟨(neg_abs_le_neg C).trans (le_max_left _ _), max_le (neg_le_abs C) ((min_le_left _ _).trans (le_abs_self C))⟩

/-- [kallenberg2021], Theorem 20.2: the integral `V · M` extends the elementary predictable integral
on the class `𝓔`. -/
theorem isL2MartingaleIntegral_of_isElementary (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    {V : StepProcess 𝓕} (hV : V.IsElementary) : IsL2MartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  obtain ⟨C, hC⟩ := hV.bounded
  exact isL2MartingaleIntegral_stepProcess_of_bounded_toProcess h𝓕 hM V hC

end Steps

/-! ### Differences of elementary processes -/

section Difference

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The values of a step process, with the indicator of `{c ; c < t}` at the times. -/
private lemma toProcess_eq_sum_indicator (V : StepProcess 𝓕) (t : ℝ≥0) (ω : Ω) :
    V.toProcess t ω = ∑ k, V.coeff k ω * ((Set.Iio (t : WithTop ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) (V.time k.castSucc ω) -
      (Set.Iio (t : WithTop ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) (V.time k.succ ω)) := by
  classical
  rw [toProcess_eq_sum_sub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_Iio]

/-- A finite sum of terms `ξ_i 1 {t > d_i}`, with fixed times `d_i` in any order, is a step process.
-/
private lemma exists_stepProcess_eq_sum_of_const {ι : Type*} [Fintype ι] (d : ι → WithTop ℝ≥0) (ξ : ι → Ω → ℝ)
    (hd : ∀ i, IsStoppingTime 𝓕 fun _ : Ω ↦ d i) (hξ : ∀ i, Measurable[(hd i).ambientSpace] (ξ i)) :
    ∃ U : StepProcess 𝓕, (∀ (t : ℝ≥0) ω, U.toProcess t ω =
        ∑ i, ξ i ω * (Set.Iio (t : WithTop ℝ≥0)).indicator (fun _ ↦ (1 : ℝ)) (d i)) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω,
        U.integral X t ω = ∑ i, ξ i ω * (X t ω - stoppedProcess X (fun _ ↦ d i) t ω) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (d ∘ e)).trans e
  have hf : Monotone fun k ↦ d (f k) := Tuple.monotone_sort (d ∘ e)
  obtain ⟨U, h1, h2⟩ := exists_stepProcess_eq_sum (τ := fun k _ ↦ d (f k)) (fun k ↦ hd (f k)) (fun _ ↦ hf)
    (ξ := fun k ↦ ξ (f k)) fun k ↦ hξ (f k)
  refine ⟨U, fun t ω ↦ ?_, fun X t ω ↦ ?_⟩
  · rw [h1, ← f.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : d (f k) < t
    · rw [Set.indicator_of_mem (show d (f k) ∈ Set.Iio (t : WithTop ℝ≥0) from h), mul_one]
      exact Set.indicator_of_mem (show ω ∈ {_ω : Ω | d (f k) < t} from h) _
    · rw [Set.indicator_of_notMem (show d (f k) ∉ Set.Iio (t : WithTop ℝ≥0) from h), mul_zero]
      exact Set.indicator_of_notMem (show ω ∉ {_ω : Ω | d (f k) < t} from h) _
  · rw [h2, ← f.sum_comp]

/-- The difference of two elementary processes is a bounded step process, and its elementary
integral is the difference of the integrals. -/
theorem exists_stepProcess_eq_sub_of_isElementary {W W' : StepProcess 𝓕} (hW : W.IsElementary) (hW' : W'.IsElementary) :
    ∃ U : StepProcess 𝓕, (∃ C : ℝ, ∀ t ω, |U.toProcess t ω| ≤ C) ∧
      (∀ t ω, U.toProcess t ω = W.toProcess t ω - W'.toProcess t ω) ∧
        ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω, U.integral X t ω = W.integral X t ω - W'.integral X t ω := by
  obtain ⟨C, hC⟩ := hW.bounded
  obtain ⟨C', hC'⟩ := hW'.bounded
  choose a ha using hW.exists_time_eq
  choose b hb using hW'.exists_time_eq
  have ha' (k) : W.time k = fun _ ↦ a k := funext (ha k)
  have hb' (k) : W'.time k = fun _ ↦ b k := funext (hb k)
  have hsa (k) : IsStoppingTime 𝓕 fun _ : Ω ↦ a k := ha' k ▸ W.isStoppingTime k
  have hsb (k) : IsStoppingTime 𝓕 fun _ : Ω ↦ b k := hb' k ▸ W'.isStoppingTime k
  let d : (Fin W.length ⊕ Fin W.length) ⊕ (Fin W'.length ⊕ Fin W'.length) → WithTop ℝ≥0 :=
    Sum.elim (Sum.elim (fun k ↦ a k.castSucc) fun k ↦ a k.succ) (Sum.elim (fun k ↦ b k.castSucc) fun k ↦ b k.succ)
  let ξ : (Fin W.length ⊕ Fin W.length) ⊕ (Fin W'.length ⊕ Fin W'.length) → Ω → ℝ :=
    Sum.elim (Sum.elim (fun k ↦ W.coeff k) fun k ω ↦ -W.coeff k ω) (Sum.elim (fun k ω ↦ -W'.coeff k ω) fun k ↦ W'.coeff k)
  have hd : ∀ i, IsStoppingTime 𝓕 fun _ : Ω ↦ d i := by
    rintro ((k | k) | (k | k))
    exacts [hsa _, hsa _, hsb _, hsb _]
  have hξ : ∀ i, Measurable[(hd i).ambientSpace] (ξ i) := by
    rintro ((k | k) | (k | k))
    · exact (W.measurable_coeff k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun ω ↦ (ha _ ω).le) le_rfl
    · exact ((W.measurable_coeff k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono _ (hd (.inl (.inr k))) fun ω ↦
        (W.mono ω k.castSucc_lt_succ.le).trans (ha _ ω).le) le_rfl).neg
    · exact ((W'.measurable_coeff k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono _ (hd (.inr (.inl k))) fun ω ↦
        (hb _ ω).le) le_rfl).neg
    · exact (W'.measurable_coeff k).mono (Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun ω ↦
        (W'.mono ω k.castSucc_lt_succ.le).trans (hb _ ω).le) le_rfl
  obtain ⟨U, h1, h2⟩ := exists_stepProcess_eq_sum_of_const d ξ hd hξ
  have h3 (t : ℝ≥0) (ω : Ω) : U.toProcess t ω = W.toProcess t ω - W'.toProcess t ω := by
    rw [h1, toProcess_eq_sum_indicator, toProcess_eq_sum_indicator]
    simp only [Fintype.sum_sum_type, d, ξ, Sum.elim_inl, Sum.elim_inr, ha, hb, mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring
  refine ⟨U, ⟨C + C', fun t ω ↦ ?_⟩, h3, fun X t ω ↦ ?_⟩
  · rw [h3]
    exact (abs_sub _ _).trans (add_le_add (hC t ω) (hC' t ω))
  · rw [h2, integral_eq_sum_sub, integral_eq_sum_sub]
    simp only [Fintype.sum_sum_type, d, ξ, Sum.elim_inl, Sum.elim_inr, ha', hb', mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring

variable {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For elementary processes `W` and `W'`, the process `W · M - W' · M` is a version of the integral
`(W - W') · M`. -/
theorem isL2MartingaleIntegral_sub_of_isElementary (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) {W W' : StepProcess 𝓕} (hW : W.IsElementary) (hW' : W'.IsElementary) :
    IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ W.toProcess t ω - W'.toProcess t ω)
      fun t ω ↦ W.integral M t ω - W'.integral M t ω := by
  obtain ⟨U, ⟨C, hC⟩, h1, h2⟩ := exists_stepProcess_eq_sub_of_isElementary hW hW'
  have h := isL2MartingaleIntegral_stepProcess_of_bounded_toProcess h𝓕 hM U hC
  rwa [show U.toProcess = fun t ω ↦ W.toProcess t ω - W'.toProcess t ω from funext fun t ↦ funext (h1 t),
    show U.integral M = fun t ω ↦ W.integral M t ω - W'.integral M t ω from funext fun t ↦ funext (h2 M t)] at h

end Difference

end Kallenberg.Internal.Semimartingales
