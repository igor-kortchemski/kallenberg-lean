/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.ExponentialCoefficientBounds
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.DoleansExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Kallenberg.Internal.Semimartingales.CovariationMartingale
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
public import Kallenberg.Internal.Semimartingales.JumpSums

/-! # The exponential super-martingale for the optional bracket

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ExponentialInequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section DoleansSupermartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.8 and Lemma 20.19: for a regular local martingale starting
at zero whose jumps are at least `-1`, its Doléans exponential is a nonnegative supermartingale
starting at `1`. -/
theorem supermartingale_doleansExponential_of_neg_one_le_pathJump (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hjump : ∀ᵐ ω ∂P, ∀ t, -1 ≤ pathJump (fun s ↦ M s ω) t)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    Supermartingale (doleansExponential M Q) 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ doleansExponential M Q t ω) ∧ doleansExponential M Q 0 =ᵐ[P] 1 := by
  let Z := doleansExponential M Q
  have hX : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨I, hI, hZI⟩ := (isDoleansSolution_doleansExponential_and_iff_indistinguishable h𝓕 hX hM₀ hQ).1
  have hIl : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hM hI
  have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω := ae_isRightContinuous_of_isPredictableIntegral h𝓕 hI
  have hconst : IsLocalMartingale 𝓕 P fun _ : ℝ≥0 ↦ fun _ : Ω ↦ (1 : ℝ) :=
    isLocalMartingale_of_martingale (martingale_const 𝓕 P (1 : ℝ))
  have hsum : IsLocalMartingale 𝓕 P fun t ω ↦ 1 + I t ω := IsLocalMartingale.add h𝓕 hconst hIl
    (.of_forall fun _ ↦ IsRightContinuous.const) hIrc
  have hZl : IsLocalMartingale 𝓕 P Z := IsLocalMartingale.congr_indistinguishable h𝓕 hsum hZI.symm
  have hZn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω := by
    filter_upwards [hjump] with ω hω t
    exact mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun s ↦ mul_nonneg (by linarith [hω (s : ℝ≥0)]) (Real.exp_pos _).le)
  have hI₀ : ∀ᵐ ω ∂P, I 0 ω = 0 :=
    ((exists_isPredictableIntegral_and_unique h𝓕 hX hI.1).2.2 I hI).2
  have hZ₀ : Z 0 =ᵐ[P] 1 := by
    filter_upwards [hZI, hI₀] with ω h1 h2
    change doleansExponential M Q 0 ω = 1
    rw [h1 0, h2, add_zero]
  exact ⟨supermartingale_of_isLocalMartingale_of_nonneg hZl hZn ((integrable_const 1).congr hZ₀.symm), hZn, hZ₀⟩

/-- [kallenberg2021], after Theorem 20.8: when all jumps are strictly greater than `-1`, the Doléans
exponential is the exponential of its continuous part and the absolutely convergent sum of the
logarithms of its jump factors. -/
theorem ae_doleansExponential_eq_exp_add_tsum_of_neg_one_lt_pathJump (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, -1 < pathJump (fun s ↦ M s ω) t)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (doleansExponential M Q t ω = Real.exp (M t ω - finiteVariationContinuousPart Q t ω / 2 +
        ∑' s : Set.Iic t, (Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
          pathJump (fun r ↦ M r ω) (s : ℝ≥0)))) ∧
      Summable fun s : Set.Iic t ↦ |Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
        pathJump (fun r ↦ M r ω) (s : ℝ≥0)| := by
  have hX : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  filter_upwards [ae_multipliable_doleansExponential h𝓕 hX, hjump] with ω hmult hj
  intro t
  let j : ℝ≥0 → ℝ := fun s ↦ pathJump (fun r ↦ M r ω) s
  let F : Set.Iic t → ℝ := fun s ↦ (1 + j s) * Real.exp (-j s)
  have hFpos : ∀ s, 0 < F s := fun s ↦ mul_pos (by linarith [hj (s : ℝ≥0)]) (Real.exp_pos _)
  have hsumF : Summable fun s ↦ F s - 1 := by
    have hnorm : Summable fun s ↦ ‖F s - 1‖ := by
      simpa only [Real.norm_eq_abs, F, j] using (hmult t).1
    exact hnorm.of_norm
  have hlogF : Summable fun s ↦ Real.log (F s) := by
    refine (Real.summable_log_one_add_of_summable hsumF).congr fun s ↦ ?_
    congr 2
    ring
  have hlogid : ∀ s : Set.Iic t, Real.log (F s) = Real.log (1 + j (s : ℝ≥0)) - j (s : ℝ≥0) := by
    intro s
    change Real.log ((1 + j (s : ℝ≥0)) * Real.exp (-j (s : ℝ≥0))) = _
    rw [Real.log_mul (ne_of_gt (by linarith [hj (s : ℝ≥0)])) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hsum : Summable fun s : Set.Iic t ↦ Real.log (1 + j (s : ℝ≥0)) - j (s : ℝ≥0) := hlogF.congr hlogid
  have hprod : Real.exp (∑' s : Set.Iic t, (Real.log (1 + j (s : ℝ≥0)) - j (s : ℝ≥0))) = ∏' s, F s := by
    calc Real.exp (∑' s : Set.Iic t, (Real.log (1 + j (s : ℝ≥0)) - j (s : ℝ≥0))) =
        Real.exp (∑' s, Real.log (F s)) := by
          congr 1
          exact tsum_congr fun s ↦ (hlogid s).symm
      _ = ∏' s, F s := Real.rexp_tsum_eq_tprod hFpos hlogF
  refine ⟨?_, hsum.abs⟩
  simp only [doleansExponential]
  rw [← hprod, ← Real.exp_add]

/-- [kallenberg2021], Lemma 20.19, the process `X`, for `c = 1`: the exponential restricted to the
set where the optional bracket vanishes is a supermartingale when all jumps are at least `-1`. -/
theorem supermartingale_exp_indicator_of_neg_one_le_pathJump (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hjump : ∀ᵐ ω ∂P, ∀ t, -1 ≤ pathJump (fun s ↦ M s ω) t)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    Supermartingale (fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω) 𝓕 P := by
  let Z := doleansExponential M Q
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ {ω | Q t ω = 0}.indicator (fun _ ↦ (1 : ℝ)) ω
  obtain ⟨hZs, hZn, hZ₀⟩ := supermartingale_doleansExponential_of_neg_one_le_pathJump h𝓕 hM hM₀ hjump hQ
  have hX : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQa, hQc, hQ₀, hQv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ
  have hQm := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω := by
    filter_upwards [hQm, hQ₀] with ω hm h0 t
    simpa only [h0] using hm (zero_le : (0 : ℝ≥0) ≤ t)
  have hEa : Adapted 𝓕 E := by
    intro t
    exact (measurable_const.indicator ((hQa t) measurableSet_eq))
  have hEanti : ∀ᵐ ω ∂P, Antitone fun t ↦ E t ω := by
    filter_upwards [hQm, hQn] with ω hm hn
    intro s t hst
    by_cases ht : Q t ω = 0
    · have hs : Q s ω = 0 := le_antisymm ((hm hst).trans_eq ht) (hn s)
      simp [E, ht, hs]
    · have hEt : E t ω = 0 := by simp [E, ht]
      change E t ω ≤ E s ω
      rw [hEt]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hE01 : ∀ᵐ ω ∂P, ∀ t, E t ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with ω
    intro t
    by_cases ht : Q t ω = 0 <;> simp [E, ht]
  have hEZ : Supermartingale (fun t ω ↦ E t ω * Z t ω) 𝓕 P :=
    supermartingale_mul_of_antitone hZs (fun t ↦ hZn.mono fun ω h ↦ h t) hEa hEanti hE01
  have hEq : Indistinguishable P (fun t ω ↦ E t ω * Z t ω)
      (fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω) := by
    filter_upwards [hQm, hQc, hQ₀, ae_pathJump_optionalCovariation h𝓕 hQ] with ω hm hmc h0 hΔQ
    intro t
    by_cases ht : Q t ω = 0
    · have hΔQ0 : ∀ s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0) = 0 := by
        intro s
        by_cases hs0 : (s : ℝ≥0) = 0
        · simp [hs0, Kallenberg.Internal.Compensator.pathJump_zero]
        have hsub : {(s : ℝ≥0)} ⊆ Set.Ioc 0 t := Set.singleton_subset_iff.2 ⟨pos_iff_ne_zero.2 hs0, s.2⟩
        have hmeasure : pathMeasure (fun r ↦ Q r ω) (Set.Ioc 0 t) = 0 := by
          rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hmc.isRightContinuous).1 0 t, h0, ht]
          simp
        have hsingleton : pathMeasure (fun r ↦ Q r ω) {(s : ℝ≥0)} = 0 := measure_mono_null hsub hmeasure
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hmc.isRightContinuous).2.1 (s : ℝ≥0)] at hsingleton
        have hn : 0 ≤ pathJump (fun r ↦ Q r ω) (s : ℝ≥0) := sub_nonneg.2 (hm.leftLim_le le_rfl)
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 hsingleton) hn
      have hΔM : ∀ s : Set.Iic t, pathJump (fun r ↦ M r ω) (s : ℝ≥0) = 0 := by
        intro s
        have hsq : pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 = 0 := by
          rw [pow_two, ← hΔQ (s : ℝ≥0), hΔQ0 s]
        exact sq_eq_zero_iff.1 hsq
      have hsumQ : (∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)) = 0 := by
        rw [tsum_congr hΔQ0]
        simp
      have hprod : (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) *
          Real.exp (-pathJump (fun r ↦ M r ω) (s : ℝ≥0))) = 1 := by
        simp only [hΔM, add_zero, one_mul, neg_zero, Real.exp_zero, tprod_one]
      have hZeq : Z t ω = Real.exp (M t ω) := by
        simp only [Z, doleansExponential, finiteVariationContinuousPart, ht, hsumQ, sub_zero, hprod, mul_one,
          zero_div, sub_zero]
      simp [E, ht, hZeq]
    · simp [E, ht]
  exact hEZ.congr (stronglyAdapted_of_indistinguishable h𝓕 hEZ.stronglyAdapted hEq)
    (fun t ↦ hEq.ae_eq_eval t)

/-- [kallenberg2021], Lemma 20.19, the process `X`, for `c < 1`: the exponential with the
optional-bracket correction is a supermartingale for a regular local martingale whose jumps are
bounded by `c`. -/
theorem supermartingale_exp_sub_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P M M Q) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hc₁ : c < 1) :
    Supermartingale (fun t ω ↦ Real.exp (M t ω - optionalExponentCoeff c * Q t ω)) 𝓕 P := by
  let f := optionalExponentCoeff c
  let Z := doleansExponential M Q
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (M t ω - f * Q t ω)
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω / Z t ω
  let B : Ω → ℝ≥0 → ℝ := fun ω t ↦ -(f - 1 / 2) * finiteVariationContinuousPart Q t ω +
    ∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
      f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 -
      Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)))
  have hc0 : 0 ≤ c := by
    obtain ⟨ω, hω⟩ := hc.exists
    have h0 := hω 0
    rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero] at h0
    exact h0
  have hjumpGt : ∀ᵐ ω ∂P, ∀ t, -1 < pathJump (fun s ↦ M s ω) t := by
    filter_upwards [hc] with ω hω t
    have hl := (abs_le.mp (hω t)).1
    linarith
  have hjumpLe : ∀ᵐ ω ∂P, ∀ t, -1 ≤ pathJump (fun s ↦ M s ω) t := hjumpGt.mono fun ω h t ↦ (h t).le
  have hf : 1 / 2 ≤ f :=
    (continuousOn_exponentCoeff_and_exp_le.2.2.1 c 0 hc₁ (by simpa using hc0)).1
  obtain ⟨hZs, hZn, -⟩ := supermartingale_doleansExponential_of_neg_one_le_pathJump h𝓕 hM hM₀ hjumpLe hQ
  have hform := ae_doleansExponential_eq_exp_add_tsum_of_neg_one_lt_pathJump h𝓕 hjumpGt hQ
  have hX : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hQa : Adapted 𝓕 Q := ((exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ).1
  have hQm := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQc := ae_isCadlag_of_isOptionalCovariation h𝓕 hQ
  have hQ₀ := ((exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ).2.2.1
  have hXa : StronglyAdapted 𝓕 X := by
    intro t
    exact (((hM.stronglyAdapted t).measurable.sub (measurable_const.mul (hQa t))).exp).stronglyMeasurable
  have hEa : Adapted 𝓕 E := fun t ↦ (hXa t).measurable.div (hZs.stronglyAdapted t).measurable
  have hgood : ∀ᵐ ω ∂P, (∀ t, E t ω = Real.exp (B ω t)) ∧ Antitone (B ω) ∧
      (∀ t, B ω t ≤ 0) ∧ ∀ t, 0 < Z t ω := by
    filter_upwards [hform, hc, ae_tsum_sq_pathJump_le h𝓕 hQ, hQm, hQc, hQ₀,
      ae_pathJump_optionalCovariation h𝓕 hQ] with ω hform hj hsq hm hmc h0 hΔQ
    have hL (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) - pathJump (fun r ↦ M r ω) (s : ℝ≥0) := by
      have hn : Summable fun s : Set.Iic t ↦ ‖Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
          pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using (hform t).2
      exact hn.of_norm
    have hD (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        pathJump (fun r ↦ M r ω) (s : ℝ≥0) - f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 -
        Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) := by
      refine ((hL t).neg.sub ((hsq t).1.mul_left f)).congr fun s ↦ ?_
      ring
    have hDn (s : ℝ≥0) : pathJump (fun r ↦ M r ω) s - f * pathJump (fun r ↦ M r ω) s ^ 2 -
        Real.log (1 + pathJump (fun r ↦ M r ω) s) ≤ 0 := by
      have hpos : 0 < 1 + pathJump (fun r ↦ M r ω) s := by
        have hl := (abs_le.mp (hj s)).1
        linarith
      have hexp := (continuousOn_exponentCoeff_and_exp_le.2.2.1 c
        (pathJump (fun r ↦ M r ω) s) hc₁ (hj s)).2
      have hlog := (Real.le_log_iff_exp_le hpos).2 hexp
      exact sub_nonpos.mpr hlog
    have hDanti : Antitone fun (t : ℝ≥0) ↦ ∑' s : Set.Iic t,
        (pathJump (fun r ↦ M r ω) (s : ℝ≥0) - f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 -
        Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0))) := antitone_tsum_Iic_of_nonpos hDn hD
    have hQcm : Monotone fun t ↦ finiteVariationContinuousPart Q t ω :=
      monotone_finiteVariationContinuousPart hm hmc.isRightContinuous
    have hQc0 : finiteVariationContinuousPart Q 0 ω = 0 := by
      rw [(continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
        (locallyBoundedVariationOn_of_monotone hm) hmc.isRightContinuous).2.2.1, h0]
    have hQcn (t : ℝ≥0) : 0 ≤ finiteVariationContinuousPart Q t ω := by
      have hle := hQcm (zero_le : (0 : ℝ≥0) ≤ t)
      change finiteVariationContinuousPart Q 0 ω ≤ finiteVariationContinuousPart Q t ω at hle
      rwa [hQc0] at hle
    have hEform : ∀ t, E t ω = Real.exp (B ω t) := by
      intro t
      have hQcEq : finiteVariationContinuousPart Q t ω = Q t ω -
          ∑' s : Set.Iic t, pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
        simp only [finiteVariationContinuousPart]
        congr 1
        exact tsum_congr fun s ↦ by rw [hΔQ (s : ℝ≥0), pow_two]
      have hZform := (hform t).1
      have hDform : (∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
          f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 -
          Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)))) =
          -(∑' s : Set.Iic t, (Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
            pathJump (fun r ↦ M r ω) (s : ℝ≥0))) -
          f * ∑' s : Set.Iic t, pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
        calc
          _ = ∑' s : Set.Iic t, (-(Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
              pathJump (fun r ↦ M r ω) (s : ℝ≥0)) - f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2) :=
            tsum_congr fun s ↦ by ring
          _ = (∑' s : Set.Iic t, -(Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)) -
              pathJump (fun r ↦ M r ω) (s : ℝ≥0))) -
              ∑' s : Set.Iic t, f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 :=
            Summable.tsum_sub (hL t).neg ((hsq t).1.mul_left f)
          _ = _ := by rw [tsum_neg, tsum_mul_left]
      simp only [E, X, B, Z]
      rw [hZform, ← Real.exp_sub]
      congr 1
      rw [hQcEq, hDform]
      ring
    have hBanti : Antitone (B ω) := by
      intro s t hst
      have ha : 0 ≤ f - 1 / 2 := sub_nonneg.mpr hf
      have h1 : -(f - 1 / 2) * finiteVariationContinuousPart Q t ω ≤
          -(f - 1 / 2) * finiteVariationContinuousPart Q s ω := by
        have h2 := mul_le_mul_of_nonneg_left (hQcm hst) ha
        linarith
      have h2 := hDanti hst
      dsimp only [B]
      linarith
    have hBn : ∀ t, B ω t ≤ 0 := by
      intro t
      have ha : 0 ≤ f - 1 / 2 := sub_nonneg.mpr hf
      have h1 : -(f - 1 / 2) * finiteVariationContinuousPart Q t ω ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hQcn t)
      have h2 : (∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
          f * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 -
          Real.log (1 + pathJump (fun r ↦ M r ω) (s : ℝ≥0)))) ≤ 0 :=
        tsum_nonpos fun s ↦ hDn (s : ℝ≥0)
      dsimp only [B]
      linarith
    have hZpos : ∀ t, 0 < Z t ω := by
      intro t
      change 0 < doleansExponential M Q t ω
      rw [(hform t).1]
      exact Real.exp_pos _
    exact ⟨hEform, hBanti, hBn, hZpos⟩
  have hEanti : ∀ᵐ ω ∂P, Antitone fun t ↦ E t ω := by
    filter_upwards [hgood] with ω h
    intro s t hst
    change E t ω ≤ E s ω
    rw [h.1 s, h.1 t]
    exact Real.exp_le_exp.mpr (h.2.1 hst)
  have hE01 : ∀ᵐ ω ∂P, ∀ t, E t ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hgood] with ω h
    intro t
    rw [h.1 t]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (h.2.2.1 t)⟩
  have hEZ : Supermartingale (fun t ω ↦ E t ω * Z t ω) 𝓕 P :=
    supermartingale_mul_of_antitone hZs (fun t ↦ hZn.mono fun ω h ↦ h t) hEa hEanti hE01
  have hEq : Indistinguishable P (fun t ω ↦ E t ω * Z t ω) X := by
    filter_upwards [hgood] with ω h
    intro t
    simp only [E]
    exact div_mul_cancel₀ _ (ne_of_gt (h.2.2.2 t))
  exact hEZ.congr hXa (fun t ↦ hEq.ae_eq_eval t)

end DoleansSupermartingale

end Kallenberg.Internal.Semimartingales
