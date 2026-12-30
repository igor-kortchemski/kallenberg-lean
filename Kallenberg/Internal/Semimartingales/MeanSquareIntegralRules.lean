/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ElementaryMeanSquareIntegrals

/-! # Bilinearity, chain rule and stopping for the L² integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Predictable processes: products and indicators -/

section Predictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A product of predictable processes is predictable. -/
theorem isPredictableProcess_mul {U V : ℝ≥0 → Ω → ℝ} (hU : IsPredictableProcess 𝓕 P U) (hV : IsPredictableProcess 𝓕 P V) :
    IsPredictableProcess 𝓕 P fun t ω ↦ U t ω * V t ω := by
  obtain ⟨U', hU', hUU'⟩ := hU
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ U' t ω * V' t ω, StronglyMeasurable.mul hU' hV', ?_⟩
  filter_upwards [hUU', hVV'] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- For a predictable process `V` and an optional time `τ`, the process `V 1_{[0, τ]}` is
predictable. -/
theorem isPredictableProcess_indicator_le_time {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableProcess 𝓕 P fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω := by
  classical
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V' t) ω, ?_, ?_⟩
  · have h1 := StronglyMeasurable.indicator hV' (Kallenberg.Internal.Compensator.measurableSet_predictable_lt_time hτ).compl
    have h2 : Function.uncurry (fun (t : ℝ≥0) ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V' t) ω) =
        ({p : ℝ≥0 × Ω | τ p.2 < p.1}ᶜ).indicator (Function.uncurry V') := by
      funext p
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [IsStronglyPredictable, h2]
    exact h1
  · filter_upwards [hVV'] with ω h t
    simp only [Set.indicator_apply, h t]

end Predictable

/-! ### Paths -/

section Paths

variable {Ω : Type*}

/-- For a nondecreasing right-continuous path `q` and `y = ∫ v² dq`, finite, one has
`∫ u² dy = ∫ (u v)² dq`. -/
theorem lintegral_sq_pathMeasure_toReal_lintegral_sq {q u v : ℝ≥0 → ℝ} (hq : Monotone q) (hrc : IsRightContinuous q)
    (hu : Measurable u) (hv : Measurable v) (hfin : ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂pathMeasure q < ∞) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖u s‖ₑ ^ 2 ∂pathMeasure (fun t ↦ (∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂pathMeasure q).toReal) =
      ∫⁻ s in Set.Ioc 0 t, ‖u s * v s‖ₑ ^ 2 ∂pathMeasure q := by
  have hv2 : Measurable fun s ↦ ‖v s‖ₑ ^ 2 := hv.enorm.pow_const 2
  have h1 (t : ℝ≥0) : (pathMeasure q).withDensity (fun s ↦ ‖v s‖ₑ ^ 2) (Set.Ioc 0 t) =
      ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂pathMeasure q := withDensity_apply _ measurableSet_Ioc
  have h2 := (pathMeasure_toReal_measure_Ioc (ν := (pathMeasure q).withDensity fun s ↦ ‖v s‖ₑ ^ 2)
    (withDensity_absolutelyContinuous _ _ (pathMeasure_singleton_zero hq hrc))
    fun t ↦ by rw [h1]; exact (hfin t).ne).2.2
  simp only [h1] at h2
  rw [h2, setLIntegral_withDensity_eq_setLIntegral_mul _ hv2 (hu.enorm.pow_const 2) measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  rw [Pi.mul_apply, enorm_mul, mul_pow, mul_comm]

/-- The Stieltjes integral of `V 1_{[0, τ]}` is the integral of `V`, stopped at `τ`. -/
theorem finiteVariationIntegral_indicator_le_time (V A : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun s ω ↦ {ω | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (V s) ω) A t ω =
      stoppedProcess (finiteVariationIntegral V A) τ t ω := by
  classical
  simp only [finiteVariationIntegral, stoppedProcess]
  cases hτ : τ ω with
  | top =>
    rw [untopA_min_top]
    refine pathIntegral_congr _ fun s _ _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hτ, le_top, ite_true]
  | coe c =>
    rw [untopA_min_coe, ← pathIntegral_indicator_Iic]
    refine pathIntegral_congr _ fun s _ _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hτ, Set.mem_Iic, WithTop.coe_le_coe]

/-- For a nondecreasing right-continuous path, the measure of the stopped path is at most that of
the path. -/
theorem pathMeasure_stoppedProcess_le {Q : ℝ≥0 → Ω → ℝ} {ω : Ω} (hQ : Monotone fun t ↦ Q t ω)
    (hrc : IsRightContinuous fun t ↦ Q t ω) (τ : Ω → WithTop ℝ≥0) :
    pathMeasure (fun t ↦ stoppedProcess Q τ t ω) ≤ pathMeasure fun t ↦ Q t ω := by
  simp only [stoppedProcess]
  cases τ ω with
  | top => simp only [untopA_min_top, le_refl]
  | coe c =>
    simp only [untopA_min_coe]
    have hvar := locallyBoundedVariationOn_of_monotone hQ
    have hmono : Monotone fun t ↦ Q (min t c) ω := fun s t hst ↦ hQ (min_le_min_right c hst)
    have hrc' : IsRightContinuous fun t ↦ Q (min t c) ω := by
      have h := isRightContinuous_stoppedProcess (M := Q) (ω := ω) hrc fun _ ↦ (c : WithTop ℝ≥0)
      simpa only [stoppedProcess, untopA_min_coe] using h
    rw [← ((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hmono) hrc').2.2.2 hmono).1,
      ← ((pathIntegral_spec hvar hrc).2.2.2 hQ).1, pathVariationMeasure_stop hvar hrc c]
    exact Measure.restrict_le_self

end Paths

section Algebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Bilinearity -/

/-- [kallenberg2021], Theorem 20.2: the integral `V · M` is bilinear. In particular `a U + b V` is
in `L²(M)`, and `V` is in `L²(a M + b N)`. -/
theorem isL2MartingaleIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J K : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M U I) (hJ : IsL2MartingaleIntegral 𝓕 P M V J)
    (hK : IsL2MartingaleIntegral 𝓕 P N V K) (a b : ℝ) :
    IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V fun t ω ↦ a * J t ω + b * K t ω := by
  have hM := hI.integrator
  have hN := hK.integrator
  constructor
  · refine ⟨hM, isPredictableL2Integrand_add h𝓕 hM (isPredictableL2Integrand_const_mul hI.integrand a)
      (isPredictableL2Integrand_const_mul hJ.integrand b),
      (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hJ.isLocalL2Martingale).2 a b, ?_,
      fun L C hL hC ↦ ?_⟩
    · filter_upwards [hI.zero, hJ.zero] with ω h1 h2
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    · have h := isPredictableCovariation_linear h𝓕
        (hI.isPredictableCovariation L C hL hC) (hJ.isPredictableCovariation L C hL hC) a b
      refine IsPredictableCovariation.congr h𝓕 h (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
      filter_upwards [ae_integrableOn_predictableCovariation h𝓕 hM hL hI.integrand hC,
        ae_integrableOn_predictableCovariation h𝓕 hM hL hJ.integrand hC, hC.isCadlag_compensator,
        hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h1 h2 h3 h4 t
      simp only [finiteVariationIntegral]
      rw [pathIntegral_add h4 h3.isRightContinuous ((h1 t).const_mul a) ((h2 t).const_mul b), pathIntegral_const_mul,
        pathIntegral_const_mul]
  · have hMN := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).2 a b
    refine ⟨hMN, isPredictableL2Integrand_linear_integrator h𝓕 hM hN hJ.integrand hK.integrand a b,
      (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hJ.isLocalL2Martingale hK.isLocalL2Martingale).2 a b, ?_,
      fun L C hL hC ↦ ?_⟩
    · filter_upwards [hJ.zero, hK.zero] with ω h1 h2
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    · obtain ⟨C₁, hC₁⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hL).1
      obtain ⟨C₂, hC₂⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hN hL).1
      have hCC := (exists_isPredictableCovariation_and_unique h𝓕 hMN hL).2 _ _ hC
        (isPredictableCovariation_linear h𝓕 hC₁ hC₂ a b)
      have h := isPredictableCovariation_linear h𝓕
        (hJ.isPredictableCovariation L C₁ hL hC₁) (hK.isPredictableCovariation L C₂ hL hC₂) a b
      refine IsPredictableCovariation.congr h𝓕 h (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
      filter_upwards [ae_integrableOn_predictableCovariation h𝓕 hM hL hJ.integrand hC₁,
        ae_integrableOn_predictableCovariation h𝓕 hN hL hK.integrand hC₂, hC₁.isCadlag_compensator,
        hC₁.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hC₂.isCadlag_compensator,
        hC₂.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hCC] with ω h1 h2 h3 h4 h5 h6 h7 t
      have h8 (c : ℝ) {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
          (hi : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure x)) :
          IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ c * x s) := by
        rw [pathVariationMeasure_const_mul c hx hrc, IntegrableOn, Measure.restrict_smul]
        exact hi.integrable.smul_measure enorm_ne_top
      simp only [finiteVariationIntegral]
      rw [show (fun s ↦ C s ω) = fun s ↦ a * C₁ s ω + b * C₂ s ω from funext h7,
        pathIntegral_add_integrator (locallyBoundedVariationOn_const_mul h4 a) (h3.isRightContinuous.const_smul a)
          (locallyBoundedVariationOn_const_mul h6 b) (h5.isRightContinuous.const_smul b)
          (h8 a h4 h3.isRightContinuous (h1 t)) (h8 b h6 h5.isRightContinuous (h2 t)),
        pathIntegral_const_mul_integrator a _ h4 h3.isRightContinuous,
        pathIntegral_const_mul_integrator b _ h6 h5.isRightContinuous]

/-! ### Chain rule -/

/-- Step for [kallenberg2021], Theorem 20.2 (iii), integrands: for `J = V · M` and `U` predictable,
`U` is in `L²(J)` iff `U V` is in `L²(M)`. -/
theorem isPredictableL2Integrand_l2Integral_iff (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsL2MartingaleIntegral 𝓕 P M V J) :
    IsPredictableL2Integrand 𝓕 P J U ↔ IsPredictableL2Integrand 𝓕 P M fun t ω ↦ U t ω * V t ω := by
  have hM := hJ.integrator
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  have hR := isPredictableCovariation_l2Integral_self h𝓕 hJ hQ
  have key : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2)
      (fun t ω ↦ (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω).toReal) t ω =
        increasingIntegral (fun s ω ↦ ‖U s ω * V s ω‖ₑ ^ 2) Q t ω := by
    filter_upwards [ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ, hQ.isCadlag_compensator,
      ae_measurable_path_of_isPredictableProcess hU, ae_measurable_path_of_isPredictableProcess hJ.integrand.isPredictableProcess,
      ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hJ.integrand hQ] with ω h1 h2 h3 h4 h5 t
    exact lintegral_sq_pathMeasure_toReal_lintegral_sq h1 h2.isRightContinuous h3 h4 h5 t
  constructor
  · intro h
    refine ⟨isPredictableProcess_mul hU hJ.integrand.isPredictableProcess, Q, hQ, ?_⟩
    filter_upwards [key, ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hJ.isLocalL2Martingale h hR] with ω h1 h2 t
    rw [← h1 t]
    exact h2 t
  · intro h
    refine ⟨hU, _, hR, ?_⟩
    filter_upwards [key, ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM h hQ] with ω h1 h2 t
    rw [h1 t]
    exact h2 t

/-- [kallenberg2021], Theorem 20.2 (iii): `U · (V · M) = (U V) · M`. For `V` in `L²(M)`, `J = V · M`
and `U` predictable, `U` is in `L²(J)` iff `U V` is in `L²(M)`, and then the two integrals have the
same versions. -/
theorem isL2MartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsL2MartingaleIntegral 𝓕 P M V J) :
    (IsPredictableL2Integrand 𝓕 P J U ↔ IsPredictableL2Integrand 𝓕 P M fun t ω ↦ U t ω * V t ω) ∧
      (IsPredictableL2Integrand 𝓕 P J U → ∀ K : ℝ≥0 → Ω → ℝ,
        IsL2MartingaleIntegral 𝓕 P J U K ↔ IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) K) := by
  have hM := hJ.integrator
  have hiff := isPredictableL2Integrand_l2Integral_iff h𝓕 hU hJ
  refine ⟨hiff, fun hUJ K ↦ ?_⟩
  have hUV := hiff.1 hUJ
  have key {N C : ℝ≥0 → Ω → ℝ} (hN : IsLocalL2Martingale 𝓕 P N) (hC : IsPredictableCovariation 𝓕 P M N C) :
      Indistinguishable P (finiteVariationIntegral U (finiteVariationIntegral V C))
        (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C) := by
    filter_upwards [ae_integrableOn_predictableCovariation h𝓕 hM hN hJ.integrand hC,
      ae_integrableOn_predictableCovariation h𝓕 hM hN hUV hC, hC.isCadlag_compensator,
      hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h1 h2 h3 h4 t
    exact pathIntegral_pathIntegral h4 h3.isRightContinuous h1 (h2 t)
  constructor
  · intro hK
    refine ⟨hM, hUV, hK.isLocalL2Martingale, hK.zero, fun N C hN hC ↦ ?_⟩
    exact IsPredictableCovariation.congr h𝓕 (hK.isPredictableCovariation N _ hN (hJ.isPredictableCovariation N C hN hC))
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (key hN hC)
  · intro hK
    refine ⟨hJ.isLocalL2Martingale, hUJ, hK.isLocalL2Martingale, hK.zero, fun N C' hN hC' ↦ ?_⟩
    obtain ⟨C, hC⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hN).1
    have hCC := (exists_isPredictableCovariation_and_unique h𝓕 hJ.isLocalL2Martingale hN).2 _ _
      (hJ.isPredictableCovariation N C hN hC) hC'
    exact IsPredictableCovariation.congr h𝓕 (hK.isPredictableCovariation N C hN hC) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ _ ↦ rfl) ((key hN hC).symm.trans ((pathMeasure_congr_of_indistinguishable hCC).2.2 U))

/-! ### Stopping -/

/-- An integrand of `L²(M)` is in `L²(M^τ)`, for every optional time `τ`. -/
theorem isPredictableL2Integrand_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsPredictableL2Integrand 𝓕 P M V) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsPredictableL2Integrand 𝓕 P (stoppedProcess M τ) V := by
  obtain ⟨Q, hQ, hfin⟩ := hV.exists_lt_top
  refine ⟨hV.isPredictableProcess, _, (isPredictableCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2.2, ?_⟩
  filter_upwards [hfin, ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ, hQ.isCadlag_compensator] with ω h1 h2 h3 t
  exact lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono_measure
    (pathMeasure_stoppedProcess_le h2 h3.isRightContinuous τ) _) le_rfl) (h1 t)

/-- [kallenberg2021], Theorem 20.2 (v): `(V · M)^τ = V · M^τ = (V 1_{[0, τ]}) · M` for every
optional time `τ`. -/
theorem isL2MartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsL2MartingaleIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) ∧
      IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess I τ) := by
  have hM := hI.integrator
  have hI2 := hI.isLocalL2Martingale
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hI2 hI2).1
  have hMτ := (isPredictableCovariation_stoppedProcess h𝓕 hM hM hQ hτ).1
  have hIτ := (isPredictableCovariation_stoppedProcess h𝓕 hI2 hI2 hR hτ).1
  have hzero : ∀ᵐ ω ∂P, stoppedProcess I τ 0 ω = 0 := by
    filter_upwards [hI.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  constructor
  · refine ⟨hMτ, isPredictableL2Integrand_stoppedProcess h𝓕 hM hI.integrand hτ, hIτ, hzero, fun N C hN hC ↦ ?_⟩
    obtain ⟨D, hD⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hN).1
    have hDC := (exists_isPredictableCovariation_and_unique h𝓕 hMτ hN).2 _ _
      (isPredictableCovariation_stoppedProcess h𝓕 hM hN hD hτ).2.1 hC
    refine IsPredictableCovariation.congr h𝓕
      (isPredictableCovariation_stoppedProcess h𝓕 hI2 hN (hI.isPredictableCovariation N D hN hD) hτ).2.1
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
    filter_upwards [(pathMeasure_congr_of_indistinguishable hDC).2.2 V, hD.isCadlag_compensator,
      hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h1 h2 h3 t
    rw [← h1 t, finiteVariationIntegral_stoppedProcess h3 h2.isRightContinuous]
  · refine ⟨hM, isPredictableL2Integrand_of_enorm_le (isPredictableProcess_indicator_le_time hI.integrand.isPredictableProcess hτ)
      hI.integrand (.of_forall fun ω t _ ↦ enorm_indicator_le_enorm_self _ _), hIτ, hzero, fun N C hN hC ↦ ?_⟩
    exact IsPredictableCovariation.congr h𝓕
      (isPredictableCovariation_stoppedProcess h𝓕 hI2 hN (hI.isPredictableCovariation N C hN hC) hτ).2.1
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun ω t ↦ (finiteVariationIntegral_indicator_le_time V C τ t ω).symm)

end Algebra

end Kallenberg.Internal.Semimartingales
