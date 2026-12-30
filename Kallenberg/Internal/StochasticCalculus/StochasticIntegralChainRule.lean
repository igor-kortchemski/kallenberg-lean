/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.VariationIntegrands
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition

/-! # Auxiliary results ([kallenberg2021], 18.14: the chain rule)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A nondecreasing path of locally finite variation has `|dx| = dx`. -/
private lemma pathVariationMeasure_eq_pathMeasure_of_monotone {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (hmono : Monotone x) :
    pathVariationMeasure x = pathMeasure x :=
  ((pathIntegral_spec hx hrc).2.2.2 hmono).1

end Helpers

section IntegratorMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Auxiliary form of [kallenberg2021], Lemma 18.14: For `V ∈ L(M) ∩ L(A)` and a version `I` of
`V · M`, the integrator measure of the canonical decomposition `I + V · A` is obtained from
`d[M] + |dA|` by the densities `V²` and `|V|`. Explicitly, almost surely, for every measurable
`f : ℝ≥0 → ℝ≥0∞` and every `t`,
`∫_{(0,t]} f d(d[I] + |d(V · A)|) = ∫_{(0,t]} f V² d[M] + ∫_{(0,t]} f |V| d|dA|`. -/
theorem ae_integratorMeasure_integral (h𝓕 : 𝓕.IsCompleteFor P) {M A V I : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I)
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A) (hAV : IsVariationIntegrand 𝓕 P A V) :
    ∀ᵐ ω ∂P, ∀ (f : ℝ≥0 → ℝ≥0∞), Measurable f → ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, f s ∂integratorMeasure 𝓕 P I (finiteVariationIntegral V A) ω =
        ∫⁻ s in Set.Ioc 0 t, f s * ‖V s ω‖ₑ ^ 2
            ∂pathMeasure (fun s ↦ covariation 𝓕 P M M s ω) +
          ∫⁻ s in Set.Ioc 0 t, f s * ‖V s ω‖ₑ
            ∂pathVariationMeasure (fun s ↦ A s ω) := by
  have hQ_M : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hQ_I : IsCovariation 𝓕 P I I (covariation 𝓕 P I I) :=
    (isCovariation_covariation h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale).1
  have hM_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω :=
    (isCovariation_self_monotone h𝓕 hI.integrator).1 _ hQ_M
  have hI_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P I I t ω :=
    (isCovariation_self_monotone h𝓕 hI.isContinuousLocalMartingale).1 _ hQ_I
  have hII_cov : IsCovariation 𝓕 P I I
      (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M)) := by
    simpa [finiteVariationIntegral] using isCovariation_isStochasticIntegral h𝓕 hI hI hQ_M
  have hII_ind : Indistinguishable P (covariation 𝓕 P I I)
      (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M)) :=
    isCovariation_unique h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale hQ_I hII_cov
  filter_upwards [hM_mono, hQ_M.continuous, hQ_M.hasLocallyFiniteVariation,
    hI_mono, hQ_I.continuous, hQ_I.hasLocallyFiniteVariation, hII_ind,
    hI.integrand.lt_top, hAc, hAv, hAV.lt_top] with ω hMmonoω hMcontω hMvarω hImonoω hIcontω
      hIvarω hIIindω hV_M_fin hAcontω hAvarω hV_A_fin
  have hmeasure_M : pathVariationMeasure (fun t ↦ covariation 𝓕 P M M t ω) =
      pathMeasure (fun t ↦ covariation 𝓕 P M M t ω) :=
    pathVariationMeasure_eq_pathMeasure_of_monotone hMvarω hMcontω.isRightContinuous hMmonoω
  have hVsec_ω : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hAV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hV2_M : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ covariation 𝓕 P M M s ω) := by
    intro t
    refine integrableOn_of_lintegral_lt_top (hVsec_ω.mul hVsec_ω) ?_
    rw [hmeasure_M]
    have hfun : (fun s : ℝ≥0 ↦ ‖V s ω * V s ω‖ₑ) = fun s ↦ ‖V s ω‖ₑ ^ 2 := by
      funext s
      rw [enorm_mul, sq]
    rw [hfun]
    exact hV_M_fin t
  have hmeasure_I_var : pathVariationMeasure (fun t ↦ covariation 𝓕 P I I t ω) =
      (pathMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity fun s ↦ ‖V s ω‖ₑ ^ 2 := by
    have h1 : pathVariationMeasure (fun t ↦ covariation 𝓕 P I I t ω) =
        pathVariationMeasure (pathIntegral (fun s ↦ V s ω * V s ω)
          (fun s ↦ covariation 𝓕 P M M s ω)) := by
      rw [show (fun t ↦ covariation 𝓕 P I I t ω) =
          pathIntegral (fun s ↦ V s ω * V s ω) (fun s ↦ covariation 𝓕 P M M s ω) from
        funext hIIindω]
    rw [h1, pathVariationMeasure_pathIntegral hMvarω hMcontω.isRightContinuous hV2_M, hmeasure_M]
    congr 1
    funext s
    rw [enorm_mul, sq]
  have hmeasure_I : pathMeasure (fun t ↦ covariation 𝓕 P I I t ω) =
      (pathMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity fun s ↦ ‖V s ω‖ₑ ^ 2 := by
    rw [← pathVariationMeasure_eq_pathMeasure_of_monotone hIvarω hIcontω.isRightContinuous hImonoω]
    exact hmeasure_I_var
  have hVintA : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hVsec_ω (hV_A_fin t)
  have hmeasure_F : pathVariationMeasure (fun t ↦ finiteVariationIntegral V A t ω) =
      (pathVariationMeasure fun s ↦ A s ω).withDensity fun s ↦ ‖V s ω‖ₑ :=
    pathVariationMeasure_pathIntegral hAvarω hAcontω.isRightContinuous hVintA
  have hmeasure : integratorMeasure 𝓕 P I (finiteVariationIntegral V A) ω =
      (pathMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity (fun s ↦ ‖V s ω‖ₑ ^ 2) +
        (pathVariationMeasure fun s ↦ A s ω).withDensity (fun s ↦ ‖V s ω‖ₑ) := by
    simp only [integratorMeasure]
    rw [hmeasure_I, hmeasure_F]
  intro f hf t
  have hdens1 : Measurable fun s : ℝ≥0 ↦ ‖V s ω‖ₑ ^ 2 := hVsec_ω.enorm.pow_const 2
  have hdens2 : Measurable fun s : ℝ≥0 ↦ ‖V s ω‖ₑ := hVsec_ω.enorm
  calc ∫⁻ s in Set.Ioc 0 t, f s ∂integratorMeasure 𝓕 P I (finiteVariationIntegral V A) ω
      = ∫⁻ s in Set.Ioc 0 t, f s
          ∂((pathMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity (fun s ↦ ‖V s ω‖ₑ ^ 2) +
            (pathVariationMeasure fun s ↦ A s ω).withDensity (fun s ↦ ‖V s ω‖ₑ)) := by
        rw [hmeasure]
    _ = (∫⁻ s in Set.Ioc 0 t, f s
            ∂(pathMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity (fun s ↦ ‖V s ω‖ₑ ^ 2)) +
          (∫⁻ s in Set.Ioc 0 t, f s
            ∂(pathVariationMeasure fun s ↦ A s ω).withDensity (fun s ↦ ‖V s ω‖ₑ)) := by
        rw [Measure.restrict_add, lintegral_add_measure]
    _ = (∫⁻ s in Set.Ioc 0 t, (fun s ↦ ‖V s ω‖ₑ ^ 2 * f s) s
            ∂pathMeasure fun s ↦ covariation 𝓕 P M M s ω) +
          (∫⁻ s in Set.Ioc 0 t, (fun s ↦ ‖V s ω‖ₑ * f s) s
            ∂pathVariationMeasure fun s ↦ A s ω) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdens1 hf measurableSet_Ioc,
          setLIntegral_withDensity_eq_setLIntegral_mul _ hdens2 hf measurableSet_Ioc]
        simp only [Pi.mul_apply]
    _ = (∫⁻ s in Set.Ioc 0 t, f s * ‖V s ω‖ₑ ^ 2
            ∂pathMeasure fun s ↦ covariation 𝓕 P M M s ω) +
          (∫⁻ s in Set.Ioc 0 t, f s * ‖V s ω‖ₑ
            ∂pathVariationMeasure fun s ↦ A s ω) := by
        congr 1
        · apply lintegral_congr
          intro s
          exact mul_comm _ _
        · apply lintegral_congr
          intro s
          exact mul_comm _ _

end IntegratorMeasure

section VariationIntegrandChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The class `L(A)` depends only on the path `A` modulo indistinguishability. -/
private lemma IsVariationIntegrand.congr_indistinguishable {A A' V : ℝ≥0 → Ω → ℝ}
    (h : IsVariationIntegrand 𝓕 P A V) (hAA' : Indistinguishable P A A') :
    IsVariationIntegrand 𝓕 P A' V := by
  refine ⟨h.isStronglyProgressive, ?_⟩
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [h.lt_top, hvar] with ω hlt hω t
  rw [← hω]
  exact hlt t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A process is in `L(A)` iff it is in `L(A')`, as witnessed by an almost sure equivalence of the
integrability conditions. -/
private lemma isVariationIntegrand_iff_of_ae_lintegral {A A' W W' : ℝ≥0 → Ω → ℝ}
    (hW : IsStronglyProgressive 𝓕 W) (hW' : IsStronglyProgressive 𝓕 W')
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖W s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) < ∞) ↔
        (∫⁻ s in Set.Ioc 0 t, ‖W' s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A' s ω) < ∞)) :
    IsVariationIntegrand 𝓕 P A W ↔ IsVariationIntegrand 𝓕 P A' W' := by
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨hW', ?_⟩
    filter_upwards [hlt, h] with ω hltω hω t
    exact (hω t).mp (hltω t)
  · rintro ⟨_, hlt⟩
    refine ⟨hW, ?_⟩
    filter_upwards [hlt, h] with ω hltω hω t
    exact (hω t).mpr (hltω t)

/-- An algebraic identity for the squared norm of a product. -/
private lemma enorm_sq_mul_sq (a b : ℝ) : ‖a ^ 2‖ₑ * ‖b * b‖ₑ = ‖(a * b) ^ 2‖ₑ := by
  simp only [enorm_pow, enorm_mul]
  ring

/-- For `I = V · M`, the integrability of `U²` for `|[I]|` is equivalent to the integrability
of `(U V)²` for `|[M]|`. -/
private lemma ae_lintegral_covariation_sq_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I U : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    (hU : IsStronglyProgressive 𝓕 U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖U s ω ^ 2‖ₑ
          ∂pathVariationMeasure (fun s ↦ covariation 𝓕 P I I s ω) < ∞) ↔
        (∫⁻ s in Set.Ioc 0 t, ‖(U s ω * V s ω) ^ 2‖ₑ
          ∂pathVariationMeasure (fun s ↦ covariation 𝓕 P M M s ω) < ∞) := by
  have hQ_M : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hQ_I : IsCovariation 𝓕 P I I (covariation 𝓕 P I I) :=
    (isCovariation_covariation h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale).1
  have hM_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω :=
    (isCovariation_self_monotone h𝓕 hI.integrator).1 _ hQ_M
  have hII_cov : IsCovariation 𝓕 P I I
      (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M)) := by
    simpa [finiteVariationIntegral] using isCovariation_isStochasticIntegral h𝓕 hI hI hQ_M
  have hII_ind : Indistinguishable P (covariation 𝓕 P I I)
      (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M)) :=
    isCovariation_unique h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale hQ_I hII_cov
  filter_upwards [hM_mono, hQ_M.continuous, hQ_M.hasLocallyFiniteVariation, hII_ind,
    hI.integrand.lt_top] with ω hMmonoω hMcontω hMvarω hIIindω hV_M_fin
  have hmeasure_M : pathVariationMeasure (fun t ↦ covariation 𝓕 P M M t ω) =
      pathMeasure (fun t ↦ covariation 𝓕 P M M t ω) :=
    pathVariationMeasure_eq_pathMeasure_of_monotone hMvarω hMcontω.isRightContinuous hMmonoω
  have hVsec_ω : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hI.integrand.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hUsec_ω : Measurable fun s : ℝ≥0 ↦ U s ω :=
    (IsStronglyProgressive.measurable_uncurry hU).comp (measurable_id.prodMk measurable_const)
  have hV2_M : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ covariation 𝓕 P M M s ω) := by
    intro t
    refine integrableOn_of_lintegral_lt_top (hVsec_ω.mul hVsec_ω) ?_
    rw [hmeasure_M]
    have hfun : (fun s : ℝ≥0 ↦ ‖V s ω * V s ω‖ₑ) = fun s ↦ ‖V s ω‖ₑ ^ 2 := by
      funext s
      rw [enorm_mul, sq]
    rw [hfun]
    exact hV_M_fin t
  have hsecond : pathVariationMeasure (fun t ↦ covariation 𝓕 P I I t ω) =
      (pathVariationMeasure fun s ↦ covariation 𝓕 P M M s ω).withDensity
        fun s ↦ ‖V s ω * V s ω‖ₑ := by
    have h1 : pathVariationMeasure (fun t ↦ covariation 𝓕 P I I t ω) =
        pathVariationMeasure (pathIntegral (fun s ↦ V s ω * V s ω)
          (fun s ↦ covariation 𝓕 P M M s ω)) := by
      rw [show (fun t ↦ covariation 𝓕 P I I t ω) =
          pathIntegral (fun s ↦ V s ω * V s ω) (fun s ↦ covariation 𝓕 P M M s ω) from
        funext hIIindω]
    rw [h1, pathVariationMeasure_pathIntegral hMvarω hMcontω.isRightContinuous hV2_M]
  have hdens : Measurable fun s : ℝ≥0 ↦ ‖V s ω * V s ω‖ₑ := (hVsec_ω.mul hVsec_ω).enorm
  have hmeas_f : Measurable fun s : ℝ≥0 ↦ ‖U s ω ^ 2‖ₑ := by
    simpa [enorm_pow] using hUsec_ω.enorm.pow_const 2
  intro t
  have hval : (∫⁻ s in Set.Ioc 0 t, ‖U s ω ^ 2‖ₑ
        ∂pathVariationMeasure (fun s ↦ covariation 𝓕 P I I s ω)) =
      ∫⁻ s in Set.Ioc 0 t, ‖(U s ω * V s ω) ^ 2‖ₑ
        ∂pathVariationMeasure (fun s ↦ covariation 𝓕 P M M s ω) := by
    rw [hsecond, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens hmeas_f measurableSet_Ioc]
    simp only [Pi.mul_apply]
    have hfun : (fun s : ℝ≥0 ↦ ‖V s ω * V s ω‖ₑ * ‖U s ω ^ 2‖ₑ) =
        fun s ↦ ‖(U s ω * V s ω) ^ 2‖ₑ := by
      funext s
      rw [mul_comm, enorm_sq_mul_sq]
    rw [hfun]
  rw [hval]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For `F = V · A`, the integrability of `U` for `|dF|` is equivalent to the integrability of
`U V` for `|dA|`. -/
private lemma ae_lintegral_variation_iff {A V U : ℝ≥0 → Ω → ℝ}
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAv : HasLocallyFiniteVariation P A)
    (hAV : IsVariationIntegrand 𝓕 P A V) (hU : IsStronglyProgressive 𝓕 U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ
          ∂pathVariationMeasure (fun s ↦ finiteVariationIntegral V A s ω) < ∞) ↔
        (∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ
          ∂pathVariationMeasure (fun s ↦ A s ω) < ∞) := by
  filter_upwards [hAc, hAv, hAV.lt_top] with ω hAcontω hAvarω hV_A_fin
  have hVsec_ω : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hAV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hUsec_ω : Measurable fun s : ℝ≥0 ↦ U s ω :=
    (IsStronglyProgressive.measurable_uncurry hU).comp (measurable_id.prodMk measurable_const)
  have hVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hVsec_ω (hV_A_fin t)
  have hmeasure_F : pathVariationMeasure (fun t ↦ finiteVariationIntegral V A t ω) =
      (pathVariationMeasure fun s ↦ A s ω).withDensity fun s ↦ ‖V s ω‖ₑ := by
    simpa [finiteVariationIntegral] using
      pathVariationMeasure_pathIntegral hAvarω hAcontω.isRightContinuous hVint
  have hdens : Measurable fun s : ℝ≥0 ↦ ‖V s ω‖ₑ := hVsec_ω.enorm
  have hmeas_f : Measurable fun s : ℝ≥0 ↦ ‖U s ω‖ₑ := hUsec_ω.enorm
  intro t
  have hval : (∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ finiteVariationIntegral V A s ω)) =
      ∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω) := by
    rw [hmeasure_F, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens hmeas_f measurableSet_Ioc]
    simp only [Pi.mul_apply]
    apply lintegral_congr
    intro s
    rw [enorm_mul, mul_comm]
  rw [hval]

/-- Part (i) of [kallenberg2021], Lemma 18.14: for `Y = V · X`, a progressive process `U` belongs
to `L(Y)` iff `U V` belongs to `L(X)`. -/
private lemma isSemimartingaleIntegrand_chain_iff (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive 𝓕 U) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsSemimartingaleIntegrand 𝓕 P Y U ↔
      IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ U t ω * V t ω) := by
  obtain ⟨M, A, hX, hMV, hAV⟩ := hV
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hMV
  let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V A
  have hYdec : IsContinuousSemimartingaleDecomposition 𝓕 P Y I F :=
    ((isSemimartingaleIntegral_iff h𝓕 hX hI hAV).2 Y).mp hY
  let Q_I : ℝ≥0 → Ω → ℝ := covariation 𝓕 P I I
  let Q_M : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ_I : IsCovariation 𝓕 P I I Q_I :=
    (isCovariation_covariation h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale).1
  have hQ_M : IsCovariation 𝓕 P M M Q_M :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hUVprog : IsStronglyProgressive 𝓕 (fun t ω ↦ U t ω * V t ω) :=
    hU.mul hMV.isStronglyProgressive
  have hUsq_prog : IsStronglyProgressive 𝓕 (fun t ω ↦ U t ω ^ 2) := by
    simpa [sq] using hU.mul hU
  have hUVsq_prog : IsStronglyProgressive 𝓕 (fun t ω ↦ (U t ω * V t ω) ^ 2) := by
    simpa [sq] using hUVprog.mul hUVprog
  have hL := (isSemimartingaleIntegrand_iff h𝓕 hYdec hQ_I hU).2
  have hR := (isSemimartingaleIntegrand_iff h𝓕 hX hQ_M hUVprog).2
  rw [hL, hR]
  constructor
  · rintro ⟨hQI_sq, hF_U⟩
    refine ⟨?_, ?_⟩
    · exact (isVariationIntegrand_iff_of_ae_lintegral hUsq_prog hUVsq_prog
        (ae_lintegral_covariation_sq_iff h𝓕 hI hU)).mp hQI_sq
    · exact (isVariationIntegrand_iff_of_ae_lintegral hU hUVprog
        (ae_lintegral_variation_iff hX.continuous_variation hX.hasLocallyFiniteVariation hAV hU)).mp hF_U
  · rintro ⟨hQM_sq, hA_UV⟩
    refine ⟨?_, ?_⟩
    · exact (isVariationIntegrand_iff_of_ae_lintegral hUsq_prog hUVsq_prog
        (ae_lintegral_covariation_sq_iff h𝓕 hI hU)).mpr hQM_sq
    · exact (isVariationIntegrand_iff_of_ae_lintegral hU hUVprog
        (ae_lintegral_variation_iff hX.continuous_variation hX.hasLocallyFiniteVariation hAV hU)).mpr hA_UV

/-- Associativity of the Stieltjes integral for a covariation integrand: if `[M, N] = C`, then
`U · (V · C) = (U V) · C` almost surely. -/
private lemma finiteVariationIntegral_assoc_covariation_indistinguishable
    (h𝓕 : 𝓕.IsCompleteFor P) {M N V U C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hUV : IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ U t ω * V t ω))
    (hC : IsCovariation 𝓕 P M N C) :
    Indistinguishable P (finiteVariationIntegral U (finiteVariationIntegral V C))
      (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C) := by
  have hVvar : IsVariationIntegrand 𝓕 P C V :=
    isVariationIntegrand_covariation h𝓕 hM hN hV hC
  have hUVvar : IsVariationIntegrand 𝓕 P C (fun t ω ↦ U t ω * V t ω) :=
    isVariationIntegrand_covariation h𝓕 hM hN hUV hC
  have hVmeas : Measurable (Function.uncurry V) :=
    IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  have hUVmeas : Measurable (Function.uncurry fun t ω ↦ U t ω * V t ω) :=
    IsStronglyProgressive.measurable_uncurry hUV.isStronglyProgressive
  filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hVvar.lt_top, hUVvar.lt_top]
    with ω hCvarω hCcontω hVfin hUVfin
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    hVmeas.comp (measurable_id.prodMk measurable_const)
  have hUVsec : Measurable fun s : ℝ≥0 ↦ U s ω * V s ω :=
    hUVmeas.comp (measurable_id.prodMk measurable_const)
  have hVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ C s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hVsec (hVfin t)
  have hUVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ U s ω * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ C s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hUVsec (hUVfin t)
  intro t
  simp only [finiteVariationIntegral]
  exact pathIntegral_pathIntegral hCvarω hCcontω.isRightContinuous hVint (hUVint t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Associativity of the Stieltjes integral for a process of locally finite variation:
`U · (V · A) = (U V) · A` almost surely. -/
private lemma finiteVariationIntegral_assoc_variation_indistinguishable
    {A V U : ℝ≥0 → Ω → ℝ}
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAv : HasLocallyFiniteVariation P A)
    (hV : IsVariationIntegrand 𝓕 P A V)
    (hUV : IsVariationIntegrand 𝓕 P A (fun t ω ↦ U t ω * V t ω)) :
    Indistinguishable P (finiteVariationIntegral U (finiteVariationIntegral V A))
      (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) A) := by
  filter_upwards [hAc, hAv, hV.lt_top, hUV.lt_top] with ω hAcontω hAvarω hVfin hUVfin
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hUVsec : Measurable fun s : ℝ≥0 ↦ U s ω * V s ω :=
    (IsStronglyProgressive.measurable_uncurry hUV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hVsec (hVfin t)
  have hUVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ U s ω * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := fun t =>
    integrableOn_of_lintegral_lt_top hUVsec (hUVfin t)
  intro t
  simp only [finiteVariationIntegral]
  exact pathIntegral_pathIntegral hAvarω hAcontω.isRightContinuous hVint (hUVint t)

/-- Part (ii) of [kallenberg2021], Lemma 18.14: under the integrability condition, the two
associative integrals coincide. -/
private lemma isSemimartingaleIntegral_chain_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {X U V Y : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U)
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) (hY : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hUY : IsSemimartingaleIntegrand 𝓕 P Y U) :
    ∀ Z : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P Y U Z ↔
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z := by
  have hVmem : IsSemimartingaleIntegrand 𝓕 P X V := hV
  obtain ⟨M, A, hX, hMV, hAV⟩ := hV
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hMV
  let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V A
  have hYdec : IsContinuousSemimartingaleDecomposition 𝓕 P Y I F :=
    ((isSemimartingaleIntegral_iff h𝓕 hX hI hAV).2 Y).mp hY
  let Q_I : ℝ≥0 → Ω → ℝ := covariation 𝓕 P I I
  let Q_M : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ_I : IsCovariation 𝓕 P I I Q_I :=
    (isCovariation_covariation h𝓕 hI.isContinuousLocalMartingale hI.isContinuousLocalMartingale).1
  have hQ_M : IsCovariation 𝓕 P M M Q_M :=
    (isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  let UY : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω * V t ω
  have hUVprog : IsStronglyProgressive 𝓕 UY := hU.mul hMV.isStronglyProgressive
  have hUVX : IsSemimartingaleIntegrand 𝓕 P X UY :=
    (isSemimartingaleIntegrand_chain_iff h𝓕 hU hVmem hY).mp hUY
  have hUI : IsMartingaleIntegrand 𝓕 P I U :=
    (((isSemimartingaleIntegrand_iff h𝓕 hYdec hQ_I hU).1).mp hUY).1
  have hUF : IsVariationIntegrand 𝓕 P F U :=
    (((isSemimartingaleIntegrand_iff h𝓕 hYdec hQ_I hU).1).mp hUY).2
  have hUV_M : IsMartingaleIntegrand 𝓕 P M UY :=
    (((isSemimartingaleIntegrand_iff h𝓕 hX hQ_M hUVprog).1).mp hUVX).1
  have hUV_A : IsVariationIntegrand 𝓕 P A UY :=
    (((isSemimartingaleIntegrand_iff h𝓕 hX hQ_M hUVprog).1).mp hUVX).2
  obtain ⟨K, hK, -⟩ := exists_isStochasticIntegral h𝓕 hYdec.isContinuousLocalMartingale hUI
  have hK_M : IsStochasticIntegral 𝓕 P M UY K := by
    refine ⟨hX.isContinuousLocalMartingale, hUV_M, hK.isContinuousLocalMartingale, hK.zero, ?_⟩
    intro N C hN hC
    have hIcov : IsCovariation 𝓕 P I N (finiteVariationIntegral V C) :=
      hI.isCovariation N C hN hC
    have hKcov : IsCovariation 𝓕 P K N (finiteVariationIntegral U (finiteVariationIntegral V C)) :=
      hK.isCovariation N (finiteVariationIntegral V C) hN hIcov
    have hind : Indistinguishable P (finiteVariationIntegral U (finiteVariationIntegral V C))
        (finiteVariationIntegral UY C) :=
      finiteVariationIntegral_assoc_covariation_indistinguishable h𝓕
        hX.isContinuousLocalMartingale hN hMV hUV_M hC
    exact IsCovariation.congr h𝓕 hKcov (Indistinguishable.refl P K)
      (Indistinguishable.refl P N) hind
  let G : ℝ≥0 → Ω → ℝ := fun t ω ↦ finiteVariationIntegral UY A t ω
  let Z₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ K t ω + G t ω
  have hZX : IsSemimartingaleIntegral 𝓕 P X UY Z₀ :=
    (isSemimartingaleIntegral_iff h𝓕 hX hK_M hUV_A).1
  have hZY0 : IsSemimartingaleIntegral 𝓕 P Y U
      (fun t ω ↦ K t ω + finiteVariationIntegral U F t ω) :=
    (isSemimartingaleIntegral_iff h𝓕 hYdec hK hUF).1
  have hGind : Indistinguishable P (finiteVariationIntegral U F)
      (finiteVariationIntegral UY A) :=
    finiteVariationIntegral_assoc_variation_indistinguishable hX.continuous_variation
      hX.hasLocallyFiniteVariation hAV hUV_A
  have hZY0ind : Indistinguishable P
      (fun t ω ↦ K t ω + finiteVariationIntegral U F t ω) Z₀ :=
    (Indistinguishable.refl P K).add hGind
  have hZY : IsSemimartingaleIntegral 𝓕 P Y U Z₀ :=
    IsSemimartingaleIntegral.congr h𝓕 hZY0 (Indistinguishable.refl P Y) hZY0ind
  intro Z
  constructor
  · intro hZ
    have hZZ0 : Indistinguishable P Z Z₀ := isSemimartingaleIntegral_unique h𝓕 hZ hZY
    exact IsSemimartingaleIntegral.congr h𝓕 hZX (Indistinguishable.refl P X) hZZ0.symm
  · intro hZ
    have hZZ0 : Indistinguishable P Z Z₀ := isSemimartingaleIntegral_unique h𝓕 hZ hZX
    exact IsSemimartingaleIntegral.congr h𝓕 hZY (Indistinguishable.refl P Y) hZZ0.symm

/-- [kallenberg2021], Lemma 18.14: for `V` in `L(X)`, `Y = V · X` and `U` progressive, (i)
`U ∈ L(V · X)` iff `U V ∈ L(X)`; (ii) then `U · (V · X) = (U V) · X`: the two integrals have the
same versions. -/
theorem isSemimartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive 𝓕 U) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    (IsSemimartingaleIntegrand 𝓕 P Y U ↔ IsSemimartingaleIntegrand 𝓕 P X fun t ω ↦ U t ω * V t ω) ∧
      (IsSemimartingaleIntegrand 𝓕 P Y U → ∀ Z : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral 𝓕 P Y U Z ↔ IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z) := by
  exact ⟨isSemimartingaleIntegrand_chain_iff h𝓕 hU hV hY,
    fun hUY ↦ isSemimartingaleIntegral_chain_iff h𝓕 hU hV hY hUY⟩

/-- Variant of [kallenberg2021], Lemma 18.14, for a relation `V` that is an integrand almost
everywhere for `d[M] + |dA|`: If `Y = V · X` and `U` is adapted with almost surely continuous paths,
then a process `Z` is a version of `U · (V · X)` if and only if it is a version of `(U V) · X`. -/
theorem IsSemimartingaleIntegral.chain (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : Adapted 𝓕 U) (hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    ∀ Z : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P Y U Z ↔
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z := by
  obtain ⟨U', hU'strong, hU'cont, hUU'⟩ :=
    exists_continuous_indistinguishable h𝓕 hU.stronglyAdapted hUc
  have hU'prog : IsStronglyProgressive 𝓕 U' :=
    isStronglyProgressive_of_isRightContinuous hU'strong
      fun ω ↦ (hU'cont ω).isRightContinuous
  obtain ⟨M, A, V', hX, hV', hVV', hY'⟩ := IsSemimartingaleIntegral.exists_integrand hY
  have hQ_M : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hX.isContinuousLocalMartingale hX.isContinuousLocalMartingale).1
  have hprogV' : IsStronglyProgressive 𝓕 V' := by
    obtain ⟨_, _, _, hMV₂, _⟩ := hV'
    exact hMV₂.isStronglyProgressive
  have hMV' : IsMartingaleIntegrand 𝓕 P M V' :=
    (((isSemimartingaleIntegrand_iff h𝓕 hX hQ_M hprogV').1).mp hV').1
  have hAV' : IsVariationIntegrand 𝓕 P A V' :=
    (((isSemimartingaleIntegrand_iff h𝓕 hX hQ_M hprogV').1).mp hV').2
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hMV'
  let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V' A
  have hY'dec : IsContinuousSemimartingaleDecomposition 𝓕 P Y I F :=
    ((isSemimartingaleIntegral_iff h𝓕 hX hI hAV').2 Y).mp hY'
  have hQ_I : IsCovariation 𝓕 P I I (covariation 𝓕 P I I) :=
    (isCovariation_covariation h𝓕 hY'dec.isContinuousLocalMartingale
      hY'dec.isContinuousLocalMartingale).1
  have hU'bounded : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |U' s ω| ≤ C := by
    filter_upwards with ω t
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hU'cont ω).continuousOn
    exact ⟨C, fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨(zero_le : (0 : ℝ≥0) ≤ s), hs⟩
      simpa [Real.norm_eq_abs] using hC s hs'⟩
  have hI_mart : IsMartingaleIntegrand 𝓕 P I U' :=
    isMartingaleIntegrand_of_bounded h𝓕 hY'dec.isContinuousLocalMartingale hU'prog hU'bounded
  have hF_var : IsVariationIntegrand 𝓕 P F U' :=
    isVariationIntegrand_of_bounded hY'dec.continuous_variation
      hY'dec.hasLocallyFiniteVariation hU'prog hU'bounded
  have hU'Y : IsSemimartingaleIntegrand 𝓕 P Y U' :=
    ((isSemimartingaleIntegrand_iff h𝓕 hY'dec hQ_I hU'prog).1).mpr ⟨hI_mart, hF_var⟩
  have hUU'_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P I F ω, U s ω = U' s ω := by
    filter_upwards [hUU'] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hU'U_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P I F ω, U' s ω = U s ω := by
    filter_upwards [hUU'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  have hUV_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      U' s ω * V' s ω = U s ω * V s ω := by
    filter_upwards [hUU', hVV'] with ω hUω hVω
    filter_upwards [hVω] with s hVs
    rw [← hUω s, ← hVs]
  have hUV'_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      U s ω * V s ω = U' s ω * V' s ω := by
    filter_upwards [hUU', hVV'] with ω hUω hVω
    filter_upwards [hVω] with s hVs
    rw [hUω s, hVs]
  have hcore := (isSemimartingaleIntegral_chain_rule h𝓕 hU'prog hV' hY').2 hU'Y
  intro Z
  constructor
  · intro hZ
    have h1 : IsSemimartingaleIntegral 𝓕 P Y U' Z :=
      IsSemimartingaleIntegral.congr_ae h𝓕 hY'dec hZ hUU'_ae
    have h2 : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U' t ω * V' t ω) Z :=
      (hcore Z).mp h1
    exact IsSemimartingaleIntegral.congr_ae h𝓕 hX h2 hUV_ae
  · intro hZ
    have h1 : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U' t ω * V' t ω) Z :=
      IsSemimartingaleIntegral.congr_ae h𝓕 hX hZ hUV'_ae
    have h2 : IsSemimartingaleIntegral 𝓕 P Y U' Z :=
      (hcore Z).mpr h1
    exact IsSemimartingaleIntegral.congr_ae h𝓕 hY'dec h2 hU'U_ae

end VariationIntegrandChange

end Kallenberg.Internal.StochasticCalculus
