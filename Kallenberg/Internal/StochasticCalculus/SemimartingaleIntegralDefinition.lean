/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence

/-! # Auxiliary results

The class L(X) and the integral: independence of the choices, existence, uniqueness.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section SemimartingaleIntegrand

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A variation integrand remains a variation integrand when the variation process is changed to an
indistinguishable version. -/
private lemma IsVariationIntegrand.congr_indistinguishable {A A' V : ℝ≥0 → Ω → ℝ}
    (h : IsVariationIntegrand 𝓕 P A V) (hAA' : Indistinguishable P A A') :
    IsVariationIntegrand 𝓕 P A' V := by
  refine ⟨h.isStronglyProgressive, ?_⟩
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [h.lt_top, hvar] with ω hlt hω t
  rw [← hω]
  exact hlt t

/-- For a continuous local martingale, an integrand of `L(M)` of the form `V²` belongs to `L([M])`
for any version `Q` of `[M]`. -/
private lemma isVariationIntegrand_sq_of_isMartingaleIntegrand (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : IsCovariation 𝓕 P M M Q) (hV : IsMartingaleIntegrand 𝓕 P M V) :
    IsVariationIntegrand 𝓕 P Q fun t ω ↦ V t ω ^ 2 := by
  have hprog : IsStronglyProgressive 𝓕 fun t ω ↦ V t ω ^ 2 := by
    simpa [sq] using hV.isStronglyProgressive.mul hV.isStronglyProgressive
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQind : Indistinguishable P Q (covariation 𝓕 P M M) :=
    isCovariation_unique h𝓕 hM hM hQ hchosen
  have hmono := (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  have hchosen_lt : ∀ᵐ ω ∂P, ∀ t,
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω < ∞ :=
    hV.lt_top
  have hQ_lt : ∀ᵐ ω ∂P, ∀ t,
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ := by
    filter_upwards [hchosen_lt, hQind] with ω hlt hω t
    have hfun : (fun s ↦ Q s ω) = fun s ↦ covariation 𝓕 P M M s ω := funext hω
    unfold increasingIntegral
    rw [hfun]
    exact hlt t
  refine ⟨hprog, ?_⟩
  filter_upwards [hQ_lt, hQ.continuous, hQ.hasLocallyFiniteVariation, hmono] with ω hlt hcont hvar hmono
  have hrc : IsRightContinuous fun t ↦ Q t ω := hcont.isRightContinuous
  have hmeasure : pathVariationMeasure (fun t ↦ Q t ω) = pathMeasure (fun t ↦ Q t ω) :=
    ((pathIntegral_spec hvar hrc).2.2.2 hmono).1
  intro t
  rw [hmeasure]
  have hlt' := hlt t
  simpa [increasingIntegral, enorm_pow] using hlt'

/-- [kallenberg2021], before Corollary 18.13: for a progressive process `V`, `V ∈ L(X)` iff
`V² ∈ L([M])` and `V ∈ L(A)`, where `X = M + A` is any canonical decomposition and `Q` any version
of `[M]`. So `L(X)` does not depend on these choices. -/
theorem isSemimartingaleIntegrand_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsStronglyProgressive 𝓕 V) :
    (IsSemimartingaleIntegrand 𝓕 P X V ↔ IsMartingaleIntegrand 𝓕 P M V ∧ IsVariationIntegrand 𝓕 P A V) ∧
      (IsSemimartingaleIntegrand 𝓕 P X V ↔
        IsVariationIntegrand 𝓕 P Q (fun t ω ↦ V t ω ^ 2) ∧ IsVariationIntegrand 𝓕 P A V) := by
  have hfirst : IsSemimartingaleIntegrand 𝓕 P X V ↔
      IsMartingaleIntegrand 𝓕 P M V ∧ IsVariationIntegrand 𝓕 P A V := by
    constructor
    · rintro ⟨M', A', hX', hMV', hAV'⟩
      obtain ⟨hMM', hAA'⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX hX'
      have hMV : IsMartingaleIntegrand 𝓕 P M V :=
        IsMartingaleIntegrand.congr_integrator h𝓕 hX'.isContinuousLocalMartingale hMM'.symm hMV'
      have hAV : IsVariationIntegrand 𝓕 P A V :=
        IsVariationIntegrand.congr_indistinguishable hAV' hAA'.symm
      exact ⟨hMV, hAV⟩
    · rintro ⟨hMV, hAV⟩
      exact ⟨M, A, hX, hMV, hAV⟩
  have hsecond : IsSemimartingaleIntegrand 𝓕 P X V ↔
      IsVariationIntegrand 𝓕 P Q (fun t ω ↦ V t ω ^ 2) ∧ IsVariationIntegrand 𝓕 P A V := by
    constructor
    · intro hSM
      obtain ⟨hMV, hAV⟩ := hfirst.mp hSM
      exact ⟨isVariationIntegrand_sq_of_isMartingaleIntegrand h𝓕 hX.isContinuousLocalMartingale hQ hMV, hAV⟩
    · rintro ⟨hQV, hAV⟩
      have hMV : IsMartingaleIntegrand 𝓕 P M V := by
        have hiff := (isMartingaleIntegrand_iff_and_stepProcess h𝓕 hX.isContinuousLocalMartingale hQ).1 V
        refine hiff.mpr ⟨hV, ?_⟩
        filter_upwards [hQV.lt_top, hQ.continuous, hQ.hasLocallyFiniteVariation,
          (isCovariation_self_monotone h𝓕 hX.isContinuousLocalMartingale).1 Q hQ] with
            ω hlt hcont hvar hmono
        have hrc : IsRightContinuous fun t ↦ Q t ω := hcont.isRightContinuous
        have hmeasure : pathVariationMeasure (fun t ↦ Q t ω) = pathMeasure (fun t ↦ Q t ω) :=
          ((pathIntegral_spec hvar hrc).2.2.2 hmono).1
        intro t
        have hlt' := hlt t
        rw [hmeasure] at hlt'
        simpa [increasingIntegral, enorm_pow] using hlt'
      exact hfirst.mpr ⟨hMV, hAV⟩
  exact ⟨hfirst, hsecond⟩

/-- The integrator measure `d[M] + |dA|` does not change when `M` and `A` are replaced by
indistinguishable processes. -/
private lemma integratorMeasure_eq_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M M' A A' : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM' : IsContinuousLocalMartingale 𝓕 P M') (hMM' : Indistinguishable P M M')
    (hAA' : Indistinguishable P A A') :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M A ω = integratorMeasure 𝓕 P M' A' ω := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M' M') :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hcongr : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M M) :=
    IsCovariation.congr h𝓕 hchosen hMM' hMM' (.of_forall fun _ _ ↦ rfl)
  have hcov : Indistinguishable P (covariation 𝓕 P M M) (covariation 𝓕 P M' M') :=
    isCovariation_unique h𝓕 hM' hM' hcongr hchosen'
  have hpm := (pathMeasure_congr_of_indistinguishable hcov).1
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [hpm, hvar] with ω h1 h2
  simp only [integratorMeasure]
  rw [h1, h2]

end SemimartingaleIntegrand

section SemimartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Auxiliary form of [kallenberg2021], Corollary 18.13: Fix a canonical decomposition `X = M + A`
and a process `V'` of `L(M) ∩ L(A)` with stochastic integral `I' = V' · M`. If `V = V'` almost
everywhere for `d[M] + |dA|`, then `Y = V · X` if and only if `Y` is indistinguishable from
`I' + V' · A`. -/
theorem isSemimartingaleIntegral_iff_of_decomposition (h𝓕 : 𝓕.IsCompleteFor P)
    {X M A V V' Y I' : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hI' : IsStochasticIntegral 𝓕 P M V' I')
    (hAV' : IsVariationIntegrand 𝓕 P A V')
    (hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω) :
    IsSemimartingaleIntegral 𝓕 P X V Y ↔
      Indistinguishable P Y fun t ω ↦ I' t ω + finiteVariationIntegral V' A t ω := by
  constructor
  · rintro ⟨M₁, A₁, V₁, I₁, hX₁, hI₁, hAV₁, hVV₁, hYind⟩
    obtain ⟨hMM₁, hAA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX hX₁
    have hμ : ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M₁ A₁ ω = integratorMeasure 𝓕 P M A ω :=
      integratorMeasure_eq_of_indistinguishable h𝓕 hX₁.isContinuousLocalMartingale
        hX.isContinuousLocalMartingale hMM₁.symm hAA₁.symm
    have hVVint : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V₁ s ω = V' s ω := by
      filter_upwards [hVV₁, hVV', hμ] with ω h1 h2 h3
      have h1' : ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V₁ s ω := by
        rwa [h3] at h1
      filter_upwards [h1', h2] with s hs1 hs2
      exact hs1.symm.trans hs2
    have hI₁M : IsStochasticIntegral 𝓕 P M V₁ I₁ :=
      isStochasticIntegral_congr h𝓕 hI₁ hMM₁.symm (Indistinguishable.refl P I₁)
    have hVVpath : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), V₁ s ω = V' s ω := by
      filter_upwards [hVVint] with ω hω
      simp only [integratorMeasure] at hω
      exact (ae_add_measure_iff.mp hω).1
    have hI₁V' : IsStochasticIntegral 𝓕 P M V' I₁ :=
      (isStochasticIntegral_congr_ae h𝓕 hI₁M.integrand hI'.integrand hVVpath).mp hI₁M
    have hII' : Indistinguishable P I₁ I' :=
      isStochasticIntegral_unique h𝓕 hI₁V' hI'
    have hAeq := (pathMeasure_congr_of_indistinguishable hAA₁.symm).2.2 V₁
    have hVeq : ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V₁ A t ω =
        finiteVariationIntegral V' A t ω := by
      filter_upwards [hVVint, hX.continuous_variation, hX.hasLocallyFiniteVariation] with
        ω hω hcont hvar
      have hrc : IsRightContinuous fun t ↦ A t ω := hcont.isRightContinuous
      have hωA : ∀ᵐ s ∂pathVariationMeasure (fun t ↦ A t ω), V₁ s ω = V' s ω := by
        simp only [integratorMeasure] at hω
        exact (ae_add_measure_iff.mp hω).2
      intro t
      simp only [finiteVariationIntegral]
      exact pathIntegral_congr_ae hvar hrc (ae_restrict_of_ae hωA)
    have hF₁ : Indistinguishable P (finiteVariationIntegral V₁ A₁) (finiteVariationIntegral V' A) := by
      filter_upwards [hAeq, hVeq] with ω h1 h2 t
      exact (h1 t).trans (h2 t)
    exact hYind.trans (hII'.add hF₁)
  · intro hYind
    exact ⟨M, A, V', I', hX, hI', hAV', hVV', hYind⟩

/-- [kallenberg2021], before Corollary 18.13: for `V` in `L(X)`, the process `V · X` exists, and
`V · X = V · M + V · A` for any canonical decomposition `X = M + A` and any version `I` of `V · M`.
It is a continuous semi-martingale with canonical decomposition `V · M + V · A`. -/
theorem isSemimartingaleIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A V I : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hI : IsStochasticIntegral 𝓕 P M V I)
    (hV : IsVariationIntegrand 𝓕 P A V) :
    IsSemimartingaleIntegral 𝓕 P X V (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y ↔
        IsContinuousSemimartingaleDecomposition 𝓕 P Y I (finiteVariationIntegral V A) := by
  have hVV : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hiff : ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y ↔
      Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V A t ω := fun Y ↦
    isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI hV hVV
  refine ⟨(hiff _).mpr (Indistinguishable.refl P _), fun Y ↦ ?_⟩
  constructor
  · intro hY
    have hYW := (hiff Y).mp hY
    let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V A
    have hF := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hX.adapted_variation hX.continuous_variation
      hX.hasLocallyFiniteVariation hV
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω + F t ω
    have hWdec : IsContinuousSemimartingaleDecomposition 𝓕 P W I F :=
      { adapted := hI.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted.add hF.1
        isContinuousLocalMartingale := hI.isContinuousLocalMartingale
        adapted_variation := hF.1
        continuous_variation := hF.2.1
        zero_variation := hF.2.2.1
        hasLocallyFiniteVariation := hF.2.2.2
        indistinguishable := Indistinguishable.refl P W }
    exact IsContinuousSemimartingaleDecomposition.congr h𝓕 hWdec hYW.symm
      (Indistinguishable.refl P I) (Indistinguishable.refl P F)
  · intro hYdec
    exact (hiff Y).mpr hYdec.indistinguishable

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a complete filtration, the relation `IsSemimartingaleIntegral` is preserved when the
semi-martingale `X` and the version `Y` of the integral are replaced by indistinguishable processes.
-/
theorem IsSemimartingaleIntegral.congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' V Y Y' : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) (hXX' : Indistinguishable P X X')
    (hYY' : Indistinguishable P Y Y') :
    IsSemimartingaleIntegral 𝓕 P X' V Y' := by
  obtain ⟨M, A, V', I, hX, hI, hAV, hVV, hYind⟩ := h
  have hX' : IsContinuousSemimartingaleDecomposition 𝓕 P X' M A :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hX hXX'
      (Indistinguishable.refl P M) (Indistinguishable.refl P A)
  exact ⟨M, A, V', I, hX', hI, hAV, hVV, hYY'.symm.trans hYind⟩

/-- For a fixed canonical decomposition `X = M + A`, the relation `IsSemimartingaleIntegral` depends
on the integrand only almost everywhere for `d[M] + |dA|`. -/
theorem IsSemimartingaleIntegral.congr_ae (h𝓕 : 𝓕.IsCompleteFor P) {X M A V V' Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (h : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω) :
    IsSemimartingaleIntegral 𝓕 P X V' Y := by
  obtain ⟨M₁, A₁, V₁, I₁, hX₁, hI₁, hAV₁, hVV₁, hYind⟩ := h
  obtain ⟨hMM₁, hAA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX hX₁
  have hμ : ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M A ω = integratorMeasure 𝓕 P M₁ A₁ ω :=
    integratorMeasure_eq_of_indistinguishable h𝓕 hX.isContinuousLocalMartingale
      hX₁.isContinuousLocalMartingale hMM₁ hAA₁
  have hV'V₁ : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M₁ A₁ ω, V' s ω = V₁ s ω := by
    filter_upwards [hVV', hVV₁, hμ] with ω h1 h2 h3
    have h1' : ∀ᵐ s ∂integratorMeasure 𝓕 P M₁ A₁ ω, V s ω = V' s ω := by
      rwa [h3] at h1
    filter_upwards [h1', h2] with s hs1 hs2
    exact hs1.symm.trans hs2
  exact ⟨M₁, A₁, V₁, I₁, hX₁, hI₁, hAV₁, hV'V₁, hYind⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A version of the integral `V · X` with respect to a continuous semi-martingale `X` is itself a
continuous semi-martingale, and so is `X`. -/
theorem IsSemimartingaleIntegral.isContinuousSemimartingale (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsContinuousSemimartingale 𝓕 P X ∧ IsContinuousSemimartingale 𝓕 P Y := by
  obtain ⟨M, A, V', I, hX, hI, hAV, hVV, hYind⟩ := h
  refine ⟨⟨M, A, hX⟩, ?_⟩
  let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V' A
  have hF := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hX.adapted_variation hX.continuous_variation
    hX.hasLocallyFiniteVariation hAV
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω + F t ω
  have hWdec : IsContinuousSemimartingaleDecomposition 𝓕 P W I F :=
    { adapted := hI.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted.add hF.1
      isContinuousLocalMartingale := hI.isContinuousLocalMartingale
      adapted_variation := hF.1
      continuous_variation := hF.2.1
      zero_variation := hF.2.2.1
      hasLocallyFiniteVariation := hF.2.2.2
      indistinguishable := Indistinguishable.refl P W }
  exact ⟨I, F, IsContinuousSemimartingaleDecomposition.congr h𝓕 hWdec hYind.symm
    (Indistinguishable.refl P I) (Indistinguishable.refl P F)⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- From `Y = V · X` one can choose the integrand to lie in `L(X)`, changing `V` only on a null set
and almost everywhere for `d[M] + |dA|`. -/
theorem IsSemimartingaleIntegral.exists_integrand {X V Y : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) :
    ∃ M A V' : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧
      IsSemimartingaleIntegrand 𝓕 P X V' ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω) ∧
      IsSemimartingaleIntegral 𝓕 P X V' Y := by
  obtain ⟨M, A, V', I, hX, hI, hAV, hVV, hYind⟩ := h
  refine ⟨M, A, V', hX, ⟨M, A, hX, hI.integrand, hAV⟩, hVV, ?_⟩
  exact ⟨M, A, V', I, hX, hI, hAV, by filter_upwards with ω; exact ae_of_all _ fun s ↦ rfl, hYind⟩

/-- Check of `IsSemimartingaleIntegral`: the integral exists for `V` in `L(X)`, and more generally
for `V` in `L̂(X)`, which contains `L(X)`. -/
theorem exists_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} :
    (IsSemimartingaleIntegrand 𝓕 P X V → IsExtendedSemimartingaleIntegrand 𝓕 P X V) ∧
      (IsExtendedSemimartingaleIntegrand 𝓕 P X V →
        ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y) := by
  constructor
  · intro hSM
    obtain ⟨M, A, hX, hMV, hAV⟩ := hSM
    refine ⟨IsStronglyProgressive.measurable_uncurry hMV.isStronglyProgressive, M, A, V, hX, hMV, hAV, ?_⟩
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  · intro hExt
    obtain ⟨M, A, V', hX, hMV', hAV', hVV'⟩ := hExt.exists_ae_eq
    obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hMV'
    exact ⟨fun t ω ↦ I t ω + finiteVariationIntegral V' A t ω, M, A, V', I, hX, hI, hAV', hVV',
      Indistinguishable.refl P _⟩

/-- Check of `IsSemimartingaleIntegral`: the integral is almost surely unique. In particular it does
not depend on the process of `L(X)` that represents `V`. -/
theorem isSemimartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {X V Y Y' : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) (hY' : IsSemimartingaleIntegral 𝓕 P X V Y') :
    Indistinguishable P Y Y' := by
  have hYmem : IsSemimartingaleIntegral 𝓕 P X V Y := hY
  obtain ⟨M, A, V', I', hX, hI', hAV', hVV', hYind⟩ := hY
  have h₁ : Indistinguishable P Y fun t ω ↦ I' t ω + finiteVariationIntegral V' A t ω :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI' hAV' hVV').mp hYmem
  have h₂ : Indistinguishable P Y' fun t ω ↦ I' t ω + finiteVariationIntegral V' A t ω :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI' hAV' hVV').mp hY'
  exact h₁.trans h₂.symm

end SemimartingaleIntegral

end Kallenberg.Internal.StochasticCalculus
