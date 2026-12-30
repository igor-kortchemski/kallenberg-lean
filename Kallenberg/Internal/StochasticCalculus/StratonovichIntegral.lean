/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.VariationIntegrands
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralChainRule
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: the Fisk–Stratonovich integral: existence, uniqueness, 18.21 (ii)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Basic properties of continuous semi-martingales -/

section SemimartingaleBasics

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous semi-martingale is adapted and has almost surely continuous paths. -/
private lemma IsContinuousSemimartingale.adapted_and_continuous {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    Adapted 𝓕 X ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨hdec.adapted, IsContinuousSemimartingaleDecomposition.continuous hdec⟩

/-- For a complete filtration, a process indistinguishable from a continuous semi-martingale is a
continuous semi-martingale. -/
private lemma IsContinuousSemimartingale.congr (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hXX' : Indistinguishable P X X') :
    IsContinuousSemimartingale 𝓕 P X' := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨M, A, IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec hXX'
    (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩

/-- The sum of two continuous semi-martingales is a continuous semi-martingale. -/
private lemma IsContinuousSemimartingale.add (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hX' : IsContinuousSemimartingale 𝓕 P X') :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω + X' t ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  obtain ⟨M', A', hdec'⟩ := hX'
  exact ⟨fun t ω ↦ M t ω + M' t ω, fun t ω ↦ A t ω + A' t ω,
    IsContinuousSemimartingaleDecomposition.add h𝓕 hdec hdec'⟩

/-- A constant multiple of a continuous semi-martingale is a continuous semi-martingale. -/
private lemma IsContinuousSemimartingale.const_mul {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (c : ℝ) :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ c * X t ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨fun t ω ↦ c * M t ω, fun t ω ↦ c * A t ω,
    IsContinuousSemimartingaleDecomposition.const_mul c hdec⟩

end SemimartingaleBasics

/-! ### Integrands and finite-variation integrals -/

section IntegrandHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- If `V` and `V'` agree almost surely, almost everywhere for `d[M]`, and `C = [M, N]`, then the
Stieltjes integrals `V · C` and `V' · C` are indistinguishable. -/
private lemma finiteVariationIntegral_congr_of_ae_covariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V V' C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C)
    (hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), V s ω = V' s ω) :
    Indistinguishable P (finiteVariationIntegral V C) (finiteVariationIntegral V' C) := by
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hR : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) :=
    (isCovariation_covariation h𝓕 hN hN).1
  have hac := ae_absolutelyContinuous_covariation h𝓕 hM hN hC hQ hR
  filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hVV', hac] with
    ω hCvar hCcont hVVω hacω t
  have hCrc : IsRightContinuous fun s ↦ C s ω := hCcont.isRightContinuous
  have hae : (fun s : ℝ≥0 ↦ V s ω) =ᵐ[(pathVariationMeasure (fun s ↦ C s ω)).restrict (Set.Ioc 0 t)]
      (fun s : ℝ≥0 ↦ V' s ω) :=
    (hacω.restrict (Set.Ioc 0 t)).ae_eq (ae_restrict_of_ae hVVω)
  simpa only [finiteVariationIntegral] using pathIntegral_congr_ae hCvar hCrc hae

private lemma isSemimartingaleIntegral_of_finiteVariation_of_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {A V : ℝ≥0 → Ω → ℝ}
    (hA : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V A) := by
  obtain ⟨V', hV'strong, hV'cont, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' :=
    hV'strong.isStronglyProgressive_of_continuous hV'cont
  have hV'bounded : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V' s ω| ≤ C :=
    .of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'cont ω) t
  have hAV' : IsVariationIntegrand 𝓕 P A V' :=
    isVariationIntegrand_of_bounded hA.continuous_variation hA.hasLocallyFiniteVariation
      hV'prog hV'bounded
  have hI' : IsSemimartingaleIntegral 𝓕 P A V' (finiteVariationIntegral V' A) :=
    ((isSemimartingaleIntegral_special_cases h𝓕 (V := V') (Y := finiteVariationIntegral V' A)).2
      A hA hAV').mpr (Indistinguishable.refl P _)
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) A ω, V' s ω = V s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  have hI : IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V' A) :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hA hI' hEq
  have hF : Indistinguishable P (finiteVariationIntegral V' A) (finiteVariationIntegral V A) := by
    filter_upwards [hVV'] with ω hω t
    simp only [finiteVariationIntegral]
    rw [show (fun s ↦ V' s ω) = fun s ↦ V s ω from funext fun s ↦ (hω s).symm]
  exact IsSemimartingaleIntegral.congr h𝓕 hI (Indistinguishable.refl P A) hF

end IntegrandHelpers

/-! ### Covariation of an integral -/

section CovariationIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For continuous semi-martingales, if `K` is a version of `V · Z` and `C = [X, Z]`, with `V`
adapted and almost surely continuous, then `V · C` is a version of `[X, K]`. -/
theorem isSemimartingaleCovariation_integral (h𝓕 : 𝓕.IsCompleteFor P)
    {X Z V K C : ℝ≥0 → Ω → ℝ}
    (_hX : IsContinuousSemimartingale 𝓕 P X)
    (_hZ : IsContinuousSemimartingale 𝓕 P Z)
    (_hV : Adapted 𝓕 V) (_hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hK : IsSemimartingaleIntegral 𝓕 P Z V K)
    (hC : IsSemimartingaleCovariation 𝓕 P X Z C) :
    IsSemimartingaleCovariation 𝓕 P X K (finiteVariationIntegral V C) := by
  classical
  have hKmem := hK
  obtain ⟨M, A, V', I, hZdec, hI, hAV', hVV', _hKind⟩ := hK
  obtain ⟨N, B, _MX, _AX, hXdec', hZdec', hCov⟩ := hC
  obtain ⟨hMM', -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hZdec hZdec'
  have hCovM : IsCovariation 𝓕 P N M C :=
    IsCovariation.congr h𝓕 hCov (Indistinguishable.refl P N) hMM'.symm (Indistinguishable.refl P C)
  have hMN : IsCovariation 𝓕 P M N C := isCovariation_comm.mp hCovM
  have hIN : IsCovariation 𝓕 P I N (finiteVariationIntegral V' C) :=
    hI.isCovariation N C hXdec'.isContinuousLocalMartingale hMN
  have hNI : IsCovariation 𝓕 P N I (finiteVariationIntegral V' C) :=
    isCovariation_comm.mp hIN
  have hVM : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    simp only [integratorMeasure] at hω
    exact (ae_add_measure_iff.mp hω).1
  have hFInd : Indistinguishable P (finiteVariationIntegral V C) (finiteVariationIntegral V' C) :=
    finiteVariationIntegral_congr_of_ae_covariation h𝓕 hZdec.isContinuousLocalMartingale
      hXdec'.isContinuousLocalMartingale hMN hVM
  have hNI' : IsCovariation 𝓕 P N I (finiteVariationIntegral V C) :=
    IsCovariation.congr h𝓕 hNI (Indistinguishable.refl P N) (Indistinguishable.refl P I) hFInd.symm
  have hK' : IsSemimartingaleIntegral 𝓕 P Z V' K :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hZdec hKmem hVV'
  have hKdec : IsContinuousSemimartingaleDecomposition 𝓕 P K I (finiteVariationIntegral V' A) :=
    ((isSemimartingaleIntegral_iff h𝓕 hZdec hI hAV').2 K).mp hK'
  exact ⟨N, B, I, finiteVariationIntegral V' A, hXdec', hKdec, hNI'⟩

/-- [kallenberg2021], proof of Theorem 18.21 (ii): `[X Y, Z] = X · [Y, Z] + Y · [X, Z]` for
continuous semi-martingales. -/
theorem isSemimartingaleCovariation_mul (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y Z CXY CYZ CXZ : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hZ : IsContinuousSemimartingale 𝓕 P Z)
    (hCXY : IsSemimartingaleCovariation 𝓕 P X Y CXY)
    (hCYZ : IsSemimartingaleCovariation 𝓕 P Y Z CYZ)
    (hCXZ : IsSemimartingaleCovariation 𝓕 P X Z CXZ) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω * Y t ω) Z
      (fun t ω ↦ finiteVariationIntegral X CYZ t ω + finiteVariationIntegral Y CXZ t ω) := by
  obtain ⟨hXad, hXc⟩ := IsContinuousSemimartingale.adapted_and_continuous hX
  obtain ⟨hYad, hYc⟩ := IsContinuousSemimartingale.adapted_and_continuous hY
  obtain ⟨I, hI⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY hXad).2 hXc
  obtain ⟨J, hJ⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX hYad).2 hYc
  have hparts := integration_by_parts h𝓕 hI hJ hCXY
  let ξ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X 0 ω * Y 0 ω
  have hconst_lc : IsContinuousLocalMartingale 𝓕 P ξ :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) ((hXad 0).mul (hYad 0))).1
  have hconst_dec : IsContinuousSemimartingaleDecomposition 𝓕 P ξ ξ (fun _ _ ↦ 0) :=
    { adapted := hconst_lc.toIsLocalMartingale.stronglyAdapted.adapted
      isContinuousLocalMartingale := hconst_lc
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := by
        filter_upwards with ω
        exact (monotone_const.monotoneOn Set.univ).locallyBoundedVariationOn
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hConstCov : IsSemimartingaleCovariation 𝓕 P ξ Z (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_of_finiteVariation h𝓕 hZ hconst_dec
        (.of_forall fun _ _ ↦ rfl))
  have hIcov : IsSemimartingaleCovariation 𝓕 P I Z (finiteVariationIntegral X CYZ) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_integral h𝓕 hZ hY hXad hXc hI
        (isSemimartingaleCovariation_comm.mp hCYZ))
  have hJcov : IsSemimartingaleCovariation 𝓕 P J Z (finiteVariationIntegral Y CXZ) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_integral h𝓕 hZ hX hYad hYc hJ
        (isSemimartingaleCovariation_comm.mp hCXZ))
  have hCXYdec : IsContinuousSemimartingaleDecomposition 𝓕 P CXY (fun _ _ ↦ 0) CXY :=
    isContinuousSemimartingaleDecomposition_of_covariation hCXY
  have hCCov : IsSemimartingaleCovariation 𝓕 P CXY Z (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_of_finiteVariation h𝓕 hZ hCXYdec
        (.of_forall fun _ _ ↦ rfl))
  have h1 : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ξ t ω + I t ω) Z
      (fun t ω ↦ finiteVariationIntegral X CYZ t ω) := by
    have h := isSemimartingaleCovariation_linear h𝓕 hConstCov hIcov (1 : ℝ) (1 : ℝ)
    simpa [ξ] using h
  have h2 : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (ξ t ω + I t ω) + J t ω) Z
      (fun t ω ↦ finiteVariationIntegral X CYZ t ω + finiteVariationIntegral Y CXZ t ω) := by
    have h := isSemimartingaleCovariation_linear h𝓕 h1 hJcov (1 : ℝ) (1 : ℝ)
    simpa using h
  have h3 : IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ ((ξ t ω + I t ω) + J t ω) + CXY t ω) Z
      (fun t ω ↦ finiteVariationIntegral X CYZ t ω + finiteVariationIntegral Y CXZ t ω) := by
    have h := isSemimartingaleCovariation_linear h𝓕 h2 hCCov (1 : ℝ) (1 : ℝ)
    simpa using h
  have hfinal : Indistinguishable P (fun t ω ↦ X t ω * Y t ω)
      (fun t ω ↦ ((ξ t ω + I t ω) + J t ω) + CXY t ω) := by
    filter_upwards [hparts.1] with ω hω t
    have h := hω t
    simp only [ξ] at h ⊢
    linarith
  exact isSemimartingaleCovariation_congr h𝓕 h3 hfinal.symm
    (Indistinguishable.refl P Z) (Indistinguishable.refl P _)

end CovariationIntegral

/-! ### Existence and uniqueness of the Fisk–Stratonovich integral -/

section Stratonovich

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (13) of Chapter 18: for continuous semi-martingales `X` and `Y`, the
integral `∫ X ∘ dY` exists; it is almost surely unique, and it is a continuous semi-martingale. -/
theorem exists_isStratonovichIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsStratonovichIntegral 𝓕 P Y X Z) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsStratonovichIntegral 𝓕 P Y X Z → IsStratonovichIntegral 𝓕 P Y X Z' →
        Indistinguishable P Z Z' ∧ IsContinuousSemimartingale 𝓕 P Z := by
  obtain ⟨hXad, hXc⟩ := IsContinuousSemimartingale.adapted_and_continuous hX
  obtain ⟨I, hI⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY hXad).2 hXc
  obtain ⟨⟨C, hC⟩, hCuniq⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hX hY
  let Z₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω + C t ω / 2
  have hZ₀ : IsStratonovichIntegral 𝓕 P Y X Z₀ := ⟨I, C, hI, hC, Indistinguishable.refl P Z₀⟩
  refine ⟨⟨Z₀, hZ₀⟩, ?_⟩
  intro Z Z' hZ hZ'
  obtain ⟨I₁, C₁, hI₁, hC₁, hZ₁⟩ := hZ
  obtain ⟨I₂, C₂, hI₂, hC₂, hZ₂⟩ := hZ'
  have hII : Indistinguishable P I₁ I₂ := isSemimartingaleIntegral_unique h𝓕 hI₁ hI₂
  have hCC : Indistinguishable P C₁ C₂ := hCuniq C₁ C₂ hC₁ hC₂
  have hSum : Indistinguishable P (fun t ω ↦ I₁ t ω + C₁ t ω / 2)
      (fun t ω ↦ I₂ t ω + C₂ t ω / 2) := by
    filter_upwards [hII, hCC] with ω h1 h2 t
    rw [h1 t, h2 t]
  have hZZ : Indistinguishable P Z Z' := hZ₁.trans (hSum.trans hZ₂.symm)
  have hIsm : IsContinuousSemimartingale 𝓕 P I₁ :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI₁).2
  have hCsm : IsContinuousSemimartingale 𝓕 P C₁ := isContinuousSemimartingale_of_covariation hC₁
  have hC2sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ C₁ t ω / 2) :=
    IsContinuousSemimartingale.congr h𝓕 (IsContinuousSemimartingale.const_mul hCsm (1 / 2 : ℝ))
      (.of_forall fun ω t ↦ by ring)
  have hsumSm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ I₁ t ω + C₁ t ω / 2) :=
    IsContinuousSemimartingale.add h𝓕 hIsm hC2sm
  exact ⟨hZZ, IsContinuousSemimartingale.congr h𝓕 hsumSm hZ₁.symm⟩

/-- For continuous semi-martingales, a Fisk–Stratonovich integral exists with a fixed version if and
only if the candidate is indistinguishable from it. -/
private lemma isStratonovichIntegral_iff_indistinguishable
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y T : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X)
    (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hT : IsStratonovichIntegral 𝓕 P Y X T) :
    ∀ S : ℝ≥0 → Ω → ℝ, IsStratonovichIntegral 𝓕 P Y X S ↔ Indistinguishable P S T := by
  intro S
  constructor
  · intro hS
    exact ((exists_isStratonovichIntegral_and_unique h𝓕 hX hY).2 S T hS hT).1
  · intro hST
    obtain ⟨I, C, hI, hC, hTind⟩ := hT
    exact ⟨I, C, hI, hC, hST.trans hTind⟩

/-- [kallenberg2021], Theorem 18.21 (ii): `X ∘ (Y ∘ Z) = (X Y) ∘ Z` for continuous semi-martingales.
Here `R = Y ∘ Z`, that is `∫ Y ∘ dZ`, and the two integrals `X ∘ R` and `(X Y) ∘ Z` have the same
versions. -/
theorem isStratonovichIntegral_assoc (h𝓕 : 𝓕.IsCompleteFor P) {X Y Z R : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hZ : IsContinuousSemimartingale 𝓕 P Z) (hR : IsStratonovichIntegral 𝓕 P Z Y R) (S : ℝ≥0 → Ω → ℝ) :
    IsStratonovichIntegral 𝓕 P R X S ↔ IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ X t ω * Y t ω) S := by
  obtain ⟨hXad, hXc⟩ := IsContinuousSemimartingale.adapted_and_continuous hX
  obtain ⟨hYad, hYc⟩ := IsContinuousSemimartingale.adapted_and_continuous hY
  -- Write `R = K + D / 2` with `K = Y · Z` and `D = [Y, Z]`.
  have hRmem := hR
  obtain ⟨K, D, hK_YZ, hD, hRind⟩ := hR
  have hXYad : Adapted 𝓕 (fun t ω ↦ X t ω * Y t ω) := hXad.mul hYad
  have hXYc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω * Y t ω := by
    filter_upwards [hXc, hYc] with ω h1 h2 using h1.mul h2
  -- Choose a version `J` of `(X Y) · Z`, a version `C_XZ` of `[X, Z]`, and a version `C_XY` of `[X, Y]`.
  obtain ⟨J, hJ⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hZ hXYad).2 hXYc
  obtain ⟨⟨C_XZ, hC_XZ⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hX hZ
  obtain ⟨⟨C_XY, hC_XY⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hX hY
  -- The chain rule for `X · (Y · Z)`.
  have hK_X : IsSemimartingaleIntegral 𝓕 P K X J :=
    (IsSemimartingaleIntegral.chain h𝓕 hXad hXc hK_YZ J).mpr hJ
  -- The Stieltjes integral `X · D` and its half.
  have hDdec : IsContinuousSemimartingaleDecomposition 𝓕 P D (fun _ _ ↦ 0) D :=
    isContinuousSemimartingaleDecomposition_of_covariation hD
  have hXD : IsSemimartingaleIntegral 𝓕 P D X (finiteVariationIntegral X D) :=
    isSemimartingaleIntegral_of_finiteVariation_of_continuous h𝓕 hDdec hXad hXc
  have hXD2 : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ D t ω / 2) X
      (fun t ω ↦ finiteVariationIntegral X D t ω / 2) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hXD hXD (0 : ℝ) (1 / 2 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring
  -- `X · (K + D / 2) = X · K + (X · D) / 2 = (X Y) · Z + (X · D) / 2`.
  have hXKD : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ K t ω + D t ω / 2) X
      (fun t ω ↦ J t ω + finiteVariationIntegral X D t ω / 2) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hK_X hXD2 (1 : ℝ) (1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring
  let I_L : ℝ≥0 → Ω → ℝ := fun t ω ↦ J t ω + finiteVariationIntegral X D t ω / 2
  have hI_L : IsSemimartingaleIntegral 𝓕 P R X I_L :=
    IsSemimartingaleIntegral.congr h𝓕 hXKD hRind.symm (Indistinguishable.refl P _)
  -- `[X, K] = Y · [X, Z]` and `[X, D / 2] = 0`.
  have hXK : IsSemimartingaleCovariation 𝓕 P X K (finiteVariationIntegral Y C_XZ) :=
    isSemimartingaleCovariation_integral h𝓕 hX hZ hYad hYc hK_YZ hC_XZ
  have hXD0 : IsSemimartingaleCovariation 𝓕 P X D (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_of_finiteVariation h𝓕 hX hDdec (.of_forall fun _ _ ↦ rfl)
  have hXD2cov : IsSemimartingaleCovariation 𝓕 P X (fun t ω ↦ D t ω / 2) (fun _ _ ↦ 0) := by
    have hcomm : IsSemimartingaleCovariation 𝓕 P D X (fun _ _ ↦ 0) :=
      isSemimartingaleCovariation_comm.mp hXD0
    have h := isSemimartingaleCovariation_linear h𝓕 hcomm hcomm (1 / 2 : ℝ) (0 : ℝ)
    have h' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ D t ω / 2) X (fun _ _ ↦ 0) := by
      refine isSemimartingaleCovariation_congr h𝓕 h ?_ (Indistinguishable.refl P X) ?_
      · exact .of_forall fun ω t ↦ by ring
      · exact .of_forall fun ω t ↦ by ring
    exact isSemimartingaleCovariation_comm.mp h'
  -- Combine and transfer from `K + D / 2` to `R`.
  have hXK' : IsSemimartingaleCovariation 𝓕 P K X (finiteVariationIntegral Y C_XZ) :=
    isSemimartingaleCovariation_comm.mp hXK
  have hXD2cov' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ D t ω / 2) X (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp hXD2cov
  have hcomb : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ K t ω + D t ω / 2) X
      (fun t ω ↦ finiteVariationIntegral Y C_XZ t ω) := by
    have h := isSemimartingaleCovariation_linear h𝓕 hXK' hXD2cov' (1 : ℝ) (1 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h ?_ (Indistinguishable.refl P X) ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring
  let C_L : ℝ≥0 → Ω → ℝ := fun t ω ↦ finiteVariationIntegral Y C_XZ t ω
  have hC_L : IsSemimartingaleCovariation 𝓕 P X R C_L := by
    have h := isSemimartingaleCovariation_comm.mp hcomb
    exact isSemimartingaleCovariation_congr h𝓕 h (Indistinguishable.refl P X) hRind.symm
      (Indistinguishable.refl P _)
  let T_L : ℝ≥0 → Ω → ℝ := fun t ω ↦ I_L t ω + C_L t ω / 2
  have hT_L : IsStratonovichIntegral 𝓕 P R X T_L :=
    ⟨I_L, C_L, hI_L, hC_L, Indistinguishable.refl P T_L⟩
  -- The right-hand side: `(X Y) ∘ Z`.
  have hXYcov : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω * Y t ω) Z
      (fun t ω ↦ finiteVariationIntegral X D t ω + finiteVariationIntegral Y C_XZ t ω) :=
    isSemimartingaleCovariation_mul h𝓕 hX hY hZ hC_XY hD hC_XZ
  let C_R : ℝ≥0 → Ω → ℝ := fun t ω ↦
    finiteVariationIntegral X D t ω + finiteVariationIntegral Y C_XZ t ω
  let T_R : ℝ≥0 → Ω → ℝ := fun t ω ↦ J t ω + C_R t ω / 2
  have hT_R : IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ X t ω * Y t ω) T_R :=
    ⟨J, C_R, hJ, hXYcov, Indistinguishable.refl P T_R⟩
  -- The two versions coincide.
  have hTLTR : Indistinguishable P T_L T_R := by
    refine .of_forall fun ω t ↦ ?_
    simp only [T_L, T_R, I_L, C_L, C_R]
    ring
  -- Semi-martingale hypotheses for the uniqueness.
  have hR0 : IsStratonovichIntegral 𝓕 P Z Y (fun t ω ↦ K t ω + D t ω / 2) :=
    ⟨K, D, hK_YZ, hD, Indistinguishable.refl P _⟩
  have hR_sm : IsContinuousSemimartingale 𝓕 P R :=
    ((exists_isStratonovichIntegral_and_unique h𝓕 hY hZ).2 R _ hRmem hR0).2
  obtain ⟨I_XY, hI_XY⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY hXad).2 hXc
  obtain ⟨J_XY, hJ_XY⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX hYad).2 hYc
  have hXY_sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω * Y t ω) :=
    (integration_by_parts h𝓕 hI_XY hJ_XY hC_XY).2
  -- Reduce both sides to indistinguishability from the common version.
  have hLiff := isStratonovichIntegral_iff_indistinguishable h𝓕 hX hR_sm hT_L S
  have hRiff := isStratonovichIntegral_iff_indistinguishable h𝓕 hXY_sm hZ hT_R S
  rw [hLiff, hRiff]
  constructor
  · intro h
    exact h.trans hTLTR
  · intro h
    exact h.trans hTLTR.symm

end Stratonovich

end Kallenberg.Internal.StochasticCalculus
