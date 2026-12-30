/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralJumps
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.Semimartingales.PredictableJumps

/-! # Integration by parts with a predictable process of finite variation (Lemma 20.10)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Preliminaries on the jump process of a predictable process -/

section Basics

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A predictable, almost surely càdlàg process of locally finite variation is a semi-martingale. -/
private lemma isSemimartingale_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hfv : HasLocallyFiniteVariation P A) : IsSemimartingale 𝓕 P A :=
  (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 A (adapted_of_isPredictableProcess h𝓕 hA) hcad hfv

/-! ### The sum of the jump products as a covariation -/

/-- The process `(t, ω) ↦ ∑_{s ≤ t} ΔA_s ΔX_s`. -/
private noncomputable def tsumCovariation (A X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)

/-- Step for [kallenberg2021], Theorem 20.6 (viii): a covariation of a process `A` of locally finite
variation with `X` is almost surely the sum of the products of the jumps on `[0, t]`. -/
private lemma indistinguishable_of_isOptionalCovariation_tsum (h𝓕 : 𝓕.IsCompleteFor P)
    {A X C : ℝ≥0 → Ω → ℝ} (hfv : HasLocallyFiniteVariation P A)
    (hC : IsOptionalCovariation 𝓕 P A X C) : Indistinguishable P C (tsumCovariation A X) := by
  have hC' : IsOptionalCovariation 𝓕 P X A C := isOptionalCovariation_comm.1 hC
  filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 hfv hC'] with ω hω t
  rw [show C t ω = ∑' s : Set.Iic t,
    pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) from (hω t).2]
  exact tsum_congr fun s ↦ mul_comm _ _

/-- Step for [kallenberg2021], Theorem 20.6 (viii): `J` is a version of `[A, X]`, for a predictable
process `A` of locally finite variation, if and only if it is indistinguishable from the sum of the
jump products. -/
private lemma isOptionalCovariation_iff_indistinguishable_tsum (h𝓕 : 𝓕.IsCompleteFor P)
    {A X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) (hAsem : IsSemimartingale 𝓕 P A)
    (hfv : HasLocallyFiniteVariation P A) (J : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P A X J ↔ Indistinguishable P J (tsumCovariation A X) := by
  obtain ⟨⟨C, hC⟩, huniq, -⟩ := exists_isOptionalCovariation_and_unique h𝓕 hAsem hX
  have hCtsum := indistinguishable_of_isOptionalCovariation_tsum h𝓕 hfv hC
  constructor
  · intro hJ
    exact (huniq J C hJ hC).trans hCtsum
  · intro hJ
    exact IsOptionalCovariation.congr h𝓕 hC (.refl P A) (.refl P X) (hCtsum.trans hJ.symm)

end Basics

/-! ### The Stieltjes integral against a process of locally finite variation -/

section FiniteVariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Step for [kallenberg2021], Theorem 20.6 (viii): the Stieltjes integral against a process `B` of
locally finite variation of the jump process of an almost surely càdlàg process `A` is the sum of
the products of the jumps. -/
private lemma finiteVariationIntegral_pathJump_eq_tsum {A B : ℝ≥0 → Ω → ℝ}
    (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hBcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω) (hBfv : HasLocallyFiniteVariation P B)
    (hV : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ A s ω) t)) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ pathJump (fun s ↦ A s ω) t) B)
      (fun t ω ↦ ∑' s : Set.Iic t,
        pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ B r ω) (s : ℝ≥0)) := by
  filter_upwards [hAcad, hBcad, hBfv, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV]
    with ω hAc hBc hBv hInt
  intro t
  exact pathIntegral_eq_tsum_of_countable_support hBv hBc.isRightContinuous
    (hInt _ hBv hBc.isRightContinuous t) (Kallenberg.Internal.LevyProcesses.countable_setOf_pathJump_ne_zero hAc)

end FiniteVariation

/-! ### Continuous paths and predictability -/

section Continuity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An adapted process with almost surely continuous paths is predictable, for a complete
filtration. -/
private lemma isPredictableProcess_of_isStronglyAdapted_of_ae_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {K : ℝ≥0 → Ω → ℝ} (hK : StronglyAdapted 𝓕 K) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ K t ω) :
    IsPredictableProcess 𝓕 P K := by
  classical
  set N : Set Ω := {ω | ¬ Continuous fun t ↦ K t ω} with hNdef
  have hN : P N = 0 := by
    rw [ae_iff] at hcont
    simpa [N] using hcont
  have hNm : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let K' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else K t ω
  have hK'ad : StronglyAdapted 𝓕 K' := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hNm
    exact StronglyMeasurable.ite hNt stronglyMeasurable_const (hK t)
  have hK'cont : ∀ ω, Continuous fun t ↦ K' t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t : ℝ≥0 ↦ K' t ω) = fun _ => 0 := by
        funext t; simp [K', hω]
      rw [hconst]
      exact continuous_const
    · have hfun : (fun t : ℝ≥0 ↦ K' t ω) = fun t => K t ω := by
        funext t; simp [K', hω]
      rw [hfun]
      by_contra hc
      exact hω hc
  have hK'pred : IsStronglyPredictable 𝓕 K' :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hK'ad fun ω =>
      (hK'cont ω).isLeftContinuous
  refine ⟨K', hK'pred, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω t
  simp [K', hω]

end Continuity

/-! ### Bilinearity of the covariation -/

section Bilinear

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The covariation is bilinear, in both arguments. -/
private lemma isOptionalCovariation_bilinear (h𝓕 : 𝓕.IsCompleteFor P)
    {X₁ X₂ Y₁ Y₂ C₁₁ C₁₂ C₂₁ C₂₂ : ℝ≥0 → Ω → ℝ}
    (h11 : IsOptionalCovariation 𝓕 P X₁ Y₁ C₁₁) (h12 : IsOptionalCovariation 𝓕 P X₁ Y₂ C₁₂)
    (h21 : IsOptionalCovariation 𝓕 P X₂ Y₁ C₂₁) (h22 : IsOptionalCovariation 𝓕 P X₂ Y₂ C₂₂)
    (a b c d : ℝ) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω) (fun t ω ↦ c * Y₁ t ω + d * Y₂ t ω)
      (fun t ω ↦ a * c * C₁₁ t ω + d * a * C₁₂ t ω + b * c * C₂₁ t ω + d * b * C₂₂ t ω) := by
  have h1 : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω) Y₁
      (fun t ω ↦ a * C₁₁ t ω + b * C₂₁ t ω) := isOptionalCovariation_linear h𝓕 h11 h21 a b
  have h2 : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω) Y₂
      (fun t ω ↦ a * C₁₂ t ω + b * C₂₂ t ω) := isOptionalCovariation_linear h𝓕 h12 h22 a b
  have h1' : IsOptionalCovariation 𝓕 P Y₁ (fun t ω ↦ a * X₁ t ω + b * X₂ t ω)
      (fun t ω ↦ a * C₁₁ t ω + b * C₂₁ t ω) := isOptionalCovariation_comm.1 h1
  have h2' : IsOptionalCovariation 𝓕 P Y₂ (fun t ω ↦ a * X₁ t ω + b * X₂ t ω)
      (fun t ω ↦ a * C₁₂ t ω + b * C₂₂ t ω) := isOptionalCovariation_comm.1 h2
  have h3 : IsOptionalCovariation 𝓕 P (fun t ω ↦ c * Y₁ t ω + d * Y₂ t ω)
      (fun t ω ↦ a * X₁ t ω + b * X₂ t ω)
      (fun t ω ↦ c * (a * C₁₁ t ω + b * C₂₁ t ω) + d * (a * C₁₂ t ω + b * C₂₂ t ω)) :=
    isOptionalCovariation_linear h𝓕 h1' h2' c d
  have h4 : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω)
      (fun t ω ↦ c * Y₁ t ω + d * Y₂ t ω)
      (fun t ω ↦ c * (a * C₁₁ t ω + b * C₂₁ t ω) + d * (a * C₁₂ t ω + b * C₂₂ t ω)) :=
    isOptionalCovariation_comm.1 h3
  refine IsOptionalCovariation.congr h𝓕 h4 (.refl P _) (.refl P _) (.of_forall fun ω t ↦ ?_)
  ring

/-- A continuous finite-variation semimartingale has zero covariation with every semimartingale. -/
private lemma isOptionalCovariation_zero_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X S : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hSs : IsSemimartingale 𝓕 P S)
    (hSfv : HasLocallyFiniteVariation P S) (hScont : ∀ᵐ ω ∂P, Continuous fun t ↦ S t ω) :
    IsOptionalCovariation 𝓕 P X S (fun _ _ ↦ 0) := by
  obtain ⟨⟨C, hC⟩, -, -⟩ := exists_isOptionalCovariation_and_unique h𝓕 hX hSs
  have hCzero : ∀ᵐ ω ∂P, ∀ t, C t ω = 0 := by
    filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 hSfv hC, hScont] with ω h1 h2 t
    rw [(h1 t).2]
    have hj : ∀ s : Set.Iic t, pathJump (fun r ↦ S r ω) (s : ℝ≥0) = 0 := by
      intro s
      have hleft : Function.leftLim (fun r ↦ S r ω) (s : ℝ≥0) = S (s : ℝ≥0) ω := by
        by_cases hs : (s : ℝ≥0) = 0
        · rw [hs]
          exact leftLim_eq_of_eq_bot _ (by simp)
        · have hpos : 0 < (s : ℝ≥0) := pos_iff_ne_zero.2 hs
          exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩)
            ((h2.tendsto (s : ℝ≥0)).mono_left nhdsWithin_le_nhds)
      simp [pathJump, hleft]
    have hz : (fun s : Set.Iic t => pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ S r ω) (s : ℝ≥0))
        = fun _ => 0 := by
      funext s
      rw [hj s, mul_zero]
    rw [hz, tsum_zero]
  refine IsOptionalCovariation.congr h𝓕 hC (.refl P X) (.refl P S) ?_
  filter_upwards [hCzero] with ω h t
  exact (h t).trans (by simp)

end Bilinear

/-! ### The jump integral of a local `L²`-martingale -/

section LocalL2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The Stieltjes integral of `1` against a right-continuous path of locally finite variation is the
increment of the path. -/
private lemma pathIntegral_one_eq_sub {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathIntegral (fun _ => (1 : ℝ)) x t = x t - x 0 := by
  have hp_mono : Monotone fun r : ℝ≥0 ↦ (pathVariation x r + (x r - x 0)) / 2 := by
    intro s t hst
    have h := abs_le.1 (abs_sub_le_pathVariation_sub hx hst)
    dsimp only
    linarith [h.1]
  have hp_rc : IsRightContinuous fun r : ℝ≥0 ↦ (pathVariation x r + (x r - x 0)) / 2 :=
    (isRightContinuous_pathVariation hx hrc).continuous_comp₂ hrc
      (φ := fun a b => (a + (b - x 0)) / 2) (by fun_prop)
  have hq_mono : Monotone fun r : ℝ≥0 ↦ (pathVariation x r - (x r - x 0)) / 2 := by
    intro s t hst
    have h := abs_le.1 (abs_sub_le_pathVariation_sub hx hst)
    dsimp only
    linarith [h.2]
  have hq_rc : IsRightContinuous fun r : ℝ≥0 ↦ (pathVariation x r - (x r - x 0)) / 2 :=
    (isRightContinuous_pathVariation hx hrc).continuous_comp₂ hrc
      (φ := fun a b => (a - (b - x 0)) / 2) (by fun_prop)
  have hval (a : ℝ≥0 → ℝ) (ha : Monotone a) (harc : IsRightContinuous a)
      (h0 : a 0 = 0) :
      ∫ s in Set.Ioc 0 t, (1 : ℝ) ∂pathMeasure a = a t := by
    have hmeas : pathMeasure a (Set.Ioc 0 t) = ENNReal.ofReal (a t - a 0) :=
      (pathMeasure_spec ha harc).1 0 t
    have hnn : 0 ≤ a t - a 0 := sub_nonneg.2 (ha zero_le)
    have htoReal : (pathMeasure a (Set.Ioc 0 t)).toReal = a t := by
      rw [hmeas, ENNReal.toReal_ofReal hnn, h0, sub_zero]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact htoReal
  have hp0 : (pathVariation x 0 + (x 0 - x 0)) / 2 = 0 := by
    rw [sub_self, add_zero, pathVariation_zero, zero_div]
  have hq0 : (pathVariation x 0 - (x 0 - x 0)) / 2 = 0 := by
    rw [sub_self, sub_zero, pathVariation_zero, zero_div]
  rw [pathIntegral, hval _ hp_mono hp_rc hp0, hval _ hq_mono hq_rc hq0]
  ring

/-- Step for [kallenberg2021], Lemma 20.10: for a predictable process `A` of locally finite
variation with almost surely càdlàg paths and a local `L²`-martingale `M`, the integral `ΔA · M` is
the sum of the products of the jumps. -/
private lemma l2MartingaleIntegral_pathJump_eq_tsum (h𝓕 : 𝓕.IsCompleteFor P)
    {A M I : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAfv : HasLocallyFiniteVariation P A)
    (hMl2 : IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω)
    (hMstrong : StronglyAdapted 𝓕 M) (hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hI : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω)
      (fun t ω ↦ pathJump (fun s ↦ A s ω) t) I) :
    Indistinguishable P I (tsumCovariation A M) := by
  set V : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathJump (fun s ↦ A s ω) t with hVdef
  have hV : IsLocallyBoundedPredictable 𝓕 P V := isLocallyBoundedPredictable_pathJump h𝓕 hA hAcad
  have hAad : Adapted 𝓕 A := adapted_of_isPredictableProcess h𝓕 hA
  have hAsem : IsSemimartingale 𝓕 P A := isSemimartingale_of_isPredictableProcess h𝓕 hA hAcad hAfv
  have hMsub_lm : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - M 0 ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hMl2 hMl2).1.1
  have hMsub_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω - M 0 ω := by
    filter_upwards [hMcad] with ω h
    exact (h.fun_sub IsCadlag.const).isRightContinuous
  have hM0lm : IsLocalMartingale 𝓕 P fun _ : ℝ≥0 ↦ M 0 :=
    (Kallenberg.Internal.Compensator.isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2 (M 0) (hMstrong 0).measurable
  have hMsum : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω := by
    have h1 := IsLocalMartingale.add h𝓕 hMsub_lm hM0lm hMsub_rc
      (.of_forall fun ω => IsRightContinuous.const (c := M 0 ω))
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h1 (.of_forall fun ω t ↦ ?_)
    ring
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hMsum hMcad
  -- the covariation `C = [A, M]`
  obtain ⟨⟨C, hC⟩, _, hCprops⟩ := exists_isOptionalCovariation_and_unique h𝓕 hAsem hMsem
  have hCadapt : Adapted 𝓕 C := (hCprops C hC).1
  have hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω := (hCprops C hC).2.1
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := (hCprops C hC).2.2.1
  have hCfv : HasLocallyFiniteVariation P C := (hCprops C hC).2.2.2
  have hCjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ C s ω) t = V t ω * pathJump (fun s ↦ M s ω) t :=
    ae_pathJump_optionalCovariation h𝓕 hC
  have hCtsum : Indistinguishable P C (tsumCovariation A M) :=
    indistinguishable_of_isOptionalCovariation_tsum h𝓕 hAfv hC
  -- `C` has locally integrable variation
  obtain ⟨τ, hτ, hτb⟩ := hV.exists_localizing
  choose Cn hCn using hτb
  have hC_liv : HasLocallyIntegrableVariation 𝓕 P C := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hCadapt hCcad hCfv hMsum hMcad hτ
      (C := Cn) ?_
    filter_upwards [hCjump, ae_all_iff.2 hCn] with ω hj hb n t ht htn
    rw [hj t, abs_mul]
    have h1 : |V t ω| ≤ Cn n := hb n t ht htn
    by_cases hnn : 0 ≤ Cn n
    · nlinarith [abs_nonneg (pathJump (fun s ↦ M s ω) t)]
    · exfalso
      linarith [abs_nonneg (V t ω)]
  obtain ⟨Ŝ, hŜ⟩ := (exists_isSignedCompensator_and_unique h𝓕).1 C hCadapt hCcad hC_liv
  have hŜcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Ŝ t ω := hŜ.isCadlag_compensator
  have hŜ0 : ∀ᵐ ω ∂P, Ŝ 0 ω = 0 := hŜ.zero
  have hŜfv : HasLocallyFiniteVariation P Ŝ := hŜ.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hŜpred : IsPredictableProcess 𝓕 P Ŝ := hŜ.isPredictableProcess
  have hD_lm : IsLocalMartingale 𝓕 P fun t ω ↦ C t ω - Ŝ t ω := hŜ.isLocalMartingale
  -- the integral `I` and its jumps
  have hIlm : IsLocalMartingale 𝓕 P I :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1.1
  have hIcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1.2.1
  have hI0 : ∀ᵐ ω ∂P, I 0 ω = 0 := hI.zero
  have hIjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
    filter_upwards [ae_pathJump_l2MartingaleIntegral h𝓕 hI, hMcad] with ω hj hc t
    rw [hj t, pathJump_sub_const_of_isCadlag hc (M 0 ω) t]
  -- `I - C` is continuous
  have hKcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω - C t ω := by
    filter_upwards [hIcad, hCcad] with ω h1 h2
    exact h1.fun_sub h2
  have hKjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω - C s ω) t = 0 := by
    filter_upwards [hIcad, hCcad, hIjump, hCjump] with ω h1 h2 hj1 hj2 t
    rw [pathJump_sub_of_isCadlag h1 h2, hj1 t, hj2 t, sub_self]
  have hKcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω - C t ω := by
    filter_upwards [hKcad, hKjump] with ω h1 h2
    exact continuous_of_isCadlag_of_pathJump_eq_zero h1 h2
  -- `Ŝ` is continuous, via predictability of `R = I - (C - Ŝ)`
  set R : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω - (C t ω - Ŝ t ω) with hRdef
  have hRlm : IsLocalMartingale 𝓕 P R := by
    have hDrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ C t ω - Ŝ t ω := by
      filter_upwards [hCcad, hŜcad] with ω h1 h2
      exact (h1.fun_sub h2).isRightContinuous
    exact IsLocalMartingale.sub h𝓕 hIlm hD_lm
      (hIcad.mono fun ω h => h.isRightContinuous) hDrc
  have hR0 : ∀ᵐ ω ∂P, R 0 ω = 0 := by
    filter_upwards [hI0, hC0, hŜ0] with ω h1 h2 h3
    simp only [R, h1, h2, h3, sub_zero]
  have hKstrong : StronglyAdapted 𝓕 fun t ω ↦ I t ω - C t ω :=
    fun t => (hIlm.stronglyAdapted t).sub (hCadapt t).stronglyMeasurable
  have hKpred : IsPredictableProcess 𝓕 P fun t ω ↦ I t ω - C t ω :=
    isPredictableProcess_of_isStronglyAdapted_of_ae_continuous h𝓕 hKstrong hKcont
  have hRpred : IsPredictableProcess 𝓕 P R := by
    have h1 : IsPredictableProcess 𝓕 P fun t ω ↦ (I t ω - C t ω) + Ŝ t ω :=
      isPredictableProcess_add hKpred hŜpred
    exact isPredictableProcess_congr h1 (.of_forall fun ω t => by simp only [R]; ring)
  obtain ⟨R', hR'pred, hRR'⟩ := hRpred
  have hR'lm : IsLocalMartingale 𝓕 P R' := IsLocalMartingale.congr_indistinguishable h𝓕 hRlm hRR'
  have hRcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := by
    filter_upwards [hIcad, hCcad, hŜcad] with ω h1 h2 h3
    exact h1.fun_sub (h2.fun_sub h3)
  have hRrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ R' t ω := by
    filter_upwards [hRR', hRcad] with ω h1 h2
    have hfun : (fun t => R' t ω) = fun t => R t ω := funext fun t => (h1 t).symm
    rw [hfun]
    exact h2.isRightContinuous
  have hR'cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R' t ω :=
    Kallenberg.Internal.Compensator.ae_continuous_of_isStronglyPredictable h𝓕 hR'lm hRrc hR'pred
  have hRcont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω := by
    filter_upwards [hRR', hR'cont] with ω h1 h2
    have hfun : (fun t => R t ω) = fun t => R' t ω := funext fun t => h1 t
    rw [hfun]
    exact h2
  have hŜcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Ŝ t ω := by
    filter_upwards [hRcont, hKcont] with ω h1 h2
    have hfun : (fun t => Ŝ t ω) = fun t => R t ω - (I t ω - C t ω) := by
      funext t; simp only [R]; ring
    rw [hfun]
    exact h1.sub h2
  -- the quadratic variation of `I` and the covariations with `C`
  obtain ⟨⟨Q, hQ⟩, _, hQprops⟩ := exists_isOptionalCovariation_and_unique h𝓕 hMsem hMsem
  have hQcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω := (hQprops Q hQ).2.1
  have hQfv : HasLocallyFiniteVariation P Q := (hQprops Q hQ).2.2.2
  have hQjump : ∀ᵐ ω ∂P, ∀ t,
      pathJump (fun s ↦ Q s ω) t = pathJump (fun s ↦ M s ω) t * pathJump (fun s ↦ M s ω) t :=
    ae_pathJump_optionalCovariation h𝓕 hQ
  have hMdec : IsSemimartingaleDecomposition 𝓕 P M M fun _ _ ↦ 0 :=
    { adapted := hMstrong.adapted
      isLocalMartingale := hMsum
      isCadlag_martingale := hMcad
      adapted_variation := fun _ ↦ measurable_const
      isCadlag_variation := .of_forall fun _ ↦ IsCadlag.const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ (add_zero _).symm }
  have hMpredint : IsPredictableIntegral 𝓕 P M V I := by
    refine ⟨hV, M, fun _ _ ↦ 0, I, hMdec, hI, ?_⟩
    filter_upwards with ω t
    rw [finiteVariationIntegral_zero_right, add_zero]
  have hIM : IsOptionalCovariation 𝓕 P I M (finiteVariationIntegral V Q) :=
    isOptionalCovariation_predictableIntegral h𝓕 hMpredint hQ
  have hMI : IsOptionalCovariation 𝓕 P M I (finiteVariationIntegral V Q) :=
    isOptionalCovariation_comm.1 hIM
  have hII1 : IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral V (finiteVariationIntegral V Q)) :=
    isOptionalCovariation_predictableIntegral h𝓕 hMpredint hMI
  set V2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω * V t ω with hV2def
  have hV2 : IsLocallyBoundedPredictable 𝓕 P V2 := IsLocallyBoundedPredictable.mul hV hV
  have hchain : Indistinguishable P (finiteVariationIntegral V (finiteVariationIntegral V Q))
      (finiteVariationIntegral V2 Q) := by
    filter_upwards [hQfv, hQcad, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV2] with ω hqv hqc hvint hv2int
    intro t
    exact pathIntegral_pathIntegral hqv hqc.isRightContinuous (fun s => hvint _ hqv hqc.isRightContinuous s)
      (hv2int _ hqv hqc.isRightContinuous t)
  have hII2 : IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral V2 Q) :=
    IsOptionalCovariation.congr h𝓕 hII1 (.refl P I) (.refl P I) hchain
  -- evaluation of `V² · [M]` as a sum over the jumps
  have hV2Q_tsum : ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V2 Q t ω =
      ∑' s : Set.Iic t, V s ω ^ 2 * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
    filter_upwards [hQcad, hQfv, hAcad, hQjump,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV2] with ω hqc hqv hac hqj hint
    intro t
    have hcount : Set.Countable {s : ℝ≥0 | V2 s ω ≠ 0} := by
      have hset : {s : ℝ≥0 | V2 s ω ≠ 0} = {s : ℝ≥0 | pathJump (fun r ↦ A r ω) s ≠ 0} := by
        ext s
        simp [hV2def, hVdef]
      rw [hset]
      exact Kallenberg.Internal.LevyProcesses.countable_setOf_pathJump_ne_zero hac
    refine (pathIntegral_eq_tsum_of_countable_support hqv hqc.isRightContinuous
      (hint _ hqv hqc.isRightContinuous t) hcount).trans ?_
    exact tsum_congr fun s => by rw [hqj (s : ℝ≥0)]; simp only [hV2def]; ring
  -- `[I, C]` and `[C, C]` are both the same sum
  have hIsem : IsSemimartingale 𝓕 P I := (isSemimartingale_of_isOptionalCovariation hII2).1
  have hCsem : IsSemimartingale 𝓕 P C :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 C hCadapt hCcad hCfv
  obtain ⟨⟨D, hD⟩, _, -⟩ := exists_isOptionalCovariation_and_unique h𝓕 hIsem hCsem
  have hD_eq : ∀ᵐ ω ∂P, ∀ t, D t ω =
      ∑' s : Set.Iic t, V s ω ^ 2 * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 hCfv hD, hIjump, hCjump] with ω hd hjI hjC
    intro t
    rw [(hd t).2]
    exact tsum_congr fun s => by rw [hjI (s : ℝ≥0), hjC (s : ℝ≥0)]; ring
  obtain ⟨⟨E, hE⟩, _, -⟩ := exists_isOptionalCovariation_and_unique h𝓕 hCsem hCsem
  have hE_eq : ∀ᵐ ω ∂P, ∀ t, E t ω =
      ∑' s : Set.Iic t, V s ω ^ 2 * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 hCfv hE, hCjump] with ω hd hjC
    intro t
    rw [(hd t).2]
    exact tsum_congr fun s => by rw [hjC (s : ℝ≥0)]; ring
  -- the covariations with the continuous process `Ŝ` vanish
  have hŜsem : IsSemimartingale 𝓕 P Ŝ :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 Ŝ
      (adapted_of_isPredictableProcess h𝓕 hŜpred) hŜcad hŜfv
  have hIŜ : IsOptionalCovariation 𝓕 P I Ŝ (fun _ _ ↦ 0) :=
    isOptionalCovariation_zero_of_continuous h𝓕 hIsem hŜsem hŜfv hŜcont
  have hCŜ : IsOptionalCovariation 𝓕 P C Ŝ (fun _ _ ↦ 0) :=
    isOptionalCovariation_zero_of_continuous h𝓕 hCsem hŜsem hŜfv hŜcont
  have hŜŜ : IsOptionalCovariation 𝓕 P Ŝ Ŝ (fun _ _ ↦ 0) :=
    isOptionalCovariation_zero_of_continuous h𝓕 hŜsem hŜsem hŜfv hŜcont
  -- `[R, R] = [I - C, I - C] = V²·[M] - 2 [I, C] + [C, C] = 0`
  have hCI : IsOptionalCovariation 𝓕 P C I D := isOptionalCovariation_comm.1 hD
  have hKK : IsOptionalCovariation 𝓕 P (fun t ω ↦ I t ω - C t ω) (fun t ω ↦ I t ω - C t ω)
      (fun t ω ↦ finiteVariationIntegral V2 Q t ω - 2 * D t ω + E t ω) := by
    have h := isOptionalCovariation_bilinear h𝓕 hII2 hD hCI hE 1 (-1) 1 (-1)
    refine IsOptionalCovariation.congr h𝓕 h (.of_forall fun ω t => by ring) (.of_forall fun ω t => by ring)
      (.of_forall fun ω t ↦ ?_)
    ring
  have hKŜ : IsOptionalCovariation 𝓕 P (fun t ω ↦ I t ω - C t ω) Ŝ (fun _ _ ↦ 0) := by
    have h := isOptionalCovariation_linear h𝓕 hIŜ hCŜ 1 (-1)
    refine IsOptionalCovariation.congr h𝓕 h (.of_forall fun ω t => by ring) (.refl P _)
      (.of_forall fun ω t ↦ ?_)
    ring
  have hŜK : IsOptionalCovariation 𝓕 P Ŝ (fun t ω ↦ I t ω - C t ω) (fun _ _ ↦ 0) :=
    isOptionalCovariation_comm.1 hKŜ
  have hRRcov : IsOptionalCovariation 𝓕 P R R
      (fun t ω ↦ finiteVariationIntegral V2 Q t ω - 2 * D t ω + E t ω) := by
    have h := isOptionalCovariation_bilinear h𝓕 hKK hKŜ hŜK hŜŜ 1 1 1 1
    refine IsOptionalCovariation.congr h𝓕 h (.of_forall fun ω t => by simp only [hRdef]; ring)
      (.of_forall fun ω t => by simp only [hRdef]; ring) (.of_forall fun ω t ↦ ?_)
    ring
  have hRRzero : IsOptionalCovariation 𝓕 P R R (fun _ _ ↦ 0) := by
    have hz : Indistinguishable P (fun t ω ↦ finiteVariationIntegral V2 Q t ω - 2 * D t ω + E t ω) 0 := by
      filter_upwards [hV2Q_tsum, hD_eq, hE_eq] with ω h1 h2 h3 t
      rw [h1 t, h2 t, h3 t]
      simp only [Pi.zero_apply]
      ring
    refine IsOptionalCovariation.congr h𝓕 hRRcov (.refl P R) (.refl P R) ?_
    filter_upwards [hz] with ω h t
    simpa using h t
  -- `R` vanishes
  have hRsem : IsSemimartingale 𝓕 P R :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 R hRlm hRcad
  have hR2lm : IsLocalMartingale 𝓕 P fun t ω ↦ R t ω * R t ω := by
    obtain ⟨I', J', hI', hJ', h0⟩ := hRRzero
    have hI'sem : IsSemimartingale 𝓕 P I' :=
      ((exists_isPredictableIntegral_and_unique h𝓕 hRsem hI'.1).2.2 I' hI').1
    have hJ'sem : IsSemimartingale 𝓕 P J' :=
      ((exists_isPredictableIntegral_and_unique h𝓕 hRsem hJ'.1).2.2 J' hJ').1
    have hI'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I' t ω :=
      (ae_isCadlag_of_isSemimartingale hI'sem).mono fun ω h => h.isRightContinuous
    have hJ'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ J' t ω :=
      (ae_isCadlag_of_isSemimartingale hJ'sem).mono fun ω h => h.isRightContinuous
    have hI'lm : IsLocalMartingale 𝓕 P I' := isLocalMartingale_predictableIntegral h𝓕 hRlm hI'
    have hJ'lm : IsLocalMartingale 𝓕 P J' := isLocalMartingale_predictableIntegral h𝓕 hRlm hJ'
    have hconstlm : IsLocalMartingale 𝓕 P (fun _ : ℝ≥0 ↦ fun ω ↦ R 0 ω * R 0 ω) :=
      (Kallenberg.Internal.Compensator.isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2
        (fun ω ↦ R 0 ω * R 0 ω) ((hRlm.stronglyAdapted 0).measurable.mul (hRlm.stronglyAdapted 0).measurable)
    have h1lm : IsLocalMartingale 𝓕 P fun t ω ↦ R 0 ω * R 0 ω + I' t ω :=
      IsLocalMartingale.add h𝓕 hconstlm hI'lm (.of_forall fun ω => IsRightContinuous.const) hI'rc
    have h1rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ R 0 ω * R 0 ω + I' t ω := by
      filter_upwards [hI'rc] with ω h
      exact (IsRightContinuous.const).add h
    have h2lm : IsLocalMartingale 𝓕 P fun t ω ↦ (R 0 ω * R 0 ω + I' t ω) + J' t ω :=
      IsLocalMartingale.add h𝓕 h1lm hJ'lm h1rc hJ'rc
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h2lm ?_
    filter_upwards [h0] with ω hω
    intro t
    have h3 := hω t
    linarith
  have hRcov18 : IsCovariation 𝓕 P R R (fun _ _ ↦ 0) :=
    { continuous := .of_forall fun _ ↦ continuous_const
      zero := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      isLocalMartingale := by
        refine IsLocalMartingale.congr_indistinguishable h𝓕 hR2lm (.of_forall fun ω t => ?_)
        ring }
  have hRzero : Indistinguishable P R (fun _ _ ↦ 0) :=
    Kallenberg.Internal.BrownianCalculus.indistinguishable_zero_of_isCovariation_zero h𝓕 ⟨hRlm, hRcont⟩ hR0 hRcov18
  have hIeq : Indistinguishable P I (fun t ω ↦ C t ω - Ŝ t ω) := by
    filter_upwards [hRzero] with ω hω t
    have h := hω t
    simp only [R] at h
    linarith
  -- `Ŝ = 0`, using `U = 1_{V = 0}`
  obtain ⟨V', hV'pred, hVV'⟩ := hV.isPredictableProcess
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ if V' t ω = 0 then 1 else 0
  have hUstrong : IsStronglyPredictable 𝓕 U := by
    classical
    have hmeas : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | Function.uncurry V' p = (0 : ℝ)} :=
      hV'pred.measurableSet_eq_fun stronglyMeasurable_const
    have h := (stronglyMeasurable_const (α := ℝ≥0 × Ω) (b := (1 : ℝ))).indicator hmeas
    show StronglyMeasurable[𝓕.predictable] (Function.uncurry U)
    convert h using 1
    funext p
    simp only [U, Set.indicator, Function.uncurry]
    by_cases h0 : V' p.1 p.2 = 0 <;> simp [h0]
  have hU : IsLocallyBoundedPredictable 𝓕 P U :=
    isLocallyBoundedPredictable_of_bound ⟨U, hUstrong, .refl P U⟩ (K := 1) fun t ω => by
      simp only [U]; split_ifs <;> norm_num
  have hUV0 : ∀ᵐ ω ∂P, ∀ t, U t ω = if V t ω = 0 then (1 : ℝ) else 0 := by
    filter_upwards [hVV'] with ω hω t
    simp only [U]
    rw [show V' t ω = V t ω from (hω t).symm]
  -- `U · C = 0`
  have hUC : Indistinguishable P (finiteVariationIntegral U C) 0 := by
    filter_upwards [hCfv, hCcad, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hU,
      hCtsum, hCjump, hUV0] with ω hcv hcc huint hcts hcj hueq
    intro t
    have hall := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      (A := fun r (_ : Unit) => C r ω) (ω := ()) hcv hcc.isRightContinuous
    have hCc_zero : ∀ s : ℝ≥0, finiteVariationContinuousPart (fun r (_ : Unit) => C r ω) s () = 0 := by
      intro s
      simp only [finiteVariationContinuousPart]
      have h1 : C s ω = ∑' r : Set.Iic s, pathJump (fun q => C q ω) (r : ℝ≥0) := by
        rw [hcts s]
        exact tsum_congr fun r => by rw [hcj (r : ℝ≥0)]
      rw [h1, sub_self]
    have hzero1 : pathIntegral (fun s => U s ω)
        (fun s => finiteVariationContinuousPart (fun r (_ : Unit) => C r ω) s ()) t = 0 := by
      have hfun : (fun s => finiteVariationContinuousPart (fun r (_ : Unit) => C r ω) s ()) =
          fun _ => (0 : ℝ) := funext hCc_zero
      rw [hfun]
      exact pathIntegral_const_integrator _ 0 t
    have hzero2 : (∑' s : Set.Iic t, U (s : ℝ≥0) ω * pathJump (fun r => C r ω) (s : ℝ≥0)) = 0 := by
      have hz : (fun s : Set.Iic t => U (s : ℝ≥0) ω * pathJump (fun r => C r ω) (s : ℝ≥0)) = fun _ => 0 := by
        funext s
        rw [hcj (s : ℝ≥0), hueq (s : ℝ≥0)]
        by_cases h0 : V (s : ℝ≥0) ω = 0
        · simp [h0]
        · simp [h0]
      rw [hz, tsum_zero]
    have hmain := hall.2.2.2.2 (fun s => U s ω) t (huint _ hcv hcc.isRightContinuous t)
    simp only [finiteVariationIntegral]
    rw [hmain, hzero1, hzero2, add_zero]
    rfl
  -- `U · Ŝ = Ŝ`
  have h1pred : IsLocallyBoundedPredictable 𝓕 P (fun _ : ℝ≥0 => fun _ : Ω => (1 : ℝ)) := by
    refine isLocallyBoundedPredictable_of_bound ⟨fun _ _ => 1,
      Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous (fun _ => stronglyMeasurable_const)
        (fun _ => IsLeftContinuous.const), .refl P _⟩ (K := 1) fun t ω => by norm_num
  let Wp : ℝ≥0 → Ω → ℝ := fun t ω ↦ if V t ω = 0 then 0 else 1
  have hWp_pred : IsPredictableProcess 𝓕 P Wp := by
    have h1 : IsPredictableProcess 𝓕 P fun t ω ↦ 1 + (-1) * U t ω :=
      isPredictableProcess_add h1pred.isPredictableProcess
        (isPredictableProcess_const_mul (-1) hU.isPredictableProcess)
    obtain ⟨W', hW', hWW'⟩ := h1
    refine ⟨W', hW', ?_⟩
    filter_upwards [hWW', hUV0] with ω h1ω h2ω t
    rw [← h1ω t]
    simp only [Wp]
    rw [h2ω t]
    split_ifs <;> norm_num
  have hWp : IsLocallyBoundedPredictable 𝓕 P Wp :=
    isLocallyBoundedPredictable_of_bound hWp_pred (K := 1) fun t ω => by
      simp only [Wp]; split_ifs <;> norm_num
  have hWp_zero : Indistinguishable P (finiteVariationIntegral Wp Ŝ) 0 := by
    filter_upwards [hŜfv, hŜcont, hAcad,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hWp] with ω hsv hsc hac hint
    intro t
    have hzero : pathIntegral (fun s => Wp s ω) (fun s => Ŝ s ω) t = 0 := by
      refine pathIntegral_eq_zero_of_countable_support hsv hsc ?_
      have hset : {s : ℝ≥0 | Wp s ω ≠ 0} = {s : ℝ≥0 | pathJump (fun r => A r ω) s ≠ 0} := by
        ext s
        simp [Wp, hVdef]
      rw [hset]
      exact Kallenberg.Internal.LevyProcesses.countable_setOf_pathJump_ne_zero hac
    exact hzero
  have h1Ŝ : Indistinguishable P (finiteVariationIntegral (fun _ : ℝ≥0 => fun _ : Ω => (1 : ℝ)) Ŝ) Ŝ := by
    filter_upwards [hŜfv, hŜcad, hŜ0] with ω hsv hsc h0 t
    simp only [finiteVariationIntegral]
    rw [pathIntegral_one_eq_sub hsv hsc.isRightContinuous t]
    simp [h0]
  have hUŜ : Indistinguishable P (finiteVariationIntegral U Ŝ) Ŝ := by
    have hlin := finiteVariationIntegral_linear_integrand hŜcad hŜfv h1pred hWp 1 (-1)
    have hUeq : Indistinguishable P (finiteVariationIntegral U Ŝ)
        (finiteVariationIntegral (fun t ω =>
          1 * (fun _ : ℝ≥0 => fun _ : Ω => (1 : ℝ)) t ω + (-1) * Wp t ω) Ŝ) := by
      filter_upwards [hUV0] with ω hueq t
      refine pathIntegral_congr (fun s => Ŝ s ω) (fun s _ _ => ?_)
      rw [hueq s]
      simp only [Wp]
      split_ifs <;> norm_num
    have htarget : Indistinguishable P
        (fun t ω => 1 * finiteVariationIntegral (fun _ : ℝ≥0 => fun _ : Ω => (1 : ℝ)) Ŝ t ω +
          (-1) * finiteVariationIntegral Wp Ŝ t ω) Ŝ := by
      filter_upwards [h1Ŝ, hWp_zero] with ω h1 h2 t
      rw [h1 t, h2 t]
      simp
    exact hUeq.trans (hlin.trans htarget)
  -- `U · (C - Ŝ)` is a local martingale, hence so is `Ŝ`
  have hDadapt : Adapted 𝓕 fun t ω ↦ C t ω - Ŝ t ω :=
    fun t => (hCadapt t).sub (adapted_of_isPredictableProcess h𝓕 hŜpred t)
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω - Ŝ t ω := by
    filter_upwards [hCcad, hŜcad] with ω h1 h2
    exact h1.fun_sub h2
  have hDfv : HasLocallyFiniteVariation P fun t ω ↦ C t ω - Ŝ t ω :=
    hasLocallyFiniteVariation_sub hCfv hŜfv
  have hD_liv : HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ C t ω - Ŝ t ω := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hDadapt hDcad hDfv hMsum hMcad hτ
      (C := Cn) ?_
    filter_upwards [hCcad, hCjump, hŜcont, ae_all_iff.2 hCn] with ω hcc hcj hsc hb n t ht htn
    have hsub : pathJump (fun s ↦ C s ω - Ŝ s ω) t = pathJump (fun s ↦ C s ω) t := by
      have h := pathJump_sub_of_isCadlag hcc hsc.isCadlag t
      rw [h, Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hsc.continuousAt, sub_zero]
    rw [hsub, hcj t, abs_mul]
    have h1 : |pathJump (fun s ↦ A s ω) t| ≤ Cn n := hb n t ht htn
    by_cases hnn : 0 ≤ Cn n
    · nlinarith [abs_nonneg (pathJump (fun s ↦ M s ω) t)]
    · exfalso
      linarith [abs_nonneg (pathJump (fun s ↦ A s ω) t)]
  have hUDint : IsPredictableIntegral 𝓕 P (fun t ω ↦ C t ω - Ŝ t ω) U
      (finiteVariationIntegral U (fun t ω ↦ C t ω - Ŝ t ω)) :=
    ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hU).2
      (fun t ω ↦ C t ω - Ŝ t ω) _ hDadapt hDcad hD_liv.hasLocallyFiniteVariation).2 (.refl P _)
  have hUD_lm : IsLocalMartingale 𝓕 P (finiteVariationIntegral U (fun t ω ↦ C t ω - Ŝ t ω)) :=
    isLocalMartingale_predictableIntegral h𝓕 hD_lm hUDint
  have hDlin := finiteVariationIntegral_linear_integrator hCcad hCfv hŜcad hŜfv hU 1 (-1)
  have hDfun : (fun t ω => 1 * C t ω + (-1) * Ŝ t ω) = fun t ω ↦ C t ω - Ŝ t ω := by
    funext t ω
    ring
  have hDlin' : Indistinguishable P (finiteVariationIntegral U (fun t ω ↦ C t ω - Ŝ t ω))
      (fun t ω => 1 * finiteVariationIntegral U C t ω + (-1) * finiteVariationIntegral U Ŝ t ω) := by
    rwa [hDfun] at hDlin
  have hneg : Indistinguishable P (finiteVariationIntegral U (fun t ω ↦ C t ω - Ŝ t ω))
      (fun t ω ↦ -Ŝ t ω) := by
    filter_upwards [hDlin', hUC, hUŜ] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]
    simp
  have hŜlm : IsLocalMartingale 𝓕 P Ŝ := by
    have h1 : IsLocalMartingale 𝓕 P fun t ω ↦ -Ŝ t ω :=
      IsLocalMartingale.congr_indistinguishable h𝓕 hUD_lm hneg
    have h2 := IsLocalMartingale.const_mul h1 (-1)
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h2 (.of_forall fun ω t => ?_)
    ring
  have hŜzero : Indistinguishable P Ŝ 0 := by
    have h := ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 hŜlm hŜcont hŜ0 hŜfv
    filter_upwards [h] with ω hω t
    exact hω t
  have hCeq : Indistinguishable P C (fun t ω ↦ C t ω - Ŝ t ω) := by
    filter_upwards [hŜzero] with ω hω t
    simp [hω t]
  exact hIeq.trans (hCeq.symm.trans hCtsum)

end LocalL2

/-! ### The core identity for a general semi-martingale -/

section Core

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A local `L²`-martingale `M - M_0`, for a strongly adapted process `M` with càdlàg paths, makes
`M` a semi-martingale. -/
private lemma isSemimartingale_of_localL2_sub_initial (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hMl2 : IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω) (hMstrong : StronglyAdapted 𝓕 M)
    (hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) : IsSemimartingale 𝓕 P M := by
  have hMsub_lm : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - M 0 ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hMl2 hMl2).1.1
  have hMsub_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω - M 0 ω := by
    filter_upwards [hMcad] with ω h
    exact (h.fun_sub IsCadlag.const).isRightContinuous
  have hM0lm : IsLocalMartingale 𝓕 P fun _ : ℝ≥0 ↦ M 0 :=
    (Kallenberg.Internal.Compensator.isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2 (M 0) (hMstrong 0).measurable
  have hMsum : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω := by
    have h1 := IsLocalMartingale.add h𝓕 hMsub_lm hM0lm hMsub_rc
      (.of_forall fun ω => IsRightContinuous.const (c := M 0 ω))
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h1 (.of_forall fun ω t ↦ ?_)
    ring
  exact (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hMsum hMcad

/-- Step for [kallenberg2021], Lemma 20.10: for a predictable process `A` of locally finite
variation with almost surely càdlàg paths, the predictable integral of a semi-martingale `X` with
integrand `ΔA` is the sum of the products of the jumps. -/
private lemma isPredictableIntegral_pathJump_iff_indistinguishable_tsum (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) (hA : IsPredictableProcess 𝓕 P A)
    (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hAfv : HasLocallyFiniteVariation P A)
    (J : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P X (fun t ω ↦ pathJump (fun s ↦ A s ω) t) J ↔
      Indistinguishable P J (tsumCovariation A X) := by
  set V : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathJump (fun s ↦ A s ω) t with hVdef
  have hV : IsLocallyBoundedPredictable 𝓕 P V := isLocallyBoundedPredictable_pathJump h𝓕 hA hAcad
  have hAsem : IsSemimartingale 𝓕 P A := isSemimartingale_of_isPredictableProcess h𝓕 hA hAcad hAfv
  obtain ⟨M, B, hdec, hMl2⟩ := exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX
  have hMstrong : StronglyAdapted 𝓕 M := by
    have h_sa : StronglyAdapted 𝓕 (fun t ω ↦ X t ω - B t ω) :=
      fun t => (hdec.adapted t).stronglyMeasurable.sub (hdec.adapted_variation t).stronglyMeasurable
    refine stronglyAdapted_of_indistinguishable h𝓕 h_sa ?_
    filter_upwards [hdec.indistinguishable] with ω hω t
    have := hω t
    linarith
  have hMsem : IsSemimartingale 𝓕 P M :=
    isSemimartingale_of_localL2_sub_initial h𝓕 hMl2 hMstrong hdec.isCadlag_martingale
  obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 hMl2
    (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hMl2 hV)
  have hI_tsum : Indistinguishable P I (tsumCovariation A M) :=
    l2MartingaleIntegral_pathJump_eq_tsum h𝓕 hA hAcad hAfv hMl2 hMstrong hdec.isCadlag_martingale hI
  have hB_tsum : Indistinguishable P (finiteVariationIntegral V B) (tsumCovariation A B) :=
    finiteVariationIntegral_pathJump_eq_tsum hAcad hdec.isCadlag_variation hdec.hasLocallyFiniteVariation hV
  have hBsem : IsSemimartingale 𝓕 P B :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 B hdec.adapted_variation hdec.isCadlag_variation
      hdec.hasLocallyFiniteVariation
  have hXMB : Indistinguishable P X (fun t ω ↦ M t ω + B t ω) := hdec.indistinguishable
  have htsum_split : Indistinguishable P (tsumCovariation A X)
      (fun t ω ↦ tsumCovariation A M t ω + tsumCovariation A B t ω) := by
    obtain ⟨⟨C_AM, hC_AM⟩, _, _⟩ := exists_isOptionalCovariation_and_unique h𝓕 hAsem hMsem
    obtain ⟨⟨C_AB, hC_AB⟩, _, _⟩ := exists_isOptionalCovariation_and_unique h𝓕 hAsem hBsem
    have h1 := indistinguishable_of_isOptionalCovariation_tsum h𝓕 hAfv hC_AM
    have h2 := indistinguishable_of_isOptionalCovariation_tsum h𝓕 hAfv hC_AB
    have hlin : IsOptionalCovariation 𝓕 P (fun t ω ↦ M t ω + B t ω) A
        (fun t ω ↦ C_AM t ω + C_AB t ω) := by
      have h := isOptionalCovariation_linear h𝓕 (isOptionalCovariation_comm.1 hC_AM)
        (isOptionalCovariation_comm.1 hC_AB) 1 1
      refine IsOptionalCovariation.congr h𝓕 h (.of_forall fun ω t => by ring)
        (.of_forall fun ω t => by ring) (.of_forall fun ω t => by ring)
    have hlin2 : IsOptionalCovariation 𝓕 P A (fun t ω ↦ M t ω + B t ω)
        (fun t ω ↦ C_AM t ω + C_AB t ω) := isOptionalCovariation_comm.1 hlin
    have hC_AX : IsOptionalCovariation 𝓕 P A X (fun t ω ↦ C_AM t ω + C_AB t ω) :=
      IsOptionalCovariation.congr h𝓕 hlin2 (.refl P A) hXMB.symm (.refl P _)
    have h3 := indistinguishable_of_isOptionalCovariation_tsum h𝓕 hAfv hC_AX
    refine h3.symm.trans ?_
    filter_upwards [h1, h2] with ω h1ω h2ω t
    rw [h1ω t, h2ω t]
  have hiffJ := isPredictableIntegral_iff h𝓕 hdec hV hI J
  have hstep : Indistinguishable P (fun t ω ↦ I t ω + finiteVariationIntegral V B t ω)
      (fun t ω ↦ tsumCovariation A M t ω + tsumCovariation A B t ω) := by
    filter_upwards [hI_tsum, hB_tsum] with ω h1 h2 t
    rw [h1 t, h2 t]
  constructor
  · intro hJ
    exact (hiffJ.1 hJ).trans (hstep.trans htsum_split.symm)
  · intro hJ
    exact hiffJ.2 ((hJ.trans htsum_split).trans hstep.symm)

/-- [kallenberg2021], proof of Lemma 20.10: for `A` predictable, of locally finite variation, with
regular paths, `ΔA · X = [A, X]`: almost surely, for all `t`, `∫_0^t ΔA dX = ∑_{s ≤ t} ΔA_s ΔX_s`.
-/
theorem isPredictableIntegral_pathJump (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hfv : HasLocallyFiniteVariation P A)
    (J : ℝ≥0 → Ω → ℝ) :
    (IsPredictableIntegral 𝓕 P X (fun t ω ↦ pathJump (fun s ↦ A s ω) t) J ↔ IsOptionalCovariation 𝓕 P A X J) ∧
      (IsPredictableIntegral 𝓕 P X (fun t ω ↦ pathJump (fun s ↦ A s ω) t) J ↔ Indistinguishable P J fun t ω ↦
        ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  have htsum := isPredictableIntegral_pathJump_iff_indistinguishable_tsum h𝓕 hX hA hcad hfv J
  have hAsem : IsSemimartingale 𝓕 P A := isSemimartingale_of_isPredictableProcess h𝓕 hA hcad hfv
  have hcov := isOptionalCovariation_iff_indistinguishable_tsum h𝓕 hX hAsem hfv J
  exact ⟨htsum.trans hcov.symm, htsum⟩

end Core

/-! ### Integration by parts with a predictable process of finite variation -/

section IntegrationByParts

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 20.10, for any initial value: let `X` be a semi-martingale, and `A` a
predictable process of locally finite variation with regular paths. Then `A` is locally bounded, and
`A X = A_0 X_0 + A · X + X_- · A`, where the last term is a Stieltjes integral. The integrand of the
first integral is `A`, not `A_-`. -/
theorem indistinguishable_mul_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hfv : HasLocallyFiniteVariation P A) :
    IsLocallyBoundedPredictable 𝓕 P A ∧ ∀ I : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X A I →
      Indistinguishable P (fun t ω ↦ A t ω * X t ω) fun t ω ↦
        A 0 ω * X 0 ω + I t ω + finiteVariationIntegral (leftLimProcess X) A t ω := by
  have hAad : Adapted 𝓕 A := adapted_of_isPredictableProcess h𝓕 hA
  have hA_lbp : IsLocallyBoundedPredictable 𝓕 P A :=
    isLocallyBoundedPredictable_of_isPredictableProcess h𝓕 hA hcad
  have hlimA : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess A) :=
    isLocallyBoundedPredictable_leftLimProcess h𝓕 hAad hcad
  have hK : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess X) :=
    isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale h𝓕 hX
  set V : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathJump (fun s ↦ A s ω) t with hVdef
  have hV : IsLocallyBoundedPredictable 𝓕 P V := isLocallyBoundedPredictable_pathJump h𝓕 hA hcad
  refine ⟨hA_lbp, fun I hI => ?_⟩
  obtain ⟨I₁, hI₁⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hlimA).1
  obtain ⟨J, hJ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hV).1
  -- `A = A_- + ΔA` and linearity give the integral of `A` as the sum
  have hlin := (isPredictableIntegral_linear h𝓕 hI₁ hJ hJ 1 1).1
  have hIsum : IsPredictableIntegral 𝓕 P X A (fun t ω ↦ I₁ t ω + J t ω) := by
    refine IsPredictableIntegral.congr h𝓕 hlin (.refl P X) hA ?_ (.of_forall fun ω t => by ring)
    filter_upwards [hcad] with ω hω t ht
    have h := (tendsto_leftLimProcess_and_eq_add_pathJump hω).2.2 t
    rw [hVdef]
    simp only [one_mul]
    exact h.symm
  have hIu : Indistinguishable P I (fun t ω ↦ I₁ t ω + J t ω) :=
    (exists_isPredictableIntegral_and_unique h𝓕 hX hA_lbp).2.1 I _ hI hIsum
  -- `J = [A, X]`
  have hJcov : IsOptionalCovariation 𝓕 P A X J :=
    ((isPredictableIntegral_pathJump h𝓕 hX hA hcad hfv J).1).1 hJ
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hJeq⟩ := hJcov
  have hJ₁u : Indistinguishable P J₁ I₁ :=
    (exists_isPredictableIntegral_and_unique h𝓕 hX hlimA).2.1 J₁ I₁ hJ₁ hI₁
  have hJ₂u : Indistinguishable P J₂ (finiteVariationIntegral (leftLimProcess X) A) :=
    ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hK).2 A _ hAad hcad hfv).1 hJ₂
  filter_upwards [hIu, hJeq, hJ₁u, hJ₂u] with ω hIuω hJeqω hJ₁ω hJ₂ω t
  have h1 := hJeqω t
  have h2 := hIuω t
  have h3 := hJ₁ω t
  have h4 := hJ₂ω t
  linarith

/-- [kallenberg2021], Lemma 20.10: if `X_0 = 0`, then `A X = A · X + X_- · A`. -/
theorem indistinguishable_mul_of_isPredictableProcess_of_zero (h𝓕 : 𝓕.IsCompleteFor P) {X A I : ℝ≥0 → Ω → ℝ}
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hfv : HasLocallyFiniteVariation P A) (hI : IsPredictableIntegral 𝓕 P X A I) :
    Indistinguishable P (fun t ω ↦ A t ω * X t ω) fun t ω ↦ I t ω + finiteVariationIntegral (leftLimProcess X) A t ω := by
  have hX : IsSemimartingale 𝓕 P X := by
    obtain ⟨-, M, B, I', hdec, -, -⟩ := hI
    exact ⟨M, B, hdec⟩
  have h := (indistinguishable_mul_of_isPredictableProcess h𝓕 hX hA hcad hfv).2 I hI
  filter_upwards [h, hX₀] with ω hω h0 t
  rw [hω t, h0]
  ring

end IntegrationByParts

end Kallenberg.Internal.Semimartingales
