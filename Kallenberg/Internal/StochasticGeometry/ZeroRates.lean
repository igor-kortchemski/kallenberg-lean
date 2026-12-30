/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: Constant processes and a change at one time

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ZeroRatesHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [𝓕.IsRightContinuous] in
private lemma isStronglyProgressive_det {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    IsStronglyProgressive 𝓕 fun t (_ : Ω) ↦ g t := by
  intro t
  exact (hg.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable

private theorem isManifoldSemimartingale_const {ξ : Ω → S}
    (hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω ↦ f (ξ ω)) :
    IsManifoldSemimartingale I 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω) := by
  have _ : 𝓕.IsRightContinuous := inferInstance
  have _ : IsManifold I ∞ S := inferInstance
  refine ⟨.of_forall fun _ ↦ continuous_const, fun f ↦ ?_⟩
  refine ⟨fun _ ω ↦ f (ξ ω), fun _ _ ↦ (0 : ℝ), ?_⟩
  refine
    { adapted := fun t ↦ Measurable.mono (hξ f) (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ f (ξ ω)) (hξ f)).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }

private theorem isManifoldCovariation_zero_of_const_ae (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hconst : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X 0 ω)
    (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsManifoldCovariation I 𝓕 P X b (fun _ _ ↦ (0 : ℝ)) := by
  have _ : IsManifold I ∞ S := inferInstance
  refine ⟨hX, adapted_const 𝓕 (0 : ℝ), .of_forall fun _ ↦ continuous_const, .of_forall fun _ ↦ rfl,
    hasLocallyFiniteVariation_zero, ?_⟩
  intro N k a f g C _ hC
  have hC0 : ∀ i, Indistinguishable P (C i) (fun _ _ ↦ (0 : ℝ)) := by
    intro i
    have hsemf : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ f i (X t ω)) :=
      hX.isContinuousSemimartingale (f i)
    have hsemg : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ g i (X t ω)) :=
      hX.isContinuousSemimartingale (g i)
    have hsemg' : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ g i (X t ω)) := hsemg
    obtain ⟨_, _, hdecg⟩ := hsemg
    have hgmeas : Measurable[𝓕 0] (fun ω ↦ g i (X 0 ω)) := hdecg.adapted 0
    have hdecconst : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ g i (X t ω))
        (fun _ ω ↦ g i (X 0 ω)) (fun _ _ ↦ (0 : ℝ)) :=
      { adapted := hdecg.adapted
        isContinuousLocalMartingale :=
          (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ g i (X 0 ω)) hgmeas).1
        adapted_variation := adapted_const 𝓕 (0 : ℝ)
        continuous_variation := .of_forall fun _ ↦ continuous_const
        zero_variation := .of_forall fun _ ↦ rfl
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
        indistinguishable := by
          filter_upwards [hconst] with ω hω t
          rw [hω t]
          simp }
    have hzero : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω))
        (fun t ω ↦ g i (X t ω)) (fun _ _ ↦ (0 : ℝ)) :=
      isSemimartingaleCovariation_of_finiteVariation h𝓕 hsemf hdecconst
        (.of_forall fun _ _ ↦ rfl)
    exact (exists_isSemimartingaleCovariation_and_unique h𝓕 hsemf hsemg').2 (C i)
      (fun _ _ ↦ (0 : ℝ)) (hC i) hzero
  have hfinite : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω = 0 := by
    intro i
    filter_upwards [(pathMeasure_congr_of_indistinguishable (hC0 i)).2.2
      (fun s ω ↦ a i (X s ω))] with ω hω t
    rw [hω t, finiteVariationIntegral_zero_right]
  have hall : ∀ᵐ ω ∂P, ∀ i, ∀ t : ℝ≥0,
      finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω = 0 := ae_all_iff.2 hfinite
  filter_upwards [hall] with ω hω t
  rw [finiteVariationIntegral_zero_right]
  exact (Finset.sum_eq_zero fun i _ ↦ hω i t).symm

private theorem isLocalDrift_const_zero (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    {ξ : Ω → S} (hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω ↦ f (ξ ω)) :
    IsLocalDrift D 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω)
      (fun (_ : ℝ≥0) (ω : Ω) ↦ (0 : TangentSpace I (ξ ω))) := by
  have hX : IsManifoldSemimartingale I 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω) :=
    isManifoldSemimartingale_const hξ
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro f
    have hzero : (fun (t : ℝ≥0) (ω : Ω) ↦ mvfderiv I f (ξ ω) (0 : TangentSpace I (ξ ω))) =
        fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by
      funext t ω
      exact map_zero _
    rw [hzero]
    exact isStronglyProgressive_const 𝓕 (0 : ℝ)
  · intro f
    filter_upwards with ω t
    simp
  · intro f
    refine ⟨fun _ _ ↦ (0 : ℝ), ?_, ?_⟩
    · exact isManifoldCovariation_zero_of_const_ae h𝓕 hX (.of_forall fun _ _ ↦ rfl)
        (fun x ↦ D.hessian f x)
    · have hlm : IsContinuousLocalMartingale 𝓕 P (fun _ (_ : Ω) ↦ f (ξ _)) :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ f (ξ ω)) (hξ f)).1
      simpa using hlm

private theorem isLocalDiffusionRate_const_zero (h𝓕 : 𝓕.IsCompleteFor P) {ξ : Ω → S}
    (hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω ↦ f (ξ ω)) :
    IsLocalDiffusionRate I 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω)
      (fun (_ : ℝ≥0) (ω : Ω) ↦
        (0 : (TangentSpace I (ξ ω) →L[ℝ] TangentSpace I (ξ ω) →L[ℝ] ℝ) →L[ℝ] ℝ)) := by
  have hX : IsManifoldSemimartingale I 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω) :=
    isManifoldSemimartingale_const hξ
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · intro t ω b b' _
    simp
  · intro b
    have hzero : (fun (t : ℝ≥0) (ω : Ω) ↦
        (0 : (TangentSpace I (ξ ω) →L[ℝ] TangentSpace I (ξ ω) →L[ℝ] ℝ) →L[ℝ] ℝ) (b (ξ ω))) =
        fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by
      funext t ω
      simp
    rw [hzero]
    exact isStronglyProgressive_const 𝓕 (0 : ℝ)
  · intro b
    filter_upwards with ω t
    simp
  · intro b
    have hV : (fun t (ω : Ω) ↦ ∫ s in Set.Ioc 0 t,
        (0 : (TangentSpace I (ξ ω) →L[ℝ] TangentSpace I (ξ ω) →L[ℝ] ℝ) →L[ℝ] ℝ) (b (ξ ω))
          ∂lebesgueNNReal) = fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simp
    rw [hV]
    exact isManifoldCovariation_zero_of_const_ae h𝓕 hX (.of_forall fun _ _ ↦ rfl)
      (fun x ↦ b x)

private lemma lebesgueNNReal_ae_ne_one : ∀ᵐ s ∂lebesgueNNReal, s ≠ (1 : ℝ≥0) := by
  rw [MeasureTheory.ae_iff]
  simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton (1 : ℝ≥0)

private theorem isLocalDrift_flat_zero_of_det (h𝓕 : 𝓕.IsCompleteFor P) (a : ℝ≥0 → ℝ) (ha : Measurable a)
    (hint : ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (t : ℝ≥0),
      ∫ s in Set.Ioc 0 t, fderiv ℝ f (0 : ℝ) (a s) ∂lebesgueNNReal = 0)
    (hint2 : ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (t : ℝ≥0),
      ∫⁻ s in Set.Ioc 0 t, ‖fderiv ℝ f (0 : ℝ) (a s)‖ₑ ∂lebesgueNNReal < ⊤) :
    IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
      fun t (_ : Ω) ↦ a t := by
  have hX : IsManifoldSemimartingale 𝓘(ℝ, ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    isManifoldSemimartingale_const (ξ := fun _ : Ω ↦ (0 : ℝ)) (fun _ ↦ measurable_const)
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro f
    have hpoint : ∀ s : ℝ≥0, mvfderiv 𝓘(ℝ, ℝ) f (0 : ℝ) (a s) = fderiv ℝ f (0 : ℝ) (a s) :=
      fun s ↦ by rw [mvfderiv_eq_fderiv]; rfl
    have hproc : (fun t (_ : Ω) ↦ mvfderiv 𝓘(ℝ, ℝ) f (0 : ℝ) (a t)) =
        fun t (_ : Ω) ↦ fderiv ℝ f (0 : ℝ) (a t) := by
      funext t ω
      exact hpoint t
    rw [hproc]
    have hg : Measurable fun s : ℝ≥0 ↦ fderiv ℝ f (0 : ℝ) (a s) :=
      (fderiv ℝ f (0 : ℝ)).continuous.measurable.comp ha
    exact isStronglyProgressive_det hg
  · intro f
    filter_upwards with ω t
    have hpoint : ∀ s : ℝ≥0, mvfderiv 𝓘(ℝ, ℝ) f (0 : ℝ) (a s) = fderiv ℝ f (0 : ℝ) (a s) :=
      fun s ↦ by rw [mvfderiv_eq_fderiv]; rfl
    simp only [hpoint]
    exact hint2 f t
  · intro f
    refine ⟨fun _ _ ↦ (0 : ℝ), ?_, ?_⟩
    · exact isManifoldCovariation_zero_of_const_ae h𝓕 hX (.of_forall fun _ _ ↦ rfl)
        (fun x ↦ (flatConnection ℝ).hessian f x)
    · have hlm : IsContinuousLocalMartingale 𝓕 P (fun t (_ : Ω) ↦ f (0 : ℝ)) :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ f (0 : ℝ)) measurable_const).1
      refine IsContinuousLocalMartingale.congr h𝓕 hlm ?_
      filter_upwards with ω t
      have hpoint : ∀ s : ℝ≥0, mvfderiv 𝓘(ℝ, ℝ) f (0 : ℝ) (a s) = fderiv ℝ f (0 : ℝ) (a s) :=
        fun s ↦ by rw [mvfderiv_eq_fderiv]; rfl
      simp only [hpoint]
      rw [hint f t]
      simp

private theorem isLocalDrift_zero_of_const_ae (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hconst : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X 0 ω) :
    IsLocalDrift D 𝓕 P X (fun (_ : ℝ≥0) (ω : Ω) ↦ (0 : TangentSpace I (X _ ω))) := by
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro f
    have hzero : (fun (t : ℝ≥0) (ω : Ω) ↦ mvfderiv I f (X t ω) (0 : TangentSpace I (X t ω))) =
        fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by
      funext t ω
      exact map_zero _
    rw [hzero]
    exact isStronglyProgressive_const 𝓕 (0 : ℝ)
  · intro f
    filter_upwards with ω t
    simp
  · intro f
    refine ⟨fun _ _ ↦ (0 : ℝ), ?_, ?_⟩
    · exact isManifoldCovariation_zero_of_const_ae h𝓕 hX hconst (fun x ↦ D.hessian f x)
    · obtain ⟨M, B, hdec⟩ := hX.isContinuousSemimartingale f
      have hfmeas : Measurable[𝓕 0] (fun ω ↦ f (X 0 ω)) := hdec.adapted 0
      have hconstlm : IsContinuousLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ f (X 0 ω)) :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ f (X 0 ω)) hfmeas).1
      have hind : Indistinguishable P (fun (_ : ℝ≥0) (ω : Ω) ↦ f (X 0 ω))
          (fun t ω ↦ f (X t ω)) := by
        filter_upwards [hconst] with ω hω t
        rw [hω t]
      have hlm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (X t ω)) :=
        IsContinuousLocalMartingale.congr h𝓕 hconstlm hind
      simpa using hlm

end ZeroRatesHelpers

section ChecksRates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsLocalDrift`: the rate is not determined at each time. The process `0` in `ℝ` has the
rate `0`, and also the rate that is `1` at time `1` and `0` otherwise. -/
theorem isLocalDrift_zero_and_indicator (h𝓕 : 𝓕.IsCompleteFor P) :
    IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) ∧
      IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) fun t _ ↦ if t = 1 then (1 : ℝ) else 0 := by
  have hzero : IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
    refine isLocalDrift_flat_zero_of_det (P := P) (𝓕 := 𝓕) h𝓕 (fun _ : ℝ≥0 ↦ (0 : ℝ)) measurable_const ?_ ?_
    · intro f t
      simp
    · intro f t
      simp
  have hindicator : IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
      fun t _ ↦ if t = 1 then (1 : ℝ) else 0 := by
    refine isLocalDrift_flat_zero_of_det (P := P) (𝓕 := 𝓕) h𝓕
      (fun t : ℝ≥0 ↦ if t = 1 then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_singleton (1 : ℝ≥0)) measurable_const measurable_const) ?_ ?_
    · intro f t
      have hcongr : Set.EqOn (fun s : ℝ≥0 ↦ fderiv ℝ f (0 : ℝ) (if s = 1 then (1 : ℝ) else 0))
          (fun s ↦ if s = 1 then fderiv ℝ f (0 : ℝ) (1 : ℝ) else 0) (Set.Ioc 0 t) := by
        intro s _
        by_cases hs : s = 1 <;> simp [hs]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [lebesgueNNReal_ae_ne_one] with s hs _
      exact ite_eq_right hs
    · intro f t
      have hcongr : Set.EqOn (fun s : ℝ≥0 ↦ ‖fderiv ℝ f (0 : ℝ) (if s = 1 then (1 : ℝ) else 0)‖ₑ)
          (fun s ↦ if s = 1 then ‖fderiv ℝ f (0 : ℝ) (1 : ℝ)‖ₑ else 0) (Set.Ioc 0 t) := by
        intro s _
        by_cases hs : s = 1 <;> simp [hs]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
      have hmeas : Measurable fun s : ℝ≥0 ↦
          if s = 1 then ‖fderiv ℝ f (0 : ℝ) (1 : ℝ)‖ₑ else 0 :=
        Measurable.ite (measurableSet_singleton (1 : ℝ≥0)) measurable_const measurable_const
      have hlint : ∫⁻ s in Set.Ioc 0 t,
          (if s = 1 then ‖fderiv ℝ f (0 : ℝ) (1 : ℝ)‖ₑ else 0) ∂lebesgueNNReal = 0 := by
        rw [setLIntegral_eq_zero_iff measurableSet_Ioc hmeas]
        filter_upwards [lebesgueNNReal_ae_ne_one] with s hs _
        exact ite_eq_right hs
      rw [hlint]
      exact ENNReal.zero_lt_top
  exact ⟨hzero, hindicator⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Check of `IsLocalDrift` and `IsLocalDiffusionRate`: a process that is constant in time has the
rates `0`. -/
theorem isLocalDrift_and_isLocalDiffusionRate_const (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {ξ : Ω → S}
    (hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω ↦ f (ξ ω)) :
    IsLocalDrift D 𝓕 P (fun _ ω ↦ ξ ω) (fun _ _ ↦ 0) ∧ IsLocalDiffusionRate I 𝓕 P (fun _ ω ↦ ξ ω) fun _ _ ↦ 0 := by
  exact ⟨isLocalDrift_const_zero h𝓕 D hξ, isLocalDiffusionRate_const_zero h𝓕 hξ⟩

/-- Check of `IsLocalDrift` in dimension `0`: all families of tangent vectors are the drift, since
all of them are `0`. -/
theorem isLocalDrift_of_subsingleton [Subsingleton E] (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)) : IsLocalDrift D 𝓕 P X A := by
  have hHsub : Subsingleton H := by
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ I.source := by rw [I.source_eq]; trivial
    have hy : y ∈ I.source := by rw [I.source_eq]; trivial
    calc x = I.symm (I x) := (I.toPartialEquiv.left_inv hx).symm
      _ = I.symm (I y) := congrArg I.symm (Subsingleton.elim (I x) (I y))
      _ = y := I.toPartialEquiv.left_inv hy
  have hchart_source : ∀ x : S, (chartAt H x).source = {x} := by
    intro x
    ext y
    constructor
    · intro hy
      have h1 : (chartAt H x) y = (chartAt H x) x := Subsingleton.elim _ _
      have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
      calc y = (chartAt H x).symm ((chartAt H x) y) := ((chartAt H x).left_inv hy).symm
        _ = (chartAt H x).symm ((chartAt H x) x) := by rw [h1]
        _ = x := (chartAt H x).left_inv hxsrc
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact mem_chart_source H x
  have hOpenSingleton : ∀ x : S, IsOpen ({x} : Set S) := by
    intro x
    rw [← hchart_source x]
    exact (chartAt H x).open_source
  have hpath_const : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω) → ∀ t : ℝ≥0, X t ω = X 0 ω := by
    intro ω hc t
    let γ : ℝ≥0 → S := fun s ↦ X s ω
    have hlc : IsLocallyConstant γ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      have hopen : IsOpen ({γ s} : Set S) := hOpenSingleton (γ s)
      have hpre : γ ⁻¹' {γ s} ∈ 𝓝 s :=
        hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds (Set.mem_singleton (γ s)))
      filter_upwards [hpre] with r hr
      simpa using hr
    exact hlc.apply_eq_of_isPreconnected (s := Set.Icc 0 t) isPreconnected_Icc
      ⟨(zero_le : (0 : ℝ≥0) ≤ t), le_rfl⟩ ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ t)⟩
  have hconst : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X 0 ω := by
    filter_upwards [hX.continuous] with ω hc
    exact hpath_const ω hc
  have hA0 : A = fun t ω ↦ (0 : TangentSpace I (X t ω)) := by
    funext t ω
    exact Subsingleton.elim (α := E) (show E from A t ω) (show E from (0 : TangentSpace I (X t ω)))
  rw [hA0]
  exact isLocalDrift_zero_of_const_ae h𝓕 D hX hconst

end General

end ChecksRates

end Kallenberg.Internal.StochasticGeometry
