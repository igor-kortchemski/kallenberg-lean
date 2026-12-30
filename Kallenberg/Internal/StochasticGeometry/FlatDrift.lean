/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.ChartDrift
public import Kallenberg.Internal.StochasticGeometry.FlatCheck
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `coord`, `flatConnection_hessian_coord`, `isManifoldCovariation_indistinguishable_zero`, `mvfderiv_coord`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Cartesian drift decomposition

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The differential of a function on `ℝ^d` in the canonical basis: `df(v) = ∑_i ∂_i f · v^i`. -/
theorem FlatDrift.mvfderiv_eq_sum_partialDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    mvfderiv 𝓘(ℝ, Fin d → ℝ) f x v = ∑ i, partialDeriv i f x * v i := by
  have h1 : mvfderiv 𝓘(ℝ, Fin d → ℝ) f x v = fderiv ℝ f x v := by
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [h1]
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

namespace FlatDrift

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a continuous path `x` and locally integrable densities `a^i`,
`∑_i ∫ ∂_i f(x) d(∫ a^i ds) = ∫ df_x(a) ds`. -/
private lemma sum_pathIntegral_eq {d : ℕ} (f : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯) {x a : ℝ≥0 → Fin d → ℝ}
    (hx : Continuous x) (ha : ∀ i t, IntegrableOn (fun s ↦ a s i) (Set.Ioc 0 t) lebesgueNNReal) (t : ℝ≥0) :
    ∑ i, pathIntegral (fun s ↦ partialDeriv i f (x s)) (fun t ↦ ∫ s in Set.Ioc 0 t, a s i ∂lebesgueNNReal) t =
      ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, Fin d → ℝ) f (x s) (a s) ∂lebesgueNNReal := by
  have hi : ∀ i, IntegrableOn (fun s ↦ partialDeriv i f (x s) * a s i) (Set.Ioc 0 t) lebesgueNNReal := fun i ↦
    (ha i t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      ((Kallenberg.Internal.StochasticCalculus.continuous_partialDeriv i (f.contMDiff.contDiff.of_le (by simp))).comp hx).continuousOn
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  calc _ = ∑ i, ∫ s in Set.Ioc 0 t, partialDeriv i f (x s) * a s i ∂lebesgueNNReal :=
        Finset.sum_congr rfl fun i _ ↦ Kallenberg.Internal.BrownianCalculus.pathIntegral_density (ha i) (hi i)
    _ = ∫ s in Set.Ioc 0 t, ∑ i, partialDeriv i f (x s) * a s i ∂lebesgueNNReal :=
        (integral_finsetSum _ fun i _ ↦ hi i).symm
    _ = _ := integral_congr_ae (.of_forall fun s ↦ (mvfderiv_eq_sum_partialDeriv f (x s) (a s)).symm)

/-- If `X - ∫ a ds` is a continuous local martingale, this is the canonical decomposition of `X`. -/
private lemma decomposition_of_drift {x a : ℝ≥0 → Ω → ℝ} (hx : Adapted 𝓕 x) (ha : IsStronglyProgressive 𝓕 a)
    (hi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤)
    (hm : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ x t ω - ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal) :
    IsContinuousSemimartingaleDecomposition 𝓕 P x (fun t ω ↦ x t ω - ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal where
  adapted := hx
  isContinuousLocalMartingale := hm
  adapted_variation t :=
    (Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive ha t).measurable
  continuous_variation := by
    filter_upwards [hi] with ω hω
    exact Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc fun t ↦
      Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive ha ω) (hω t)
  zero_variation := .of_forall fun ω ↦ by simp
  hasLocallyFiniteVariation := by
    filter_upwards [hi] with ω hω
    exact Kallenberg.Internal.StochasticEquations.locallyBoundedVariationOn_integral_Ioc fun t ↦
      Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive ha ω) (hω t)
  indistinguishable := .of_forall fun ω t ↦ (sub_add_cancel _ _).symm

/-- The covariation process of the flat Hessian of `f`, in terms of the brackets of the coordinates.
-/
private lemma isManifoldCovariation_flatHessian [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X) {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (f : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯) :
    IsManifoldCovariation 𝓘(ℝ, Fin d → ℝ) 𝓕 P X (fun x ↦ (flatConnection (Fin d → ℝ)).hessian f x) fun t ω ↦
      ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  have hVeq : (fun t ω ↦ ∑ i, ∑ j,
      finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) =
      fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ (flatConnection (Fin d → ℝ)).hessian f (X s ω)
          ((LocalCoordinates.cartesian d).coordVector i (X s ω))
          ((LocalCoordinates.cartesian d).coordVector j (X s ω))) (C i j) t ω := by
    funext t ω
    simp only [finiteVariationIntegral]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine pathIntegral_congr _ fun s _ _ ↦ ?_
    rw [(Kallenberg.Internal.StochasticGeometry.cartesian_coordVector_and_coordDeriv i (X s ω)).2.1,
      (Kallenberg.Internal.StochasticGeometry.cartesian_coordVector_and_coordDeriv j (X s ω)).2.1]
    exact (Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_single f (X s ω) i j).1.symm
  rw [hVeq]
  exact ChartBracket.isManifoldCovariation h𝓕 (LocalCoordinates.cartesian d) hX
    (ae_of_all P fun ω t ↦ Set.mem_univ (X t ω)) hC fun i j ↦
      FrameComponents.two_component (LocalCoordinates.cartesian d) ((flatConnection (Fin d → ℝ)).hessian f) i j

end FlatDrift

section FlatDriftTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsLocalDrift` in the flat case: in `ℝ^d`, `A` is the drift rate of `X` iff `A` is
progressive, almost surely integrable on bounded time intervals, and `X - ∫ A_s ds` is a local
martingale. The paths of `X` are supposed continuous for every `ω`, so that `X` is progressive. -/
theorem isLocalDrift_flatConnection_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X A : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsVectorContinuousSemimartingale 𝓕 P X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsLocalDrift (flatConnection (Fin d → ℝ)) 𝓕 P X A ↔ ∀ i, IsStronglyProgressive 𝓕 (fun t ω ↦ A t ω i) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖A s ω i‖ₑ ∂lebesgueNNReal < ⊤) ∧
        IsContinuousLocalMartingale 𝓕 P fun t ω ↦ X t ω i - ∫ s in Set.Ioc 0 t, A s ω i ∂lebesgueNNReal := by
  constructor
  · intro h i
    have hA : ∀ t ω, mvfderiv 𝓘(ℝ, Fin d → ℝ) (EuclideanCoordinates.coord i) (X t ω) (A t ω) = A t ω i :=
      fun t ω ↦ EuclideanCoordinates.mvfderiv_coord i (X t ω) (A t ω)
    have h1 := h.isStronglyProgressive (EuclideanCoordinates.coord i)
    have h2 := h.lintegral_lt_top (EuclideanCoordinates.coord i)
    obtain ⟨V, hV, hVm⟩ := h.exists_covariation (EuclideanCoordinates.coord i)
    simp only [hA] at h1 h2 hVm
    refine ⟨h1, h2, IsContinuousLocalMartingale.congr h𝓕 hVm ?_⟩
    filter_upwards [EuclideanCoordinates.isManifoldCovariation_indistinguishable_zero h𝓕 hV
      (EuclideanCoordinates.flatConnection_hessian_coord i)] with ω hω t
    rw [hω t]
    change X t ω i - (0 : ℝ) / 2 - _ = X t ω i - _
    rw [zero_div, sub_zero]
  · intro h
    have hXm : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X :=
      (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).2 hX
    have hXa : ∀ i, Adapted 𝓕 fun t ω ↦ X t ω i := fun i ↦ by
      obtain ⟨M, B, hd⟩ := hX i
      exact hd.adapted
    have hXv : StronglyAdapted 𝓕 X := fun t ↦ by
      let _ : MeasurableSpace Ω := 𝓕 t
      exact (measurable_pi_iff.2 fun i ↦ hXa i t).stronglyMeasurable
    have hXp : IsStronglyProgressive 𝓕 X := hXv.isStronglyProgressive_of_continuous hc
    have hint : ∀ᵐ ω ∂P, ∀ i t, IntegrableOn (fun s ↦ A s ω i) (Set.Ioc 0 t) lebesgueNNReal := by
      filter_upwards [ae_all_iff.2 fun i ↦ (h i).2.1] with ω hω i t
      exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (h i).1 ω) (hω i t)
    have hexp : ∀ (f : C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯) (t : ℝ≥0) (ω : Ω),
        mvfderiv 𝓘(ℝ, Fin d → ℝ) f (X t ω) (A t ω) = ∑ i, partialDeriv i f (X t ω) * A t ω i :=
      fun f t ω ↦ FlatDrift.mvfderiv_eq_sum_partialDeriv f (X t ω) (A t ω)
    have hCex : ∀ i j : Fin d, ∃ C : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) C := fun i j ↦
      (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕 (hX i) (hX j)).1
    choose C hC using hCex
    refine ⟨hXm, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ⟨_, FlatDrift.isManifoldCovariation_flatHessian h𝓕 hXm hC f, ?_⟩⟩
    · simp only [hexp]
      exact IsStronglyProgressive.finsetSum fun i _ ↦
        IsStronglyProgressive.mul (fun t ↦ (Kallenberg.Internal.StochasticCalculus.continuous_partialDeriv i (f.contMDiff.contDiff.of_le (by simp))).comp_stronglyMeasurable (hXp t)) (h i).1
    · filter_upwards [hint] with ω hω t
      simp only [hexp]
      exact hasFiniteIntegral_iff_enorm.1 (integrable_finsetSum _ fun i _ ↦
        ((hω i t).continuousOn_mul_of_subset (K := Set.Icc 0 t) ((Kallenberg.Internal.StochasticCalculus.continuous_partialDeriv i (f.contMDiff.contDiff.of_le (by simp))).comp (hc ω)).continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self)).2
    · obtain ⟨L, hdec⟩ := ChartDrift.drift h𝓕
        (fun i ↦ FlatDrift.decomposition_of_drift (hXa i) (h i).1 (h i).2.1 (h i).2.2) hC isOpen_univ
        (ae_of_all P fun ω t ↦ Set.mem_univ (X t ω)) f.contMDiff.contDiff.contDiffOn
      refine IsContinuousLocalMartingale.congr h𝓕 hdec.isContinuousLocalMartingale ?_
      filter_upwards [hdec.indistinguishable, hint] with ω hω hiω t
      have h1 := FlatDrift.sum_pathIntegral_eq f (hc ω) hiω t
      have h2 := hω t
      simp only [finiteVariationIntegral] at h2 ⊢
      rw [h1] at h2
      rw [h2]
      ring

end FlatDriftTarget

end Kallenberg.Internal.StochasticGeometry
