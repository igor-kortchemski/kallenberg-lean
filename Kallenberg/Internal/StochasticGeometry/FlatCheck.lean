/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateMartingales
public import Kallenberg.Internal.StochasticGeometry.FlatMartingale
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
-- opened for the private lemma `isLocalMartingale_pi`
import all Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks

/-! # Auxiliary results: Recovering a vector local martingale

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProcessChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace FlatCheck

/-- The coordinate projection as a smooth function on `ℝ^d`. -/
private def coordinateProjection (d : ℕ) (k : Fin d) :
    C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ :=
  ⟨fun x ↦ x k, (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k).contMDiff⟩

/-- The flat Hessian of a coordinate projection is zero, by constancy of the derivative. -/
private lemma flatConnection_hessian_coordinateProjection (d : ℕ) (k : Fin d) (x : Fin d → ℝ) :
    (flatConnection (Fin d → ℝ)).hessian (coordinateProjection d k) x = 0 := by
  ext u v
  change fderiv ℝ (fderiv ℝ fun y : Fin d → ℝ ↦ y k) x u v = 0
  have h1 : fderiv ℝ (fun y : Fin d → ℝ ↦ y k) =
      fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k :
        (Fin d → ℝ) →L[ℝ] ℝ) := by
    funext y
    exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) k y).fderiv
  rw [h1, fderiv_fun_const]
  rfl

/-- The integral of the zero process against any path is zero. -/
private lemma finiteVariationIntegral_zero_integrand {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun _ _ ↦ (0 : ℝ)) A t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral]

/-- A manifold covariation of the zero bilinear form vanishes indistinguishably. -/
private lemma isManifoldCovariation_indistinguishable_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    {b : ∀ x : Fin d → ℝ,
      TangentSpace 𝓘(ℝ, Fin d → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) x →L[ℝ] ℝ}
    {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation 𝓘(ℝ, Fin d → ℝ) 𝓕 P X b V) (hb : ∀ x, b x = 0) :
    Indistinguishable P V 0 := by
  let z : LocalCoordinates 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d := LocalCoordinates.cartesian d
  have hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source :=
    ae_of_all P fun ω t ↦ by simp [z, LocalCoordinates.cartesian, LocalCoordinates.source]
  obtain ⟨hsem, hiff⟩ :=
    ChartBracket.local_iff h𝓕 z hV.isManifoldSemimartingale hXz
  have hb_smooth : ∀ i j : Fin d,
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source := by
    intro i j
    have hzero : (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) = fun _ ↦ (0 : ℝ) := by
      funext x
      simp [hb]
    rw [hzero]
    exact contMDiffOn_const
  have hCex : ∀ i j : Fin d, ∃ C : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) C :=
    fun i j ↦ (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique
      h𝓕 (hsem i) (hsem j)).1
  choose C hC using hCex
  have h := ((hiff C hC b hb_smooth V).1 hV).2
  filter_upwards [h] with ω hω t
  rw [hω t]
  simp [hb, finiteVariationIntegral_zero_integrand]

end FlatCheck

section FlatCheckTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsConnectionMartingale` in the flat case: in `ℝ^d` these are the continuous local
martingales of Chapter 18. -/
theorem isConnectionMartingale_flatConnection_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} :
    IsConnectionMartingale (flatConnection (Fin d → ℝ)) 𝓕 P X ↔ IsContinuousLocalMartingale 𝓕 P X := by
  constructor
  · intro h
    have hcoord : ∀ k : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ X t ω k) := by
      intro k
      obtain ⟨V, hV, hVm⟩ := h.exists_covariation (FlatCheck.coordinateProjection d k)
      have hVzero : Indistinguishable P V 0 :=
        FlatCheck.isManifoldCovariation_indistinguishable_zero h𝓕 hV
          (FlatCheck.flatConnection_hessian_coordinateProjection d k)
      have hind : Indistinguishable P
          (fun t ω ↦ FlatCheck.coordinateProjection d k (X t ω) - V t ω / 2)
          (fun t ω ↦ X t ω k) := by
        filter_upwards [hVzero] with ω hω t
        rw [hω t]
        change X t ω k - (0 : ℝ) / 2 = X t ω k
        ring
      exact IsContinuousLocalMartingale.congr h𝓕 hVm hind
    refine ⟨?_, ?_⟩
    · exact Kallenberg.Internal.Semimartingales.isLocalMartingale_pi h𝓕
        (fun k ↦ (hcoord k).toIsLocalMartingale)
        (fun k ↦ (hcoord k).continuous.mono fun ω h ↦ h.isRightContinuous)
    · have hall : ∀ᵐ ω ∂P, ∀ k : Fin d, Continuous fun t ↦ X t ω k :=
        ae_all_iff.mpr fun k ↦ (hcoord k).continuous
      filter_upwards [hall] with ω hω
      exact continuous_pi hω
  · intro hX
    exact (IsContinuousLocalMartingale_isConnectionMartingale_flatConnection h𝓕 hX).1

end FlatCheckTarget

end Kallenberg.Internal.StochasticGeometry
