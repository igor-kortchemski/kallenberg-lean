/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldIntegrals
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
-- opened for the private lemma `isLocalMartingale_comp_continuousLinearMap`
import all Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.StochasticGeometry.ChartDrift
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.PartialSquare
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
import Kallenberg.Internal.StochasticGeometry.FrameComponents
import Kallenberg.Internal.StochasticCalculus.Zero
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.Internal.BrownianCalculus.MartingaleMaps

/-! # Auxiliary results: Flat connection martingales

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace FlatMartingale

/-- Local Itô decomposition in the flat connection for a continuous local martingale and every
smooth function. -/
private lemma isContinuousLocalMartingale_ito_flat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {n : ℕ} {X : ℝ≥0 → Ω → Fin n → ℝ} (hX : IsContinuousLocalMartingale 𝓕 P X)
    {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hc : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) -
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  have hXi : ∀ i : Fin n, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ X t ω i) :=
    fun i ↦ by
      simpa [ContinuousLinearMap.proj_apply] using
        Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_comp_continuousLinearMap hX
          (ContinuousLinearMap.proj i)
  have hd : ∀ i : Fin n, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ X t ω i) (fun _ _ ↦ 0) :=
    fun i ↦ Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXi i)
  have hf : ContDiffOn ℝ ∞ (f : (Fin n → ℝ) → ℝ) Set.univ :=
    (f.contMDiff.contDiff).contDiffOn
  obtain ⟨L, hdec⟩ := ChartDrift.drift h𝓕 hd hc (U := Set.univ) isOpen_univ
    (ae_of_all P fun ω t ↦ Set.mem_univ (X t ω)) hf
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕
    hdec.isContinuousLocalMartingale ?_
  filter_upwards [hdec.indistinguishable] with ω hω t
  simp only [Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right, Finset.sum_const_zero,
    zero_add] at hω
  rw [hω]
  ring

end FlatMartingale

/-- [kallenberg2021], Lemma 35.4 (i), formula (5): a continuous local martingale `X` in `ℝ^n` is a
martingale for the flat connection. Explicitly, for every smooth `f` the process
`f(X) - ½ ∑_{i,j} ∂²_{ij} f(X) · [X^i, X^j]` is a continuous local martingale. Here
`C i j = [X^i, X^j]`. -/
theorem IsContinuousLocalMartingale_isConnectionMartingale_flatConnection {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) :
    IsConnectionMartingale (flatConnection (Fin n → ℝ)) 𝓕 P X ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) → ∀ f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯,
        IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) -
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  have hXi : ∀ i : Fin n, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ X t ω i) :=
    fun i ↦ by
      simpa [ContinuousLinearMap.proj_apply] using
        Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_comp_continuousLinearMap hX
          (ContinuousLinearMap.proj i)
  have hXm : IsManifoldSemimartingale 𝓘(ℝ, Fin n → ℝ) 𝓕 P X := by
    refine (Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr ?_
    intro i
    exact ⟨fun t ω ↦ X t ω i, fun _ _ ↦ 0,
      Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXi i)⟩
  refine ⟨⟨hXm, ?_⟩, fun C hC f ↦ FlatMartingale.isContinuousLocalMartingale_ito_flat h𝓕 hX hC f⟩
  intro f
  have hCex : ∀ i j : Fin n, ∃ C : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) C := by
    intro i j
    exact (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕
      ⟨fun t ω ↦ X t ω i, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXi i)⟩
      ⟨fun t ω ↦ X t ω j, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hXi j)⟩).1
  choose C hC using hCex
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω
  have hVeq : V = fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ (flatConnection (Fin n → ℝ)).hessian f (X s ω)
        ((LocalCoordinates.cartesian n).coordVector i (X s ω))
        ((LocalCoordinates.cartesian n).coordVector j (X s ω))) (C i j) t ω := by
    funext t ω
    simp only [V, finiteVariationIntegral]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine pathIntegral_congr _ fun s _ _ ↦ ?_
    rw [(Kallenberg.Internal.StochasticGeometry.cartesian_coordVector_and_coordDeriv i (X s ω)).2.1,
      (Kallenberg.Internal.StochasticGeometry.cartesian_coordVector_and_coordDeriv j (X s ω)).2.1]
    exact (Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_single f (X s ω) i j).1.symm
  have hcov : IsManifoldCovariation 𝓘(ℝ, Fin n → ℝ) 𝓕 P X
      (fun x ↦ (flatConnection (Fin n → ℝ)).hessian f x) V := by
    rw [hVeq]
    refine Kallenberg.Internal.StochasticGeometry.ChartBracket.isManifoldCovariation h𝓕
      (LocalCoordinates.cartesian n) hXm ?_ hC ?_
    · exact ae_of_all P fun ω t ↦ Set.mem_univ (X t ω)
    · intro i j
      exact Kallenberg.Internal.StochasticGeometry.FrameComponents.two_component (LocalCoordinates.cartesian n)
        ((flatConnection (Fin n → ℝ)).hessian f) i j
  refine ⟨V, hcov, ?_⟩
  have hmain := FlatMartingale.isContinuousLocalMartingale_ito_flat h𝓕 hX hC f
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hmain ?_
  refine .of_forall fun ω t ↦ ?_
  change f (X t ω) - 1 / 2 * (∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) =
    f (X t ω) - (∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) / 2
  ring

end Kallenberg.Internal.StochasticGeometry
