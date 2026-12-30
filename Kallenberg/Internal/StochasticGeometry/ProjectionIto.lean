/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticGeometry.DriftChain
import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
-- opened for the private lemma `decomposition_const`
import all Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.MixedBracket
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Itô decomposition at a projection stop

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace ProjectionIto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

omit [BoundarylessManifold I S] in
/-- The entries of the matrix of the tangential projection are smooth functions. -/
private lemma contMDiff_tangentProjectionMatrix (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (l j : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ tangentProjectionMatrix I φ x l j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single j (1 : ℝ)))).contMDiff.comp
      (SmoothProjection.smooth hφ)

variable [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S} {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}

/-- The Itô decomposition of the coordinates of a solution `Y` of the projection equation
`dY = P(Y) ∘ dX`: if `A j` is the variation part of `X^j`, then the variation part of `φ^l(Y)` is
`∑ j, P_{lj}(Y) · A^j + ½ ∑ i, ∑ j, (∂_{Π e_i} P_{lj})(Y) · [X^i, X^j]`, for arbitrary versions
`K i j` of `[X^i, X^j]`. -/
theorem rows (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsManifoldSemimartingale I 𝓕 P Y)
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i) (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    {M A : Fin n → ℝ≥0 → Ω → ℝ}
    (hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (M i) (A i))
    (l : Fin n) : ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ φ (Y t ω) l) L
      (fun t ω ↦ (∑ j, finiteVariationIntegral (fun s ω ↦ tangentProjectionMatrix I φ (Y s ω) l j) (A j) t ω)
        + 1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦
          mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l j) (Y s ω)
            (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))) (K i j) t ω) := by
  have hi := hφ.isImmersion
  -- the initial value is measurable at time `0`
  let ψ : C^∞⟮I, S; ℝ⟯ := ⟨fun y ↦ φ y l, (EuclideanSpace.proj (𝕜 := ℝ) l).contMDiff.comp hi.contMDiff⟩
  have h0 : Measurable[𝓕 0] fun ω ↦ φ (Y 0 ω) l := IsContinuousSemimartingale.adapted (hY.isContinuousSemimartingale ψ) 0
  -- the decomposition of every integral of the row, with the bracket of the matrix entry
  obtain ⟨L, hL⟩ := DriftChain.sum h𝓕 fun j ↦ DriftChain.fisk h𝓕 (hd j) (hj l j)
    (MixedBracket.mixed h𝓕 hφ hY hK hj hr ⟨_, contMDiff_tangentProjectionMatrix hi l j⟩ j)
  refine ⟨_, IsContinuousSemimartingaleDecomposition.congr h𝓕
    (IsContinuousSemimartingaleDecomposition.add h𝓕 (decomposition_const h0) hL) (hr l).symm
    (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_)⟩
  simp only [zero_add, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm, div_eq_inv_mul, one_div]
  rfl

end ProjectionIto

end Kallenberg.Internal.StochasticGeometry
