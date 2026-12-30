/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.ChartCriterion
public import Kallenberg.Internal.StochasticGeometry.ChartDrift
public import Kallenberg.Internal.StochasticGeometry.FlatMartingale
public import Kallenberg.Internal.StochasticGeometry.PartialSquare
public import Kallenberg.Internal.StochasticGeometry.SquareDrift
public import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Martingales in Euclidean spaces and in local coordinates

[kallenberg2021], 35.4, 35.7. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: assignments of versions to all forms -/

namespace Kallenberg

/-! ### 35.4: connections and martingales -/

section ConnectionsMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 35.4 (i), formula (4): on `ℝ^n`, the operator with
`(∇f)_{ij} = ∂²_{ij} f` is the flat connection, and it satisfies
`(∇f²)_{ij} = 2 f (∇f)_{ij} + 2 ∂_i f ∂_j f`. -/
theorem flatConnection_hessian_single {n : ℕ} (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) (x : Fin n → ℝ) (i j : Fin n) :
    (flatConnection (Fin n → ℝ)).hessian f x (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) = partialDeriv i (partialDeriv j f) x ∧
      partialDeriv i (partialDeriv j fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i (partialDeriv j f) x + 2 * (partialDeriv i f x * partialDeriv j f x) := by
  exact Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_single f x i j

/-- [kallenberg2021], Lemma 35.4 (i), formula (5): a continuous local martingale `X` in `ℝ^n` is a
martingale for the flat connection. Explicitly, for every smooth `f` the process
`f(X) - ½ ∑_{i,j} ∂²_{ij} f(X) · [X^i, X^j]` is a continuous local martingale. Here
`C i j = [X^i, X^j]`. -/
theorem IsContinuousLocalMartingale.isConnectionMartingale_flatConnection (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) :
    IsConnectionMartingale (flatConnection (Fin n → ℝ)) 𝓕 P X ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) → ∀ f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯,
        IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) -
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsContinuousLocalMartingale_isConnectionMartingale_flatConnection h𝓕 hX

/-- [kallenberg2021], Lemma 35.4 (ii): let `D : f ↦ ∇f` be any map from the smooth functions to the
bilinear forms, and `X` a semimartingale in `S` such that `f(X) - ½ ∇f[X]` is a continuous local
martingale for every smooth `f`, as in (5). Then `∇f²[X] = 2 (f ∇f)[X] + 2 (df ⊗ df)[X]` almost
surely, at all times together, for every `f`. The right side is written with
`(f ∇f)[X] = f(X) · ∇f[X]`, for `V = ∇f[X]`, `V₂ = ∇f²[X]` and `Q = (df ⊗ df)[X]`, which exist by
`exists_isManifoldCovariation_and_unique`. The identity (4) for `D` is not assumed. It is not needed
that `D` is linear or has symmetric values. -/
theorem indistinguishable_covariation_hessian_mul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [T2Space S] [SecondCountableTopology S] (h𝓕 : 𝓕.IsCompleteFor P) (D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hD : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ V, IsManifoldCovariation I 𝓕 P X (D f) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2)
    (f : C^∞⟮I, S; ℝ⟯) {V V₂ Q : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X (D f) V) (hV₂ : IsManifoldCovariation I 𝓕 P X (D (f * f)) V₂)
    (hQ : IsManifoldCovariation I 𝓕 P X (tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I f x) Q) :
    Indistinguishable P V₂ fun t ω ↦ 2 * finiteVariationIntegral (fun s ω ↦ f (X s ω)) V t ω + 2 * Q t ω := by
  exact Kallenberg.Internal.StochasticGeometry.indistinguishable_covariation_hessian_mul_self h𝓕 D hX hD f hV hV₂ hQ

end ConnectionsMartingales

/-! ### 35.7: martingales in local coordinates -/

section CoordinateCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (2) of Chapter 35, last form: let `X` be a semimartingale in `S` that
almost surely stays in the domain of some local coordinates, and `X^i` its coordinates. They are
real semimartingales, and `b[X] = ∑_{i,j} b_{ij}(X) · [X^i, X^j]`, with `C i j = [X^i, X^j]` and
`b_{ij} = b(∂_i, ∂_j)`. -/
theorem isManifoldCovariation_iff_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) :
    IsVectorContinuousSemimartingale 𝓕 P (fun t ω ↦ z (X t ω)) ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) →
        ∀ (b : SmoothBilinearForm I S) (V : ℝ≥0 → Ω → ℝ), IsManifoldCovariation I 𝓕 P X b V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
          ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_iff_of_mem_source h𝓕 z hX hXz

/-- [kallenberg2021], Theorem 35.7, for a semimartingale `X` that almost surely stays in the domain
of the local coordinates `z = (f^1, …, f^n)`. Let `X^i = f^i(X)`, and let `Γ` be the Christoffel
symbols of the connection `D`. These conditions are equivalent: (i) `X` is a martingale for `D`;
(ii) `f^k(X) - ½ ∇f^k[X]` is a continuous local martingale, for every `k`; (iii)
`X^k + ½ ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` is a continuous local martingale, for every `k`.

The function `f^k` is only smooth on the domain, so `∇f^k` is a form there, given by `β k`; its
values outside the domain do not matter, since `X` does not go there. Such `Γ` and `β` exist by
`HessianConnection.exists_isChristoffelSymbol` and `HessianConnection.exists_isHessianOn`. The
covariations `C i j = [X^i, X^j]` exist, as the `X^i` are semimartingales. -/
theorem isConnectionMartingale_tfae_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    {β : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : ∀ k, D.IsHessianOn (fun x ↦ z x k) z.source (β k))
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) :
    (∀ i j, ∃ C, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) C) ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) → List.TFAE [
        IsConnectionMartingale D 𝓕 P X,
        ∀ k, ∃ V, IsManifoldCovariation I 𝓕 P X (β k) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k - V t ω / 2,
        ∀ k, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω] := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingale_tfae_of_mem_source h𝓕 D hΓ hβ hX hXz

/-- [kallenberg2021], Theorem 35.7, for a semimartingale that may leave the domain of the local
coordinates: the three conditions are equivalent on `[0, ζ)`, for a lifetime `ζ > 0` before which
`X` stays in the domain, for instance the first time when `X` leaves it, if `X_0` is in it. The
times `σ N` are any optional times that announce `ζ`, and conditions (ii) and (iii) are on the
processes stopped at these times. The covariations `C i j = [X^i, X^j]` on `[0, ζ)` are stopped too,
as their variation may be infinite on `[0, ζ)`. -/
theorem isConnectionMartingaleBefore_tfae_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    {β : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : ∀ k, D.IsHessianOn (fun x ↦ z x k) z.source (β k))
    {ζ : Ω → WithTop ℝ≥0} (hζ : ∀ᵐ ω ∂P, 0 < ζ ω) {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingaleBefore I 𝓕 P ζ X) (hXz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → X t ω ∈ z.source) :
    (∀ i j, ∃ C, IsSemimartingaleCovariationBefore 𝓕 P ζ (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) C) ∧
      ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
        (∀ i j, IsSemimartingaleCovariationBefore 𝓕 P ζ (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) → List.TFAE [
          IsConnectionMartingaleBefore D 𝓕 P ζ X,
          ∀ k N, ∃ V, IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ N)) (β k) V ∧
            IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (stoppedProcess X (σ N) t ω) k - V t ω / 2,
          ∀ k N, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (stoppedProcess X (σ N) t ω) k +
            1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (stoppedProcess X (σ N) s ω)) (stoppedProcess (C i j) (σ N)) t ω] := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingaleBefore_tfae_of_mem_source h𝓕 D hΓ hβ hζ hσ hX hXz

end CoordinateCriteria

end Kallenberg
