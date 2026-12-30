/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ChartContraction
public import Kallenberg.Internal.StochasticGeometry.ChartProblem
public import Kallenberg.Internal.StochasticGeometry.DriftChain
public import Kallenberg.Internal.StochasticGeometry.DriftCoframe
public import Kallenberg.Internal.StochasticGeometry.RateProblem
public import Kallenberg.Internal.StochasticGeometry.TensorRates
public import Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.Internal.StochasticGeometry.VectorRates
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Local drift, diffusion rates and the local martingale problem

[kallenberg2021], 35.15. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Local drift and diffusion rates -/

section LocalRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]

section Process

variable [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.15 (i): if the processes `A_f` of a semimartingale `X` in `S` are
absolutely continuous, then `X` has a local drift, unique for almost every `ω` and almost every
time. -/
theorem exists_isLocalDrift_and_ae_unique (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ A : ℝ≥0 → Ω → ℝ, IsConnectionDriftProcess D 𝓕 P X f A ∧ IsAbsolutelyContinuousProcess P A) :
    ∃ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A ∧
      ∀ A' : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A' → ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A' t ω = A t ω := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isLocalDrift_and_ae_unique h𝓕 hA

/-- [kallenberg2021], Theorem 35.15 (ii): if the processes `C_b = b[X]` of a semimartingale `X` in
`S` are absolutely continuous, then `X` has local diffusion rates, unique for almost every `ω` and
almost every time. No connection is needed. -/
theorem exists_isLocalDiffusionRate_and_ae_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hC : ∀ b : SmoothBilinearForm I S, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) V ∧ IsAbsolutelyContinuousProcess P V) :
    ∃ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRate I 𝓕 P X C ∧
      ∀ C' : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRate I 𝓕 P X C' →
        ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, C' t ω = C t ω := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isLocalDiffusionRate_and_ae_unique h𝓕 hC

/-- [kallenberg2021], Theorem 35.15 (iii), first formula: a semimartingale with the local drift `A`
and the local diffusion rates `C` solves the local martingale problem (10) with these rates. The
converse is also true. -/
theorem isLocalDrift_and_isLocalDiffusionRate_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} :
    (IsLocalDrift D 𝓕 P X A ∧ IsLocalDiffusionRate I 𝓕 P X C) ↔ IsRateMartingaleProblemSolution D 𝓕 P X A C := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_and_isLocalDiffusionRate_iff h𝓕

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- [kallenberg2021], Theorem 35.15 (iii), second formula: the local martingale problem in local
coordinates `z`, with `A^i = dz^i(A)` and `C^{ij} = ⟨C, dz^i ⊗ dz^j⟩`. The coordinates are only
defined on `z.source`, so the formula holds between two optional times `σ ≤ τ` such that `X` is in
`z.source` on `(σ, τ]`. If `X` never leaves `z.source`, take `σ = 0` and `τ = ∞`. -/
theorem IsRateMartingaleProblemSolution.isContinuousLocalMartingale_coordinates (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} (h : IsRateMartingaleProblemSolution D 𝓕 P X A C)
    {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω < (t : WithTop ℝ≥0) → (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ z.source) (f : C^∞⟮I, S; ℝ⟯) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (stoppedProcess X τ t ω) - f (stoppedProcess X σ t ω) -
      ∫ s in Set.Ioc 0 t, (if σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        1 / 2 * ∑ i, ∑ j, C s ω (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) (X s ω)) *
            (z.coordDeriv i (z.coordDeriv j f) (X s ω) - ∑ k, Γ k i j (X s ω) * z.coordDeriv k f (X s ω)) +
          ∑ i, mvfderiv I (fun q ↦ z q i) (X s ω) (A s ω) * z.coordDeriv i f (X s ω) else 0) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticGeometry.IsRateMartingaleProblemSolution_isContinuousLocalMartingale_coordinates h𝓕 h hΓ hσ hτ hστ hz f

/-- [kallenberg2021], after Theorem 35.15: a semimartingale with a local drift is a martingale iff
its drift is `0` for almost every `ω` and almost every time. -/
theorem IsLocalDrift.isConnectionMartingale_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A) :
    IsConnectionMartingale D 𝓕 P X ↔ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.IsLocalDrift_isConnectionMartingale_iff h𝓕 hA

end Process

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] in
/-- [kallenberg2021], Theorem 35.15 (iii), the algebra behind the second formula: for a tangent
vector `a` and a tensor `c` at a point `x` of the domain of the coordinates `z`, with
`a^i = dz^i(a)` and `c^{ij} = ⟨c, dz^i ⊗ dz^j⟩`,
`½ ⟨c, ∇f⟩ + df(a) = ½ ∑ c^{ij} (∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f) + ∑ a^i ∂_i f`. -/
theorem LocalCoordinates.IsChristoffelSymbol.half_hessian_add_mvfderiv_eq {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (a : TangentSpace I x)
    (c : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    1 / 2 * c (D.hessian f x) + mvfderiv I f x a =
      1 / 2 * ∑ i, ∑ j, c (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) x) *
          (z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x) +
        ∑ i, mvfderiv I (fun q ↦ z q i) x a * z.coordDeriv i f x := by
  exact Kallenberg.Internal.StochasticGeometry.LocalCoordinates_IsChristoffelSymbol_half_hessian_add_mvfderiv_eq hΓ f hx a c

end LocalRates

end Kallenberg
