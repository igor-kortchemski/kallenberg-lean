/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AngleEquation
public import Kallenberg.Internal.StochasticGeometry.AnisotropicCircle
public import Kallenberg.Internal.StochasticGeometry.BrownianProjection
public import Kallenberg.Internal.StochasticGeometry.CircleSolution
public import Kallenberg.Internal.StochasticGeometry.CorrectedDrift
public import Kallenberg.Internal.StochasticGeometry.IsotropicProjection
public import Kallenberg.Internal.StochasticGeometry.MixedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
public import Kallenberg.Internal.StochasticGeometry.ProjectionDiffusion
public import Kallenberg.Internal.StochasticGeometry.ProjectionDrift
public import Kallenberg.Internal.StochasticGeometry.ProjectionIto
public import Kallenberg.Internal.StochasticGeometry.TangentDiffusion
public import Kallenberg.Internal.StochasticGeometry.TangentDrift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Processes projected on a submanifold and their characteristics

[kallenberg2021], 35.3, 35.16, 35.17. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Semimartingales in a submanifold, projections of semimartingales -/

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

/-- [kallenberg2021], Theorem 35.16 (i): let `X` be a process in the submanifold `S` of `ℝ^n` that
has the drift rate `B` in `ℝ^n`. Then its local drift in `S`, for the induced connection, is the
tangential projection of `B`. -/
theorem IsLocalDrift.isLocalDrift_tangentialProjection (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {X : ℝ≥0 → Ω → S} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P (fun t ω ↦ φ (X t ω)) B) :
    IsLocalDrift D 𝓕 P X (fun t ω ↦ tangentialProjection I φ (X t ω) (B t ω)) ∧
      ∀ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A →
        ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = tangentialProjection I φ (X t ω) (B t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.IsLocalDrift_isLocalDrift_tangentialProjection h𝓕 hφ hD hB

/-- [kallenberg2021], Theorem 35.16 (ii): the local diffusion rates of a process `X` in the
submanifold `S` are the same in `S` and in `ℝ^n`: the tensors `C_t` on `S` are rates of `X` iff
their images in `ℝ^n` are rates of `φ(X)`, and all rates in `ℝ^n` are such images, for almost every
`ω` and almost every time. -/
theorem isLocalDiffusionRate_iff_mapTensor (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {X : ℝ≥0 → Ω → S} :
    (∀ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ,
      IsLocalDiffusionRate I 𝓕 P X C ↔ IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P (fun t ω ↦ φ (X t ω))
        fun t ω ↦ mapTensor (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (X t ω)) (C t ω)) ∧
      ∀ K, IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P (fun t ω ↦ φ (X t ω)) K →
        ∃ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRate I 𝓕 P X C ∧
          ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, K t ω = mapTensor (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (X t ω)) (C t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDiffusionRate_iff_mapTensor h𝓕 hφ

variable {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

omit [IsManifold I ∞ S] in
/-- [kallenberg2021], Lemma 35.3 (i) and Corollary 35.17 (i): the projection `Y` of a semimartingale
onto the submanifold `S` is a semimartingale in `S`, up to its lifetime. -/
theorem IsStratonovichProjectionBefore.isManifoldSemimartingaleBefore (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) : IsManifoldSemimartingaleBefore I 𝓕 P ζ Y := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_isManifoldSemimartingaleBefore h𝓕 hφ hY

/-- In the setting of [kallenberg2021], Lemma 35.3 (ii), let `X` be a continuous local martingale in
`ℝ^n` with covariations `K^{ij} = [X^i, X^j]`. Let `Y` be its Stratonovich projection before its
lifetime `ζ`, and let `D` be the induced connection. Write `A^{ij} = Π((∂_{Π e_i} P) e_j)` for the
tangential curvature term. There are stopping times announcing `ζ` such that, for each such time `σ`
and every smooth `f`, the stopped process `Y^σ` has a manifold covariation `V = ∇f[Y^σ]`, and
`f(Y^σ) - ½ V - ½ ∑_{i,j} ∫ df(A^{ij})(Y^σ) d(K^{ij})^σ` is a continuous local martingale. Up to
`ζ`, `Y` is a martingale for `D` if and only if, for every smooth `f`, the corresponding unstopped
curvature integral vanishes almost surely at every time before `ζ`. See
`exists_isMaximalProjection_and_not_isConnectionMartingale` for a projection with nonzero curvature
drift. -/
theorem IsStratonovichProjectionBefore.exists_covariation_of_isContinuousLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ)
    (hX : IsContinuousLocalMartingale 𝓕 P X) {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j)) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    (∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ (k : ℕ) (f : C^∞⟮I, S; ℝ⟯), ∃ V : ℝ≥0 → Ω → ℝ,
      IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) (fun x ↦ D.hessian f x) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦
        f (stoppedProcess Y (σ k) t ω) - V t ω / 2 - 1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω ↦ mvfderiv I f (stoppedProcess Y (σ k) s ω)
            (tangentialCorrection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
          (stoppedProcess (K i j) (σ k)) t ω) ∧
      (IsConnectionMartingaleBefore D 𝓕 P ζ Y ↔ ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
        ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω ↦ mvfderiv I f (Y s ω) (tangentialCorrection I φ (Y s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) (K i j) t ω = 0) := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_exists_covariation_of_isContinuousLocalMartingale h𝓕 hφ hD hX hK hY

/-- On a filtered probability space satisfying the usual conditions, a real Brownian motion `W`
gives a continuous local martingale `X = (W, 0)` in the plane. The unit-circle projection `Y` driven
by `X`, with `Y_0 = e^{iπ/4}` almost surely, is defined for all times and is not a martingale for
the induced connection. The drift rate of `X` is `0`, and `X` has diffusion rates. But `0` is not a
local drift of `Y`. This gives a counterexample for [kallenberg2021], Lemma 35.3 (ii) and Corollary
35.17 (ii), for the reading in which the tangential projection of the ambient drift gives the entire
drift. -/
theorem exists_isMaximalProjection_and_not_isConnectionMartingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (Y : ℝ≥0 → Ω → Circle)
      (D : HessianConnection (𝓡 1) Circle), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsContinuousLocalMartingale 𝓕 P X ∧
        IsBrownianReal (fun t ω ↦ X t ω 0) P ∧ (∀ t ω, X t ω 1 = 0) ∧ IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin 2))) 𝓕 P X (fun _ _ ↦ 0) ∧
          (∃ K, IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓕 P X K) ∧ D.IsInducedBy (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) ∧
            IsMaximalProjection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) 𝓕 P (fun _ ↦ ⊤) X Y ∧ (∀ᵐ ω ∂P, Y 0 ω = Circle.exp (Real.pi / 4)) ∧
              ¬ IsConnectionMartingale D 𝓕 P Y ∧ ¬ IsLocalDrift D 𝓕 P Y (fun _ _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isMaximalProjection_and_not_isConnectionMartingale

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- [kallenberg2021], before Lemma 35.3: the covariations of the projection `Y` in `ℝ^n` are
`d[Y, Y] = P(Y) d[X, X] P(Y)`, with the matrices `P(x)` of the orthogonal projections onto the
tangent spaces. This is stated for the processes stopped at some optional times that announce the
lifetime. -/
theorem IsStratonovichProjectionBefore.isSemimartingaleCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ} (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ (l : ℕ) (i j : Fin n),
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ φ (stoppedProcess Y (σ l) t ω) i) (fun t ω ↦ φ (stoppedProcess Y (σ l) t ω) j) fun t ω ↦
        ∑ p, ∑ q, finiteVariationIntegral (fun s ω ↦ tangentProjectionMatrix I φ (stoppedProcess Y (σ l) s ω) i p *
          tangentProjectionMatrix I φ (stoppedProcess Y (σ l) s ω) j q) (stoppedProcess (K p q) (σ l)) t ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_isSemimartingaleCovariation h𝓕 hK hY

/-- [kallenberg2021], Lemma 35.3 (iii): the projection `Y` of an isotropic local martingale `X`,
with rate process `C`, is an isotropic martingale in `S` up to its lifetime, for the induced metric
and its Riemannian connection. It has the same rate: `ρ[Y] = d · C`, where `d` is the dimension of
`S`. -/
theorem IsStratonovichProjectionBefore.isIsotropicMartingaleBefore [FiniteDimensional ℝ E] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    (hφ : IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    {C : ℝ≥0 → Ω → ℝ} (hX : IsIsotropicWithRate 𝓕 P X C) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    IsIsotropicMartingaleBefore ρ D 𝓕 P ζ Y ∧ ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧
      ∀ k, IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) ρ.inner (stoppedProcess (fun t ω ↦ Module.finrank ℝ E * C t ω) (σ k)) := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_isIsotropicMartingaleBefore h𝓕 hφ hD hX hY

/-- [kallenberg2021], Lemma 35.3 (iv): the projection of a Brownian motion in `ℝ^n` is a Brownian
motion in `S` up to its lifetime, for the induced metric and its Riemannian connection. The lifetime
can be finite, for instance for `S = (0, 1)`. -/
theorem IsStratonovichProjectionBefore.isManifoldBrownianMotionBefore [FiniteDimensional ℝ E] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    (hφ : IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    (hX : IsFiltrationBrownianVec 𝓕 P X) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) : IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ Y := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_isManifoldBrownianMotionBefore h𝓕 hφ hD hX hY

/-- In the absolutely continuous setting of [kallenberg2021], Corollary 35.17 (ii), let `X` have
drift rate `B` and diffusion rates `K` in `ℝ^n`. Its Stratonovich projection `Y` has a local drift
for the induced connection up to its lifetime. Every such drift is equal to
`Π_Y(B) + ½ ∑_{i,j} K^{ij} Π_Y((∂_{Π e_i} P) e_j)` almost surely and for almost every time before
the lifetime. The curvature term is zero when `K` is a multiple of the identity matrix, by
`tangentialCorrection_eq_zero`. -/
theorem IsStratonovichProjectionBefore.exists_isLocalDriftBefore (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P X B)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    (∃ A, IsLocalDriftBefore D 𝓕 P ζ Y A) ∧ ∀ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (Y t ω), IsLocalDriftBefore D 𝓕 P ζ Y A →
      ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω → A t ω = tangentialProjection I φ (Y t ω) (B t ω) +
        (1 / 2 : ℝ) • ∑ i, ∑ j, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) •
          tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_exists_isLocalDriftBefore h𝓕 hφ hD hB hK hY

/-- [kallenberg2021], Corollary 35.17 (iii): if `X` has the diffusion rates `K` in `ℝ^n`, then its
projection `Y` has local diffusion rates up to its lifetime, and all of them are almost surely equal
to `Π_Y^{⊗2} K`, the tangential projections of `K`, for almost every time before the lifetime. -/
theorem IsStratonovichProjectionBefore.exists_isLocalDiffusionRateBefore (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    (∃ C, IsLocalDiffusionRateBefore I 𝓕 P ζ Y C) ∧
      ∀ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (Y t ω) →L[ℝ] TangentSpace I (Y t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRateBefore I 𝓕 P ζ Y C →
        ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω →
          C t ω = mapTensor (tangentialProjection I φ (Y t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Y t ω)) (K t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.IsStratonovichProjectionBefore_exists_isLocalDiffusionRateBefore h𝓕 hφ hK hY

end Projection

end Kallenberg
