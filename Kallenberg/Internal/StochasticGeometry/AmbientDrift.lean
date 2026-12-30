/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.DriftCoframe
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
-- opened for the private lemmas `mdifferentiableAt_projection`, `mvfderiv_clm_comp_apply` and `tangentialProjection_eq_zero`
import all Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Induced connection and tangential finite variation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InducedConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### The induced connection -/

section InducedConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → S}

/-- [kallenberg2021], Theorem 35.8 (i): the flat connection of `ℝ^n` induces a connection on the
submanifold `S`, given by `∇_S f = φ^{*2} ∇ (f ∘ π)`. -/
theorem existsUnique_isInducedByEmbedding (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hπ : IsOrthogonalRetractionOn I φ U π) :
    ∃! D : HessianConnection I S, D.IsInducedByEmbedding φ π := by
  obtain ⟨D, hD, hu⟩ := existsUnique_isInducedBy hφ.isImmersion
  exact ⟨D, (HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ D).1 hD,
    fun D' hD' ↦ hu D' ((HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ D').2 hD')⟩

end InducedConnection

/-! ### The coordinates of an immersion -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

/-- A vector of `ℝ^n` is the combination of the unit vectors, with its coordinates as coefficients.
-/
private lemma sum_smul_single (w : EuclideanSpace ℝ (Fin n)) : ∑ i, w i • EuclideanSpace.single i (1 : ℝ) = w := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The derivative of a coordinate of a differentiable map is the coordinate of its derivative. -/
private lemma mvfderiv_coord {g : S → EuclideanSpace ℝ (Fin n)} {x : S} (hg : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g x) (i : Fin n)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ g y i) x u = mvfderiv I g x u i :=
  mvfderiv_clm_comp_apply hg (EuclideanSpace.proj i) u

variable [IsManifold I ∞ S] [BoundarylessManifold I S]

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- For an immersion `φ` in `ℝ^n`, the differential of `f` is the combination of the differentials
of the coordinates of `φ`, with the coefficients `df(Π e_i)`. -/
private lemma mvfderiv_eq_sum (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (f : S → ℝ) (x : S) (u : TangentSpace I x) :
    mvfderiv I f x u = ∑ i, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) * mvfderiv I (fun y ↦ φ y i) x u := by
  have hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ x := hφ.contMDiff.mdifferentiable (by simp) x
  conv_lhs => rw [← (mvfderiv_tangentialProjection hφ x).2 u, ← sum_smul_single (mvfderiv I φ x u)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mvfderiv_coord hd, mul_comm]

/-- For the connection induced by an immersion `φ` in `ℝ^n`, the vector of the Hessians of the
coordinates of `φ`, at two tangent vectors, is normal. So its combination with the coefficients
`df(Π e_i)` is `0`. -/
private lemma sum_mul_hessian_coord (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ)
    {c : Fin n → C^∞⟮I, S; ℝ⟯} (hc : ∀ i x, c i x = φ x i) (f : S → ℝ) (x : S) (u v : TangentSpace I x) :
    ∑ i, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) * D.hessian (c i) x u v = 0 := by
  set w := mvfderiv I φ x v with hw
  set N := mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x u with hN
  have hP : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x :=
    (mdifferentiableAt_projection hφ x).clm_apply mdifferentiableAt_const
  have h : ∀ i, D.hessian (c i) x u v = N i := fun i ↦ by
    have hci : (c i : S → ℝ) = fun y ↦ φ y i := funext (hc i)
    have he : (fun y ↦ mvfderiv I (c i) y (tangentialProjection I φ y w)) = fun y ↦ (embeddedTangentSpace I φ y).starProjection w i := by
      funext y
      rw [hci, mvfderiv_coord (hφ.contMDiff.mdifferentiable (by simp) y), (mvfderiv_tangentialProjection hφ y).1]
    rw [ImmersionJet.formula hφ hD, ← hw, he, mvfderiv_coord hP]
  have h0 : tangentialProjection I φ x N = 0 := tangentialProjection_eq_zero hφ x (ProjectionTrace.normal hφ x u v)
  calc _ = mvfderiv I f x (tangentialProjection I φ x (∑ i, N i • EuclideanSpace.single i (1 : ℝ))) := by
        simp only [map_sum, map_smul, smul_eq_mul, h]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = 0 := by rw [sum_smul_single, h0, map_zero]

end Coordinates

/-! ### The intrinsic drift by means of the drift in the Euclidean space -/

section Formula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
variable [BoundarylessManifold I S]
variable [T2Space S] [SecondCountableTopology S]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
variable {X : ℝ≥0 → Ω → S}
variable {D : HessianConnection I S}

/-- For the connection induced by an embedding `φ` in `ℝ^n`, let `A i` be the part of locally finite
variation of the coordinate `i` of `φ(X)`. Then the drift process of `f` is
`∑ i, df(Π e_i)(X) · A i`, almost surely, at all times together: the intrinsic drift is the
tangential part of the drift in `ℝ^n`. -/
theorem AmbientDrift.formula (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hD : D.IsInducedBy φ) {M A : Fin n → ℝ≥0 → Ω → ℝ}
    (hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ φ (X t ω) i) (M i) (A i))
    {f : C^∞⟮I, S; ℝ⟯} {V : ℝ≥0 → Ω → ℝ} (hf : IsConnectionDriftProcess D 𝓕 P X f V) :
    Indistinguishable P V (fun t ω ↦ ∑ i, finiteVariationIntegral
      (fun s ω ↦ mvfderiv I f (X s ω) (tangentialProjection I φ (X s ω) (EuclideanSpace.single i 1))) (A i) t ω) := by
  have hX := hf.isManifoldSemimartingale
  let c : Fin n → C^∞⟮I, S; ℝ⟯ := fun i ↦ ⟨fun x ↦ φ x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hφ.contMDiff⟩
  let a : Fin n → C^∞⟮I, S; ℝ⟯ := fun i ↦ ⟨fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)),
    (ImmersionJet.smooth hφ.isImmersion f).clm_apply contMDiff_const⟩
  -- the intrinsic drifts of the coordinates
  choose B hB using fun i ↦ ((exists_isConnectionDriftProcess_and_unique h𝓕 D hX).1 (c i)).1
  have hw := DriftCoframe.weighted h𝓕 (p := 1) (a := a) hf hB fun x u ↦
    (one_mul _).trans (mvfderiv_eq_sum hφ.isImmersion f x u)
  -- the brackets of their Hessians
  obtain ⟨W, hW, hWsmul⟩ := exists_linearMap_isManifoldCovariation h𝓕 hX
  have hforms : ∑ i, FormBundles.mulTwo (a i) (D.hessian (c i)) = 0 := by
    ext1 x
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    let ev : SmoothBilinearForm I S →+ ℝ :=
      { toFun := fun b ↦ b x u v
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact (map_sum ev _ Finset.univ).trans (sum_mul_hessian_coord hφ.isImmersion hD (c := c) (fun _ _ ↦ rfl) f x u v)
  have hsum := congrArg W hforms
  rw [map_sum, map_zero] at hsum
  have hAB : ∀ᵐ ω ∂P, ∀ i t, A i t ω = W (D.hessian (c i)) t ω / 2 + B i t ω := by
    refine ae_all_iff.2 fun i ↦ ?_
    obtain ⟨M', hM'⟩ := DriftVersions.decomp h𝓕 (hB i) (hW (D.hessian (c i)))
    exact (isContinuousSemimartingaleDecomposition_unique h𝓕 (hd i) hM').2
  filter_upwards [hw, hWsmul, hAB, finiteVariationIntegral_one_eq_sub hf.continuous hf.hasLocallyFiniteVariation, hf.zero, hX.continuous,
    ae_all_iff.2 fun i ↦ (hW (D.hessian (c i))).continuous, ae_all_iff.2 fun i ↦ (hW (D.hessian (c i))).hasLocallyFiniteVariation,
    ae_all_iff.2 fun i ↦ (hB i).continuous, ae_all_iff.2 fun i ↦ (hB i).hasLocallyFiniteVariation] with ω h1 h2 h3 h4 h5 cX cW vW cB vB t
  have hV : V t ω = ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (B i) t ω := by
    rw [← h1 t]
    exact ((h4 t).trans (by rw [h5, sub_zero])).symm
  have hint : ∀ i (q : ℝ≥0 → ℝ), IntegrableOn (fun s ↦ a i (X s ω)) (Set.Ioc 0 t) (pathVariationMeasure q) := by
    intro i q
    let _ := isLocallyFiniteMeasure_pathVariationMeasure q
    exact ((a i).contMDiff.continuous.comp cX).integrableOn_Ioc
  have hterm : ∀ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (A i) t ω =
      1 / 2 * W (FormBundles.mulTwo (a i) (D.hessian (c i))) t ω + finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (B i) t ω := by
    intro i
    rw [h2.1 (a i) (D.hessian (c i)) (FormBundles.mulTwo (a i) (D.hessian (c i))) (fun _ ↦ rfl) t]
    simp only [finiteVariationIntegral]
    rw [← pathIntegral_const_mul_integrator (1 / 2) _ (vW i) (cW i).isRightContinuous t,
      ← pathIntegral_add_integrator (locallyBoundedVariationOn_const_mul (vW i) (1 / 2)) (continuous_const.mul (cW i)).isRightContinuous (vB i)
        (cB i).isRightContinuous (hint i _) (hint i _)]
    refine congrArg (fun q ↦ pathIntegral _ q t) (funext fun s ↦ ?_)
    rw [h3 i s]
    ring
  have h6 := congrFun (congrFun hsum t) ω
  simp only [Finset.sum_apply] at h6
  change V t ω = ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (A i) t ω
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum, h6, hV]
  simp

end Formula

end Kallenberg.Internal.StochasticGeometry
