/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticGeometry.BracketPullback
public import Kallenberg.Internal.StochasticGeometry.BrownianProbe
public import Kallenberg.Internal.StochasticGeometry.FormPullback
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.StochasticGeometry.ProcessChecks

/-! # Auxiliary results: Detecting affine maps

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Affine maps and geodesics -/

section Geodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- A smooth map is affine as soon as the two bilinear forms in the definition agree on the
diagonal: they are symmetric. -/
theorem AffineTests.isAffineMap_of_diagonal {D : HessianConnection I S} {D' : HessianConnection I' S'} {φ : C^∞⟮I, S; I', S'⟯}
    (h : ∀ (f : C^∞⟮I', S'; ℝ⟯) (x : S) (u : TangentSpace I x),
      D.hessian (f.comp φ) x u u = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x u u) : IsAffineMap D D' φ := by
  intro f x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hsym : pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x u v = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x v u :=
    D'.symm f (φ x) _ _
  have hsym' := D.symm (f.comp φ) x u v
  have h1 := h f x (u + v)
  simp only [map_add, add_apply] at h1
  linarith [h f x u, h f x v]

/-- The image of a geodesic on an open interval by an affine map is a geodesic on this interval. -/
theorem AffineTests.isGeodesicOn_comp {D : HessianConnection I S} {D' : HessianConnection I' S'} {φ : C^∞⟮I, S; I', S'⟯}
    (hφ : IsAffineMap D D' φ) {γ : ℝ → S} {J : Set ℝ} (hγ : IsGeodesicOn D γ J) : IsGeodesicOn D' (fun t ↦ φ (γ t)) J := by
  obtain ⟨hc, hd⟩ := (GeodesicFlow.openAffine D hγ.1 hγ.2.1).1 hγ
  refine (GeodesicFlow.openAffine D' hγ.1 hγ.2.1).2 ⟨φ.contMDiff.comp_contMDiffOn hc, fun t ht f ↦ ?_⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) I' (fun s ↦ φ (γ s)) t (1 : ℝ) = mfderiv I I' φ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) :=
    mfderiv_comp_apply t (φ.contMDiff.mdifferentiable (by simp) (γ t))
      ((hc.contMDiffAt (hγ.1.mem_nhds ht)).mdifferentiableAt (by simp)) (1 : ℝ)
  have h2 := hd t ht (f.comp φ)
  rw [hφ f (γ t)] at h2
  rw [h1]
  exact h2

/-- A smooth map that sends the geodesics on open intervals to geodesics is affine. -/
theorem AffineTests.isAffineMap_of_isGeodesicOn [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S]
    {D : HessianConnection I S} {D' : HessianConnection I' S'} {φ : C^∞⟮I, S; I', S'⟯}
    (h : ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D γ J → IsGeodesicOn D' (fun t ↦ φ (γ t)) J) : IsAffineMap D D' φ := by
  refine AffineTests.isAffineMap_of_diagonal fun f x u ↦ ?_
  obtain ⟨ε, hε, γ, hγ, -, -, hb, -, h2⟩ := GeodesicFlow.exists_velocity D x u
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) I' (fun s ↦ φ (γ s)) 0 (1 : ℝ) = mfderiv I I' φ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) :=
    mfderiv_comp_apply (0 : ℝ) (φ.contMDiff.mdifferentiable (by simp) (γ 0))
      ((hγ.2.2.1.contMDiffAt (hγ.1.mem_nhds h0)).mdifferentiableAt (by simp)) (1 : ℝ)
  have h3 := ((GeodesicFlow.openAffine D' hγ.1 hγ.2.1).1 (h γ _ hγ)).2 0 h0 f
  rw [h1] at h3
  exact (h2 (f.comp φ)).symm.trans (h3.trans (hb (pullbackBilinearForm I I' φ fun y ↦ D'.hessian f y)))

end Geodesics

/-! ### Affine maps and martingales -/

section Martingales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If `f(X) - V / 2` is a continuous local martingale, for a version `V` of a covariation process
`b[X]`, then `f(X)` has the canonical decomposition with the finite-variation part `V / 2`. -/
theorem AffineTests.isContinuousSemimartingaleDecomposition {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V)
    (f : C^∞⟮I, S; ℝ⟯) (hM : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω) - V t ω / 2) fun t ω ↦ V t ω / 2 where
  adapted := IsContinuousSemimartingale.adapted (hV.isManifoldSemimartingale.isContinuousSemimartingale f)
  isContinuousLocalMartingale := hM
  adapted_variation := fun t ↦ (hV.adapted t).div_const 2
  continuous_variation := hV.continuous.mono fun _ h ↦ h.div_const 2
  zero_variation := hV.zero.mono fun ω h ↦ by rw [h, zero_div]
  hasLocallyFiniteVariation := by
    have h := hasLocallyFiniteVariation_const_mul hV.hasLocallyFiniteVariation (1 / 2 : ℝ)
    have h1 : (fun t ω ↦ V t ω / 2) = fun t ω ↦ (1 / 2 : ℝ) * V t ω := by
      funext t ω
      ring
    rw [h1]
    exact h
  indistinguishable := ae_of_all P fun ω t ↦ (sub_add_cancel _ _).symm

variable [IsManifold I ∞ S] [IsManifold I' ∞ S'] [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [FiniteDimensional ℝ E'] [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S']

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [FiniteDimensional ℝ E'] [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S'] in
/-- The image of a martingale for a connection by an affine map is a martingale, on every filtered
space. -/
theorem AffineTests.isConnectionMartingale_comp {D : HessianConnection I S} {D' : HessianConnection I' S'} {φ : C^∞⟮I, S; I', S'⟯}
    (hφ : IsAffineMap D D' φ) {X : ℝ≥0 → Ω → S} (hX : IsConnectionMartingale D 𝓕 P X) :
    IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (X t ω) := by
  have key : ∀ f : C^∞⟮I', S'; ℝ⟯, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (X t ω)) (fun y ↦ D'.hessian f y) V ∧
      IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (φ (X t ω)) - V t ω / 2 := fun f ↦ by
    obtain ⟨V, hV, hM⟩ := hX.exists_covariation (f.comp φ)
    rw [show (fun x ↦ D.hessian (f.comp φ) x) = pullbackBilinearForm I I' φ fun y ↦ D'.hessian f y from funext (hφ f)] at hV
    exact ⟨V, BracketPullback.isManifoldCovariation_comp_of_pullback hV, hM⟩
  exact ⟨(key 0).choose_spec.1.isManifoldSemimartingale, key⟩

/-- A smooth map that sends the martingales for `D`, on the filtered probability spaces of one
universe that satisfy the usual conditions, to martingales for `D'` is affine. -/
theorem AffineTests.isAffineMap_of_isConnectionMartingale {D : HessianConnection I S} {D' : HessianConnection I' S'} {φ : C^∞⟮I, S; I', S'⟯}
    (h : ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
      𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D 𝓕 P M → IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω)) :
    IsAffineMap D D' φ := by
  refine AffineTests.isAffineMap_of_diagonal fun f x u ↦ ?_
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, h𝓕, hX, hprobe⟩ := BrownianProbe.probe.{w} D x u
  obtain ⟨V, hV, hVM⟩ := hX.exists_covariation (f.comp φ)
  obtain ⟨W, hW, hWM⟩ := (h Ω m P 𝓕 h𝓕 X hX).exists_covariation f
  -- the two finite-variation parts of `f(φ(X))` agree
  have hVW := (isContinuousSemimartingaleDecomposition_unique h𝓕 (AffineTests.isContinuousSemimartingaleDecomposition hV (f.comp φ) hVM)
    (AffineTests.isContinuousSemimartingaleDecomposition hW f hWM)).2
  -- the second one is a version for the pull-back
  obtain ⟨b, hb⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback φ (D'.hessian f)
  have hW' := ((isManifoldCovariation_pullback_iff h𝓕 hX.isManifoldSemimartingale φ).2 (D'.hessian f) W).2 hW
  rw [← show (b : ∀ x, _) = pullbackBilinearForm I I' φ (D'.hessian f) from funext fun x ↦ (hb x).1] at hW'
  have hVW' : ∀ᵐ ω ∂P, ∀ t, V t ω / 2 = W t ω / 2 := hVW
  have h1 := hprobe (D.hessian (f.comp φ)) b V W hV hW' (hVW'.mono fun ω hω t ↦ by linarith [hω t])
  have h2 := hprobe b (D.hessian (f.comp φ)) W V hW' hV (hVW'.mono fun ω hω t ↦ by linarith [hω t])
  exact (le_antisymm h1 h2).trans (congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B u u) (hb x).1)

end Martingales

/-! ### The equivalence -/

section AffineMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- [kallenberg2021], Theorem 35.10: for a smooth map `φ` from `(S, D)` to `(S', D')`, these
conditions are equivalent: (i) `φ` is affine; (ii) if `γ` is a geodesic in `S` on an open interval,
then so is `φ ∘ γ` in `S'`; (ii') the same for all intervals, which may contain their endpoints;
(iii) on every filtered probability space that satisfies the usual conditions, if `M` is a
martingale in `S`, then `φ ∘ M` is a martingale in `S'`.

In (ii) the geodesics defined on the whole line are not enough: on `(0, 1)` with the flat connection
they are constant. In (iii) the sample spaces are those of one universe `w`, which is arbitrary. The
implication from (iii) uses a space in `Type w` that carries a Brownian motion, and the implication
to (iii) holds in every universe. -/
theorem isAffineMap_tfae {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S']
    [T2Space S'] [SecondCountableTopology S'] (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) :
    List.TFAE [
      IsAffineMap D D' φ,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D γ J → IsGeodesicOn D' (fun t ↦ φ (γ t)) J,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOnInterval D γ J → IsGeodesicOnInterval D' (fun t ↦ φ (γ t)) J,
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D 𝓕 P M → IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω)] := by
  tfae_have 1 → 2 := fun h _ _ hγ ↦ AffineTests.isGeodesicOn_comp h hγ
  tfae_have 2 → 1 := AffineTests.isAffineMap_of_isGeodesicOn
  tfae_have 2 → 3 := by
    rintro h γ J ⟨hJ, K, η, hJK, hη, hγη⟩
    exact ⟨hJ, K, fun t ↦ φ (η t), hJK, h η K hη, fun t ht ↦ congrArg φ (hγη ht)⟩
  tfae_have 3 → 2 := fun h γ J hγ ↦
    (isGeodesicOnInterval_iff_isGeodesicOn D' _ hγ.1).1 (h γ J ((isGeodesicOnInterval_iff_isGeodesicOn D γ hγ.1).2 hγ))
  tfae_have 1 → 4 := fun h _ _ _ _ _ _ _ _ hM ↦ AffineTests.isConnectionMartingale_comp h hM
  tfae_have 4 → 1 := AffineTests.isAffineMap_of_isConnectionMartingale
  tfae_finish

end AffineMaps

end Kallenberg.Internal.StochasticGeometry
