/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticGeometry.EmbeddedProcess
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `euclideanCoord`, `exists_coordForm`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.Internal.StochasticGeometry.TensorImage
public import Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Ambient and intrinsic diffusion rates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Measurability of a function of an embedded process times a density -/

/-- Let `φ` be an embedding in `ℝ^n`, and let `k` and the products `φ(X)_l k` be measurable. Then
`a(X) k` is measurable for every continuous function `a`, although `X` itself need not be measurable
where `k = 0`. -/
theorem TangentDiffusion.measurable_mul {α S : Type*} [MeasurableSpace α] [TopologicalSpace S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
    (hφ : Topology.IsEmbedding φ) {X : α → S} {k : α → ℝ} (hk : Measurable k) (hX : ∀ l, Measurable fun p ↦ φ (X p) l * k p) {a : S → ℝ}
    (ha : Continuous a) : Measurable fun p ↦ a (X p) * k p := by
  let sourceMeasurableSpace : MeasurableSpace S := borel S
  have sourceBorelSpace : BorelSpace S := ⟨rfl⟩
  have hs : MeasurableSet {p | k p ≠ 0} := hk (measurableSet_singleton 0).compl
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have h1 : Measurable fun p : {p | k p ≠ 0} ↦ φ (X p) := by
      have h2 : Measurable fun p : {p | k p ≠ 0} ↦ WithLp.ofLp (φ (X p)) := by
        refine Measurable.of_eval fun l ↦ ?_
        have h3 : (fun p : {p | k p ≠ 0} ↦ φ (X p) l) = fun p : {p | k p ≠ 0} ↦ φ (X p) l * k p / k p :=
          funext fun p ↦ (mul_div_cancel_right₀ _ p.2).symm
        rw [h3]
        exact ((hX l).div hk).comp measurable_subtype_coe
      exact (WithLp.measurable_toLp 2 _).comp h2
    have hborel : sourceMeasurableSpace = (borel (EuclideanSpace ℝ (Fin n))).comap φ := by
      change borel S = _
      rw [← borel_comap, ← hφ.isInducing.eq_induced]
    have h4 : Measurable fun p : {p | k p ≠ 0} ↦ X p := by
      rw [hborel, ← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))]
      exact measurable_comap_iff.2 h1
    exact (ha.measurable.comp h4).mul (hk.comp measurable_subtype_coe)
  · have h5 : Set.domRestrict {p | k p ≠ 0}ᶜ (fun p ↦ a (X p) * k p) = fun _ ↦ 0 := by
      funext p
      have hp : k p = 0 := not_not.1 p.2
      simp [Set.domRestrict, hp]
    rw [h5]
    exact measurable_const

/-! ### The image of a tensor of `ℝ^n` in coordinates -/

/-- If `T i j` is the form `(u, v) ↦ u_i v_j` on `ℝ^n`, then
`⟨L^{⊗2} c, b⟩ = ∑ b(L e_i, L e_j) ⟨c, T i j⟩`. -/
theorem TangentDiffusion.mapTensor_eq_sum {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] V)
    (c : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ)
    {T : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hT : ∀ i j u v, T i j u v = u i * v j)
    (b : V →L[ℝ] V →L[ℝ] ℝ) :
    mapTensor L c b = ∑ i, ∑ j, b (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) * c (T i j) := by
  have hexp : ∀ u : EuclideanSpace ℝ (Fin n), u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := fun u ↦ by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [mapTensor_apply L c b (∑ i, ∑ j, b (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) • T i j) fun u v ↦ ?_]
  · simp only [map_sum, map_smul, smul_eq_mul]
  · conv_rhs => rw [hexp u, hexp v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, hT]
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section Rates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

/-- If the tensors `C_t` are the local diffusion rates of `X` in the submanifold, then their images
in `ℝ^n` are those of `φ(X)`. -/
theorem TangentDiffusion.push (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} (hC : IsLocalDiffusionRate I 𝓕 P X C) :
    IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P (fun t ω ↦ φ (X t ω))
      fun t ω ↦ mapTensor (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (X t ω)) (C t ω) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (X 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  let ψ : C^∞⟮I, S; 𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ := ⟨φ, hφ.contMDiff⟩
  have hpull := isManifoldCovariation_pullback_iff h𝓕 hC.isManifoldSemimartingale ψ
  have key : ∀ b : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)), ∃ b' : SmoothBilinearForm I S,
      (∀ x, b' x = pullbackBilinearForm I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ b x) ∧
        ∀ t ω, mapTensor (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (X t ω)) (C t ω) (b (φ (X t ω))) = C t ω (b' (X t ω)) := by
    intro b
    obtain ⟨α, -⟩ := exists_smoothOneForm_eq_mvfderiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (S := EuclideanSpace ℝ (Fin n)) 0
    obtain ⟨b', hb'⟩ := (exists_smoothForm_eq_pullback ψ α b).2
    exact ⟨b', fun x ↦ (hb' x).1, fun t ω ↦ mapTensor_apply _ _ _ _ (hb' (X t ω)).2⟩
  refine ⟨hpull.1, fun t ω b b' h ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · exact hC.symm t ω _ _ fun u v ↦ h _ _
  · obtain ⟨b', -, h⟩ := key b
    simp only [h]
    exact hC.isStronglyProgressive b'
  · obtain ⟨b', -, h⟩ := key b
    simp only [h]
    exact hC.lintegral_lt_top b'
  · obtain ⟨b', hb', h⟩ := key b
    simp only [h]
    refine (hpull.2 b _).1 ?_
    have h1 := hC.isManifoldCovariation b'
    rwa [show (fun x ↦ b' x) = pullbackBilinearForm I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ b from funext hb'] at h1

/-- If the tensors `K_t` are the local diffusion rates of `φ(X)` in `ℝ^n`, then their images by the
tangential projections are those of `X` in the submanifold. -/
theorem TangentDiffusion.lift (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {X : ℝ≥0 → Ω → S}
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (φ (X t ω)) →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (φ (X t ω)) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P (fun t ω ↦ φ (X t ω)) K) :
    IsLocalDiffusionRate I 𝓕 P X
      fun t ω ↦ mapTensor (tangentialProjection I φ (X t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (X t ω)) (K t ω) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (X 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  have hX : IsManifoldSemimartingale I 𝓕 P X := EmbeddedProcess.reflect h𝓕 hφ hK.isManifoldSemimartingale
  choose T hT hTuv using fun i j : Fin n ↦ EuclideanCoordinates.exists_coordForm i j
  let k : Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ K t ω (T i j (φ (X t ω)))
  let f : Fin n → C^∞⟮I, S; ℝ⟯ := fun i ↦ ⟨fun x ↦ φ x i, (EuclideanCoordinates.euclideanCoord n i).contMDiff.comp hφ.contMDiff⟩
  have hk : ∀ i j, IsStronglyProgressive 𝓕 (k i j) := fun i j ↦ hK.isStronglyProgressive (T i j)
  have hkint : ∀ᵐ ω ∂P, ∀ i j t, IntegrableOn (fun s ↦ k i j s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hK.lintegral_lt_top (T i j)] with ω hω i j t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (hk i j) ω) (hω i j t)
  have hcov : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ f j (X t ω))
      fun t ω ↦ ∫ s in Set.Ioc 0 t, k i j s ω ∂lebesgueNNReal := by
    intro i j
    have h1 := hK.isManifoldCovariation (T i j)
    rw [show (fun x ↦ T i j x) = _ from funext (hT i j)] at h1
    exact (isManifoldCovariation_tensorForm_iff h𝓕 hK.isManifoldSemimartingale (EuclideanCoordinates.euclideanCoord n i) (EuclideanCoordinates.euclideanCoord n j) _).1 h1
  -- the products `a(X) k i j` are progressive, for every smooth function `a`
  have hprog : ∀ (a : C^∞⟮I, S; ℝ⟯) (i j : Fin n), IsStronglyProgressive 𝓕 fun t ω ↦ a (X t ω) * k i j t ω := by
    intro a i j t
    refine Measurable.stronglyMeasurable ?_
    let pastMeasurableSpace : MeasurableSpace Ω := 𝓕 t
    refine TangentDiffusion.measurable_mul (X := fun p : Set.Iic t × Ω ↦ X p.1 p.2) (k := fun p ↦ k i j p.1 p.2) hφ.isEmbedding
      (hk i j t).measurable (fun l ↦ ?_) a.contMDiff.continuous
    have h1 := (hK.isStronglyProgressive (FormBundles.mulTwo (EuclideanCoordinates.euclideanCoord n l) (T i j)) t).measurable
    refine Eq.mp (congrArg _ (funext fun p ↦ ?_)) h1
    exact map_smul (K p.1 p.2) (φ (X p.1 p.2) l) (T i j (φ (X p.1 p.2)))
  -- the pairing in coordinates
  have key : ∀ b : SmoothBilinearForm I S, ∃ a : Fin n × Fin n → C^∞⟮I, S; ℝ⟯,
      (∀ (x : S) (u v : TangentSpace I x), b x u v = ∑ q, a q x * (mvfderiv I (f q.1) x u * mvfderiv I (f q.2) x v)) ∧
        ∀ t ω, mapTensor (tangentialProjection I φ (X t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (X t ω)) (K t ω) (b (X t ω)) =
          ∑ q, a q (X t ω) * k q.1 q.2 t ω := by
    intro b
    obtain ⟨a, ha, hb⟩ := SmoothProjection.expand hφ.isImmersion b
    refine ⟨fun q ↦ a q.1 q.2, fun x u v ↦ ?_, fun t ω ↦ ?_⟩
    · rw [hb x u v, Fintype.sum_prod_type]
      rfl
    · rw [Fintype.sum_prod_type]
      refine (TangentDiffusion.mapTensor_eq_sum _ (K t ω) (fun i j u v ↦ hTuv i j (φ (X t ω)) u v) (b (X t ω))).trans ?_
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· * k i j t ω) (ha i j (X t ω)).symm
  have hprogb : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦
      mapTensor (tangentialProjection I φ (X t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (X t ω)) (K t ω) (b (X t ω)) := by
    intro b
    obtain ⟨a, -, h⟩ := key b
    simp only [h]
    intro t
    exact Finset.stronglyMeasurable_fun_sum _ fun q _ ↦ hprog (a q) q.1 q.2 t
  have hint : ∀ a : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ i j t, IntegrableOn (fun s ↦ a (X s ω) * k i j s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    intro a
    filter_upwards [hkint, hX.continuous] with ω h1 h2 i j t
    exact IntegrableOn.continuousOn_mul_of_subset (a.contMDiff.continuous.comp h2).continuousOn (h1 i j t) isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self
  refine ⟨hX, fun t ω b b' h ↦ ?_, hprogb, fun b ↦ ?_, fun b ↦ ?_⟩
  · exact hK.symm t ω _ _ fun u v ↦ h _ _
  · obtain ⟨a, -, h⟩ := key b
    simp only [h]
    filter_upwards [ae_all_iff.2 fun q ↦ hint (a q)] with ω hω t
    exact (integrable_finsetSum _ fun q _ ↦ hω q q.1 q.2 t).hasFiniteIntegral
  · obtain ⟨a, hb, h⟩ := key b
    refine FiniteBracket.congr (FiniteBracket.isManifoldCovariation_sum h𝓕 hX hb fun q ↦ hcov q.1 q.2)
      (fun t ↦ (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (hprogb b) t).measurable) ?_
    filter_upwards [hkint, ae_all_iff.2 fun q ↦ hint (a q)] with ω h1 h2 t
    simp only [h]
    rw [integral_finsetSum _ fun q _ ↦ h2 q q.1 q.2 t]
    exact Finset.sum_congr rfl fun q _ ↦ (pathIntegral_density (h1 q.1 q.2) (h2 q q.1 q.2 t)).symm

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
  refine ⟨fun C ↦ ⟨TangentDiffusion.push h𝓕 hφ, fun h ↦ ?_⟩, fun K hK ↦ ?_⟩
  · have h1 := TangentDiffusion.lift h𝓕 hφ h
    have h2 : (fun t ω ↦ mapTensor (tangentialProjection I φ (X t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (X t ω))
        (mapTensor (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ (X t ω)) (C t ω))) = C := by
      funext t ω
      refine ContinuousLinearMap.ext fun b ↦ congrArg (C t ω) ?_
      refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
      have h3 := (mvfderiv_tangentialProjection hφ.isImmersion (X t ω)).2
      exact congrArg₂ (fun u' v' ↦ b u' v') (h3 u) (h3 v)
    exact h2 ▸ h1
  · have h1 := TangentDiffusion.lift h𝓕 hφ hK
    exact ⟨_, h1, LocalRates.rate_unique h𝓕 (TangentDiffusion.push h𝓕 hφ h1) hK⟩

end Rates

end Kallenberg.Internal.StochasticGeometry
