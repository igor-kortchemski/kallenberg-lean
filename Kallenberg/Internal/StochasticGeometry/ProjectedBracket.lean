/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FormBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Stopped brackets and intrinsic contraction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathVariationMeasure

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Initial

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- A process that is constant in time is its own martingale part. -/
private lemma decomposition_const {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ ω ↦ ξ ω) (fun _ ω ↦ ξ ω) fun _ _ ↦ 0 where
  adapted := fun t ↦ hξ.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  isContinuousLocalMartingale := (Kallenberg.isCovariation_const hξ).1
  adapted_variation := fun _ ↦ measurable_const
  continuous_variation := .of_forall fun _ ↦ continuous_const
  zero_variation := .of_forall fun _ ↦ rfl
  hasLocallyFiniteVariation := .of_forall fun _ ↦ locallyBoundedVariationOn_zero
  indistinguishable := .of_forall fun _ _ ↦ by simp

/-- Adding an initial value to the first process does not change the covariation. -/
private lemma covariation_add_left (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ξ ω + X t ω) Y C := by
  have hY : IsContinuousSemimartingale 𝓕 P Y := by
    obtain ⟨M, A, N, B, -, h, -⟩ := hC
    exact ⟨N, B, h⟩
  have h0 := isSemimartingaleCovariation_comm.1
    (isSemimartingaleCovariation_of_finiteVariation h𝓕 hY (decomposition_const (P := P) hξ) (.of_forall fun _ _ ↦ rfl))
  simpa using isSemimartingaleCovariation_linear h𝓕 h0 hC 1 1

end Initial

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The covariations `d[φ(Y)^i, φ(Y)^j] = ∑ p q, P(Y)_{ip} P(Y)_{jq} d[X^p, X^q]` of a solution `Y`
of the projection equation for all times, for arbitrary versions `K` of the covariations of the
driving process. -/
theorem ProjectedBracket.rows (h𝓕 : 𝓕.IsCompleteFor P)
    (h0 : Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω)))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i)
      (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j)) (i j : Fin n) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ φ (Y t ω) i) (fun t ω ↦ φ (Y t ω) j) fun t ω ↦
      ∑ p, ∑ q, finiteVariationIntegral (fun s ω ↦ tangentProjectionMatrix I φ (Y s ω) i p * tangentProjectionMatrix I φ (Y s ω) j q)
        (K p q) t ω := by
  have hξ : ∀ i, Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω) i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h0
  have h1 := FormBracket.covariation_stratonovich_sum h𝓕 (C := fun q : Fin n × Fin n ↦ K q.1 q.2) (hj i) (hj j) (fun q ↦ hK q.1 q.2)
    (ProjectedProcess.sum h𝓕 fun q ↦ (FiniteFisk.semimartingales h𝓕 (hj j q)).2.2)
  have h2 := covariation_add_left h𝓕 (isSemimartingaleCovariation_comm.1 (covariation_add_left h𝓕 h1 (hξ i))) (hξ j)
  exact isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_comm.1 h2) (hr i).symm (hr j).symm
    (.of_forall fun ω t ↦ Fintype.sum_prod_type _)

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- [kallenberg2021], before Lemma 35.3: the covariations of the projection `Y` in `ℝ^n` are
`d[Y, Y] = P(Y) d[X, X] P(Y)`, with the matrices `P(x)` of the orthogonal projections onto the
tangent spaces. -/
theorem IsStratonovichProjectionBefore_isSemimartingaleCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ} (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ (l : ℕ) (i j : Fin n),
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ φ (stoppedProcess Y (σ l) t ω) i) (fun t ω ↦ φ (stoppedProcess Y (σ l) t ω) j) fun t ω ↦
        ∑ p, ∑ q, finiteVariationIntegral (fun s ω ↦ tangentProjectionMatrix I φ (stoppedProcess Y (σ l) s ω) i p *
          tangentProjectionMatrix I φ (stoppedProcess Y (σ l) s ω) j q) (stoppedProcess (K p q) (σ l)) t ω := by
  obtain ⟨h0, σ, hσ, h⟩ := hY
  refine ⟨σ, hσ, fun l ↦ ?_⟩
  obtain ⟨J, hj, hr⟩ := h l
  refine ProjectedBracket.rows (X := stoppedProcess X (σ l)) (J := J) h𝓕 ?_ hj ?_
    fun p q ↦ IsSemimartingaleCovariation.stoppedProcess h𝓕 (hK p q) (hσ.isStoppingTime l)
  · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0
  · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The columns of `P(x)` are contracted by the tangential projection:
`∑ a, P(x)_{ap} Π_x e_a = Π_x e_p`, since `Π_x P(x) = Π_x`. -/
theorem ProjectedBracket.sum_smul_tangentialProjection (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (x : S) (p : Fin n) :
    ∑ a, tangentProjectionMatrix I φ x a p • tangentialProjection I φ x (EuclideanSpace.single a 1) =
      tangentialProjection I φ x (EuclideanSpace.single p 1) := by
  obtain ⟨h1, h2⟩ := mvfderiv_tangentialProjection hφ x
  have h3 : (embeddedTangentSpace I φ x).starProjection (EuclideanSpace.single p 1) =
      ∑ a, tangentProjectionMatrix I φ x a p • EuclideanSpace.single a (1 : ℝ) := by
    ext k
    simp [tangentProjectionMatrix, Finset.sum_apply, Pi.single_apply]
  simp_rw [← map_smul, ← map_sum]
  rw [← h3, ← h1, h2]

/-- The covariation `b[Y]` of a solution `Y` of the projection equation for all times:
`b[Y] = ∑ i j, ∫ b(Π_Y e_i, Π_Y e_j) d[X^i, X^j]`, for every smooth bilinear form `b` on the
submanifold and arbitrary versions `K` of the covariations of the driving process. -/
theorem ProjectedBracket.contract (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (h0 : Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω)))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i)
      (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    (b : SmoothBilinearForm I S) :
    IsManifoldCovariation I 𝓕 P Y b
      (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (Y s ω)
          (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))
          (tangentialProjection I φ (Y s ω) (EuclideanSpace.single j 1))) (K i j) t ω) := by
  have hY := ProjectedProcess.atStop h𝓕 hφ h0 hj hr
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  obtain ⟨_, _⟩ := Kallenberg.t2Space_and_secondCountableTopology_of_isSmoothEmbedding I hφ
  obtain ⟨a, ha, hb⟩ := SmoothProjection.expand hφ.isImmersion b
  have hR := ProjectedBracket.rows h𝓕 h0 hj hr hK
  let f : Fin n → C^∞⟮I, S; ℝ⟯ := fun i ↦
    ⟨fun x ↦ φ x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hφ.isImmersion.contMDiff⟩
  have hV := FiniteBracket.isManifoldCovariation_sum h𝓕 hY (b := b) (a := fun q : Fin n × Fin n ↦ a q.1 q.2) (f := fun q ↦ f q.1) (g := fun q ↦ f q.2)
    (fun x u v ↦ by
      rw [Fintype.sum_prod_type]
      exact hb x u v) (fun q ↦ hR q.1 q.2)
  have hKc := fun i j ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hK i j)
  have hKv := fun i j ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK i j)
  have hPc := fun i j ↦ IsContinuousSemimartingale.continuous (FiniteFisk.semimartingales h𝓕 (hj i j)).2.1
  -- the coefficients `a` enter the integrals of the rows
  have h1 : ∀ c d, Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ a c d (Y t ω)) fun t ω ↦ ∑ p, ∑ q, finiteVariationIntegral
        (fun s ω ↦ tangentProjectionMatrix I φ (Y s ω) c p * tangentProjectionMatrix I φ (Y s ω) d q) (K p q) t ω)
      fun t ω ↦ ∑ p, ∑ q, finiteVariationIntegral (fun s ω ↦ a c d (Y s ω) *
        (tangentProjectionMatrix I φ (Y s ω) c p * tangentProjectionMatrix I φ (Y s ω) d q)) (K p q) t ω := by
    intro c d
    have h := FiniteBracket.reduction (P := P) (A := fun q : Fin n × Fin n ↦ K q.1 q.2)
      (f := fun q s ω ↦ tangentProjectionMatrix I φ (Y s ω) c q.1 * tangentProjectionMatrix I φ (Y s ω) d q.2)
      (g := fun t ω ↦ a c d (Y t ω)) (fun q ↦ hKc q.1 q.2) (fun q ↦ hKv q.1 q.2)
      (fun q ↦ by
        filter_upwards [hPc c q.1, hPc d q.2] with ω e1 e2
        exact e1.mul e2) (FiniteBracket.continuous_comp hY (a c d))
    simpa only [Fintype.sum_prod_type] using h
  have h2 : Indistinguishable P
      (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (Y s ω)
          (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))
          (tangentialProjection I φ (Y s ω) (EuclideanSpace.single j 1))) (K i j) t ω)
      (fun t ω ↦ ∑ q : Fin n × Fin n, finiteVariationIntegral (fun s ω ↦ a q.1 q.2 (Y s ω)) (fun t ω ↦ ∑ p, ∑ r, finiteVariationIntegral
        (fun s ω ↦ tangentProjectionMatrix I φ (Y s ω) q.1 p * tangentProjectionMatrix I φ (Y s ω) q.2 r) (K p r) t ω) t ω) := by
    filter_upwards [ae_all_iff.2 fun c ↦ ae_all_iff.2 (h1 c), ae_all_iff.2 fun p ↦ ae_all_iff.2 (hKc p),
      ae_all_iff.2 fun p ↦ ae_all_iff.2 (hKv p), ae_all_iff.2 fun c ↦ ae_all_iff.2 (hPc c),
      ae_all_iff.2 fun c ↦ ae_all_iff.2 fun d ↦ FiniteBracket.continuous_comp hY (a c d)] with ω e1 e2 e3 e4 e5 t
    -- contraction of both columns
    have e6 : ∀ p r s, b (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single p 1))
        (tangentialProjection I φ (Y s ω) (EuclideanSpace.single r 1)) = ∑ q : Fin n × Fin n, a q.1 q.2 (Y s ω) *
          (tangentProjectionMatrix I φ (Y s ω) q.1 p * tangentProjectionMatrix I φ (Y s ω) q.2 r) := by
      intro p r s
      rw [← ProjectedBracket.sum_smul_tangentialProjection hφ.isImmersion (Y s ω) p,
        ← ProjectedBracket.sum_smul_tangentialProjection hφ.isImmersion (Y s ω) r, Fintype.sum_prod_type]
      simp only [ha, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    have e7 : ∀ p r, finiteVariationIntegral (fun s ω ↦ b (Y s ω)
        (tangentialProjection I φ (Y s ω) (EuclideanSpace.single p 1))
        (tangentialProjection I φ (Y s ω) (EuclideanSpace.single r 1))) (K p r) t ω = ∑ q : Fin n × Fin n,
          finiteVariationIntegral (fun s ω ↦ a q.1 q.2 (Y s ω) *
            (tangentProjectionMatrix I φ (Y s ω) q.1 p * tangentProjectionMatrix I φ (Y s ω) q.2 r)) (K p r) t ω := by
      intro p r
      simp only [finiteVariationIntegral, e6]
      exact pathIntegral_finset_sum _ (e3 p r) (e2 p r).isRightContinuous fun q _ ↦
        ((e5 q.1 q.2).mul ((e4 q.1 p).mul (e4 q.2 r))).integrableOn_Ioc
    simp only [e7]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ ↦ (e1 q.1 q.2 t).symm)
    exact (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans Finset.sum_comm
  refine FiniteBracket.congr hV ?_ h2
  exact (stronglyAdapted_iff_adapted (f := 𝓕)).1
    (stronglyAdapted_of_indistinguishable h𝓕 ((stronglyAdapted_iff_adapted (f := 𝓕)).2 hV.adapted) h2.symm)

end Projection

end Kallenberg.Internal.StochasticGeometry
