/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.AmbientDrift
-- opened for the private lemmas `mvfderiv_coord` and `sum_smul_single`
import all Kallenberg.Internal.StochasticGeometry.AmbientDrift
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
-- opened for the private lemma `pathIntegral_zero_integrator`
import all Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
import Kallenberg.Internal.StochasticGeometry.MixedBracket
-- opened for the private lemma `sum_mul_tangentProjectionMatrix`
import all Kallenberg.Internal.StochasticGeometry.MixedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectionIto
-- opened for the private lemma `contMDiff_tangentProjectionMatrix`
import all Kallenberg.Internal.StochasticGeometry.ProjectionIto
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
-- opened for the private lemma `mdifferentiableAt_projection`
import all Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Tangential drift of a projection

The derivative of the tangential projector gives the curvature term in
`Kallenberg.StochasticGeometry.ProjectedCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Contraction of the differential of the projector -/

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

omit [BoundarylessManifold I S] in
/-- The derivatives of the entries of the column `j` of `P`, in the direction `Π v`, are contracted
by `df ∘ Π` to the value of `df` at the tangential correction for `v` and `e_j`. -/
private lemma sum_mul_mvfderiv_matrix (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (f : S → ℝ) (x : S)
    (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∑ l, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single l 1)) *
      mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l j) x (tangentialProjection I φ x v) =
        mvfderiv I f x (tangentialCorrection I φ x v (EuclideanSpace.single j 1)) := by
  set N := mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection (EuclideanSpace.single j 1)) x (tangentialProjection I φ x v) with hN
  have hP : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y ↦ (embeddedTangentSpace I φ y).starProjection (EuclideanSpace.single j (1 : ℝ))) x :=
    (mdifferentiableAt_projection hφ x).clm_apply mdifferentiableAt_const
  have h : ∀ l, mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l j) x (tangentialProjection I φ x v) = N l := fun l ↦
    mvfderiv_coord hP l _
  change _ = mvfderiv I f x (tangentialProjection I φ x N)
  conv_rhs => rw [← sum_smul_single N]
  simp only [map_sum, map_smul, smul_eq_mul, h]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end Contraction

/-! ### The intrinsic drift of a solution of the projection equation -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)} [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S} {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}

/-- The intrinsic drift of a solution `Y` of the projection equation `dY = P(Y) ∘ dX`, for the
induced connection: if `A i` is the variation part of `X^i`, then the drift process of `f` is
`∑ i, df(Π e_i)(Y) · A^i + ½ ∑ i, ∑ j, df(Π((∂_{Π e_i} P) e_j))(Y) · [X^i, X^j]`, for arbitrary
versions `K i j` of `[X^i, X^j]`. -/
theorem ProjectionCorrection.drift_identity (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsManifoldSemimartingale I 𝓕 P Y)
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i) (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    {M A : Fin n → ℝ≥0 → Ω → ℝ}
    (hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (M i) (A i))
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {f : C^∞⟮I, S; ℝ⟯} {V : ℝ≥0 → Ω → ℝ}
    (hf : IsConnectionDriftProcess D 𝓕 P Y f V) :
    Indistinguishable P V (fun t ω ↦
      (∑ i, finiteVariationIntegral (fun s ω ↦ mvfderiv I f (Y s ω)
        (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))) (A i) t ω) +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ mvfderiv I f (Y s ω)
        (tangentialCorrection I φ (Y s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) (K i j) t ω) := by
  have hi := hφ.isImmersion
  choose L hL using ProjectionIto.rows h𝓕 hφ hY hK hj hr hd
  have hV := AmbientDrift.formula h𝓕 hφ hD hL hf
  -- the coefficients are continuous functions on the manifold
  have cw : ∀ l, Continuous fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single l 1)) := fun l ↦
    ((ImmersionJet.smooth hi f).clm_apply contMDiff_const).continuous
  have cP : ∀ l j, Continuous fun x ↦ tangentProjectionMatrix I φ x l j := fun l j ↦
    (ProjectionIto.contMDiff_tangentProjectionMatrix hi l j).continuous
  have cc : ∀ l i j, Continuous fun x ↦ mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l j) x
      (tangentialProjection I φ x (EuclideanSpace.single i 1)) := fun l i j ↦
    ((ImmersionJet.smooth hi ⟨_, ProjectionIto.contMDiff_tangentProjectionMatrix hi l j⟩).clm_apply contMDiff_const).continuous
  filter_upwards [hV, hY.continuous, ae_all_iff.2 fun i ↦ (hd i).continuous_variation, ae_all_iff.2 fun i ↦ (hd i).hasLocallyFiniteVariation,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hK i j),
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK i j)]
    with ω h1 cY cA vA cK vK t
  -- all drivers in one family
  let Q : Fin n ⊕ (Fin n × Fin n) → ℝ≥0 → ℝ := Sum.elim (fun j s ↦ A j s ω) fun q s ↦ K q.1 q.2 s ω
  let g : Fin n → Fin n ⊕ (Fin n × Fin n) → ℝ≥0 → ℝ := fun l ↦ Sum.elim (fun j s ↦ tangentProjectionMatrix I φ (Y s ω) l j)
    fun q s ↦ 1 / 2 * mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l q.2) (Y s ω)
      (tangentialProjection I φ (Y s ω) (EuclideanSpace.single q.1 1))
  have cQ : ∀ q, Continuous (Q q) := by
    rintro (j | q)
    exacts [cA j, cK q.1 q.2]
  have vQ : ∀ q, LocallyBoundedVariationOn (Q q) Set.univ := by
    rintro (j | q)
    exacts [vA j, vK q.1 q.2]
  have cg : ∀ l q, Continuous (g l q) := by
    rintro l (j | q)
    exacts [(cP l j).comp cY, continuous_const.mul ((cc l q.1 q.2).comp cY)]
  have cW : ∀ l, Continuous fun s ↦ mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single l 1)) := fun l ↦
    (cw l).comp cY
  rw [h1 t]
  simp only [finiteVariationIntegral]
  have h2 : ∀ l, pathIntegral (fun s ↦ mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single l 1)))
      (fun s ↦ (∑ j, pathIntegral (fun s ↦ tangentProjectionMatrix I φ (Y s ω) l j) (fun s ↦ A j s ω) s) +
        1 / 2 * ∑ i, ∑ j, pathIntegral (fun s ↦ mvfderiv I (fun y ↦ tangentProjectionMatrix I φ y l j) (Y s ω)
          (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))) (fun s ↦ K i j s ω) s) t =
      ∑ q, pathIntegral (fun s ↦ mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single l 1)) * g l q s) (Q q) t := by
    intro l
    rw [← IntegralOrder.weightedSum Q (g l) _ cQ vQ (cg l) (cW l) t]
    congr 1
    funext s
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Q, g, Sum.elim_inl, Sum.elim_inr, pathIntegral_const_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun l _ ↦ h2 l, Finset.sum_comm]
  have h3 : ∀ q, ∑ l, pathIntegral (fun s ↦ mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single l 1)) * g l q s) (Q q) t =
      pathIntegral (fun s ↦ ∑ l, mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single l 1)) * g l q s) (Q q) t := fun q ↦
    (pathIntegral_finset_sum _ (vQ q) (cQ q).isRightContinuous fun l _ ↦ by
      let _ := isLocallyFiniteMeasure_pathVariationMeasure (Q q)
      exact ((cW l).mul (cg l q)).integrableOn_Ioc).symm
  rw [Finset.sum_congr rfl fun q _ ↦ h3 q, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Q, g, Sum.elim_inl, sum_mul_tangentProjectionMatrix hi]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Q, g, Sum.elim_inr]
    rw [← pathIntegral_const_mul]
    refine congrArg (fun v ↦ pathIntegral v _ t) (funext fun s ↦ ?_)
    rw [← sum_mul_mvfderiv_matrix hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- For a continuous local martingale `X`, the drift process of `f` for a solution `Y` of the
projection equation is `½ ∑ i, ∑ j, df(Π((∂_{Π e_i} P) e_j))(Y) · [X^i, X^j]`. -/
theorem ProjectionCorrection.drift_identity_of_isContinuousLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsManifoldSemimartingale I 𝓕 P Y) (hX : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ X t ω i)
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i) (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {f : C^∞⟮I, S; ℝ⟯} {V : ℝ≥0 → Ω → ℝ}
    (hf : IsConnectionDriftProcess D 𝓕 P Y f V) :
    Indistinguishable P V (fun t ω ↦ 1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ mvfderiv I f (Y s ω)
      (tangentialCorrection I φ (Y s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) (K i j) t ω) := by
  filter_upwards [ProjectionCorrection.drift_identity h𝓕 hφ hY hK hj hr
    (fun i ↦ Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hX i)) hD hf] with ω h t
  exact (h t).trans (add_eq_right.2 (Finset.sum_eq_zero fun i _ ↦ pathIntegral_zero_integrator _ t))

end Identity

/-! ### The projection of a continuous local martingale -/

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A process that is `0` at time `0` vanishes before `ζ` iff it vanishes when it is stopped at the
times of a sequence announcing `ζ`. The time `ζ` can be `0`. -/
private lemma forall_stoppedProcess_eq_zero_iff {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {G : ℝ≥0 → Ω → ℝ} (h0 : ∀ ω, G 0 ω = 0) :
    (∀ k, Indistinguishable P (stoppedProcess G (σ k)) fun _ _ ↦ 0) ↔ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → G t ω = 0 := by
  constructor
  · intro h
    filter_upwards [ae_all_iff.2 h, hσ.tendsto] with ω h1 h2 t ht
    obtain ⟨k, hk⟩ := (h2.eventually (lt_mem_nhds ht)).exists
    rw [← h1 k t, stoppedProcess_eq_of_le hk.le]
  · intro h k
    filter_upwards [h, hσ.mono, hσ.tendsto, hσ.lt] with ω h1 h2 h3 h4 t
    rcases eq_zero_or_pos (ζ ω) with hζ | hζ
    · have hk : σ k ω = 0 := le_antisymm (hζ ▸ h2.ge_of_tendsto h3 k) zero_le
      have ht : (min (t : WithTop ℝ≥0) (σ k ω)).untopA = 0 := by
        rw [← WithTop.coe_inj, coe_untopA_min, hk, min_eq_right zero_le, WithTop.coe_zero]
      rw [stoppedProcess, ht, h0]
    · refine h1 _ ?_
      rw [coe_untopA_min]
      exact (min_le_right _ _).trans_lt (h4 hζ k)

/-- [kallenberg2021], Lemma 35.3 (ii), with the drift that the projection has: let `X` be a
continuous local martingale in `ℝ^n`, with the covariations `K^{ij} = [X^i, X^j]`. Then its
projection `Y` has, for the induced connection, the drift `½ ∑ Π_Y((∂_{Π e_i} P) e_j) d[X^i, X^j]`.
So `Y` is a martingale in `S` iff this drift is `0`. -/
theorem IsStratonovichProjectionBefore_exists_covariation_of_isContinuousLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P)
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
  obtain ⟨h0, σ, hσ, h⟩ := hY
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  obtain ⟨_, _⟩ := Kallenberg.t2Space_and_secondCountableTopology_of_isSmoothEmbedding I hφ
  -- the drift at a fixed stop
  let U : ℕ → C^∞⟮I, S; ℝ⟯ → ℝ≥0 → Ω → ℝ := fun k f t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ mvfderiv I f (stoppedProcess Y (σ k) s ω)
      (tangentialCorrection I φ (stoppedProcess Y (σ k) s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
    (stoppedProcess (K i j) (σ k)) t ω
  have hS : ∀ k, IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ k)) ∧ ∀ (f : C^∞⟮I, S; ℝ⟯) (V : ℝ≥0 → Ω → ℝ),
      IsConnectionDriftProcess D 𝓕 P (stoppedProcess Y (σ k)) f V → Indistinguishable P V fun t ω ↦ 1 / 2 * U k f t ω := by
    intro k
    obtain ⟨J, hj, hr⟩ := h k
    have hr' : ∀ i, Indistinguishable P (fun t ω ↦ φ (stoppedProcess Y (σ k) t ω) i)
        fun t ω ↦ φ (stoppedProcess Y (σ k) 0 ω) i + ∑ j, J i j t ω := by
      simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr
    have hs : IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ k)) := by
      refine ProjectedProcess.atStop (X := stoppedProcess X (σ k)) (J := J) h𝓕 hφ ?_ hj hr'
      simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0
    exact ⟨hs, fun f V hV ↦ ProjectionCorrection.drift_identity_of_isContinuousLocalMartingale (X := stoppedProcess X (σ k)) h𝓕 hφ hs
      (fun i ↦ isContinuousLocalMartingale_stoppedProcess h𝓕 ((Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hX i) (hσ.isStoppingTime k))
      (fun i j ↦ IsSemimartingaleCovariation.stoppedProcess h𝓕 (hK i j) (hσ.isStoppingTime k)) hj hr' hD hV⟩
  have h1 : ∀ (k : ℕ) (f : C^∞⟮I, S; ℝ⟯), ∃ V : ℝ≥0 → Ω → ℝ,
      IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ k)) (fun x ↦ D.hessian f x) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦
        f (stoppedProcess Y (σ k) t ω) - V t ω / 2 - 1 / 2 * U k f t ω := by
    intro k f
    obtain ⟨B, hB⟩ := ((exists_isConnectionDriftProcess_and_unique h𝓕 D (hS k).1).1 f).1
    obtain ⟨V, hV, hM⟩ := hB.exists_covariation
    refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM ?_⟩
    filter_upwards [(hS k).2 f B hB] with ω hω t
    rw [hω t]
  refine ⟨⟨σ, hσ, h1⟩, ?_⟩
  -- the martingale property at a fixed stop
  have h2 : ∀ k, IsConnectionMartingale D 𝓕 P (stoppedProcess Y (σ k)) ↔ ∀ f, Indistinguishable P (U k f) fun _ _ ↦ 0 := by
    refine fun k ↦ ⟨fun hM f ↦ ?_, fun hU ↦ ⟨(hS k).1, fun f ↦ ?_⟩⟩
    · filter_upwards [(hS k).2 f _ ((exists_isConnectionDriftProcess_and_unique h𝓕 D (hS k).1).2.1 hM f)] with ω hω t
      have := hω t
      linarith
    · obtain ⟨V, hV, hM⟩ := h1 k f
      refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM ?_⟩
      filter_upwards [hU f] with ω hω t
      rw [hω t, mul_zero, sub_zero]
  -- the stopped sums are the stops of one sum
  let G : C^∞⟮I, S; ℝ⟯ → ℝ≥0 → Ω → ℝ := fun f t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
    (fun s ω ↦ mvfderiv I f (Y s ω) (tangentialCorrection I φ (Y s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) (K i j) t ω
  have h3 : ∀ k f, Indistinguishable P (U k f) (stoppedProcess (G f) (σ k)) := by
    intro k f
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ BeforeCriterion.integral_stop
      (StochasticEquations.IsSemimartingaleCovariation.continuous (hK i j))
      (StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK i j))
      (fun s ω ↦ mvfderiv I f (Y s ω) (tangentialCorrection I φ (Y s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) (σ k)] with ω hω t
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hω i j t
  rw [BeforeCriterion.changeStops h𝓕 hσ, forall_congr' h2, forall_comm]
  refine forall_congr' fun f ↦ Iff.trans (forall_congr' fun k ↦ ⟨fun hU ↦ (h3 k f).symm.trans hU, fun hU ↦ (h3 k f).trans hU⟩)
    (forall_stoppedProcess_eq_zero_iff (G := G f) hσ fun ω ↦ ?_)
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ pathIntegral_zero_time _ _

end Projection

end Kallenberg.Internal.StochasticGeometry
