/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
-- opened for the private lemma `isSemimartingaleCovariation_finset_sum_right`
import all Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
import Kallenberg.Internal.StochasticGeometry.AmbientDrift
-- opened for the private lemma `mvfderiv_eq_sum`
import all Kallenberg.Internal.StochasticGeometry.AmbientDrift
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FormBracket
import Kallenberg.Internal.StochasticGeometry.ImmersionJet
import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
-- opened for the private lemma `covariation_add_left`
import all Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
-- opened for the private lemmas `contMDiff_oneForm_apply` and `mvfderiv_functional_apply`
import all Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Mixed covariations of projections

The mixed covariation formulas for Stratonovich integrals are used in
`Kallenberg.StochasticGeometry.ProjectedCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathVariationMeasure

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Brackets of real processes -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If `Z = ξ + ∑ i, ∫ A i ∘ dY i`, then `[X, Z] = ∑ i, A i · [X, Y i]`, for arbitrary versions of
the integrals and of the covariations on the right. -/
private lemma covariation_of_eq_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Fintype ι] {X Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {Y A J C : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hξ : Measurable[𝓕 0] ξ) (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (Y i) (A i) (J i))
    (hC : ∀ i, IsSemimartingaleCovariation 𝓕 P X (Y i) (C i)) (hZ : Indistinguishable P Z fun t ω ↦ ξ ω + ∑ i, J i t ω) :
    IsSemimartingaleCovariation 𝓕 P X Z fun t ω ↦ ∑ i, finiteVariationIntegral (A i) (C i) t ω :=
  isSemimartingaleCovariation_congr h𝓕
    (isSemimartingaleCovariation_comm.1 <| covariation_add_left h𝓕
      (isSemimartingaleCovariation_comm.1 <| isSemimartingaleCovariation_finset_sum_right h𝓕 Finset.univ hX fun i _ ↦
        FormBracket.covariation_stratonovich h𝓕 hX (hJ i) (hC i)) hξ)
    (Indistinguishable.refl P _) hZ.symm (Indistinguishable.refl P _)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Flattening of a double sum of Stieltjes integrals: if `∑ a, g a (p a i) = q i`, then
`∑ a, g a · ∑ i, p a i · C i = ∑ i, q i · C i`, at all times together outside one null set. -/
private lemma flatten {ι κ : Type*} [Fintype ι] [Fintype κ] {C : ι → ℝ≥0 → Ω → ℝ} {g : κ → ℝ≥0 → Ω → ℝ} {p : κ → ι → ℝ≥0 → Ω → ℝ} {q : ι → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ C i t ω) (hCv : ∀ i, HasLocallyFiniteVariation P (C i))
    (hg : ∀ a, ∀ᵐ ω ∂P, Continuous fun t ↦ g a t ω) (hp : ∀ a i, ∀ᵐ ω ∂P, Continuous fun t ↦ p a i t ω)
    (hq : ∀ i t ω, ∑ a, g a t ω * p a i t ω = q i t ω) :
    Indistinguishable P (fun t ω ↦ ∑ a, finiteVariationIntegral (g a) (fun s ω ↦ ∑ i, finiteVariationIntegral (p a i) (C i) s ω) t ω)
      fun t ω ↦ ∑ i, finiteVariationIntegral (q i) (C i) t ω := by
  filter_upwards [ae_all_iff.2 fun a ↦ FiniteBracket.reduction hC hCv (hp a) (hg a), ae_all_iff.2 hC, ae_all_iff.2 hCv, ae_all_iff.2 hg,
    ae_all_iff.2 fun a ↦ ae_all_iff.2 (hp a)] with ω h1 h2 h3 h4 h5 t
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (pathIntegral_finset_sum (v := fun a s ↦ g a s ω * p a i s ω) Finset.univ (h3 i) (h2 i).isRightContinuous
    fun a _ ↦ ((h4 a).mul (h5 a i)).integrableOn_Ioc).symm.trans ?_
  simp only [hq]
  rfl

end Scalar

/-! ### Differentials of functions on a submanifold -/

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The contraction `∑ a,Π e_a P_{ai} = Π P e_i = Π e_i`, applied to a differential. -/
private lemma sum_mul_tangentProjectionMatrix (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (f : S → ℝ) (x : S) (i : Fin n) :
    ∑ a, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single a 1)) * tangentProjectionMatrix I φ x a i =
      mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) := by
  have hs : mvfderiv I φ x (tangentialProjection I φ x (EuclideanSpace.single i 1)) =
      ∑ a, tangentProjectionMatrix I φ x a i • EuclideanSpace.single a (1 : ℝ) := by
    rw [(mvfderiv_tangentialProjection hφ x).1]
    ext k
    simp [tangentProjectionMatrix, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← (mvfderiv_tangentialProjection hφ x).2 (tangentialProjection I φ x (EuclideanSpace.single i 1)), hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

end Differential

/-! ### The mixed bracket -/

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S} {K : Fin n → Fin n → ℝ≥0 → Ω → ℝ}

/-- The bracket of a smooth function of the projected process `Y` with a coordinate of the driving
process `X`: `[f(Y), X^j] = ∑ i, df(Π e_i)(Y) · [X^i, X^j]`, for arbitrary versions `K i j` of
`[X^i, X^j]`. -/
theorem MixedBracket.mixed (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hY : IsManifoldSemimartingale I 𝓕 P Y)
    (hK : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (K i j))
    {J : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hj : ∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) i j) (J i j))
    (hr : ∀ i, Indistinguishable P (fun t ω ↦ φ (Y t ω) i) (fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω))
    (f : C^∞⟮I, S; ℝ⟯) (j : Fin n) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (Y t ω)) (fun t ω ↦ X t ω j)
      (fun t ω ↦ ∑ i, finiteVariationIntegral
        (fun s ω ↦ mvfderiv I f (Y s ω) (tangentialProjection I φ (Y s ω) (EuclideanSpace.single i 1))) (K i j) t ω) := by
  have hi := hφ.isImmersion
  have hX := (FiniteFisk.semimartingales h𝓕 (hj j j)).1
  let ψ : Fin n → C^∞⟮I, S; ℝ⟯ := fun a ↦ ⟨fun y ↦ φ y a, (EuclideanSpace.proj (𝕜 := ℝ) a).contMDiff.comp hi.contMDiff⟩
  let c : Fin n → C^∞⟮I, S; ℝ⟯ := fun a ↦
    ⟨fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single a (1 : ℝ))),
      (ImmersionJet.smooth hi f).clm_apply contMDiff_const⟩
  have hc : ∀ a x, c a x = mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single a 1)) :=
    fun _ _ ↦ rfl
  -- the bracket of `X^j` with the coordinate `φ^a(Y)`
  have h1 : ∀ a, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω j) (fun t ω ↦ ψ a (Y t ω)) fun t ω ↦
      ∑ i, finiteVariationIntegral (fun t ω ↦ tangentProjectionMatrix I φ (Y t ω) a i) (K i j) t ω := fun a ↦
    covariation_of_eq_sum h𝓕 hX (IsContinuousSemimartingale.adapted (hY.isContinuousSemimartingale (ψ a)) 0) (hj a)
      (fun i ↦ isSemimartingaleCovariation_comm.1 (hK i j)) (hr a)
  -- the increment of `f(Y)` is the sum of the integrals of `df(Π e_a)` against `φ^a(Y)`
  have hf := hY.isContinuousSemimartingale f
  obtain ⟨hex, hun⟩ := indistinguishable_sum_stratonovichIntegral_of_sum_eq h𝓕 hY
  choose G hG using fun a ↦ hex (c a) (ψ a)
  have h2 := hun 1 n (fun _ ↦ 1) (fun _ ↦ f) c ψ (fun x u ↦ by
    simp only [Fin.sum_univ_one, hc]
    exact (one_mul _).trans (mvfderiv_eq_sum hi f x u)) (fun _ t ω ↦ f (Y t ω) - f (Y 0 ω)) G (fun _ ↦ FiskAlgebra.one h𝓕 hf) hG
  have h3 := covariation_of_eq_sum h𝓕 (Z := fun t ω ↦ f (Y t ω)) (ξ := fun ω ↦ f (Y 0 ω)) hX (IsContinuousSemimartingale.adapted hf 0) hG h1 (by
    filter_upwards [h2] with ω hω t
    rw [← hω t]
    simp)
  refine isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_comm.1 h3) (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  exact flatten (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hK i j))
    (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hK i j)) (fun a ↦ FiniteBracket.continuous_comp hY (c a))
    (fun a i ↦ IsContinuousSemimartingale.continuous (FiniteFisk.semimartingales h𝓕 (hj a i)).2.1)
    (fun i t ω ↦ by simp only [hc]; exact sum_mul_tangentProjectionMatrix hi f (Y t ω) i)

end Mixed

end Kallenberg.Internal.StochasticGeometry
