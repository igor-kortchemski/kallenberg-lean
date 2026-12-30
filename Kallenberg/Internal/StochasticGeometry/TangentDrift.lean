/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticGeometry.AmbientDrift
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `euclideanCoord`, `fderiv_euclideanCoord`, `flatConnection_hessian_euclideanCoord`, `mvfderiv_euclideanCoord`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.EmbeddedProcess
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentDiffusion
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.Internal.StochasticGeometry.TestFrames
-- opened for the private lemma `isConnectionDriftProcess_primitive`
import all Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Exact tangential drift rate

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

/-! ### Measurability of products from their symmetrizations -/

/-- If the functions `b i` and the symmetrized products `z i * b j + z j * b i` are measurable, then
so are all the products `z l * b i`, although the functions `z l` themselves need not be measurable
where all the `b i` vanish. -/
theorem TangentDrift.measurable_mul_of_symm {α ι : Type*} [MeasurableSpace α] {z b : ι → α → ℝ} (hb : ∀ i, Measurable (b i))
    (hz : ∀ i j, Measurable fun p ↦ z i p * b j p + z j p * b i p) (l i : ι) : Measurable fun p ↦ z l p * b i p := by
  have h : (fun p ↦ z l p * b i p) = fun p ↦ if b i p = 0 then 0 else
      (z l p * b i p + z i p * b l p) - (z i p * b i p + z i p * b i p) / 2 / b i p * b l p := by
    funext p
    split_ifs with h0
    · rw [h0, mul_zero]
    · field_simp
      ring
  rw [h]
  exact Measurable.ite (hb i (measurableSet_singleton 0)) measurable_const
    ((hz l i).sub ((((hz i i).div_const 2).div (hb i)).mul (hb l)))

/-! ### The drift rate in the Euclidean space, in coordinates -/

section Coordinates

variable {n : ℕ}

/-- The differential of the product of two coordinates. -/
private lemma mvfderiv_euclideanCoord_mul (i j : Fin n) (y u : EuclideanSpace ℝ (Fin n)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanCoordinates.euclideanCoord n i * EuclideanCoordinates.euclideanCoord n j) y u = y i * u j + y j * u i := by
  have hderiv : ∀ i : Fin n, fderiv ℝ (EuclideanCoordinates.euclideanCoord n i) =
      fun _ ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun i ↦ funext fun x ↦ EuclideanCoordinates.fderiv_euclideanCoord i x
  have hd : ∀ i : Fin n, DifferentiableAt ℝ (EuclideanCoordinates.euclideanCoord n i) y :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have h : fderiv ℝ (⇑(EuclideanCoordinates.euclideanCoord n i * EuclideanCoordinates.euclideanCoord n j)) y =
      y i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
      y j • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    refine (fderiv_mul (hd i) (hd j)).trans ?_
    rw [hderiv i, hderiv j]
    rfl
  rw [mvfderiv_eq_fderiv, h]
  rfl

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {Y B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- The coordinates of a drift rate in `ℝ^n` are progressive. -/
theorem TangentDrift.isStronglyProgressive_coord (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P Y B) (i : Fin n) :
    IsStronglyProgressive 𝓕 fun t ω ↦ B t ω i := by
  have h := hB.isStronglyProgressive (EuclideanCoordinates.euclideanCoord n i)
  rwa [show (fun t ω ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanCoordinates.euclideanCoord n i) (Y t ω) (B t ω)) = fun t ω ↦ B t ω i from
    funext fun t ↦ funext fun ω ↦ EuclideanCoordinates.mvfderiv_euclideanCoord i (Y t ω) (B t ω)] at h

/-- The coordinates of a drift rate in `ℝ^n` are almost surely integrable on bounded time intervals.
-/
theorem TangentDrift.integrableOn_coord (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P Y B) :
    ∀ᵐ ω ∂P, ∀ (i : Fin n) (t : ℝ≥0), IntegrableOn (fun s ↦ B s ω i) (Set.Ioc 0 t) lebesgueNNReal := by
  filter_upwards [ae_all_iff.2 fun i ↦ hB.lintegral_lt_top (EuclideanCoordinates.euclideanCoord n i)] with ω hω i t
  refine integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (TangentDrift.isStronglyProgressive_coord hB i) ω) ?_
  have h := hω i t
  rwa [show (fun s ↦ ‖mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanCoordinates.euclideanCoord n i) (Y s ω) (B s ω)‖ₑ) = fun s ↦ ‖B s ω i‖ₑ from
    funext fun s ↦ congrArg _ (EuclideanCoordinates.mvfderiv_euclideanCoord i (Y s ω) (B s ω))] at h

/-- If `B` is a drift rate of `Y` in `ℝ^n`, then the coordinate `i` of `Y` is a continuous
semimartingale whose part of locally finite variation is `∫ B_i ds`. -/
theorem TangentDrift.exists_decomposition [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P Y B) (i : Fin n) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ Y t ω i) M
      fun t ω ↦ ∫ s in Set.Ioc 0 t, B s ω i ∂lebesgueNNReal := by
  have h1 := LocalRates.isConnectionDriftProcess_primitive hB (EuclideanCoordinates.euclideanCoord n i)
  obtain ⟨W, hW, -⟩ := exists_linearMap_isManifoldCovariation h𝓕 hB.isManifoldSemimartingale
  obtain ⟨M, hM⟩ := DriftVersions.decomp h𝓕 h1 (hW _)
  refine ⟨M, ?_⟩
  have h2 : (fun t ω ↦ W ((flatConnection (EuclideanSpace ℝ (Fin n))).hessian (EuclideanCoordinates.euclideanCoord n i)) t ω / 2 +
      ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanCoordinates.euclideanCoord n i) (Y s ω) (B s ω) ∂lebesgueNNReal) =
        fun t ω ↦ ∫ s in Set.Ioc 0 t, B s ω i ∂lebesgueNNReal := by
    funext t ω
    rw [show (flatConnection (EuclideanSpace ℝ (Fin n))).hessian (EuclideanCoordinates.euclideanCoord n i) = 0 from by
      ext1 x
      exact EuclideanCoordinates.flatConnection_hessian_euclideanCoord i x, map_zero]
    refine (congrArg (· + _) (zero_div (2 : ℝ))).trans ((zero_add _).trans ?_)
    exact congrArg (fun q : ℝ≥0 → ℝ ↦ ∫ s in Set.Ioc 0 t, q s ∂lebesgueNNReal) (funext fun s ↦ EuclideanCoordinates.mvfderiv_euclideanCoord i (Y s ω) (B s ω))
  rw [h2] at hM
  exact hM

/-- If `B` is a drift rate of `Y` in `ℝ^n`, then the products `Y_l B_i` are progressive. Nothing is
said about `Y` itself, which need not be progressive. -/
theorem TangentDrift.isStronglyProgressive_mul_coord (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P Y B) (l i : Fin n) :
    IsStronglyProgressive 𝓕 fun t ω ↦ Y t ω l * B t ω i := by
  intro t
  refine Measurable.stronglyMeasurable ?_
  let pastMeasurableSpace : MeasurableSpace Ω := 𝓕 t
  refine TangentDrift.measurable_mul_of_symm (z := fun i (p : Set.Iic t × Ω) ↦ Y p.1 p.2 i) (b := fun i p ↦ B p.1 p.2 i)
    (fun i ↦ (TangentDrift.isStronglyProgressive_coord hB i t).measurable) (fun i j ↦ ?_) l i
  have h1 := (hB.isStronglyProgressive (EuclideanCoordinates.euclideanCoord n i * EuclideanCoordinates.euclideanCoord n j) t).measurable
  exact Eq.mp (congrArg _ (funext fun p ↦ mvfderiv_euclideanCoord_mul i j (Y p.1 p.2) (B p.1 p.2))) h1

end Coordinates

/-! ### The drift in the submanifold -/

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The value of a differential on the tangential projection of `w` is the combination of its values
on the projections of the unit vectors. -/
theorem TangentDrift.mvfderiv_tangentialProjection_eq_sum (f : S → ℝ) (x : S) (w : EuclideanSpace ℝ (Fin n)) :
    mvfderiv I f x (tangentialProjection I φ x w) =
      ∑ i, mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) * w i := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- If `X` is a process in the submanifold with the drift rate `B` in `ℝ^n`, then the tangential
projection of `B` is a local drift of `X` for the induced connection. -/
theorem TangentDrift.lift (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {X : ℝ≥0 → Ω → S} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P (fun t ω ↦ φ (X t ω)) B) :
    IsLocalDrift D 𝓕 P X (fun t ω ↦ tangentialProjection I φ (X t ω) (B t ω)) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (X 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  have hX : IsManifoldSemimartingale I 𝓕 P X := EmbeddedProcess.reflect h𝓕 hφ hB.isManifoldSemimartingale
  let a : C^∞⟮I, S; ℝ⟯ → Fin n → C^∞⟮I, S; ℝ⟯ := fun f i ↦
    ⟨fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)),
      (ImmersionJet.smooth hφ.isImmersion f).clm_apply contMDiff_const⟩
  -- the pairing in coordinates
  have key : ∀ (f : C^∞⟮I, S; ℝ⟯) t ω, mvfderiv I f (X t ω) (tangentialProjection I φ (X t ω) (B t ω)) = ∑ i, a f i (X t ω) * B t ω i :=
    fun f t ω ↦ TangentDrift.mvfderiv_tangentialProjection_eq_sum f (X t ω) (B t ω)
  have hprog : ∀ (g : C^∞⟮I, S; ℝ⟯) (i : Fin n), IsStronglyProgressive 𝓕 fun t ω ↦ g (X t ω) * B t ω i := by
    intro g i t
    refine Measurable.stronglyMeasurable ?_
    let pastMeasurableSpace : MeasurableSpace Ω := 𝓕 t
    exact TangentDiffusion.measurable_mul (X := fun p : Set.Iic t × Ω ↦ X p.1 p.2) (k := fun p ↦ B p.1 p.2 i) hφ.isEmbedding
      (TangentDrift.isStronglyProgressive_coord hB i t).measurable
      (fun l ↦ (TangentDrift.isStronglyProgressive_mul_coord hB l i t).measurable) g.contMDiff.continuous
  have hB1 := TangentDrift.integrableOn_coord hB
  have hint : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ i t, IntegrableOn (fun s ↦ a f i (X s ω) * B s ω i) (Set.Ioc 0 t) lebesgueNNReal := by
    intro f
    filter_upwards [hB1, hX.continuous] with ω h1 h2 i t
    exact IntegrableOn.continuousOn_mul_of_subset ((a f i).contMDiff.continuous.comp h2).continuousOn (h1 i t) isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self
  choose M hM using TangentDrift.exists_decomposition h𝓕 hB
  refine ⟨hX, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · simp only [key]
    intro t
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hprog (a f i) i t
  · simp only [key]
    filter_upwards [hint f] with ω hω t
    exact (integrable_finsetSum _ fun i _ ↦ hω i t).hasFiniteIntegral
  · obtain ⟨V, hV⟩ := ((exists_isConnectionDriftProcess_and_unique h𝓕 D hX).1 f).1
    have hform := AmbientDrift.formula h𝓕 hφ hD hM hV
    obtain ⟨W, hW, hWm⟩ := hV.exists_covariation
    refine ⟨W, hW, IsContinuousLocalMartingale.congr h𝓕 hWm ?_⟩
    filter_upwards [hform, hB1, hint f] with ω h1 h2 h3 t
    have h4 : V t ω = ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (tangentialProjection I φ (X s ω) (B s ω)) ∂lebesgueNNReal := by
      simp only [key]
      rw [h1 t, integral_finsetSum _ fun i _ ↦ h3 i t]
      exact Finset.sum_congr rfl fun i _ ↦ pathIntegral_density (h2 i) (h3 i t)
    rw [h4]

/-- [kallenberg2021], Theorem 35.16 (i): let `X` be a process in the submanifold `S` of `ℝ^n` that
has the drift rate `B` in `ℝ^n`. Then its local drift in `S`, for the induced connection, is the
tangential projection of `B`. -/
theorem IsLocalDrift_isLocalDrift_tangentialProjection (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {X : ℝ≥0 → Ω → S} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P (fun t ω ↦ φ (X t ω)) B) :
    IsLocalDrift D 𝓕 P X (fun t ω ↦ tangentialProjection I φ (X t ω) (B t ω)) ∧
      ∀ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A →
        ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = tangentialProjection I φ (X t ω) (B t ω) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (X 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  have h := TangentDrift.lift h𝓕 hφ hD hB
  exact ⟨h, fun A hA ↦ LocalRates.drift_unique h𝓕 h hA⟩

end Projection

end Kallenberg.Internal.StochasticGeometry
