/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.DynkinConverse
public import Kallenberg.Internal.StochasticGeometry.SmoothDiffusion
public import Kallenberg.Internal.StochasticGeometry.FiberEvaluation
public import Kallenberg.Internal.StochasticGeometry.InfiniteLifetime
import Kallenberg.StochasticGeometry.ConnectionChecks
import Kallenberg.Internal.StochasticGeometry.RateProblem
import Kallenberg.Internal.StochasticGeometry.DenseJets
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
-- `import all` for the private `lintegral_drift_lt_top_of_continuous`
import all Kallenberg.Internal.StochasticGeometry.CubicEntrance

/-! # Auxiliary results: Drift-free martingale characterization

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianGenerators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section RateEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- The Borel σ-field of the manifold, for this file only. -/
local instance rateEquivalenceMeasurableSpace : MeasurableSpace S := borel S
local instance rateEquivalenceBorelSpace : BorelSpace S := ⟨rfl⟩

open Kallenberg.Internal.StochasticCalculus

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The differential operator of a tensor field on the zero vector field is `½ ⟨c, ∇f⟩`. -/
private lemma denseJets_op_zero (D : HessianConnection I S)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (f : C^∞⟮I, S; ℝ⟯) :
    DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c f =
      fun x ↦ 1 / 2 * c x (D.hessian f x) := by
  funext x
  simp [DenseJets.op]

section Probability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsProbabilityMeasure P] in
/-- Transport of a manifold semimartingale along an indistinguishable process with almost surely
continuous paths. -/
private lemma isManifoldSemimartingale_congr (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXY : Indistinguishable P X Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    IsManifoldSemimartingale I 𝓕 P Y := by
  refine ⟨hYc, fun f ↦ ?_⟩
  obtain ⟨M, A, hdec⟩ := hX.isContinuousSemimartingale f
  have hfXY : Indistinguishable P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (Y t ω)) :=
    hXY.mono fun ω hω t ↦ congrArg (fun x ↦ f x) (hω t)
  exact ⟨M, A, IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec hfXY
    (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsProbabilityMeasure P] in
/-- Transport of a manifold covariation along indistinguishable processes, keeping the same bracket
process. -/
private lemma isManifoldCovariation_congr_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXY : Indistinguishable P X Y)
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P Y b V) :
    IsManifoldCovariation I 𝓕 P X b V := by
  refine ⟨hX, hV.adapted, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation, fun N k a f g C hb hCX ↦ ?_⟩
  have hCY : ∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (Y t ω)) (fun t ω ↦ g i (Y t ω)) (C i) :=
    fun i ↦ Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓕 (hCX i)
      (hXY.mono fun ω hω t ↦ congrArg (fun x ↦ f i x) (hω t))
      (hXY.mono fun ω hω t ↦ congrArg (fun x ↦ g i x) (hω t))
      (Indistinguishable.refl P (C i))
  have hVY := hV.integral_eq N k a f g C hb hCY
  filter_upwards [hVY, hXY] with ω hω hXYω t
  have hk : finiteVariationIntegral (fun s ω ↦ k (X s ω)) V t ω =
      finiteVariationIntegral (fun s ω ↦ k (Y s ω)) V t ω := by
    simp only [finiteVariationIntegral]
    exact pathIntegral_congr (fun s ↦ V s ω) fun s _ _ ↦ congrArg (fun x ↦ k x) (hXYω s)
  have hsum : (fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω) t ω =
      (fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (Y s ω)) (C i) t ω) t ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finiteVariationIntegral]
    exact pathIntegral_congr (fun s ↦ C i s ω) fun s _ _ ↦ congrArg (fun x ↦ a i x) (hXYω s)
  calc finiteVariationIntegral (fun s ω ↦ k (X s ω)) V t ω
      = finiteVariationIntegral (fun s ω ↦ k (Y s ω)) V t ω := hk
    _ = (fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (Y s ω)) (C i) t ω) t ω := hω t
    _ = (fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω) t ω := hsum.symm

omit [BoundarylessManifold I S] in
/-- If a process satisfies condition (i) for an operator `L`, its version with all paths continuous
solves the local martingale problem for the representing tensor field. -/
private lemma exists_continuous_rate_solution (h𝓕 : 𝓕.IsCompleteFor P)
    {D : HessianConnection I S} {L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c)
    (hcsymm : ∀ x, ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → c x b' = c x b)
    (hrep : ∀ (b : SmoothBilinearForm I S) (x : S), L b x = c x (b x))
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hP1 : ∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal) :
    ∃ Y : ℝ≥0 → Ω → S,
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      Adapted 𝓕 Y ∧
      IsManifoldSemimartingale I 𝓕 P Y ∧
      Indistinguishable P X Y ∧
      IsRateMartingaleProblemSolution D 𝓕 P Y (fun t ω ↦ (0 : TangentSpace I (Y t ω))) (fun t ω ↦ c (Y t ω)) := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  let x₀ : S := X 0 ω₀
  let G : Set Ω := {ω | Continuous fun t : ℝ≥0 ↦ X t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by simpa [G] using hX.continuous
  have hGcompl : P Gᶜ = 0 := ae_iff.1 hGae
  have hGmeas (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    simpa using (h𝓕.measurableSet_of_null t Gᶜ hGcompl).compl
  let Y : ℝ≥0 → Ω → S := fun t ω ↦ if ω ∈ G then X t ω else x₀
  have hXY : Indistinguishable P X Y := by
    filter_upwards [hGae] with ω hω t
    simp [Y, hω]
  have hYcont (ω : Ω) : Continuous fun t : ℝ≥0 ↦ Y t ω := by
    by_cases hω : ω ∈ G
    · have hXc : Continuous fun t : ℝ≥0 ↦ X t ω := by simpa [G] using hω
      simpa [Y, hω] using hXc
    · simpa [Y, hω] using continuous_const
  have hYad : Adapted 𝓕 Y := by
    intro t
    have hXad : Adapted 𝓕 X := Kallenberg.IsManifoldSemimartingale.adapted hX
    exact Measurable.ite (hGmeas t) (hXad t) measurable_const
  have hYsm : IsManifoldSemimartingale I 𝓕 P Y :=
    isManifoldSemimartingale_congr h𝓕 hX hXY (.of_forall hYcont)
  refine ⟨Y, hYcont, hYad, hYsm, hXY, ?_⟩
  refine
    { isManifoldSemimartingale := hYsm
      symm := ?_
      isStronglyProgressive_drift := ?_
      isStronglyProgressive_diffusion := ?_
      lintegral_drift_lt_top := ?_
      lintegral_diffusion_lt_top := ?_
      isContinuousLocalMartingale := ?_ }
  · intro t ω b b' h
    exact hcsymm (Y t ω) b b' h
  · intro f
    have hzero : (fun t ω ↦ mvfderiv I f (Y t ω) (0 : TangentSpace I (Y t ω))) =
        fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      exact map_zero _
    rw [hzero]
    exact isStronglyProgressive_const 𝓕 (0 : ℝ)
  · intro b
    have had : Adapted 𝓕 (fun t ω ↦ c (Y t ω) (b (Y t ω))) := fun t ↦
      (hc b).continuous.measurable.comp (hYad t)
    exact had.stronglyAdapted.isStronglyProgressive_of_continuous fun ω ↦
      (hc b).continuous.comp (hYcont ω)
  · intro f
    refine .of_forall fun ω t ↦ ?_
    simp
  · intro b
    refine .of_forall fun ω t ↦ ?_
    exact lintegral_drift_lt_top_of_continuous ((hc b).continuous.comp (hYcont ω)) t
  · intro f
    have hXclm := hP1 f
    let MX : ℝ≥0 → Ω → ℝ := fun t ω ↦
      f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal
    let MY : ℝ≥0 → Ω → ℝ := fun t ω ↦
      f (Y t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (Y s ω) ∂lebesgueNNReal
    have hMY : IsContinuousLocalMartingale 𝓕 P MY := by
      refine IsContinuousLocalMartingale.congr h𝓕 hXclm ?_
      filter_upwards [hXY] with ω hω t
      have hint : (∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal) =
          ∫ s in Set.Ioc 0 t, L (D.hessian f) (Y s ω) ∂lebesgueNNReal := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        rw [hω s]
      simp only [MY]
      rw [hω t, hint]
    have hMY_eq : MY = fun t ω ↦
        f (Y t ω) - ∫ s in Set.Ioc 0 t,
          (1 / 2 * c (Y s ω) (D.hessian f (Y s ω)) +
            mvfderiv I f (Y s ω) (0 : TangentSpace I (Y s ω))) ∂lebesgueNNReal := by
      funext t ω
      have h1 : (∫ s in Set.Ioc 0 t,
          (1 / 2 * c (Y s ω) (D.hessian f (Y s ω)) +
            mvfderiv I f (Y s ω) (0 : TangentSpace I (Y s ω))) ∂lebesgueNNReal) =
          ∫ s in Set.Ioc 0 t, (1 / 2 * L (D.hessian f) (Y s ω)) ∂lebesgueNNReal := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        rw [map_zero, add_zero, hrep (D.hessian f) (Y s ω)]
      simp only [MY]
      rw [h1, integral_const_mul]
    simpa [hMY_eq] using hMY

/-- A process indistinguishable from a version of `b[X]` is itself a version of `b[X]`. -/
private lemma isManifoldCovariation_congr_bracket (h𝓕 : 𝓕.IsCompleteFor P) [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X)
    {b : SmoothBilinearForm I S}
    {V W : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V)
    (hVW : Indistinguishable P V W) :
    IsManifoldCovariation I 𝓕 P X b W := by
  have hWad : Adapted 𝓕 W :=
    (stronglyAdapted_of_indistinguishable h𝓕 hV.adapted.stronglyAdapted hVW).adapted
  obtain ⟨-, huniq⟩ := exists_isManifoldCovariation_and_unique h𝓕 hX b
  exact (huniq V W hV).2 ⟨hWad, hVW.symm⟩

/-- [kallenberg2021], Theorem 35.19: for a smooth rate operator `L`, the three characterizations of
a semimartingale satisfying the corresponding martingale problem are equivalent. -/
theorem IsRateOperator_isConnectionMartingale_tfae [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    {L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯} (hL : IsRateOperator L) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) :
    [∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
        f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal,
      IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal,
      ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
        HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * L (D.hessian f) x) ∧
        IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)].TFAE := by
  classical
  obtain ⟨c, ⟨hc, hcsymm, hcn, hrep⟩, -⟩ :=
    (isRateOperator_iff_existsUnique (I := I) (S := S) L).1 hL
  let p1 : Prop := ∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
    f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal
  let p2 : Prop := IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
    IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal
  let p3 : Prop := ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
    HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * L (D.hessian f) x) ∧
    IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)
  change List.TFAE [p1, p2, p3]
  have h12 : p1 → p2 := by
    intro hP1
    obtain ⟨Y, hYcont, hYad, hYsm, hXY, hYsol⟩ :=
      exists_continuous_rate_solution h𝓕 hc hcsymm hrep hX hP1
    have hcovX : ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal := by
      intro b
      have hVY : IsManifoldCovariation I 𝓕 P Y (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, c (Y s ω) (b (Y s ω)) ∂lebesgueNNReal :=
        RateProblem.isManifoldCovariation h𝓕 hYsol b
      have hV1 : IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, c (Y s ω) (b (Y s ω)) ∂lebesgueNNReal :=
        isManifoldCovariation_congr_of_indistinguishable h𝓕 hX hXY hVY
      have hVW : Indistinguishable P
          (fun t ω ↦ ∫ s in Set.Ioc 0 t, c (Y s ω) (b (Y s ω)) ∂lebesgueNNReal)
          (fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal) := by
        filter_upwards [hXY] with ω hω t
        have h1 : (∫ s in Set.Ioc 0 t, c (Y s ω) (b (Y s ω)) ∂lebesgueNNReal) =
            ∫ s in Set.Ioc 0 t, c (X s ω) (b (X s ω)) ∂lebesgueNNReal := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [hω s]
        have h2 : (∫ s in Set.Ioc 0 t, c (X s ω) (b (X s ω)) ∂lebesgueNNReal) =
            ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          exact (hrep b (X s ω)).symm
        exact h1.trans h2
      exact isManifoldCovariation_congr_bracket h𝓕 hX hV1 hVW
    refine ⟨⟨hX, fun f ↦ ?_⟩, hcovX⟩
    have hV := hcovX (D.hessian f)
    refine ⟨fun t ω ↦ ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal, hV, ?_⟩
    refine IsContinuousLocalMartingale.congr h𝓕 (hP1 f) ?_
    filter_upwards with ω t
    ring
  have h21 : p2 → p1 := by
    rintro ⟨hII, hcov⟩ f
    obtain ⟨V, hV, hM⟩ := hII.exists_covariation f
    let V' : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal
    have hV' : IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V' := hcov (D.hessian f)
    obtain ⟨-, huniq⟩ := exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)
    have hV'V : Indistinguishable P V' V := ((huniq V V' hV).1 hV').2
    have hM' : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V' t ω / 2 := by
      refine IsContinuousLocalMartingale.congr h𝓕 hM ?_
      filter_upwards [hV'V] with ω hω t
      rw [hω t]
    refine IsContinuousLocalMartingale.congr h𝓕 hM' ?_
    filter_upwards with ω t
    simp only [V']
    ring
  have h13 : p1 → p3 := by
    intro hP1
    obtain ⟨Y, hYcont, hYad, hYsm, hXY, hYsol⟩ :=
      exists_continuous_rate_solution h𝓕 hc hcsymm hrep hX hP1
    have hMax : IsMaximalRateSolution D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c 𝓕 P
        (fun _ ↦ ⊤) Y :=
      (isMaximalRateSolution_top_iff h𝓕
        hYsol.isStronglyProgressive_drift hYsol.isStronglyProgressive_diffusion).2 hYsol
    obtain ⟨κ, hκ, hG, -, hMaxToDiff, -⟩ :=
      exists_isDiffusionFamily_of_smooth_rates D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) hc hcn
    have hDiffY : IsDiffusion κ 𝓕 P (fun t ω ↦ (Y t ω : OnePoint S)) := by
      have h := hMaxToDiff Ω m P 𝓕 h𝓕 (fun _ ↦ ⊤) Y hMax
      simpa [Kallenberg.killedProcess_top] using h
    have hDiffX : IsDiffusion κ 𝓕 P (fun t ω ↦ (X t ω : OnePoint S)) :=
      SmoothDiffusion.isDiffusion_congr h𝓕 hDiffY (by
        filter_upwards [hXY] with ω hω t
        exact congrArg (fun x : S ↦ (x : OnePoint S)) (hω t).symm)
    refine ⟨κ, hκ, ?_, hDiffX⟩
    have hGop : HasSmoothGenerator I κ
        (DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c) := hG
    have hop : DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c =
        fun f x ↦ 1 / 2 * L (D.hessian f) x := by
      funext f x
      rw [denseJets_op_zero]
      rw [hrep (D.hessian f) x]
    rwa [hop] at hGop
  have h31 : p3 → p1 := by
    rintro ⟨κ, hκ, hG, hDiff⟩ f
    have hop : DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c =
        fun f x ↦ 1 / 2 * L (D.hessian f) x := by
      funext f x
      rw [denseJets_op_zero]
      rw [hrep (D.hessian f) x]
    have hG' : HasSmoothGenerator I κ
        (DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c) := by
      rw [hop]
      exact hG
    have hloc := DynkinConverse.local_test h𝓕 D
      (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c hc hκ hG' hX hDiff f
    have heq : (fun t ω ↦ f (X t ω) -
        ∫ r in Set.Ioc 0 t,
          DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) c f (X r ω) ∂lebesgueNNReal) =
        fun t ω ↦ f (X t ω) -
          1 / 2 * ∫ r in Set.Ioc 0 t, L (D.hessian f) (X r ω) ∂lebesgueNNReal := by
      funext t ω
      simp only [hop]
      rw [integral_const_mul]
    rw [← heq]
    exact hloc
  refine List.tfae_of_forall (b := p1) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨h21, h12⟩
  · exact ⟨h31, h13⟩

end Probability

end RateEquivalence

end Kallenberg.Internal.StochasticGeometry
