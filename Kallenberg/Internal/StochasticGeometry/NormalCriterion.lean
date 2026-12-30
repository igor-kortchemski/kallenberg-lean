/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticGeometry.AmbientDrift
-- opened for the private lemma `mvfderiv_coord`
import all Kallenberg.Internal.StochasticGeometry.AmbientDrift
public import Kallenberg.Internal.StochasticGeometry.ClockDensity
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
-- opened for the private lemma `tangentialProjection_eq_zero`
import all Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
import Kallenberg.Internal.StochasticGeometry.TangentDrift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Normal drift and the induced connection

A semimartingale in a submanifold of `ℝ^n` is a martingale for the induced connection if and only if
its drift in `ℝ^n` is normal. See `Kallenberg.StochasticGeometry.InducedConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Integrals of bounded functions along a clock -/

section Paths

/-- A bounded Borel function is integrable on `(0, t]` for a continuous nondecreasing path. -/
private lemma integrableOn_clock {h c : ℝ≥0 → ℝ} {K : ℝ} (hc : Continuous c) (hm : Monotone c) (hh : Measurable h) (hK : ∀ s, |h s| ≤ K) (t : ℝ≥0) :
    IntegrableOn h (Set.Ioc 0 t) (pathVariationMeasure c) :=
  Kallenberg.Internal.Semimartingales.integrableOn_pathVariationMeasure_of_bound (locallyBoundedVariationOn_of_monotone hm) hc.isRightContinuous hh fun s _ _ ↦ hK s

/-- The sum of the integrals of continuous functions `a i` along the paths `h i · c`, for bounded
Borel functions `h i`, is the integral of `∑ i, a i h i` along `c`. -/
private lemma sum_pathIntegral {n : ℕ} {a h : Fin n → ℝ≥0 → ℝ} {c : ℝ≥0 → ℝ} {K : ℝ} (hc : Continuous c) (hm : Monotone c) (ha : ∀ i, Continuous (a i))
    (hh : ∀ i, Measurable (h i)) (hK : ∀ i s, |h i s| ≤ K) (t : ℝ≥0) :
    ∑ i, pathIntegral (a i) (pathIntegral (h i) c) t = pathIntegral (fun s ↦ ∑ i, a i s * h i s) c t := by
  have hv := locallyBoundedVariationOn_of_monotone hm
  have hi : ∀ i t, IntegrableOn (h i) (Set.Ioc 0 t) (pathVariationMeasure c) := fun i ↦ integrableOn_clock hc hm (hh i) (hK i)
  have hai : ∀ i, IntegrableOn (fun s ↦ a i s * h i s) (Set.Ioc 0 t) (pathVariationMeasure c) := fun i ↦
    IntegrableOn.continuousOn_mul_of_subset (ha i).continuousOn (hi i t) isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  rw [pathIntegral_finset_sum _ hv hc.isRightContinuous fun i _ ↦ hai i]
  exact Finset.sum_congr rfl fun i _ ↦ pathIntegral_pathIntegral hv hc.isRightContinuous (hi i) (hai i)

end Paths

/-! ### The intrinsic drift for a drift with a bounded density -/

section Formula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}

variable [IsManifold I ∞ S] [BoundarylessManifold I S] [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → S} {D : HessianConnection I S}

/-- If the drift of `φ(X)` in `ℝ^n` is `Z · C`, for a bounded measurable process `Z` in `ℝ^n` and a
continuous nondecreasing process `C`, then the drift process of `f` for the induced connection is
`df(Π Z)(X) · C`. -/
private lemma drift_eq (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hD : D.IsInducedBy φ)
    {M A : Fin n → ℝ≥0 → Ω → ℝ} (hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ φ (X t ω) i) (M i) (A i))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {C : ℝ≥0 → Ω → ℝ} {K : ℝ} (hZ : ∀ i ω, Measurable fun s ↦ Z s ω i) (hK : ∀ i s ω, |Z s ω i| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) (hm : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω)
    (hA : ∀ i, Indistinguishable P (A i) (finiteVariationIntegral (fun s ω ↦ Z s ω i) C))
    {f : C^∞⟮I, S; ℝ⟯} {V : ℝ≥0 → Ω → ℝ} (hf : IsConnectionDriftProcess D 𝓕 P X f V) :
    Indistinguishable P V
      (finiteVariationIntegral (fun s ω ↦ mvfderiv I f (X s ω) (tangentialProjection I φ (X s ω) (Z s ω))) C) := by
  have ha : ∀ i, Continuous fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)) := fun i ↦
    ((ImmersionJet.smooth hφ.isImmersion f).clm_apply (contMDiff_const (c := EuclideanSpace.single i (1 : ℝ)))).continuous
  filter_upwards [AmbientDrift.formula h𝓕 hφ hD hd hf, ae_all_iff.2 hA, hc, hm, hf.isManifoldSemimartingale.continuous] with ω h1 h2 h3 h4 h5 t
  have h6 : ∀ i, (fun s ↦ A i s ω) = pathIntegral (fun s ↦ Z s ω i) fun s ↦ C s ω := fun i ↦ funext (h2 i)
  rw [h1 t]
  simp only [finiteVariationIntegral, h6]
  refine (sum_pathIntegral h3 h4 (fun i ↦ (ha i).comp h5) (fun i ↦ hZ i ω) (fun i s ↦ hK i s ω) t).trans ?_
  simp only [Function.comp_apply, ← TangentDrift.mvfderiv_tangentialProjection_eq_sum]

end Formula

/-! ### The criterion -/

section InducedConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → S}

section Directions

variable [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → S} {D : HessianConnection I S}

/-- The coordinate `i` of the map `φ`, as a smooth function. -/
private noncomputable def coordinate (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (i : Fin n) : C^∞⟮I, S; ℝ⟯ :=
  ⟨fun x ↦ φ x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hφ.contMDiff⟩

/-- The entry `(i, j)` of the matrix of the projection onto the tangent space, as a smooth function.
-/
private noncomputable def entry (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (i j : Fin n) : C^∞⟮I, S; ℝ⟯ :=
  ⟨fun x ↦ tangentProjectionMatrix I φ x i j, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp
    ((SmoothProjection.smooth hφ.isImmersion).clm_apply (contMDiff_const (c := EuclideanSpace.single j (1 : ℝ))))⟩

/-- A semimartingale whose drift in `ℝ^n` is normal is a martingale for the induced connection.
Neither the density nor the clock is adapted here. -/
private lemma isConnectionMartingale_of_isNormalDrift (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hD : D.IsInducedBy φ) (hX : IsManifoldSemimartingale I 𝓕 P X) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsNormalDrift I φ 𝓕 P X Z C) : IsConnectionMartingale D 𝓕 P X := by
  obtain ⟨K, hK⟩ := hZ.bounded
  have hK' : ∀ i s ω, |Z s ω i| ≤ K := fun i s ω ↦ (PiLp.norm_apply_le (Z s ω) i).trans (hK s ω)
  have hZm : ∀ i ω, Measurable fun s ↦ Z s ω i := fun i ω ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hZ.measurable.comp measurable_prodMk_right)
  have hint : ∀ᵐ ω ∂P, ∀ i t, IntegrableOn (fun s ↦ Z s ω i) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ C s ω) := by
    filter_upwards [hZ.continuous, hZ.monotone] with ω h1 h2 i
    exact integrableOn_clock h1 h2 (hZm i ω) fun s ↦ hK' i s ω
  have hφX : ∀ i, Adapted 𝓕 fun t ω ↦ φ (X t ω) i := fun i ↦
    IsContinuousSemimartingale.adapted (hX.isContinuousSemimartingale (coordinate hφ i))
  have hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ φ (X t ω) i)
      (fun t ω ↦ φ (X t ω) i - finiteVariationIntegral (fun s ω ↦ Z s ω i) C t ω) (finiteVariationIntegral (fun s ω ↦ Z s ω i) C) := by
    intro i
    refine ⟨hφX i, hZ.isContinuousLocalMartingale i, fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (hφX i t).sub ((hZ.isContinuousLocalMartingale i).stronglyAdapted t).measurable
      refine Eq.mp (congrArg _ (funext fun ω ↦ ?_)) h1
      exact sub_sub_cancel _ _
    · filter_upwards [hZ.continuous, hZ.monotone, hint] with ω h1 h2 h3
      exact continuous_pathIntegral (locallyBoundedVariationOn_of_monotone h2) h1 (h3 i)
    · exact .of_forall fun ω ↦ pathIntegral_zero_time _ _
    · filter_upwards [hZ.continuous, hZ.monotone, hint] with ω h1 h2 h3
      exact locallyBoundedVariationOn_pathIntegral (locallyBoundedVariationOn_of_monotone h2) h1.isRightContinuous (h3 i)
    · exact .of_forall fun ω t ↦ (sub_add_cancel _ _).symm
  refine ⟨hX, fun f ↦ ?_⟩
  obtain ⟨V, hV⟩ := ((exists_isConnectionDriftProcess_and_unique h𝓕 D hX).1 f).1
  obtain ⟨W, hW, hWm⟩ := hV.exists_covariation
  refine ⟨W, hW, IsContinuousLocalMartingale.congr h𝓕 hWm ?_⟩
  filter_upwards [drift_eq h𝓕 hφ hD hd hZm hK' hZ.continuous hZ.monotone (fun _ ↦ .of_forall fun _ _ ↦ rfl) hV] with ω hω t
  have h0 : ∀ s, mvfderiv I f (X s ω) (tangentialProjection I φ (X s ω) (Z s ω)) = 0 := fun s ↦ by
    rw [tangentialProjection_eq_zero hφ.isImmersion _ (hZ.orthogonal s ω), map_zero]
  have h1 : V t ω = 0 := by
    rw [hω t]
    simp only [finiteVariationIntegral, h0]
    simp [pathIntegral]
  rw [h1, sub_zero]

/-- A martingale for the induced connection has a normal drift in `ℝ^n`, with a progressive density
and an adapted clock that starts at `0`. -/
private lemma exists_isNormalDrift (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    (hD : D.IsInducedBy φ) (hX : IsConnectionMartingale D 𝓕 P X) :
    ∃ (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (C : ℝ≥0 → Ω → ℝ),
      IsNormalDrift I φ 𝓕 P X Z C ∧ IsStronglyProgressive 𝓕 Z ∧ Adapted 𝓕 C ∧ ∀ ω, C 0 ω = 0 := by
  classical
  have hXs := hX.isManifoldSemimartingale
  choose M A hd using fun i ↦ hXs.isContinuousSemimartingale (coordinate hφ i)
  obtain ⟨C, h, hCa, hCc, hCm, hC0, hhp, hh1, hAh⟩ := ClockDensity.clock h𝓕 A (fun i ↦ (hd i).adapted_variation)
    (fun i ↦ (hd i).continuous_variation) (fun i ↦ (hd i).hasLocallyFiniteVariation) fun i ↦ (hd i).zero_variation
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ WithLp.toLp 2 fun i ↦ h i t ω
  have hY : ∀ t ω, ‖Y t ω‖ ≤ √n := fun t ω ↦ by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff₀ (norm_nonneg _)).2 (hh1 i t ω)).trans ?_)
    simp
  -- the paths that are continuous
  let G : Set Ω := {ω | Continuous fun t ↦ X t ω}
  have hG : ∀ t, MeasurableSet[𝓕 t] G := fun t ↦ by
    have h1 := h𝓕.measurableSet_of_null t Gᶜ (ae_iff.1 hXs.continuous)
    simpa only [compl_compl] using h1.compl
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    if ω ∈ G then Y t ω - (embeddedTangentSpace I φ (X t ω)).starProjection (Y t ω) else 0
  have hZ : ∀ t ω, ‖Z t ω‖ ≤ √n + √n := fun t ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [Z, ite_eq_left hω]
      exact (norm_sub_le _ _).trans (add_le_add (hY t ω) ((Submodule.norm_starProjection_apply_le _ _).trans (hY t ω)))
    · simp only [Z, ite_eq_right hω, norm_zero]
      positivity
  have hZi : ∀ i s ω, |Z s ω i| ≤ √n + √n := fun i s ω ↦ (PiLp.norm_apply_le (Z s ω) i).trans (hZ s ω)
  -- progressivity, for each coordinate
  have hq : ∀ i j, IsStronglyProgressive 𝓕 fun t ω ↦ if ω ∈ G then tangentProjectionMatrix I φ (X t ω) i j else 0 := by
    intro i j
    refine isStronglyProgressive_of_isRightContinuous (fun t ↦ ?_) fun ω ↦ ?_
    · exact (Measurable.ite (hG t) (IsContinuousSemimartingale.adapted (hXs.isContinuousSemimartingale (entry hφ i j)) t)
        measurable_const).stronglyMeasurable
    · by_cases hω : ω ∈ G
      · simp only [ite_eq_left hω]
        exact ((entry hφ i j).contMDiff.continuous.comp hω).isRightContinuous
      · simp only [ite_eq_right hω]
        exact continuous_const.isRightContinuous
  have hg : IsStronglyProgressive 𝓕 fun (_ : ℝ≥0) ω ↦ if ω ∈ G then (1 : ℝ) else 0 :=
    isStronglyProgressive_of_isRightContinuous
      (fun t ↦ (Measurable.ite (hG t) measurable_const measurable_const).stronglyMeasurable) fun _ ↦ continuous_const.isRightContinuous
  have hZc : ∀ i t ω, Z t ω i = (if ω ∈ G then (1 : ℝ) else 0) * h i t ω -
      ∑ j, (if ω ∈ G then tangentProjectionMatrix I φ (X t ω) i j else 0) * h j t ω := by
    intro i t ω
    by_cases hω : ω ∈ G
    · simp only [Z, ite_eq_left hω, one_mul, PiLp.sub_apply]
      rw [← TangentLift.sum_tangentProjectionMatrix_mul]
    · simp [Z, ite_eq_right hω]
  have hZp : ∀ i, IsStronglyProgressive 𝓕 fun t ω ↦ Z t ω i := by
    intro i t
    simp only [hZc]
    exact ((hg t).mul (hhp i t)).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hq i j t).mul (hhp j t))
  have hZm : Measurable (Function.uncurry Z) := by
    have h1 : Measurable fun p : ℝ≥0 × Ω ↦ WithLp.ofLp (Z p.1 p.2) :=
      Measurable.of_eval fun i ↦ ProbabilityTheory.IsStronglyProgressive.measurable_uncurry (hZp i)
    exact (WithLp.measurable_toLp 2 _).comp h1
  have hsec : ∀ {v : ℝ≥0 → Ω → ℝ}, IsStronglyProgressive 𝓕 v → ∀ ω, Measurable fun s ↦ v s ω := fun hv ω ↦
    (ProbabilityTheory.IsStronglyProgressive.measurable_uncurry hv).comp measurable_prodMk_right
  refine ⟨Z, C, ⟨.of_forall hCc, .of_forall hCm, fun t ↦ (hCa t).mono (𝓕.le t) le_rfl, hZm, ⟨_, hZ⟩, fun t ω ↦ ?_, fun i ↦ ?_⟩, fun t ↦ ?_, hCa, hC0⟩
  · by_cases hω : ω ∈ G
    · simp only [Z, ite_eq_left hω]
      exact Submodule.sub_starProjection_mem_orthogonal _
    · simp only [Z, ite_eq_right hω]
      exact Submodule.zero_mem _
  · -- the tangential part of the density does not contribute
    have h0 := ((exists_isConnectionDriftProcess_and_unique h𝓕 D hXs).2.1 hX) (coordinate hφ i)
    have h1 := drift_eq h𝓕 hφ hD (Z := Y) hd (fun i ω ↦ hsec (hhp i) ω) hh1 (.of_forall hCc) (.of_forall hCm) hAh h0
    refine IsContinuousLocalMartingale.congr h𝓕 (hd i).isContinuousLocalMartingale ?_
    filter_upwards [h1, hAh i, (hd i).indistinguishable, hXs.continuous] with ω h2 h3 h4 hω t
    have h5 : ∀ s, mvfderiv I (coordinate hφ i) (X s ω) (tangentialProjection I φ (X s ω) (Y s ω)) = h i s ω - Z s ω i := fun s ↦ by
      have h6 : mvfderiv I (coordinate hφ i) (X s ω) (tangentialProjection I φ (X s ω) (Y s ω)) =
          (embeddedTangentSpace I φ (X s ω)).starProjection (Y s ω) i :=
        (mvfderiv_coord (hφ.contMDiff.mdifferentiable (by simp) (X s ω)) i _).trans
          (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) ((mvfderiv_tangentialProjection hφ.isImmersion (X s ω)).1 (Y s ω)))
      have h7 : Z s ω = Y s ω - (embeddedTangentSpace I φ (X s ω)).starProjection (Y s ω) := ite_eq_left hω
      rw [h6, h7]
      exact (sub_sub_cancel _ _).symm
    have h8 := h2 t
    simp only [finiteVariationIntegral, h5] at h8
    rw [pathIntegral_sub (locallyBoundedVariationOn_of_monotone (hCm ω)) (hCc ω).isRightContinuous
      (integrableOn_clock (hCc ω) (hCm ω) (hsec (hhp i) ω) (fun s ↦ hh1 i s ω) t)
      (integrableOn_clock (hCc ω) (hCm ω) (hsec (hZp i) ω) (fun s ↦ hZi i s ω) t)] at h8
    have h9 := h3 t
    have h10 : φ (X t ω) i = M i t ω + A i t ω := h4 t
    simp only [finiteVariationIntegral] at h9 ⊢
    linarith
  · refine Measurable.stronglyMeasurable ?_
    let pastMeasurableSpace : MeasurableSpace Ω := 𝓕 t
    exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ (hZp i t).measurable)

end Directions

/-- [kallenberg2021], Theorem 35.8 (ii): a semimartingale in `S` is a martingale for the induced
connection iff its drift in `ℝ^n` is `H · C`, for a nondecreasing continuous process `C` and a
bounded measurable process `H` with `H_t` orthogonal to the tangent space at `X_t`. In this case `C`
can be taken adapted with `C_0 = 0`, and `H` progressive. -/
theorem isConnectionMartingale_iff_exists_isNormalDrift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hπ : IsOrthogonalRetractionOn I φ U π)
    {D : HessianConnection I S} (hD : D.IsInducedByEmbedding φ π) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (IsConnectionMartingale D 𝓕 P X ↔ ∃ H C, IsNormalDrift I φ 𝓕 P X H C) ∧
      (IsConnectionMartingale D 𝓕 P X → ∃ H C, IsNormalDrift I φ 𝓕 P X H C ∧ IsStronglyProgressive 𝓕 H ∧ Adapted 𝓕 C ∧ ∀ᵐ ω ∂P, C 0 ω = 0) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have modelFinite : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (X 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.secondCountableTopology
  have hD' : D.IsInducedBy φ := (HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ D).2 hD
  have key := fun hM : IsConnectionMartingale D 𝓕 P X ↦ exists_isNormalDrift h𝓕 hφ hD' hM
  refine ⟨⟨fun hM ↦ ?_, fun ⟨Z, C, hZ⟩ ↦ isConnectionMartingale_of_isNormalDrift h𝓕 hφ hD' hX hZ⟩, fun hM ↦ ?_⟩
  · obtain ⟨Z, C, hZ, -⟩ := key hM
    exact ⟨Z, C, hZ⟩
  · obtain ⟨Z, C, hZ, hZp, hC, h0⟩ := key hM
    exact ⟨Z, C, hZ, hZp, hC, .of_forall h0⟩

end InducedConnection

end Kallenberg.Internal.StochasticGeometry
