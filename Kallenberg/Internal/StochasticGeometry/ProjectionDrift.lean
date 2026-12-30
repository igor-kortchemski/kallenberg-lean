/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.CorrectedDrift
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
public import Kallenberg.Internal.StochasticGeometry.ProjectionDiffusion
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.StopPatching
public import Kallenberg.Internal.StochasticGeometry.TangentDrift
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.Internal.StochasticGeometry.TensorRates
public import Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Before-lifetime drift density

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

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0}

/-! ### Uniqueness of the drift before a lifetime -/

/-- If `A` is a version of the drift process of `X` for `f`, then `A^τ` is a version of the drift
process of `X^τ`, for every stopping time `τ`. -/
theorem ProjectionDrift.stopDrift (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} {f : C^∞⟮I, S; ℝ⟯}
    {A : ℝ≥0 → Ω → ℝ} (hA : IsConnectionDriftProcess D 𝓕 P X f A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsConnectionDriftProcess D 𝓕 P (stoppedProcess X τ) f (stoppedProcess A τ) := by
  obtain ⟨V, hV, hM⟩ := hA.exists_covariation
  have hVτ := BeforeCriterion.stopBracket h𝓕 hV hτ
  refine ⟨hVτ.isManifoldSemimartingale, ?_, ?_, ?_, ?_, stoppedProcess V τ, hVτ, isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ⟩
  · exact (stronglyAdapted_stoppedProcess_of_rc h𝓕 hA.adapted.stronglyAdapted
      (hA.continuous.mono fun ω h ↦ h.isRightContinuous) hτ).adapted
  · exact hA.continuous.mono fun ω h ↦ continuous_stoppedProcess h τ
  · exact hA.zero.mono fun ω h ↦ (stoppedProcess_zero_time A τ ω).trans h
  · exact hA.hasLocallyFiniteVariation.mono fun ω h ↦ locallyBoundedVariationOn_stoppedProcess h τ

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] in
/-- The primitive of a progressive and locally integrable process `a` is a drift process for `f`, if
it satisfies the martingale property. -/
theorem ProjectionDrift.primitive {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} {f : C^∞⟮I, S; ℝ⟯} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {a : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a) (hi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤)
    (h : ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      f (X t ω) - V t ω / 2 - ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal) :
    IsConnectionDriftProcess D 𝓕 P X f fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := by
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hi] with ω hω t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive ha ω) (hω t)
  refine ⟨hX, fun t ↦ (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive ha t).measurable, ?_, ?_, ?_, h⟩
  · exact hint.mono fun ω hω ↦ continuous_integral_Ioc hω
  · exact .of_forall fun ω ↦ by simp
  · exact hint.mono fun ω hω ↦ locallyBoundedVariationOn_integral_Ioc hω

/-- Two local drifts of the same process on `[0, ζ)` are equal for almost every `ω` and almost every
time before `ζ`. -/
theorem ProjectionDrift.driftUnique (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {Y : ℝ≥0 → Ω → S}
    {A A' : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (Y t ω)} (hA : IsLocalDriftBefore D 𝓕 P ζ Y A) (hA' : IsLocalDriftBefore D 𝓕 P ζ Y A') :
    ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω → A' t ω = A t ω := by
  obtain ⟨σ, hσ, h⟩ := hA
  obtain ⟨τ, hτ, h'⟩ := hA'
  refine LocalRates.vector (fun t ω ↦ (t : WithTop ℝ≥0) < ζ ω) A' A fun f ↦ ?_
  refine StopPatching.compare hτ hσ _ _ fun i j ↦ ?_
  obtain ⟨s1, h1⟩ := h' i
  obtain ⟨s2, h2⟩ := h j
  obtain ⟨p1, f1, e1⟩ := h1 f
  obtain ⟨p2, f2, e2⟩ := h2 f
  have W1 := ProjectionDrift.stopDrift h𝓕 (ProjectionDrift.primitive s1 p1 f1 e1) (hσ.isStoppingTime j)
  have W2 := ProjectionDrift.stopDrift h𝓕 (ProjectionDrift.primitive s2 p2 f2 e2) (hτ.isStoppingTime i)
  have hpath : stoppedProcess (stoppedProcess Y (σ j)) (τ i) = stoppedProcess (stoppedProcess Y (τ i)) (σ j) := by
    rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]
  rw [hpath] at W2
  have hind := ((exists_isConnectionDriftProcess_and_unique h𝓕 D W1.isManifoldSemimartingale).1 f).2 _ _ W1 W2
  filter_upwards [hind, f1, f2] with ω e g1 g2 u hu h1 h2
  -- the masks are `1` up to the time `u`
  have mask1 : ∀ s ∈ Set.Ioc 0 u, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ i ω then mvfderiv I f (Y s ω) (A' s ω) else 0) =
      mvfderiv I f (Y s ω) (A' s ω) :=
    fun s hs ↦ ite_eq_left ⟨(WithTop.coe_le_coe.2 hs.2).trans_lt hu, (WithTop.coe_le_coe.2 hs.2).trans h1⟩
  have mask2 : ∀ s ∈ Set.Ioc 0 u, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ j ω then mvfderiv I f (Y s ω) (A s ω) else 0) =
      mvfderiv I f (Y s ω) (A s ω) :=
    fun s hs ↦ ite_eq_left ⟨(WithTop.coe_le_coe.2 hs.2).trans_lt hu, (WithTop.coe_le_coe.2 hs.2).trans h2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive p1 ω) (g1 u)).congr_fun mask1 measurableSet_Ioc
  · exact (integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive p2 ω) (g2 u)).congr_fun mask2 measurableSet_Ioc
  · have e1 := e u
    rw [stoppedProcess_eq_of_le h2, stoppedProcess_eq_of_le h1] at e1
    rw [← setIntegral_congr_fun measurableSet_Ioc mask1, ← setIntegral_congr_fun measurableSet_Ioc mask2]
    exact e1

/-! ### Combinations of densities along a stopped process -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [𝓕.IsRightContinuous] in
/-- Let `Y` be a process whose stops `Y^{σ l}` are semimartingales in `S`, let `g q` be finitely
many smooth functions and `k q` progressive, locally integrable processes. On the event `G` where
all the stopped paths are continuous, the process `∑ q, g q(Y) k q`, cut off at `ζ` and `σ l`, is
progressive and locally integrable. Its primitive is the sum of the integrals of `g q(Y^{σ l})` with
respect to the stopped primitives of the `k q`. Nothing is said about `Y` from the time `ζ` on. -/
theorem ProjectionDrift.masked (h𝓕 : 𝓕.IsCompleteFor P) {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {Y : ℝ≥0 → Ω → S}
    (hY : ∀ l, IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ l))) {ι : Type*} [Fintype ι] (g : ι → C^∞⟮I, S; ℝ⟯) {k : ι → ℝ≥0 → Ω → ℝ}
    (hk : ∀ q, IsStronglyProgressive 𝓕 (k q)) (hi : ∀ᵐ ω ∂P, ∀ q t, IntegrableOn (fun s ↦ k q s ω) (Set.Ioc 0 t) lebesgueNNReal)
    {z : ℝ≥0 → Ω → ℝ} (hz : ∀ t ω, (∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω) → z t ω = ∑ q, g q (Y t ω) * k q t ω)
    (hz' : ∀ t ω, ¬(∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω) → z t ω = 0) (l : ℕ) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω then z t ω else 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ l ω then z s ω else 0‖ₑ ∂lebesgueNNReal < ⊤) ∧
        Indistinguishable P (fun t ω ↦ ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ l ω then z s ω else 0) ∂lebesgueNNReal)
          fun t ω ↦ ∑ q, finiteVariationIntegral (fun s ω ↦ g q (stoppedProcess Y (σ l) s ω))
            (stoppedProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t, k q s ω ∂lebesgueNNReal) (σ l)) t ω := by
  let G : Set Ω := {ω | ∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := ae_all_iff.2 fun l ↦ (hY l).continuous
  have hGm : MeasurableSet[𝓕 0] G := by
    have h1 : MeasurableSet[𝓕 0] Gᶜ := h𝓕.measurableSet_of_null 0 _ (ae_iff.1 hG)
    simpa using h1.compl
  let Z : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ ∑ q,
    {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω}.indicator (fun ω ↦ g q (stoppedProcess Y (σ l) t ω)) ω * k q t ω
  have hZ : IsStronglyProgressive 𝓕 Z := by
    have h1 : IsStronglyProgressive 𝓕 fun (_ : ℝ≥0) ↦ G.indicator fun _ ↦ (1 : ℝ) :=
      isStronglyProgressive_of_isRightContinuous
        (fun t ↦ (measurable_const.indicator (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hGm)).stronglyMeasurable)
        fun ω ↦ continuous_const.isRightContinuous
    have h2 := h1.mul (IsStronglyProgressive.finsetSum (s := Finset.univ) fun q _ ↦
      (TensorRates.isStronglyProgressive_indicator h𝓕 (hY l) (g q)).mul (hk q))
    convert h2 using 1
    funext t ω
    by_cases hω : ω ∈ G
    · simp [Z, Set.indicator_of_mem hω]
    · simp [Z, Set.indicator_of_notMem hω]
  -- the masked process is the masked process `Z`
  have hmask : ∀ (t : ℝ≥0) ω, (if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω then z t ω else 0) =
      if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω then Z t ω else 0 := by
    intro t ω
    by_cases ht : (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω
    · rw [ite_eq_left ht, ite_eq_left ht]
      by_cases hω : ω ∈ G
      · have hωl : ω ∈ {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω} := hω l
        simp only [Z, Set.indicator_of_mem hω, Set.indicator_of_mem hωl, stoppedProcess_eq_of_le ht.2]
        exact hz t ω hω
      · simp only [Z, Set.indicator_of_notMem hω]
        exact hz' t ω hω
    · rw [ite_eq_right ht, ite_eq_right ht]
  simp only [hmask]
  -- the integrals along the good paths
  have hprod : ∀ᵐ ω ∂P, ∀ q t, IntegrableOn (fun s ↦ g q (stoppedProcess Y (σ l) s ω) * k q s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hi, (hY l).continuous] with ω h1 h2 q t
    exact IntegrableOn.continuousOn_mul_of_subset ((g q).contMDiff.continuous.comp h2).continuousOn (h1 q t) isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self
  have hZeq : ∀ᵐ ω ∂P, ∀ t, Z t ω = ∑ q, g q (stoppedProcess Y (σ l) t ω) * k q t ω := by
    filter_upwards [hG] with ω hω t
    have hωl : ω ∈ {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω} := hω l
    simp only [Z, Set.indicator_of_mem hω, Set.indicator_of_mem hωl]
  refine ⟨StopPatching.mask h𝓕 hσ l hZ, ?_, ?_⟩
  · filter_upwards [hprod, hZeq] with ω h1 h2 t
    have h3 : IntegrableOn (fun s ↦ Z s ω) (Set.Ioc 0 t) lebesgueNNReal := by
      simp only [h2]
      exact integrable_finsetSum _ fun q _ ↦ h1 q t
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) h3.2
    split_ifs
    · exact le_rfl
    · simp
  · filter_upwards [hi, hprod, hZeq, ProjectionDiffusion.lt_of_le hσ] with ω h1 h2 h3 h4 t
    rw [← ProjectionDiffusion.setIntegral_mask (fun s ↦ Z s ω) t (h4 l)]
    simp only [h3]
    rw [integral_finsetSum _ fun q _ ↦ h2 q _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Eq.trans ?_ (finiteVariationIntegral_stoppedProcess (A := fun t ω ↦ ∫ s in Set.Ioc 0 t, k q s ω ∂lebesgueNNReal) (ω := ω)
      (locallyBoundedVariationOn_integral_Ioc (h1 q)) (continuous_integral_Ioc (h1 q)).isRightContinuous _ (σ l) t).symm
    exact (pathIntegral_density (h1 q) (h2 q _)).symm

end General

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

/-! ### The drift of the projection -/

open scoped Classical in
/-- The vectors `Π_Y(B) + ½ ∑ K^{ij} Π_Y((∂_{Π e_i} P) e_j)`, put equal to `0` on a suitable null
set, are a local drift of the projection `Y` of `X` on `[0, ζ)`. -/
theorem ProjectionDrift.exists_drift (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P X B)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ G : Set Ω, (∀ᵐ ω ∂P, ω ∈ G) ∧ IsLocalDriftBefore D 𝓕 P ζ Y fun t ω ↦
      if ω ∈ G then tangentialProjection I φ (Y t ω) (B t ω) +
        (1 / 2 : ℝ) • ∑ i, ∑ j, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) •
          tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) else 0 := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨h0, σ, hσ, hJ⟩ := hY
  obtain ⟨T, hT, hcov⟩ := ProjectionDiffusion.exists_coordForm h𝓕 hK
  choose M hM using TangentDrift.exists_decomposition h𝓕 hB
  -- the densities of the drivers, in one family
  let k : Fin n ⊕ (Fin n × Fin n) → ℝ≥0 → Ω → ℝ := Sum.elim (fun i t ω ↦ B t ω i) fun q t ω ↦ K t ω (T q.1 q.2 (X t ω))
  have hk : ∀ q, IsStronglyProgressive 𝓕 (k q) := by
    rintro (i | q)
    exacts [TangentDrift.isStronglyProgressive_coord hB i, hK.isStronglyProgressive (T q.1 q.2)]
  have hkint : ∀ᵐ ω ∂P, ∀ q t, IntegrableOn (fun s ↦ k q s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [TangentDrift.integrableOn_coord hB, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hK.lintegral_lt_top (T i j)] with ω h1 h2 q t
    rcases q with i | q
    · exact h1 i t
    · exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (hk (.inr q)) ω) (h2 q.1 q.2 t)
  -- the coefficients
  let g : C^∞⟮I, S; ℝ⟯ → Fin n ⊕ (Fin n × Fin n) → C^∞⟮I, S; ℝ⟯ := fun f ↦ Sum.elim
    (fun i ↦ ⟨fun x ↦ mvfderiv I f x (tangentialProjection I φ x (EuclideanSpace.single i 1)),
      (ImmersionJet.smooth hφ.isImmersion f).clm_apply contMDiff_const⟩)
    fun q ↦ (1 / 2 : ℝ) • ⟨_, ProjectionTrace.smoothCorrection hφ.isImmersion (EuclideanSpace.single q.1 1) (EuclideanSpace.single q.2 1) f⟩
  have hKT : ∀ i j t ω, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) = K t ω (T i j (X t ω)) := fun i j t ω ↦
    congrArg (K t ω) (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hT i j (X t ω) u v).symm)
  -- the pairing in coordinates
  have key : ∀ (f : C^∞⟮I, S; ℝ⟯) t ω, mvfderiv I f (Y t ω) (tangentialProjection I φ (Y t ω) (B t ω) +
      (1 / 2 : ℝ) • ∑ i, ∑ j, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) •
        tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = ∑ q, g f q (Y t ω) * k q t ω := by
    intro f t ω
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, map_add, TangentDrift.mvfderiv_tangentialProjection_eq_sum, map_smul, map_sum, smul_eq_mul,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hKT]
    change _ = 1 / 2 * mvfderiv I f (Y t ω) (tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
      K t ω (T i j (X t ω))
    ring
  -- the drift processes of the stopped projection
  have hS : ∀ l, IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ l)) ∧ ∀ (f : C^∞⟮I, S; ℝ⟯) (V : ℝ≥0 → Ω → ℝ),
      IsConnectionDriftProcess D 𝓕 P (stoppedProcess Y (σ l)) f V → Indistinguishable P V fun t ω ↦
        ∑ q, finiteVariationIntegral (fun s ω ↦ g f q (stoppedProcess Y (σ l) s ω))
          (stoppedProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t, k q s ω ∂lebesgueNNReal) (σ l)) t ω := by
    intro l
    obtain ⟨J, hj, hr⟩ := hJ l
    have hr' : ∀ i, Indistinguishable P (fun t ω ↦ φ (stoppedProcess Y (σ l) t ω) i)
        fun t ω ↦ φ (stoppedProcess Y (σ l) 0 ω) i + ∑ j, J i j t ω := by
      simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr
    have hs : IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ l)) := by
      refine ProjectedProcess.atStop (X := stoppedProcess X (σ l)) (J := J) h𝓕 hφ ?_ hj hr'
      simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0
    refine ⟨hs, fun f V hV ↦ ?_⟩
    filter_upwards [ProjectionCorrection.drift_identity (X := stoppedProcess X (σ l)) h𝓕 hφ hs
      (fun i j ↦ IsSemimartingaleCovariation.stoppedProcess h𝓕 (hcov i j) (hσ.isStoppingTime l)) hj hr'
      (fun i ↦ IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 (hM i) (hσ.isStoppingTime l)) hD hV] with ω hω t
    rw [hω t, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (pathIntegral_const_mul _ _ _ _).symm
  refine ⟨{ω | ∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω}, ae_all_iff.2 fun l ↦ (hS l).1.continuous, σ, hσ, fun l ↦ ⟨(hS l).1, fun f ↦ ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := ProjectionDrift.masked h𝓕 hσ (fun l ↦ (hS l).1) (g f) hk hkint
    (z := fun t ω ↦ mvfderiv I f (Y t ω) (if ω ∈ {ω | ∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω} then
      tangentialProjection I φ (Y t ω) (B t ω) +
        (1 / 2 : ℝ) • ∑ i, ∑ j, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) •
          tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) else 0))
    (fun t ω hω ↦ (congrArg _ (ite_eq_left hω)).trans (key f t ω)) (fun t ω hω ↦ (congrArg _ (ite_eq_right hω)).trans (map_zero _)) l
  refine ⟨h1, h2, ?_⟩
  obtain ⟨U, hU⟩ := ((exists_isConnectionDriftProcess_and_unique h𝓕 D (hS l).1).1 f).1
  obtain ⟨V, hV, hm⟩ := hU.exists_covariation
  refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hm ?_⟩
  filter_upwards [(hS l).2 f U hU, h3] with ω e1 e2 t
  exact congrArg (f (stoppedProcess Y (σ l) t ω) - V t ω / 2 - ·) ((e1 t).trans (e2 t).symm)

/-- In the absolutely continuous setting of [kallenberg2021], Corollary 35.17 (ii), let `X` have
drift rate `B` and diffusion rates `K` in `ℝ^n`. Its Stratonovich projection `Y` has a local drift
for the induced connection up to its lifetime. Every such drift is equal to
`Π_Y(B) + ½ ∑_{i,j} K^{ij} Π_Y((∂_{Π e_i} P) e_j)` almost surely and for almost every time before
the lifetime. The curvature term is zero when `K` is a multiple of the identity matrix, by
`tangentialCorrection_eq_zero`. -/
theorem IsStratonovichProjectionBefore_exists_isLocalDriftBefore (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {D : HessianConnection I S} (hD : D.IsInducedBy φ) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hB : IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin n))) 𝓕 P X B)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    (∃ A, IsLocalDriftBefore D 𝓕 P ζ Y A) ∧ ∀ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (Y t ω), IsLocalDriftBefore D 𝓕 P ζ Y A →
      ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω → A t ω = tangentialProjection I φ (Y t ω) (B t ω) +
        (1 / 2 : ℝ) • ∑ i, ∑ j, K t ω ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) •
          tangentialCorrection I φ (Y t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨G, hG, hdrift⟩ := ProjectionDrift.exists_drift h𝓕 hφ hD hB hK hY
  refine ⟨⟨_, hdrift⟩, fun A hA ↦ ?_⟩
  filter_upwards [hG, ProjectionDrift.driftUnique h𝓕 hdrift hA] with ω hω h1
  filter_upwards [h1] with t ht hlt
  rw [ht hlt, ite_eq_left hω]

end Projection

end Kallenberg.Internal.StochasticGeometry
