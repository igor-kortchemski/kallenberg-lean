/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `euclideanCoord`, `exists_coordForm`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.ProjectedBracket
public import Kallenberg.Internal.StochasticGeometry.ProjectedProcess
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.StopPatching
public import Kallenberg.Internal.StochasticGeometry.TangentDiffusion
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.Internal.StochasticGeometry.TensorImage
public import Kallenberg.Internal.StochasticGeometry.TensorRates
public import Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Before-lifetime diffusion density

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

/-! ### Integrals up to a stopping time as integrals of masked functions -/

/-- The integral up to `min t c` is the integral up to `t` of the function put equal to `0` after
`c`. The additional condition `s < z` holds for `0 < s ≤ c`. -/
theorem ProjectionDiffusion.setIntegral_mask (F : ℝ≥0 → ℝ) (t : ℝ≥0) {c z : WithTop ℝ≥0}
    (hz : ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ c → (s : WithTop ℝ≥0) < z) :
    ∫ s in Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA, F s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < z ∧ (s : WithTop ℝ≥0) ≤ c then F s else 0) ∂lebesgueNNReal := by
  have hmem : ∀ s : ℝ≥0, s ≤ (min (t : WithTop ℝ≥0) c).untopA ↔ s ≤ t ∧ (s : WithTop ℝ≥0) ≤ c := fun s ↦ by
    rw [← WithTop.coe_le_coe, coe_untopA_min, le_min_iff, WithTop.coe_le_coe]
  have hset : Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA = Set.Ioc 0 t ∩ Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA := by
    exact (Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right ((hmem _).1 le_rfl).1)).symm
  rw [hset, ← setIntegral_indicator measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  by_cases h : (s : WithTop ℝ≥0) ≤ c
  · have h1 : s ∈ Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA := ⟨hs.1, (hmem s).2 ⟨hs.2, h⟩⟩
    simp only [Set.indicator_of_mem h1, ite_eq_left (And.intro (hz s hs.1 h) h)]
  · have h1 : s ∉ Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA := fun h2 ↦ h ((hmem s).1 h2.2).2
    have h2 : ¬((s : WithTop ℝ≥0) < z ∧ (s : WithTop ℝ≥0) ≤ c) := fun h3 ↦ h h3.2
    simp only [Set.indicator_of_notMem h1, ite_eq_right h2]

section Announced

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0}

/-- Almost surely, the positive times up to a time of an announcing sequence are before the
announced time, also where the latter is `0`. -/
theorem ProjectionDiffusion.lt_of_le (hσ : IsAnnouncedBy 𝓕 P ζ σ) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ σ k ω → (s : WithTop ℝ≥0) < ζ ω := by
  filter_upwards [hσ.mono, hσ.tendsto, hσ.lt] with ω h1 h2 h3 k s hs hk
  have h4 : σ k ω ≤ ζ ω := h1.ge_of_tendsto h2 k
  exact hk.trans_lt (h3 ((WithTop.coe_lt_coe.2 hs).trans_le (hk.trans h4)) k)

end Announced

/-! ### Uniqueness of the rates before a lifetime -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0}

/-- Two local diffusion rates of the same process on `[0, ζ)` are equal for almost every `ω` and
almost every time before `ζ`. -/
theorem ProjectionDiffusion.rateUnique (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → S}
    {C C' : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (Y t ω) →L[ℝ] TangentSpace I (Y t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRateBefore I 𝓕 P ζ Y C) (hC' : IsLocalDiffusionRateBefore I 𝓕 P ζ Y C') :
    ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω → C' t ω = C t ω := by
  obtain ⟨-, σ, hσ, h⟩ := hC
  obtain ⟨-, τ, hτ, h'⟩ := hC'
  refine LocalRates.tensor (fun t ω ↦ (t : WithTop ℝ≥0) < ζ ω) C' C fun b ↦ ?_
  refine StopPatching.compare hτ hσ _ _ fun i j ↦ ?_
  obtain ⟨p1, f1, V1⟩ := h' i b
  obtain ⟨p2, f2, V2⟩ := h j b
  have W1 := BeforeCriterion.stopBracket h𝓕 V1 (hσ.isStoppingTime j)
  have W2 := BeforeCriterion.stopBracket h𝓕 V2 (hτ.isStoppingTime i)
  have hpath : stoppedProcess (stoppedProcess Y (σ j)) (τ i) = stoppedProcess (stoppedProcess Y (τ i)) (σ j) := by
    rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]
  rw [hpath] at W2
  have hind := (((Kallenberg.exists_isManifoldCovariation_and_unique h𝓕 W1.isManifoldSemimartingale b).2 _ _ W2).1 W1).2
  filter_upwards [hind, f1, f2] with ω e g1 g2 u hu h1 h2
  -- the masks are `1` up to the time `u`
  have mask1 : ∀ s ∈ Set.Ioc 0 u, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ i ω then C' s ω (b (Y s ω)) else 0) = C' s ω (b (Y s ω)) :=
    fun s hs ↦ ite_eq_left ⟨(WithTop.coe_le_coe.2 hs.2).trans_lt hu, (WithTop.coe_le_coe.2 hs.2).trans h1⟩
  have mask2 : ∀ s ∈ Set.Ioc 0 u, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ j ω then C s ω (b (Y s ω)) else 0) = C s ω (b (Y s ω)) :=
    fun s hs ↦ ite_eq_left ⟨(WithTop.coe_le_coe.2 hs.2).trans_lt hu, (WithTop.coe_le_coe.2 hs.2).trans h2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive p1 ω) (g1 u)).congr_fun mask1 measurableSet_Ioc
  · exact (integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive p2 ω) (g2 u)).congr_fun mask2 measurableSet_Ioc
  · have e1 := e u
    rw [stoppedProcess_eq_of_le h2, stoppedProcess_eq_of_le h1] at e1
    rw [← setIntegral_congr_fun measurableSet_Ioc mask1, ← setIntegral_congr_fun measurableSet_Ioc mask2]
    exact e1

end Uniqueness

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-! ### The densities of the covariations of the coordinates -/

/-- The products `(u, v) ↦ u_i v_j` of the coordinates are smooth bilinear forms on `ℝ^n`, and their
pairings with the diffusion rates of `X` are the densities of the covariations of the coordinates of
`X`. -/
theorem ProjectionDiffusion.exists_coordForm (h𝓕 : 𝓕.IsCompleteFor P)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) :
    ∃ T : Fin n → Fin n → SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      (∀ (i j : Fin n) (y u v : EuclideanSpace ℝ (Fin n)), T i j y u v = u i * v j) ∧
        ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, K s ω (T i j (X s ω)) ∂lebesgueNNReal := by
  choose T hT hTuv using fun i j : Fin n ↦ EuclideanCoordinates.exists_coordForm i j
  refine ⟨T, hTuv, fun i j ↦ ?_⟩
  have h1 := hK.isManifoldCovariation (T i j)
  rw [show (fun x ↦ T i j x) = tensorForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun x ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanCoordinates.euclideanCoord n i) x)
      (fun x ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanCoordinates.euclideanCoord n j) x) from
    funext fun x ↦ hT i j x] at h1
  exact (Kallenberg.isManifoldCovariation_tensorForm_iff h𝓕 hK.isManifoldSemimartingale
    (EuclideanCoordinates.euclideanCoord n i) (EuclideanCoordinates.euclideanCoord n j) _).1 h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {Y : ℝ≥0 → Ω → S}

/-! ### The projected rates -/

open scoped Classical in
/-- The tangential projections `Π_Y^{⊗2} K` of the diffusion rates of `X`, put equal to `0` on a
suitable null set, are local diffusion rates of the projection `Y` of `X` on `[0, ζ)`. -/
theorem ProjectionDiffusion.exists_rate (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    ∃ G : Set Ω, (∀ᵐ ω ∂P, ω ∈ G) ∧ IsLocalDiffusionRateBefore I 𝓕 P ζ Y fun t ω ↦
      if ω ∈ G then mapTensor (tangentialProjection I φ (Y t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Y t ω)) (K t ω) else 0 := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨h0, σ, hσ, hJ⟩ := hY
  obtain ⟨T, hT, hcov⟩ := ProjectionDiffusion.exists_coordForm h𝓕 hK
  let k : Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ K t ω (T i j (X t ω))
  have hk : ∀ i j, IsStronglyProgressive 𝓕 (k i j) := fun i j ↦ hK.isStronglyProgressive (T i j)
  have hkint : ∀ᵐ ω ∂P, ∀ i j t, IntegrableOn (fun s ↦ k i j s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hK.lintegral_lt_top (T i j)] with ω hω i j t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (hk i j) ω) (hω i j t)
  -- the brackets of the stopped projection
  have hbr : ∀ l (b : SmoothBilinearForm I S), IsManifoldCovariation I 𝓕 P (stoppedProcess Y (σ l)) b
      (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (stoppedProcess Y (σ l) s ω)
          (tangentialProjection I φ (stoppedProcess Y (σ l) s ω) (EuclideanSpace.single i 1))
          (tangentialProjection I φ (stoppedProcess Y (σ l) s ω) (EuclideanSpace.single j 1)))
        (stoppedProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t, k i j s ω ∂lebesgueNNReal) (σ l)) t ω) := by
    intro l b
    obtain ⟨J, hj, hr⟩ := hJ l
    refine ProjectedBracket.contract (X := stoppedProcess X (σ l)) (J := J) h𝓕 hφ ?_ hj ?_
      (fun p q ↦ IsSemimartingaleCovariation.stoppedProcess h𝓕 (hcov p q) (hσ.isStoppingTime l)) b
    · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using h0
    · simpa only [Internal.StochasticCalculus.stoppedProcess_zero_time] using hr
  have hYl : ∀ l, IsManifoldSemimartingale I 𝓕 P (stoppedProcess Y (σ l)) := fun l ↦ (hbr l 0).isManifoldSemimartingale
  let G : Set Ω := {ω | ∀ l, Continuous fun t ↦ stoppedProcess Y (σ l) t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := ae_all_iff.2 fun l ↦ (hYl l).continuous
  have hGm : MeasurableSet[𝓕 0] G := by
    have h1 : MeasurableSet[𝓕 0] Gᶜ := h𝓕.measurableSet_of_null 0 _ (ae_iff.1 hG)
    simpa using h1.compl
  refine ⟨G, hG, ?_, σ, hσ, fun l b ↦ ?_⟩
  · intro t ω _ b b' h
    by_cases hω : ω ∈ G
    · simp only [ite_eq_left hω]
      exact hK.symm t ω _ _ fun u v ↦ h _ _
    · simp only [ite_eq_right hω, zero_apply]
  obtain ⟨a, ha, -⟩ := SmoothProjection.expand hφ.isImmersion b
  -- the pairing in coordinates
  have key : ∀ t ω, mapTensor (tangentialProjection I φ (Y t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Y t ω)) (K t ω) (b (Y t ω)) =
      ∑ i, ∑ j, a i j (Y t ω) * k i j t ω := by
    intro t ω
    refine (TangentDiffusion.mapTensor_eq_sum _ (K t ω) (fun i j u v ↦ hT i j (X t ω) u v) (b (Y t ω))).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· * k i j t ω) (ha i j (Y t ω)).symm
  let Z : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ ∑ i, ∑ j,
    {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω}.indicator (fun ω ↦ a i j (stoppedProcess Y (σ l) t ω)) ω * k i j t ω
  have hZ : IsStronglyProgressive 𝓕 Z := by
    have h1 : IsStronglyProgressive 𝓕 fun (_ : ℝ≥0) ↦ G.indicator fun _ ↦ (1 : ℝ) :=
      isStronglyProgressive_of_isRightContinuous
        (fun t ↦ (measurable_const.indicator (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hGm)).stronglyMeasurable)
        fun ω ↦ continuous_const.isRightContinuous
    have h2 := h1.mul (IsStronglyProgressive.finsetSum (s := Finset.univ) fun i _ ↦ IsStronglyProgressive.finsetSum (s := Finset.univ) fun j _ ↦
      (TensorRates.isStronglyProgressive_indicator h𝓕 (hYl l) (a i j)).mul (hk i j))
    convert h2 using 1
    funext t ω
    by_cases hω : ω ∈ G
    · simp [Z, Set.indicator_of_mem hω]
    · simp [Z, Set.indicator_of_notMem hω]
  -- the masked pairing is the masked process `Z`
  have hmask : ∀ (t : ℝ≥0) ω, (if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω then (if ω ∈ G then
      mapTensor (tangentialProjection I φ (Y t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Y t ω)) (K t ω) else 0) (b (Y t ω)) else 0) =
        if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω then Z t ω else 0 := by
    intro t ω
    by_cases ht : (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ l ω
    · rw [ite_eq_left ht, ite_eq_left ht]
      by_cases hω : ω ∈ G
      · have hωl : ω ∈ {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω} := hω l
        simp only [ite_eq_left hω, Z, Set.indicator_of_mem hω, Set.indicator_of_mem hωl, stoppedProcess_eq_of_le ht.2]
        exact key t ω
      · simp only [ite_eq_right hω, Z, Set.indicator_of_notMem hω, zero_apply]
    · rw [ite_eq_right ht, ite_eq_right ht]
  simp only [hmask]
  have hprog := StopPatching.mask h𝓕 hσ l hZ
  -- the integrals along the good paths
  have hprod : ∀ᵐ ω ∂P, ∀ i j t, IntegrableOn (fun s ↦ a i j (stoppedProcess Y (σ l) s ω) * k i j s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hkint, (hYl l).continuous] with ω h1 h2 i j t
    exact IntegrableOn.continuousOn_mul_of_subset ((a i j).contMDiff.continuous.comp h2).continuousOn (h1 i j t) isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self
  have hZeq : ∀ᵐ ω ∂P, ∀ t, Z t ω = ∑ i, ∑ j, a i j (stoppedProcess Y (σ l) t ω) * k i j t ω := by
    filter_upwards [hG] with ω hω t
    have hωl : ω ∈ {ω | Continuous fun t ↦ stoppedProcess Y (σ l) t ω} := hω l
    simp only [Z, Set.indicator_of_mem hω, Set.indicator_of_mem hωl]
  have hZint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ Z s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hprod, hZeq] with ω h1 h2 t
    simp only [h2]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h1 i j t
  refine ⟨hprog, ?_, ?_⟩
  · filter_upwards [hZint] with ω h1 t
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (h1 t).2
    split_ifs
    · exact le_rfl
    · simp
  · refine FiniteBracket.congr (hbr l b) (fun t ↦ (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hprog t).measurable) ?_
    filter_upwards [hkint, hprod, hZeq, ProjectionDiffusion.lt_of_le hσ] with ω h1 h2 h3 h4 t
    rw [← ProjectionDiffusion.setIntegral_mask (fun s ↦ Z s ω) t (h4 l)]
    simp only [h3]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h2 i j _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ h2 i j _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Eq.trans ?_ (finiteVariationIntegral_stoppedProcess (A := fun t ω ↦ ∫ s in Set.Ioc 0 t, k i j s ω ∂lebesgueNNReal) (ω := ω)
      (locallyBoundedVariationOn_integral_Ioc (h1 i j)) (continuous_integral_Ioc (h1 i j)).isRightContinuous _ (σ l) t).symm
    refine (pathIntegral_density (h1 i j) (h2 i j _)).symm.trans ?_
    exact congrArg (fun u ↦ pathIntegral u (fun t ↦ ∫ s in Set.Ioc 0 t, k i j s ω ∂lebesgueNNReal) (min (t : WithTop ℝ≥0) (σ l ω)).untopA)
      (funext fun s ↦ ha i j (stoppedProcess Y (σ l) s ω))

/-- [kallenberg2021], Corollary 35.17 (iii): if `X` has the diffusion rates `K` in `ℝ^n`, then its
projection `Y` has, up to its lifetime, the local diffusion rates `Π_Y^{⊗2} K`, the tangential
projections of `K`. -/
theorem IsStratonovichProjectionBefore_exists_isLocalDiffusionRateBefore (h𝓕 : 𝓕.IsCompleteFor P)
    (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ)
    {K : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hK : IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓕 P X K) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) :
    (∃ C, IsLocalDiffusionRateBefore I 𝓕 P ζ Y C) ∧
      ∀ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (Y t ω) →L[ℝ] TangentSpace I (Y t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRateBefore I 𝓕 P ζ Y C →
        ∀ᵐ ω ∂P, ∀ᵐ (t : ℝ≥0) ∂lebesgueNNReal, (t : WithTop ℝ≥0) < ζ ω →
          C t ω = mapTensor (tangentialProjection I φ (Y t ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Y t ω)) (K t ω) := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have sourceFiniteDimensional : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion (Y 0 ω₀)
  have sourceT2 : T2Space S := hφ.isEmbedding.t2Space
  have sourceSecondCountable : SecondCountableTopology S := hφ.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨G, hG, hrate⟩ := ProjectionDiffusion.exists_rate h𝓕 hφ hK hY
  refine ⟨⟨_, hrate⟩, fun C hC ↦ ?_⟩
  filter_upwards [hG, ProjectionDiffusion.rateUnique h𝓕 hrate hC] with ω hω h1
  filter_upwards [h1] with t ht hlt
  rw [ht hlt, ite_eq_left hω]

end Projection

end Kallenberg.Internal.StochasticGeometry
