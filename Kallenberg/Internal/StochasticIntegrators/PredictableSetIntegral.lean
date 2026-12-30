/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.IntegralDominatedConvergence
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
public import Kallenberg.Compensator.PredictableTimes

/-! # Integrals of predictable sets with respect to a vector semi-martingale

`IsSetIntegral 𝓕 P X A J` says that `J` is the predictable integral of the indicator of
`A ⊆ ℝ≥0 × Ω` with respect to `X`, coordinate by coordinate. This file contains the existence and
the uniqueness of these integrals, their additivity in `A`, the effect of a restriction to `(0, T]`,
and the integrals of the empty set and of the rectangles `(s, T] × F`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The vector predictable integral of the indicator of a set, coordinate by coordinate. -/
def IsSetIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (A : Set (ℝ≥0 × Ω)) (J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i, IsPredictableIntegral 𝓕 P (fun s ω ↦ X s ω i) (fun s ω ↦ A.indicator 1 (s, ω)) (fun s ω ↦ J s ω i)

/-- A predictable set in a vector semi-martingale has a predictable set integral. -/
theorem exists_isSetIntegral {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) {A : Set (ℝ≥0 × Ω)}
    (hA : MeasurableSet[𝓕.predictable] A) :
    ∃ J, IsSetIntegral 𝓕 P X A J := by
  choose J hJ using fun i ↦ (exists_isPredictableIntegral_and_unique h𝓕 (hX i)
    (isLocallyBoundedPredictable_indicator hA)).1
  exact ⟨fun t ω ↦ WithLp.toLp 2 fun i ↦ J i t ω, fun i ↦ hJ i⟩

/-- Two integrals of the same predictable set are indistinguishable. -/
theorem IsSetIntegral.indistinguishable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) {A J K : _} (hJ : IsSetIntegral 𝓕 P X A J) (hK : IsSetIntegral 𝓕 P X A K) :
    Indistinguishable P J K := by
  have h (i : Fin d) := (exists_isPredictableIntegral_and_unique h𝓕 (hX i) (hJ i).1).2.1 _ _ (hJ i) (hK i)
  filter_upwards [ae_all_iff.2 h] with ω hω
  intro t
  ext i
  exact hω i t

/-- Restricting a predictable set to `(0,T]` stops its integral at `T`. -/
theorem IsSetIntegral.restrictIoc {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A : Set (ℝ≥0 × Ω)} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hA : MeasurableSet[𝓕.predictable] A) (hJ : IsSetIntegral 𝓕 P X A J) :
    IsSetIntegral 𝓕 P X (A ∩ (Set.Ioc 0 T ×ˢ Set.univ))
      (stoppedProcess J (fun _ ↦ (T : WithTop ℝ≥0))) := by
  intro i
  have h := (isPredictableIntegral_stoppedProcess h𝓕 (hJ i)
    (isStoppingTime_const 𝓕 T)).2
  refine IsPredictableIntegral.congr h𝓕 h (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator (hA.inter
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ))).isPredictableProcess
    (.of_forall fun ω t ht ↦ ?_) (Indistinguishable.refl P _)
  have htime : (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) ↔ t ≤ T := WithTop.coe_le_coe
  by_cases hA : (t, ω) ∈ A <;> by_cases hT : t ≤ T
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} from htime.2 hT),
      Set.indicator_of_mem hA]
    simp [hA, hT, ht]
  · have ht' : ¬(t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := fun h ↦ hT (htime.1 h)
    rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} from ht')]
    simp [hA, hT, ht]
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} from htime.2 hT),
      Set.indicator_of_notMem hA]
    simp [hA, hT, ht]
  · have ht' : ¬(t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := fun h ↦ hT (htime.1 h)
    rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} from ht')]
    simp [hA, hT, ht]

/-- The integral of a predictable set is adapted. -/
theorem IsSetIntegral.adapted {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A : Set (ℝ≥0 × Ω)} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : IsSetIntegral 𝓕 P X A J) : Adapted 𝓕 J := by
  intro t
  have hcoord (i : Fin d) : Measurable[𝓕 t] (fun ω ↦ J t ω i) :=
    adapted_of_isSemimartingale
      ((exists_isPredictableIntegral_and_unique h𝓕
        (isSemimartingale_of_isPredictableIntegral (hJ i)) (hJ i).1).2.2 _ (hJ i)).1 t
  have hpi : Measurable[𝓕 t] (fun ω ↦ (J t ω).ofLp) :=
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) (𝓕 t) _ (fun ω ↦ (J t ω).ofLp)).mpr hcoord
  change Measurable[𝓕 t] (fun ω ↦ WithLp.toLp 2 (fun i ↦ J t ω i))
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi

/-- The integral of a predictable set has almost surely càdlàg paths. -/
theorem IsSetIntegral.ae_isCadlag {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A : Set (ℝ≥0 × Ω)} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : IsSetIntegral 𝓕 P X A J) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ J t ω := by
  have hc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsCadlag fun t ↦ J t ω i := fun i ↦
    ae_isCadlag_of_isSemimartingale
      ((exists_isPredictableIntegral_and_unique h𝓕
        (isSemimartingale_of_isPredictableIntegral (hJ i)) (hJ i).1).2.2 _ (hJ i)).1
  filter_upwards [ae_all_iff.2 hc] with ω hω
  exact (isCadlag_pi hω).continuous_comp (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- Every time marginal of a vector set integral is measurable. -/
theorem IsSetIntegral.measurable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : Set (ℝ≥0 × Ω)}
    {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hJ : IsSetIntegral 𝓕 P X A J) (t : ℝ≥0) : Measurable (J t) :=
  (hJ.adapted h𝓕 t).mono (𝓕.le t) le_rfl

/-- The integral over a disjoint union is the sum of the integrals. -/
theorem IsSetIntegral.union_disjoint {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A B : Set (ℝ≥0 × Ω)} {J K : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : MeasurableSet[𝓕.predictable] A) (hB : MeasurableSet[𝓕.predictable] B)
    (hJ : IsSetIntegral 𝓕 P X A J) (hK : IsSetIntegral 𝓕 P X B K) (hAB : Disjoint A B) :
    IsSetIntegral 𝓕 P X (A ∪ B) (fun t ω ↦ J t ω + K t ω) := by
  intro i
  have h := (isPredictableIntegral_linear h𝓕 (hJ i) (hK i) (hK i) 1 1).1
  refine IsPredictableIntegral.congr h𝓕 h (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator (hA.union hB)).isPredictableProcess
    (.of_forall fun ω t _ ↦ ?_) (.of_forall fun ω t ↦ by simp)
  rw [Set.indicator_union_of_disjoint hAB]
  simp

/-- The integral over a difference of predictable sets is the difference of the integrals. -/
theorem IsSetIntegral.diff {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A B : Set (ℝ≥0 × Ω)} {J K : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : MeasurableSet[𝓕.predictable] A) (hB : MeasurableSet[𝓕.predictable] B)
    (hJ : IsSetIntegral 𝓕 P X A J) (hK : IsSetIntegral 𝓕 P X B K) (hBA : B ⊆ A) :
    IsSetIntegral 𝓕 P X (A \ B) (fun t ω ↦ J t ω - K t ω) := by
  intro i
  have h := (isPredictableIntegral_linear h𝓕 (hJ i) (hK i) (hK i) 1 (-1)).1
  refine IsPredictableIntegral.congr h𝓕 h (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator (hA.diff hB)).isPredictableProcess
    (.of_forall fun ω t _ ↦ ?_) (.of_forall fun ω t ↦ by simp [sub_eq_add_neg])
  by_cases hB : (t, ω) ∈ B
  · have hA := hBA hB
    simp [hA, hB]
  · by_cases hA : (t, ω) ∈ A <;> simp [hA, hB]

/-- The integral of the empty predictable set is the zero process. -/
theorem isSetIntegral_empty {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    IsSetIntegral 𝓕 P X ∅ (fun _ _ ↦ 0) := by
  intro i
  have h1 := isPredictableIntegral_one h𝓕 (hXsemi i)
  have h0 : IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    simpa using (isPredictableIntegral_linear h𝓕 h1 h1 h1 0 0).1
  refine IsPredictableIntegral.congr h𝓕 h0 (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator
      (@MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable)).isPredictableProcess
    (.of_forall fun ω t _ ↦ ?_) (.of_forall fun ω t ↦ rfl)
  simp [Set.indicator]

/-- The integral of a rectangle `(s, T] × F` for `F ∈ 𝓕 s`. -/
theorem isSetIntegral_Ioc_prod {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {s T : ℝ≥0} (hsT : s ≤ T) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    IsSetIntegral 𝓕 P X (Set.Ioc s T ×ˢ F)
      (fun t ω ↦ (F.indicator (1 : Ω → ℝ) ω) • (X (min t T) ω - X (min t s) ω)) := by
  intro i
  let tt : ℕ → ℝ≥0 := fun k ↦ if k = 0 then s else T
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ if s ≤ t then F.indicator (1 : Ω → ℝ) ω else 0
  have hH : Adapted 𝓕 H := by
    intro t
    by_cases hst : s ≤ t
    · have hFt : MeasurableSet[𝓕 t] F := 𝓕.mono hst F hF
      have hmeas : Measurable[𝓕 t] (F.indicator (1 : Ω → ℝ)) :=
        Measurable.indicator measurable_const hFt
      simpa only [H, hst, ite_true] using hmeas
    · simpa only [H, hst, ite_false] using (measurable_const : Measurable[𝓕 t] fun _ : Ω ↦ (0 : ℝ))
  have hpi := isPredictableIntegral_sum_indicator_Ioc h𝓕 (hXsemi i) hH (n := 1)
    (t := tt) (by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simpa [tt] using hsT)
  have hpi' : IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun r ω ↦ (Set.Ioc s T ×ˢ F).indicator (1 : (ℝ≥0 × Ω) → ℝ) (r, ω))
      (fun r ω ↦ (F.indicator (1 : Ω → ℝ) ω) * (X (min r T) ω i - X (min r s) ω i)) := by
    refine IsPredictableIntegral.congr h𝓕 hpi (Indistinguishable.refl P _)
      (isLocallyBoundedPredictable_indicator
        (measurableSet_predictable_Ioc_prod s T hF)).isPredictableProcess
      (.of_forall fun ω r _ ↦ ?_) (.of_forall fun ω r ↦ ?_)
    · have htt0 : tt 0 = s := by simp [tt]
      have htt1 : tt (0 + 1) = T := by simp [tt]
      have hHs : H s ω = F.indicator (1 : Ω → ℝ) ω := by simp [H]
      rw [Finset.sum_range_one, htt0, htt1, hHs]
      by_cases hr : r ∈ Set.Ioc s T
      · have hr' : s < r ∧ r ≤ T := hr
        by_cases hω : ω ∈ F <;>
          simp [hr', hω, Set.mem_prod]
      · have hr' : ¬ (s < r ∧ r ≤ T) := fun h ↦ hr (Set.mem_Ioc.2 h)
        by_cases hω : ω ∈ F <;>
          simp [hr, hω, Set.mem_prod]
    · simp [tt, H]
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hpi'

/-- The integral of the full rectangle `(0, T] × Ω`. -/
theorem isSetIntegral_Ioc_univ {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) (T : ℝ≥0) :
    IsSetIntegral 𝓕 P X (Set.Ioc 0 T ×ˢ Set.univ)
      (fun t ω ↦ X (min t T) ω - X 0 ω) := by
  intro i
  let tt : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 0 else T
  let H : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  have hH : Adapted 𝓕 H := fun _ ↦ measurable_const
  have hpi := isPredictableIntegral_sum_indicator_Ioc h𝓕 (hXsemi i) hH (n := 1)
    (t := tt) (by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [tt])
  have hpi' : IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun r ω ↦ (Set.Ioc 0 T ×ˢ Set.univ).indicator (1 : (ℝ≥0 × Ω) → ℝ) (r, ω))
      (fun r ω ↦ X (min r T) ω i - X 0 ω i) := by
    refine IsPredictableIntegral.congr h𝓕 hpi (Indistinguishable.refl P _)
      (isLocallyBoundedPredictable_indicator
        (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)).isPredictableProcess
      (.of_forall fun ω r _ ↦ ?_) (.of_forall fun ω r ↦ ?_)
    · have htt0 : tt 0 = 0 := by simp [tt]
      have htt1 : tt (0 + 1) = T := by simp [tt]
      have hH' : H 0 ω = (1 : ℝ) := by simp [H]
      rw [Finset.sum_range_one, htt0, htt1, hH']
      by_cases hr : r ∈ Set.Ioc 0 T
      · have hr' : (0 : ℝ≥0) < r ∧ r ≤ T := hr
        simp [hr', Set.mem_prod]
      · have hr' : ¬ ((0 : ℝ≥0) < r ∧ r ≤ T) := fun h ↦ hr (Set.mem_Ioc.2 h)
        simp [hr, Set.mem_prod]
    · simp [tt, H]
  simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hpi'

end Kallenberg.Internal.StochasticIntegrators
