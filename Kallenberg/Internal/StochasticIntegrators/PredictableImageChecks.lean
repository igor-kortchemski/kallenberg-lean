/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Semimartingales.SemimartingaleIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension

/-! # Stochastic integrators and predictable transformations helpers: uniqueness of the predictable images, the identity map, and the time set `[0, 1]`

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableImages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Used for the check of `IsPredictableImageOnUnitInterval`: if the integrator `X` is constant from
the time `1` on, then every predictable integral `J` with respect to `X` is almost surely constant
from the time `1` on. This follows from the uniqueness of the integral, applied to `J` and to `J`
stopped at `1`. -/
theorem isPredictableIntegral_eq_at_one_of_eq_of_ge_one {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X V J : ℝ≥0 → Ω → ℝ}
    (hX : ∀ s : ℝ≥0, 1 ≤ s → ∀ ω : Ω, X s ω = X 1 ω)
    (hJ : IsPredictableIntegral 𝓕 P X V J) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 1 ≤ s → J s ω = J 1 ω := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (1 : ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 1
  have hstop := (isPredictableIntegral_stoppedProcess h𝓕 hJ hτ).1
  have hXstop : stoppedProcess X τ = X := by
    funext s ω
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    by_cases hs : s ≤ 1
    · rw [min_eq_left hs]
    · have hs' : 1 ≤ s := le_of_not_ge hs
      rw [min_eq_right hs']
      exact (hX s hs' ω).symm
  rw [hXstop] at hstop
  have hXsem : IsSemimartingale 𝓕 P X :=
    Kallenberg.Internal.Semimartingales.isSemimartingale_of_isPredictableIntegral hJ
  have hind : Indistinguishable P J (stoppedProcess J τ) :=
    (exists_isPredictableIntegral_and_unique h𝓕 hXsem hJ.1).2.1 J (stoppedProcess J τ) hJ hstop
  filter_upwards [hind] with ω hω s hs
  rw [hω s, Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_eq_right hs]

/-- Check of `IsPredictableImage`: `X ∘ V⁻¹` is unique, up to a null set for each `t`. -/
theorem isVersion_of_isPredictableImage {T : Type*} [Preorder T] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → T} {Y Y' : T → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : IsPredictableImage 𝓕 P X V Y) (hY' : IsPredictableImage 𝓕 P X V Y') : IsVersion P Y Y' := by
  simp only [IsPredictableImage, IsTerminalPredictableIntegral] at hY hY'
  intro t
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, Y t ω i = Y' t ω i := by
    refine ae_all_iff.2 fun i ↦ ?_
    obtain ⟨J, hJ, hlim⟩ := hY t i
    obtain ⟨J', hJ', hlim'⟩ := hY' t i
    have hsem : IsSemimartingale 𝓕 P (fun s ω ↦ X s ω i) :=
      Kallenberg.Internal.Semimartingales.isSemimartingale_of_isPredictableIntegral hJ
    have hind : Indistinguishable P J J' :=
      (exists_isPredictableIntegral_and_unique h𝓕 hsem hJ.1).2.1 J J' hJ hJ'
    filter_upwards [hind, hlim, hlim'] with ω hω hlimω hlim'ω
    exact tendsto_nhds_unique_of_forall hlimω hlim'ω fun s ↦ hω s
  filter_upwards [hall] with ω hω
  ext i
  exact hω i

/-- Check of `IsPredictableImage`: for `V_s = s` the process `X ∘ V⁻¹` is `X`, if `X` is a
semi-martingale with `X_0 = 0`. -/
theorem isPredictableImage_id {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsPredictableImage 𝓕 P X (fun s _ ↦ s) X := by
  simp only [IsPredictableImage, IsTerminalPredictableIntegral]
  intro t i
  let Xi : ℝ≥0 → Ω → ℝ := fun s ω ↦ X s ω i
  have hXi : IsSemimartingale 𝓕 P Xi := hX i
  have hI1 : IsPredictableIntegral 𝓕 P Xi (fun _ _ ↦ (1 : ℝ)) (fun s ω ↦ Xi s ω - Xi 0 ω) :=
    Kallenberg.Internal.Semimartingales.isPredictableIntegral_one h𝓕 hXi
  have hstop := (isPredictableIntegral_stoppedProcess h𝓕 hI1 (isStoppingTime_const 𝓕 t)).2
  have hVeq : (fun (s : ℝ≥0) (ω : Ω) ↦
        {ω | (s : WithTop ℝ≥0) ≤ (fun _ : Ω ↦ (t : WithTop ℝ≥0)) ω}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun (s : ℝ≥0) (_ : Ω) ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) s := by
    funext s ω
    by_cases hs : s ≤ t
    · have hmem : ω ∈ {ω : Ω | (s : WithTop ℝ≥0) ≤ (fun _ : Ω ↦ (t : WithTop ℝ≥0)) ω} :=
        WithTop.coe_le_coe.2 hs
      have hmem' : s ∈ Set.Iic t := hs
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hnot : ω ∉ {ω : Ω | (s : WithTop ℝ≥0) ≤ (fun _ : Ω ↦ (t : WithTop ℝ≥0)) ω} := by
        change ¬ ((s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0))
        exact not_le.mpr (WithTop.coe_lt_coe.2 (lt_of_not_ge hs))
      have hnot' : s ∉ Set.Iic t := hs
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot']
  rw [hVeq] at hstop
  refine ⟨stoppedProcess (fun s ω ↦ Xi s ω - Xi 0 ω) (fun _ : Ω ↦ (t : WithTop ℝ≥0)), hstop, ?_⟩
  filter_upwards [hX₀] with ω h0
  have heq : (fun s : ℝ≥0 ↦ stoppedProcess (fun s ω ↦ Xi s ω - Xi 0 ω)
        (fun _ : Ω ↦ (t : WithTop ℝ≥0)) s ω) =ᶠ[atTop] fun _ ↦ X t ω i := by
    filter_upwards [eventually_ge_atTop t] with s hs
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_eq_right hs]
    simp [Xi, h0]
  exact tendsto_const_nhds.congr' heq.symm

/-- Check of `IsPredictableImageOnUnitInterval`: `(X ∘ V⁻¹)_t` is the value at the time `1` of the
integral of `1 {V_s ≤ t}` with respect to `X`. No limit is needed. -/
theorem isPredictableImageOnUnitInterval_iff {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} {V : I → Ω → I} {Y : I → Ω → EuclideanSpace ℝ (Fin d)} :
    IsPredictableImageOnUnitInterval 𝓕 P X V Y ↔ ∀ (t : I) (i : Fin d), ∃ J : ℝ≥0 → Ω → ℝ,
      IsPredictableIntegral 𝓕.extendUnitInterval P (fun s ω ↦ X (unitInterval.capOne s) ω i)
        (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V (unitInterval.capOne s) ω)) J ∧ ∀ᵐ ω ∂P, Y t ω i = J 1 ω := by
  have hExt := isRightContinuous_and_isCompleteFor_extendUnitInterval h𝓕
  have : 𝓕.extendUnitInterval.IsRightContinuous := hExt.1
  have hComplete : 𝓕.extendUnitInterval.IsCompleteFor P := hExt.2
  have hcap (s : ℝ≥0) (hs : 1 ≤ s) : unitInterval.capOne s = unitInterval.capOne 1 :=
    (capOne_of_one_le hs).trans (capOne_of_one_le le_rfl).symm
  have htail : ∀ i : Fin d, ∀ s : ℝ≥0, 1 ≤ s → ∀ ω : Ω,
      (fun s ω ↦ X (unitInterval.capOne s) ω i) s ω = (fun s ω ↦ X (unitInterval.capOne s) ω i) 1 ω := by
    intro i s hs ω
    change X (unitInterval.capOne s) ω i = X (unitInterval.capOne 1) ω i
    rw [hcap s hs]
  simp only [IsPredictableImageOnUnitInterval, IsPredictableImage, IsTerminalPredictableIntegral]
  constructor
  · intro hY t i
    obtain ⟨J, hJ, hlim⟩ := hY t i
    refine ⟨J, hJ, ?_⟩
    have hconst := isPredictableIntegral_eq_at_one_of_eq_of_ge_one (𝓕 := 𝓕.extendUnitInterval)
      (P := P) hComplete (V := fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V (unitInterval.capOne s) ω))
      (htail i) hJ
    filter_upwards [hlim, hconst] with ω hlimω hconstω
    have heq : (fun s : ℝ≥0 ↦ J s ω) =ᶠ[atTop] fun _ ↦ J 1 ω :=
      (eventually_ge_atTop (1 : ℝ≥0)).mono fun s hs ↦ hconstω s hs
    have hlim1 : Tendsto (fun s : ℝ≥0 ↦ J s ω) atTop (𝓝 (J 1 ω)) :=
      tendsto_const_nhds.congr' heq.symm
    exact tendsto_nhds_unique hlimω hlim1
  · intro hY t i
    obtain ⟨J, hJ, hYJ⟩ := hY t i
    refine ⟨J, hJ, ?_⟩
    have hconst := isPredictableIntegral_eq_at_one_of_eq_of_ge_one (𝓕 := 𝓕.extendUnitInterval)
      (P := P) hComplete (V := fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V (unitInterval.capOne s) ω))
      (htail i) hJ
    filter_upwards [hYJ, hconst] with ω hYJω hconstω
    have heq : (fun s : ℝ≥0 ↦ J s ω) =ᶠ[atTop] fun _ ↦ J 1 ω :=
      (eventually_ge_atTop (1 : ℝ≥0)).mono fun s hs ↦ hconstω s hs
    have hlim1 : Tendsto (fun s : ℝ≥0 ↦ J s ω) atTop (𝓝 (J 1 ω)) :=
      tendsto_const_nhds.congr' heq.symm
    rw [hYJω]
    exact hlim1

end Kallenberg.Internal.StochasticIntegrators
