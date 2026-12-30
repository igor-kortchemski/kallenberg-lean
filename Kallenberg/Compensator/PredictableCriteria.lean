/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Internal.Compensator.MarkedMeasures
public import Kallenberg.Internal.Compensator.Augmentation
public import Kallenberg.Internal.Compensator.DualPredictable
public import Kallenberg.Internal.Compensator.PredictableTimeCriteria
public import Kallenberg.Internal.Compensator.ContinuousMartingales

/-! # Criteria of predictability

[kallenberg2021], 10.13 to 10.16.

The module begins with checks of the definitions for random measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S]

/-- Check of `Measure.IsPurelyAtomic`: a σ-finite measure is purely atomic iff it is carried by a
countable set. -/
theorem isPurelyAtomic_iff_exists_countable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] (μ : Measure E)
    [SigmaFinite μ] : μ.IsPurelyAtomic ↔ ∃ C : Set E, C.Countable ∧ μ Cᶜ = 0 := by
  exact Kallenberg.Internal.Compensator.isPurelyAtomic_iff_exists_countable μ

/-- Check of `IsQuasiLeftContinuous` and `HasAccessibleJumps`: for an optional time `τ > 0`, the
process `1 {τ ≤ t}` is quasi-left-continuous iff `τ` is totally inaccessible, and has accessible
jumps iff `τ` is accessible. -/
theorem isQuasiLeftContinuous_timeProcess_iff {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    (IsQuasiLeftContinuous 𝓕 P (timeProcess τ) ↔ IsTotallyInaccessibleTime 𝓕 P τ) ∧
      (HasAccessibleJumps 𝓕 P (timeProcess τ) ↔ IsAccessibleTime 𝓕 P τ) := by
  have _ := ‹IsProbabilityMeasure P›
  exact Kallenberg.Internal.Compensator.isQuasiLeftContinuous_timeProcess_iff hτ hpos

/-- Check of `Filtration.IsQuasiLeftContinuous`: the σ-fields `𝓕_{τ-}` and `𝓕_τ` agree on the whole
of `Ω` for all predictable times iff the filtration is quasi-left-continuous and every event belongs
to `⨆ t, 𝓕 t`. -/
theorem forall_strictPast_eq_iff :
    (∀ τ, IsPredictableTime 𝓕 P τ → ∀ hτ : IsStoppingTime 𝓕 τ, 𝓕.strictPast τ = hτ.ambientSpace) ↔
      𝓕.IsQuasiLeftContinuous P ∧ ⨆ t, 𝓕 t = m := by
  have _ := ‹IsProbabilityMeasure P›
  exact Kallenberg.Internal.Compensator.forall_strictPast_eq_iff

/-- Check of `IsRightContinuousCondExpProcess`: for a right-continuous and complete filtration and
an integrable `f`, such a version exists, is a martingale, and is unique up to indistinguishability.
-/
theorem exists_isRightContinuousCondExpProcess_and_unique [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {f : Ω → ℝ}
    (hf : Integrable f P) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P f M) ∧
      ∀ M M' : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P f M → IsRightContinuousCondExpProcess 𝓕 P f M' →
        Martingale M 𝓕 P ∧ Indistinguishable P M M' := by
  exact Kallenberg.Internal.Compensator.exists_isRightContinuousCondExpProcess_and_unique h𝓕 hf

/-- [kallenberg2021], before Theorem 10.17: increasing processes and adapted random measures on
`(0, ∞)` are identified by `X_t = ξ (0, t]`. The measure of a process is its Lebesgue–Stieltjes
measure. -/
theorem isTimeRandomMeasure_pathMeasure_and_massProcess :
    (∀ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A →
      IsTimeRandomMeasure (fun ω ↦ pathMeasure fun t ↦ A t ω) ∧
        massProcess (fun ω ↦ pathMeasure fun t ↦ A t ω) = A) ∧
      ∀ ξ : Ω → Measure ℝ≥0, IsTimeRandomMeasure ξ → Adapted 𝓕 (massProcess ξ) →
        IsIncreasingProcess 𝓕 (massProcess ξ) ∧ ∀ ω, pathMeasure (fun t ↦ massProcess ξ t ω) = ξ ω := by
  exact Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess

/-- Check of `IsQuasiLeftContinuousMeasure`: a random measure on `(0, ∞)` is quasi-left-continuous
iff its process is, and a purely atomic one is accessible iff its process has accessible jumps. -/
theorem isQuasiLeftContinuousMeasure_iff {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    (IsQuasiLeftContinuousMeasure 𝓕 P ξ ↔ IsQuasiLeftContinuous 𝓕 P (massProcess ξ)) ∧
      (IsAccessibleMeasure 𝓕 P ξ ↔
        (∀ᵐ ω ∂P, (ξ ω).IsPurelyAtomic) ∧ HasAccessibleJumps 𝓕 P (massProcess ξ)) := by
  have _ := ‹IsProbabilityMeasure P›
  exact Kallenberg.Internal.Compensator.isQuasiLeftContinuousMeasure_iff hξ

/-- A random measure on `(0, ∞) × S` is a kernel from `Ω` to `ℝ≥0 × S` without mass on `{0} × S`,
and finite on every `[0, t] × B` with `B` bounded. -/
theorem isMarkedRandomMeasure_iff_kernel [Bornology S] [LocalizedSpace S] (ξ : Ω → Measure (ℝ≥0 × S)) :
    IsMarkedRandomMeasure ξ ↔ (∃ κ : Kernel Ω (ℝ≥0 × S), ∀ ω, κ ω = ξ ω) ∧
      (∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0) ∧
        ∀ ω (t : ℝ≥0) B, MeasurableSet B → Bornology.IsBounded B → ξ ω (Set.Icc 0 t ×ˢ B) < ∞ := by
  exact Kallenberg.Internal.Compensator.isMarkedRandomMeasure_iff_kernel ξ

/-- A random measure on `(0, ∞) × S` is a random element of the space of locally finite measures on
`ℝ≥0 × S`, without mass on `{0} × S`. -/
theorem isMarkedRandomMeasure_iff_exists_boundedlyFiniteMeasure [Bornology S] [LocalizedSpace S] (ξ : Ω → Measure (ℝ≥0 × S)) :
    IsMarkedRandomMeasure ξ ↔
      (∃ ζ : Ω → BoundedlyFiniteMeasure (ℝ≥0 × S), Measurable ζ ∧ ∀ ω, (ζ ω).toMeasure = ξ ω) ∧
        ∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0 := by
  exact Kallenberg.Internal.Compensator.isMarkedRandomMeasure_iff_exists_boundedlyFiniteMeasure ξ

/-- A random measure on `(0, ∞)` is a random measure on `(0, ∞) × S` where `S` has one point, with
the same process and the same compensators. -/
theorem isTimeRandomMeasure_iff_unit (ξ η : Ω → Measure ℝ≥0) :
    (IsTimeRandomMeasure ξ ↔ IsMarkedRandomMeasure fun ω ↦ (ξ ω).map fun t ↦ (t, ())) ∧
      massProcess ξ = markProcess (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) Set.univ ∧
        (IsTimeRandomMeasure ξ ∧ IsTimeRandomMeasure η ∧ IsCompensator 𝓕 P (massProcess ξ) (massProcess η) ↔
          IsCompensatorMeasure 𝓕 P (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) fun ω ↦ (η ω).map fun t ↦ (t, ())) := by
  have _ := ‹IsProbabilityMeasure P›
  exact Kallenberg.Internal.Compensator.isTimeRandomMeasure_iff_unit ξ η

/-- For an adapted random measure `ξ` on `(0, ∞) × S` and a bounded `B`, the process `ξ_t B` is an
increasing process. -/
theorem isIncreasingProcess_markProcess [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ) {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    IsIncreasingProcess 𝓕 (markProcess ξ B) := by
  exact Kallenberg.Internal.Compensator.isIncreasingProcess_markProcess hξ hadapted hB hb

/-- Check of `IsPredictableOnMarks`: the product of a predictable process and of a measurable
function of the mark is predictable. -/
theorem isPredictableOnMarks_mul {v : ℝ≥0 → Ω → ℝ≥0∞} (hv : Measurable[𝓕.predictable] (Function.uncurry v))
    {f : S → ℝ≥0∞} (hf : Measurable f) : IsPredictableOnMarks 𝓕 fun t ω s ↦ v t ω * f s := by
  exact Kallenberg.Internal.Compensator.isPredictableOnMarks_mul hv hf

/-- Check of `Filtration.ofRandomMeasure`: its usual augmentation makes `ξ` adapted, and is the
smallest right-continuous and complete filtration, on the completed space, with this property. -/
theorem isLeast_augmentation_ofRandomMeasure [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) :
    (((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P).IsRightContinuous ∧
      ((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P).IsCompleteFor P.completion ∧
        IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) ((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P) ξ) ∧
      ∀ 𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)),
        𝓗.IsRightContinuous → 𝓗.IsCompleteFor P.completion → IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) 𝓗 ξ →
          (Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P ≤ 𝓗 := by
  exact Kallenberg.Internal.Compensator.isLeast_augmentation_ofRandomMeasure hξ

end Checks

/-! ### 10.13: dual predictable projection -/

section DualProjection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.13: for locally integrable increasing processes `X`, `Y`, with `Y`
predictable, `Y` is a compensator of `X` iff `E ∫ V dX = E ∫ V dY` for every predictable `V ≥ 0`.
The values of `V` and the expectations are in `[0, ∞]`. -/
theorem isCompensator_iff_lintegral_eq (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X)
    (hXint : HasLocallyIntegrableLimit 𝓕 P X) (hY : IsIncreasingProcess 𝓕 Y) (hYint : HasLocallyIntegrableLimit 𝓕 P Y)
    (hYpred : IsStronglyPredictable 𝓕 Y) :
    IsCompensator 𝓕 P X Y ↔ ∀ V : ℝ≥0 → Ω → ℝ≥0∞, Measurable[𝓕.predictable] (Function.uncurry V) →
      ∫⁻ ω, stieltjesLIntegral V X ω ∂P = ∫⁻ ω, stieltjesLIntegral V Y ω ∂P := by
  exact Kallenberg.Internal.Compensator.isCompensator_iff_lintegral_eq h𝓕 hX hXint hY hYint hYpred

end DualProjection

/-! ### 10.14 to 10.16: predictable times and predictable martingales -/

section PredictableTimes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.14: for an optional time `τ`, equivalence of: (i) `τ` is
predictable; (ii) the process `1 {τ ≤ t}` is predictable; (iii) `E ΔM_τ = 0` for every bounded
martingale `M`, where `ΔM_τ` is `0` on `{τ = ∞}`, and also on `{τ = 0}` since `ΔM_0 = 0`. -/
theorem isPredictableTime_tfae (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    [IsPredictableTime 𝓕 P τ,
      IsStronglyPredictable 𝓕 (timeProcess τ),
      ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0].TFAE := by
  exact Kallenberg.Internal.Compensator.isPredictableTime_tfae h𝓕 hτ

/-- [kallenberg2021], Corollary 10.15: the restriction of a predictable time `τ` to an event of
`𝓕_{τ-}` is predictable. -/
theorem isPredictableTime_restrictTime (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsPredictableTime 𝓕 P τ)
    {A : Set Ω} (hA : MeasurableSet[𝓕.strictPast τ] A) : IsPredictableTime 𝓕 P (restrictTime τ A) := by
  exact Kallenberg.Internal.Compensator.isPredictableTime_restrictTime h𝓕 hτ hA

/-- [kallenberg2021], Proposition 10.16: a right-continuous local martingale is predictable iff it
is almost surely continuous. All paths are right-continuous, since predictability allows no null
set. -/
theorem isStronglyPredictable_iff_ae_continuous (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) :
    IsStronglyPredictable 𝓕 M ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  exact Kallenberg.Internal.Compensator.isStronglyPredictable_iff_ae_continuous h𝓕 hM hrc

/-- [kallenberg2021], Proposition 10.16, the direct implication, for a local martingale whose paths
are only almost surely right-continuous. -/
theorem ae_continuous_of_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hpred : IsStronglyPredictable 𝓕 M) : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  exact Kallenberg.Internal.Compensator.ae_continuous_of_isStronglyPredictable h𝓕 hM hrc hpred

end PredictableTimes

end Kallenberg

