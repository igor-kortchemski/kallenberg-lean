/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.JumpDecomposition
public import Kallenberg.Internal.Compensator.TimeCompensator
public import Kallenberg.Internal.Compensator.QuasiLeftContinuity

/-! # Decomposition of random measures and quasi-left-continuity

[kallenberg2021], 10.17 to 10.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### 10.17: decomposition of random measures on the half-line -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {ξ : Ω → Measure ℝ≥0}

/-- [kallenberg2021], Theorem 10.17 (i), existence: an adapted random measure `ξ` on `(0, ∞)`,
locally integrable or not, is almost surely a sum `ξc + ξq + ξa`, where `ξc` is diffuse, `ξq + ξa`
is purely atomic, `ξq` is quasi-left-continuous and `ξa` is accessible. The three parts are adapted
random measures. -/
theorem exists_isJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) :
    ∃ ξc ξq ξa : Ω → Measure ℝ≥0, IsJumpDecomposition 𝓕 P ξ ξc ξq ξa ∧
      (IsTimeRandomMeasure ξc ∧ Adapted 𝓕 (massProcess ξc)) ∧
        (IsTimeRandomMeasure ξq ∧ Adapted 𝓕 (massProcess ξq)) ∧
          IsTimeRandomMeasure ξa ∧ Adapted 𝓕 (massProcess ξa) := by
  exact Kallenberg.Internal.Compensator.exists_isJumpDecomposition h𝓕 hξ hadapted

/-- [kallenberg2021], Theorem 10.17 (i), uniqueness: the three parts are almost surely unique. They
are not assumed to be adapted. -/
theorem isJumpDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) {ξc ξq ξa ηc ηq ηa : Ω → Measure ℝ≥0}
    (h : IsJumpDecomposition 𝓕 P ξ ξc ξq ξa) (h' : IsJumpDecomposition 𝓕 P ξ ηc ηq ηa) :
    ∀ᵐ ω ∂P, ξc ω = ηc ω ∧ ξq ω = ηq ω ∧ ξa ω = ηa ω := by
  exact Kallenberg.Internal.Compensator.isJumpDecomposition_unique h𝓕 hξ hadapted h h'

/-- [kallenberg2021], Theorem 10.17 (ii): the accessible part is almost surely carried by the union
of the graphs of countably many predictable times. These graphs are pairwise disjoint, for every
`ω`. A time equal to `⊤` has an empty graph. -/
theorem exists_isPredictableTime_accessible_part (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) {ξc ξq ξa : Ω → Measure ℝ≥0} (h : IsJumpDecomposition 𝓕 P ξ ξc ξq ξa) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ timeGraph (τ n)) ∧
        ∀ᵐ ω ∂P, ξa ω {t | (t, ω) ∉ ⋃ n, timeGraph (τ n)} = 0 := by
  exact Kallenberg.Internal.Compensator.exists_isPredictableTime_accessible_part h𝓕 hξ hadapted h

/-- [kallenberg2021], before Theorem 10.17: an adapted, locally integrable random measure on
`(0, ∞)` has a compensator, which is a random measure on `(0, ∞)`, and is almost surely unique. -/
theorem exists_isCompensator_massProcess (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) (hint : HasLocallyIntegrableLimit 𝓕 P (massProcess ξ)) :
    ∃ η : Ω → Measure ℝ≥0, (IsTimeRandomMeasure η ∧ IsCompensator 𝓕 P (massProcess ξ) (massProcess η)) ∧
      ∀ η' : Ω → Measure ℝ≥0, IsTimeRandomMeasure η' → IsCompensator 𝓕 P (massProcess ξ) (massProcess η') →
        ∀ᵐ ω ∂P, η' ω = η ω := by
  exact Kallenberg.Internal.Compensator.exists_isCompensator_massProcess h𝓕 hξ hadapted hint

/-- [kallenberg2021], Theorem 10.17 (iii): let `ξ` be an adapted random measure on `(0, ∞)` with
compensator `η`; then `ξ` is locally integrable. The compensator of `ξc + ξq` is the diffuse part of
`η`, the restriction of `η` to the complement of its atoms. Moreover `ξ` is quasi-left-continuous
iff `η` is almost surely continuous. -/
theorem isCompensator_diffuse_part_and_iff (h𝓕 : 𝓕.IsCompleteFor P) {η : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) (hη : IsTimeRandomMeasure η)
    (hcomp : IsCompensator 𝓕 P (massProcess ξ) (massProcess η)) :
    (∀ ξc ξq ξa : Ω → Measure ℝ≥0, IsJumpDecomposition 𝓕 P ξ ξc ξq ξa →
      IsCompensator 𝓕 P (massProcess fun ω ↦ ξc ω + ξq ω)
        (massProcess fun ω ↦ (η ω).restrict (Measure.atoms (η ω))ᶜ)) ∧
      (IsQuasiLeftContinuousMeasure 𝓕 P ξ ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ massProcess η t ω) := by
  exact Kallenberg.Internal.Compensator.isCompensator_diffuse_part_and_iff h𝓕 hξ hadapted hη hcomp

end Decomposition

/-! ### 10.18: compensation of optional times -/

section TimeCompensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Corollary 10.18 (i): an optional time `τ` with compensator `A` is predictable
iff, almost surely, `A` is constant apart from a possible unit jump. The constant is `A_0 = 0`, and
`s = ⊤` means that there is no jump. This part holds without restriction on `{τ = 0}`. -/
theorem isPredictableTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsPredictableTime 𝓕 P τ ↔
      ∀ᵐ ω ∂P, ∃ s : WithTop ℝ≥0, ∀ t : ℝ≥0, A t ω = {r : ℝ≥0 | s ≤ r}.indicator (fun _ ↦ 1) t := by
  exact Kallenberg.Internal.Compensator.isPredictableTime_iff_compensator h𝓕 hτ hA

/-- [kallenberg2021], Corollary 10.18 (ii): an optional time `τ` with compensator `A` is accessible
iff `A` is almost surely purely discontinuous, that is, its Lebesgue–Stieltjes measure is purely
atomic. This part holds without restriction on `{τ = 0}`. -/
theorem isAccessibleTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : ℝ≥0 → Ω → ℝ} (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsAccessibleTime 𝓕 P τ ↔ ∀ᵐ ω ∂P, (pathMeasure fun t ↦ A t ω).IsPurelyAtomic := by
  exact Kallenberg.Internal.Compensator.isAccessibleTime_iff_compensator h𝓕 hτ hA

/-- [kallenberg2021], Corollary 10.18 (iii): an optional time `τ > 0` with compensator `A` is
totally inaccessible iff `A` is almost surely continuous. For the time `0`, see
`compensator_zero_time_counterexample`. -/
theorem isTotallyInaccessibleTime_iff_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hpos : ∀ᵐ ω ∂P, 0 < τ ω) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) :
    IsTotallyInaccessibleTime 𝓕 P τ ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
  exact Kallenberg.Internal.Compensator.isTotallyInaccessibleTime_iff_compensator h𝓕 hτ hpos hA

/-- [kallenberg2021], Corollary 10.18 (iv): for an optional time `τ > 0` with compensator `A`, the
accessible part of `τ` is `τ_D`, where `D = {ΔA_τ > 0, τ < ∞}`. In the sense of Proposition 10.4:
`D` belongs to `𝓕_τ`, `τ_D` is accessible, and `τ` is totally inaccessible off `D`. For the time
`0`, see `compensator_zero_time_counterexample`. -/
theorem isAccessibleTime_restrictTime_compensator [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hpos : ∀ᵐ ω ∂P, 0 < τ ω) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCompensator 𝓕 P (timeProcess τ) A) {D : Set Ω}
    (hD : D = {ω | ∃ t : ℝ≥0, τ ω = t ∧ 0 < pathJump (fun s ↦ A s ω) t}) :
    MeasurableSet[hτ.ambientSpace] D ∧ D ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime τ D) ∧ IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Dᶜ) := by
  exact Kallenberg.Internal.Compensator.isAccessibleTime_restrictTime_compensator h𝓕 hτ hpos hA hD

/-- [kallenberg2021], Corollary 10.18: the parts (iii) and (iv), read without `τ > 0`, fail for the
time `τ = 0`, for every filtration. Its compensator is `0`, since compensators start from `0`. It is
continuous, but `τ` is not totally inaccessible. The set `D` of (iv) is empty, and `τ` is not
totally inaccessible off `D`. -/
theorem compensator_zero_time_counterexample (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsStoppingTime 𝓕 (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∧
      IsCompensator 𝓕 P (timeProcess fun _ ↦ 0) (fun _ _ ↦ 0) ∧
        (Continuous fun _ : ℝ≥0 ↦ (0 : ℝ)) ∧
          ¬ IsTotallyInaccessibleTime 𝓕 P (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∧
            {_ω : Ω | ∃ t : ℝ≥0, (0 : WithTop ℝ≥0) = t ∧ 0 < pathJump (fun _ : ℝ≥0 ↦ (0 : ℝ)) t} = ∅ ∧
              ¬ IsTotallyInaccessibleTime 𝓕 P (restrictTime (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ∅ᶜ) := by
  exact Kallenberg.Internal.Compensator.compensator_zero_time_counterexample 𝓕 P

end TimeCompensator

/-! ### 10.19: quasi-left-continuous filtrations -/

section QuasiLeftContinuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Proposition 10.19: equivalence of: (i) every accessible time is predictable;
(ii) `𝓕_{τ-} = 𝓕_τ` on `{τ < ∞}` for every predictable time `τ`; (iii) for every martingale `M`,
almost surely right-continuous with left limits, and every predictable time `τ`, almost surely
`ΔM_τ = 0` where `τ < ∞`. -/
theorem isQuasiLeftContinuous_filtration_tfae [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) :
    [∀ τ, IsAccessibleTime 𝓕 P τ → IsPredictableTime 𝓕 P τ,
      𝓕.IsQuasiLeftContinuous P,
      ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
        IsQuasiLeftContinuous 𝓕 P M].TFAE := by
  exact Kallenberg.Internal.Compensator.isQuasiLeftContinuous_filtration_tfae h𝓕

/-- [kallenberg2021], Proposition 10.19, closing sentence, first part: if every event belongs to
`𝓕_∞ = ⨆ t, 𝓕 t`, then `𝓕_{τ-}` and `𝓕_τ` have the same trace on `{τ = ∞}`, for every optional time
`τ`. -/
theorem measurableSet_strictPast_inter_top_iff (hm : ⨆ t, 𝓕 t = m) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (A : Set Ω) :
    MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ ω = ⊤}) ↔ MeasurableSet[hτ.ambientSpace] (A ∩ {ω | τ ω = ⊤}) := by
  exact Kallenberg.Internal.Compensator.measurableSet_strictPast_inter_top_iff hm hτ A

/-- [kallenberg2021], Proposition 10.19, closing sentence, second part: if every event belongs to
`𝓕_∞ = ⨆ t, 𝓕 t`, then the relation (ii) extends to the whole of `Ω`: the filtration is
quasi-left-continuous iff `𝓕_{τ-} = 𝓕_τ` for every predictable time `τ`. -/
theorem isQuasiLeftContinuous_filtration_iff_eq (hm : ⨆ t, 𝓕 t = m) :
    𝓕.IsQuasiLeftContinuous P ↔
      ∀ τ, IsPredictableTime 𝓕 P τ → ∀ hτ : IsStoppingTime 𝓕 τ, 𝓕.strictPast τ = hτ.ambientSpace := by
  have _ := ‹IsProbabilityMeasure P›
  exact Kallenberg.Internal.Compensator.isQuasiLeftContinuous_filtration_iff_eq hm

end QuasiLeftContinuous

end Kallenberg

