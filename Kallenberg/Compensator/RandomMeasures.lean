/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.NormInequality
public import Kallenberg.Internal.Compensator.MarkedCompensator
public import Kallenberg.Internal.Compensator.PredictableMeasures
public import Kallenberg.Internal.Compensator.InducedFiltration

/-! # Norm inequalities and compensators of random measures

[kallenberg2021], 10.20 to 10.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### 10.20: the norm relation -/

section NormRelation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 10.20 (Garsia, Neveu), for integrable variables. Let `A` be a
predictable process with `A_0 = 0`, nondecreasing, and right-continuous or left-continuous, and let
`ζ ≥ 0`. Let `M` and `Z` be right-continuous versions of `E(A_∞ | 𝓕 t)` and `E(ζ | 𝓕 t)`. Condition
(4) is that, almost surely, `M_t - A_t ≤ Z_t` for all `t` together. Then `‖A_∞‖_p ≤ p ‖ζ‖_p` for
`p ≥ 1`. For `p = ∞` the right side is `∞`, unless `ζ = 0`. -/
theorem eLpNorm_terminalValue_le (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A) {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : 0 ≤ᵐ[P] ζ) {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P := by
  exact Kallenberg.Internal.Compensator.eLpNorm_terminalValue_le h𝓕 hpred hmono hreg hint hζ hζ0 hM hZ hle hp

/-- [kallenberg2021], Proposition 10.20, with no integrability: the conditional expectations are
taken in `[0, ∞]`, and condition (4) is written `M_t ≤ Z_t + A_t`, almost surely for all `t`
together, for right-continuous versions `M`, `Z` with values in `[0, ∞]`. -/
theorem eLpNorm_terminalValue_le_of_condLExp (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable 𝓕 A) (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    {ζ : Ω → ℝ≥0∞} (hζ : Measurable ζ) {M Z : ℝ≥0 → Ω → ℝ≥0∞} (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) (hZ : ∀ t, Z t =ᵐ[P] P⁻[ζ | 𝓕 t])
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P := by
  exact Kallenberg.Internal.Compensator.eLpNorm_terminalValue_le_of_condLExp h𝓕 hpred hmono hreg hζ hM hMrc hZ hZrc hle hp

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Proposition 10.20, first remark: a left-continuous process is predictable iff
it is adapted. -/
theorem isStronglyPredictable_iff_adapted_of_isLeftContinuous {A : ℝ≥0 → Ω → ℝ}
    (hlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω) : IsStronglyPredictable 𝓕 A ↔ Adapted 𝓕 A := by
  exact Kallenberg.Internal.Compensator.isStronglyPredictable_iff_adapted_of_isLeftContinuous hlc

/-- [kallenberg2021], Proposition 10.20, second remark: let `A` be an integrable increasing process,
let `M` be a right-continuous version of `E(A_∞ | 𝓕 t)`, so that `M - A` is the super-martingale on
the left of (4), and let `ζ = sup_t |M_t - A_t|`. If `ζ` is integrable, then (4) holds with this
`ζ`. If `A` is predictable, then `‖A_∞‖_p ≤ p ‖ζ‖_p` for `p ≥ 1`, whether `ζ` is integrable or not.
-/
theorem potential_le_condExp_iSup (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hint : HasIntegrableLimit P A) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) :
    (∫⁻ ω, ⨆ t, ‖M t ω - A t ω‖ₑ ∂P < ∞ →
      ∀ Z : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) Z →
        ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) ∧
      (IsStronglyPredictable 𝓕 A → ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (terminalValue A) p P ≤ p * eLpNorm (fun ω ↦ ⨆ t, ‖M t ω - A t ω‖ₑ) p P) := by
  exact Kallenberg.Internal.Compensator.potential_le_condExp_iSup h𝓕 hA hint hM

/-- [kallenberg2021], Proposition 10.20, last remark: let `A` be the compensator of an increasing
process `X`. If `X` is integrable, then so is `A`, and (4) holds with `ζ = X_∞`. In all cases
`‖A_∞‖_p ≤ p ‖X_∞‖_p` for `p ≥ 1`. -/
theorem potential_le_condExp_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) :
    (HasIntegrableLimit P X → HasIntegrableLimit P A ∧
      ∀ M Z : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M →
        IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue X ω).toReal) Z → ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (terminalValue A) p P ≤ p * eLpNorm (terminalValue X) p P := by
  exact Kallenberg.Internal.Compensator.potential_le_condExp_of_isCompensator h𝓕 hX hA

/-- [kallenberg2021], Proposition 10.20, second remark, with no integrability: for an increasing
process `A` and a right-continuous version `M` of `E(A_∞ | 𝓕 t)` with values in `[0, ∞]`, condition
(4), written `M_t ≤ Z_t + A_t`, holds with `ζ = sup_t (M_t - A_t)`, almost surely for all `t`
together. -/
theorem potential_le_condLExp_iSup (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {M Z : ℝ≥0 → Ω → ℝ≥0∞} (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[fun ω ↦ ⨆ s, (M s ω - ENNReal.ofReal (A s ω)) | 𝓕 t])
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
  exact Kallenberg.Internal.Compensator.potential_le_condLExp_iSup h𝓕 hA hM hMrc hZ hZrc

/-- [kallenberg2021], Proposition 10.20, last remark, with no integrability: for the compensator `A`
of an increasing process `X`, condition (4), written `M_t ≤ Z_t + A_t`, holds with `ζ = X_∞`, almost
surely for all `t` together, for right-continuous versions `M` of `E(A_∞ | 𝓕 t)` and `Z` of
`E(X_∞ | 𝓕 t)` with values in `[0, ∞]`. -/
theorem potential_le_condLExp_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) {M Z : ℝ≥0 → Ω → ℝ≥0∞}
    (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t]) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[terminalValue X | 𝓕 t]) (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
  exact Kallenberg.Internal.Compensator.potential_le_condLExp_of_isCompensator h𝓕 hX hA hM hMrc hZ hZrc

end NormRelation

/-! ### 10.21: compensation of random measures -/

section MarkedCompensator

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure (ℝ≥0 × S)}

/-- [kallenberg2021], before Theorem 10.21: for an adapted, locally integrable random measure `ξ`
and a predictable random measure `η` on `(0, ∞) × S`, `η` is a compensator of `ξ` iff
`E ∫ V dξ = E ∫ V dη` for every predictable process `V ≥ 0` on `ℝ₊ × S`. -/
theorem isCompensatorMeasure_iff_lintegral_eq (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedRandomMeasure ξ)
    (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) (hη : IsMarkedRandomMeasure η)
    (hpred : IsPredictableMeasure 𝓕 η) :
    IsCompensatorMeasure 𝓕 P ξ η ↔ ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
      ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P := by
  exact Kallenberg.Internal.Compensator.isCompensatorMeasure_iff_lintegral_eq h𝓕 hξ hadapted hint hη hpred

/-- [kallenberg2021], Theorem 10.21 (Grigelionis, Jacod): for an adapted, locally integrable random
measure `ξ` on `(0, ∞) × S`, with `S` Borel, there is an almost surely unique predictable random
measure `η` with `E ∫ V dξ = E ∫ V dη` for every predictable process `V ≥ 0` on `ℝ₊ × S`. -/
theorem exists_isPredictableMeasure_lintegral_eq [StandardBorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) :
    ∃ η : Ω → Measure (ℝ≥0 × S), (IsMarkedRandomMeasure η ∧ IsPredictableMeasure 𝓕 η ∧
      ∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
        ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η ω ∂P) ∧
      ∀ η' : Ω → Measure (ℝ≥0 × S), IsMarkedRandomMeasure η' → IsPredictableMeasure 𝓕 η' →
        (∀ V : ℝ≥0 → Ω → S → ℝ≥0∞, IsPredictableOnMarks 𝓕 V →
          ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V η' ω ∂P) → ∀ᵐ ω ∂P, η' ω = η ω := by
  exact Kallenberg.Internal.Compensator.exists_isPredictableMeasure_lintegral_eq h𝓕 hξ hadapted hint

/-- [kallenberg2021], before and in Theorem 10.21: an adapted, locally integrable random measure on
`(0, ∞) × S`, with `S` Borel, has a compensator, defined through the processes `ξ_t B`, and it is
almost surely unique. -/
theorem exists_isCompensatorMeasure_and_unique [StandardBorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ) (hint : IsLocallyIntegrableMeasure 𝓕 P ξ) :
    ∃ η : Ω → Measure (ℝ≥0 × S), IsCompensatorMeasure 𝓕 P ξ η ∧
      ∀ η' : Ω → Measure (ℝ≥0 × S), IsCompensatorMeasure 𝓕 P ξ η' → ∀ᵐ ω ∂P, η' ω = η ω := by
  exact Kallenberg.Internal.Compensator.exists_isCompensatorMeasure_and_unique h𝓕 hξ hadapted hint

end MarkedCompensator

/-! ### 10.22: predictable random measures -/

section PredictableMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 10.22 (i), first part: for a predictable random measure `ξ` and a
predictable process `V ≥ 0` on `(0, ∞) × S`, the processes `(V · ξ)_t B` are predictable, with
values in `[0, ∞]`, for every measurable `B`, bounded or not. -/
theorem measurable_predictable_weightedMeasure [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V) {B : Set S} (hB : MeasurableSet B) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) := by
  exact Kallenberg.Internal.Compensator.measurable_predictable_weightedMeasure hξ hpred hV hB

/-- [kallenberg2021], Lemma 10.22 (i), second part: if moreover `V · ξ` is finite on the sets
`(0, t] × B`, `B` bounded, then it is a predictable random measure on `(0, ∞) × S`. This finiteness
is a hypothesis here, see `exists_weightedMeasure_eq_top`. -/
theorem isPredictableMeasure_weightedMeasure [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V)
    (hfin : ∀ ω (t : ℝ≥0) B, MeasurableSet B → Bornology.IsBounded B →
      weightedMeasure V ξ ω (Set.Ioc 0 t ×ˢ B) < ∞) :
    IsMarkedRandomMeasure (weightedMeasure V ξ) ∧ IsPredictableMeasure 𝓕 (weightedMeasure V ξ) := by
  exact Kallenberg.Internal.Compensator.isPredictableMeasure_weightedMeasure hξ hpred hV hfin

/-- [kallenberg2021], Lemma 10.22 (i): the finiteness in `isPredictableMeasure_weightedMeasure` can
fail for a finite `V`. With one mark, for every filtration, there are a predictable random measure
`ξ` and a predictable process `V` with finite values such that `V · ξ` is infinite on every
`(0, t]`, `t > 0`. An example is Lebesgue measure with `V_t = 1 / t`. -/
theorem exists_weightedMeasure_eq_top (𝓕 : Filtration ℝ≥0 m) :
    ∃ (ξ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ≥0∞), IsMarkedRandomMeasure ξ ∧ IsPredictableMeasure 𝓕 ξ ∧
      IsPredictableOnMarks 𝓕 V ∧ (∀ t ω s, V t ω s < ∞) ∧
        ∀ ω (t : ℝ≥0), 0 < t → weightedMeasure V ξ ω (Set.Ioc 0 t ×ˢ Set.univ) = ∞ := by
  exact Kallenberg.Internal.Compensator.exists_weightedMeasure_eq_top 𝓕

/-- [kallenberg2021], Lemma 10.22 (ii): for a predictable process `V ≥ 0` on `ℝ₊ × S` and a
predictable process `ρ` whose values are measures on `S`, that is a kernel from `ℝ₊ × Ω` with its
predictable σ-field to `S`, the process `Y_t = ∫ V_{t,s} ρ_t(ds)` is predictable. The kernel is
s-finite. This covers the locally finite measures on a localized space `S`, by
`ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite`. -/
theorem measurable_predictable_lintegral_kernel {ρ : Kernel[𝓕.predictable] (ℝ≥0 × Ω) S} [IsSFiniteKernel ρ]
    {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ s, V p.1 p.2 s ∂ρ p := by
  exact Kallenberg.Internal.Compensator.measurable_predictable_lintegral_kernel hV

end PredictableMeasures

/-! ### 10.23: the induced compensator of a single point -/

section Induced

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

/-- [kallenberg2021], Proposition 10.23, the denominator in (5): almost surely `μ ([r, ∞] × S) > 0`
for all `r ≤ τ` together, where `μ` is the law of `(τ, χ)`. -/
theorem ae_forall_le_measure_Ici_pos (hτ : Measurable τ) (hχ : Measurable χ) :
    ∀ᵐ ω ∂P, ∀ r ≤ τ ω, 0 < P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ici r ×ˢ Set.univ) := by
  exact Kallenberg.Internal.Compensator.ae_forall_le_measure_Ici_pos hτ hχ

/-- [kallenberg2021], Proposition 10.23: let `(τ, χ)` be a random element of `(0, ∞] × S` with law
`μ`, where `S` is Borel. The random measure `ξ = δ_{τ, χ}` has, for its induced filtration, a
compensator `η` given by formula (5): almost surely, for all `t` and all measurable `B`, `η_t B` is
the integral of `1 / μ ([r, ∞] × S)` over `r ∈ (0, t ∧ τ]` with respect to `μ (dr × B)`. The induced
filtration is the usual augmentation of the filtration generated by `ξ`, on the completed space. The
total mass of `ξ` is at most `1`, and `B` need not be bounded. The mark has no role where `τ = ⊤`.
-/
theorem exists_induced_compensator_singlePointMeasure [StandardBorelSpace S] (hτ : Measurable τ) (hχ : Measurable χ)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    ∃ η : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S), Measurable η ∧ (∀ ω, η ω ({0} ×ˢ Set.univ) = 0) ∧
      (∀ ω (t : ℝ≥0), η ω (Set.Icc 0 t ×ˢ Set.univ) < ∞) ∧
        (∀ B, MeasurableSet B → IsCompensator (Ω := NullMeasurableSpace Ω P)
          ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
            P.completion (markProcess (singlePointMeasure τ χ) B) (markProcess η B)) ∧
          ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → η ω (Set.Ioc 0 t ×ˢ B) =
            ∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
              (P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ici p.1 ×ˢ Set.univ))⁻¹ ∂P.map (fun ω ↦ (τ ω, χ ω)) := by
  exact Kallenberg.Internal.Compensator.exists_induced_compensator_singlePointMeasure hτ hχ hpos

end Induced

end Kallenberg

