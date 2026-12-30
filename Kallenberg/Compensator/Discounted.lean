/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.DefinitionChecks
public import Kallenberg.Internal.Discounted.AdaptedPairs
public import Kallenberg.Internal.Discounted.Hazard
public import Kallenberg.Internal.Discounted.Atoms
public import Kallenberg.Internal.Discounted.Existence
public import Kallenberg.Internal.Discounted.Examples
public import Kallenberg.Internal.Discounted.FundamentalMartingale
public import Kallenberg.Internal.Discounted.Products
public import Kallenberg.Internal.Discounted.PredictableMapping

/-! # Discounted compensators and predictable mappings

[kallenberg2021], 10.24 to 10.27.

The module begins with checks of the definitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- The adapted pairs of Theorem 10.24: for `S` Borel, `δ_{τ, χ}` has a compensator iff `τ > 0` and
the events `{τ ≤ t, χ ∈ B}` belong to `𝓕 t`. In particular `τ` is then optional. -/
theorem exists_isCompensatorMeasure_singlePointMeasure_iff [𝓕.IsRightContinuous] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ η, IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) ↔
      (∀ ω, 0 < τ ω) ∧ ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → MeasurableSet[𝓕 t] {ω | τ ω ≤ t ∧ χ ω ∈ B} := by
  exact Kallenberg.Internal.Discounted.exists_isCompensatorMeasure_singlePointMeasure_iff h𝓕

/-- Check of `valueAtPair`: `V_{τ, χ} 1 {τ < ∞}` is the integral of `V` with respect to `δ_{τ, χ}`.
-/
theorem indicator_valueAtPair_eq_integral {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V) (ω : Ω) :
    {ω | τ ω < ⊤}.indicator (valueAtPair V τ χ) ω = ∫ p, V p.1 ω p.2 ∂singlePointMeasure τ χ ω := by
  exact Kallenberg.Internal.Discounted.indicator_valueAtPair_eq_integral hV ω

/-- Check of `survivalProcess`, `leftSurvival`, `terminalSurvival` and `survivalBefore`, for a
finite measure without mass at time `0`: the path `Z` is right-continuous with left limits `Z_{t-}`,
it tends to `Z_∞`, and `Z_{τ-}` is the left limit at `τ` if `τ < ∞`, and `Z_∞` if `τ = ∞`. -/
theorem isCadlag_survivalProcess {ω : Ω} (hfin : ζ ω Set.univ < ∞) (hzero : ζ ω ({0} ×ˢ Set.univ) = 0) :
    IsCadlag (fun t ↦ survivalProcess ζ t ω) ∧
      (∀ t, Function.leftLim (fun s ↦ survivalProcess ζ s ω) t = leftSurvival ζ t ω) ∧
        Tendsto (fun t ↦ survivalProcess ζ t ω) atTop (𝓝 (terminalSurvival ζ ω)) ∧
          (∀ t : ℝ≥0, τ ω = t → survivalBefore ζ τ ω = leftSurvival ζ t ω) ∧
            (τ ω = ⊤ → survivalBefore ζ τ ω = terminalSurvival ζ ω) := by
  exact Kallenberg.Internal.Discounted.isCadlag_survivalProcess hfin hzero

/-- Check of `terminalSurvival`: for a discounted compensator, almost surely `Z_t = Z_∞` for all
`t ≥ τ`. In particular `Z_τ = Z_∞` where `τ < ∞`. -/
theorem ae_survivalProcess_eq_terminalSurvival [Bornology S] (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t → survivalProcess ζ t ω = terminalSurvival ζ ω := by
  exact Kallenberg.Internal.Discounted.ae_survivalProcess_eq_terminalSurvival hζ

/-- Check of `IsDiscountedCompensator`: its last condition is formula (5) with the denominator
`Z_{r-}`. Almost surely, for all `t` and all measurable `B`, `η_t B` is the integral of `1 / Z_{r-}`
over `r ∈ (0, t ∧ τ]` with respect to `ζ (dr × B)`. -/
theorem ae_eq_weightedMeasure_iff [Bornology S] [LocalizedSpace S] (hη : IsMarkedRandomMeasure η)
    (hζ : IsMarkedRandomMeasure ζ) (hle : ∀ᵐ ω ∂P, ζ ω Set.univ ≤ 1) (hsupp : ∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0) :
    (∀ᵐ ω ∂P, η ω = weightedMeasure (fun t ω _ ↦ (ENNReal.ofReal (leftSurvival ζ t ω))⁻¹) ζ ω) ↔
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → η ω (Set.Ioc 0 t ×ˢ B) =
        ∫⁻ p in {p | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) ∧ p.2 ∈ B},
          (ENNReal.ofReal (leftSurvival ζ p.1 ω))⁻¹ ∂ζ ω := by
  exact Kallenberg.Internal.Discounted.ae_eq_weightedMeasure_iff hη hζ hle hsupp

/-- Check of `discountedIntegrand` and `markedIntegral`: for `V = 1`, `U_t = 1 / Z_t` where
`Z_t ≠ 0`. -/
theorem discountedIntegrand_one {t : ℝ≥0} {ω : Ω} (h : survivalProcess ζ t ω ≠ 0) (x : S) :
    discountedIntegrand (fun _ _ _ ↦ 1) ζ t ω x = (survivalProcess ζ t ω)⁻¹ := by
  exact Kallenberg.Internal.Discounted.discountedIntegrand_one h x

/-- Check of `fundamentalProcess`: `M_t = ∫_{(0, t] × S} U dδ_{τ, χ} - ∫_{(0, t] × S} U dη`, for
`τ > 0`. -/
theorem fundamentalProcess_eq_sub (hpos : ∀ ω, 0 < τ ω) {U : ℝ≥0 → Ω → S → ℝ} (hU : IsPredictableOnMarks 𝓕 U) (t : ℝ≥0)
    (ω : Ω) :
    fundamentalProcess τ χ η U t ω = markedIntegral U (singlePointMeasure τ χ) t ω - markedIntegral U η t ω := by
  exact Kallenberg.Internal.Discounted.fundamentalProcess_eq_sub hpos hU t ω

/-- Check of `IsOrthogonalTimes`: distinct constant times `c j` are orthogonal, with the unit masses
at `c j` as compensators (they are the compensators if `c j > 0`, see
`isDiscountedCompensator_const`). -/
theorem isOrthogonalTimes_const {J : Type*} {c : J → ℝ≥0} (hc : Function.Injective c) :
    IsOrthogonalTimes P (fun j _ ↦ (c j : WithTop ℝ≥0)) fun j _ ↦ Measure.dirac (c j) := by
  exact Kallenberg.Internal.Discounted.isOrthogonalTimes_const hc

end Checks

/-! ### 10.24: the discounted compensator -/

section DiscountedCompensator

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
  {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- [kallenberg2021], Theorem 10.24: an adapted pair `(τ, χ)` in `(0, ∞] × S` with compensator `η`
has a discounted compensator `ζ`, and it is almost surely unique. One can choose `ζ` of total mass
at most `1` and carried by `(0, τ] × S` for every `ω`. For the denominator in formula (5), see
`IsDiscountedCompensator`. -/
theorem exists_isDiscountedCompensator_and_unique (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    (∃ ζ : Ω → Measure (ℝ≥0 × S), IsDiscountedCompensator 𝓕 P τ η ζ ∧ (∀ ω, ζ ω Set.univ ≤ 1) ∧
      ∀ ω, ζ ω {p | τ ω < p.1} = 0) ∧
      ∀ ζ ζ' : Ω → Measure (ℝ≥0 × S), IsDiscountedCompensator 𝓕 P τ η ζ → IsDiscountedCompensator 𝓕 P τ η ζ' →
        ∀ᵐ ω ∂P, ζ' ω = ζ ω := by
  exact Kallenberg.Internal.Discounted.exists_isDiscountedCompensator_and_unique h𝓕 hη

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Theorem 10.24 (i): almost surely `ζ = Z_- · η`, and the path `Z` is the only
right-continuous path with left limits such that `Z_t = 1 - ∫_{(0, t]} Z_{s-} dη̄_s` for all `t`,
where `η̄ = η (· × S)`. One null set serves for all paths. The inverse relation `η = Z_-⁻¹ · ζ` is
part of `IsDiscountedCompensator`. -/
theorem ae_eq_weightedMeasure_and_unique (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ζ ω = weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival ζ t ω)) η ω ∧
      IsCadlag (fun t ↦ survivalProcess ζ t ω) ∧
        (∀ t, survivalProcess ζ t ω =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst) ∧
          ∀ z : ℝ≥0 → ℝ, IsCadlag z → (∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂(η ω).fst) →
            z = fun t ↦ survivalProcess ζ t ω := by
  exact Kallenberg.Internal.Discounted.ae_eq_weightedMeasure_and_unique hη hζ

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Theorem 10.24 (ii): almost surely, for all `t`,
`Z_t = exp (-η̄^c_t) ∏_{s ≤ t} (1 - Δη̄_s)`, where `η̄^c` is the diffuse part of `η̄ = η (· × S)`.
The product is over all `s ∈ (0, t]`; at most countably many factors differ from `1`, and it
converges unconditionally. One factor may be `0`, and then the product is `0`. -/
theorem ae_survivalProcess_eq_exp_mul_tprod (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Multipliable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ 1 - ((η ω).fst {(s : ℝ≥0)}).toReal) ∧
      survivalProcess ζ t ω = Real.exp (-((η ω).fst (Set.Ioc 0 t \ Measure.atoms (η ω).fst)).toReal) *
        ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - ((η ω).fst {(s : ℝ≥0)}).toReal) := by
  exact Kallenberg.Internal.Discounted.ae_survivalProcess_eq_exp_mul_tprod hη hζ

/-- [kallenberg2021], Theorem 10.24 (iii): almost surely, for all `t`, the jump
`Δη̄_t = η ({t} × S)` is `< 1` if `t < τ`, and `≤ 1` if `t = τ`. -/
theorem ae_measure_singleton_lt_one (h𝓕 : 𝓕.IsCompleteFor P) (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t < τ ω → (η ω).fst {t} < 1) ∧ (τ ω = t → (η ω).fst {t} ≤ 1) := by
  exact Kallenberg.Internal.Discounted.ae_measure_singleton_lt_one h𝓕 hη

/-- [kallenberg2021], Theorem 10.24 (iv): almost surely, `Z` is non-increasing and `≥ 0`, and
`Z_{τ-} > 0`. This includes the event `{τ = ∞}`, where `Z_{τ-}` is the limit `Z_∞`. -/
theorem ae_antitone_survivalProcess (h𝓕 : 𝓕.IsCompleteFor P) (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, Antitone (fun t ↦ survivalProcess ζ t ω) ∧ (∀ t, 0 ≤ survivalProcess ζ t ω) ∧
      0 < survivalBefore ζ τ ω := by
  exact Kallenberg.Internal.Discounted.ae_antitone_survivalProcess h𝓕 hη hζ

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Theorem 10.24 (v): `Y = Z⁻¹` satisfies `dY_t = Y_t dη̄_t` on `{Z_t > 0}`, in
integrated form: almost surely, for all `t` with `Z_t > 0`, `Y_t = 1 + ∫_{(0, t]} Y_s dη̄_s`. The
integrand is the current value `Y_s`, not `Y_{s-}`. As `Z` is non-increasing, `Z_s > 0` for all
`s ≤ t`. -/
theorem ae_inv_survivalProcess_eq (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < survivalProcess ζ t ω →
      IntegrableOn (fun s ↦ (survivalProcess ζ s ω)⁻¹) (Set.Ioc 0 t) (η ω).fst ∧
        (survivalProcess ζ t ω)⁻¹ = 1 + ∫ s in Set.Ioc 0 t, (survivalProcess ζ s ω)⁻¹ ∂(η ω).fst := by
  exact Kallenberg.Internal.Discounted.ae_inv_survivalProcess_eq hη hζ

end DiscountedCompensator

/-! ### 10.24: examples and the counterexample to the literal reading -/

section DiscountedExamples

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- [kallenberg2021], Theorem 10.24, literal reading of formula (5) with `μ` replaced by `ζ`, where
the denominator is `ζ ([r, ∞) × S)`: a counterexample. Let `τ` be uniform on `{1, 2}`, with one
mark. Where `τ = 1` the compensator is `δ_1 / 2`, but no measure `ζ` on `(0, 1]` satisfies this
formula, whether predictable or not. -/
theorem exists_not_literal_discounted_compensator :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›)
      (τ : Ω → WithTop ℝ≥0) (η : Ω → Measure (ℝ≥0 × Unit)), 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        P {ω | τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)} = 2⁻¹ ∧ P {ω | τ ω = ((2 : ℝ≥0) : WithTop ℝ≥0)} = 2⁻¹ ∧
          IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
            (∀ᵐ ω ∂P, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0) → η ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
              ∀ ζ : Ω → Measure (ℝ≥0 × Unit), (∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0) →
                ¬ ∀ᵐ ω ∂P, η ω = weightedMeasure (fun r ω _ ↦ (ζ ω (Set.Ici r ×ˢ Set.univ))⁻¹) ζ ω := by
  exact Kallenberg.Internal.Discounted.exists_not_literal_discounted_compensator

/-- Check of Theorem 10.24 for a constant time `c > 0` with one mark, for every filtration: the
compensator and the discounted compensator are both `δ_c`, and `Z_t = 1 {t < c}`. Here `Z_τ = 0`. -/
theorem isDiscountedCompensator_const (𝓕 : Filtration ℝ≥0 m) {c : ℝ≥0} (hc : 0 < c) :
    IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun _ : Ω ↦ (c : WithTop ℝ≥0)) fun _ ↦ ())
        (fun _ ↦ Measure.dirac (c, ())) ∧
      IsDiscountedCompensator 𝓕 P (fun _ ↦ (c : WithTop ℝ≥0)) (fun _ ↦ Measure.dirac (c, ()))
          (fun _ ↦ Measure.dirac (c, ())) ∧
        ∀ (t : ℝ≥0) (ω : Ω), survivalProcess (fun _ : Ω ↦ Measure.dirac (c, ())) t ω = if t < c then 1 else 0 := by
  exact Kallenberg.Internal.Discounted.isDiscountedCompensator_const 𝓕 hc

/-- Check of Theorem 10.24 in the setting of Proposition 10.23: in the filtration induced by
`δ_{τ, χ}`, the discounted compensator is almost surely the restriction to `(0, τ] × S` of the law
`μ` of `(τ, χ)`. -/
theorem ae_discounted_compensator_eq_law [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0}
    {χ : Ω → S} (hτ : Measurable τ) (hχ : Measurable χ) {η ζ : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S)}
    (hη : IsCompensatorMeasure (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
        P.completion (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
        P.completion τ η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → ζ ω (Set.Ioc 0 t ×ˢ B) =
      P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B) := by
  exact Kallenberg.Internal.Discounted.ae_discounted_compensator_eq_law hτ hχ hη hζ

/-- Check of Theorem 10.24 for an exponential time `T` of rate `1` with one mark, in its induced
filtration: there are a compensator and a discounted compensator, with `η̄_t = t ∧ T` and
`Z_t = exp (-(t ∧ T))` almost surely for all `t`. -/
theorem exists_isDiscountedCompensator_exponential {T : Ω → ℝ≥0} (hT : Measurable T) (hpos : ∀ ω, 0 < T ω)
    (hlaw : P.map (fun ω ↦ (T ω : ℝ)) = expMeasure 1) :
    ∃ η ζ : NullMeasurableSpace Ω P → Measure (ℝ≥0 × Unit),
      IsCompensatorMeasure (Ω := NullMeasurableSpace Ω P)
        ((Filtration.ofRandomMeasure (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ())
          (measurable_singlePointMeasure hT.withTop_coe measurable_const)).augmentation P)
          P.completion (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ()) η ∧
        IsDiscountedCompensator (Ω := NullMeasurableSpace Ω P)
          ((Filtration.ofRandomMeasure (singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) fun _ ↦ ())
            (measurable_singlePointMeasure hT.withTop_coe measurable_const)).augmentation P)
            P.completion (fun ω ↦ (T ω : WithTop ℝ≥0)) η ζ ∧
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω (Set.Ioc 0 t ×ˢ Set.univ) = (min t (T ω) : ℝ≥0) ∧
            survivalProcess ζ t ω = Real.exp (-(min t (T ω) : ℝ≥0)) := by
  exact Kallenberg.Internal.Discounted.exists_isDiscountedCompensator_exponential hT hpos hlaw

end DiscountedExamples

/-! ### 10.25: the fundamental martingale -/

section FundamentalMartingale

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
  {η ζ : Ω → Measure (ℝ≥0 × S)} {V : ℝ≥0 → Ω → S → ℝ}

/-- [kallenberg2021], Proposition 10.25 (i), for `τ` in `(0, ∞]`. Let `V` be predictable with
`ζ|V| < ∞` almost surely and `ζV = 0` almost surely on `{Z_τ = 0}`. Then, almost surely: `U` exists
at all times, that is, `∫_{(0, t] × S} V dζ = 0` if `Z_t = 0`; `U` is integrable with respect to `η`
over `(0, ∞) × S`, so that `M` exists on `[0, ∞]`; `Z_∞ > 0` where `τ = ∞`; and `M_t` tends to
`M_∞ = U_{τ, χ} 1 {τ < ∞} - ηU`, which is equal to `V_{τ, χ} 1 {τ < ∞} - Z_∞⁻¹ (ζV) 1 {τ = ∞}`. -/
theorem ae_tendsto_fundamentalProcess (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, (∀ t, survivalProcess ζ t ω = 0 → markedIntegral V ζ t ω = 0) ∧
      Integrable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) ∧
        (τ ω = ⊤ → 0 < terminalSurvival ζ ω) ∧
          Tendsto (fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) atTop
            (𝓝 (fundamentalTerminalValue τ χ ζ V ω)) ∧
            {ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω -
              ∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω = fundamentalTerminalValue τ χ ζ V ω := by
  exact Kallenberg.Internal.Discounted.ae_tendsto_fundamentalProcess h𝓕 hη hζ hV hint hzero

/-- [kallenberg2021], Proposition 10.25 (ii), for `τ` in `(0, ∞]`. Under the assumptions of (i), let
`E(|U_{τ, χ}|; τ < ∞) < ∞`. Then the terminal value
`M_∞ = V_{τ, χ} 1 {τ < ∞} - Z_∞⁻¹ (ζV) 1 {τ = ∞}` is integrable with mean `0`, and `M` is a
uniformly integrable martingale, almost surely right-continuous with left limits. For conjugate
`p, q > 1`, `‖sup_t |M_t|‖_p ≤ q ‖M_∞‖_p`, where both sides may be infinite. -/
theorem martingale_fundamentalProcess (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    (Integrable (fundamentalTerminalValue τ χ ζ V) P ∧ ∫ ω, fundamentalTerminalValue τ χ ζ V ω ∂P = 0) ∧
      Martingale (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 𝓕 P ∧
        UniformIntegrable (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 1 P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) ∧
            ∀ p q : ℝ, 1 < p → 1 < q → p⁻¹ + q⁻¹ = 1 →
              eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P ≤
                ENNReal.ofReal q * eLpNorm (fundamentalTerminalValue τ χ ζ V) (ENNReal.ofReal p) P := by
  exact Kallenberg.Internal.Discounted.martingale_fundamentalProcess h𝓕 hη hζ hV hint hzero hU

/-- [kallenberg2021], Proposition 10.25 (i), for `τ < ∞` almost surely: `M` exists on `[0, ∞]`, and
`M_∞ = V_{τ, χ}` almost surely, where `M_∞ = U_{τ, χ} - ηU` is also the limit of `M_t`. -/
theorem ae_tendsto_fundamentalProcess_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, (∀ t, survivalProcess ζ t ω = 0 → markedIntegral V ζ t ω = 0) ∧
      Integrable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) ∧
        Tendsto (fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) atTop (𝓝 (valueAtPair V τ χ ω)) ∧
          valueAtPair (discountedIntegrand V ζ) τ χ ω - ∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω =
            valueAtPair V τ χ ω := by
  exact Kallenberg.Internal.Discounted.ae_tendsto_fundamentalProcess_of_lt_top h𝓕 hη hζ hfin hV hint hzero

/-- [kallenberg2021], Proposition 10.25 (ii), for `τ < ∞` almost surely: if `E|U_{τ, χ}| < ∞`, then
`V_{τ, χ}` is integrable with mean `0`, `M` is a uniformly integrable martingale, and
`‖sup_t |M_t|‖_p ≤ q ‖V_{τ, χ}‖_p` for conjugate `p, q > 1`. -/
theorem martingale_fundamentalProcess_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable (valueAtPair (discountedIntegrand V ζ) τ χ) P) :
    (Integrable (valueAtPair V τ χ) P ∧ ∫ ω, valueAtPair V τ χ ω ∂P = 0) ∧
      Martingale (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 𝓕 P ∧
        UniformIntegrable (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 1 P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) ∧
            ∀ p q : ℝ, 1 < p → 1 < q → p⁻¹ + q⁻¹ = 1 →
              eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P ≤
                ENNReal.ofReal q * eLpNorm (valueAtPair V τ χ) (ENNReal.ofReal p) P := by
  exact Kallenberg.Internal.Discounted.martingale_fundamentalProcess_of_lt_top h𝓕 hη hζ hfin hV hint hzero hU

/-- [kallenberg2021], Proposition 10.25, with `V_{τ, χ}` read as `0` where `τ = ∞`: the limit in (i)
and the zero mean in (ii) fail. Let `τ` be `1` or `∞` with probability `1/2`, with one mark, and
`V = 1`. Then `Z_τ = 1/2`, `U_1 = 2`, and `M_∞` is `1` or `-1`, but `V_{τ, χ} 1 {τ < ∞}` is `1` or
`0`, with mean `1/2`. -/
theorem exists_fundamentalProcess_not_tendsto_indicator :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›)
      (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
        𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
          IsDiscountedCompensator 𝓕 P τ η ζ ∧ IsPredictableOnMarks 𝓕 V ∧
            (∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × Unit ↦ V p.1 ω p.2) (ζ ω)) ∧
              (∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) ∧
                Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ())) P ∧
                  (¬ ∀ᵐ ω ∂P, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop
                    (𝓝 ({ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ()) ω))) ∧
                    ∫ ω, {ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ()) ω ∂P = 2⁻¹ := by
  exact Kallenberg.Internal.Discounted.exists_fundamentalProcess_not_tendsto_indicator

end FundamentalMartingale

/-! ### 10.26 and 10.27: several orthogonal pairs -/

section Orthogonal

variable {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {τ : J → Ω → WithTop ℝ≥0}

/-- [kallenberg2021], Corollary 10.26: let `(τ j, χ j)` be adapted pairs in `(0, ∞) × S j`, `j ∈ J`,
where `J` is finite and not empty and the times are orthogonal, with compensators `η j` and
discounted compensators `ζ j`. Let `V j` be predictable, with (i) `ζ_j |V_j| < ∞` almost surely, and
`ζ_j V_j = 0` almost surely on `{Z_j (τ_j) = 0}`; (ii) `E |U_j (τ_j, χ_j)| < ∞` and
`E |V_j (τ_j, χ_j)| ^ p_j < ∞`, where `p_j > 0` and `∑ 1 / p_j ≤ 1`. Then the product of the
`V_j (τ_j, χ_j)` is integrable with mean `0`. For an empty `J` the product is `1`, and the
conclusion fails. -/
theorem integral_prod_valueAtPair_eq_zero [Fintype J] [Nonempty J] {S : J → Type*} [∀ j, MeasurableSpace (S j)]
    [∀ j, Bornology (S j)] [∀ j, LocalizedSpace (S j)] (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → S j}
    {η ζ : ∀ j, Ω → Measure (ℝ≥0 × S j)} {V : ∀ j, ℝ≥0 → Ω → S j → ℝ} {p : J → ℝ}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst) (hV : ∀ j, IsPredictableOnMarks 𝓕 (V j))
    (hint : ∀ j, ∀ᵐ ω ∂P, Integrable (fun q : ℝ≥0 × S j ↦ V j q.1 ω q.2) (ζ j ω))
    (hzero : ∀ j, ∀ᵐ ω ∂P, terminalSurvival (ζ j) ω = 0 → ∫ q, V j q.1 ω q.2 ∂ζ j ω = 0)
    (hU : ∀ j, Integrable (valueAtPair (discountedIntegrand (V j) (ζ j)) (τ j) (χ j)) P)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, (p j)⁻¹ ≤ 1)
    (hmoment : ∀ j, ∫⁻ ω, ‖valueAtPair (V j) (τ j) (χ j) ω‖ₑ ^ p j ∂P < ∞) :
    Integrable (fun ω ↦ ∏ j, valueAtPair (V j) (τ j) (χ j) ω) P ∧
      ∫ ω, ∏ j, valueAtPair (V j) (τ j) (χ j) ω ∂P = 0 := by
  exact Kallenberg.Internal.Discounted.integral_prod_valueAtPair_eq_zero h𝓕 hη hζ hfin horth hV hint hzero hU hp hsum hmoment

/-- [kallenberg2021], Theorem 10.27 (predictable mapping): let `(τ j, χ j)` be adapted pairs in
`(0, ∞) × K j` with orthogonal times and discounted compensators `ζ j`, and let `Y j` be a
predictable map from `ℝ₊ × K j` to a probability space `(S j, μ j)`, such that almost surely the
image of `ζ j` by `Y j` is at most `μ j`. Then the variables `Y_j (τ_j, χ_j)` are independent with
laws `μ j`. The index set need not be finite: independence only involves finitely many indices. -/
theorem iIndepFun_and_hasLaw_valueAtPair {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
    [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)] (h𝓕 : 𝓕.IsCompleteFor P) {χ : ∀ j, Ω → K j}
    {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)} {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Measure (S j)}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j) :
    iIndepFun (fun j ↦ valueAtPair (Y j) (τ j) (χ j)) P ∧ ∀ j, HasLaw (valueAtPair (Y j) (τ j) (χ j)) (μ j) P := by
  exact Kallenberg.Internal.Discounted.iIndepFun_and_hasLaw_valueAtPair h𝓕 hη hζ hfin hY horth hle

end Orthogonal

end Kallenberg

