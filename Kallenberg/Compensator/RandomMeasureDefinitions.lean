/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Kernel.Defs
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.Markov.Definitions
public import Kallenberg.Compensator.Definitions

/-! # Random measures on `(0, ∞)` and `(0, ∞) × S`: definitions

[kallenberg2021], 10.17 to 10.23.

A random measure on `(0, ∞)` is a random measure on `ℝ≥0` that gives no mass to `0`. A set of marks
is bounded for the bornology of the metric space `S`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 10.18: the jump process `1 {τ ≤ t}` of a random time. Its
paths are right-continuous for every `ω`, and its value at time `0` is `1` where `τ = 0`. -/
noncomputable def timeProcess (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : Ω → ℝ :=
  {ω | τ ω ≤ t}.indicator fun _ ↦ 1

/-- A measure is purely atomic if it gives no mass to the complement of the set of its atoms. The
zero measure is purely atomic. Meant for σ-finite measures, which have countably many atoms. -/
def Measure.IsPurelyAtomic {E : Type*} [MeasurableSpace E] (μ : Measure E) : Prop :=
  μ (Measure.atoms μ)ᶜ = 0

/-- [kallenberg2021], before Theorem 10.17: a process `X` is quasi-left-continuous if, for every
predictable time `τ`, almost surely `ΔX_τ = 0` where `τ < ∞`. Meant for processes with
right-continuous paths with left limits. -/
def IsQuasiLeftContinuous (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ τ, IsPredictableTime 𝓕 P τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → pathJump (fun s ↦ X s ω) t = 0

/-- [kallenberg2021], before Theorem 10.17: a process `X` has accessible jumps if, for every totally
inaccessible time `τ`, almost surely `ΔX_τ = 0` where `τ < ∞`. Meant for processes with
right-continuous paths with left limits. -/
def HasAccessibleJumps (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ τ, IsTotallyInaccessibleTime 𝓕 P τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → pathJump (fun s ↦ X s ω) t = 0

/-- [kallenberg2021], before Theorem 10.17 and Proposition 10.19 (ii): a filtration is
quasi-left-continuous if `𝓕_{τ-}` and `𝓕_τ` have the same trace on `{τ < ∞}`, for every predictable
time `τ`. Since `𝓕_{τ-} ⊆ 𝓕_τ`, and `{τ < ∞}` belongs to both, only one inclusion is asked. -/
def Filtration.IsQuasiLeftContinuous (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ τ, IsPredictableTime 𝓕 P τ → ∀ (hτ : IsStoppingTime 𝓕 τ) (A : Set Ω),
    MeasurableSet[hτ.ambientSpace] A → MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ ω < ⊤})

/-- [kallenberg2021], Proposition 10.20: `M` is an almost surely right-continuous version of the
martingale `E(f | 𝓕 t)`. Meant for an integrable `f`. -/
structure IsRightContinuousCondExpProcess (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (f : Ω → ℝ) (M : ℝ≥0 → Ω → ℝ) : Prop where
  version : ∀ t, M t =ᵐ[P] P[f | 𝓕 t]
  isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω

end Processes

section TimeMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 10.17: a random measure on `(0, ∞)`, as a measurable map to the
measures on `ℝ≥0` without mass at `0`, and finite on bounded sets. -/
structure IsTimeRandomMeasure {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Measure ℝ≥0) : Prop where
  measurable : Measurable ξ
  measure_zero : ∀ ω, ξ ω {0} = 0
  isBoundedlyFinite : ∀ ω, (ξ ω).IsBoundedlyFinite

/-- [kallenberg2021], before Theorem 10.17: the process `X_t = ξ (0, t]` of a random measure on
`(0, ∞)`. By definition `ξ` is adapted, predictable or locally integrable if `X` is, and its
compensator is the random measure of the compensator of `X`. -/
noncomputable def massProcess (ξ : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := (ξ ω (Set.Ioc 0 t)).toReal

/-- [kallenberg2021], before Theorem 10.17: a random measure `ξ` on `(0, ∞)` is
quasi-left-continuous if, for every predictable time `τ`, almost surely `ξ {τ} = 0`. There is no
mass at infinity. -/
def IsQuasiLeftContinuousMeasure (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ : Ω → Measure ℝ≥0) : Prop :=
  ∀ τ, IsPredictableTime 𝓕 P τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → ξ ω {t} = 0

/-- [kallenberg2021], before Theorem 10.17: a random measure `ξ` on `(0, ∞)` is accessible if it is
almost surely purely atomic and, for every totally inaccessible time `τ`, almost surely `ξ {τ} = 0`.
-/
structure IsAccessibleMeasure (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ : Ω → Measure ℝ≥0) : Prop where
  isPurelyAtomic : ∀ᵐ ω ∂P, (ξ ω).IsPurelyAtomic
  measure_eq_zero : ∀ τ, IsTotallyInaccessibleTime 𝓕 P τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → ξ ω {t} = 0

/-- [kallenberg2021], Theorem 10.17 (i): almost surely `ξ = ξc + ξq + ξa`, where `ξc` is diffuse,
`ξq + ξa` is purely atomic, `ξq` is quasi-left-continuous, and `ξa` is accessible. -/
structure IsJumpDecomposition (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ ξc ξq ξa : Ω → Measure ℝ≥0) : Prop where
  ae_eq : ∀ᵐ ω ∂P, ξ ω = ξc ω + ξq ω + ξa ω
  diffuse : ∀ᵐ ω ∂P, ∀ t, ξc ω {t} = 0
  isPurelyAtomic : ∀ᵐ ω ∂P, (ξq ω + ξa ω).IsPurelyAtomic
  isQuasiLeftContinuousMeasure : IsQuasiLeftContinuousMeasure 𝓕 P ξq
  isAccessibleMeasure : IsAccessibleMeasure 𝓕 P ξa

end TimeMeasures

section MarkedMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 10.21: a random measure on `(0, ∞) × S`, as a measurable map to
the measures on `ℝ≥0 × S` without mass on `{0} × S`, and finite on bounded sets. The bounded sets
are those of the product: a set is bounded iff it is contained in some `[0, t] × B` with `B`
bounded. -/
structure IsMarkedRandomMeasure {Ω : Type*} [MeasurableSpace Ω] [Bornology S] (ξ : Ω → Measure (ℝ≥0 × S)) :
    Prop where
  measurable : Measurable ξ
  measure_zero : ∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0
  isBoundedlyFinite : ∀ ω, (ξ ω).IsBoundedlyFinite

/-- [kallenberg2021], before Theorem 10.21: the process `ξ_t B = ξ ((0, t] × B)`. It is real, and
meant for sets `B` for which these masses are finite, in particular for `B` bounded. -/
noncomputable def markProcess (ξ : Ω → Measure (ℝ≥0 × S)) (B : Set S) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (ξ ω (Set.Ioc 0 t ×ˢ B)).toReal

/-- [kallenberg2021], before Theorem 10.21: `ξ` is adapted if the processes `ξ_t B`, `B` bounded,
are adapted. -/
def IsAdaptedMeasure [Bornology S] (𝓕 : Filtration ℝ≥0 m) (ξ : Ω → Measure (ℝ≥0 × S)) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → Adapted 𝓕 (markProcess ξ B)

/-- [kallenberg2021], before Theorem 10.21: `ξ` is predictable if the processes `ξ_t B`, `B`
bounded, are predictable. -/
def IsPredictableMeasure [Bornology S] (𝓕 : Filtration ℝ≥0 m) (ξ : Ω → Measure (ℝ≥0 × S)) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → IsStronglyPredictable 𝓕 (markProcess ξ B)

/-- [kallenberg2021], before Theorem 10.21: `ξ` is locally integrable if the processes `ξ_t B`, `B`
bounded, are locally integrable. The localizing sequence may depend on `B`. -/
def IsLocallyIntegrableMeasure [Bornology S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ : Ω → Measure (ℝ≥0 × S)) :
    Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → HasLocallyIntegrableLimit 𝓕 P (markProcess ξ B)

/-- [kallenberg2021], before Theorem 10.21: a random measure `η` is a compensator of the random
measure `ξ` if, for every bounded `B`, the process `η_t B` is a compensator of `ξ_t B`. In
particular `η` is predictable. -/
structure IsCompensatorMeasure [Bornology S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ η : Ω → Measure (ℝ≥0 × S)) :
    Prop where
  source : IsMarkedRandomMeasure ξ
  isMarkedRandomMeasure : IsMarkedRandomMeasure η
  isCompensator : ∀ B, MeasurableSet B → Bornology.IsBounded B → IsCompensator 𝓕 P (markProcess ξ B) (markProcess η B)

/-- [kallenberg2021], before Theorem 10.21: a process `V` on `ℝ₊ × S` is predictable if it is
measurable for the product of the predictable σ-field and of the σ-field of `S`. The arguments are
written in the order `V t ω s`. -/
def IsPredictableOnMarks {E : Type*} [MeasurableSpace E] (𝓕 : Filtration ℝ≥0 m) (V : ℝ≥0 → Ω → S → E) : Prop :=
  Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × S ↦ V p.1.1 p.1.2 p.2

/-- [kallenberg2021], before Theorem 10.21: the integral `∫ V dξ` over `(0, ∞) × S`, for each `ω`,
with values in `[0, ∞]`. -/
noncomputable def markedLIntegral (V : ℝ≥0 → Ω → S → ℝ≥0∞) (ξ : Ω → Measure (ℝ≥0 × S)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, V p.1 ω p.2 ∂ξ ω

/-- [kallenberg2021], Lemma 10.22 (i): the measure `V · ξ` with density `V` with respect to `ξ`, for
each `ω`. It can be infinite on bounded sets. -/
noncomputable def weightedMeasure (V : ℝ≥0 → Ω → S → ℝ≥0∞) (ξ : Ω → Measure (ℝ≥0 × S)) (ω : Ω) : Measure (ℝ≥0 × S) :=
  (ξ ω).withDensity fun p ↦ V p.1 ω p.2

open Classical in
/-- [kallenberg2021], before Proposition 10.23: the unit mass `δ_{τ, χ}` at a random time `τ` with
mark `χ`, as a measure on finite times: it is `0` where `τ = ⊤`, and the mark has no role there. -/
noncomputable def singlePointMeasure (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) (ω : Ω) : Measure (ℝ≥0 × S) :=
  if τ ω = ⊤ then 0 else Measure.dirac ((τ ω).untopD 0, χ ω)

theorem measurable_singlePointMeasure {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} (hτ : Measurable τ) (hχ : Measurable χ) :
    Measurable (singlePointMeasure τ χ) :=
  Measurable.ite (hτ (measurableSet_singleton ⊤)) measurable_const
    (Measure.measurable_dirac.comp ((hτ.untopD 0).prodMk hχ))

/-- [kallenberg2021], before Proposition 10.23: the raw filtration generated by a random measure.
The σ-field at `t` is generated by the variables `ξ ((0, s] × B)`, `s ≤ t`, `B` measurable. The
filtration induced by `ξ` in the sense of the book is its usual augmentation. -/
noncomputable def Filtration.ofRandomMeasure (ξ : Ω → Measure (ℝ≥0 × S)) (hξ : Measurable ξ) : Filtration ℝ≥0 m :=
  Filtration.induced (fun (t : ℝ≥0) ω (B : {B : Set S // MeasurableSet B}) ↦ ξ ω (Set.Ioc 0 t ×ˢ B.1))
    fun _ ↦ Measurable.of_eval fun B ↦ (Measure.measurable_coe (measurableSet_Ioc.prod B.2)).comp hξ

end MarkedMeasures

end MeasureTheory
