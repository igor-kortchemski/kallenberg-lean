/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BrownianVisits
public import Kallenberg.Internal.LocalTime.ClockUniqueness
public import Kallenberg.Internal.LocalTime.BrownianIntensity
public import Kallenberg.Internal.JumpProcess.Points
import all Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Brownian.PathProperties

/-! # Auxiliary results: All Brownian realizations and zero drift

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

/-- For a Brownian motion, almost surely the set of times where it vanishes has zero Lebesgue
measure on `ℝ≥0`. -/
private lemma ae_lebesgueNNReal_timesAt_zero_eq_zero {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, lebesgueNNReal {t : ℝ≥0 | B t ω = 0} = 0 := by
  filter_upwards [Kallenberg.ae_volume_levelSet_eq_zero hB 0] with ω hvol
  rw [lebesgueNNReal, Kallenberg.Internal.JumpProcess.measurableEmbedding_nnreal_coe.comap_apply]
  exact hvol

/-- Under any Brownian excursion-clock witness, the constant `c` relating the occupation measure of
`0` to the excursion local time is `0`. -/
theorem UniversalLaw.zero_drift {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ}
    {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L)
    (hE : IsExcursionLocalTime 𝓕 P 0 X ν c L) : c = 0 := by
  have hzero : ∀ᵐ ω ∂P, lebesgueNNReal ((X ω).timesAt 0) = 0 :=
    ae_lebesgueNNReal_timesAt_zero_eq_zero hX.isBrownianReal
  have hpos : 0 < P {ω | 0 < L 1 ω} :=
    measure_localTime_pos_of_isBrownianReal h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL
  have hmul : ∀ᵐ ω ∂P, c * L 1 ω ≤ 0 := by
    filter_upwards [hzero, hE.ae_lebesgueNNReal_eq] with ω hωzero hωocc
    have hnull : lebesgueNNReal ((X ω).timesAt 0 ∩ Set.Iic 1) = 0 :=
      measure_mono_null Set.inter_subset_left hωzero
    have heq := hωocc 1
    rw [hnull] at heq
    exact ENNReal.ofReal_eq_zero.mp heq.symm
  by_contra hc
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hc
  have hL0 : ∀ᵐ ω ∂P, L 1 ω ≤ 0 := by
    filter_upwards [hmul] with ω hω
    exact nonpos_of_mul_nonpos_right hω hcpos
  rw [ae_iff] at hL0
  have hsub : {ω | 0 < L 1 ω} ⊆ {ω | ¬ L 1 ω ≤ 0} := fun ω hω ↦ not_le.mpr hω
  exact (ne_of_gt hpos) (measure_mono_null hsub hL0)

/-- Check of `IsBrownianExcursionLaw`: the law can be read on any `X` that is a Brownian motion for
a complete right-continuous filtration. The local time `L` of `X` at `0`, given by Tanaka's formula,
is the excursion local time normalized by `ν` iff `ν` is the normalized excursion law of Brownian
motion. The constant `c` is `0`, since `X` spends no time at `0`. -/
theorem isExcursionLocalTime_iff_isBrownianExcursionLaw {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : Ω → CadlagPath ℝ}
    {L : ℝ≥0 → Ω → ℝ} {ν : Measure (CadlagPath ℝ)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) :
    IsExcursionLocalTime 𝓕 P 0 X ν 0 L ↔ IsBrownianExcursionLaw ν := by
  constructor
  · intro hE
    obtain ⟨ν₀, hν₀, -⟩ := existsUnique_isBrownianExcursionLaw
    have hν₀' := hν₀
    obtain ⟨Ω', m', P', 𝓕', X', L', c', hP', hrc', h𝓕', hX', hL', hE'⟩ := hν₀'
    have hνeq : ν₀ = ν := BrownianIntensity.same_intensity h𝓕 hX hL hE h𝓕' hX' hL' hE'
    simpa [hνeq] using hν₀
  · intro hν
    obtain ⟨Ω', m', P', 𝓕', X', L', c', hP', hrc', h𝓕', hX', hL', hE'⟩ := hν
    obtain ⟨h0, hreg, -⟩ := isRegenerativeAt_zero_of_isFiltrationBrownianReal h𝓕 hX
    have hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0 :=
      not_ae_terminalValue_eq_zero_of_isSemimartingaleLocalTime h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL
    obtain ⟨ν₀, ⟨c₀, hE₀⟩, -⟩ :=
      existsUnique_isExcursionLocalTime_of_isSemimartingaleLocalTime h𝓕 hreg h0 hL hpos
    have hc₀ : c₀ = 0 := UniversalLaw.zero_drift h𝓕 hX hL hE₀
    have hνeq : ν = ν₀ := BrownianIntensity.same_intensity h𝓕 hX hL hE₀ h𝓕' hX' hL' hE'
    simpa [hνeq, hc₀] using hE₀

end Kallenberg.Internal.LocalTime
