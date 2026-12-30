/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VoidCriterionCounterexample
public import Kallenberg.Internal.VagueConvergence.VoidProbabilityConvergence

/-! # Convergence criteria for point processes

[kallenberg2021], 23.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### 23.25: convergence of point processes -/

section PointProcesses

/-- [kallenberg2021], Theorem 23.25, with the hypothesis made explicit that the semiring is
dissecting: let `ζ, ξ_1, ξ_2, …` be point processes on a separable, complete metric space, with `ζ`
almost surely simple. Let `𝒰` be a dissecting ring of bounded measurable sets `U` with `ζ ∂U = 0`
almost surely, and `C ⊆ 𝒰` a dissecting semiring. Then `ξ_n → ζ` in distribution for the vague
topology iff `P {ξ_n U = 0} → P {ζ U = 0}` for all `U` in `𝒰` and
`limsup P {ξ_n J > 1} ≤ P {ζ J > 1}` for all `J` in `C`. Both classes are dissecting in the
topological sense. If this is asked of `𝒰` only, the conclusion can fail, see
`exists_isSetSemiring_tendsto_measure_eq_zero_not_tendstoInLawVague`. -/
theorem tendstoInLawVague_iff_tendsto_measure_eq_zero_and_limsup_le {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hζs : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure) {𝒰 C : Set (Set S)} (h𝒰 : IsSetRing 𝒰) (h𝒰dis : IsTopologicallyDissecting 𝒰)
    (h𝒰ζ : 𝒰 ⊆ boundedContinuitySets ζ P') (hC : IsSetSemiring C) (hCdis : IsTopologicallyDissecting C) (hC𝒰 : C ⊆ 𝒰) :
    TendstoInLawVague ξ atTop ζ P P' ↔
      (∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0}))) ∧
        ∀ J ∈ C, limsup (fun n ↦ P n {ω | 1 < ξ n ω J}) atTop ≤ P' {ω | 1 < ζ ω J} := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_iff_tendsto_measure_eq_zero_and_limsup_le hξ hζ hζs h𝒰 h𝒰dis h𝒰ζ hC hCdis hC𝒰

/-- [kallenberg2021], Theorem 23.25: the statement does not hold if only the ring `𝒰` is dissecting.
On the line, take the non-random point processes `δ_0` and `ξ_n = 2 δ_0`, the ring of all the
bounded Borel sets `U` with `0 ∉ ∂U`, and the semiring whose only member is the empty set. The two
conditions hold, but `ξ_n` does not converge to `δ_0`. -/
theorem exists_isSetSemiring_tendsto_measure_eq_zero_not_tendstoInLawVague :
    ∃ 𝒰 C : Set (Set ℝ), IsSetRing 𝒰 ∧ IsTopologicallyDissecting 𝒰 ∧
      𝒰 ⊆ boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧ IsSetSemiring C ∧ C ⊆ 𝒰 ∧
      IsPointProcess (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧
      (Measure.dirac (0 : ℝ)).IsSimplePointMeasure ∧
      IsPointProcess (fun _ : Unit ↦ (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧
      (∀ U ∈ 𝒰, Tendsto (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit) {_ω | ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) U = 0}) atTop
        (𝓝 ((Measure.dirac () : Measure Unit) {_ω | Measure.dirac (0 : ℝ) U = 0}))) ∧
      (∀ J ∈ C, limsup (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit) {_ω | 1 < ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) J}) atTop ≤
        (Measure.dirac () : Measure Unit) {_ω | 1 < Measure.dirac (0 : ℝ) J}) ∧
      ¬ TendstoInLawVague (fun (_ : ℕ) (_ : Unit) ↦ (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) atTop
        (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  exact Kallenberg.Internal.VagueConvergence.exists_isSetSemiring_tendsto_measure_eq_zero_not_tendstoInLawVague

end PointProcesses

end Kallenberg

