/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.CompensatedIntegral
public import Kallenberg.Internal.PointProcesses.IntegralInProbability
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonIntegralCriteria
public import Kallenberg.Internal.PointProcesses.PoissonMoments
public import Kallenberg.Internal.PointProcesses.SymmetrizedIntegral
public import Kallenberg.Internal.PointProcesses.SymmetrizedIntegralBounds

/-! # Auxiliary results

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

/-- [kallenberg2021], Proposition 15.20 (iii): existence of a compensated Poisson integral is
equivalent to finiteness of the truncated second/absolute moments and to tightness of the elementary
integral laws. -/
theorem existsIntegralInProbability_compensated_iff {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ => μ) f P ↔
        ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) |f s|) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ (fun _ => μ) f P ↔
        IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ => μ) f P)) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  have hex_tight : ExistsIntegralInProbability ξ (fun _ => μ) f P →
      IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ => μ) f P) := by
    rintro ⟨Z, hZ⟩
    exact isTightMeasureSet_of_hasIntegralInProbability hξ.measurable measurable_const hξb hμb hZ
  refine ⟨?_, hex_tight, ?_⟩
  · constructor
    · intro hex
      exact lintegral_min_sq_abs_lt_top_of_isTightMeasureSet_compensated hξ hf (hex_tight hex)
    · exact existsIntegralInProbability_compensated_of_lintegral_min_sq_abs hξ hf
  · intro ht
    exact existsIntegralInProbability_compensated_of_lintegral_min_sq_abs hξ hf
      (lintegral_min_sq_abs_lt_top_of_isTightMeasureSet_compensated hξ hf ht)

end Kallenberg.Internal.PointProcesses
