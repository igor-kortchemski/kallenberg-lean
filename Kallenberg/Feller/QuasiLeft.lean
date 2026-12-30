/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.PredictableTimes

/-! # Quasi-left-continuity of Feller processes

[kallenberg2021], 17.29. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.29: quasi-left-continuity -/

section QuasiLeftContinuity

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Proposition 17.29 (Blumenthal, Meyer): let `X` be the canonical Feller process
with initial law `ν`, and `τ` an optional time for its filtration completed for `P_ν`; every
optional time of the uncompleted filtration is one. Equivalent are: (i) `τ` is predictable; (ii) `τ`
is accessible; (iii) `X_{τ-} = X_τ` almost surely on `{τ < ∞}`. Predictable and accessible are the
notions of Chapter 10, for the completed filtration. Where `τ = 0`, `X_{τ-} = X_0`. -/
theorem isPredictableTime_tfae_leftLim_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q)) τ) :
    [IsPredictableTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q))
        (ν.bind Q).completion τ,
      IsAccessibleTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q))
        (ν.bind Q).completion τ,
      ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, τ x = t → Function.leftLim x.1 t = x.1 t].TFAE := by
  exact Kallenberg.Internal.Feller.isPredictableTime_tfae_leftLim_eq hQ ν hτ

/-- [kallenberg2021], after Proposition 17.29: if `X` is almost surely continuous under `P_ν`, as a
process in `S ∪ {∞}`, then every optional time is predictable. -/
theorem isPredictableTime_of_ae_continuous (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ x ∂ν.bind Q, Continuous x.1) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q)) τ) :
    IsPredictableTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q))
      (ν.bind Q).completion τ := by
  exact Kallenberg.Internal.Feller.isPredictableTime_of_ae_continuous hQ ν hc hτ

/-- [kallenberg2021], before Proposition 17.29: the filtration of the canonical Feller process,
completed for `P_ν`, is quasi-left-continuous. -/
theorem isQuasiLeftContinuous_completedFellerFiltration (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S))
    [IsProbabilityMeasure ν] :
    Filtration.IsQuasiLeftContinuous (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion := by
  exact Kallenberg.Internal.Feller.isQuasiLeftContinuous_completedFellerFiltration hQ ν

end QuasiLeftContinuity

end Kallenberg

