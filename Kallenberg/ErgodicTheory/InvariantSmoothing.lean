/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.VagueSmoothingConvergence
public import Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing

/-! # Smoothing stationary random measures

[kallenberg2021], 30.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Smoothing of stationary random measures, 30.12 -/

section Smoothing

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]

/-- [kallenberg2021], Theorem 30.12 (i): let `ξ` be a stationary random measure on `ℝ^d` whose
sample intensity `ξ̄` is almost surely finite, and let the probability measures `ν_n` be weakly
asymptotically invariant. Then `ξ ∗ ν_n → ξ̄ λ^d` vaguely in probability. -/
theorem tendstoInMeasureVague_conv_sampleIntensity_smul_volume (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hν : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop) :
    TendstoInMeasureVague (fun n ω ↦ ξ ω ∗ ν n) atTop (fun ω ↦ sampleIntensity ξ P ω • volume) P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureVague_conv_sampleIntensity_smul_volume hξ hfin hν

/-- [kallenberg2021], Theorem 30.12 (ii): let `ξ` be a stationary random measure on `ℝ^d` whose
sample intensity `ξ̄` is almost surely finite, and let the probability measures `ν_n` be
asymptotically invariant. Then `‖ξ ∗ ν_n - ξ̄ λ^d‖_B → 0` in probability for every bounded Borel set
`B`. -/
theorem tendstoInMeasureLocalTotalVariation_conv_sampleIntensity_smul_volume (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    TendstoInMeasureLocalTotalVariation (fun n ω ↦ ξ ω ∗ ν n) atTop (fun ω ↦ sampleIntensity ξ P ω • volume) P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureLocalTotalVariation_conv_sampleIntensity_smul_volume hξ hfin hν

end Smoothing

end Kallenberg

