/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.WeightFunctionVariation
public import Kallenberg.Internal.ErgodicTheory.ConvexSetParallelGeometry
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow

/-! # Weight functions and stationary random measures

[kallenberg2021], 30.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions: convergence in `[0, ∞]`, weight functions, vague convergence in probability
-/

section ChecksConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

variable {d : ℕ}

/-- Check of `IsWeightFunction`: the density of the uniform law on a set of finite positive volume.
-/
theorem isWeightFunction_indicator {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hB₀ : volume B ≠ 0) (hB₁ : volume B ≠ ∞) :
    IsWeightFunction (B.indicator fun _ ↦ (volume B).toNNReal⁻¹) := by
  exact Kallenberg.Internal.ErgodicTheory.isWeightFunction_indicator hB hB₀ hB₁

/-- [kallenberg2021], before Theorem 30.11: the weight functions `f_n` are asymptotically invariant,
which means that the measures `f_n · λ^d` are, iff `∫ |f_n(x + s) - f_n(x)| dx → 0` for every `s`.
-/
theorem isAsymptoticallyInvariant_withDensity_iff_tendsto_lintegral_enorm_sub {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : ∀ n, IsWeightFunction (f n)) :
    Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop ↔
      ∀ s, Tendsto (fun n ↦ ∫⁻ x, ‖(f n (x + s) : ℝ) - f n x‖ₑ) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.isAsymptoticallyInvariant_withDensity_iff_tendsto_lintegral_enorm_sub hf

/-- The uniform laws on the sets of Theorem 30.10 are asymptotically invariant. So the averages of
Theorem 30.10 are averages of the kind considered in Theorem 30.11. If `B_n` has volume `0`, the
conditional measure is `0` in Lean; this can only happen for finitely many `n`. -/
theorem isAsymptoticallyInvariant_cond_of_isConvexAveragingSequence {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) :
    Measure.IsAsymptoticallyInvariant (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))[|B n]) atTop := by
  exact Kallenberg.Internal.ErgodicTheory.isAsymptoticallyInvariant_cond_of_isConvexAveragingSequence hB

/-- The convolution `ξ ∗ ν` of Theorem 30.12 is a stationary random measure, if the sample intensity
of `ξ` is almost surely finite. In particular it is almost surely finite on bounded sets. -/
theorem isStationaryRandomMeasure_conv {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsStationaryRandomMeasure (fun ω ↦ ξ ω ∗ ν) P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryRandomMeasure_conv hξ hfin ν

end ChecksConvergence

end Kallenberg

