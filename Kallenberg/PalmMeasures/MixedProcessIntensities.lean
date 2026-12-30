/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.MixedMeans

/-! # Intensities of mixed Poisson and mixed binomial processes

[kallenberg2021], 31.10. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] {ξ : Ω → Measure S}
  {lam : Measure S}

/-! ### Mixed Poisson processes -/

/-- [kallenberg2021], Theorem 31.10, for a mixed Poisson process `ξ` based on `λ`, with mixing
variable `α`: the intensity is `E ξ = (E α) λ`. The mean `E α` can be infinite. -/
theorem bind_eq_smul_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {α : Ω → ℝ≥0} (hξ : IsMixedPoissonProcess ξ lam α P) :
    P.bind ξ = (∫⁻ ω, (α ω : ℝ≥0∞) ∂P) • lam := by
  exact Kallenberg.Internal.PalmMeasures.bind_eq_smul_of_isMixedPoissonProcess hξ

/-- [kallenberg2021], Theorem 31.10, on the choice of `λ` as supporting measure, for a mixed Poisson
process `ξ` based on `λ`, with mixing variable `α`: the measure `λ` is a supporting measure of `ξ`
iff `λ = 0` or `E α > 0`. If `S` is a standard Borel space, the Palm kernels of the theorem exist
for the measure `λ` even when it is not a supporting measure, see
`exists_isPalmKernel_and_map_sub_dirac_eq_mixedPoissonLaw`. -/
theorem isSupportingMeasure_iff_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) : IsSupportingMeasure lam ξ P ↔ lam = 0 ∨ 0 < ∫⁻ ω, (α ω : ℝ≥0∞) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.isSupportingMeasure_iff_of_isMixedPoissonProcess hξ

/-- [kallenberg2021], Theorem 31.10: the base measure `λ` of a mixed Poisson process need not be a
supporting measure. On the space with one point, take `λ = δ` and the mixing variable `0`: the
process is `ξ = 0`, so `E ξ = 0`, while `λ ≠ 0`. -/
theorem exists_isMixedPoissonProcess_and_not_isSupportingMeasure :
    ∃ (lam : Measure Unit) (ξ : Unit → Measure Unit), IsFiniteMeasure lam ∧ lam ≠ 0 ∧
      IsMixedPoissonProcess ξ lam (fun _ ↦ 0) (Measure.dirac ()) ∧ ¬ IsSupportingMeasure lam ξ (Measure.dirac ()) := by
  exact Kallenberg.Internal.PalmMeasures.exists_isMixedPoissonProcess_and_not_isSupportingMeasure

/-! ### Mixed binomial processes -/

/-- [kallenberg2021], Theorem 31.10, for a mixed binomial process `ξ` based on `λ / ‖λ‖`, with
number of points `N`: the intensity is `E ξ = (E N / ‖λ‖) λ`. The mean `E N` can be infinite. The
hypothesis contains `0 < ‖λ‖ < ∞`. -/
theorem bind_eq_smul_of_isMixedBinomialProcess {N : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) :
    P.bind ξ = ((∫⁻ ω, (N ω : ℝ≥0∞) ∂P) / lam Set.univ) • lam := by
  exact Kallenberg.Internal.PalmMeasures.bind_eq_smul_of_isMixedBinomialProcess hξ

/-- [kallenberg2021], Theorem 31.10, on the choice of `λ` as supporting measure, for a mixed
binomial process `ξ` based on `λ / ‖λ‖`, with number of points `N`: the measure `λ` is a supporting
measure of `ξ` iff `E N > 0`. The hypothesis contains `0 < ‖λ‖ < ∞`, so the case `λ = 0` does not
occur. If `S` is a localized standard Borel space, the Palm kernels of the theorem exist for the
measure `λ` even when it is not a supporting measure, see
`exists_isPalmKernel_and_map_sub_dirac_eq_mixedBinomialLaw`. -/
theorem isSupportingMeasure_iff_of_isMixedBinomialProcess {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) : IsSupportingMeasure lam ξ P ↔ 0 < ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.isSupportingMeasure_iff_of_isMixedBinomialProcess hξ

/-- [kallenberg2021], Theorem 31.10: the base measure `λ` of a mixed binomial process need not be a
supporting measure. On the space with one point, take `λ = δ` and `N = 0` points: the process is
`ξ = 0`, so `E ξ = 0`, while `λ ≠ 0`. -/
theorem exists_isMixedBinomialProcess_and_not_isSupportingMeasure :
    ∃ (lam : Measure Unit) (ξ : Unit → Measure Unit), IsFiniteMeasure lam ∧ lam ≠ 0 ∧
      IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) (fun _ ↦ 0) (Measure.dirac ()) ∧
        ¬ IsSupportingMeasure lam ξ (Measure.dirac ()) := by
  exact Kallenberg.Internal.PalmMeasures.exists_isMixedBinomialProcess_and_not_isSupportingMeasure

end Kallenberg
