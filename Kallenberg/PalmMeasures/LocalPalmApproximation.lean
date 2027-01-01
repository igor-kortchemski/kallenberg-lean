/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.DissectionDifferentiation
public import Kallenberg.Internal.PalmMeasures.TotalVariationSmallCells
public import Kallenberg.Internal.PalmMeasures.ConditionalMeansSmallCells
public import Kallenberg.Internal.PalmMeasures.InfiniteCellIntensities
public import Kallenberg.Internal.PalmMeasures.PalmLawCounterexample
public import Kallenberg.Internal.PalmMeasures.InfiniteConditionalMeans

/-! # Local approximation of Palm measures

[kallenberg2021], 31.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Local approximations, 31.9 -/

section Local

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] {ξ : Ω → Measure S} {I : ℕ → ℕ → Set S}

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 31.9 (i): for a simple point process `ξ` and a dissection system `I`,
for almost every `s` for `E ξ`, the probabilities `P{ξ B > 0}` and `P{ξ B = 1}` are equivalent to
`E ξ B`, as `B` runs through the sets `I n (j n)` that contain `s`. The hypothesis `hcell` says that
almost every `s` is in some set of the system with finite intensity. It is stronger than the
σ-finiteness of `E ξ`, which is not sufficient, see
`exists_measure_apply_pos_div_intensity_eq_zero`. The book also assumes that `P` is a probability
measure; it is not needed. -/
theorem ae_tendsto_measure_apply_div_intensity (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) :
    ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ P {ω | 0 < ξ ω (I n (j n))} / P {ω | ξ ω (I n (j n)) = 1}) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ P {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 1) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_measure_apply_div_intensity hξ hsimple hI hcell

/-- [kallenberg2021], Theorem 31.9 (ii): the conditional laws of `1_B ξ` given `ξ B > 0` and given
`ξ B = 1` are close in total variation. They are also close to the average over `x ∈ B`, for the
measure `E ξ`, of the Palm laws of `1_B ξ` at `x`, and to the law of `δ_σ`, where `σ` has the
normalized law of `E ξ` on `B`. With the Palm law at the single point `s` instead of the average
this can fail, see `etvDist_cond_palmKernel_dirac_eq_two`. -/
theorem ae_tendsto_etvDist_cond_restrict (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞)
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ etvDist (P[|{ω | 0 < ξ ω (I n (j n))}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          ((P.bind ξ)[|I n (j n)].bind fun x ↦
            (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (I n (j n)))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          ((P.bind ξ)[|I n (j n)].map Measure.dirac)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_etvDist_cond_restrict hξ hsimple hI hcell hκ

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 31.9 (iii): for a random variable `η ≥ 0`, the conditional means of
`η` given `ξ B > 0` and given `ξ B = 1` tend to the mean of the Palm measure of `η` at `s`, which is
finite. The hypotheses `hcell` and `hcellη` say that almost every `s` is in some set of the system
with finite `E ξ`, and in one with finite `E(η ξ)`. That `E ξ` and `E(η ξ)` are σ-finite is not
sufficient, see `exists_lintegral_cond_eq_top_and_palmKernel_lt_top`. The book also assumes that `P`
is a probability measure; it is not needed. -/
theorem ae_tendsto_lintegral_cond_palmKernel (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) {η : Ω → ℝ≥0} (hη : Measurable η)
    (hcellη : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ ∫⁻ ω, η ω * ξ ω (I n j) ∂P ≠ ∞) {κ : Kernel S ℝ≥0}
    (hκ : IsPalmKernel κ (P.bind ξ) ξ η P) :
    ∀ᵐ s ∂(P.bind ξ), ∫⁻ y, y ∂(κ s) < ∞ ∧ ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ ∫⁻ ω, η ω ∂P[|{ω | 0 < ξ ω (I n (j n))}]) atTop (𝓝 (∫⁻ y, y ∂(κ s))) ∧
        Tendsto (fun n ↦ ∫⁻ ω, η ω ∂P[|{ω | ξ ω (I n (j n)) = 1}]) atTop (𝓝 (∫⁻ y, y ∂(κ s))) := by
  exact Kallenberg.Internal.PalmMeasures.ae_tendsto_lintegral_cond_palmKernel hξ hsimple hI hcell hη hcellη hκ

/-- [kallenberg2021], Theorem 31.9 (i), the literal reading does not hold: there are a simple point
process on `ℝ` with σ-finite intensity `E ξ ≠ 0` and a dissection system such that, for almost every
`s`, `P{ξ B > 0} / E ξ B = 0` for all the sets `B` of the system that contain `s`. The points of `ξ`
are the first `N` dyadic numbers of `[0, 1)`, where `P{N ≥ i} = 1 / i`. -/
theorem exists_measure_apply_pos_div_intensity_eq_zero :
    ∃ (ξ : ℝ → Measure ℝ) (I : ℕ → ℕ → Set ℝ), IsPointProcess ξ (volume.restrict (Set.Icc 0 1)) ∧
      (∀ ω, (ξ ω).IsSimplePointMeasure) ∧ IsDissectionSystem I ∧
        (∀ s : ℝ, ∀ U : Set ℝ, IsOpen U → s ∈ U → ∃ n j, s ∈ I n j ∧ I n j ⊆ U) ∧ SigmaFinite ((volume.restrict (Set.Icc 0 1)).bind ξ) ∧
      (volume.restrict (Set.Icc 0 1)).bind ξ ≠ 0 ∧
      ∀ᵐ s ∂((volume.restrict (Set.Icc 0 1)).bind ξ), ∀ n j, s ∈ I n j →
        volume.restrict (Set.Icc 0 1) {ω | 0 < ξ ω (I n j)} / (volume.restrict (Set.Icc 0 1)).bind ξ (I n j) = 0 := by
  exact Kallenberg.Internal.PalmMeasures.exists_measure_apply_pos_div_intensity_eq_zero

/-- [kallenberg2021], Theorem 31.9 (ii), the reading with the Palm law at the single point `s` does
not hold: if `ξ = δ_U`, with `U` uniform on `[0, 1]`, then the total variation between the
conditional law of `1_B ξ` given `ξ B = 1` and the Palm law of `1_B ξ` at `s` is `2`, the largest
possible value, for almost every `s` and for all the sets `B ∋ s` of any dissection system. The
first law is that of `δ_σ`, with `σ` uniform on `B ∩ [0, 1]`, and the second one is the unit mass at
`δ_s`. -/
theorem etvDist_cond_palmKernel_dirac_eq_two {I : ℕ → ℕ → Set ℝ} (hI : IsDissectionSystem I) {κ : Kernel ℝ (BoundedlyFiniteMeasure ℝ)}
    (hκ : IsPalmKernel κ (volume.restrict (Set.Icc 0 1)) (fun ω : ℝ ↦ Measure.dirac ω) (fun ω ↦ (Measure.dirac ω).boundedlyFiniteVersion)
      (volume.restrict (Set.Icc 0 1))) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ n j, s ∈ I n j →
      etvDist ((volume.restrict (Set.Icc (0 : ℝ) 1))[|{ω | Measure.dirac ω (I n j) = 1}].map fun ω ↦ (Measure.dirac ω).restrict (I n j))
        ((κ s).map fun μ : BoundedlyFiniteMeasure ℝ ↦ (μ : Measure ℝ).restrict (I n j)) = 2 := by
  exact Kallenberg.Internal.PalmMeasures.etvDist_cond_palmKernel_dirac_eq_two hI hκ

/-- [kallenberg2021], Theorem 31.9 (iii), the literal reading does not hold: for `ξ = δ_U`, with `U`
uniform on `[0, 1]`, there are a function `h ≥ 0` and a dissection system such that `η = h(U)` has a
σ-finite `E(η ξ)`, but, for almost every `s`, the conditional mean of `η` given `ξ B > 0` is
infinite for all the sets `B ∋ s` of the system, while the mean of the Palm measure of `η` at `s` is
`h(s) < ∞`. One can take `h(x) = ∑ₖ 2^{-k} / |x - q_k|`, for an enumeration `(q_k)` of the rational
numbers. -/
theorem exists_lintegral_cond_eq_top_and_palmKernel_lt_top :
    ∃ (h : ℝ → ℝ≥0) (I : ℕ → ℕ → Set ℝ), Measurable h ∧ IsDissectionSystem I ∧
        (∀ s : ℝ, ∀ U : Set ℝ, IsOpen U → s ∈ U → ∃ n j, s ∈ I n j ∧ I n j ⊆ U) ∧
      SigmaFinite ((volume.restrict (Set.Icc 0 1)).bind fun ω : ℝ ↦ (h ω : ℝ≥0∞) • Measure.dirac ω) ∧
      ∀ κ : Kernel ℝ ℝ≥0, IsPalmKernel κ (volume.restrict (Set.Icc 0 1)) (fun ω : ℝ ↦ Measure.dirac ω) h (volume.restrict (Set.Icc 0 1)) →
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∫⁻ y, y ∂(κ s) = h s ∧
          ∀ n j, s ∈ I n j → ∫⁻ ω, h ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1))[|{ω | 0 < Measure.dirac ω (I n j)}] = ∞ := by
  exact Kallenberg.Internal.PalmMeasures.exists_lintegral_cond_eq_top_and_palmKernel_lt_top

end Local

end Kallenberg

