/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ConvexSetAlmostSureAverages
public import Kallenberg.Internal.ErgodicTheory.ConvexSetLpAverages
public import Kallenberg.Internal.ErgodicTheory.WeightAverageL1Convergence
public import Kallenberg.Internal.ErgodicTheory.WeightAverageProbabilityConvergence
public import Kallenberg.Internal.ErgodicTheory.WeightAverageLpConvergence

/-! # Averages of stationary random measures

[kallenberg2021], 30.10, 30.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Averages of stationary random measures, 30.10 and 30.11 -/

section Averages

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 30.10 (Nguyen and Zessin), almost sure convergence: for a stationary
random measure `ξ` on `ℝ^d`, the averages `ξ B_n / λ^d B_n` over an increasing sequence of bounded,
convex Borel sets `B_n` whose inner radius tends to infinity converge almost surely to the sample
intensity of `ξ`. No moment is assumed, and the limit may be infinite. -/
theorem ae_tendsto_div_volume_sampleIntensity (hξ : IsStationaryRandomMeasure ξ P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ ω (B n) / volume (B n)) atTop (𝓝 (sampleIntensity ξ P ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_div_volume_sampleIntensity hξ hB

/-- [kallenberg2021], Theorem 30.10 (Nguyen and Zessin), convergence in `L^p`: if the mass of the
unit cube is in `L^p`, with `1 ≤ p < ∞`, then the convergence also holds in `L^p`. The book's cube
`[0, 1]^d` is closed; the cube here is `[0, 1)^d`, which has almost surely the same mass, since the
mean measure of `ξ` is a multiple of Lebesgue measure. -/
theorem tendstoInLpENNReal_div_volume_sampleIntensity (hξ : IsStationaryRandomMeasure ξ P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hξp : MemLp (fun ω ↦ ξ ω (euclideanCube 1)) p P) :
    TendstoInLpENNReal (fun n ω ↦ ξ ω (B n) / volume (B n)) atTop (sampleIntensity ξ P) p P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInLpENNReal_div_volume_sampleIntensity hξ hB hp hp' hξp

variable {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}

/-- [kallenberg2021], Theorem 30.11 (i): let `ξ` be a stationary random measure on `ℝ^d`, and let
the weight functions `f_n` be asymptotically invariant. Then `ξ f_n` tends in probability to the
sample intensity of `ξ`. No moment is assumed, and the limit may be infinite. -/
theorem tendstoInMeasureENNReal_lintegral_sampleIntensity (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) :
    TendstoInMeasureENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureENNReal_lintegral_sampleIntensity hξ hf hinv

/-- [kallenberg2021], Theorem 30.11 (ii): under the same hypotheses, `ξ f_n` tends to the sample
intensity in `L¹` iff the mass of the unit cube has a finite mean. Convergence in `L¹` includes that
the variables are in `L¹`; otherwise the equivalence would fail for `ξ = ζ λ^d` with `E ζ = ∞`,
where `ξ f_n` is equal to the sample intensity `ζ`. -/
theorem tendstoInLpENNReal_one_lintegral_sampleIntensity_iff_lintegral_lt_top (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) 1 P ↔ ∫⁻ ω, ξ ω (euclideanCube 1) ∂P < ∞ := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInLpENNReal_one_lintegral_sampleIntensity_iff_lintegral_lt_top hξ hf hinv

/-- [kallenberg2021], Theorem 30.11 (iii): under the same hypotheses, `ξ f_n` tends to the sample
intensity in `L^p` iff the variables `(ξ f_n)^p` are uniformly integrable. This contains that they
are almost surely finite, which is stated apart since Mathlib's notion is for real variables. The
book takes `p > 1`; the statement also holds for `p = 1`. -/
theorem tendstoInLpENNReal_lintegral_sampleIntensity_iff_uniformIntegrable (hξ : IsStationaryRandomMeasure ξ P)
    (hf : ∀ n, IsWeightFunction (f n)) (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) (ENNReal.ofReal p) P ↔
      (∀ n, ∀ᵐ ω ∂P, ∫⁻ x, f n x ∂ξ ω < ∞) ∧ UniformIntegrable (fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) 1 P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInLpENNReal_lintegral_sampleIntensity_iff_uniformIntegrable hξ hf hinv hp

/-- [kallenberg2021], Theorem 30.11, last sentence: the convergence in `L^p` holds if the mass of
the unit cube is in `L^p` and if `f_n ≤ c 1_{B_n} / λ^d B_n` for some constant `c` and some sets
`B_n` as in Theorem 30.10. The book writes the inequality up to a constant factor, which does not
depend on `n`. By the previous theorem, the variables `(ξ f_n)^p` are then uniformly integrable. -/
theorem tendstoInLpENNReal_lintegral_sampleIntensity_of_le_indicator (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) {p : ℝ} (hp : 1 ≤ p)
    (hξp : MemLp (fun ω ↦ ξ ω (euclideanCube 1)) (ENNReal.ofReal p) P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) {c : ℝ≥0} (hfB : ∀ n x, (f n x : ℝ≥0∞) ≤ c * ((B n).indicator 1 x / volume (B n))) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) (ENNReal.ofReal p) P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInLpENNReal_lintegral_sampleIntensity_of_le_indicator hξ hf hinv hp hξp hB hfB

end Averages

end Kallenberg

