/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.UniformIntegrability
public import Kallenberg.Internal.Renewal.Overshoot
public import Kallenberg.Internal.Renewal.RenewalLimit
public import Kallenberg.Internal.Renewal.InfiniteMean
public import Kallenberg.Internal.Renewal.RenewalEquation
public import Kallenberg.Internal.Renewal.KeyRenewal

/-! # The renewal theorem and the renewal equation

[kallenberg2021], 12.21 to 12.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 12.21 and 12.22: the renewal theorem -/

section RenewalTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {μ ν : Measure ℝ}

/-- [kallenberg2021], before Theorem 12.21: a walk in `ℝ` whose step law has a mean in
`[-∞, ∞] \ {0}` is transient, for any initial law, and the intensity of its occupation measure is
locally finite. So no integral below is infinite. -/
theorem isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero (hX : IsRandomWalkFrom X μ ν P)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞) (hne : μ.extMean ≠ 0) :
    IsTransientWalk X P ∧ (occupationIntensity X P).IsBoundedlyFinite := by
  exact Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero hX hmean hne

/-- [kallenberg2021], Theorem 12.21 (i) (Blackwell, Feller, Orey), for a mean `m ∈ (0, ∞)`: let `μ`
be non-arithmetic, let `X` be a walk based on `μ` and any initial law `ν`, and let `Y` be the walk
of 12.20, with a stationary occupation measure. Seen from `t`, the occupation measure of `X`
converges in distribution to that of `Y` on `[0, ∞)`, as `t → ∞`, for the vague topology. -/
theorem tendstoVaguelyInDistribution_occupationMeasure (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → ℝ}
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P') :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' := by
  exact Kallenberg.Internal.Renewal.tendstoVaguelyInDistribution_occupationMeasure hX hna hint hpos hY

/-- [kallenberg2021], Theorem 12.21 (i), for a mean `m ∈ [-∞, 0)` or `m = ∞`: seen from `t`, the
occupation measure of the walk converges in distribution to `0` on `[0, ∞)`, as `t → ∞`, for the
vague topology. -/
theorem tendstoVaguelyInDistribution_occupationMeasure_zero (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic) (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean < 0 ∨ μ.extMean = ⊤) :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  exact Kallenberg.Internal.Renewal.tendstoVaguelyInDistribution_occupationMeasure_zero hX hna hmean hm

/-- [kallenberg2021], Theorem 12.21 (ii), for every mean `m ∈ [-∞, ∞] \ {0}`: let `μ` be
non-arithmetic. Seen from `t`, the intensity of the occupation measure converges vaguely on
`[0, ∞)`, as `t → ∞`, to `(m⁻¹ ∨ 0) λ`. Here `m⁻¹ = 0` for `m = ±∞`, so that the limit is `0` for
`m < 0` and for `m = ∞`. -/
theorem tendstoVaguely_occupationIntensity (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞) (hne : μ.extMean ≠ 0) :
    Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  exact Kallenberg.Internal.Renewal.tendstoVaguely_occupationIntensity hX hna hmean hne

/-- [kallenberg2021], Theorem 12.21 (ii), the equality `E ξ̃ = (m⁻¹ ∨ 0) λ`: for a mean
`m ∈ (0, ∞)`, the limit in the convergence of the intensities is the intensity of the stationary
occupation measure of 12.20. In the other cases `ξ̃ = 0`, and `m⁻¹ ∨ 0 = 0`. -/
theorem occupationIntensity_stationary_eq :
    (Integrable (fun x : ℝ ↦ x) μ → 0 < ∫ x, x ∂μ → IsRandomWalkFrom X μ μ.ladderHeightLaw.equilibriumDelay P →
      (occupationIntensity X P).futureFrom 0 = (max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) ∧
      (μ.extMean < 0 ∨ μ.extMean = ⊤ → (max μ.extMean⁻¹ 0).toENNReal = 0) := by
  exact Kallenberg.Internal.Renewal.occupationIntensity_stationary_eq

/-- [kallenberg2021], Lemma 12.22: let `X` be a walk with a non-arithmetic step law `μ` of mean
`m ∈ (0, ∞)` and any initial law. For every `t`, almost surely some `X n` is at least `t`. As
`t → ∞`, the law of the first value `X n - t ≥ 0` converges weakly to the initial law of 12.20,
which is the limit `ν̃` of the book. -/
theorem tendstoInDistribution_overshoot (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    (∀ t : ℝ, ∀ᵐ ω ∂P, ∃ n, t ≤ X n ω) ∧
      ∃ _ : IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay,
        TendstoInDistribution (fun (t : ℝ) ω ↦ overshoot (fun n ↦ X n ω) t) atTop (fun x : ℝ ↦ x) (fun _ ↦ P)
          μ.ladderHeightLaw.equilibriumDelay := by
  exact Kallenberg.Internal.Renewal.tendstoInDistribution_overshoot hX hna hint hpos

end RenewalTheorem

/-! ### 12.23: uniform integrability -/

section UniformIntegrability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → E} {μ ν : Measure E}

/-- [kallenberg2021], Lemma 12.23: let `X` be a transient random walk in `ℝᵈ` with any initial law,
with occupation measure `ξ`, and let `B` be a bounded Borel set. Almost surely `ξ (B + x)` is finite
for all `x`, and the variables `ξ (B + x)`, `x ∈ ℝᵈ`, are uniformly integrable. -/
theorem uniformIntegrable_occupationMeasure_translate (hX : IsRandomWalkFrom X μ ν P) (htr : IsTransientWalk X P)
    {B : Set E} (hB : MeasurableSet B) (hbdd : Bornology.IsBounded B) :
    (∀ᵐ ω ∂P, ∀ x, occupationMeasure X ω ((fun y ↦ y + x) '' B) < ∞) ∧
      (∀ x, AEStronglyMeasurable (fun ω ↦ (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) P) ∧
      UniformIntegrable (fun (x : E) ω ↦ (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) 1 P := by
  exact Kallenberg.Internal.Renewal.uniformIntegrable_occupationMeasure_translate hX htr hB hbdd

end UniformIntegrability

/-! ### 12.24: the renewal equation -/

section RenewalEquation

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ≥0 → ℝ}

/-- [kallenberg2021], Theorem 12.24 (i): let `μ ≠ δ₀` be a law on `[0, ∞)`, with renewal measure
`μ̄`, and let `f` be measurable and locally bounded on `[0, ∞)`. Then `F = f ∗ μ̄` is measurable and
locally bounded, it solves the renewal equation `F = f + F ∗ μ`, and it is the only locally bounded
solution. A solution is a function `F`, measurable or not, whose integrals `(F ∗ μ)_t` exist for all
`t`; this holds if `F` is measurable and locally bounded. -/
theorem renewalEquation_existsUnique (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0) (hf : Measurable f)
    (hfb : IsLocallyBoundedFun f) :
    (Measurable (halfLineConv f μ.renewalMeasure) ∧ IsLocallyBoundedFun (halfLineConv f μ.renewalMeasure) ∧
      ∀ t, halfLineConv f μ.renewalMeasure t = f t + halfLineConv (halfLineConv f μ.renewalMeasure) μ t) ∧
      ∀ F : ℝ≥0 → ℝ, IsLocallyBoundedFun F →
        (∀ t : ℝ≥0, IntegrableOn (fun s : ℝ ↦ F (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ) →
          (∀ t, F t = f t + halfLineConv F μ t) → F = halfLineConv f μ.renewalMeasure := by
  exact Kallenberg.Internal.Renewal.renewalEquation_existsUnique hμ hne hf hfb

/-- [kallenberg2021], Theorem 12.24 (ii): let `μ` be a non-arithmetic law on `[0, ∞)` with mean
`m ∈ (0, ∞]`, and let `f` be directly Riemann integrable. Then the solution `F = f ∗ μ̄` of the
renewal equation satisfies `F_t → m⁻¹ λ f` as `t → ∞`, with `m⁻¹ = 0` for `m = ∞`. A non-arithmetic
law is not `δ₀`, so `m > 0`, and `f` is bounded by
`MeasureTheory.IsDirectlyRiemannIntegrable.exists_bound`. -/
theorem tendsto_halfLineConv_renewalMeasure (hμ : μ (Set.Iio 0) = 0) (hna : μ.IsNonArithmetic)
    (hf : IsDirectlyRiemannIntegrable f) :
    Tendsto (halfLineConv f μ.renewalMeasure) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal * ∫ t, f t ∂lebesgueNNReal)) := by
  exact Kallenberg.Internal.Renewal.tendsto_halfLineConv_renewalMeasure hμ hna hf

end RenewalEquation

end Kallenberg

