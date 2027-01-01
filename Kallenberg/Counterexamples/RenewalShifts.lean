/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Kallenberg.Internal.Counterexamples.RenewalShift
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Counterexamples on renewal processes for the right shifts

[kallenberg2021], 12.19, 12.20 and 12.21.

In the reading of these results used here, the measure `ξ` on `ℝ` is shifted to the right:
`(θ_t ξ) B = ξ (B - t)`. This is `Measure.translate t ξ`, and its restriction to `[0, ∞)` is
`(ξ.translate t).futureFrom 0`.

With this shift, no delay makes a renewal process stationary, the process of 12.19 (ii) and 12.20 is
not stationary, although its intensity is the expected one, and the limits in 12.21 do not hold for
a finite mean `m ≠ 0`. The theorems of this library use the measure seen from `t`, which is
`ξ.futureFrom t`, with mass `ξ (B + t)` on `B`: see `Kallenberg.exists_stationary_delay_iff`, for a
renewal process started at `0` with positive mean,
`Kallenberg.isStationaryOnHalfLine_occupationMeasure` and
`Kallenberg.tendstoVaguely_occupationIntensity`.

The measure on `ℝ` is shifted first, and then restricted to `[0, ∞)`. If it were restricted first,
the same conclusions would fail, except that the limits `0` in 12.21 would hold for `m ∈ (-∞, 0)`.

The last counterexample, for 12.19 (iii), does not depend on the direction of the shift. General
statements of nonexistence and of nonconvergence come with explicit examples. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 12.19 (i), (ii) and 12.20: stationarity for the right shifts -/

section RightShiftStationarity

/-- [kallenberg2021], before Theorem 12.19: let `ξ` be a random measure on `ℝ` with finite mass on
`(-∞, 0)`. If its law on `[0, ∞)` is invariant under the right shifts, then almost surely `ξ` has no
mass on `[0, ∞)`. In particular, a random measure carried by `[0, ∞)` and invariant under the right
shifts is almost surely `0`. -/
theorem ae_measure_Ici_eq_zero_of_isRightShiftStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ} (hfin : ∀ᵐ ω ∂P, ξ ω (Set.Iio 0) < ∞)
    (hξ : IsRightShiftStationaryOnHalfLine ξ P) : ∀ᵐ ω ∂P, ξ ω (Set.Ici 0) = 0 := by
  exact Internal.Counterexamples.RenewalShift.ae_measure_Ici_eq_zero_of_isRightShiftStationaryOnHalfLine hfin hξ

/-- [kallenberg2021], Theorem 12.19 (i), with the right shifts: no renewal process has a stationary
version, whatever the mean of its spacing law `μ` and its own delay law `ν`. The delay `α ≥ 0` may
be defined on an extension of the probability space, and it may even depend on the process. For a
process started at `0` with a positive mean, `Kallenberg.exists_stationary_delay_iff` gives an
independent delay that makes the process seen from `t` stationary iff the mean is finite. -/
theorem not_exists_isRightShiftStationaryOnHalfLine_delay {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) :
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
        (∀ᵐ ω ∂P', 0 ≤ α ω) ∧
        IsRightShiftStationaryOnHalfLine
          (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P' := by
  exact Internal.Counterexamples.RenewalShift.not_exists_isRightShiftStationaryOnHalfLine_delay hX hμ hν

/-- [kallenberg2021], Theorem 12.19 (i), with the right shifts: the renewal process
`ξ = δ_0 + δ_1 + δ_2 + ⋯` with unit spacings has a spacing law of mean `1`, and no delay makes it
stationary. So a finite mean does not give a stationary version. Seen from `t`, the process has one:
the delay is uniform on `[0, 1]`. -/
theorem exists_isRandomWalk_not_exists_isRightShiftStationaryOnHalfLine_delay :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalk X P ∧ HasLaw (X 1) (Measure.dirac 1) P ∧
        ∫⁻ x, ENNReal.ofReal x ∂(Measure.dirac (1 : ℝ)) = 1 ∧
        ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
            (∀ᵐ ω ∂P', 0 ≤ α ω) ∧
            IsRightShiftStationaryOnHalfLine
              (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P' := by
  exact Internal.Counterexamples.RenewalShift.exists_isRandomWalk_not_exists_isRightShiftStationaryOnHalfLine_delay

/-- [kallenberg2021], Theorem 12.19 (ii) and Corollary 12.20, with the right shifts: the occupation
measure of a random walk in `ℝ` whose step law has a mean in `(0, ∞)` is never stationary on
`[0, ∞)`, for any initial law `ν`. In particular it is not for the initial laws of 12.19 and 12.20.
Seen from `t`, it is stationary for these laws, by
`Kallenberg.isStationaryOnHalfLine_occupationMeasure`. -/
theorem not_isRightShiftStationaryOnHalfLine_occupationMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    ¬ IsRightShiftStationaryOnHalfLine (occupationMeasure X) P := by
  exact Internal.Counterexamples.RenewalShift.not_isRightShiftStationaryOnHalfLine_occupationMeasure hX hint hpos

/-- [kallenberg2021], Theorem 12.19 (ii) and Corollary 12.20, with the right shifts: the walk with
unit steps and a uniform start on `[0, 1]`. The uniform law is the delay law of 12.19 for the step
law `δ_1`, and also the initial law of 12.20, defined from the ladder height. The occupation measure
has intensity `λ` on `[0, ∞)`, but it is not stationary for the right shifts: it has a point in
`[0, 1)` almost surely, and none after a shift by `1`. -/
theorem exists_isRandomWalkFrom_uniform_not_isRightShiftStationaryOnHalfLine :
    (Measure.dirac (1 : ℝ)).equilibriumDelay = volume.restrict (Set.Icc 0 1) ∧
      (Measure.dirac (1 : ℝ)).ladderHeightLaw.equilibriumDelay = volume.restrict (Set.Icc 0 1) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
        IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧
          IsRandomWalkFrom X (Measure.dirac 1) (volume.restrict (Set.Icc 0 1)) P ∧
          (occupationIntensity X P).futureFrom 0 = lebesgueNNReal ∧
          ¬ IsRightShiftStationaryOnHalfLine (occupationMeasure X) P := by
  exact Internal.Counterexamples.RenewalShift.exists_isRandomWalkFrom_uniform_not_isRightShiftStationaryOnHalfLine

end RightShiftStationarity

/-! ### 12.21: the limits for the right shifts -/

section RightShiftLimits

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {μ ν : Measure ℝ}

/-- [kallenberg2021], Theorem 12.21 (ii), with the right shifts: for a non-arithmetic step law `μ`
with a finite mean `m ≠ 0`, and any initial law, the shifted intensity `θ_t E ξ` does not converge
vaguely to `(m⁻¹ ∨ 0) λ` on `[0, ∞)`. By reflection, its integrals of the continuous functions
`f ≥ 0` with compact support in `(0, ∞)` tend to those of `((-m)⁻¹ ∨ 0) λ`. Seen from `t`, the
intensity has the limit `(m⁻¹ ∨ 0) λ`, by `Kallenberg.tendstoVaguely_occupationIntensity`. For
`m = ±∞` both limits are `0`. -/
theorem not_tendstoVaguely_translate_occupationIntensity (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hne : ∫ x, x ∂μ ≠ 0) :
    ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  exact Internal.Counterexamples.RenewalShift.not_tendstoVaguely_translate_occupationIntensity hX hna hint hne

/-- [kallenberg2021], Theorem 12.21 (i), with the right shifts, for a mean `m ∈ (0, ∞)`: the shifted
occupation measure `θ_t ξ` does not converge in distribution to the occupation measure of the walk
`Y` of 12.20, which is stationary when seen from `t`. The walk tends to `∞`, so that `θ_t ξ` leaves
every bounded interval and tends to `0`. Here `μ` may be arithmetic. If it is not, the occupation
measure seen from `t` converges to that of `Y`, by
`Kallenberg.tendstoVaguelyInDistribution_occupationMeasure`. -/
theorem not_tendstoVaguelyInDistribution_translate_occupationMeasure (hX : IsRandomWalkFrom X μ ν P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → ℝ}
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P') :
    ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
      (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' := by
  exact Internal.Counterexamples.RenewalShift.not_tendstoVaguelyInDistribution_translate_occupationMeasure hX hint hpos hY

/-- [kallenberg2021], Theorem 12.21 (i), with the right shifts, for a mean `m ∈ (-∞, 0)`: let `μ` be
non-arithmetic. The shifted occupation measure `θ_t ξ` does not converge in distribution to `0`.
Around `-t`, the walk `X` looks like the walk `-X` of positive mean around `t`. Seen from `t`, the
limit is `0`, by `Kallenberg.tendstoVaguelyInDistribution_occupationMeasure_zero`. -/
theorem not_tendstoVaguelyInDistribution_translate_occupationMeasure_zero (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic) (hint : Integrable (fun x : ℝ ↦ x) μ) (hneg : ∫ x, x ∂μ < 0) :
    ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  exact Internal.Counterexamples.RenewalShift.not_tendstoVaguelyInDistribution_translate_occupationMeasure_zero hX hna hint hneg

/-- [kallenberg2021], Theorem 12.21 (i) and (ii), with the right shifts: the walk from `0` with
steps `1` and `√2`, of probability `1/2` each. The step law is non-arithmetic, with mean
`m = (1 + √2) / 2 > 0`. Let `Y` be the walk of 12.20 with the same step law. Then `θ_t ξ` does not
converge in distribution to the occupation measure of `Y`, and `θ_t E ξ` does not converge vaguely
to `m⁻¹ λ`. Both tend to `0`, since `X n ≥ 0` for all `n`. -/
theorem exists_mean_pos_not_tendstoVaguely_translate :
    ∃ μ : Measure ℝ, μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2 ∧
      μ.IsNonArithmetic ∧ Integrable (fun x : ℝ ↦ x) μ ∧ ∫ x, x ∂μ = (1 + √2) / 2 ∧
      ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω) (P' : Measure Ω')
        (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure P') (X : ℕ → Ω → ℝ) (Y : ℕ → Ω' → ℝ),
        (∀ n, Measurable (X n)) ∧ (∀ n, Measurable (Y n)) ∧ IsRandomWalkFrom X μ (Measure.dirac 0) P ∧
          IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P' ∧
          ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
            (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' ∧
          ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
            ((ENNReal.ofReal ((1 + √2) / 2))⁻¹ • lebesgueNNReal) := by
  exact Internal.Counterexamples.RenewalShift.exists_mean_pos_not_tendstoVaguely_translate

/-- [kallenberg2021], Theorem 12.21 (i) and (ii), with the right shifts: the walk from `0` with
steps `-1` and `-√2`, of probability `1/2` each. The step law is non-arithmetic, with mean
`-(1 + √2) / 2 < 0`, so that the limits seen from `t` are `0`. But neither `θ_t ξ` converges in
distribution to `0`, nor `θ_t E ξ` vaguely: for `t ≥ 0`, the walk has a point in `[-t, 2 - t]`, and
`θ_t ξ` has a point in `[0, 2]`. -/
theorem exists_mean_neg_not_tendstoVaguely_translate :
    ∃ μ : Measure ℝ, μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-√2) ∧
      μ.IsNonArithmetic ∧ Integrable (fun x : ℝ ↦ x) μ ∧ ∫ x, x ∂μ = -((1 + √2) / 2) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ),
        (∀ n, Measurable (X n)) ∧ IsRandomWalkFrom X μ (Measure.dirac 0) P ∧
          ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
            (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P ∧
          ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
            (0 : Measure ℝ≥0) := by
  exact Internal.Counterexamples.RenewalShift.exists_mean_neg_not_tendstoVaguely_translate

end RightShiftLimits

/-! ### 12.19 (iii): the process started at `0` -/

/-- [kallenberg2021], Theorem 12.19 (iii), read for the given renewal process `ξ`, started at `0`:
let the spacing law `μ` be exponential of rate `a > 0`, with mean `a⁻¹`. The delay law `ν` of (ii)
is equal to `μ`, but `ξ` is not a Poisson process on `[0, ∞)`, for any rate `c ≥ 0`, since it has a
point at `0`. The equivalence holds for the stationary version of `ξ`, by
`Kallenberg.delay_eq_spacing_tfae_isPoissonProcess`. -/
theorem exists_isRandomWalk_equilibriumDelay_eq_not_isPoissonProcess {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure a) = ENNReal.ofReal a⁻¹ ∧
      (expMeasure a).equilibriumDelay = expMeasure a ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
        IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalk X P ∧ HasLaw (X 1) (expMeasure a) P ∧
          ¬ ∃ c : ℝ≥0, IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0) (c • lebesgueNNReal) P := by
  exact Internal.Counterexamples.RenewalShift.exists_isRandomWalk_equilibriumDelay_eq_not_isPoissonProcess ha

end Kallenberg
