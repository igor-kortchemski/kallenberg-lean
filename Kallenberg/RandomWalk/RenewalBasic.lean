/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.Internal.Renewal.RiemannIntegrability
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.Internal.Renewal.LadderHeights

/-! # Renewal measures and walks with an initial law

[kallenberg2021], 12.19 to 12.24.

Checks and first properties of the definitions of renewal theory. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- Check of `Measure.futureFrom`: the measure of `B ⊆ [0, ∞)` is `ξ (B + t)`. It is also the image
of `ξ` under `x ↦ x - t`, restricted to `[0, ∞)`. -/
theorem futureFrom_apply (ξ : Measure ℝ) (t : ℝ) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    ξ.futureFrom t B = ξ ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) ∧
      ξ.futureFrom t = (ξ.map fun x ↦ x - t).comap ((↑) : ℝ≥0 → ℝ) := by
  exact Kallenberg.Internal.Renewal.futureFrom_apply ξ t hB

/-- Check of `Measure.futureFrom`: a point at `x ≥ t` is seen from `t` at `x - t`, and a point at
`x < t` is not seen. -/
theorem futureFrom_dirac (x t : ℝ) :
    (t ≤ x → (Measure.dirac x).futureFrom t = Measure.dirac (x - t).toNNReal) ∧
      (x < t → (Measure.dirac x).futureFrom t = 0) := by
  exact Kallenberg.Internal.Renewal.futureFrom_dirac x t

/-- Check of `Measure.futureFrom`: Lebesgue measure on `ℝ` gives Lebesgue measure on `[0, ∞)`, from
every time `t`. -/
theorem futureFrom_volume (t : ℝ) : (volume : Measure ℝ).futureFrom t = lebesgueNNReal := by
  exact Kallenberg.Internal.Renewal.futureFrom_volume t

/-- Check of `IsStationaryOnHalfLine`: Lebesgue measure, as a constant random measure, is
stationary, and the Dirac mass at `1` is not. -/
theorem isStationaryOnHalfLine_volume_and_not_dirac {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsStationaryOnHalfLine (fun _ : Ω ↦ (volume : Measure ℝ)) P ∧
      ¬ IsStationaryOnHalfLine (fun _ : Ω ↦ Measure.dirac (1 : ℝ)) P := by
  exact Kallenberg.Internal.Renewal.isStationaryOnHalfLine_volume_and_not_dirac P

/-- Check of `Measure.IsNonArithmetic`: a law is non-arithmetic iff it is not carried by a set
`a ℤ`. The case `a = 0` is the Dirac mass at `0`. -/
theorem isNonArithmetic_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.IsNonArithmetic ↔ ∀ a : ℝ, μ (AddSubgroup.zmultiples a : Set ℝ) ≠ 1 := by
  exact Kallenberg.Internal.Renewal.isNonArithmetic_iff μ

/-- Check of `Measure.IsNonArithmetic`: the uniform law on `{1, √2}` is non-arithmetic, although it
is carried by a shifted proper closed subgroup. -/
theorem isNonArithmetic_one_sqrt_two :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2).IsNonArithmetic ∧
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2)
        {x | x - 1 ∈ AddSubgroup.zmultiples (√2 - 1)} = 1 := by
  exact Kallenberg.Internal.Renewal.isNonArithmetic_one_sqrt_two

/-- Check of `Measure.extMean`: it is the usual mean of an integrable law. It is `∞` iff only the
positive part has an infinite mean, and it is `-∞` as soon as the negative part has an infinite
mean. -/
theorem extMean_spec (μ : Measure ℝ) :
    (Integrable (fun x : ℝ ↦ x) μ → μ.extMean = ((∫ x, x ∂μ : ℝ) : EReal)) ∧
      (μ.extMean = ⊤ ↔ ∫⁻ x, ENNReal.ofReal x ∂μ = ∞ ∧ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞) ∧
      (μ.extMean = ⊥ ↔ ∫⁻ x, ENNReal.ofReal (-x) ∂μ = ∞) := by
  exact Kallenberg.Internal.Renewal.extMean_spec μ

/-- Check of `Measure.TendstoVaguely`: on `ℝᵈ`, for locally finite measures, it is the vague
convergence of Chapter 6. -/
theorem tendstoVaguelyEuclidean_iff_tendstoVaguely {d : ℕ} (μ : ℕ → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    TendstoVaguelyEuclidean μ ν ↔ Measure.TendstoVaguely
      (fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) atTop (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
  exact Kallenberg.Internal.Renewal.tendstoVaguelyEuclidean_iff_tendstoVaguely μ ν

/-- Check of `TendstoVaguelyInDistribution`: for deterministic, locally finite measures it is vague
convergence. -/
theorem tendstoVaguelyInDistribution_const_iff {ι Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    (μ : ι → Measure ℝ≥0) [∀ i, IsLocallyFiniteMeasure (μ i)] (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] :
    TendstoVaguelyInDistribution (fun i (_ : Ω) ↦ μ i) l (fun _ : Ω' ↦ ν) P P' ↔
      Measure.TendstoVaguely μ l ν := by
  exact Kallenberg.Internal.Renewal.tendstoVaguelyInDistribution_const_iff μ ν

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Check of `IsRandomWalkFrom`: `X` is a walk based on `μ` and `ν` iff `X 0` has law `ν` and almost
surely `X n = X 0 + ξ 0 + ⋯ + ξ (n - 1)` for all `n`, for some i.i.d. sequence `ξ` of law `μ`
independent of `X 0`. -/
theorem isRandomWalkFrom_iff_exists_iid_sum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {μ ν : Measure E} :
    IsRandomWalkFrom X μ ν P ↔ HasLaw (X 0) ν P ∧ ∃ ξ : ℕ → Ω → E, iIndepFun ξ P ∧ (∀ n, HasLaw (ξ n) μ P) ∧
      IndepFun (X 0) (fun ω n ↦ ξ n ω) P ∧ ∀ᵐ ω ∂P, ∀ n, X n ω = X 0 ω + ∑ k ∈ Finset.range n, ξ k ω := by
  exact Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum

/-- Check of `IsRandomWalkFrom`: the random walks of the start of the chapter are those with initial
law `δ₀`. -/
theorem isRandomWalk_iff_isRandomWalkFrom_dirac {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} :
    IsRandomWalk X P ↔ IsRandomWalkFrom X (P.map (X 1)) (Measure.dirac 0) P := by
  exact Kallenberg.Internal.Renewal.isRandomWalk_iff_isRandomWalkFrom_dirac

/-- Check of `IsRandomWalkFrom`: for measurable variables, `X` is a walk based on `μ` and `ν` iff it
is a Markov chain, in the sense of Chapter 11, with initial law `ν` and transition kernel
`x ↦ law of x + y`, for `y` of law `μ`. -/
theorem isRandomWalkFrom_iff_hasTransitionKernels {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hXm : ∀ n, Measurable (X n)) {μ ν : Measure E} {κ : Kernel E E}
    (hκ : ∀ x, κ x = μ.map fun y ↦ y + x) :
    IsRandomWalkFrom X μ ν P ↔
      HasLaw (X 0) ν P ∧ HasTransitionKernels X (Filtration.induced X hXm) (fun k n ↦ κ ^ (n - k)) P := by
  exact Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_hasTransitionKernels hXm hκ

/-- Check of `IsRandomWalkFrom`: there is a walk for all laws `μ` and `ν`. -/
theorem exists_isRandomWalkFrom (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → E),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalkFrom X μ ν P := by
  exact Kallenberg.Internal.Renewal.exists_isRandomWalkFrom μ ν

/-- [kallenberg2021], before Theorem 12.19: the intensity of the occupation measure of a walk based
on `μ` and `ν` is `E ξ = ν ∗ ∑_n μ^{*n}`. -/
theorem occupationIntensity_eq_conv_renewalMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P) :
    occupationIntensity X P = ν.conv μ.renewalMeasure := by
  exact Kallenberg.Internal.Renewal.occupationIntensity_eq_conv_renewalMeasure hX

/-- [kallenberg2021], before Theorem 12.19: a walk with any initial law is transient iff `X - X 0`
is, and then the intensity of its occupation measure is locally finite. -/
theorem isTransientWalk_iff_sub_and_isBoundedlyFinite {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P) :
    (IsTransientWalk X P ↔ IsTransientWalk (fun n ω ↦ X n ω - X 0 ω) P) ∧
      (IsTransientWalk X P → (occupationIntensity X P).IsBoundedlyFinite) := by
  exact Kallenberg.Internal.Renewal.isTransientWalk_iff_sub_and_isBoundedlyFinite hX

/-- Check of `Measure.renewalMeasure`: for a law `μ ≠ δ₀` on `[0, ∞)`, the renewal measure is
carried by `[0, ∞)` and finite on bounded sets. -/
theorem renewalMeasure_isBoundedlyFinite {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hne : μ ≠ Measure.dirac 0) : μ.renewalMeasure (Set.Iio 0) = 0 ∧ μ.renewalMeasure.IsBoundedlyFinite := by
  exact Kallenberg.Internal.Renewal.renewalMeasure_isBoundedlyFinite hμ hne

/-- Check of `Measure.equilibriumDelay`: for a law `μ` on `[0, ∞)` with mean `m ∈ (0, ∞)`, it is a
law on `[0, ∞)`, and it is the only measure `ν` on `[0, ∞)` with `ν [0, t] = m⁻¹ ∫_0^t μ (s, ∞) ds`
for all `t ≥ 0`. -/
theorem equilibriumDelay_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) :
    IsProbabilityMeasure μ.equilibriumDelay ∧ μ.equilibriumDelay (Set.Iio 0) = 0 ∧
      ∀ ν : Measure ℝ, ν (Set.Iio 0) = 0 →
        ((∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
          (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s)) ↔ ν = μ.equilibriumDelay) := by
  exact Kallenberg.Internal.Renewal.equilibriumDelay_spec hμ hpos hfin

/-- Check of `Measure.ladderHeightLaw`: it is the law of the first strict ascending ladder height of
any walk with step law `μ`, on the event where the ladder time is finite. -/
theorem ladderHeightLaw_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) :
    μ.ladderHeightLaw = (P.restrict {ω | strictAscTime (fun n ω ↦ X n ω - X 0 ω) 1 ω < ⊤}).map
      (stoppedValue (fun n ω ↦ X n ω - X 0 ω) (strictAscTime (fun n ω ↦ X n ω - X 0 ω) 1)) := by
  exact Kallenberg.Internal.Renewal.ladderHeightLaw_eq hX

/-- Check of `Measure.ladderHeightLaw`: for a walk started at `0` with step law `μ`, it is the law
of the heights in the joint law `χ⁺` of the first strict ascending ladder time and height, see
12.16. -/
theorem ladderHeightLaw_eq_map_snd_strictAscLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ} (hX : IsRandomWalk X P) (hlaw : HasLaw (X 1) μ P) :
    μ.ladderHeightLaw = (strictAscLaw X P).map Prod.snd := by
  exact Kallenberg.Internal.Renewal.ladderHeightLaw_eq_map_snd_strictAscLaw hX hlaw

/-- Check of `Measure.ladderHeightLaw`: for a step law `μ` with mean in `(0, ∞)`, the first strict
ascending ladder height is almost surely finite and positive, with a finite mean. Its equilibrium
delay law is then a law on `[0, ∞)`. -/
theorem ladderHeightLaw_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ x) μ)
    (hpos : 0 < ∫ x, x ∂μ) :
    IsProbabilityMeasure μ.ladderHeightLaw ∧ μ.ladderHeightLaw (Set.Iic 0) = 0 ∧
      0 < ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw ∧ ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw < ∞ ∧
      IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay ∧
      μ.ladderHeightLaw.equilibriumDelay (Set.Iio 0) = 0 := by
  exact Kallenberg.Internal.Renewal.ladderHeightLaw_spec hint hpos

/-- Check of `Measure.ladderHeightLaw`: for a law `μ` on `[0, ∞)`, the delay laws of 12.19 and 12.20
agree. The ladder heights skip the steps equal to `0`, and this does not change the delay law. -/
theorem equilibriumDelay_ladderHeightLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    μ.ladderHeightLaw.equilibriumDelay = μ.equilibriumDelay := by
  exact Kallenberg.Internal.Renewal.equilibriumDelay_ladderHeightLaw hμ

/-- Check of `overshoot`: if `x` reaches `[t, ∞)`, then `overshoot x t` is `x n - t ≥ 0` for the
first `n` with `x n ≥ t`. -/
theorem overshoot_spec {x : ℕ → ℝ} {t : ℝ} (h : ∃ n, t ≤ x n) :
    ∃ n, t ≤ x n ∧ (∀ k < n, x k < t) ∧ overshoot x t = x n - t ∧ 0 ≤ overshoot x t := by
  exact Kallenberg.Internal.Renewal.overshoot_spec h

/-- Check of `IsLocallyBoundedFun`: it means that the function is bounded on every compact set. -/
theorem isLocallyBoundedFun_iff (f : ℝ≥0 → ℝ) :
    IsLocallyBoundedFun f ↔ ∀ K, IsCompact K → ∃ C, ∀ s ∈ K, |f s| ≤ C := by
  exact Kallenberg.Internal.Renewal.isLocallyBoundedFun_iff f

/-- Check of `halfLineConv`: the convolution with the Dirac mass at `r ≥ 0` is the translate of `F`
by `r`, extended by `0` before `r`. At `t = r` the value is `F 0`. -/
theorem halfLineConv_dirac (F : ℝ≥0 → ℝ) (r t : ℝ≥0) :
    halfLineConv F (Measure.dirac (r : ℝ)) t = if r ≤ t then F (t - r) else 0 := by
  exact Kallenberg.Internal.Renewal.halfLineConv_dirac F r t

/-- Check of `regularStep`: it is the sum of formula (13). -/
theorem regularStep_eq_tsum {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ) (t : ℝ≥0) :
    regularStep h a t = ∑' j : ℕ, a j * (Set.Ico (j : ℝ≥0) (j + 1)).indicator (fun _ ↦ (1 : ℝ)) (t / h) := by
  exact Kallenberg.Internal.Renewal.regularStep_eq_tsum hh a t

/-- Check of `IsDirectlyRiemannIntegrable`: a directly Riemann integrable function is bounded. -/
theorem _root_.MeasureTheory.IsDirectlyRiemannIntegrable.exists_bound {f : ℝ≥0 → ℝ} (hf : IsDirectlyRiemannIntegrable f) :
    ∃ C, ∀ t, |f t| ≤ C := by
  exact Kallenberg.Internal.Renewal.IsDirectlyRiemannIntegrable_exists_bound hf

/-- Check of `IsDirectlyRiemannIntegrable`: a continuous function with compact support is directly
Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_hasCompactSupport {f : ℝ≥0 → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    IsDirectlyRiemannIntegrable f := by
  exact Kallenberg.Internal.Renewal.isDirectlyRiemannIntegrable_of_hasCompactSupport hf hs

/-- Check of `IsDirectlyRiemannIntegrable`: a nonincreasing, integrable function `f ≥ 0` is directly
Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_antitone {f : ℝ≥0 → ℝ} (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t)
    (hint : Integrable f lebesgueNNReal) : IsDirectlyRiemannIntegrable f := by
  exact Kallenberg.Internal.Renewal.isDirectlyRiemannIntegrable_of_antitone hf h0 hint

end Checks

end Kallenberg

