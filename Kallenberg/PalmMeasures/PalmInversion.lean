/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmInversionUniqueness
public import Kallenberg.Internal.PalmMeasures.VoronoiPalmInversion
public import Kallenberg.Internal.PalmMeasures.FirstPointPalmInversion
public import Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
public import Kallenberg.Internal.PalmMeasures.SigmaFiniteCycleDuality
public import Kallenberg.Internal.PalmMeasures.ProbabilityTimeCycleDuality
public import Kallenberg.Internal.PalmMeasures.SmallSetHittingProbability
public import Kallenberg.Internal.PalmMeasures.PalmTotalVariationConvergence
public import Kallenberg.Internal.PalmMeasures.PalmMeanConvergence

/-! # Palm inversion and time-cycle duality

[kallenberg2021], 31.3 to 31.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Uniqueness and inversion, 31.3 -/

section Inversion

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T]

section Euclidean

variable {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- [kallenberg2021], Theorem 31.3, first assertion: for stationary pairs on `ℝ^d`, the joint Palm
measure at `0` determines the law of `(ξ, η)` on `{ξ ≠ 0}`. The two pairs can be defined on
different spaces. -/
theorem restrict_map_eq_of_palmMeasure_eq [SFinite P] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [SFinite P']
    {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T} (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) (hξ' : IsRandomMeasure ξ' P') (hη' : Measurable η')
    (hst' : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ' η' P') (h : palmMeasure ξ η P = palmMeasure ξ' η' P') :
    (P.map fun ω ↦ (ξ ω, η ω)).restrict {z | z.1 ≠ 0} = (P'.map fun ω ↦ (ξ' ω, η' ω)).restrict {z | z.1 ≠ 0} := by
  exact Kallenberg.Internal.PalmMeasures.restrict_map_eq_of_palmMeasure_eq hξ hη hst hξ' hη' hst' h

/-- [kallenberg2021], Theorem 31.3 (i): the inversion formula
`E{f(ζ); ξ ≠ 0} = E^ξ ∫ f(θ_x ζ) g(x) / ξ(g ∘ θ_x) dx`, for `ζ = (ξ, η)`, and for `g > 0` with
`ξ g < ∞` almost surely. A function of `η` alone is a special case. -/
theorem setLIntegral_ne_zero_eq_lintegral_palmMeasure [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hg : Measurable g) (hg0 : ∀ x, 0 < g x) (hgξ : ∀ᵐ ω ∂P, ∫⁻ x, g x ∂(ξ ω) < ∞) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ x, f (Measure.vaddPair x z) / (∫⁻ y, g (x + y) ∂z.1) * g x ∂volume ∂(palmMeasure ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.setLIntegral_ne_zero_eq_lintegral_palmMeasure hξ hη hst hf hg hg0 hgξ

/-- [kallenberg2021], Theorem 31.3 (ii): for a simple point process on `ℝ^d`,
`E{f(ζ); ξ ≠ 0} = E^ξ ∫_{V_0(ξ)} f(θ_{-x} ζ) dx`, where `V_0` is the Voronoi cell of `0`. -/
theorem setLIntegral_ne_zero_eq_lintegral_voronoiCell [SFinite P] (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume ∂(palmMeasure ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.setLIntegral_ne_zero_eq_lintegral_voronoiCell hξ hsimple hη hst hf

end Euclidean

variable [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]

/-- [kallenberg2021], Theorem 31.3 (iii): for a simple point process on `ℝ`,
`E{f(ζ); ξ ≠ 0} = E^ξ ∫_0^{t_1(ξ)} f(θ_{-r} ζ) dr`. Here `P` must be finite: for a σ-finite `P` a
stationary process can have a last point. -/
theorem setLIntegral_ne_zero_eq_lintegral_orderedPoint [IsFiniteMeasure P] {ξ : Ω → Measure ℝ} {η : Ω → T} (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η) (hst : IsVAddStationaryPair ℝ ξ η P) {f : Measure ℝ × T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}, f (Measure.vaddPair (-r) z) ∂volume
        ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.setLIntegral_ne_zero_eq_lintegral_orderedPoint hξ hsimple hη hst hf

/-! ### Time-cycle duality, 31.4 -/

/-- [kallenberg2021], Theorem 31.4, for probability measures: formulas (i) and (ii) are inverse
bijections between the time-stationary laws with `ξ ≠ 0` almost surely, of mass `1`, and the
cycle-stationary pseudo-laws with `ξ {0} = 1` almost everywhere and `E t_1(ξ) = 1`. The pseudo-laws
can have infinite mass. -/
theorem bijOn_timeToCycle_and_invOn_cycleToTime :
    let A : Set (Measure (Measure ℝ × T)) := {Q | IsProbabilityMeasure Q ∧ IsTimeStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 ≠ 0}
    let B : Set (Measure (Measure ℝ × T)) :=
      {Q | IsCycleStationaryLaw Q ∧ (∀ᵐ z ∂Q, z.1 {0} = 1) ∧ ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q = 1}
    Set.BijOn timeToCycle A B ∧ Set.InvOn cycleToTime timeToCycle A B := by
  exact Kallenberg.Internal.PalmMeasures.bijOn_timeToCycle_and_invOn_cycleToTime

/-- [kallenberg2021], Theorem 31.4, for σ-finite measures: formulas (i) and (ii) are inverse
bijections between the σ-finite time-stationary pseudo-laws with infinitely many points on both
sides of `0`, and the σ-finite cycle-stationary pseudo-laws with `ξ {0} = 1` almost everywhere. The
mass on the time side is `E t_1(ξ)` on the cycle side. -/
theorem bijOn_timeToCycle_and_invOn_cycleToTime_sigmaFinite :
    let A : Set (Measure (Measure ℝ × T)) :=
      {Q | SigmaFinite Q ∧ IsTimeStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞}
    let B : Set (Measure (Measure ℝ × T)) := {Q | SigmaFinite Q ∧ IsCycleStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 {0} = 1}
    Set.BijOn timeToCycle A B ∧ Set.InvOn cycleToTime timeToCycle A B ∧
      ∀ Q ∈ B, cycleToTime Q Set.univ = ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q := by
  exact Kallenberg.Internal.PalmMeasures.bijOn_timeToCycle_and_invOn_cycleToTime_sigmaFinite

/-- [kallenberg2021], Theorem 31.4: the condition `E t_1(ξ) = 1` does not hold for all the
time-stationary pseudo-laws with `ξ ≠ 0`, but only for those of mass `1`. If `T` has a point that is
fixed by the shifts, twice the law of a stationary lattice is a counterexample. -/
theorem exists_isTimeStationaryLaw_lintegral_orderedPoint_timeToCycle_eq_two {t₀ : T} (ht₀ : ∀ r : ℝ, r +ᵥ t₀ = t₀) :
    ∃ Q : Measure (Measure ℝ × T), IsFiniteMeasure Q ∧ IsTimeStationaryLaw Q ∧ (∀ᵐ z ∂Q, z.1 ≠ 0) ∧
      ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂(timeToCycle Q) = 2 := by
  exact Kallenberg.Internal.PalmMeasures.exists_isTimeStationaryLaw_lintegral_orderedPoint_timeToCycle_eq_two ht₀

end Inversion

/-! ### Approximations at the origin, 31.5 -/

section Origin

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] {d : ℕ}
  [AddAction (EuclideanSpace ℝ (Fin d)) T] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 31.5 (i): for a stationary simple point process `ξ ≠ 0` on `ℝ^d`, and
measurable sets `B n → {0}` of positive volume, the probabilities `P{ξ B_n = 1}` and `P{ξ B_n > 0}`
are equivalent to `E ξ B_n`. Here `ξ` is not almost surely `0`. -/
theorem tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hst : IsTranslationStationary ξ P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0) (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) :
    Tendsto (fun n ↦ P {ω | ξ ω (B n) = 1} / P {ω | 0 < ξ ω (B n)}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P {ω | 0 < ξ ω (B n)} / P.bind ξ (B n)) atTop (𝓝 1) := by
  exact Kallenberg.Internal.PalmMeasures.tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div hξ hsimple hst h0 hB hBpos hBlim hfin

variable [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]

/-- [kallenberg2021], Theorem 31.5 (ii): given `ξ B_n = 1`, let `σ n` be the only point of `ξ` in
`B n`. The conditional law of `θ_{-σ n} (ξ, η)` converges in total variation to the Palm
distribution. The assertion of the book, for `η` alone, follows by projection. -/
theorem tendsto_etvDist_cond_apply_eq_one_palmDistribution (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0) (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) {σ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hσ : ∀ n, Measurable (σ n))
    (hσB : ∀ n, ∀ᵐ ω ∂P, ξ ω (B n) = 1 → (ξ ω).restrict (B n) = Measure.dirac (σ n ω)) :
    Tendsto (fun n ↦ etvDist (P[|{ω | ξ ω (B n) = 1}].map fun ω ↦ Measure.vaddPair (-(σ n ω)) (ξ ω, η ω)) (palmDistribution ξ η P))
      atTop (𝓝 0) := by
  exact Kallenberg.Internal.PalmMeasures.tendsto_etvDist_cond_apply_eq_one_palmDistribution hξ hsimple hη hst h0 hB hBpos hBlim hfin hσ hσB

/-- [kallenberg2021], Theorem 31.5 (iii): the conditional means of `f(ξ, η)`, given `ξ B_n > 0`,
converge to the mean for the Palm distribution, if `f` is bounded, measurable, and continuous along
the shifts. A function of `η` alone is a special case. The second variable of `f` is in `T`. -/
theorem tendsto_integral_cond_apply_pos_palmDistribution (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0) (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hfcont : ∀ z : Measure (EuclideanSpace ℝ (Fin d)) × T, z.1.IsBoundedlyFinite →
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ f (Measure.vaddPair x z)) (𝓝 0) (𝓝 (f z))) :
    Tendsto (fun n ↦ ∫ ω, f (ξ ω, η ω) ∂P[|{ω | 0 < ξ ω (B n)}]) atTop (𝓝 (∫ z, f z ∂(palmDistribution ξ η P))) := by
  exact Kallenberg.Internal.PalmMeasures.tendsto_integral_cond_apply_pos_palmDistribution hξ hsimple hη hst h0 hB hBpos hBlim hfin hf hfC hfcont

end Origin

end Kallenberg

