/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonLaws
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.StableProcessIntegrals
public import Kallenberg.Internal.LevyProcesses.FutureDependentTimeChange

/-! # Coupling compound Poisson processes and changing time

[kallenberg2021], 16.15, 16.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.15: coupling of compound Poisson processes -/

section Coupling

/-- Check of `IsCompoundPoissonProcess`: if `X = Y ∘ N` is a compound Poisson process with jump law
`q` and rate `c`, in the sense of Chapter 13 of [kallenberg2021], then `X - X_0` is a compound
Poisson process with characteristic measure `c q`. -/
theorem isCompoundPoissonProcess_of_isCompoundPoisson {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {N : ℝ≥0 → Ω → ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) : IsCompoundPoissonProcess (fun t ω ↦ X t ω - X 0 ω) (c • q) P := by
  exact Kallenberg.Internal.LevyProcesses.isCompoundPoissonProcess_of_isCompoundPoisson h

/-- [kallenberg2021], Lemma 16.15: let `X, X^1, X^2, …` be compound Poisson processes in `ℝᵈ` with
finite characteristic measures `ν, ν_1, ν_2, …`, on any probability spaces, such that `ν_n → ν`
weakly. Then, on an extension of the probability space of `X`, there are processes `W^n` with the
laws of the `X^n` such that almost surely `sup_{s ≤ t} |W^n_s - X_s| → 0` for all `t`. In particular
these suprema tend to `0` in probability, as in Theorem 16.14. The measures may be `0`, and may have
a mass at `0`. -/
theorem exists_tendsto_iSup_enorm_sub_of_isCompoundPoissonProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} {ν : FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {νn : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))} (hX : IsCompoundPoissonProcess X (ν : Measure _) P)
    (hXn : ∀ n, IsCompoundPoissonProcess (Xn n) (νn n : Measure _) (Pn n)) (hν : Tendsto νn atTop (𝓝 ν)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
        Function.Surjective π ∧ (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ᵐ ω ∂P', ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop (𝓝 0)) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.LevyProcesses.exists_tendsto_iSup_enorm_sub_of_isCompoundPoissonProcess hX hXn hν

end Coupling

/-! ### 16.19: time change of stable integrals -/

section StableIntegrals

/-- [kallenberg2021], Proposition 16.19 (Rosiński, Woyczyński): let `X` be a strictly `p`-stable
Lévy process for the filtration `𝓕`, with `p ∈ (0, 1)`, almost surely right-continuous with left
limits, and let `V ≥ 0` be a predictable process such that the measure `V^p dλ` is almost surely
finite on every `(0, t]`, with infinite total mass. Then almost surely `X` has locally finite
variation and `V` is integrable on every `(0, t]` for `|dX|`. With `A_t = ∫_0^t V^p dλ` and
`τ_s = inf {t ; A_t > s}`, the process `(V · X)_{τ_s}` has the law of `X`. The filtration need not
be right-continuous or complete. -/
theorem identDistrib_finiteVariationIntegral_inverseClock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX : IsLevyProcess X P) (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hstable : IsStrictlyStable X p P) {V : ℝ≥0 → Ω → ℝ} (hV0 : ∀ t ω, 0 ≤ V t ω) (hV : IsStronglyPredictable 𝓕 V)
    {A : Ω → Measure ℝ≥0} (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p))
    (hfin : ∀ᵐ ω ∂P, ∀ t, A ω (Set.Ioc 0 t) < ∞) (hunbdd : ∀ᵐ ω ∂P, A ω Set.univ = ∞) :
    (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ ∧
        ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s ω)) ∧
      IdentDistrib (fun ω s ↦ finiteVariationIntegral V X (Measure.inverseClock (A ω) s) ω) (fun ω s ↦ X s ω) P P := by
  exact Kallenberg.Internal.LevyProcesses.identDistrib_finiteVariationIntegral_inverseClock hp0 hp1 hX hX𝓕 hcadlag hstable hV0 hV hA hfin hunbdd

/-- [kallenberg2021], Proposition 16.19: it is not enough that `X` is a Lévy process, adapted to
`𝓕`; it must be a Lévy process for `𝓕`. If all the σ-fields of the filtration are equal, a
predictable process `V` can depend on the future of `X`, and the conclusion fails. -/
theorem exists_not_identDistrib_finiteVariationIntegral_inverseClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (X V : ℝ≥0 → Ω → ℝ) (p : ℝ)
      (A : Ω → Measure ℝ≥0), IsProbabilityMeasure P ∧ 0 < p ∧ p < 1 ∧ IsLevyProcess X P ∧ Adapted 𝓕 X ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ IsStrictlyStable X p P ∧ (∀ t ω, 0 ≤ V t ω) ∧ IsStronglyPredictable 𝓕 V ∧
          (∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p)) ∧
            (∀ᵐ ω ∂P, ∀ t, A ω (Set.Ioc 0 t) < ∞) ∧ (∀ᵐ ω ∂P, A ω Set.univ = ∞) ∧
              (∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s ω)) ∧
                ¬ IdentDistrib (fun ω s ↦ finiteVariationIntegral V X (Measure.inverseClock (A ω) s) ω) (fun ω s ↦ X s ω) P P := by
  exact Kallenberg.Internal.LevyProcesses.exists_not_identDistrib_finiteVariationIntegral_inverseClock

end StableIntegrals

end Kallenberg

