/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ClockRecovery
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators

/-! # Auxiliary results: Euclidean clock checks

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

namespace Kallenberg.Internal.StochasticGeometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsRateProcess` in the flat case: in `ℝ^d`, with `d ≥ 1`, it is the rate process of
Chapter 19. -/
theorem isRateProcess_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C T : ℝ≥0 → Ω → ℝ}
    (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsRateProcess (euclideanMetric (EuclideanSpace ℝ (Fin d))) 𝓕 P M T ↔
      Indistinguishable P T C := by
  let ρ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    euclideanMetric (EuclideanSpace ℝ (Fin d))
  have hdc : IsManifoldCovariation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓕 P M ρ.inner
      (fun t ω ↦ (d : ℝ) * C t ω) :=
    FlatIsotropy.isManifoldCovariation_euclideanMetric h𝓕 hM
  have hd' : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd.ne'
  constructor
  · rintro ⟨V, hV, hTV⟩
    have hVW : Indistinguishable P V (fun t ω ↦ (d : ℝ) * C t ω) := by
      have huniq := ((exists_isManifoldCovariation_and_unique h𝓕 hdc.isManifoldSemimartingale
        ρ.toSmoothBilinearForm).2 V (fun t ω ↦ (d : ℝ) * C t ω) hV).1 hdc
      exact huniq.2.symm
    filter_upwards [hTV, hVW] with ω hTω hVω t
    have h := hTω t
    rw [finrank_euclideanSpace_fin] at h
    rw [h, hVω t, mul_div_cancel_left₀ _ hd']
  · intro hTC
    refine ⟨fun t ω ↦ (d : ℝ) * C t ω, hdc, ?_⟩
    filter_upwards [hTC] with ω hω t
    rw [hω t, finrank_euclideanSpace_fin, mul_div_cancel_left₀ _ hd']

/-- Check of `IsTraceClock` in the flat case: in `ℝ^d`, with `d ≥ 1`, the only clock of an isotropic
martingale is its rate process of Chapter 19. -/
theorem isTraceClock_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C T : ℝ≥0 → Ω → ℝ}
    (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsTraceClock (euclideanMetric (EuclideanSpace ℝ (Fin d))) 𝓕 P M T ↔
      Indistinguishable P T C := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hIso : IsIsotropicMartingale (euclideanMetric (EuclideanSpace ℝ (Fin d)))
      (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P M :=
    (isIsotropicMartingale_euclideanMetric_iff h𝓕).2 ⟨C, hM⟩
  exact (IsIsotropicMartingale_isTraceClock_iff_isRateProcess h𝓕 hfin hIso T).trans
    (isRateProcess_euclideanMetric_iff h𝓕 hd hM)

end Kallenberg.Internal.StochasticGeometry
