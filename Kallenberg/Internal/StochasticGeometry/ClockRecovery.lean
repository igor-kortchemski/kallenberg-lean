/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.IsotropicClock
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
import Kallenberg.Internal.StochasticGeometry.TraceBasis
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.StochasticCalculus.PathsAndSteps
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: Normalization and indistinguishable versions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

omit [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- In positive dimension, a trace clock is a rate process: its covariation with the metric is the
dimension times the clock. -/
private lemma isTraceClock_imp_isRateProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (hE : 0 < Module.finrank ℝ E) {ρ : SmoothRiemannianMetric I S}
    {M : ℝ≥0 → Ω → S} {T : ℝ≥0 → Ω → ℝ} (hT : IsTraceClock ρ 𝓕 P M T) : IsRateProcess ρ 𝓕 P M T := by
  have hnc : ((Module.finrank ℝ E : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hE.ne'
  refine ⟨finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (ρ.toSmoothBilinearForm (M s ω))) T, ?_, ?_⟩
  · exact hT.isManifoldCovariation ρ.toSmoothBilinearForm
  · filter_upwards [hT.zero, hT.monotone, hT.isRightContinuous] with ω hω0 hωmono hωrc
    intro t
    change T t ω = pathIntegral (fun s ↦ metricTrace ρ (M s ω) (ρ.toSmoothBilinearForm (M s ω)))
      (fun s ↦ T s ω) t / ((Module.finrank ℝ E : ℕ) : ℝ)
    have hbv : LocallyBoundedVariationOn (fun s ↦ T s ω) Set.univ :=
      (hωmono.monotoneOn Set.univ).locallyBoundedVariationOn
    have h1 : pathIntegral (fun _ ↦ (1 : ℝ)) (fun s ↦ T s ω) t = T t ω - T 0 ω :=
      (pathIntegral_spec hbv hωrc).2.1 t
    have hconst : (fun s ↦ metricTrace ρ (M s ω) (ρ.toSmoothBilinearForm (M s ω)))
        = fun _ ↦ ((Module.finrank ℝ E : ℕ) : ℝ) := by
      funext s
      exact metricTrace_inner ρ (M s ω)
    have h2 : pathIntegral (fun _ ↦ ((Module.finrank ℝ E : ℕ) : ℝ)) (fun s ↦ T s ω) t
        = ((Module.finrank ℝ E : ℕ) : ℝ) * (T t ω - T 0 ω) := by
      rw [show (fun _ ↦ ((Module.finrank ℝ E : ℕ) : ℝ))
          = fun s ↦ ((Module.finrank ℝ E : ℕ) : ℝ) * (1 : ℝ) from by
        funext s
        ring]
      rw [pathIntegral_const_mul, h1]
    rw [hconst, h2, hω0, sub_zero, mul_div_cancel_left₀ (T t ω) hnc]

/-- [kallenberg2021], Theorem 35.22 (iii), first formula: in positive dimension `n` the process `T`
of condition (ii) is `n⁻¹ ρ[M]`. So it is unique up to indistinguishability, and almost surely
continuous. In dimension `0` every increasing process satisfies (ii), and the formula has no
meaning. -/
theorem IsIsotropicMartingale_isTraceClock_iff_isRateProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hE : 0 < Module.finrank ℝ E) {ρ : SmoothRiemannianMetric I S}
    {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) (T : ℝ≥0 → Ω → ℝ) :
    IsTraceClock ρ 𝓕 P M T ↔ IsRateProcess ρ 𝓕 P M T := by
  constructor
  · intro hT
    exact isTraceClock_imp_isRateProcess hE hT
  · intro hR
    have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
    obtain ⟨S₀, hS₀⟩ :=
      (Kallenberg.Internal.StochasticGeometry.isIsotropicMartingale_iff_exists_isTraceClock h𝓕 ρ hM.isConnectionMartingale).1 hM
    obtain ⟨Vs, hVs, hSVs⟩ := isTraceClock_imp_isRateProcess hE hS₀
    obtain ⟨V, hV, hTV⟩ := hR
    have hVV : Indistinguishable P V Vs :=
      (((Kallenberg.Internal.StochasticGeometry.exists_isManifoldCovariation_and_unique h𝓕 hX ρ.toSmoothBilinearForm).2 Vs V hVs).1 hV).2
    have hVdiv : Indistinguishable P (fun t ω ↦ V t ω / Module.finrank ℝ E)
        (fun t ω ↦ Vs t ω / Module.finrank ℝ E) := by
      filter_upwards [hVV] with ω hω
      intro t
      rw [hω t]
    have hTS : Indistinguishable P T S₀ := hTV.trans (hVdiv.trans hSVs.symm)
    refine { adapted := ?_, zero := ?_, monotone := ?_, isRightContinuous := ?_, isManifoldCovariation := ?_ }
    · exact (stronglyAdapted_of_indistinguishable h𝓕 hS₀.adapted.stronglyAdapted hTS.symm).adapted
    · filter_upwards [hTS, hS₀.zero] with ω hω hω0
      rw [hω 0, hω0]
    · filter_upwards [hTS, hS₀.monotone] with ω hω hmono
      intro s t hst
      change T s ω ≤ T t ω
      rw [hω s, hω t]
      exact hmono hst
    · filter_upwards [hTS, hS₀.isRightContinuous] with ω hω hrc
      rw [show (fun t ↦ T t ω) = fun t ↦ S₀ t ω from funext hω]
      exact hrc
    · intro b
      have hSb : IsManifoldCovariation I 𝓕 P M b (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) S₀) :=
        hS₀.isManifoldCovariation b
      have hInt : Indistinguishable P (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T)
          (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) S₀) := by
        filter_upwards [hTS] with ω hω
        intro t
        simp only [finiteVariationIntegral]
        congr 1
        funext s
        rw [hω s]
      have hAd : Adapted 𝓕 (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T) :=
        (stronglyAdapted_of_indistinguishable h𝓕 hSb.adapted.stronglyAdapted hInt.symm).adapted
      exact ((Kallenberg.Internal.StochasticGeometry.exists_isManifoldCovariation_and_unique h𝓕 hX b).2
        (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) S₀)
        (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T) hSb).2 ⟨hAd, hInt⟩

end Kallenberg.Internal.StochasticGeometry
