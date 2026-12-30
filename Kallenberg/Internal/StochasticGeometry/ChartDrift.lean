/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.OpenTests
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Local Itô decomposition

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace ChartDrift

/-- A Stieltjes integral at a stopped time depends only on the values of the integrand at the
positive times up to the stopping time. -/
private lemma integral_stopped_congr {Ω : Type*} {V W A : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → V r ω = W r ω) (t : ℝ≥0) :
    finiteVariationIntegral V A (min (t : WithTop ℝ≥0) (τ ω)).untopA ω =
      finiteVariationIntegral W A (min (t : WithTop ℝ≥0) (τ ω)).untopA ω := by
  refine pathIntegral_congr _ fun r h0 hr ↦ h r h0 ?_
  have hne : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  calc (r : WithTop ℝ≥0) ≤ ((min (t : WithTop ℝ≥0) (τ ω)).untopA : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hr
    _ = min (t : WithTop ℝ≥0) (τ ω) := coe_untopA_withTop hne
    _ ≤ τ ω := min_le_right _ _

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Local Itô decomposition: for a function `f` smooth on an open set `U` of `ℝ^d` and a continuous
semimartingale `Y` that stays in `U`, the process `f (Y)` is a continuous semimartingale whose part
of locally finite variation is `∑_i ∂_i f (Y) · A^i + (1/2) ∑_{i, j} ∂²_{ij} f (Y) · [Y^i, Y^j]`. -/
theorem drift (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {Y : ℝ≥0 → Ω → Fin d → ℝ} {M A : Fin d → ℝ≥0 → Ω → ℝ}
    (hd : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ Y t ω i) (M i) (A i))
    {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hc : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ Y t ω j) (C i j))
    {U : Set (Fin d → ℝ)} (ho : IsOpen U) (hu : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (Y t ω)) L (fun t ω ↦
      (∑ i, finiteVariationIntegral (fun s ω ↦ partialDeriv i f (Y s ω)) (A i) t ω) +
        1 / 2 * ∑ i, ∑ j,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (Y s ω)) (C i j) t ω) := by
  classical
  have hYad : Adapted 𝓕 Y := fun t ↦ by
    let _ : MeasurableSpace Ω := 𝓕 t
    exact measurable_pi_iff.2 fun i ↦ (hd i).adapted t
  have hYm : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P Y :=
    (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).2 fun i ↦ ⟨M i, A i, hd i⟩
  have hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := hYm.continuous
  have hfm : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ f U := hf.contMDiffOn
  have hcov : ∀ i j, IsCovariation 𝓕 P (M i) (M j) (C i j) := fun i j ↦
    (isSemimartingaleCovariation_iff h𝓕 (hd i) (hd j) _).1 (hc i j)
  obtain ⟨L, B, hdec⟩ := OpenTests.localTest h𝓕 hYm ho hu hfm
  obtain ⟨K, τ, -, hK, hτ, hcontain⟩ := CompactStops.exhaust hYad hYc ho hu
  refine ⟨L, IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec (Indistinguishable.refl P _)
    (Indistinguishable.refl P _) (CompactStops.glue hτ fun n ↦ ?_)⟩
  obtain ⟨g, hg⟩ := SmoothCutoff.extend 𝓘(ℝ, Fin d → ℝ) (hK n).1 ho (hK n).2 hfm
  have hg2 : ContDiff ℝ 2 (g : (Fin d → ℝ) → ℝ) := g.contMDiff.contDiff.of_le (by simp)
  have hgp : ∀ i, Continuous (partialDeriv i (g : (Fin d → ℝ) → ℝ)) := fun i ↦ by
    have h1 : ContDiff ℝ 1 (partialDeriv i (g : (Fin d → ℝ) → ℝ)) := contDiff_partialDeriv i hg2 (by norm_num)
    exact h1.continuous
  have hJ : ∀ i, ∃ J, IsSemimartingaleIntegral 𝓕 P (M i) (fun t ω ↦ partialDeriv i g (Y t ω)) J := fun i ↦ by
    refine (exists_isSemimartingaleIntegral_of_continuous h𝓕
      ⟨_, _, isContinuousSemimartingaleDecomposition_self (hd i).isContinuousLocalMartingale⟩
      fun t ↦ (hgp i).measurable.comp (hYad t)).2 ?_
    filter_upwards [hYc] with ω hω using (hgp i).comp hω
  choose J hJ using hJ
  have hdecg := isContinuousSemimartingaleDecomposition_comp h𝓕 hd hg2 hJ hcov
  have hstop := IsContinuousSemimartingaleDecomposition.sub_initial
    (IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec (hτ.isStoppingTime n))
  have hstopg := IsContinuousSemimartingaleDecomposition.sub_initial
    (IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdecg (hτ.isStoppingTime n))
  -- the centered stopped outputs of `f` and of its extension `g` agree
  have hout : Indistinguishable P
      (fun t ω ↦ stoppedProcess (fun t ω ↦ g (Y t ω)) (τ n) t ω - stoppedProcess (fun t ω ↦ g (Y t ω)) (τ n) 0 ω)
      (fun t ω ↦ stoppedProcess (fun t ω ↦ f (Y t ω)) (τ n) t ω -
        stoppedProcess (fun t ω ↦ f (Y t ω)) (τ n) 0 ω) := by
    filter_upwards [hcontain] with ω hω t
    by_cases h0 : τ n ω = 0
    · have hle : τ n ω ≤ (t : WithTop ℝ≥0) := by
        rw [h0]
        exact bot_le
      have hst : ∀ q : (Fin d → ℝ) → ℝ, stoppedProcess (fun t ω ↦ q (Y t ω)) (τ n) t ω = q (Y 0 ω) := fun q ↦ by
        rw [stoppedProcess_eq_of_ge hle, h0]
        simp
      simp only [hst, stoppedProcess_zero_time, sub_self]
    · have hval : ∀ s, g (stoppedProcess Y (τ n) s ω) = f (stoppedProcess Y (τ n) s ω) := fun s ↦
        hg.self_of_nhdsSet _ (hω n h0 s)
      exact congrArg₂ (· - ·) (hval t) (hval 0)
  have huniq := (isContinuousSemimartingaleDecomposition_unique h𝓕 hstop
    (IsContinuousSemimartingaleDecomposition.congr h𝓕 hstopg hout (Indistinguishable.refl P _)
      (Indistinguishable.refl P _))).2
  -- the drifts of `f` and of `g` agree up to the stopping time
  filter_upwards [huniq, hcontain] with ω hω hmem t
  rw [hω t]
  have hYK : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ n ω → Y r ω ∈ K n := fun r hr hrτ ↦ by
    have h0 : τ n ω ≠ 0 := fun h ↦ by
      rw [h] at hrτ
      exact absurd (WithTop.coe_le_coe.1 hrτ) (not_le.2 hr)
    simpa only [stoppedProcess_eq_of_le (u := Y) hrτ] using hmem n h0 r
  have hgf : (g : (Fin d → ℝ) → ℝ) =ᶠ[𝓝ˢ (K n)] f := hg
  have h1 : ∀ i, ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ n ω →
      partialDeriv i g (Y r ω) = partialDeriv i f (Y r ω) := fun i r hr hrτ ↦
    partialDeriv_eq_of_eventuallyEq i (hgf.filter_mono (nhds_le_nhdsSet (hYK r hr hrτ)))
  have h2 : ∀ i j, ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ n ω →
      partialDeriv i (partialDeriv j g) (Y r ω) = partialDeriv i (partialDeriv j f) (Y r ω) := fun i j r hr hrτ ↦
    partialDeriv_partialDeriv_eq_of_eventuallyEq i j hgf (hYK r hr hrτ)
  have hI1 := fun i ↦ integral_stopped_congr (V := fun s ω ↦ partialDeriv i g (Y s ω))
    (W := fun s ω ↦ partialDeriv i f (Y s ω)) (A := A i) (h1 i) t
  have hI2 := fun i j ↦ integral_stopped_congr (V := fun s ω ↦ partialDeriv i (partialDeriv j g) (Y s ω))
    (W := fun s ω ↦ partialDeriv i (partialDeriv j f) (Y s ω)) (A := C i j) (h2 i j) t
  simp only [stoppedProcess, hI1, hI2]

end ChartDrift

end Kallenberg.Internal.StochasticGeometry
