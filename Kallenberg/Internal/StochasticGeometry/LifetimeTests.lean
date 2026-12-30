/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
-- opened for the private lemmas `isAnnouncedBy_top_const_nat` and `isContinuousSemimartingaleBefore_top_iff`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity

/-! # Auxiliary results: Changing announcing sequences

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.StochasticCalculus
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ManifoldProcesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

set_option linter.unusedSectionVars false in
/-- Stopping a manifold semimartingale at an arbitrary stopping time gives a manifold
semimartingale. -/
theorem LifetimeTests.stop [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsManifoldSemimartingale I 𝓕 P (stoppedProcess X τ) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hX.continuous] with ω hω
    exact continuous_stoppedProcess hω τ
  · intro f
    obtain ⟨M, A, hdec⟩ := hX.isContinuousSemimartingale f
    exact ⟨stoppedProcess M τ, stoppedProcess A τ,
      IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec hτ⟩

set_option linter.unusedSectionVars false in
/-- The manifold semimartingale property before a random time does not depend on the announcing
sequence. -/
theorem LifetimeTests.changeStops [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ)
    {X : ℝ≥0 → Ω → S} :
    IsManifoldSemimartingaleBefore I 𝓕 P ζ X ↔
      ∀ n, IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (σ n)) := by
  constructor
  · rintro ⟨τ, hτ, hXτ⟩ n
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_all_iff.2 fun k ↦ (hXτ k).continuous, hσ.mono, hσ.tendsto,
        hτ.tendsto, hσ.lt] with ω hcont hσmono hσtendsto hτtendsto hσlt
      have hex : ∃ k, σ n ω ≤ τ k ω := by
        by_cases hpos : 0 < ζ ω
        · obtain ⟨k, hk⟩ := (hτtendsto.eventually (Ioi_mem_nhds (hσlt hpos n))).exists
          exact ⟨k, hk.le⟩
        · have hζ0 : ζ ω = 0 := le_antisymm (le_of_not_gt hpos) bot_le
          have hσn0 : σ n ω = 0 := le_antisymm (by
            have hle := hσmono.ge_of_tendsto hσtendsto n
            simpa [hζ0] using hle) bot_le
          exact ⟨0, by simp [hσn0]⟩
      obtain ⟨k, hk⟩ := hex
      have hpath := continuous_stoppedProcess (hcont k) (σ n)
      convert hpath using 1
      ext t
      rw [stoppedProcess_stoppedProcess]
      have htime : (σ n ⊓ τ k) ω = σ n ω := inf_eq_left.2 hk
      exact (stoppedProcess_congr_time htime t).symm
    · intro f
      have hbefore : IsContinuousSemimartingaleBefore 𝓕 P ζ (fun t ω ↦ f (X t ω)) := by
        exact ⟨τ, hτ, fun k ↦ (hXτ k).isContinuousSemimartingale f⟩
      exact (isContinuousSemimartingaleBefore_iff h𝓕 hσ (fun t ω ↦ f (X t ω))).1 hbefore n
  · intro h
    exact ⟨σ, hσ, h⟩

end ManifoldProcesses

section PathContinuity

variable {S Ω : Type*} [TopologicalSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → S} {ω : Ω}
  {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0}

private lemma continuousAt_stoppedProcess_of_lt
    (hcont : Continuous fun s ↦ stoppedProcess X τ s ω) (h : (t : WithTop ℝ≥0) < τ ω) :
    ContinuousAt (fun s ↦ X s ω) t := by
  cases hτ : τ ω with
  | top =>
      have hfun : (fun s ↦ stoppedProcess X τ s ω) = fun s ↦ X s ω := by
        funext s
        rw [stoppedProcess, hτ, untopA_min_top]
      rw [hfun] at hcont
      exact hcont.continuousAt
  | coe c =>
      have htc : t < c := by
        rw [hτ] at h
        exact WithTop.coe_lt_coe.mp h
      have heq : (fun s ↦ stoppedProcess X τ s ω) =ᶠ[𝓝 t] fun s ↦ X s ω := by
        filter_upwards [Iio_mem_nhds htc] with s hs
        have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := by
          rw [hτ]
          exact WithTop.coe_le_coe.mpr hs.le
        exact stoppedProcess_eq_of_le hsτ
      exact hcont.continuousAt.congr heq

private lemma continuous_of_stoppedProcess_tendsto_top {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess X (σ n) t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  filter_upwards [hσ, ae_all_iff.2 hcont] with ω hσω hcontω
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := (hσω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  exact continuousAt_stoppedProcess_of_lt (hcontω n) hn

end PathContinuity

section ChecksSemimartingale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

set_option linter.unusedSectionVars false in
/-- Check of `IsManifoldSemimartingaleBefore`: for `ζ = ∞` it is `IsManifoldSemimartingale`. -/
theorem isManifoldSemimartingaleBefore_top_iff [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → S} :
    IsManifoldSemimartingaleBefore I 𝓕 P (fun _ ↦ ⊤) X ↔ IsManifoldSemimartingale I 𝓕 P X := by
  constructor
  · rintro ⟨σ, hσ, hXσ⟩
    refine ⟨?_, ?_⟩
    · exact continuous_of_stoppedProcess_tendsto_top hσ.tendsto
        fun n ↦ (hXσ n).continuous
    · intro f
      apply (isContinuousSemimartingaleBefore_top_iff h𝓕 (fun t ω ↦ f (X t ω))).1
      exact (isContinuousSemimartingaleBefore_iff h𝓕 hσ (fun t ω ↦ f (X t ω))).2
        fun n ↦ (hXσ n).isContinuousSemimartingale f
  · intro hX
    refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat, fun n ↦ ?_⟩
    exact LifetimeTests.stop h𝓕 hX (isStoppingTime_const 𝓕 (n : ℝ≥0))

end ChecksSemimartingale

end Kallenberg.Internal.StochasticGeometry
