/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
-- opened for the private lemmas `isAnnouncedBy_top_const_nat` and `isLocalizingSequence_of_isAnnouncedBy_top`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity

/-! # Auxiliary results: Infinite lifetime Brownian and isotropic tests

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If two continuous semimartingales have, after stopping at every time of a localizing sequence, a
common version of their quadratic variations, then they have one without stopping. -/
theorem GlobalIsotropy.commonBracket (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hY : IsContinuousSemimartingale 𝓕 P Y) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, ∃ C, IsSemimartingaleCovariation 𝓕 P (stoppedProcess X (τ n)) (stoppedProcess X (τ n)) C ∧
      IsSemimartingaleCovariation 𝓕 P (stoppedProcess Y (τ n)) (stoppedProcess Y (τ n)) C) :
    ∃ C, IsSemimartingaleCovariation 𝓕 P X X C ∧ IsSemimartingaleCovariation 𝓕 P Y Y C := by
  obtain ⟨A, hA⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hX hX).1
  obtain ⟨B, hB⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hY hY).1
  have hBA : Indistinguishable P B A := by
    refine CompactStops.glue hτ fun n ↦ ?_
    obtain ⟨C, hCX, hCY⟩ := h n
    have hXn : IsContinuousSemimartingale 𝓕 P (stoppedProcess X (τ n)) := by
      obtain ⟨M, V, -, -, hd, -⟩ := hCX
      exact ⟨M, V, hd⟩
    have hYn : IsContinuousSemimartingale 𝓕 P (stoppedProcess Y (τ n)) := by
      obtain ⟨M, V, -, -, hd, -⟩ := hCY
      exact ⟨M, V, hd⟩
    exact ((exists_isSemimartingaleCovariation_and_unique h𝓕 hYn hYn).2 _ _
      (IsSemimartingaleCovariation.stoppedProcess h𝓕 hB (hτ.isStoppingTime n)) hCY).trans
      ((exists_isSemimartingaleCovariation_and_unique h𝓕 hXn hXn).2 _ _ hCX
        (IsSemimartingaleCovariation.stoppedProcess h𝓕 hA (hτ.isStoppingTime n)))
  exact ⟨A, hA, isSemimartingaleCovariation_congr h𝓕 hB (Indistinguishable.refl P Y) (Indistinguishable.refl P Y) hBA⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- An adapted process `V` is a version of `b[X]` if, for every time `τ n` of a localizing sequence,
`V^{τ n}` is a version of `b[X^{τ n}]`. -/
theorem GlobalIsotropy.localBracket (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (b : SmoothBilinearForm I S) {V : ℝ≥0 → Ω → ℝ} (hV : Adapted 𝓕 V) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, IsManifoldCovariation I 𝓕 P (stoppedProcess X (τ n)) b (stoppedProcess V (τ n))) : IsManifoldCovariation I 𝓕 P X b V := by
  obtain ⟨W, hW⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX b).1
  refine ((exists_isManifoldCovariation_and_unique h𝓕 hX b).2 W V hW).2 ⟨hV, CompactStops.glue hτ fun n ↦ ?_⟩
  exact (((exists_isManifoldCovariation_and_unique h𝓕 (h n).isManifoldSemimartingale b).2 _ _
    (BeforeCriterion.stopBracket h𝓕 hW (hτ.isStoppingTime n))).1 (h n)).2

/-- An isotropic martingale, stopped at any stopping time, is an isotropic martingale. -/
theorem GlobalIsotropy.stopIsotropic (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsIsotropicMartingale ρ D 𝓕 P M) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsIsotropicMartingale ρ D 𝓕 P (stoppedProcess M τ) := by
  refine ⟨BeforeCriterion.stopMart h𝓕 hM.isConnectionMartingale hτ, fun f g hfg ↦ ?_⟩
  obtain ⟨C, hf, hg⟩ := hM.exists_covariation f g hfg
  exact ⟨stoppedProcess C τ, IsSemimartingaleCovariation.stoppedProcess h𝓕 hf hτ, IsSemimartingaleCovariation.stoppedProcess h𝓕 hg hτ⟩

/-- Check of `IsIsotropicMartingaleBefore`: for `ζ = ∞` it is `IsIsotropicMartingale`. -/
theorem isIsotropicMartingaleBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) {M : ℝ≥0 → Ω → S} :
    IsIsotropicMartingaleBefore ρ D 𝓕 P (fun _ ↦ ⊤) M ↔ IsIsotropicMartingale ρ D 𝓕 P M := by
  constructor
  · rintro ⟨σ, hσ, hMσ⟩
    have hM : IsConnectionMartingale D 𝓕 P M :=
      (isConnectionMartingaleBefore_top_iff h𝓕).1 ⟨σ, hσ, fun n ↦ (hMσ n).isConnectionMartingale⟩
    refine ⟨hM, fun f g hfg ↦ ?_⟩
    exact GlobalIsotropy.commonBracket h𝓕 (hM.isManifoldSemimartingale.isContinuousSemimartingale f)
      (hM.isManifoldSemimartingale.isContinuousSemimartingale g) (isLocalizingSequence_of_isAnnouncedBy_top hσ)
      fun n ↦ (hMσ n).exists_covariation f g hfg
  · intro hM
    exact ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat,
      fun n ↦ GlobalIsotropy.stopIsotropic h𝓕 hM (isStoppingTime_const 𝓕 (n : ℝ≥0))⟩

/-- Check of `IsManifoldBrownianMotionBefore`: for `ζ = ∞` it is `IsManifoldBrownianMotion`. -/
theorem isManifoldBrownianMotionBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) {B : ℝ≥0 → Ω → S} :
    IsManifoldBrownianMotionBefore ρ D 𝓕 P (fun _ ↦ ⊤) B ↔ IsManifoldBrownianMotion ρ D 𝓕 P B := by
  constructor
  · rintro ⟨σ, hσ, hBσ⟩
    have hB : IsIsotropicMartingale ρ D 𝓕 P B :=
      (isIsotropicMartingaleBefore_top_iff h𝓕 ρ D).1 ⟨σ, hσ, fun n ↦ (hBσ n).1⟩
    exact ⟨hB, GlobalIsotropy.localBracket h𝓕 hB.isConnectionMartingale.isManifoldSemimartingale ρ.toSmoothBilinearForm
      (fun _ ↦ measurable_const) (isLocalizingSequence_of_isAnnouncedBy_top hσ) fun n ↦ (hBσ n).2⟩
  · intro hB
    exact ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat, fun n ↦
      ⟨GlobalIsotropy.stopIsotropic h𝓕 hB.isIsotropicMartingale (isStoppingTime_const 𝓕 (n : ℝ≥0)),
        BeforeCriterion.stopBracket h𝓕 hB.isManifoldCovariation (isStoppingTime_const 𝓕 (n : ℝ≥0))⟩⟩

end Kallenberg.Internal.StochasticGeometry
