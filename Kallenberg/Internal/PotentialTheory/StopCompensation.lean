/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
-- `import all` for the private `isAnnouncedBy_top_const_nat`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
import Kallenberg.Internal.Semimartingales.Predictability
import Kallenberg.Internal.Martingale.OptionalSampling
import Kallenberg.Internal.Compensator.JumpDecomposition
-- `import all` for the private `node_isIncreasingProcess_stoppedProcess`
import all Kallenberg.Internal.Compensator.JumpDecomposition
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Probability.Process.Stopping

/-! # Auxiliary results: Deterministic stopping without finiteness

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.PotentialTheory

/-! ### Stopping at deterministic times -/

/-- Stopping a martingale at a deterministic time gives a martingale. -/
private lemma martingale_stoppedProcess_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X 𝓕 P) (n : ℝ≥0) :
    Martingale (stoppedProcess X (fun _ : Ω ↦ (n : WithTop ℝ≥0))) 𝓕 P := by
  constructor
  · intro t
    by_cases h : t ≤ n
    · have hEq : stoppedProcess X (fun _ : Ω ↦ (n : WithTop ℝ≥0)) t = X t := by
        funext ω
        exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr h)
      rw [hEq]
      exact hX.stronglyAdapted t
    · have hEq : stoppedProcess X (fun _ : Ω ↦ (n : WithTop ℝ≥0)) t = X n := by
        funext ω
        have h' : (fun _ : Ω ↦ (n : WithTop ℝ≥0)) ω ≤ (t : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr (le_of_not_ge h)
        rw [stoppedProcess_eq_of_ge (u := X) (τ := fun _ : Ω ↦ (n : WithTop ℝ≥0)) (i := t) h']
        congr 1
      rw [hEq]
      exact (hX.stronglyAdapted n).mono (𝓕.mono (le_of_not_ge h))
  · intro s t hst
    have hval : ∀ r : ℝ≥0, stoppedProcess X (fun _ : Ω ↦ (n : WithTop ℝ≥0)) r
        = fun ω ↦ X (min r n) ω := by
      intro r
      funext ω
      simp only [stoppedProcess, untopA_min_coe]
    rw [hval s, hval t]
    by_cases hsn : s ≤ n
    · have hmin_s : min s n = s := min_eq_left hsn
      have hmin_t : s ≤ min t n := le_min hst hsn
      rw [hmin_s]
      exact hX.condExp_ae_eq hmin_t
    · have hns : n < s := lt_of_not_ge hsn
      have hmin_s : min s n = n := min_eq_right hns.le
      have hmin_t : min t n = n := min_eq_right (hns.le.trans hst)
      rw [hmin_s, hmin_t]
      by_cases hsig : SigmaFinite (P.trim (𝓕.le s))
      · have hsm : StronglyMeasurable[𝓕 s] (X n) :=
          (hX.stronglyAdapted n).mono (𝓕.mono hns.le)
        have hint : Integrable (X n) P := hX.integrable n
        rw [condExp_of_stronglyMeasurable (𝓕.le s) hsm hint]
      · have hnotn : ¬ SigmaFinite (P.trim (𝓕.le n)) := fun hinst ↦
          hsig (sigmaFiniteTrim_mono (𝓕.le s) (𝓕.mono hns.le) (μ := P))
        have hdiag : P[X n | 𝓕 n] =ᵐ[P] X n := hX.condExp_ae_eq le_rfl
        have hzero : P[X n | 𝓕 n] = 0 := condExp_of_not_sigmaFinite (𝓕.le n) hnotn
        have hXn_zero : X n =ᵐ[P] 0 := by
          filter_upwards [hdiag] with ω hω
          rw [← hω, hzero]
        have h1 : P[X n | 𝓕 s] =ᵐ[P] P[0 | 𝓕 s] := condExp_congr_ae hXn_zero
        rw [condExp_zero] at h1
        exact h1.trans hXn_zero.symm

/-- Stopping a local martingale at a deterministic time gives a local martingale. -/
private lemma isLocalMartingale_stoppedProcess_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (n : ℝ≥0) :
    IsLocalMartingale 𝓕 P (stoppedProcess M (fun _ : Ω ↦ (n : WithTop ℝ≥0))) := by
  refine ⟨Kallenberg.Internal.Martingale.stronglyAdapted_stoppedProcess_of_countable_range
    hM.stronglyAdapted (isStoppingTime_const 𝓕 n) Set.finite_range_const.countable, ?_⟩
  obtain ⟨τ, hτ, hMart⟩ := hM.exists_localizing
  refine ⟨τ, hτ, fun k ↦ ?_⟩
  have heq : (fun t ω ↦
        stoppedProcess (stoppedProcess M (fun _ : Ω ↦ (n : WithTop ℝ≥0))) (τ k) t ω -
          stoppedProcess M (fun _ : Ω ↦ (n : WithTop ℝ≥0)) 0 ω)
      = stoppedProcess (fun t ω ↦ stoppedProcess M (τ k) t ω - M 0 ω)
          (fun _ : Ω ↦ (n : WithTop ℝ≥0)) := by
    funext t ω
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    rw [stoppedProcess_zero_time]
    rfl
  rw [heq]
  exact martingale_stoppedProcess_const (hMart k) n

/-- The terminal value of a stopped increasing process decreases when the stopping time decreases.
-/
private lemma terminalValue_stoppedProcess_le {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ ω, Monotone fun t ↦ A t ω) {ρ ρ' : Ω → WithTop ℝ≥0} (hρ : ∀ ω, ρ ω ≤ ρ' ω) (ω : Ω) :
    terminalValue (stoppedProcess A ρ) ω ≤ terminalValue (stoppedProcess A ρ') ω := by
  unfold terminalValue
  refine iSup_le fun t ↦ ?_
  have hle : min (t : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ' ω) :=
    min_le_min_left _ (hρ ω)
  have hne : min (t : WithTop ℝ≥0) (ρ' ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hmin : (min (t : WithTop ℝ≥0) (ρ ω)).untopA ≤ (min (t : WithTop ℝ≥0) (ρ' ω)).untopA :=
    WithTop.untopA_mono hne hle
  exact (ENNReal.ofReal_le_ofReal (hA ω hmin)).trans
    (le_iSup (fun s : ℝ≥0 ↦ ENNReal.ofReal (stoppedProcess A ρ' s ω)) t)

/-- Integrability of the terminal value of a stopped increasing process is preserved when the
stopping time decreases. -/
private lemma hasIntegrableLimit_stoppedProcess_le {Ω : Type*} {m : MeasurableSpace Ω}
    {A : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hA : ∀ ω, Monotone fun t ↦ A t ω) {ρ ρ' : Ω → WithTop ℝ≥0} (hρ : ∀ ω, ρ ω ≤ ρ' ω)
    (h : HasIntegrableLimit P (stoppedProcess A ρ')) :
    HasIntegrableLimit P (stoppedProcess A ρ) := by
  unfold HasIntegrableLimit at *
  exact lt_of_le_of_lt (lintegral_mono fun ω ↦ terminalValue_stoppedProcess_le hA hρ ω) h

/-- Stopping a locally integrable increasing process at a deterministic time preserves local
integrability. -/
private lemma hasLocallyIntegrableLimit_stoppedProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableLimit 𝓕 P A) (hA_mono : ∀ ω, Monotone fun t ↦ A t ω)
    (τ : Ω → WithTop ℝ≥0) :
    HasLocallyIntegrableLimit 𝓕 P (stoppedProcess A τ) := by
  obtain ⟨ρ, hρ, hρA⟩ := hA
  exact ⟨ρ, hρ, fun k ↦ by
    rw [stoppedProcess_stoppedProcess]
    exact hasIntegrableLimit_stoppedProcess_le hA_mono (fun ω ↦ inf_le_left) (hρA k)⟩

/-! ### The target -/

/-- Check of `IsCompensatorBefore`: a compensator on `[0, ∞)` is one for the lifetime `ζ = ∞`. -/
theorem isCompensatorBefore_top_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {Y A : ℝ≥0 → Ω → ℝ}
    (h : IsCompensator 𝓕 P Y A) :
    IsCompensatorBefore 𝓕 P (fun _ ↦ ⊤) Y A := by
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
  have hσ : IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) σ := isAnnouncedBy_top_const_nat
  refine ⟨Y, A, σ, hσ, fun n ↦ ?_, ?_⟩
  · change IsCompensator 𝓕 P (stoppedProcess Y (fun _ : Ω ↦ (n : WithTop ℝ≥0)))
      (stoppedProcess A (fun _ : Ω ↦ (n : WithTop ℝ≥0)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Kallenberg.Internal.Compensator.node_isIncreasingProcess_stoppedProcess h.isIncreasingProcess
        (isStoppingTime_const 𝓕 n)
    · exact hasLocallyIntegrableLimit_stoppedProcess h.hasLocallyIntegrableLimit
        h.isIncreasingProcess.mono (fun _ : Ω ↦ (n : WithTop ℝ≥0))
    · exact Kallenberg.Internal.Semimartingales.isStronglyPredictable_stoppedProcess h.isPredictable (isStoppingTime_const 𝓕 n)
    · have hEq : (fun t ω ↦ stoppedProcess Y (fun _ : Ω ↦ (n : WithTop ℝ≥0)) t ω -
            stoppedProcess A (fun _ : Ω ↦ (n : WithTop ℝ≥0)) t ω)
          = stoppedProcess (fun t ω ↦ Y t ω - A t ω) (fun _ : Ω ↦ (n : WithTop ℝ≥0)) := by
        funext t ω
        rfl
      rw [hEq]
      exact isLocalMartingale_stoppedProcess_const h.isLocalMartingale n
    · filter_upwards [h.isRightContinuous] with ω hω
      exact isRightContinuous_stoppedProcess hω (fun _ : Ω ↦ (n : WithTop ℝ≥0))
  · exact Eventually.of_forall fun ω t _ ↦ ⟨rfl, rfl⟩

end Kallenberg.Internal.PotentialTheory
