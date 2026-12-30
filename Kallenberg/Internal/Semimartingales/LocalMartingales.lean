/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Martingales and local martingales

Limits, stopping and modification of martingales, local martingales and local `L²`-martingales. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An adapted process which is, at every time, the limit in `L¹` of martingales is a martingale. -/
theorem martingale_of_tendsto_lintegral {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ} (hf : ∀ k, Martingale (f k) 𝓕 P)
    (hg : StronglyAdapted 𝓕 g) (h : ∀ t, Tendsto (fun k ↦ ∫⁻ ω, ‖f k t ω - g t ω‖ₑ ∂P) atTop (𝓝 0)) :
    Martingale g 𝓕 P := by
  have hgm (t : ℝ≥0) : AEStronglyMeasurable (g t) P := ((hg t).mono (𝓕.le t)).aestronglyMeasurable
  have hgi (t : ℝ≥0) : Integrable (g t) P := by
    obtain ⟨k, hk⟩ := ((h t).eventually (gt_mem_nhds zero_lt_one)).exists
    have h1 : Integrable (fun ω ↦ f k t ω - g t ω) P :=
      ⟨((hf k).integrable t).aestronglyMeasurable.sub (hgm t), hk.trans ENNReal.one_lt_top⟩
    refine (((hf k).integrable t).sub h1).congr (.of_forall fun ω ↦ ?_)
    simp
  refine ⟨hg, fun s t hst ↦ ?_⟩
  have hcm : AEStronglyMeasurable (P[g t | 𝓕 s]) P := integrable_condExp.aestronglyMeasurable
  have h1 (k : ℕ) : ∫⁻ ω, ‖P[g t | 𝓕 s] ω - g s ω‖ₑ ∂P ≤
      ∫⁻ ω, ‖f k s ω - g s ω‖ₑ ∂P + ∫⁻ ω, ‖f k t ω - g t ω‖ₑ ∂P := by
    have e : ∀ᵐ ω ∂P, P[g t | 𝓕 s] ω - g s ω = (f k s ω - g s ω) - P[f k t - g t | 𝓕 s] ω := by
      filter_upwards [condExp_sub ((hf k).integrable t) (hgi t) (𝓕 s), (hf k).condExp_ae_eq hst] with ω h2 h3
      rw [h2, Pi.sub_apply, h3]
      ring
    calc ∫⁻ ω, ‖P[g t | 𝓕 s] ω - g s ω‖ₑ ∂P
        ≤ ∫⁻ ω, (‖f k s ω - g s ω‖ₑ + ‖P[f k t - g t | 𝓕 s] ω‖ₑ) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [e] with ω h2
          rw [h2]
          exact enorm_sub_le
      _ = ∫⁻ ω, ‖f k s ω - g s ω‖ₑ ∂P + ∫⁻ ω, ‖P[f k t - g t | 𝓕 s] ω‖ₑ ∂P :=
          lintegral_add_left' (((hf k).integrable s).aestronglyMeasurable.sub (hgm s)).enorm _
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          have h2 := eLpNorm_condExp_le_eLpNorm (m := 𝓕 s) (μ := P) (f k t - g t) (p := 1) le_rfl
          rw [eLpNorm_one_eq_lintegral_enorm integrable_condExp.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_enorm (((hf k).integrable t).aestronglyMeasurable.sub (hgm t))] at h2
          exact h2
  have h2 : ∫⁻ ω, ‖P[g t | 𝓕 s] ω - g s ω‖ₑ ∂P = 0 := by
    have h3 := (h s).add (h t)
    rw [add_zero] at h3
    exact le_antisymm (ge_of_tendsto' h3 h1) zero_le
  filter_upwards [(lintegral_eq_zero_iff' (hcm.sub (hgm s)).enorm).1 h2] with ω h3
  simpa [sub_eq_zero] using h3

/-- A right-continuous martingale stopped at an optional time is a martingale if the stopped process
is adapted. The filtration need not be complete. -/
theorem martingale_stoppedProcess_of_isRightContinuous {R : Measure Ω} [IsProbabilityMeasure R] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 R) (hrc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hMτ : StronglyAdapted 𝓕 (stoppedProcess M τ)) :
    Martingale (stoppedProcess M τ) 𝓕 R := by
  have hint (t : ℝ≥0) : Integrable (stoppedProcess M τ t) R :=
    (integrable_and_stoppedProcess_ae_eq_condExp hM hrc hτ t).1
  refine ⟨hMτ, fun s t hst ↦ ?_⟩
  have hs : IsStoppingTime 𝓕 (fun _ : Ω ↦ (s : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 s
  have hσ : IsStoppingTime 𝓕 fun ω ↦ max (τ ω) (s : WithTop ℝ≥0) := hτ.max hs
  have hσm : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  have hsσ : 𝓕 s ≤ hσ.ambientSpace := by
    obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 s
    rw [← hh]
    exact Kallenberg.Internal.Martingale.ambientSpace_mono h hσ fun ω ↦ le_max_right _ _
  obtain ⟨hi, he⟩ := integrable_and_stoppedProcess_ae_eq_condExp hM hrc hσ t
  let D : Ω → ℝ := M t - stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t
  have hD : Integrable D R := (hM.integrable t).sub hi
  have h0 : R[D | hσ.ambientSpace] =ᵐ[R] 0 := by
    have h1 : R[stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t | hσ.ambientSpace] =ᵐ[R]
        R[M t | hσ.ambientSpace] :=
      (condExp_congr_ae he).trans (condExp_condExp_of_le le_rfl hσm)
    filter_upwards [condExp_sub (hM.integrable t) hi hσ.ambientSpace, h1] with ω h2 h3
    rw [h2, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  have h2 : R[D | 𝓕 s] =ᵐ[R] 0 := by
    refine (condExp_condExp_of_le (f := D) hsσ hσm).symm.trans ((condExp_congr_ae h0).trans ?_)
    rw [condExp_zero]
  have h3 : (fun ω ↦ M t ω - stoppedProcess M τ t ω) =
      (fun ω ↦ M s ω - stoppedProcess M τ s ω) + D := by
    funext ω
    have hst' : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 hst
    simp only [Pi.add_apply, D, Pi.sub_apply]
    rcases le_total (τ ω) (s : WithTop ℝ≥0) with h | h
    · have h4 : stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t ω = M s ω := by
        rw [stoppedProcess_congr_time (σ := fun ω ↦ max (τ ω) (s : WithTop ℝ≥0))
          (τ := fun _ ↦ (s : WithTop ℝ≥0)) (max_eq_right h)]
        simp only [stoppedProcess, untopA_min_coe, min_eq_right hst]
      rw [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge (h.trans hst'), h4]
      ring
    · have h4 : stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t ω = stoppedProcess M τ t ω :=
        stoppedProcess_congr_time (σ := fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) (max_eq_left h) t
      rw [stoppedProcess_eq_of_le h, h4]
      ring
  have h3_fn : (M t - stoppedProcess M τ t : Ω → ℝ) = (M s - stoppedProcess M τ s) + D := by
    funext ω
    have h := congrFun h3 ω
    simpa [Pi.add_apply, Pi.sub_apply] using h
  have hsub : R[M t - stoppedProcess M τ t | 𝓕 s] =ᵐ[R] (M s - stoppedProcess M τ s) := by
    have h_rhs : R[M s - stoppedProcess M τ s | 𝓕 s] =ᵐ[R] (M s - stoppedProcess M τ s) :=
      (condExp_of_stronglyMeasurable (𝓕.le s) ((hM.stronglyAdapted s).sub (hMτ s))
        ((hM.integrable s).sub (hint s))).eventuallyEq
    have h4 := condExp_add (f := M s - stoppedProcess M τ s) (g := D)
      ((hM.integrable s).sub (hint s)) hD (𝓕 s)
    have h5 : R[M t - stoppedProcess M τ t | 𝓕 s] =ᵐ[R]
        R[M s - stoppedProcess M τ s | 𝓕 s] + R[D | 𝓕 s] := by
      rw [h3_fn]
      exact h4
    filter_upwards [h5, h_rhs, h2] with ω h1 h2 h3
    simp only [Pi.add_apply, h1, h2, h3, Pi.zero_apply, add_zero]
  have hMt : R[M t | 𝓕 s] =ᵐ[R] M s := hM.condExp_ae_eq hst
  have hsub3 := condExp_sub (μ := R) (m := 𝓕 s) (hM.integrable t) (hint t)
  filter_upwards [hsub, hMt, hsub3] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1 h3
  rw [h2] at h3
  rw [h1] at h3
  linarith

/-- The process constant in time, with an `𝓕 0`-strongly measurable value, is a local martingale. -/
theorem isLocalMartingale_const_of_stronglyMeasurable {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    IsLocalMartingale 𝓕 P fun _ : ℝ≥0 ↦ ξ := by
  refine ⟨fun t ↦ hξ.mono (𝓕.mono zero_le), fun _ _ ↦ ⊤,
    isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  simp only [stoppedProcess, sub_self]
  exact martingale_zero ℝ 𝓕 P

/-- The running supremum is at most the supremum over all times. -/
theorem runningSup_le_totalSup (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup M t ω ≤ totalSup M ω := by
  simp only [runningSup, totalSup]
  exact iSup_le fun s => iSup_le fun _ => le_iSup (fun u => ‖M u ω‖ₑ) s

end Kallenberg.Internal.Semimartingales
