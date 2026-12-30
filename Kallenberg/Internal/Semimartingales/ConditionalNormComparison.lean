/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure

/-! # The comparison of `sup |M|` and `[M]^(1/2)` after a time, on an event of the past

If `E sup |M|` and `E [M]_∞^(1/2)` are comparable for all local martingales `M`, then the same holds
for the increments of `M` after a time `t₀`, integrated over an event of `𝓕 t₀`: this is the first
inequality for the local martingale `1_B (M - M^{t₀})`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- The total supremum of a constant multiple of a process supported on a set is the indicator of
the total supremum. -/
private lemma totalSup_const_mul_indicator {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (B : Set Ω) (ω : Ω) :
    totalSup (fun s ω => B.indicator (fun _ => (1 : ℝ)) ω * M s ω) ω =
      B.indicator (fun _ => totalSup M ω) ω := by
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω]
    unfold totalSup
    simp [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω]
    unfold totalSup
    have : (fun s => ‖B.indicator (fun _ => (1 : ℝ)) ω * M s ω‖ₑ) = fun _ => 0 := by
      funext s
      rw [Set.indicator_of_notMem hω, zero_mul, enorm_zero]
    rw [this, iSup_const]

/-- The Stieltjes integral of the indicator of `(t₀, ∞)` against a right-continuous path of
locally finite variation is the increment of the path over `(t₀, s]`, times the coefficient. -/
private lemma pathIntegral_indicator_Ioi {C : ℝ≥0 → ℝ} (hC : LocallyBoundedVariationOn C Set.univ)
    (hrc : IsRightContinuous C) (t₀ : ℝ≥0) (c : ℝ) (s : ℝ≥0) :
    pathIntegral (fun u => ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator
        (fun _ => c)) u) C s = c * (C s - C (min s t₀)) := by
  have hV : (fun u : ℝ≥0 =>
        ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator (fun _ => c)) u) =
      fun u => c * ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0) ∧
        (u : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ))) u := by
    funext u
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, le_top, and_true]
    split_ifs <;> ring
  rw [hV, pathIntegral_const_mul, pathIntegral_indicator_Ioc hC hrc le_top s]
  simp only [untopA_min_top, untopA_min_coe]

/-- For a nondecreasing nonnegative path, the supremum of `(x_s - x_{min s t₀})` is
`sup x - x_{t₀}`. -/
private lemma iSup_ofReal_sub_min {x : ℝ≥0 → ℝ} (hmono : Monotone x) (h0 : x 0 = 0) (t₀ : ℝ≥0) :
    (⨆ s, ENNReal.ofReal (x s - x (min s t₀))) =
      (⨆ s, ENNReal.ofReal (x s)) - ENNReal.ofReal (x t₀) := by
  have hnonneg : ∀ s, 0 ≤ x s := fun s => by rw [← h0]; exact hmono zero_le
  have hsub : ∀ s, ENNReal.ofReal (x s - x (min s t₀)) =
      ENNReal.ofReal (x s) - ENNReal.ofReal (x (min s t₀)) := by
    intro s
    rw [ENNReal.ofReal_sub _ (hnonneg _)]
  have hsup_t : (⨆ s : {s : ℝ≥0 // t₀ ≤ s}, ENNReal.ofReal (x s.1)) =
      ⨆ s, ENNReal.ofReal (x s) := by
    apply le_antisymm
    · exact iSup_le fun s => le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (x s)) s.1
    · refine iSup_le fun s => ?_
      by_cases hs : t₀ ≤ s
      · exact le_iSup (fun s : {s : ℝ≥0 // t₀ ≤ s} => ENNReal.ofReal (x s.1)) ⟨s, hs⟩
      · have hle : s ≤ t₀ := le_of_not_ge hs
        exact (ENNReal.ofReal_le_ofReal (hmono hle)).trans
          (le_iSup (fun s : {s : ℝ≥0 // t₀ ≤ s} => ENNReal.ofReal (x s.1)) ⟨t₀, le_rfl⟩)
  calc (⨆ s, ENNReal.ofReal (x s - x (min s t₀)))
      = ⨆ s, (ENNReal.ofReal (x s) - ENNReal.ofReal (x (min s t₀))) := iSup_congr hsub
    _ = ⨆ s : {s : ℝ≥0 // t₀ ≤ s}, (ENNReal.ofReal (x s.1) - ENNReal.ofReal (x t₀)) := by
        apply le_antisymm
        · refine iSup_le fun s => ?_
          by_cases hs : t₀ ≤ s
          · have hmin : min s t₀ = t₀ := min_eq_right hs
            rw [hmin]
            exact le_iSup (fun s : {s : ℝ≥0 // t₀ ≤ s} =>
              ENNReal.ofReal (x s.1) - ENNReal.ofReal (x t₀)) ⟨s, hs⟩
          · have hle : s ≤ t₀ := le_of_not_ge hs
            have hmin : min s t₀ = s := min_eq_left hle
            rw [hmin, tsub_self]
            exact bot_le
        · refine iSup_le fun s => ?_
          have hmin : min s.1 t₀ = t₀ := min_eq_right s.2
          simpa [hmin] using (le_iSup (fun s : ℝ≥0 =>
            ENNReal.ofReal (x s) - ENNReal.ofReal (x (min s t₀))) s.1)
    _ = (⨆ s : {s : ℝ≥0 // t₀ ≤ s}, ENNReal.ofReal (x s.1)) - ENNReal.ofReal (x t₀) :=
        (ENNReal.iSup_sub (f := fun s : {s : ℝ≥0 // t₀ ≤ s} => ENNReal.ofReal (x s.1))
          (a := ENNReal.ofReal (x t₀))).symm
    _ = (⨆ s, ENNReal.ofReal (x s)) - ENNReal.ofReal (x t₀) := by rw [hsup_t]

/-- The terminal value of `1_B (Q - Q^{t₀})` is `1_B (Q_∞ - Q_{t₀})` for a nondecreasing path. -/
private lemma terminalValue_indicator_mul_sub_min {Ω : Type*} (Q : ℝ≥0 → Ω → ℝ) (B : Set Ω)
    (t₀ : ℝ≥0) {ω : Ω} (hQmono : Monotone fun s => Q s ω) (hQ0 : Q 0 ω = 0) :
    terminalValue (fun s ω => B.indicator (fun _ : Ω => (1 : ℝ)) ω *
        (Q s ω - stoppedProcess Q (fun _ => (t₀ : WithTop ℝ≥0)) s ω)) ω =
      B.indicator (fun _ : Ω => terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ω := by
  classical
  by_cases hω : ω ∈ B
  · have hR : B.indicator (fun _ : Ω => terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ω =
        terminalValue Q ω - ENNReal.ofReal (Q t₀ ω) := Set.indicator_of_mem hω _
    rw [hR]
    unfold terminalValue
    have hfun : ∀ s : ℝ≥0, ENNReal.ofReal (B.indicator (fun _ : Ω => (1 : ℝ)) ω *
        (Q s ω - stoppedProcess Q (fun _ => (t₀ : WithTop ℝ≥0)) s ω)) =
        ENNReal.ofReal (Q s ω - Q (min s t₀) ω) := by
      intro s
      rw [Set.indicator_of_mem hω, one_mul, Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    simp_rw [hfun]
    exact iSup_ofReal_sub_min hQmono hQ0 t₀
  · have hR : B.indicator (fun _ : Ω => terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ω = 0 :=
        Set.indicator_of_notMem hω _
    rw [hR]
    unfold terminalValue
    have hfun : ∀ s : ℝ≥0, ENNReal.ofReal (B.indicator (fun _ : Ω => (1 : ℝ)) ω *
        (Q s ω - stoppedProcess Q (fun _ => (t₀ : WithTop ℝ≥0)) s ω)) = 0 := by
      intro s
      rw [Set.indicator_of_notMem hω, zero_mul, ENNReal.ofReal_zero]
    simp_rw [hfun]
    simp

/-- Conditional form of the `p = 1` inequality: multiplying a stopped increment by `1_B` for
`B ∈ 𝓕 t₀` and applying the `p = 1` bound gives inequalities integrated over `B`. -/
theorem setLIntegral_totalSup_sub_stoppedProcess_le_and_le {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {c₁ : ℝ≥0}
    (hone : ∀ M Q : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M →
      (∀ᵐ ω ∂P, IsCadlag fun t => M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
      IsOptionalCovariation 𝓕 P M M Q →
      ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ∧
        ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P ≤ c₁ * ∫⁻ ω, totalSup M ω ^ (1 : ℝ) ∂P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t => M t ω)
    (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (t₀ : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[𝓕 t₀] B) :
    ∫⁻ ω in B, totalSup (fun s ω => M s ω - stoppedProcess M (fun _ => (t₀ : WithTop ℝ≥0)) s ω) ω ∂P ≤
        c₁ * ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ) ∂P ∧
      ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ) ∂P ≤
        c₁ * ∫⁻ ω in B, totalSup (fun s ω => M s ω - stoppedProcess M (fun _ => (t₀ : WithTop ℝ≥0)) s ω) ω ∂P := by
  classical
  let τ : Ω → WithTop ℝ≥0 := fun _ => (t₀ : WithTop ℝ≥0)
  let ξ : Ω → ℝ := B.indicator (fun _ => (1 : ℝ))
  let V : ℝ≥0 → Ω → ℝ := fun s ω => {ω | τ ω < s}.indicator ξ ω
  let L : ℝ≥0 → Ω → ℝ := fun s ω => ξ ω * (M s ω - stoppedProcess M τ s ω)
  let C : ℝ≥0 → Ω → ℝ := fun s ω => ξ ω * (Q s ω - stoppedProcess Q τ s ω)
  let X : ℝ≥0 → Ω → ℝ := fun s ω => M s ω - stoppedProcess M τ s ω
  have hMsem : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hτ, hτamb⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 t₀
  have hξ : Measurable[hτ.ambientSpace] ξ := by
    rw [hτamb]
    exact (measurable_const : Measurable[𝓕 t₀] fun _ : Ω => (1 : ℝ)).indicator hB
  have hInt : IsPredictableIntegral 𝓕 P M V L :=
    isPredictableIntegral_indicator_Ioi h𝓕 hMsem hτ hξ
  have hLlm : IsLocalMartingale 𝓕 P L := isLocalMartingale_predictableIntegral h𝓕 hM hInt
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun s => L s ω := by
    filter_upwards [hcad] with ω hMω
    have hstop : IsCadlag fun s : ℝ≥0 => stoppedProcess M τ s ω := by
      simpa [stoppedProcess, τ] using
        (isCadlag_stoppedPath (x := fun s => M s ω) (c := (t₀ : WithTop ℝ≥0)) hMω)
    have hdiff : IsCadlag fun s : ℝ≥0 => M s ω - stoppedProcess M τ s ω := hMω.fun_sub hstop
    have hcomp := hdiff.continuous_comp (g := fun x : ℝ => ξ ω * x)
      (continuous_const.mul continuous_id)
    convert hcomp using 1
    funext s
    rfl
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := .of_forall fun ω => by simp [L, stoppedProcess_zero_time]
  obtain ⟨-, hQcad, hQzero, hQvar⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsem hMsem).2.2 Q hQ
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hVQeq : Indistinguishable P (finiteVariationIntegral V Q) C := by
    filter_upwards [hQcad, hQvar] with ω hcadω hvarω
    intro s
    have hVω : (fun u : ℝ≥0 => V u ω) =
        fun u => ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator
          (fun _ => ξ ω)) u := by
      funext u
      change ({ω : Ω | τ ω < (u : WithTop ℝ≥0)}.indicator ξ ω) =
        ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator (fun _ => ξ ω)) u
      by_cases hu : (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (a := ω) (by simpa [τ] using hu),
          Set.indicator_of_mem (a := u) hu]
      · rw [Set.indicator_of_notMem (a := ω) (by simpa [τ] using hu),
          Set.indicator_of_notMem (a := u) hu]
    unfold finiteVariationIntegral
    rw [hVω, pathIntegral_indicator_Ioi hvarω hcadω.isRightContinuous t₀ (ξ ω) s]
    show ξ ω * (Q s ω - Q (min s t₀) ω) = C s ω
    show ξ ω * (Q s ω - Q (min s t₀) ω) = ξ ω * (Q s ω - stoppedProcess Q τ s ω)
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
  have hLM : IsOptionalCovariation 𝓕 P L M (finiteVariationIntegral V Q) :=
    isOptionalCovariation_predictableIntegral h𝓕 hInt hQ
  have hLMC : IsOptionalCovariation 𝓕 P L M C :=
    IsOptionalCovariation.congr h𝓕 hLM (.refl P L) (.refl P M) hVQeq
  have hMLC : IsOptionalCovariation 𝓕 P M L C := isOptionalCovariation_comm.1 hLMC
  have hLLVC : IsOptionalCovariation 𝓕 P L L (finiteVariationIntegral V C) :=
    isOptionalCovariation_predictableIntegral h𝓕 hInt hMLC
  have hVCeq : Indistinguishable P (finiteVariationIntegral V C) C := by
    filter_upwards [hQcad, hQvar, hQmono] with ω hcadω _ hmonoω
    intro s
    have hξval : ξ ω = 0 ∨ ξ ω = 1 := by
      by_cases hω : ω ∈ B <;> simp [ξ, hω]
    have hCmono : Monotone fun u : ℝ≥0 => Q u ω - Q (min u t₀) ω := by
      intro u v huv
      dsimp only
      rcases le_total v t₀ with hv | hv
      · have hu : u ≤ t₀ := huv.trans hv
        simp [min_eq_left hu, min_eq_left hv]
      · rw [min_eq_right hv]
        rcases le_total u t₀ with hu | hu
        · rw [min_eq_left hu, sub_self]
          exact sub_nonneg.mpr (hmonoω hv)
        · rw [min_eq_right hu]
          linarith [hmonoω huv]
    have hCvar : LocallyBoundedVariationOn (fun u : ℝ≥0 => C u ω) Set.univ := by
      rcases hξval with h0 | h1
      · have hfun : (fun u : ℝ≥0 => C u ω) = fun _ => 0 := by
          funext u
          simp [C, h0]
        rw [hfun]
        exact locallyBoundedVariationOn_of_monotone (monotone_const)
      · have hfun : (fun u : ℝ≥0 => C u ω) =
            fun u => Q u ω - Q (min u t₀) ω := by
          funext u
          show ξ ω * (Q u ω - stoppedProcess Q τ u ω) = Q u ω - Q (min u t₀) ω
          rw [h1, one_mul, Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
        rw [hfun]
        exact locallyBoundedVariationOn_of_monotone hCmono
    have hCrc : IsRightContinuous fun u : ℝ≥0 => C u ω := by
      have hstop : IsCadlag fun u : ℝ≥0 => stoppedProcess Q τ u ω := by
        simpa [stoppedProcess, τ] using
          (isCadlag_stoppedPath (x := fun u => Q u ω) (c := (t₀ : WithTop ℝ≥0)) hcadω)
      have hdiff : IsCadlag fun u : ℝ≥0 => Q u ω - stoppedProcess Q τ u ω := hcadω.fun_sub hstop
      have hcomp := (hdiff.continuous_comp (g := fun x : ℝ => ξ ω * x)
        (continuous_const.mul continuous_id)).isRightContinuous
      convert hcomp using 1
      funext u
      rfl
    have hCzero : ∀ u ≤ t₀, C u ω = 0 := by
      intro u hu
      show ξ ω * (Q u ω - stoppedProcess Q τ u ω) = 0
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_eq_left hu, sub_self, mul_zero]
    have hVω : (fun u : ℝ≥0 => V u ω) =
        fun u => ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator
          (fun _ => ξ ω)) u := by
      funext u
      change ({ω : Ω | τ ω < (u : WithTop ℝ≥0)}.indicator ξ ω) =
        ({u : ℝ≥0 | (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)}.indicator (fun _ => ξ ω)) u
      by_cases hu : (t₀ : WithTop ℝ≥0) < (u : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (a := ω) (by simpa [τ] using hu),
          Set.indicator_of_mem (a := u) hu]
      · rw [Set.indicator_of_notMem (a := ω) (by simpa [τ] using hu),
          Set.indicator_of_notMem (a := u) hu]
    have hCeq : finiteVariationIntegral V C s ω = ξ ω * C s ω := by
      unfold finiteVariationIntegral
      rw [hVω, pathIntegral_indicator_Ioi hCvar hCrc t₀ (ξ ω) s]
      rw [hCzero (min s t₀) (min_le_right _ _), sub_zero]
    rw [hCeq]
    rcases hξval with h0 | h1
    · simp [C, h0]
    · simp [C, h1]
  have hLLC : IsOptionalCovariation 𝓕 P L L C :=
    IsOptionalCovariation.congr h𝓕 hLLVC (.refl P L) (.refl P L) hVCeq
  have honeL := hone L C hLlm hLcad hL0 hLLC
  have hLtot : ∀ ω, totalSup L ω = B.indicator (totalSup X) ω :=
    fun ω => totalSup_const_mul_indicator X B ω
  have hCtv : ∀ᵐ ω ∂P, terminalValue C ω =
      B.indicator (fun _ : Ω => terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ω := by
    filter_upwards [hQmono, hQzero] with ω hmonoω h0ω
    exact terminalValue_indicator_mul_sub_min Q B t₀ hmonoω h0ω
  have hCrpow : ∀ᵐ ω ∂P, terminalValue C ω ^ (1 / 2 : ℝ) =
      B.indicator (fun ω => (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ)) ω := by
    filter_upwards [hCtv] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ B
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, ENNReal.zero_rpow_of_pos]
      norm_num
  have hI1 : ∫⁻ ω, totalSup L ω ^ (1 : ℝ) ∂P = ∫⁻ ω in B, totalSup X ω ∂P := by
    rw [lintegral_congr_ae (Filter.Eventually.of_forall fun ω => by
      rw [hLtot ω, ENNReal.rpow_one]), ← lintegral_indicator (𝓕.le t₀ _ hB)]
  have hI2 : ∫⁻ ω, terminalValue C ω ^ (1 / 2 : ℝ) ∂P =
      ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ) ∂P := by
    rw [lintegral_congr_ae hCrpow, ← lintegral_indicator (𝓕.le t₀ _ hB)]
  constructor
  · calc ∫⁻ ω in B, totalSup X ω ∂P
        = ∫⁻ ω, totalSup L ω ^ (1 : ℝ) ∂P := hI1.symm
      _ ≤ c₁ * ∫⁻ ω, terminalValue C ω ^ (1 / 2 : ℝ) ∂P := honeL.1
      _ = c₁ * ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ) ∂P := by
          rw [hI2]
  · calc ∫⁻ ω in B, (terminalValue Q ω - ENNReal.ofReal (Q t₀ ω)) ^ (1 / 2 : ℝ) ∂P
        = ∫⁻ ω, terminalValue C ω ^ (1 / 2 : ℝ) ∂P := hI2.symm
      _ ≤ c₁ * ∫⁻ ω, totalSup L ω ^ (1 : ℝ) ∂P := honeL.2
      _ = c₁ * ∫⁻ ω in B, totalSup X ω ∂P := by rw [hI1]

end Kallenberg.Internal.Semimartingales
