/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results: checks of the covariation and of the semi-martingales that need no theorem

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.CovariationChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticCalculus

section CovariationChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsCovariation`: a covariation of adapted processes is adapted. -/
theorem stronglyAdapted_of_isCovariation {M N V : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M)
    (hN : StronglyAdapted 𝓕 N) (hV : IsCovariation 𝓕 P M N V) : StronglyAdapted 𝓕 V := by
  have hsub := (hM.mul hN).sub hV.isLocalMartingale.stronglyAdapted
  convert hsub using 1
  ext t ω
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Check of `covariation`: for all processes `M` and `N`, and every `ω`, the chosen version is
continuous, starts at `0` and has locally finite variation. -/
theorem covariation_regular (M N : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Continuous fun t ↦ covariation 𝓕 P M N t ω) ∧ covariation 𝓕 P M N 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ covariation 𝓕 P M N t ω) Set.univ := by
  by_cases h : ∃ V : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P M N V ∧ ∀ ω, (Continuous fun t ↦ V t ω) ∧ V 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ V t ω) Set.univ
  · simpa [covariation, dite_eq_left h] using h.choose_spec.2 ω
  · have hnone : covariation 𝓕 P M N = 0 := by
      funext t ω'
      simp [covariation, dite_eq_right h]
    rw [hnone]
    refine ⟨continuous_const, rfl, ?_⟩
    simpa using locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ)

/-- Negating a local martingale gives a local martingale. -/
private lemma isLocalMartingale_neg {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ -M t ω) := by
  refine ⟨hM.stronglyAdapted.neg, ?_⟩
  obtain ⟨τ, hτloc, hτmart⟩ := hM.exists_localizing
  refine ⟨τ, hτloc, fun n => ?_⟩
  have hfun : (fun t ω ↦ stoppedProcess (fun s ω ↦ -M s ω) (τ n) t ω - (fun s ω ↦ -M s ω) 0 ω) =
      fun t ω ↦ -(stoppedProcess M (τ n) t ω - M 0 ω) := by
    funext t ω
    simp [stoppedProcess]
    ring
  rw [hfun]
  exact (hτmart n).neg

/-- Check of `IsCovariation`: if `[M] = V`, then `[M, -M] = -V`. -/
theorem isCovariation_neg_right {M V : ℝ≥0 → Ω → ℝ} (hV : IsCovariation 𝓕 P M M V) :
    IsCovariation 𝓕 P M (fun t ω ↦ -M t ω) fun t ω ↦ -V t ω := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hV.continuous] with ω h
    exact h.neg
  · filter_upwards [hV.zero] with ω h
    simp [h]
  · filter_upwards [hV.hasLocallyFiniteVariation] with ω h
    have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp
    simpa [Function.comp_def] using hlip.comp_locallyBoundedVariationOn h
  · have hfun : (fun t ω ↦ M t ω * -M t ω - -V t ω) =
        fun t ω ↦ -(M t ω * M t ω - V t ω) := by
      funext t ω
      ring
    rw [hfun]
    exact isLocalMartingale_neg hV.isLocalMartingale

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The zero process is a local martingale. -/
private lemma isLocalMartingale_zero : IsLocalMartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨stronglyAdapted_zero ℝ 𝓕, fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
  have hzero :
      (fun t ω ↦ stoppedProcess (0 : ℝ≥0 → Ω → ℝ) (fun _ : Ω ↦ ⊤) t ω - (0 : ℝ≥0 → Ω → ℝ) 0 ω) =
        (0 : ℝ≥0 → Ω → ℝ) := by
    funext t ω
    simp [stoppedProcess]
  rw [hzero]
  exact martingale_zero ℝ 𝓕 P

omit [IsProbabilityMeasure P] in
/-- The zero process is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_zero :
    IsContinuousLocalMartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ) :=
  ⟨isLocalMartingale_zero, ae_of_all _ fun _ => continuous_const⟩

omit [IsProbabilityMeasure P] in
/-- A real variable measurable at time `0`, kept constant in time, is a local martingale. -/
private lemma isLocalMartingale_const_of_measurable {c : Ω → ℝ} (hc : Measurable[𝓕 0] c) :
    IsLocalMartingale 𝓕 P (fun _ : ℝ≥0 ↦ c) := by
  have hstrong : StronglyAdapted 𝓕 (fun _ : ℝ≥0 ↦ c) := by
    intro t
    exact (hc.mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl).stronglyMeasurable
  refine ⟨hstrong, fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
  have hzero : (fun t ω ↦ stoppedProcess (fun _ : ℝ≥0 ↦ c) (fun _ : Ω ↦ ⊤) t ω -
      (fun _ : ℝ≥0 ↦ c) 0 ω) = (0 : ℝ≥0 → Ω → ℝ) := by
    funext t ω
    simp [stoppedProcess]
  rw [hzero]
  exact martingale_zero ℝ 𝓕 P

/-- Multiplying a martingale by a bounded `𝓕 0`-measurable factor gives a martingale. -/
private lemma martingale_mul_of_bound_of_stronglyMeasurable_zero {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) {C : ℝ}
    (hc_bound : ∀ᵐ ω ∂P, ‖c ω‖ ≤ C) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) :
    Martingale (fun t ω ↦ c ω * M t ω) 𝓕 P := by
  refine ⟨fun t ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (hc.mono (𝓕.mono zero_le)).mul (hM.stronglyAdapted t)
  · have hci := condExp_stronglyMeasurable_mul_of_bound (μ := P) (m := 𝓕 i)
      (𝓕.le i) (hc.mono (𝓕.mono zero_le)) (hM.integrable j) C hc_bound
    have hstep : (c * P[M j | 𝓕 i]) =ᵐ[P] fun ω ↦ c ω * M i ω := by
      filter_upwards [hM.condExp_ae_eq hij] with ω hω
      simp [hω]
    exact hci.trans hstep

/-- Check of `IsCovariation`: a variable `ξ` of `𝓕 0` kept constant in time, integrable or not, is a
continuous local martingale, and its covariation with every continuous local martingale is `0`. -/
theorem isCovariation_const {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsContinuousLocalMartingale 𝓕 P (fun _ ↦ ξ) ∧ IsCovariation 𝓕 P (fun _ ↦ ξ) (fun _ ↦ ξ) (fun _ _ ↦ 0) ∧
      ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsCovariation 𝓕 P (fun _ ↦ ξ) N fun _ _ ↦ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨isLocalMartingale_const_of_measurable hξ, ae_of_all _ fun _ => continuous_const⟩
  · refine ⟨ae_of_all _ fun _ => continuous_const, ae_of_all _ fun _ => rfl,
      ae_of_all _ fun _ => locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ), ?_⟩
    have hfun : (fun t ω ↦ (fun _ : ℝ≥0 ↦ ξ) t ω * (fun _ : ℝ≥0 ↦ ξ) t ω -
        (fun _ _ ↦ (0 : ℝ)) t ω) = fun _ : ℝ≥0 ↦ (fun ω ↦ ξ ω * ξ ω) := by
      funext t ω
      simp
    rw [hfun]
    exact isLocalMartingale_const_of_measurable (hξ.mul hξ)
  · intro N hN
    -- A threshold sequence that stops `ξ` once it is bounded by `n`.
    let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ if |ξ ω| ≤ (n : ℝ) then ⊤ else 0
    let c : ℕ → Ω → ℝ := fun n ↦ {ω | |ξ ω| ≤ (n : ℝ)}.indicator ξ
    have hset : ∀ n, MeasurableSet[𝓕 0] {ω | |ξ ω| ≤ (n : ℝ)} := by
      intro n
      have heq : {ω | |ξ ω| ≤ (n : ℝ)} = ξ ⁻¹' Set.Icc (-(n : ℝ)) (n : ℝ) := by
        ext ω
        simp [abs_le]
      rw [heq]
      exact hξ measurableSet_Icc
    have hσ_stop : ∀ n, IsStoppingTime 𝓕 (σ n) := by
      intro n t
      have heq : {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = {ω | ¬ |ξ ω| ≤ (n : ℝ)} := by
        ext ω
        by_cases h : |ξ ω| ≤ (n : ℝ)
        · have hnot : ¬ (n : ℝ) < |ξ ω| := not_lt.mpr h
          simp [σ, h, hnot]
          exact not_le.mpr (WithTop.coe_lt_top t)
        · have hlt : (n : ℝ) < |ξ ω| := lt_of_not_ge h
          simp [σ, h, hlt]
          exact zero_le
      rw [heq]
      exact 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hset n).compl
    have hσ_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ σ n ω := by
      filter_upwards with ω
      intro n m hnm
      by_cases h : |ξ ω| ≤ (n : ℝ)
      · have hm : |ξ ω| ≤ (m : ℝ) := le_trans h (Nat.cast_le.mpr hnm)
        simp [σ, h, hm]
      · simp [σ, h]
    have hσ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) := by
      filter_upwards with ω
      have hev : ∀ᶠ n : ℕ in atTop, (fun _ : ℕ => (⊤ : WithTop ℝ≥0)) n = σ n ω := by
        filter_upwards [eventually_ge_atTop (Nat.ceil |ξ ω|)] with n hn
        have hle : |ξ ω| ≤ (n : ℝ) := (Nat.le_ceil |ξ ω|).trans (Nat.cast_le.mpr hn)
        simp [σ, hle]
      exact tendsto_const_nhds.congr' hev
    have hσ : IsLocalizingSequence 𝓕 σ P :=
      { isStoppingTime := hσ_stop, tendsto_top := hσ_top, mono := hσ_mono }
    obtain ⟨τ, hτloc, hτmart⟩ := hN.toIsLocalMartingale.exists_localizing
    let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ min (τ n) (σ n)
    have hρloc : IsLocalizingSequence 𝓕 ρ P := hτloc.min hσ
    have hc_strong : ∀ n, StronglyMeasurable[𝓕 0] (c n) := fun n ↦
      hξ.stronglyMeasurable.indicator (hset n)
    have hc_bound : ∀ n, ∀ᵐ ω ∂P, ‖c n ω‖ ≤ (n : ℝ) := by
      intro n
      filter_upwards with ω
      by_cases h : |ξ ω| ≤ (n : ℝ)
      · have hcω : c n ω = ξ ω := by simp [c, h]
        rw [hcω]
        simpa [Real.norm_eq_abs] using h
      · have hcω : c n ω = 0 := by simp [c, h]
        rw [hcω]
        simp
    have h_eq : ∀ n, (fun t ω ↦ stoppedProcess (fun s ω ↦ ξ ω * N s ω) (ρ n) t ω -
        (fun s ω ↦ ξ ω * N s ω) 0 ω) =
        fun t ω ↦ c n ω * (stoppedProcess N (τ n) t ω - N 0 ω) := by
      intro n
      funext t ω
      by_cases h : |ξ ω| ≤ (n : ℝ)
      · have hσn : σ n ω = ⊤ := by simp [σ, h]
        have hρn : ρ n ω = τ n ω := by simp [ρ, hσn]
        simp [stoppedProcess, hρn, c, h]
        ring
      · have hσn : σ n ω = 0 := by simp [σ, h]
        have hρn : ρ n ω = 0 := by simp [ρ, hσn]
        have hge : ρ n ω ≤ (t : WithTop ℝ≥0) := by
          rw [hρn]
          exact zero_le
        have hstop : stoppedProcess (fun s ω ↦ ξ ω * N s ω) (ρ n) t ω = ξ ω * N 0 ω := by
          rw [stoppedProcess_eq_of_ge hge, hρn]
          simp
        have hc0 : c n ω = 0 := by simp [c, h]
        rw [hstop, hc0]
        simp
    have hX_loc : IsLocalMartingale 𝓕 P (fun t ω ↦ ξ ω * N t ω) := by
      refine ⟨?_, ρ, hρloc, fun n => ?_⟩
      · intro t
        exact (hξ.stronglyMeasurable.mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))).mul
          (hN.toIsLocalMartingale.stronglyAdapted t)
      · rw [h_eq n]
        exact martingale_mul_of_bound_of_stronglyMeasurable_zero (hc_strong n) (hc_bound n) (hτmart n)
    refine ⟨ae_of_all _ fun _ => continuous_const, ae_of_all _ fun _ => rfl,
      ae_of_all _ fun _ => locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ), ?_⟩
    have hfun : (fun t ω ↦ (fun _ : ℝ≥0 ↦ ξ) t ω * N t ω - (fun _ _ ↦ (0 : ℝ)) t ω) =
        fun t ω ↦ ξ ω * N t ω := by
      funext t ω
      simp
    rw [hfun]
    exact hX_loc

/-- Check of `IsContinuousSemimartingale`: continuous local martingales are continuous
semi-martingales, and so are the adapted processes that are, almost surely, continuous, of locally
finite variation and `0` at time `0`. -/
theorem isContinuousSemimartingale_examples :
    (∀ M : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M → IsContinuousSemimartingale 𝓕 P M) ∧
      ∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) → (∀ᵐ ω ∂P, A 0 ω = 0) →
        HasLocallyFiniteVariation P A → IsContinuousSemimartingale 𝓕 P A := by
  have _ := ‹IsProbabilityMeasure P›
  constructor
  · intro M hM
    refine ⟨M, 0, ?_⟩
    exact
      { adapted := hM.toIsLocalMartingale.stronglyAdapted.adapted
        isContinuousLocalMartingale := hM
        adapted_variation := (stronglyAdapted_zero ℝ 𝓕).adapted
        continuous_variation := ae_of_all _ fun _ => continuous_const
        zero_variation := ae_of_all _ fun _ => rfl
        hasLocallyFiniteVariation := ae_of_all _ fun _ =>
          locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ)
        indistinguishable := by
          filter_upwards with ω t
          simp }
  · intro A hA hcont hzero hvar
    refine ⟨0, A, ?_⟩
    exact
      { adapted := hA
        isContinuousLocalMartingale := isContinuousLocalMartingale_zero
        adapted_variation := hA
        continuous_variation := hcont
        zero_variation := hzero
        hasLocallyFiniteVariation := hvar
        indistinguishable := by
          filter_upwards with ω t
          simp }

end CovariationChecks

end Kallenberg.Internal.StochasticCalculus
