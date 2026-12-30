/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: localization to bounded martingales; bounded local martingales

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.LocalMartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Bounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A bound for the centered path stopped at `τ` is also a bound for the path stopped at an earlier
time `ρ`. -/
theorem abs_stoppedProcess_sub_initial_le_of_le {X : ℝ≥0 → Ω → ℝ} {ρ τ : Ω → WithTop ℝ≥0} {ω : Ω} {C : ℝ}
    (h : ρ ω ≤ τ ω) (hC : ∀ t, |stoppedProcess X τ t ω - X 0 ω| ≤ C) (t : ℝ≥0) :
    |stoppedProcess X ρ t ω - X 0 ω| ≤ C := by
  have h1 := hC (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  rwa [stoppedProcess_eq_of_le (by rw [coe_untopA_min]; exact (min_le_right _ _).trans h)] at h1

/-- The constant times `n` are a localizing sequence. -/
theorem isLocalizingSequence_natCast (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) P where
  isStoppingTime n := isStoppingTime_const 𝓕 (n : ℝ≥0)
  tendsto_top := .of_forall fun _ ↦ WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop
  mono := .of_forall fun _ _ _ h ↦ WithTop.coe_le_coe.2 (Nat.cast_le.2 h)

end Bounds

section Localization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Auxiliary result for [kallenberg2021], Lemma 18.1: For finitely many strongly adapted processes
with almost surely continuous paths, there is one localizing sequence `τ n ≤ n` along which all the
centered stopped processes are bounded by `n + 1`, almost surely, for all times together. -/
theorem exists_isLocalizingSequence_bounded_pair (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Fintype ι]
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, StronglyAdapted 𝓕 (X i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ X i t ω) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ (∀ n ω, τ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, ∀ n i t, |stoppedProcess (X i) (τ n) t ω - X i 0 ω| ≤ n + 1 := by
  choose Z hZ hZc hXZ using fun i ↦ exists_continuous_indistinguishable h𝓕 (hX i) (hc i)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, |Z i t ω - Z i 0 ω|
  have hY : StronglyAdapted 𝓕 Y := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      continuous_abs.comp_stronglyMeasurable ((hZ i t).sub ((hZ i 0).mono (𝓕.mono zero_le)))
  have hYc (ω : Ω) : Continuous fun t ↦ Y t ω :=
    continuous_finsetSum _ fun i _ ↦ ((hZc i ω).sub continuous_const).abs
  have hY0 (ω : Ω) : Y 0 ω = 0 := by simp [Y]
  refine ⟨_, (isLocalizingSequence_firstLevel h𝓕 hY hYc).min (isLocalizingSequence_natCast 𝓕 P),
    fun n ω ↦ min_le_right _ _, ?_⟩
  filter_upwards [ae_all_iff.2 hXZ] with ω hω n i
  refine abs_stoppedProcess_sub_initial_le_of_le (τ := debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2})
    (min_le_left _ _) fun t ↦ ?_
  have h1 := stoppedProcess_firstLevel_le (Y := Y) (c := n) (hYc ω) (by rw [hY0]; exact Nat.cast_nonneg n) t
  have h2 : |stoppedProcess (X i) (debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2}) t ω - X i 0 ω| ≤
      stoppedProcess Y (debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2}) t ω := by
    simp only [stoppedProcess, hω i _]
    exact Finset.single_le_sum (f := fun i ↦ |Z i _ ω - Z i 0 ω|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  linarith

/-- Auxiliary result for [kallenberg2021], Lemma 18.1: Finitely many continuous local martingales
are reduced by one localizing sequence `τ n ≤ n` to martingales, centered at time `0`, which are
bounded by `n + 1`, almost surely, for all times together. -/
theorem exists_isLocalizingSequence_martingale_bounded (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Fintype ι]
    {M : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P (M i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ (∀ n ω, τ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ n i, Martingale (fun t ω ↦ stoppedProcess (M i) (τ n) t ω - M i 0 ω) 𝓕 P) ∧
        ∀ᵐ ω ∂P, ∀ n i t, |stoppedProcess (M i) (τ n) t ω - M i 0 ω| ≤ n + 1 := by
  obtain ⟨ρ, hρ, hρn, hb⟩ :=
    exists_isLocalizingSequence_bounded_pair h𝓕 (fun i ↦ (hM i).stronglyAdapted) fun i ↦ (hM i).continuous
  choose σ hσ hm using fun i ↦ (hM i).exists_localizing
  have hinf (s : Finset ι) : ∃ κ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 κ P ∧
      ∀ i ∈ s, ∀ n ω, κ n ω ≤ σ i n ω := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨_, isLocalizingSequence_const_top 𝓕 P, by simp⟩
    | insert i s _ ih =>
      obtain ⟨κ, hκ, hle⟩ := ih
      refine ⟨_, (hσ i).min hκ, fun j hj n ω ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle j hj n ω)
  obtain ⟨κ, hκ, hle⟩ := hinf Finset.univ
  refine ⟨_, hκ.min hρ, fun n ω ↦ (min_le_right _ _).trans (hρn n ω), fun n i ↦ ?_, ?_⟩
  · refine martingale_stoppedProcess_sub_initial_of_le h𝓕 ?_ (hm i n) ((hκ.min hρ).isStoppingTime n)
      fun ω ↦ (min_le_left _ _).trans (hle i (Finset.mem_univ i) n ω)
    filter_upwards [(hM i).continuous] with ω hω a using hω.continuousWithinAt
  · filter_upwards [hb] with ω hω n i
    exact abs_stoppedProcess_sub_initial_le_of_le (min_le_right _ _) (hω n i)

/-- [kallenberg2021], before Lemma 18.1, first half: a continuous local martingale `M` is reduced by
some localizing sequence to bounded martingales. The stopped processes are centered, since `M 0` may
be unbounded. -/
theorem exists_isLocalizingSequence_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) 𝓕 P ∧
        ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess M (τ n) t ω - M 0 ω| ≤ C := by
  obtain ⟨τ, hτ, -, hm, hb⟩ :=
    exists_isLocalizingSequence_martingale_bounded h𝓕 (ι := Unit) (M := fun _ ↦ M) fun _ ↦ hM
  exact ⟨τ, hτ, fun n ↦ ⟨hm n (), n + 1, hb.mono fun ω hω ↦ hω n ()⟩⟩

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Lemma 18.1, second half: a bounded local martingale is a martingale. -/
theorem martingale_of_isLocalMartingale_of_bounded {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C) : Martingale M 𝓕 P := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  have hint (t : ℝ≥0) : Integrable (M t) P :=
    Integrable.of_bound ((hM.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable C (hC.mono fun ω hω ↦ hω t)
  have hbound (t : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂P, ‖stoppedProcess M (σ n) t ω - M 0 ω‖ ≤ 2 * C := by
    filter_upwards [hC] with ω hω
    have h1 : |stoppedProcess M (σ n) t ω| ≤ C := hω _
    rw [Real.norm_eq_abs]
    linarith [abs_sub (stoppedProcess M (σ n) t ω) (M 0 ω), hω 0]
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedProcess M (σ n) t ω - M 0 ω) atTop (𝓝 ((M t - M 0) ω)) := by
    filter_upwards [hσ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    rw [stoppedProcess_eq_of_le (le_of_lt hn), Pi.sub_apply]
  refine ⟨hM.stronglyAdapted, fun s t hst ↦ ?_⟩
  have key : P[M t - M 0 | 𝓕 s] =ᵐ[P] P[M s - M 0 | 𝓕 s] :=
    tendsto_condExp_unique (fun n ω ↦ stoppedProcess M (σ n) t ω - M 0 ω)
      (fun n ω ↦ stoppedProcess M (σ n) s ω - M 0 ω) _ _ (fun n ↦ (hm n).integrable t) (fun n ↦ (hm n).integrable s)
      (hlim t) (hlim s) (fun _ ↦ 2 * C) (integrable_const _) (fun _ ↦ 2 * C) (integrable_const _) (hbound t) (hbound s)
      fun n ↦ ((hm n).condExp_ae_eq hst).trans ((hm n).condExp_ae_eq le_rfl).symm
  filter_upwards [key, condExp_sub (hint t) (hint 0) (𝓕 s), condExp_sub (hint s) (hint 0) (𝓕 s)] with ω h1 h2 h3
  rw [h2, h3, Pi.sub_apply, Pi.sub_apply, condExp_of_stronglyMeasurable (𝓕.le s) (hM.stronglyAdapted s) (hint s)] at h1
  linarith

end Localization

end Kallenberg.Internal.StochasticCalculus
