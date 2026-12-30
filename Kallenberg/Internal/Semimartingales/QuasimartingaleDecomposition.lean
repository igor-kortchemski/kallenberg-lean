/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.RaoDecomposition
public import Kallenberg.Internal.Semimartingales.CanonicalDecomposition
public import Kallenberg.Internal.Semimartingales.VariationIntegrationByParts
public import Kallenberg.Internal.Semimartingales.SquareIntegrableIntegrands
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.LocalMartingales

/-! # Local quasi-martingales are the special semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Quasimartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### General helpers -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Transport a quasi-martingale along indistinguishability. -/
private lemma isQuasimartingale_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : Indistinguishable P X Y) (hX : IsQuasimartingale 𝓕 P X) : IsQuasimartingale 𝓕 P Y := by
  have hXYt : ∀ t : ℝ≥0, X t =ᵐ[P] Y t := fun t ↦ hXY.mono fun ω hω ↦ hω t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (stronglyMeasurable_of_ae_eq h𝓕 (hX.adapted t).stronglyMeasurable (hXYt t)).measurable
  · intro t
    exact (hX.integrable t).congr (hXYt t)
  · filter_upwards [hX.isRightContinuous, hXY] with ω hrc heq
    have hfun : (fun t ↦ Y t ω) = fun t ↦ X t ω := funext fun t ↦ (heq t).symm
    rw [hfun]
    exact hrc
  · rw [← quasiVariation_congr_ae hXYt]
    exact hX.quasiVariation_lt_top

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Transport a predictable process along indistinguishability. -/
private lemma isPredictableProcess_of_indistinguishable {A B : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hAB : Indistinguishable P A B) :
    IsPredictableProcess 𝓕 P B := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact ⟨A', hA', hAB.symm.trans hAA'⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The difference of two predictable processes is predictable. -/
private lemma isPredictableProcess_sub {A B : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hB : IsPredictableProcess 𝓕 P B) :
    IsPredictableProcess 𝓕 P fun t ω ↦ A t ω - B t ω := by
  obtain ⟨A', hA', hAA'⟩ := hA
  obtain ⟨B', hB', hBB'⟩ := hB
  refine ⟨fun t ω ↦ A' t ω - B' t ω, Kallenberg.Internal.Compensator.isStronglyPredictable_sub hA' hB', ?_⟩
  filter_upwards [hAA', hBB'] with ω h1 h2 t
  rw [h1 t, h2 t]

omit [IsProbabilityMeasure P] in
/-- Local finite variation is preserved by changing the process on a null set of paths. -/
private lemma hasLocallyFiniteVariation_of_indistinguishable {A B : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyFiniteVariation P A) (hAB : Indistinguishable P A B) :
    HasLocallyFiniteVariation P B := by
  filter_upwards [hA, hAB] with ω hω heq
  have hfun : (fun t ↦ B t ω) = fun t ↦ A t ω := funext fun t ↦ (heq t).symm
  rwa [hfun]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If every stopped process along a localizing sequence has locally finite variation, so does the
process. -/
private lemma hasLocallyFiniteVariation_of_forall_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hvar : ∀ n, HasLocallyFiniteVariation P (stoppedProcess A (τ n))) :
    HasLocallyFiniteVariation P A := by
  have hall : ∀ᵐ ω ∂P, ∀ n, LocallyBoundedVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ :=
    ae_all_iff.2 hvar
  filter_upwards [hτ.tendsto_top, hall] with ω hτω hvarω a b _ _
  obtain ⟨n, hn⟩ := (hτω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top b))).exists
  have hEqOn : ∀ x ∈ Set.univ ∩ Set.Icc a b, A x ω = stoppedProcess A (τ n) x ω := by
    intro x hx
    have hxle : x ≤ b := hx.2.2
    have hxτ : (x : WithTop ℝ≥0) ≤ τ n ω :=
      (WithTop.coe_le_coe.mpr hxle).trans hn.le
    exact (stoppedProcess_eq_of_le hxτ).symm
  rw [BoundedVariationOn, eVariationOn.eq_of_edist_zero_on]
  · exact hvarω n a b (Set.mem_univ a) (Set.mem_univ b)
  · intro x hx
    rw [hEqOn x hx]
    exact edist_self _

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Stopping a process of locally integrable variation preserves local integrable variation. -/
private lemma hasLocallyIntegrableVariation_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableVariation 𝓕 P A) {τ : Ω → WithTop ℝ≥0} :
    HasLocallyIntegrableVariation 𝓕 P (stoppedProcess A τ) := by
  constructor
  · exact hasLocallyFiniteVariation_stoppedProcess hA.hasLocallyFiniteVariation
  · obtain ⟨σ, hσ, hint⟩ := hA.exists_localizing
    refine ⟨σ, hσ, fun n ↦ ?_⟩
    calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess (stoppedProcess A τ) (σ n) t ω) Set.univ ∂P
        = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (σ n ⊓ τ) t ω) Set.univ ∂P := by
          congr 1
          funext ω
          congr 1
          funext t
          exact congrArg (fun p : ℝ≥0 → Ω → ℝ ↦ p t ω) stoppedProcess_stoppedProcess
      _ ≤ ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          exact eVariationOn_stoppedProcess_mono (A := A) (ω := ω) (σ := σ n ⊓ τ) (τ := σ n)
            (min_le_left _ _)
      _ < ∞ := hint n

/-! ### Predictability of stopped and glued processes -/

omit [𝓕.IsRightContinuous] in
private lemma isStronglyPredictable_zero :
    IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
  exact stronglyMeasurable_const

/-- The step function `t ↦ 1_{c < t}` is left-continuous. -/
private lemma isLeftContinuous_indicator_lt_time (c : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦ if c < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  let F : ℝ≥0 → ℝ := fun t ↦ if c < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  cases c with
  | top =>
    have hfun : F = fun _ ↦ (0 : ℝ) := by
      funext t
      simp only [F]
      rw [ite_eq_right (not_top_lt)]
    rw [hfun]
    exact tendsto_const_nhds
  | coe c =>
    by_cases ha : a = 0
    · subst a
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by simp
      rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
      exact tendsto_bot
    · by_cases hle : a ≤ c
      · have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsle : s ≤ c := (le_of_lt hs).trans hle
          have hsc : ¬ (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hsle)
          have hac : ¬ (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hle)
          simp only [F]
          rw [ite_eq_right hsc, ite_eq_right hac]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          have hsc : (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hs.1
          have hac : (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hca
          simp only [F]
          rw [ite_eq_left hsc, ite_eq_left hac]
        exact tendsto_nhds_of_eventually_eq hev

omit [𝓕.IsRightContinuous] in
/-- For a stopping time `τ`, the indicator process of `(τ, ∞)` is strongly predictable. -/
private lemma isStronglyPredictable_indicator_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
  refine Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    have hmeas : Measurable[𝓕 t]
        (fun ω : Ω ↦ if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
      Measurable.ite (hτ.measurableSet_lt t) measurable_const measurable_const
    exact hmeas.stronglyMeasurable
  · intro ω
    exact isLeftContinuous_indicator_lt_time (τ ω)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Stopping a predictable process at an optional time preserves predictability. -/
private lemma isPredictableProcess_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableProcess 𝓕 P (stoppedProcess A τ) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact ⟨stoppedProcess A' τ, isStronglyPredictable_stoppedProcess hA' hτ,
    indistinguishable_stoppedProcess hAA' τ⟩

omit [𝓕.IsRightContinuous] in
/-- A variable measurable for `𝓕 0`, kept constant in time, is strongly predictable. -/
private lemma isStronglyPredictable_const_of_measurable_zero {f : Ω → ℝ}
    (hf : Measurable[𝓕 0] f) : IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) ω ↦ f ω) := by
  have hmeas : Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω ↦ f p.2) := by
    intro B hB
    have hpre : (fun p : ℝ≥0 × Ω ↦ f p.2) ⁻¹' B =
        (({0} : Set ℝ≥0) ×ˢ (f ⁻¹' B)) ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ (f ⁻¹' B)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · intro h
        by_cases hp : p.1 = 0
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨zero_lt_iff.mpr hp, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    rw [hpre]
    exact (measurableSet_predictable_singleton_bot_prod (hf hB)).union
      (measurableSet_predictable_Ioi_prod (i := 0) (hf hB))
  change StronglyMeasurable[𝓕.predictable]
    (Function.uncurry (fun (_ : ℝ≥0) ω ↦ f ω))
  have hfun : Function.uncurry (fun (_ : ℝ≥0) ω ↦ f ω) =
      fun p : ℝ≥0 × Ω ↦ f p.2 := rfl
  rw [hfun]
  exact hmeas.stronglyMeasurable

omit [IsProbabilityMeasure P] in
omit [𝓕.IsRightContinuous] in
/-- If all stopped processes along a localizing sequence are predictable, so is the process. -/
private lemma isPredictableProcess_of_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, IsPredictableProcess 𝓕 P (stoppedProcess A (τ n))) :
    IsPredictableProcess 𝓕 P A := by
  classical
  have h' : ∀ n, ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 B ∧
      Indistinguishable P (stoppedProcess A (τ n)) B := h
  choose B hBpred hAB using h'
  let G : Set Ω := {ω | Monotone (fun n ↦ τ n ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) ∧
    ∀ n, ∀ t, stoppedProcess A (τ n) t ω = B n t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hτ.mono, hτ.tendsto_top, ae_all_iff.2 hAB] with ω hm ht heq
    exact ⟨hm, ht, heq⟩
  have hN : P Gᶜ = 0 := by
    rw [ae_iff] at hGae
    have h1 : Gᶜ = {ω : Ω | ¬ ω ∈ G} := by ext ω; simp
    rw [h1]
    exact hGae
  have hG0 : MeasurableSet[𝓕 0] G := by
    have hc : MeasurableSet[𝓕 0] Gᶜ := h𝓕.measurableSet_of_null 0 Gᶜ hN
    simpa using hc.compl
  let indG : ℝ≥0 → Ω → ℝ := fun _ ω ↦ if ω ∈ G then (1 : ℝ) else 0
  have hindG : IsStronglyPredictable 𝓕 indG := by
    have hf : Measurable[𝓕 0] (fun ω ↦ if ω ∈ G then (1 : ℝ) else 0) :=
      Measurable.ite hG0 measurable_const measurable_const
    exact isStronglyPredictable_const_of_measurable_zero hf
  have hterm : ∀ n : ℕ, IsStronglyPredictable 𝓕
      (fun (t : ℝ≥0) (ω : Ω) ↦
        if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0) := by
    intro n
    have hind : IsStronglyPredictable 𝓕
        (fun (t : ℝ≥0) (ω : Ω) ↦ if τ n ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
      isStronglyPredictable_indicator_lt_time (hτ.isStoppingTime n)
    have hdiff := Kallenberg.Internal.Compensator.isStronglyPredictable_sub (hBpred (n + 1)) (hBpred n)
    have hfun : (fun (t : ℝ≥0) (ω : Ω) ↦
        if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0) =
        fun (t : ℝ≥0) (ω : Ω) ↦
          (fun (t : ℝ≥0) (ω : Ω) ↦ if τ n ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) t ω *
            (B (n + 1) t ω - B n t ω) := by
      funext t ω
      dsimp only
      by_cases hlt : τ n ω < (t : WithTop ℝ≥0)
      · rw [ite_eq_left hlt, ite_eq_left hlt, one_mul]
      · rw [ite_eq_right hlt, ite_eq_right hlt, zero_mul]
    rw [hfun]
    exact isStronglyPredictable_mul hind hdiff
  have hsum : ∀ N : ℕ, IsStronglyPredictable 𝓕
      (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ n ∈ Finset.range N,
        if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0) := by
    intro N
    induction N with
    | zero => simpa using isStronglyPredictable_zero
    | succ N ih =>
      have h := isStronglyPredictable_add ih (hterm N)
      convert h using 1
      funext t ω
      rw [Finset.sum_range_succ]
  have hC : ∀ N : ℕ, IsStronglyPredictable 𝓕
      (fun (t : ℝ≥0) (ω : Ω) ↦ indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
        if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)) := by
    intro N
    exact isStronglyPredictable_mul hindG (isStronglyPredictable_add (hBpred 0) (hsum N))
  let Abar : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then A t ω else 0
  have hlim : Tendsto (fun N : ℕ ↦ Function.uncurry (fun (t : ℝ≥0) (ω : Ω) ↦
      indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
        if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)))
      atTop (𝓝 (Function.uncurry Abar)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨t, ω⟩
    dsimp only [Function.uncurry]
    by_cases hGω : ω ∈ G
    · have hmono : Monotone fun n ↦ τ n ω := hGω.1
      have htop : Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := hGω.2.1
      have hval : ∀ n, ∀ t, stoppedProcess A (τ n) t ω = B n t ω := hGω.2.2
      have hex : ∃ m : ℕ, (t : WithTop ℝ≥0) ≤ τ m ω := by
        obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
        exact ⟨m, le_of_lt hm⟩
      let m := Nat.find hex
      have hm : (t : WithTop ℝ≥0) ≤ τ m ω := Nat.find_spec hex
      have hmin : ∀ n < m, τ n ω < (t : WithTop ℝ≥0) := by
        intro n hn
        exact lt_of_not_ge (fun hge ↦ Nat.find_min hex hn hge)
      have hstable : ∀ N ≥ m + 1, (indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
          if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)) = A t ω := by
        intro N hN
        have hindGval : indG t ω = 1 := by simp [indG, hGω]
        rw [hindGval, one_mul]
        have hsplit : (∑ n ∈ Finset.range N,
            if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0) =
            ∑ n ∈ Finset.range m, (B (n + 1) t ω - B n t ω) := by
          have hsub : Finset.range m ⊆ Finset.range N := Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hnm : n < m := Finset.mem_range.1 hn
            rw [ite_eq_left (hmin n hnm)]
          · intro n hnN hnm
            have hnN' : n < N := Finset.mem_range.1 hnN
            have hnm' : m ≤ n := by
              rw [Finset.mem_range] at hnm
              omega
            have hge : (t : WithTop ℝ≥0) ≤ τ n ω := hm.trans (hmono hnm')
            have hnot : ¬ τ n ω < (t : WithTop ℝ≥0) := not_lt_of_ge hge
            rw [ite_eq_right hnot]
        rw [hsplit]
        have htel : (∑ n ∈ Finset.range m, (B (n + 1) t ω - B n t ω)) =
            B m t ω - B 0 t ω := by
          simpa using Finset.sum_range_sub (fun n ↦ B n t ω) m
        rw [htel]
        have hAm : stoppedProcess A (τ m) t ω = A t ω := stoppedProcess_eq_of_le hm
        have hBm : stoppedProcess A (τ m) t ω = B m t ω := hval m t
        rw [← hBm, hAm]
        ring
      have hconst : (fun N : ℕ ↦ indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
          if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)) =ᶠ[atTop]
          fun _ ↦ A t ω := by
        filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
        exact hstable N hN
      have hlimit : Tendsto (fun N : ℕ ↦ indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
          if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)) atTop (𝓝 (A t ω)) :=
        tendsto_const_nhds.congr' hconst.symm
      have hAbar : Abar t ω = A t ω := by simp [Abar, hGω]
      rw [hAbar]
      exact hlimit
    · have hzero : (fun N : ℕ ↦ indG t ω * (B 0 t ω + ∑ n ∈ Finset.range N,
          if τ n ω < (t : WithTop ℝ≥0) then B (n + 1) t ω - B n t ω else 0)) = fun _ ↦ (0 : ℝ) := by
        funext N
        simp [indG, hGω]
      have hAbar : Abar t ω = 0 := by simp [Abar, hGω]
      rw [hAbar, hzero]
      exact tendsto_const_nhds
  have hAbar_pred : IsStronglyPredictable 𝓕 Abar := by
    have h := stronglyMeasurable_of_tendsto atTop (fun N ↦ hC N) hlim
    exact h
  refine ⟨Abar, hAbar_pred, ?_⟩
  filter_upwards [hGae] with ω hω t
  simp [Abar, hω]

/-! ### Sub-martingales and canonical decompositions -/

omit [𝓕.IsRightContinuous] in
/-- The centered process associated with a sub-martingale is a sub-martingale. -/
private lemma submartingale_sub_initial {S : ℝ≥0 → Ω → ℝ} (hS : Submartingale S 𝓕 P) :
    Submartingale (fun t ω ↦ S t ω - S 0 ω) 𝓕 P := by
  have hconst : Martingale (fun _ : ℝ≥0 => S 0) 𝓕 P :=
    martingale_const_fun 𝓕 P (hS.stronglyAdapted 0) (hS.integrable 0)
  exact hS.sub_martingale hconst

omit [𝓕.IsRightContinuous] in
/-- A sub-martingale is a local sub-martingale. -/
private lemma isLocalSubmartingale_of_submartingale {S : ℝ≥0 → Ω → ℝ}
    (hS : Submartingale S 𝓕 P) : IsLocalSubmartingale 𝓕 P S := by
  refine ⟨fun t ↦ (hS.stronglyAdapted t).measurable, fun _ _ ↦ ⊤,
    isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ?_⟩
  simp only [stoppedProcess_const_top]
  exact submartingale_sub_initial hS

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Transport a canonical decomposition along indistinguishability. -/
private lemma isSpecialSemimartingaleDecomposition_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y M A : ℝ≥0 → Ω → ℝ} (h : IsSpecialSemimartingaleDecomposition 𝓕 P X M A)
    (hXY : Indistinguishable P X Y) :
    IsSpecialSemimartingaleDecomposition 𝓕 P Y M A := by
  have hadapted : Adapted 𝓕 Y := by
    intro t
    have hXt : StronglyMeasurable[𝓕 t] (X t) := h.adapted.stronglyAdapted t
    exact (stronglyMeasurable_of_ae_eq h𝓕 hXt (hXY.mono fun ω hω ↦ hω t)).measurable
  exact {
    adapted := hadapted
    isLocalMartingale := h.isLocalMartingale
    isCadlag_martingale := h.isCadlag_martingale
    adapted_variation := h.adapted_variation
    isCadlag_variation := h.isCadlag_variation
    zero_variation := h.zero_variation
    hasLocallyFiniteVariation := h.hasLocallyFiniteVariation
    indistinguishable := hXY.symm.trans h.indistinguishable
    isPredictableProcess := h.isPredictableProcess
    hasLocallyIntegrableVariation := h.hasLocallyIntegrableVariation }

/-- Stopping a canonical decomposition at an optional time gives a canonical decomposition of the
stopped process. -/
private lemma isSpecialSemimartingaleDecomposition_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X M A : ℝ≥0 → Ω → ℝ} (hdec : IsSpecialSemimartingaleDecomposition 𝓕 P X M A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsSpecialSemimartingaleDecomposition 𝓕 P (stoppedProcess X τ) (stoppedProcess M τ)
      (stoppedProcess A τ) := by
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := hdec.isCadlag_martingale
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := hdec.isCadlag_variation
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hMcad.mono fun ω hω ↦ hω.isRightContinuous
  have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω :=
    hAcad.mono fun ω hω ↦ hω.isRightContinuous
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [hMcad, hAcad, hdec.indistinguishable] with ω hM hA hX
    have hfun : (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω := funext fun t ↦ hX t
    rw [hfun]
    exact hM.fun_add hA
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω :=
    hXcad.mono fun ω hω ↦ hω.isRightContinuous
  have hXstopAd : Adapted 𝓕 (stoppedProcess X τ) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 hdec.adapted.stronglyAdapted hXrc hτ).adapted
  have hAstopAd : Adapted 𝓕 (stoppedProcess A τ) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 hdec.adapted_variation.stronglyAdapted hArc hτ).adapted
  refine ⟨{
    adapted := hXstopAd
    isLocalMartingale := isLocalMartingale_stoppedProcess h𝓕 hdec.isLocalMartingale hMrc hτ
    isCadlag_martingale := by
      filter_upwards [hMcad] with ω hω
      exact isCadlag_stoppedPath hω
    adapted_variation := hAstopAd
    isCadlag_variation := by
      filter_upwards [hAcad] with ω hω
      exact isCadlag_stoppedPath hω
    zero_variation := by
      filter_upwards [hdec.zero_variation] with ω h0
      simpa only [stoppedProcess_zero_time] using h0
    hasLocallyFiniteVariation := hasLocallyFiniteVariation_stoppedProcess hdec.hasLocallyFiniteVariation
    indistinguishable := by
      refine (indistinguishable_stoppedProcess hdec.indistinguishable τ).trans ?_
      filter_upwards [] with ω t
      rfl }, isPredictableProcess_stoppedProcess hdec.isPredictableProcess hτ,
    hasLocallyIntegrableVariation_stoppedProcess hdec.hasLocallyIntegrableVariation⟩

omit [IsProbabilityMeasure P] in
/-- If `σ ≤ τ` almost surely, then stopping `X^τ` at `σ` gives `X^σ`. -/
private lemma indistinguishable_stoppedProcess_stoppedProcess_of_ae_le {X : ℝ≥0 → Ω → ℝ}
    {σ τ : Ω → WithTop ℝ≥0} (h : σ ≤ᵐ[P] τ) :
    Indistinguishable P (stoppedProcess (stoppedProcess X τ) σ) (stoppedProcess X σ) := by
  filter_upwards [h] with ω hω t
  rw [stoppedProcess_stoppedProcess]
  exact stoppedProcess_congr_time (by rw [Pi.inf_apply, min_eq_left hω]) t

/-- If `X` is adapted and every `X^{τ n}` along a localizing sequence is a special semi-martingale,
then `X` is a special semi-martingale. -/
public theorem isSpecialSemimartingale_of_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, IsSpecialSemimartingale 𝓕 P (stoppedProcess X (τ n))) :
    IsSpecialSemimartingale 𝓕 P X := by
  classical
  have h' : ∀ n, ∃ M A : ℝ≥0 → Ω → ℝ,
      IsSpecialSemimartingaleDecomposition 𝓕 P (stoppedProcess X (τ n)) M A := h
  choose M A hMA using h'
  have hmono : ∀ n, τ n ≤ᵐ[P] τ (n + 1) := fun n ↦
    hτ.mono.mono fun ω hω ↦ hω (Nat.le_succ n)
  have hDec_step : ∀ n, IsSpecialSemimartingaleDecomposition 𝓕 P (stoppedProcess X (τ n))
      (stoppedProcess (M (n + 1)) (τ n)) (stoppedProcess (A (n + 1)) (τ n)) := by
    intro n
    have hdec0 := isSpecialSemimartingaleDecomposition_stoppedProcess h𝓕 (hMA (n + 1))
      (hτ.isStoppingTime n)
    have hind : Indistinguishable P (stoppedProcess (stoppedProcess X (τ (n + 1))) (τ n))
        (stoppedProcess X (τ n)) :=
      indistinguishable_stoppedProcess_stoppedProcess_of_ae_le (hmono n)
    exact isSpecialSemimartingaleDecomposition_of_indistinguishable h𝓕 hdec0 hind
  have hstep_M : ∀ n, Indistinguishable P (M n) (stoppedProcess (M (n + 1)) (τ n)) :=
    fun n ↦ ((isSpecialSemimartingale_iff_and_unique h𝓕).2 (M n) (A n)
      (stoppedProcess (M (n + 1)) (τ n)) (stoppedProcess (A (n + 1)) (τ n))
      (hMA n) (hDec_step n)).1
  have hstep_A : ∀ n, Indistinguishable P (A n) (stoppedProcess (A (n + 1)) (τ n)) :=
    fun n ↦ ((isSpecialSemimartingale_iff_and_unique h𝓕).2 (M n) (A n)
      (stoppedProcess (M (n + 1)) (τ n)) (stoppedProcess (A (n + 1)) (τ n))
      (hMA n) (hDec_step n)).2
  have hDec_same : ∀ n, IsSpecialSemimartingaleDecomposition 𝓕 P (stoppedProcess X (τ n))
      (stoppedProcess (M n) (τ n)) (stoppedProcess (A n) (τ n)) := by
    intro n
    have hdec0 := isSpecialSemimartingaleDecomposition_stoppedProcess h𝓕 (hMA n)
      (hτ.isStoppingTime n)
    have hind : Indistinguishable P (stoppedProcess (stoppedProcess X (τ n)) (τ n))
        (stoppedProcess X (τ n)) := by
      filter_upwards [] with ω t
      rw [stoppedProcess_stoppedProcess_of_le_right (le_refl (τ n))]
    exact isSpecialSemimartingaleDecomposition_of_indistinguishable h𝓕 hdec0 hind
  have hM_idem : ∀ n, Indistinguishable P (M n) (stoppedProcess (M n) (τ n)) :=
    fun n ↦ ((isSpecialSemimartingale_iff_and_unique h𝓕).2 (M n) (A n)
      (stoppedProcess (M n) (τ n)) (stoppedProcess (A n) (τ n))
      (hMA n) (hDec_same n)).1
  have hA_idem : ∀ n, Indistinguishable P (A n) (stoppedProcess (A n) (τ n)) :=
    fun n ↦ ((isSpecialSemimartingale_iff_and_unique h𝓕).2 (M n) (A n)
      (stoppedProcess (M n) (τ n)) (stoppedProcess (A n) (τ n))
      (hMA n) (hDec_same n)).2
  have hcons_M : ∀ n, Indistinguishable P (stoppedProcess (M n) (τ n))
      (stoppedProcess (M (n + 1)) (τ n)) :=
    fun n ↦ (hM_idem n).symm.trans (hstep_M n)
  have hcons_A : ∀ n, Indistinguishable P (stoppedProcess (A n) (τ n))
      (stoppedProcess (A (n + 1)) (τ n)) :=
    fun n ↦ (hA_idem n).symm.trans (hstep_A n)
  obtain ⟨Mglue, hMstop_glue, hMval, hMad_glue, -, hMrc_glue⟩ :=
    exists_glue h𝓕 hτ hcons_M
  obtain ⟨Aglue, hAstop_glue, hAval, hAad_glue, -, hArc_glue⟩ :=
    exists_glue h𝓕 hτ hcons_A
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Mglue t ω :=
    hMrc_glue fun n ↦ (hMA n).isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
  have hMloc : IsLocalMartingale 𝓕 P Mglue :=
    (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hMrc hτ).2 fun n ↦ by
      have hind : Indistinguishable P (M n) (stoppedProcess Mglue (τ n)) :=
        ((hMstop_glue n).trans (hM_idem n).symm).symm
      exact IsLocalMartingale.congr_indistinguishable h𝓕 (hMA n).isLocalMartingale hind
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Mglue t ω :=
    ae_isCadlag_of_isLocalMartingale hMloc hMrc
  have hA_stop_indist : ∀ n, Indistinguishable P (stoppedProcess Aglue (τ n)) (A n) :=
    fun n ↦ (hAstop_glue n).trans (hA_idem n).symm
  have hAad : Adapted 𝓕 Aglue :=
    (hAad_glue fun n ↦ (hMA n).adapted_variation.stronglyAdapted).adapted
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Aglue t ω := by
    refine ae_isCadlag_of_forall_stoppedProcess hτ fun n ↦ ?_
    filter_upwards [(hMA n).isCadlag_variation, hA_stop_indist n] with ω hω hind
    have hfun : (fun t ↦ stoppedProcess Aglue (τ n) t ω) = fun t ↦ A n t ω :=
      funext fun t ↦ hind t
    rw [hfun]
    exact hω
  have hApred : IsPredictableProcess 𝓕 P Aglue :=
    isPredictableProcess_of_forall_stoppedProcess h𝓕 hτ fun n ↦
      isPredictableProcess_of_indistinguishable (hMA n).isPredictableProcess
        (hA_stop_indist n).symm
  have hAfv : HasLocallyFiniteVariation P Aglue :=
    hasLocallyFiniteVariation_of_forall_stoppedProcess hτ fun n ↦
      hasLocallyFiniteVariation_of_indistinguishable (hMA n).hasLocallyFiniteVariation
        (hA_stop_indist n).symm
  have hAliv : HasLocallyIntegrableVariation 𝓕 P Aglue :=
    hasLocallyIntegrableVariation_of_isPredictableProcess h𝓕 hApred hAcad hAfv
  have hA0 : ∀ᵐ ω ∂P, Aglue 0 ω = 0 := by
    filter_upwards [hAval, (hMA 0).zero_variation] with ω hval h0
    have hle : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ 0 ω := by
      cases hτ0 : τ 0 ω with
      | top => exact le_top
      | coe c => exact WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ c)
    calc Aglue 0 ω = A 0 0 ω := hval 0 0 hle
      _ = 0 := h0
  have hXMA : Indistinguishable P X (fun t ω ↦ Mglue t ω + Aglue t ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ n, ∀ t, stoppedProcess X (τ n) t ω = M n t ω + A n t ω :=
      ae_all_iff.2 fun n ↦ (hMA n).indistinguishable
    filter_upwards [hall, hMval, hAval, hτ.tendsto_top] with ω hdec hMv hAv htop t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (t : ℝ≥0)))).exists
    have hle : (t : WithTop ℝ≥0) ≤ τ n ω := le_of_lt hn
    rw [show X t ω = stoppedProcess X (τ n) t ω from (stoppedProcess_eq_of_le hle).symm,
      hdec n t, hMv n t hle, hAv n t hle]
  exact ⟨Mglue, Aglue, {
    adapted := hX
    isLocalMartingale := hMloc
    isCadlag_martingale := hMcad
    adapted_variation := hAad
    isCadlag_variation := hAcad
    zero_variation := hA0
    hasLocallyFiniteVariation := hAfv
    indistinguishable := hXMA
    isPredictableProcess := hApred
    hasLocallyIntegrableVariation := hAliv }⟩

/-- A quasi-martingale is a special semi-martingale (Rao's decomposition and Doob–Meyer). -/
private lemma isSpecialSemimartingale_of_isQuasimartingale (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsQuasimartingale 𝓕 P X) :
    IsSpecialSemimartingale 𝓕 P X := by
  obtain ⟨Y, Z, ⟨hY, hYc⟩, ⟨hZ, hZc⟩, hYZ⟩ :=
    (isQuasimartingale_iff_exists_supermartingale_sub h𝓕).1 hX
  have hYneg_loc : IsLocalSubmartingale 𝓕 P (fun t ω ↦ -Y t ω) :=
    isLocalSubmartingale_of_submartingale hY.neg
  have hYneg_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ -Y t ω := by
    filter_upwards [hYc] with ω hω
    simpa [Function.comp_def] using hω.1.isRightContinuous.continuous_comp continuous_neg
  obtain ⟨M1, A1, hdec1, -⟩ :=
    isSpecialSemimartingale_of_isLocalSubmartingale h𝓕 hYneg_loc hYneg_rc
  have hZneg_loc : IsLocalSubmartingale 𝓕 P (fun t ω ↦ -Z t ω) :=
    isLocalSubmartingale_of_submartingale hZ.neg
  have hZneg_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ -Z t ω := by
    filter_upwards [hZc] with ω hω
    simpa [Function.comp_def] using hω.1.isRightContinuous.continuous_comp continuous_neg
  obtain ⟨M2, A2, hdec2, -⟩ :=
    isSpecialSemimartingale_of_isLocalSubmartingale h𝓕 hZneg_loc hZneg_rc
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ M2 t ω - M1 t ω
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ A2 t ω - A1 t ω
  have hM1rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M1 t ω :=
    hdec1.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
  have hM2rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M2 t ω :=
    hdec2.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
  have hMloc : IsLocalMartingale 𝓕 P M :=
    IsLocalMartingale.sub h𝓕 hdec2.isLocalMartingale hdec1.isLocalMartingale hM2rc hM1rc
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    filter_upwards [hdec2.isCadlag_martingale, hdec1.isCadlag_martingale] with ω h2 h1
    exact h2.fun_sub h1
  have hAad : Adapted 𝓕 A := by
    intro t
    exact (hdec2.adapted_variation t).sub (hdec1.adapted_variation t)
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := by
    filter_upwards [hdec2.isCadlag_variation, hdec1.isCadlag_variation] with ω h2 h1
    exact h2.fun_sub h1
  have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 := by
    filter_upwards [hdec2.zero_variation, hdec1.zero_variation] with ω h2 h1
    simp [A, h2, h1]
  have hAfv : HasLocallyFiniteVariation P A :=
    hasLocallyFiniteVariation_sub hdec2.hasLocallyFiniteVariation hdec1.hasLocallyFiniteVariation
  have hApred : IsPredictableProcess 𝓕 P A :=
    isPredictableProcess_sub hdec2.isPredictableProcess hdec1.isPredictableProcess
  have hAliv : HasLocallyIntegrableVariation 𝓕 P A :=
    hasLocallyIntegrableVariation_of_isPredictableProcess h𝓕 hApred hAcad hAfv
  have hXMA : Indistinguishable P X (fun t ω ↦ M t ω + A t ω) := by
    filter_upwards [hYZ, hdec1.indistinguishable, hdec2.indistinguishable] with ω hYZω h1 h2 t
    have hYZt := hYZω t
    have h1t := h1 t
    have h2t := h2 t
    dsimp only [M, A]
    linarith
  exact ⟨M, A, {
    adapted := hX.adapted
    isLocalMartingale := hMloc
    isCadlag_martingale := hMcad
    adapted_variation := hAad
    isCadlag_variation := hAcad
    zero_variation := hA0
    hasLocallyFiniteVariation := hAfv
    indistinguishable := hXMA
    isPredictableProcess := hApred
    hasLocallyIntegrableVariation := hAliv }⟩

/-- [kallenberg2021], Theorem 20.20 (Rao), equivalence of (i) and (ii): a process is a local
quasi-martingale iff it is a special semi-martingale. -/
theorem isLocalQuasimartingale_iff_isSpecialSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsLocalQuasimartingale 𝓕 P X ↔ IsSpecialSemimartingale 𝓕 P X := by
  constructor
  · rintro ⟨hXad, τ, hτ, hXqm⟩
    have hSpec_stop : ∀ n, IsSpecialSemimartingale 𝓕 P (stoppedProcess X (τ n)) := by
      intro n
      have hSpec_Xn : IsSpecialSemimartingale 𝓕 P
          (fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) :=
        isSpecialSemimartingale_of_isQuasimartingale h𝓕 (hXqm n)
      obtain ⟨M0, A0, hdec0⟩ := hSpec_Xn
      let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ M0 t ω + X 0 ω
      have hX0ad : Measurable[𝓕 0] (X 0) := hXad 0
      have hconst_lm : IsLocalMartingale 𝓕 P (fun (_ : ℝ≥0) ω ↦ X 0 ω) :=
        isLocalMartingale_const_of_stronglyMeasurable hX0ad.stronglyMeasurable
      have hM0rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M0 t ω :=
        hdec0.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
      have hconst_rc : ∀ᵐ ω ∂P,
          IsRightContinuous fun t ↦ (fun (_ : ℝ≥0) ω ↦ X 0 ω) t ω :=
        .of_forall fun _ ↦ IsRightContinuous.const
      have hMloc : IsLocalMartingale 𝓕 P M :=
        IsLocalMartingale.add h𝓕 hdec0.isLocalMartingale hconst_lm hM0rc hconst_rc
      have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
        filter_upwards [hdec0.isCadlag_martingale] with ω hω
        exact hω.fun_add IsCadlag.const
      have hXstop_ad : Adapted 𝓕 (stoppedProcess X (τ n)) := by
        intro t
        have h1 : Measurable[𝓕 t]
            (fun ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) := (hXqm n).adapted t
        have h2 : Measurable[𝓕 t] (fun ω ↦ X 0 ω) :=
          hX0ad.mono (𝓕.mono zero_le) le_rfl
        have hsum := h1.add h2
        convert hsum using 2
        funext ω
        simp only [Pi.add_apply]
        ring
      refine ⟨M, A0, {
        adapted := hXstop_ad
        isLocalMartingale := hMloc
        isCadlag_martingale := hMcad
        adapted_variation := hdec0.adapted_variation
        isCadlag_variation := hdec0.isCadlag_variation
        zero_variation := hdec0.zero_variation
        hasLocallyFiniteVariation := hdec0.hasLocallyFiniteVariation
        indistinguishable := ?_
        isPredictableProcess := hdec0.isPredictableProcess
        hasLocallyIntegrableVariation := hdec0.hasLocallyIntegrableVariation }⟩
      filter_upwards [hdec0.indistinguishable] with ω hω t
      have h := hω t
      dsimp only [M]
      linarith
    exact isSpecialSemimartingale_of_forall_stoppedProcess h𝓕 hXad hτ hSpec_stop
  · intro hSpec
    obtain ⟨M, A, hdec⟩ := hSpec
    obtain ⟨σ, hσ, hmart⟩ := hdec.isLocalMartingale.exists_localizing
    obtain ⟨τ, hτ, hintA⟩ := hdec.hasLocallyIntegrableVariation.exists_localizing
    let ν : ℕ → Ω → WithTop ℝ≥0 := fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
    let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ n ω) (min (τ n ω) (ν n ω))
    have hρ : IsLocalizingSequence 𝓕 ρ P := hσ.min (hτ.min (isLocalizingSequence_natCast 𝓕 P))
    refine ⟨hdec.adapted, ρ, hρ, fun n ↦ ?_⟩
    let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω
    let B : ℝ≥0 → Ω → ℝ := stoppedProcess A (ρ n)
    have hρσ : ∀ ω, ρ n ω ≤ σ n ω := fun _ ↦ min_le_left _ _
    have hρτ : ∀ ω, ρ n ω ≤ τ n ω := fun _ ↦ (min_le_right _ _).trans (min_le_left _ _)
    have hρn : ∀ ω, ρ n ω ≤ ν n ω := fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)
    have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
      hdec.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
    have hN_mart : Martingale N 𝓕 P :=
      martingale_stoppedProcess_sub_initial_of_le h𝓕 hMrc (hmart n) (hρ.isStoppingTime n) hρσ
    have hN_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := by
      filter_upwards [hMrc] with ω hω
      exact (isRightContinuous_stoppedProcess hω (ρ n)).fun_sub IsRightContinuous.const
    have hN_bound : ⨆ t, eLpNorm (N t) 1 P < ∞ := by
      have hbound_le : ∀ t : ℝ≥0, eLpNorm (N t) 1 P ≤ eLpNorm (N (n : ℝ≥0)) 1 P := by
        intro t
        rcases le_total t (n : ℝ≥0) with htn | hnt
        · have hcond := hN_mart.condExp_ae_eq htn
          calc eLpNorm (N t) 1 P = eLpNorm (P[N (n : ℝ≥0) | 𝓕 t]) 1 P := by
                rw [eLpNorm_congr_ae hcond.symm]
            _ ≤ eLpNorm (N (n : ℝ≥0)) 1 P :=
                eLpNorm_condExp_le_eLpNorm (μ := P) (m := 𝓕 t) (N (n : ℝ≥0)) (le_refl 1)
        · have hstop_eq : stoppedProcess M (ρ n) t = stoppedProcess M (ρ n) (n : ℝ≥0) := by
            funext ω
            simp only [stoppedProcess]
            have h1 : min (t : WithTop ℝ≥0) (ρ n ω) = ρ n ω :=
              min_eq_right ((hρn ω).trans (WithTop.coe_le_coe.2 hnt))
            have h2 : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ n ω) = ρ n ω := min_eq_right (hρn ω)
            rw [h1, h2]
          have heq : N t = N (n : ℝ≥0) := by
            simp only [N, hstop_eq]
          rw [heq]
      have hN_int : Integrable (N (n : ℝ≥0)) P := hN_mart.integrable (n : ℝ≥0)
      have hN_lt_top : eLpNorm (N (n : ℝ≥0)) 1 P < ∞ :=
        (memLp_one_iff_integrable.2 hN_int).eLpNorm_lt_top
      calc (⨆ t, eLpNorm (N t) 1 P) ≤ eLpNorm (N (n : ℝ≥0)) 1 P := iSup_le hbound_le
        _ < ∞ := hN_lt_top
    have hAad : Adapted 𝓕 A := hdec.adapted_variation
    have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω :=
      hdec.isCadlag_variation.mono fun ω hω ↦ hω.isRightContinuous
    have hBad : Adapted 𝓕 B :=
      (stronglyAdapted_stoppedProcess_of_rc h𝓕 hAad.stronglyAdapted hArc
        (hρ.isStoppingTime n)).adapted
    have hBrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ B t ω := by
      filter_upwards [hArc] with ω hω
      exact isRightContinuous_stoppedProcess hω (ρ n)
    have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
      filter_upwards [hdec.zero_variation] with ω hω
      simpa only [B, stoppedProcess_zero_time] using hω
    have hBvar : ∫⁻ ω, eVariationOn (fun t ↦ B t ω) Set.univ ∂P < ∞ := by
      calc ∫⁻ ω, eVariationOn (fun t ↦ B t ω) Set.univ ∂P
          ≤ ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            exact eVariationOn_stoppedProcess_mono (A := A) (ω := ω) (σ := ρ n) (τ := τ n) (hρτ ω)
        _ < ∞ := hintA n
    have hQsum : IsQuasimartingale 𝓕 P (fun t ω ↦ N t ω + B t ω) :=
      isQuasimartingale_add hN_mart hN_rc hN_bound hBad hBrc hB0 hBvar
    have hInd : Indistinguishable P (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω)
        (fun t ω ↦ N t ω + B t ω) := by
      filter_upwards [hdec.indistinguishable, hdec.zero_variation] with ω hXω hA0 t
      dsimp only [N, B, stoppedProcess]
      set s : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
      have hsX : X s ω = M s ω + A s ω := hXω s
      have h0X : X 0 ω = M 0 ω + A 0 ω := hXω 0
      rw [hsX, h0X, hA0]
      ring
    exact isQuasimartingale_of_indistinguishable h𝓕 hInd.symm hQsum
