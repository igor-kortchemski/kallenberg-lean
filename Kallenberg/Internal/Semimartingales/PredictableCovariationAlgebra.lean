/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.PathVariation

/-! # Algebra of the predictable covariation: polarization, bilinearity, centering, stopping

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Predictability, cadlag paths and localization helpers -/

omit [𝓕.IsRightContinuous] in
/-- For an optional time `τ` and an event `A` of `𝓕_τ`, the trace of `A` on `{τ < t}` belongs to
`𝓕 t`. -/
private lemma measurableSet_lt_inter_of_ambientSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < (t : WithTop ℝ≥0)}) := by
  have hset : A ∩ {ω | τ ω < (t : WithTop ℝ≥0)} =
      ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) < t},
        (A ∩ {ω | τ ω ≤ ((q.1 : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hωA, hωlt⟩
      cases hτω : τ ω with
      | top => rw [hτω] at hωlt; exact absurd hωlt (not_lt_of_ge le_top)
      | coe r =>
        rw [hτω] at hωlt
        have hrt : r < t := WithTop.coe_lt_coe.1 hωlt
        obtain ⟨q, hrq, hqt⟩ := exists_nnrat_between hrt
        refine ⟨⟨q, hqt⟩, hωA, ?_⟩
        exact WithTop.coe_le_coe.2 hrq.le
    · rintro ⟨⟨q, hqt⟩, hωA, hωq⟩
      exact ⟨hωA, lt_of_le_of_lt hωq (WithTop.coe_lt_coe.2 hqt)⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q => 𝓕.mono q.2.le _ (hA.2 (q.1 : ℝ≥0))

/-- Left-continuity of a constant times the indicator of `(τ, ∞)`. -/
private lemma isLeftContinuous_mul_indicator_Ioi {τ : Ω → WithTop ℝ≥0} (c : Ω → ℝ) (ω : Ω) :
    IsLeftContinuous fun t : ℝ≥0 => c ω * (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
  intro a
  cases hτω : τ ω with
  | top =>
    have hval : ∀ t : ℝ≥0,
        c ω * (if (⊤ : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
      intro t
      have hnot : ¬ (⊤ : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := not_lt_of_ge le_top
      rw [ite_eq_right hnot]
      ring
    have htend : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] a)
        (𝓝 (c ω * (if (⊤ : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
      rw [hval a]
      exact tendsto_const_nhds
    refine htend.congr' ?_
    filter_upwards with t
    exact (hval t).symm
  | coe r =>
    by_cases hra : r < a
    · have hval_a : c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0) = c ω := by
        rw [ite_eq_left (WithTop.coe_lt_coe.2 hra)]
        ring
      have hmem : {t : ℝ≥0 | r < t} ∈ 𝓝 a := isOpen_Ioi.mem_nhds hra
      have hmem' : {t : ℝ≥0 | (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0)} ∈ 𝓝 a :=
        Filter.mem_of_superset hmem (fun t ht => WithTop.coe_lt_coe.2 ht)
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
        Filter.eventually_iff.mpr (nhdsWithin_le_nhds hmem')
      have htend : Tendsto (fun _ : ℝ≥0 => c ω) (𝓝[<] a)
          (𝓝 (c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
        rw [hval_a]
        exact tendsto_const_nhds
      refine htend.congr' ?_
      filter_upwards [hev] with t ht
      have hval_t : c ω * (if (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = c ω := by
        rw [ite_eq_left ht]
        ring
      exact hval_t.symm
    · have hle : a ≤ r := le_of_not_gt hra
      have hval_a : c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
        have hnot : ¬ (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) := by
          rw [WithTop.coe_lt_coe]; exact hra
        rw [ite_eq_right hnot]
        ring
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, ¬ (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hta : t < a := ht
        have htr : ¬ r < t := not_lt.mpr (le_trans hta.le hle)
        rwa [WithTop.coe_lt_coe]
      have htend : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] a)
          (𝓝 (c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
        rw [hval_a]
        exact tendsto_const_nhds
      refine htend.congr' ?_
      filter_upwards [hev] with t ht
      have hval_t : c ω * (if (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right ht]
        ring
      exact hval_t.symm

omit [𝓕.IsRightContinuous] in
open Classical in
/-- For an optional time `τ` and an event `A` of `𝓕_τ`, the indicator process of `(τ, ∞) ∩ A` is
predictable. -/
private lemma isStronglyPredictable_indicator_lt_of_ambientSpace {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) :
    IsStronglyPredictable 𝓕 (fun t ω =>
      if τ ω < (t : WithTop ℝ≥0) ∧ ω ∈ A then (1 : ℝ) else 0) := by
  classical
  refine Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    have hset := measurableSet_lt_inter_of_ambientSpace hτ hA t
    have hset' : MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0) ∧ ω ∈ A} := by
      convert hset using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_comm
    have hc1 : Measurable[𝓕 t] (fun _ : Ω => (1 : ℝ)) := measurable_const
    have hc0 : Measurable[𝓕 t] (fun _ : Ω => (0 : ℝ)) := measurable_const
    have hmeas : Measurable[𝓕 t] (fun ω =>
        if τ ω < (t : WithTop ℝ≥0) ∧ ω ∈ A then (1 : ℝ) else 0) :=
      Measurable.ite hset' hc1 hc0
    exact hmeas.stronglyMeasurable
  · intro ω
    have hfn : (fun t : ℝ≥0 =>
        if τ ω < (t : WithTop ℝ≥0) ∧ ω ∈ A then (1 : ℝ) else 0) =
        fun t : ℝ≥0 => (if ω ∈ A then (1 : ℝ) else 0) *
          (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      funext t
      by_cases hAω : ω ∈ A <;> by_cases h : τ ω < (t : WithTop ℝ≥0) <;> simp_all
    rw [hfn]
    exact isLeftContinuous_mul_indicator_Ioi (fun ω => if ω ∈ A then (1 : ℝ) else 0) ω

omit [𝓕.IsRightContinuous] in
/-- Multiplying the indicator of `(τ, ∞)` by a variable measurable for `𝓕_τ` gives a predictable
process. -/
private lemma isStronglyPredictable_indicator_lt_of_measurable_ambientSpace {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {η : Ω → ℝ} (hη : Measurable[hτ.ambientSpace] η) :
    IsStronglyPredictable 𝓕 (fun t ω => if τ ω < (t : WithTop ℝ≥0) then η ω else 0) := by
  classical
  let F : ℝ≥0 → Ω → ℝ := fun t ω => if τ ω < (t : WithTop ℝ≥0) then η ω else 0
  have hmeas : Measurable[𝓕.predictable] (Function.uncurry F) := by
    intro B hB
    let A : Set Ω := η ⁻¹' B
    have hA : MeasurableSet[hτ.ambientSpace] A := hη hB
    have hInd := isStronglyPredictable_indicator_lt_of_ambientSpace hτ hA
    have hS : MeasurableSet[𝓕.predictable]
        {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
      have h := hInd.measurable (measurableSet_singleton (1 : ℝ))
      convert h using 1
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      by_cases h : τ ω < (t : WithTop ℝ≥0) ∧ ω ∈ A
      · rw [ite_eq_left h]
        simp_all
      · rw [ite_eq_right h]
        simp_all
    have hJ1 := isStronglyPredictable_indicator_lt_of_ambientSpace hτ
      (A := Set.univ) MeasurableSet.univ
    have hlt : MeasurableSet[𝓕.predictable]
        {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
      have h := hJ1.measurable (measurableSet_singleton (1 : ℝ))
      convert h using 1
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_univ, and_true]
      by_cases h : τ ω < (t : WithTop ℝ≥0)
      · rw [ite_eq_left h]
        simp_all
      · rw [ite_eq_right h]
        simp_all
    have hGt : MeasurableSet[𝓕.predictable]
        {p : ℝ≥0 × Ω | ¬ τ p.2 < (p.1 : WithTop ℝ≥0)} := hlt.compl
    have hpre : (Function.uncurry F) ⁻¹' B =
        (if (0 : ℝ) ∈ B then {p : ℝ≥0 × Ω | ¬ τ p.2 < (p.1 : WithTop ℝ≥0)} else ∅) ∪
          {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, F, Set.mem_union,
        Set.mem_ofPred_eq, A]
      by_cases h0 : (0 : ℝ) ∈ B <;> by_cases h : τ ω < (t : WithTop ℝ≥0) <;> simp_all
    rw [hpre]
    by_cases h0 : (0 : ℝ) ∈ B
    · rw [ite_eq_left h0]
      exact hGt.union hS
    · rw [ite_eq_right h0]
      simpa only [Set.empty_union] using hS
  exact hmeas.stronglyMeasurable

/-- The variation of a difference is at most the sum of the variations. -/
private lemma eVariationOn_sub_le (x y : ℝ≥0 → ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun t => x t - y t) s ≤ eVariationOn x s + eVariationOn y s := by
  have h := eVariationOn_add_le x (fun t => -y t) s
  have hneg : eVariationOn (fun t => -y t) s = eVariationOn y s := by
    change eVariationOn (-y) s = eVariationOn y s
    exact Kallenberg.Internal.Measure.eVariationOn_neg y s
  have hsubeq : (fun t : ℝ≥0 => x t - y t) = fun t => x t + -y t := by
    funext t
    ring
  calc eVariationOn (fun t => x t - y t) s = eVariationOn (fun t => x t + -y t) s := by
        rw [hsubeq]
    _ ≤ eVariationOn x s + eVariationOn (fun t => -y t) s := h
    _ = eVariationOn x s + eVariationOn y s := by rw [hneg]

/-- Stopping a local `L²`-martingale at an optional time gives a local `L²`-martingale. -/
private lemma isLocalL2Martingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalL2Martingale 𝓕 P (stoppedProcess M τ) := by
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.2.1
  obtain ⟨σ, hσ, hσL2⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_stoppedProcess_of_rc h𝓕 hM.stronglyAdapted
      (hMcad.mono fun ω hω => hω.isRightContinuous) hτ, σ, hσ, fun n => ?_⟩
  have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hσL2 n) hτ
  have heq : stoppedProcess (stoppedProcess M (σ n)) τ =
      stoppedProcess (stoppedProcess M τ) (σ n) := by
    rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]
  rw [heq] at h
  exact h

/-- Step for [kallenberg2021], Proposition 20.1 (iv): for local `L²`-martingales `M` and `N`, an
optional time `τ` and a variable `ξ` measurable for `𝓕_τ`, `ξ (V - V^τ)` is a predictable
covariation of `ξ (M - M^τ)` and `N`. -/
theorem isPredictableCovariation_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N)
    (hV : IsPredictableCovariation 𝓕 P M N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsPredictableCovariation 𝓕 P
      (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) N
      (fun t ω ↦ ξ ω * (V t ω - stoppedProcess V τ t ω)) := by
  have hMdata := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).1
  have hNdata := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hN hN).1
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := hMdata.2.1
  have hNlm : IsLocalMartingale 𝓕 P N := hNdata.1
  have hNcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω := hNdata.2.1
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hMcad.mono fun ω hω => hω.isRightContinuous
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω :=
    hNcad.mono fun ω hω => hω.isRightContinuous
  let A : ℝ≥0 → Ω → ℝ := fun t ω => ξ ω * (V t ω - stoppedProcess V τ t ω)
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (ξ ω * (M t ω - stoppedProcess M τ t ω)) * N t ω
  change IsSignedCompensator 𝓕 P X A
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [hMcad, hNcad] with ω hMω hNω
    have hstopM : IsCadlag fun t : ℝ≥0 ↦ stoppedProcess M τ t ω := isCadlag_stoppedPath hMω
    have hdiff : IsCadlag fun t : ℝ≥0 ↦ M t ω - stoppedProcess M τ t ω := hMω.fun_sub hstopM
    have hscale : IsCadlag fun t : ℝ≥0 ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
      convert hdiff.const_smul (ξ ω) using 1
    have hmul := hscale.mul hNω
    convert hmul using 1
  have hApred : IsPredictableProcess 𝓕 P A := by
    obtain ⟨V', hV'pred, hVV'⟩ := hV.isPredictableProcess
    let A' : ℝ≥0 → Ω → ℝ := fun t ω => ξ ω * (V' t ω - stoppedProcess V' τ t ω)
    have hA' : IsStronglyPredictable 𝓕 A' := by
      have hB : IsStronglyPredictable 𝓕
          (fun t ω => if τ ω < (t : WithTop ℝ≥0) then ξ ω else 0) :=
        isStronglyPredictable_indicator_lt_of_measurable_ambientSpace hτ hξ
      have hV'stop : IsStronglyPredictable 𝓕 (stoppedProcess V' τ) :=
        isStronglyPredictable_stoppedProcess hV'pred hτ
      unfold IsStronglyPredictable at hB hV'pred hV'stop ⊢
      have hdiff : StronglyMeasurable[𝓕.predictable]
          (Function.uncurry V' - Function.uncurry (stoppedProcess V' τ)) :=
        hV'pred.sub hV'stop
      have hprod : StronglyMeasurable[𝓕.predictable]
          ((fun p : ℝ≥0 × Ω => if τ p.2 < (p.1 : WithTop ℝ≥0) then ξ p.2 else 0) *
            (Function.uncurry V' - Function.uncurry (stoppedProcess V' τ))) :=
        hB.mul hdiff
      have hfun : Function.uncurry A' =
          (fun p : ℝ≥0 × Ω => if τ p.2 < (p.1 : WithTop ℝ≥0) then ξ p.2 else 0) *
            (Function.uncurry V' - Function.uncurry (stoppedProcess V' τ)) := by
        funext p
        rcases p with ⟨t, ω⟩
        simp only [Function.uncurry_apply_pair, Pi.mul_apply, Pi.sub_apply, A']
        by_cases h : τ ω < (t : WithTop ℝ≥0)
        · simp only [h, ite_true]
        · simp only [h, ite_false, zero_mul]
          have hle : (t : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt h
          have hstop : stoppedProcess V' τ t ω = V' t ω := stoppedProcess_eq_of_le hle
          rw [hstop, sub_self, mul_zero]
      rw [hfun]
      exact hprod
    refine ⟨A', hA', ?_⟩
    filter_upwards [hVV'] with ω hω t
    simp only [A, A']
    have hstop : stoppedProcess V τ t ω = stoppedProcess V' τ t ω := by
      simp only [stoppedProcess]
      exact hω _
    rw [hω t, hstop]
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := by
    filter_upwards [hV.isCadlag_compensator] with ω hVω
    have hstopV : IsCadlag fun t : ℝ≥0 ↦ stoppedProcess V τ t ω := isCadlag_stoppedPath hVω
    have hdiff : IsCadlag fun t : ℝ≥0 ↦ V t ω - stoppedProcess V τ t ω := hVω.fun_sub hstopV
    have hscale : IsCadlag fun t : ℝ≥0 ↦ ξ ω * (V t ω - stoppedProcess V τ t ω) := by
      convert hdiff.const_smul (ξ ω) using 1
    simpa only [A] using hscale
  have hAzero : ∀ᵐ ω ∂P, A 0 ω = 0 := by
    filter_upwards with ω
    simp only [A, stoppedProcess_zero_time, sub_self, mul_zero]
  have hAvar : HasLocallyIntegrableVariation 𝓕 P A := by
    constructor
    · filter_upwards [hV.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω hVω
      have hstopV : LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ stoppedProcess V τ t ω) Set.univ :=
        locallyBoundedVariationOn_stoppedPath hVω
      have hdiff : LocallyBoundedVariationOn
          (fun t : ℝ≥0 ↦ V t ω - stoppedProcess V τ t ω) Set.univ :=
        locallyBoundedVariationOn_sub hVω hstopV
      simpa [A] using locallyBoundedVariationOn_const_mul hdiff (ξ ω)
    · obtain ⟨σ, hσ, hσint⟩ := hV.hasLocallyIntegrableVariation.exists_localizing
      let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
        σ n ω ⊓ restrictTime τ {ω | (n : ℝ) < |ξ ω|} ω
      have hρ : IsLocalizingSequence 𝓕 ρ P :=
        hσ.min (isLocalizingSequence_restrictTime (P := P) hτ hξ)
      refine ⟨ρ, hρ, fun n => ?_⟩
      have hbound : ∀ ω, eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ ≤
          (ENNReal.ofReal (n : ℝ) * 2) *
            eVariationOn (fun t ↦ stoppedProcess V (σ n) t ω) Set.univ := by
        intro ω
        by_cases hξn : |ξ ω| ≤ (n : ℝ)
        · have hnot : ¬ (n : ℝ) < |ξ ω| := not_lt_of_ge hξn
          have hρ_eq : ρ n ω = σ n ω := by
            simp only [ρ, restrictTime, Set.mem_ofPred_eq, hnot, ite_false, inf_top_eq]
          have hstopA : (fun t : ℝ≥0 ↦ stoppedProcess A (ρ n) t ω) =
              fun t : ℝ≥0 => ξ ω * (stoppedProcess V (σ n) t ω -
                stoppedProcess (stoppedProcess V τ) (σ n) t ω) := by
            funext t
            simp only [A, stoppedProcess, hρ_eq]
          rw [hstopA, eVariationOn_const_mul]
          have hsubvar := eVariationOn_sub_le
            (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω)
            (fun t : ℝ≥0 => stoppedProcess (stoppedProcess V τ) (σ n) t ω) Set.univ
          have hsecond : eVariationOn
              (fun t : ℝ≥0 => stoppedProcess (stoppedProcess V τ) (σ n) t ω) Set.univ ≤
              eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω) Set.univ := by
            have heq : (fun t : ℝ≥0 => stoppedProcess (stoppedProcess V τ) (σ n) t ω) =
                fun t : ℝ≥0 => stoppedProcess V (σ n ⊓ τ) t ω := by
              funext t
              simp only [stoppedProcess_stoppedProcess]
            rw [heq]
            exact eVariationOn_stoppedProcess_mono (A := V) (ω := ω) (σ := σ n ⊓ τ) (τ := σ n)
              (min_le_left _ _)
          have hξnorm : ‖ξ ω‖ₑ ≤ ENNReal.ofReal (n : ℝ) := by
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hξn
          calc ‖ξ ω‖ₑ * eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω -
                stoppedProcess (stoppedProcess V τ) (σ n) t ω) Set.univ
              ≤ ENNReal.ofReal (n : ℝ) * (
                  eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω) Set.univ +
                    eVariationOn (fun t : ℝ≥0 => stoppedProcess (stoppedProcess V τ) (σ n) t ω) Set.univ) :=
                mul_le_mul' hξnorm hsubvar
            _ ≤ ENNReal.ofReal (n : ℝ) * (
                  eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω) Set.univ +
                    eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω) Set.univ) := by
                gcongr
            _ = (ENNReal.ofReal (n : ℝ) * 2) *
                  eVariationOn (fun t : ℝ≥0 => stoppedProcess V (σ n) t ω) Set.univ := by
                ring
        · have hgt : (n : ℝ) < |ξ ω| := lt_of_not_ge hξn
          have hleτ : ρ n ω ≤ τ ω := by
            simp only [ρ, restrictTime, Set.mem_ofPred_eq, hgt, ite_true]
            exact inf_le_right
          have hzero : (fun t : ℝ≥0 ↦ stoppedProcess A (ρ n) t ω) = fun _ => 0 := by
            funext t
            let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
            have hs_le : (s : WithTop ℝ≥0) ≤ τ ω := by
              rw [show s = _ from rfl, coe_untopA_min]
              exact (min_le_right _ _).trans hleτ
            have hstopeq : stoppedProcess V τ s ω = V s ω := stoppedProcess_eq_of_le hs_le
            change ξ ω * (V s ω - stoppedProcess V τ s ω) = 0
            rw [hstopeq, sub_self, mul_zero]
          rw [hzero, eVariationOn_const]
          exact zero_le
      calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (n : ℝ) * 2) *
              eVariationOn (fun t ↦ stoppedProcess V (σ n) t ω) Set.univ ∂P :=
            lintegral_mono hbound
        _ = (ENNReal.ofReal (n : ℝ) * 2) *
              ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess V (σ n) t ω) Set.univ ∂P :=
            lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)).ne
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)) (hσint n)
  have hLlm : IsLocalMartingale 𝓕 P (fun t ω ↦ M t ω * N t ω - V t ω) := hV.isLocalMartingale
  have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - V t ω := by
    filter_upwards [hV.isCadlag, hV.isCadlag_compensator] with ω hMNω hVω
    exact hMNω.isRightContinuous.fun_sub hVω.isRightContinuous
  obtain ⟨⟨M', hM'ad, hM'rc, hMM'⟩, -⟩ :=
    Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable h𝓕
      hM.stronglyAdapted.adapted hMrc
  have hM'strong : StronglyAdapted 𝓕 M' := fun t => (hM'ad t).stronglyMeasurable
  have hM'prog : IsStronglyProgressive 𝓕 M' :=
    isStronglyProgressive_of_isRightContinuous hM'strong hM'rc
  have hM'meas : Measurable[hτ.ambientSpace] (stoppedValue M' τ) :=
    (measurable_stoppedValue hM'prog hτ).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
  let η : Ω → ℝ := fun ω => ξ ω * stoppedValue M' τ ω
  have hη : Measurable[hτ.ambientSpace] η := hξ.mul hM'meas
  have hterm1 : IsLocalMartingale 𝓕 P
      (fun t ω => ξ ω * ((M t ω * N t ω - V t ω) - stoppedProcess (fun s ω ↦ M s ω * N s ω - V s ω) τ t ω)) :=
    isLocalMartingale_mul_sub_stoppedProcess h𝓕 hLlm hLrc hτ hξ
  have hterm2 : IsLocalMartingale 𝓕 P
      (fun t ω => η ω * (N t ω - stoppedProcess N τ t ω)) :=
    isLocalMartingale_mul_sub_stoppedProcess h𝓕 hNlm hNrc hτ hη
  have hrc1 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      ξ ω * ((M t ω * N t ω - V t ω) - stoppedProcess (fun s ω ↦ M s ω * N s ω - V s ω) τ t ω) := by
    filter_upwards [hLrc] with ω hω
    exact (hω.fun_sub (isRightContinuous_stoppedProcess hω τ)).fun_continuous_comp
      (continuous_const.mul continuous_id)
  have hrc2 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ η ω * (N t ω - stoppedProcess N τ t ω) := by
    filter_upwards [hNrc] with ω hω
    exact (hω.fun_sub (isRightContinuous_stoppedProcess hω τ)).fun_continuous_comp
      (continuous_const.mul continuous_id)
  have hsum : IsLocalMartingale 𝓕 P (fun t ω => ξ ω * ((M t ω * N t ω - V t ω) -
        stoppedProcess (fun s ω ↦ M s ω * N s ω - V s ω) τ t ω) -
      η ω * (N t ω - stoppedProcess N τ t ω)) :=
    IsLocalMartingale.sub h𝓕 hterm1 hterm2 hrc1 hrc2
  refine ⟨hXcad, hApred, hAcad, hAzero, hAvar, ?_⟩
  refine IsLocalMartingale.congr_indistinguishable h𝓕 hsum ?_
  filter_upwards [hMM'] with ω hω t
  simp only [X, A, η]
  by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
  · have hMst : stoppedProcess M τ t ω = M t ω := stoppedProcess_eq_of_le ht
    have hNst : stoppedProcess N τ t ω = N t ω := stoppedProcess_eq_of_le ht
    have hVst : stoppedProcess V τ t ω = V t ω := stoppedProcess_eq_of_le ht
    have hLst : stoppedProcess (fun s ω ↦ M s ω * N s ω - V s ω) τ t ω = M t ω * N t ω - V t ω :=
      stoppedProcess_eq_of_le ht
    rw [hMst, hNst, hVst, hLst]
    ring
  · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge ht
    have hmin : min (t : WithTop ℝ≥0) (τ ω) = τ ω := min_eq_right hlt.le
    have hMτ : stoppedProcess M τ t ω = stoppedValue M' τ ω := by
      simp only [stoppedProcess, hmin, stoppedValue]
      exact hω _
    have hNτ : stoppedProcess N τ t ω = stoppedValue N τ ω := by
      simp only [stoppedProcess, hmin, stoppedValue]
    have hVτ : stoppedProcess V τ t ω = stoppedValue V τ ω := by
      simp only [stoppedProcess, hmin, stoppedValue]
    have hMNτ : stoppedProcess (fun s ω ↦ M s ω * N s ω - V s ω) τ t ω =
        M (τ ω).untopA ω * N (τ ω).untopA ω - stoppedValue V τ ω := by
      simp only [stoppedProcess, hmin, stoppedValue]
    have hMτ0 : M (τ ω).untopA ω = M' (τ ω).untopA ω := hω _
    rw [hMτ, hNτ, hVτ, hMNτ, hMτ0]
    simp only [stoppedValue]
    ring

/-! ### Polarization and bilinearity -/

/-- [kallenberg2021], start of Chapter 20, the polarization formula: `4 ⟨M, N⟩ = ⟨M + N⟩ - ⟨M - N⟩`.
-/
theorem isPredictableCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {M N S D : ℝ≥0 → Ω → ℝ}
    (hS : IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω + N t ω) (fun t ω ↦ M t ω + N t ω) S)
    (hD : IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - N t ω) (fun t ω ↦ M t ω - N t ω) D) :
    IsPredictableCovariation 𝓕 P M N fun t ω ↦ (S t ω - D t ω) / 4 := by
  have hlin := isSignedCompensator_linear h𝓕 hS hD (1 / 4) (-1 / 4)
  refine IsSignedCompensator.congr h𝓕 hlin ?_ ?_
  · exact .of_forall fun t ω => by ring
  · exact .of_forall fun t ω => by ring

/-- [kallenberg2021], Proposition 20.1 (i), bilinearity: `⟨a M₁ + b M₂, N⟩ = a ⟨M₁, N⟩ + b ⟨M₂, N⟩`.
-/
theorem isPredictableCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {M₁ M₂ N V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hV₁ : IsPredictableCovariation 𝓕 P M₁ N V₁) (hV₂ : IsPredictableCovariation 𝓕 P M₂ N V₂) (a b : ℝ) :
    IsPredictableCovariation 𝓕 P (fun t ω ↦ a * M₁ t ω + b * M₂ t ω) N fun t ω ↦ a * V₁ t ω + b * V₂ t ω := by
  have hlin := isSignedCompensator_linear h𝓕 hV₁ hV₂ a b
  refine IsSignedCompensator.congr h𝓕 hlin ?_ ?_
  · exact .of_forall fun t ω => by ring
  · exact .of_forall fun t ω => rfl

/-! ### Centering at time `0` -/

/-- Adding a variable measurable at time `0` to one process does not change its predictable
covariation. -/
private lemma isPredictableCovariation_add_initial_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ}
    (hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hN : IsLocalMartingale 𝓕 P N) (hNcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsPredictableCovariation 𝓕 P M N V ↔
      IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) N V := by
  have hL : IsLocalMartingale 𝓕 P (fun t ω ↦ ξ ω * N t ω) :=
    IsLocalMartingale.mul_initial hN hξ
  have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ξ ω * N t ω :=
    hNcad.mono fun ω hω ↦ hω.isRightContinuous.fun_continuous_comp (continuous_const.mul continuous_id)
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ ξ ω * N t ω :=
    hNcad.mono fun ω hω ↦ hω.continuous_comp (continuous_const.mul continuous_id)
  constructor
  · intro hV
    refine ⟨?_, hV.isPredictableProcess, hV.isCadlag_compensator, hV.zero,
      hV.hasLocallyIntegrableVariation, ?_⟩
    · filter_upwards [hMcad, hNcad] with ω hMω hNω
      exact (hMω.fun_add (IsCadlag.const (c := ξ ω))).mul hNω
    · have hrcA : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - V t ω := by
        filter_upwards [hMcad, hNcad, hV.isCadlag, hV.isCadlag_compensator] with ω hMω hNω hMNω hVω
        exact (hMω.mul hNω).isRightContinuous.fun_sub hVω.isRightContinuous
      have hrcL : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ξ ω * N t ω := hLrc
      have hsub := IsLocalMartingale.add h𝓕 hV.isLocalMartingale hL hrcA hrcL
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub ?_
      exact .of_forall fun t ω => by ring
  · intro hV
    refine ⟨?_, hV.isPredictableProcess, hV.isCadlag_compensator, hV.zero,
      hV.hasLocallyIntegrableVariation, ?_⟩
    · filter_upwards [hMcad, hNcad] with ω hMω hNω
      exact hMω.mul hNω
    · have hrcX : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (M t ω + ξ ω) * N t ω - V t ω := by
        filter_upwards [hMcad, hNcad, hV.isCadlag, hV.isCadlag_compensator] with ω hMω hNω hMNω hVω
        exact ((hMω.fun_add (IsCadlag.const (c := ξ ω))).mul hNω).isRightContinuous.fun_sub
          hVω.isRightContinuous
      have hrcL : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ξ ω * N t ω := hLrc
      have hsub := IsLocalMartingale.sub h𝓕 hV.isLocalMartingale hL hrcX hrcL
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub ?_
      exact .of_forall fun t ω => by ring

/-- [kallenberg2021], Proposition 20.1 (i), last assertion: `⟨M, N⟩ = ⟨M - M_0, N⟩`, and also
`⟨M, N⟩ = ⟨M - M_0, N - N_0⟩`. -/
theorem isPredictableCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) :
    (IsPredictableCovariation 𝓕 P M N V ↔ IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V) ∧
      (IsPredictableCovariation 𝓕 P M N V ↔
        IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ N t ω - N 0 ω) V) := by
  have hMdata := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).1
  have hNdata := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hN hN).1
  have hM0meas : Measurable[𝓕 0] (fun ω => M 0 ω) := (hM.stronglyAdapted 0).measurable
  have hN0meas : Measurable[𝓕 0] (fun ω => N 0 ω) := (hN.stronglyAdapted 0).measurable
  have h1 : IsPredictableCovariation 𝓕 P M N V ↔
      IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V := by
    have h := isPredictableCovariation_add_initial_iff (V := V) h𝓕 hMdata.2.1 hNdata.1 hNdata.2.1
      (ξ := fun ω => -M 0 ω) hM0meas.neg
    simpa only [sub_eq_add_neg] using h
  have hM0lm : IsLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
    IsLocalMartingale.sub_initial hMdata.1
  have hM0cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - M 0 ω := by
    filter_upwards [hMdata.2.1] with ω hω
    exact hω.fun_sub (IsCadlag.const (c := M 0 ω))
  have h2 : IsPredictableCovariation 𝓕 P N (fun t ω ↦ M t ω - M 0 ω) V ↔
      IsPredictableCovariation 𝓕 P (fun t ω ↦ N t ω - N 0 ω) (fun t ω ↦ M t ω - M 0 ω) V := by
    have h := isPredictableCovariation_add_initial_iff (V := V) h𝓕 hNdata.2.1 hM0lm hM0cad
      (ξ := fun ω => -N 0 ω) hN0meas.neg
    simpa only [sub_eq_add_neg] using h
  have hcommM0 : IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V ↔
      IsPredictableCovariation 𝓕 P N (fun t ω ↦ M t ω - M 0 ω) V := isPredictableCovariation_comm
  have hcomm : IsPredictableCovariation 𝓕 P (fun t ω ↦ N t ω - N 0 ω) (fun t ω ↦ M t ω - M 0 ω) V ↔
      IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ N t ω - N 0 ω) V :=
    isPredictableCovariation_comm
  exact ⟨h1, h1.trans (hcommM0.trans (h2.trans hcomm))⟩

/-- Stopping the first local `L²`-martingale at an optional time replaces the predictable
covariation by its stopped version. -/
private lemma isPredictableCovariation_stoppedProcess_left (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N)
    (hV : IsPredictableCovariation 𝓕 P M N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) := by
  have h1 : IsPredictableCovariation 𝓕 P
      (fun t ω => (1 : ℝ) * (M t ω - stoppedProcess M τ t ω)) N
      (fun t ω => (1 : ℝ) * (V t ω - stoppedProcess V τ t ω)) :=
    isPredictableCovariation_mul_sub_stoppedProcess h𝓕 hM hN hV hτ measurable_const
  have hlin := isSignedCompensator_linear h𝓕 hV h1 (1 : ℝ) (-1 : ℝ)
  refine IsSignedCompensator.congr h𝓕 hlin ?_ ?_
  · exact .of_forall fun t ω => by
      simp only [one_mul]
      ring
  · exact .of_forall fun t ω => by
      simp only [one_mul]
      ring

/-- [kallenberg2021], Proposition 20.1 (iv): `⟨M, N⟩^τ = ⟨M^τ, N⟩ = ⟨M^τ, N^τ⟩` for every optional
time `τ`. -/
theorem isPredictableCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableCovariation 𝓕 P M N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalL2Martingale 𝓕 P (stoppedProcess M τ) ∧
      IsPredictableCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) ∧
        IsPredictableCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ) (stoppedProcess V τ) := by
  have hMτ : IsLocalL2Martingale 𝓕 P (stoppedProcess M τ) :=
    isLocalL2Martingale_stoppedProcess h𝓕 hM hτ
  have hMNτ : IsPredictableCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) :=
    isPredictableCovariation_stoppedProcess_left h𝓕 hM hN hV hτ
  refine ⟨hMτ, hMNτ, ?_⟩
  have hNMτ : IsPredictableCovariation 𝓕 P N (stoppedProcess M τ) (stoppedProcess V τ) :=
    isPredictableCovariation_comm.mp hMNτ
  have hNτMτ := isPredictableCovariation_stoppedProcess_left h𝓕 hN hMτ hNMτ hτ
  have hVττ : stoppedProcess (stoppedProcess V τ) τ = stoppedProcess V τ :=
    stoppedProcess_stoppedProcess_of_le_right le_rfl
  rw [hVττ] at hNτMτ
  exact isPredictableCovariation_comm.mp hNτMτ

end Kallenberg.Internal.Semimartingales
