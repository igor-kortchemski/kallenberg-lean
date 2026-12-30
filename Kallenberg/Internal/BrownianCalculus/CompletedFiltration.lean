/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.Internal.BrownianCalculus.Completion

/-! # Auxiliary results: passage to the completed filtration

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DensityChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section PassageToCompletion

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

/-- The completion of a probability measure is a probability measure. -/
local instance completedDensityProbabilityMeasure : IsProbabilityMeasure Q.completion :=
  ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩

omit [IsProbabilityMeasure Q] in
/-- Two processes are indistinguishable for a measure iff they are indistinguishable for its
completion. -/
theorem indistinguishable_completion_iff {ι E : Type*} {X Y : ι → Ω → E} :
    Indistinguishable Q.completion X Y ↔ Indistinguishable Q X Y :=
  Iff.rfl

omit [IsProbabilityMeasure Q] in
/-- A function strongly measurable for the original σ-field is strongly measurable for the completed
σ-field. -/
private lemma stronglyMeasurable_completion {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    @StronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) f :=
  @StronglyMeasurable.mono (NullMeasurableSpace Ω Q) ℝ f
    (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) m _ hf
    (le_eventuallyMeasurableSpace (m := m) (l := ae Q))

omit [IsProbabilityMeasure Q] in
/-- A function strongly measurable for the original σ-field is a.e. strongly measurable for the
completion. -/
private lemma aestronglyMeasurable_completion {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    @AEStronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) f Q.completion :=
  @StronglyMeasurable.aestronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
    (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
    (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) Q.completion f
    (stronglyMeasurable_completion hf)

omit [IsProbabilityMeasure Q] in
/-- Integrals of an original-σ-field strongly measurable function on an original-σ-field measurable
set do not change under completion. -/
private lemma setIntegral_completion_eq {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    {B : Set Ω} (hB : MeasurableSet[m] B) :
    ∫ x in B, f x ∂Q.completion = ∫ x in B, f x ∂Q := by
  let f' : NullMeasurableSpace Ω Q → ℝ := f
  let B' : Set (NullMeasurableSpace Ω Q) := B
  have hB'm : MeasurableSet B' := hB.nullMeasurableSet
  calc
    ∫ x in B, f x ∂Q.completion = ∫ x, B'.indicator f' x ∂Q.completion := by
      rw [integral_indicator hB'm]
    _ = ∫ x, B.indicator f x ∂(@Measure.completion Ω m Q) := by
      rfl
    _ = ∫ x, B.indicator f x ∂(@Measure.trim Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
          Q.completion (le_eventuallyMeasurableSpace (m := m) (l := ae Q))) := by
      exact integral_trim (m := m) (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)))
        (μ := @Measure.completion Ω m Q) (le_eventuallyMeasurableSpace (m := m) (l := ae Q))
        (f := B.indicator f) (hf.indicator hB)
    _ = ∫ x, B.indicator f x ∂Q := by rw [trim_completion_eq]
    _ = ∫ x in B, f x ∂Q := by rw [integral_indicator hB]

omit [IsProbabilityMeasure Q] in
/-- Integrability of an original-σ-field strongly measurable function is the same for `Q` and
`Q.completion`. -/
private lemma integrable_completion_iff {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    Integrable f Q.completion ↔ Integrable f Q := by
  have hae : @AEStronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) f Q.completion :=
    aestronglyMeasurable_completion hf
  have hae' : AEStronglyMeasurable f Q :=
    @StronglyMeasurable.aestronglyMeasurable Ω ℝ _ m m Q f hf
  have hfin : HasFiniteIntegral f Q.completion ↔ HasFiniteIntegral f Q := by
    have hmeas : Measurable[m] (fun x : Ω ↦ ‖f x‖ₑ) := measurable_enorm.comp hf.measurable
    have hlen : (∫⁻ x : NullMeasurableSpace Ω Q, ‖f x‖ₑ ∂Q.completion) = ∫⁻ x : Ω, ‖f x‖ₑ ∂Q := by
      calc
        (∫⁻ x : NullMeasurableSpace Ω Q, ‖f x‖ₑ ∂Q.completion)
            = ∫⁻ x : Ω, ‖f x‖ₑ ∂(@Measure.completion Ω m Q) := rfl
        _ = ∫⁻ x : Ω, ‖f x‖ₑ ∂(@Measure.trim Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
              Q.completion (le_eventuallyMeasurableSpace (m := m) (l := ae Q))) := by
            exact (lintegral_trim (m := m) (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)))
              (μ := @Measure.completion Ω m Q) (le_eventuallyMeasurableSpace (m := m) (l := ae Q)) hmeas).symm
        _ = ∫⁻ x : Ω, ‖f x‖ₑ ∂Q := by rw [trim_completion_eq]
    show (∫⁻ x : NullMeasurableSpace Ω Q, ‖f x‖ₑ ∂Q.completion) < ∞ ↔ (∫⁻ x : Ω, ‖f x‖ₑ ∂Q) < ∞
    rw [hlen]
  exact and_congr (iff_of_true hae hae') hfin

omit [IsProbabilityMeasure Q] in
/-- A function strongly measurable for `𝓕 t` is strongly measurable for `(𝓕.completed Q) t`. -/
private lemma stronglyMeasurable_completed {t : ℝ≥0} {f : Ω → ℝ}
    (hf : StronglyMeasurable[𝓕 t] f) :
    @StronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _ ((𝓕.completed Q) t) f :=
  @StronglyMeasurable.mono (NullMeasurableSpace Ω Q) ℝ f ((𝓕.completed Q) t) (𝓕 t) _ hf
    (Q.le_completionWithin (𝓕 t) (𝓕.le t))

omit [IsProbabilityMeasure Q] in
/-- A strongly adapted process for `𝓕` is strongly adapted for `𝓕.completed Q`. -/
theorem stronglyAdapted_completed {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted (𝓕.completed Q) X :=
  fun t ↦ stronglyMeasurable_completed (hX t)

omit [IsProbabilityMeasure Q] in
/-- An adapted process for `𝓕` is adapted for `𝓕.completed Q`. -/
theorem adapted_completed {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    Adapted (𝓕.completed Q) X :=
  fun t ↦ Measurable.mono (hX t) (Q.le_completionWithin (𝓕 t) (𝓕.le t)) le_rfl

/-- If `𝓕` is right-continuous, then `𝓕.completed Q` is right-continuous and complete for
`Q.completion`. -/
theorem isRightContinuous_and_isCompleteFor_completed [𝓕.IsRightContinuous] :
    (𝓕.completed Q).IsRightContinuous ∧ (𝓕.completed Q).IsCompleteFor Q.completion := by
  have haug : 𝓕.augmentation Q = 𝓕.completed Q := by
    unfold Filtration.augmentation
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
  obtain ⟨h1, h2, -⟩ := (Kallenberg.augmentation_isLeast 𝓕 Q).1
  rw [← haug]
  exact ⟨h1, h2⟩

/-- For a right-continuous `𝓕`, the completed filtration `𝓕.completed Q` is right-continuous. -/
local instance completedDensityRightContinuous [𝓕.IsRightContinuous] :
    (𝓕.completed Q).IsRightContinuous :=
  (isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).1

omit [IsProbabilityMeasure Q] in
/-- A stopping time for `𝓕` is a stopping time for `𝓕.completed Q`. -/
theorem isStoppingTime_completed {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime (𝓕.completed Q) τ := by
  intro t
  exact Q.le_completionWithin (𝓕 t) (𝓕.le t) _ (hτ t)

omit [IsProbabilityMeasure Q] in
/-- A localizing sequence for `𝓕` and `Q` is one for `𝓕.completed Q` and `Q.completion`. -/
theorem isLocalizingSequence_completed {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ Q) :
    IsLocalizingSequence (𝓕.completed Q) τ Q.completion where
  isStoppingTime n := isStoppingTime_completed (hτ.isStoppingTime n)
  tendsto_top := hτ.tendsto_top
  mono := hτ.mono

/-- A martingale for `𝓕` and `Q` is a martingale for `𝓕.completed Q` and `Q.completion`. -/
theorem martingale_completed {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 Q) :
    Martingale M (𝓕.completed Q) Q.completion := by
  refine ⟨?_, fun s t hst ↦ ?_⟩
  · exact stronglyAdapted_completed hM.stronglyAdapted
  · have hMs_meas : StronglyMeasurable[m] (M s) :=
      @StronglyMeasurable.mono Ω ℝ (M s) m (𝓕 s) _ (hM.stronglyAdapted s) (𝓕.le s)
    have hMt_meas : StronglyMeasurable[m] (M t) :=
      @StronglyMeasurable.mono Ω ℝ (M t) m (𝓕 t) _ (hM.stronglyAdapted t) (𝓕.le t)
    have hMt_int : Integrable (M t) Q.completion := (integrable_completion_iff hMt_meas).2 (hM.integrable t)
    have hMs_int : Integrable (M s) Q.completion := (integrable_completion_iff hMs_meas).2 (hM.integrable s)
    have hm : (𝓕.completed Q) s ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q)) :=
      (𝓕.completed Q).le s
    have hgm : @AEStronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
        ((𝓕.completed Q) s) (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
        (M s) Q.completion :=
      @StronglyMeasurable.aestronglyMeasurable (NullMeasurableSpace Ω Q) ℝ _
        ((𝓕.completed Q) s) (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))
        Q.completion (M s) (stronglyMeasurable_completed (hM.stronglyAdapted s))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := Q.completion) (m := (𝓕.completed Q) s)
      (m₀ := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω Q))) hm hMt_int
      (fun A _ _ ↦ hMs_int.integrableOn) ?_ hgm).symm
    intro A hA _
    obtain ⟨B, hB, hAB⟩ := hA
    have hABc : A =ᵐ[Q.completion] B := hAB
    calc
      ∫ x in A, M s x ∂Q.completion = ∫ x in B, M s x ∂Q.completion :=
        setIntegral_congr_set hABc
      _ = ∫ x in B, M s x ∂Q := setIntegral_completion_eq hMs_meas (𝓕.le s B hB)
      _ = ∫ x in B, Q[M t | 𝓕 s] x ∂Q := by
        refine setIntegral_congr_ae (𝓕.le s B hB) ?_
        filter_upwards [hM.condExp_ae_eq hst] with ω hω _
        exact hω.symm
      _ = ∫ x in B, M t x ∂Q := setIntegral_condExp (𝓕.le s) (hM.integrable t) hB
      _ = ∫ x in B, M t x ∂Q.completion := (setIntegral_completion_eq hMt_meas (𝓕.le s B hB)).symm
      _ = ∫ x in A, M t x ∂Q.completion := (setIntegral_congr_set hABc).symm

/-- A local martingale for `𝓕` and `Q` is a local martingale for `𝓕.completed Q` and `Q.completion`.
-/
theorem isLocalMartingale_completed {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 Q M) :
    IsLocalMartingale (𝓕.completed Q) Q.completion M := by
  refine ⟨stronglyAdapted_completed hM.stronglyAdapted, ?_⟩
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  exact ⟨τ, isLocalizingSequence_completed hτ,
    fun n ↦ martingale_completed (Q := Q) (hmart n)⟩

/-- A continuous local martingale for `𝓕` and `Q` is a continuous local martingale for
`𝓕.completed Q` and `Q.completion`. -/
theorem isContinuousLocalMartingale_completed {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 Q M) :
    IsContinuousLocalMartingale (𝓕.completed Q) Q.completion M where
  toIsLocalMartingale := isLocalMartingale_completed hM.toIsLocalMartingale
  continuous := hM.continuous

/-- A continuous semimartingale decomposition for `𝓕` and `Q` is one for `𝓕.completed Q` and
`Q.completion`. -/
theorem isContinuousSemimartingaleDecomposition_completed {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 Q X M A) :
    IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion X M A where
  adapted := adapted_completed h.adapted
  isContinuousLocalMartingale := isContinuousLocalMartingale_completed h.isContinuousLocalMartingale
  adapted_variation := adapted_completed h.adapted_variation
  continuous_variation := h.continuous_variation
  zero_variation := h.zero_variation
  hasLocallyFiniteVariation := h.hasLocallyFiniteVariation
  indistinguishable := h.indistinguishable

/-- A continuous semimartingale for `𝓕` and `Q` is a continuous semimartingale for `𝓕.completed Q`
and `Q.completion`. -/
theorem isContinuousSemimartingale_completed {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 Q X) :
    IsContinuousSemimartingale (𝓕.completed Q) Q.completion X := by
  obtain ⟨M, A, hMA⟩ := hX
  exact ⟨M, A, isContinuousSemimartingaleDecomposition_completed hMA⟩

/-- A covariation for `𝓕` and `Q` is a covariation for `𝓕.completed Q` and `Q.completion`. -/
theorem isCovariation_completed {M N V : ℝ≥0 → Ω → ℝ}
    (h : IsCovariation 𝓕 Q M N V) :
    IsCovariation (𝓕.completed Q) Q.completion M N V where
  continuous := h.continuous
  zero := h.zero
  hasLocallyFiniteVariation := h.hasLocallyFiniteVariation
  isLocalMartingale := isLocalMartingale_completed h.isLocalMartingale

/-- A semimartingale covariation for `𝓕` and `Q` is one for `𝓕.completed Q` and `Q.completion`. -/
theorem isSemimartingaleCovariation_completed {X Y C : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleCovariation 𝓕 Q X Y C) :
    IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C := by
  obtain ⟨M, A, N, B, hX, hY, hC⟩ := h
  exact ⟨M, A, N, B, isContinuousSemimartingaleDecomposition_completed hX,
    isContinuousSemimartingaleDecomposition_completed hY, isCovariation_completed hC⟩

/-- A martingale for `𝓕.completed Q` and `Q.completion`, strongly adapted to `𝓕`, is a martingale
for `𝓕` and `Q`. -/
theorem martingale_of_completed {M : ℝ≥0 → Ω → ℝ}
    (h_ad : StronglyAdapted 𝓕 M) (hM : Martingale M (𝓕.completed Q) Q.completion) :
    Martingale M 𝓕 Q := by
  refine ⟨h_ad, fun s t hst ↦ ?_⟩
  have hMs_meas : StronglyMeasurable[m] (M s) :=
    @StronglyMeasurable.mono Ω ℝ (M s) m (𝓕 s) _ (h_ad s) (𝓕.le s)
  have hMt_meas : StronglyMeasurable[m] (M t) :=
    @StronglyMeasurable.mono Ω ℝ (M t) m (𝓕 t) _ (h_ad t) (𝓕.le t)
  have hMs_int : Integrable (M s) Q := (integrable_completion_iff hMs_meas).1 (hM.integrable s)
  have hMt_int : Integrable (M t) Q := (integrable_completion_iff hMt_meas).1 (hM.integrable t)
  have hgm : @AEStronglyMeasurable Ω ℝ _ (𝓕 s) m (M s) Q :=
    @StronglyMeasurable.aestronglyMeasurable Ω ℝ _ (𝓕 s) m Q (M s) (h_ad s)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := Q) (m := 𝓕 s) (m₀ := m)
    (𝓕.le s) hMt_int (fun A _ _ ↦ hMs_int.integrableOn) ?_ hgm).symm
  intro A hA _
  have hA_comp : MeasurableSet[(𝓕.completed Q) s] A :=
    Q.le_completionWithin (𝓕 s) (𝓕.le s) A hA
  calc
    ∫ x in A, M s x ∂Q = ∫ x in A, M s x ∂Q.completion :=
      (setIntegral_completion_eq hMs_meas (𝓕.le s A hA)).symm
    _ = ∫ x in A, M t x ∂Q.completion := by
      rw [← setIntegral_condExp ((𝓕.completed Q).le s) (hM.integrable t) hA_comp]
      refine setIntegral_congr_ae ((𝓕.completed Q).le s A hA_comp) ?_
      filter_upwards [hM.condExp_ae_eq hst] with ω hω _
      exact hω.symm
    _ = ∫ x in A, M t x ∂Q := setIntegral_completion_eq hMt_meas (𝓕.le s A hA)

omit [IsProbabilityMeasure Q] in
/-- For a path `Y` with `Y 0 < c`, the first time `Y ≥ c` is the debut of `{p | c ≤ Y p.1 p.2}`. -/
private lemma debut_eq_hittingPos_of_lt {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω} (h0 : Y 0 ω < c) :
    debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = hittingPos Y {x : ℝ | c ≤ x} ω := by
  have hset : {t : ℝ≥0 | c ≤ Y t ω} = {t : ℝ≥0 | 0 < t ∧ c ≤ Y t ω} := by
    ext t
    constructor
    · intro ht
      refine ⟨?_, ht⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | hpos
      · exact absurd ht (not_le.2 h0)
      · exact hpos
    · rintro ⟨_, ht⟩
      exact ht
  unfold debut hittingPos
  change sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | c ≤ Y t ω}) =
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ c ≤ Y t ω})
  rw [hset]

omit [IsProbabilityMeasure Q] in
/-- The first times where `Y` reaches `n + 1` increase with `n`. -/
private lemma monotone_hittingPos_nat {Y : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    Monotone fun n : ℕ ↦ hittingPos Y {x : ℝ | ((n + 1 : ℕ) : ℝ) ≤ x} ω := by
  intro n k hnk
  unfold hittingPos
  refine le_sInf fun b hb => ?_
  obtain ⟨s, hs, rfl⟩ := hb
  refine sInf_le ?_
  refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hnk 1
  exact hle.trans hs.2

omit [IsProbabilityMeasure Q] in
/-- For a continuous path `Y`, the first times where `Y` reaches `n + 1` tend to infinity. -/
private lemma tendsto_hittingPos_nat_atTop {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : Continuous fun t ↦ Y t ω) :
    Tendsto (fun n : ℕ ↦ hittingPos Y {x : ℝ | ((n + 1 : ℕ) : ℝ) ≤ x} ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  rw [Filter.eventually_atTop]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
    (hY.continuousOn)
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  refine ⟨N, fun n hn => ?_⟩
  have hCn : C < ((n + 1 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h2 : C ≤ max C 0 := le_max_left _ _
    have h3 : (max C 0 : ℝ) < N := hN
    have h4 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by norm_num
      linarith
    linarith
  have hT : Y T ω < ((n + 1 : ℕ) : ℝ) := by
    have hYT : Y T ω ≤ C := hC ⟨T, ⟨(zero_le : (0 : ℝ≥0) ≤ T), le_rfl⟩, rfl⟩
    linarith
  have hev : ∀ᶠ t in 𝓝 T, Y t ω < ((n + 1 : ℕ) : ℝ) :=
    hY.continuousAt.eventually (Iio_mem_nhds hT)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  let ε : ℝ≥0 := Real.toNNReal (δ / 2)
  have hεpos : 0 < ε := by
    rw [← NNReal.coe_lt_coe]
    rw [Real.coe_toNNReal _ (by positivity)]
    positivity
  have hgap : ((T + ε : ℝ≥0) : WithTop ℝ≥0) ≤
      hittingPos Y {x : ℝ | ((n + 1 : ℕ) : ℝ) ≤ x} ω := by
    unfold hittingPos
    refine le_sInf fun b hb => ?_
    obtain ⟨s, hs, rfl⟩ := hb
    have hs2 : ((n + 1 : ℕ) : ℝ) ≤ Y s ω := hs.2
    refine WithTop.coe_le_coe.2 (le_of_not_gt fun hlt => ?_)
    have hsT : s < T + ε := hlt
    rcases le_or_gt s T with hsT' | hsT'
    · have hYs : Y s ω ≤ C := hC ⟨s, ⟨(zero_le : (0 : ℝ≥0) ≤ s), hsT'⟩, rfl⟩
      linarith
    · have hdist : dist s T < δ := by
        have hdist' : dist (s : ℝ) (T : ℝ) < δ := by
          rw [Real.dist_eq]
          have h1 : (s : ℝ) < (T : ℝ) + δ / 2 := by
            have hsT'' : (s : ℝ) < (T + ε : ℝ≥0) := NNReal.coe_lt_coe.2 hsT
            have hεcoe : (ε : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
            simpa [NNReal.coe_add, hεcoe] using hsT''
          have h2 : (T : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.2 hsT'.le
          rw [abs_of_nonneg (sub_nonneg.2 h2)]
          linarith
        exact hdist'
      have hYs : Y s ω < ((n + 1 : ℕ) : ℝ) := hδ hdist
      linarith
  have hTlt : (T : WithTop ℝ≥0) < ((T + ε : ℝ≥0) : WithTop ℝ≥0) := by
    exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right T hεpos)
  exact hTlt.trans_le hgap

/-- A continuous local martingale for `𝓕.completed Q` and `Q.completion`, adapted to `𝓕` and with
continuous paths for every `ω`, is a continuous local martingale for `𝓕` and `Q`. -/
theorem isContinuousLocalMartingale_of_completed [𝓕.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion M)
    (h_ad : Adapted 𝓕 M)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω) :
    IsContinuousLocalMartingale 𝓕 Q M := by
  have h_ad_strong : StronglyAdapted 𝓕 M := h_ad.stronglyAdapted
  have h𝓕_comp : (𝓕.completed Q).IsCompleteFor Q.completion :=
    (isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).2
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ |M t ω - M 0 ω|
  have hY_cont : ∀ ω, Continuous fun t ↦ Y t ω := fun ω ↦ by
    change Continuous fun t : ℝ≥0 ↦ |M t ω - M 0 ω|
    exact (hcont ω |>.sub continuous_const).abs
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ by
    change |M 0 ω - M 0 ω| = 0
    simp
  have hY_ad : Adapted 𝓕 Y := by
    intro t
    have h0 : Measurable[𝓕 t] (M 0) :=
      Measurable.mono (h_ad 0) (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    exact continuous_abs.measurable.comp ((h_ad t).sub h0)
  let τ : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ω ↦ hittingPos Y {x : ℝ | ((n + 1 : ℕ) : ℝ) ≤ x} ω
  have hτ_st : ∀ n, IsStoppingTime 𝓕 (τ n) := by
    intro n
    have hweak : IsWeaklyOptional 𝓕 (τ n) :=
      Kallenberg.isWeaklyOptional_hittingPos_of_isClosed hY_ad hY_cont isClosed_Ici
    have h := (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕) (τ := τ n)).1 hweak
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h
  have hτ_mono : ∀ᵐ ω ∂Q, Monotone fun n ↦ τ n ω :=
    Filter.Eventually.of_forall fun ω ↦ monotone_hittingPos_nat ω
  have hτ_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) :=
    Filter.Eventually.of_forall fun ω ↦ tendsto_hittingPos_nat_atTop (hY_cont ω)
  have hτ_loc : IsLocalizingSequence 𝓕 τ Q :=
    { isStoppingTime := hτ_st, tendsto_top := hτ_tendsto, mono := hτ_mono }
  refine ⟨?_, Filter.Eventually.of_forall hcont⟩
  refine ⟨h_ad_strong, τ, hτ_loc, fun n ↦ ?_⟩
  have hτ_st_comp : IsStoppingTime (𝓕.completed Q) (τ n) :=
    isStoppingTime_completed (hτ_st n)
  have hrc_comp : ∀ᵐ ω ∂Q.completion, IsRightContinuous fun t ↦ M t ω :=
    Filter.Eventually.of_forall fun ω ↦ (hcont ω).isRightContinuous
  have hM_stop_loc : IsLocalMartingale (𝓕.completed Q) Q.completion (stoppedProcess M (τ n)) :=
    Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess
      (P := Q.completion) (𝓕 := 𝓕.completed Q) h𝓕_comp hM.toIsLocalMartingale hrc_comp hτ_st_comp
  have hN_loc : IsLocalMartingale (𝓕.completed Q) Q.completion
      (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) := by
    have h := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub_initial hM_stop_loc
    convert h using 1
    funext t ω
    exact congrArg (fun x ↦ stoppedProcess M (τ n) t ω - x)
      (Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time M (τ n) ω).symm
  have hN_bound : ∀ᵐ ω ∂Q.completion, ∀ t,
      |stoppedProcess M (τ n) t ω - M 0 ω| ≤ ((n + 1 : ℕ) : ℝ) := by
    refine Filter.Eventually.of_forall fun ω t ↦ ?_
    have hdebut : debut {p : ℝ≥0 × Ω | ((n + 1 : ℕ) : ℝ) ≤ Y p.1 p.2} = τ n := by
      funext ω
      exact debut_eq_hittingPos_of_lt (Y := Y) (c := ((n + 1 : ℕ) : ℝ))
        (h0 := by rw [hY0 ω]; positivity)
    have hbound := Kallenberg.Internal.StochasticCalculus.stoppedProcess_firstLevel_le
      (Y := Y) (c := ((n + 1 : ℕ) : ℝ)) (ω := ω) (hY_cont ω)
      (h0 := by rw [hY0 ω]; positivity) t
    rw [hdebut] at hbound
    have hEq : stoppedProcess Y (τ n) t ω = |stoppedProcess M (τ n) t ω - M 0 ω| := rfl
    rwa [hEq] at hbound
  have hN_mart_comp : Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω)
      (𝓕.completed Q) Q.completion :=
    Kallenberg.martingale_of_isLocalMartingale_of_bounded (P := Q.completion)
      (𝓕 := 𝓕.completed Q) hN_loc hN_bound
  have hM_prog : IsStronglyProgressive 𝓕 M :=
    h_ad_strong.isStronglyProgressive_of_continuous hcont
  have hstop_strong : StronglyAdapted 𝓕 (stoppedProcess M (τ n)) :=
    hM_prog.stronglyAdapted_stoppedProcess (hτ_st n)
  have hM0_strong : StronglyAdapted 𝓕 (fun (_ : ℝ≥0) ω ↦ M 0 ω) :=
    fun t ↦ (h_ad_strong 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))
  have hN_strong : StronglyAdapted 𝓕 (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) :=
    StronglyAdapted.sub hstop_strong hM0_strong
  exact martingale_of_completed hN_strong hN_mart_comp

/-- Passage to the completed space, for the measure `Q`: if `𝓕` is right-continuous, then
`𝓕.completed Q` is right-continuous and complete for `Q.completion`, and continuous local
martingales and continuous semimartingales for `𝓕` and `Q` are ones for `𝓕.completed Q` and
`Q.completion`. -/
theorem isRightContinuous_completed_and_isContinuousLocalMartingale_completed [𝓕.IsRightContinuous] :
    (𝓕.completed Q).IsRightContinuous ∧ (𝓕.completed Q).IsCompleteFor Q.completion ∧
      ∀ X : ℝ≥0 → Ω → ℝ,
        (IsContinuousLocalMartingale 𝓕 Q X → IsContinuousLocalMartingale (𝓕.completed Q) Q.completion X) ∧
          (IsContinuousSemimartingale 𝓕 Q X → IsContinuousSemimartingale (𝓕.completed Q) Q.completion X) := by
  refine ⟨(isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).1,
    (isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).2, fun X ↦ ⟨?_, ?_⟩⟩
  · intro hX
    exact isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕) hX
  · intro hX
    exact isContinuousSemimartingale_completed (Q := Q) (𝓕 := 𝓕) hX

end PassageToCompletion

end Kallenberg.Internal.BrownianCalculus
