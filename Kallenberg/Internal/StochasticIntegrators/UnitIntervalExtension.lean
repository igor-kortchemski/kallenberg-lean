/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Stochastic integrators and predictable transformations helpers: extension of the time set from `[0, 1]` to the half-line

Lemmas for the proofs of the statements of
`Kallenberg.StochasticIntegrators.FiltrationExchangeability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `unitInterval.capOne`: it is a left inverse of the inclusion of `[0, 1]` in `ℝ≥0`, and
its value at `t` is `t ∧ 1`. -/
theorem capOne_toNNReal_and_toNNReal_capOne :
    (∀ t : I, unitInterval.capOne (unitInterval.toNNReal t) = t) ∧
      ∀ t : ℝ≥0, unitInterval.toNNReal (unitInterval.capOne t) = min t 1 := by
  constructor
  · intro t
    apply Subtype.ext
    exact min_eq_left t.2.2
  · intro t
    apply NNReal.eq
    rfl

/-- The extension time map is the inclusion on the times `t ≤ 1`. -/
theorem coe_capOne_of_le {t : ℝ≥0} (ht : t ≤ 1) : ((unitInterval.capOne t : I) : ℝ) = t :=
  min_eq_left (by exact_mod_cast ht)

/-- The extension time map is `0` at `0`. -/
theorem capOne_zero : unitInterval.capOne 0 = 0 := Subtype.ext (min_eq_left zero_le_one)

/-- The extension time map is `1` from the time `1` on. -/
theorem capOne_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) : unitInterval.capOne t = 1 :=
  Subtype.ext (min_eq_right (NNReal.coe_le_coe.2 ht))

/-- The extension time map sends disjoint intervals of equal length in `[0, 1]` to such intervals of
the unit interval. -/
theorem isDisjointEqualLength_capOne {n : ℕ} {s t : Fin n → ℝ≥0} {h : ℝ}
    (hst : IsDisjointEqualLength s t h) (ht : ∀ i, t i ≤ 1) :
    IsDisjointEqualLength (fun i ↦ unitInterval.capOne (s i)) (fun i ↦ unitInterval.capOne (t i)) h where
  le i := unitInterval.monotone_capOne (hst.le i)
  dist_eq i := by
    rw [Subtype.dist_eq, coe_capOne_of_le (ht i), coe_capOne_of_le ((hst.le i).trans (ht i)), ← hst.dist_eq i]
    rfl
  pairwise_disjoint i j hij := by
    have key (i : Fin n) (u : I) (hu : u ∈ Set.Ioc (unitInterval.capOne (s i)) (unitInterval.capOne (t i))) :
        unitInterval.toNNReal u ∈ Set.Ioc (s i) (t i) := by
      have h1 : ((unitInterval.capOne (s i) : I) : ℝ) < u := hu.1
      have h2 : (u : ℝ) ≤ (unitInterval.capOne (t i) : I) := hu.2
      rw [coe_capOne_of_le ((hst.le i).trans (ht i))] at h1
      rw [coe_capOne_of_le (ht i)] at h2
      exact ⟨h1, h2⟩
    exact Set.disjoint_left.2 fun u hu hu' ↦ Set.disjoint_left.1 (hst.pairwise_disjoint hij) (key i u hu) (key j u hu')

/-- Check of `Filtration.reindex` and `Filtration.extendUnitInterval`: the σ-field at `t` of the
extension is `𝓕 (t ∧ 1)`, and the restriction of the extension to `[0, 1]` is `𝓕`. -/
theorem extendUnitInterval_apply_and_reindex_toNNReal_eq (𝓕 : Filtration I m) :
    (∀ t : ℝ≥0, 𝓕.extendUnitInterval t = 𝓕 (unitInterval.capOne t)) ∧
      𝓕.extendUnitInterval.reindex unitInterval.toNNReal unitInterval.monotone_toNNReal = 𝓕 := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  apply Filtration.ext
  funext t
  change 𝓕 (unitInterval.capOne (unitInterval.toNNReal t)) = 𝓕 t
  rw [capOne_toNNReal_and_toNNReal_capOne.1]

/-- Check of `Filtration.extendUnitInterval`: a right-continuous and complete filtration on `[0, 1]`
has a right-continuous and complete extension. -/
theorem isRightContinuous_and_isCompleteFor_extendUnitInterval {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) :
    𝓕.extendUnitInterval.IsRightContinuous ∧ 𝓕.extendUnitInterval.IsCompleteFor P := by
  constructor
  · constructor
    intro t
    rw [Filtration.rightCont_eq]
    change (⨅ u > t, 𝓕 (unitInterval.capOne u)) ≤ 𝓕 (unitInterval.capOne t)
    by_cases ht : 1 ≤ t
    · have ht1 : 1 ≤ t + 1 := ht.trans (by simp)
      calc
        (⨅ u > t, 𝓕 (unitInterval.capOne u)) ≤ 𝓕 (unitInterval.capOne (t + 1)) :=
          iInf₂_le_of_le (t + 1) (lt_add_of_pos_right t zero_lt_one) le_rfl
        _ = 𝓕 (unitInterval.capOne t) := by rw [capOne_of_one_le ht1, capOne_of_one_le ht]
    · have ht' : t < 1 := lt_of_not_ge ht
      have hrt : unitInterval.capOne t < 1 := by
        change min (t : ℝ) 1 < 1
        rw [min_eq_left (by exact_mod_cast ht'.le)]
        exact_mod_cast ht'
      have hcap : unitInterval.toNNReal (unitInterval.capOne t) = t := by
        rw [capOne_toNNReal_and_toNNReal_capOne.2, min_eq_left ht'.le]
      calc
        (⨅ u > t, 𝓕 (unitInterval.capOne u)) ≤ Filtration.rightCont 𝓕 (unitInterval.capOne t) := by
          rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax_iff.mpr ⟨1, hrt⟩)]
          refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
          have hts : t < unitInterval.toNNReal s := by
            rw [← hcap]
            exact hs
          simpa only [capOne_toNNReal_and_toNNReal_capOne.1] using
            (iInf₂_le_of_le (unitInterval.toNNReal s) hts
              (by rw [capOne_toNNReal_and_toNNReal_capOne.1]))
        _ ≤ 𝓕 (unitInterval.capOne t) := Filtration.IsRightContinuous.RC _
  · exact ⟨h𝓕.isComplete, fun t A hA ↦ h𝓕.measurableSet_of_null (unitInterval.capOne t) A hA⟩

/-- The extension time map `t ↦ t ∧ 1` is continuous. -/
theorem continuous_capOne : Continuous unitInterval.capOne := by
  apply Continuous.subtype_mk
  fun_prop

/-- Precomposition with `unitInterval.capOne` preserves càdlàg paths. -/
theorem isCadlag_comp_capOne {E : Type*} [TopologicalSpace E] {x : I → E} (hx : IsCadlag x) :
    IsCadlag (fun t : ℝ≥0 ↦ x (unitInterval.capOne t)) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (continuousWithinAt_Ioi_iff_Ici.1
      (hx.isRightContinuous (unitInterval.capOne t))).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2
      ⟨continuous_capOne.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ unitInterval.monotone_capOne hr.le⟩
  · by_cases h : ∀ w < t, unitInterval.capOne w < unitInterval.capOne t
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (unitInterval.capOne t)
      refine ⟨l, hl.comp ?_⟩
      exact tendsto_nhdsWithin_iff.2
        ⟨continuous_capOne.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall h⟩
    · push Not at h
      obtain ⟨w, hwt, hw⟩ := h
      refine ⟨x (unitInterval.capOne t), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hwt] with r hr
      congr 1
      exact le_antisymm (hw.trans (unitInterval.monotone_capOne hr.1.le))
        (unitInterval.monotone_capOne hr.2.le)

/-- Precomposition of a strongly predictable process with `unitInterval.capOne` is strongly
predictable for the extended filtration. -/
theorem isStronglyPredictable_comp_capOne {S : Type*} [TopologicalSpace S] (𝓕 : Filtration I m)
    {V : I → Ω → S} (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕.extendUnitInterval (fun t ω ↦ V (unitInterval.capOne t) ω) := by
  let Φ : ℝ≥0 × Ω → I × Ω := fun p ↦ (unitInterval.capOne p.1, p.2)
  have hcap_zero (t : ℝ≥0) : unitInterval.capOne t = 0 ↔ t = 0 := by
    constructor
    · intro h
      have h' := congrArg unitInterval.toNNReal h
      rw [capOne_toNNReal_and_toNNReal_capOne.2] at h'
      change min t 1 = 0 at h'
      have ht : t ≤ 1 := by
        by_contra ht
        have h1 : (1 : ℝ≥0) < t := lt_of_not_ge ht
        rw [min_eq_right h1.le] at h'
        exact one_ne_zero h'
      rwa [min_eq_left ht] at h'
    · rintro rfl
      exact capOne_zero
  have hcap_Ioi (s : I) (hs : s < 1) (t : ℝ≥0) :
      s < unitInterval.capOne t ↔ unitInterval.toNNReal s < t := by
    change (s : ℝ) < min (t : ℝ) 1 ↔ (s : ℝ) < (t : ℝ)
    rw [lt_min_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    exact_mod_cast hs
  have hΦ_bot (A : Set Ω) : Φ ⁻¹' ({⊥} ×ˢ A) = {(0 : ℝ≥0)} ×ˢ A := by
    ext ⟨t, ω⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
    exact and_congr_left (fun _ ↦ hcap_zero t)
  have hΦ_Ioi_one (A : Set Ω) : Φ ⁻¹' (Set.Ioi (1 : I) ×ˢ A) = ∅ := by
    ext ⟨t, ω⟩
    have h : ¬ (1 : I) < unitInterval.capOne t := not_lt_of_ge (unitInterval.capOne t).2.2
    simp [Φ, h]
  have hΦ_Ioi (s : I) (hs : s < 1) (A : Set Ω) :
      Φ ⁻¹' (Set.Ioi s ×ˢ A) = Set.Ioi (unitInterval.toNNReal s) ×ˢ A := by
    ext ⟨t, ω⟩
    change (s < unitInterval.capOne t ∧ ω ∈ A) ↔ (unitInterval.toNNReal s < t ∧ ω ∈ A)
    rw [hcap_Ioi s hs]
  have hΦ : Measurable[𝓕.extendUnitInterval.predictable, 𝓕.predictable] Φ := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le ?_
    rintro - (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
    · rw [MeasurableSpace.map_def, hΦ_bot]
      apply measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕.extendUnitInterval)
      change MeasurableSet[𝓕 (unitInterval.capOne 0)] A
      rw [capOne_zero]
      exact hA
    · by_cases hs : s = 1
      · subst s
        rw [MeasurableSpace.map_def, hΦ_Ioi_one]
        exact 𝓕.extendUnitInterval.predictable.measurableSet_empty
      · have hs' : s < 1 := lt_of_le_of_ne s.2.2 hs
        rw [MeasurableSpace.map_def, hΦ_Ioi s hs']
        apply measurableSet_predictable_Ioi_prod (𝓕 := 𝓕.extendUnitInterval)
        change MeasurableSet[𝓕 (unitInterval.capOne (unitInterval.toNNReal s))] A
        rwa [capOne_toNNReal_and_toNNReal_capOne.1]
  exact hV.comp_measurable hΦ

/-- A process continuous in probability on `[0, 1]` remains continuous in probability after
extension by `unitInterval.capOne`. -/
theorem isContinuousInProbability_comp_capOne {E : Type*} [EDist E] {X : I → Ω → E}
    (hX : IsContinuousInProbability X P) :
    IsContinuousInProbability (fun t : ℝ≥0 ↦ X (unitInterval.capOne t)) P := by
  intro t
  exact (hX (unitInterval.capOne t)).comp continuous_capOne.continuousAt

/-- The image of Lebesgue measure on `[0, 1]` under `unitInterval.toNNReal` is nonnegative Lebesgue
measure restricted to `Set.Iic 1`. -/
theorem volume_map_toNNReal : (volume : Measure I).map unitInterval.toNNReal =
    lebesgueNNReal.restrict (Set.Iic 1) := by
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply e.map_injective
  rw [Measure.map_map NNReal.continuous_coe.measurable unitInterval.toNNReal_continuous.measurable]
  have hleft : ((volume : Measure I).map
      (((↑) : ℝ≥0 → ℝ) ∘ unitInterval.toNNReal)) = volume.restrict (Set.Icc 0 1) := by
    simpa only [Function.comp_def, unitInterval.coe_toNNReal] using
      unitInterval.measurePreserving_coe.map_eq
  rw [hleft]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Iic (1 : ℝ) = Set.Iic (1 : ℝ≥0) := by
    ext t
    simp
  rw [← hpre, ← e.restrict_map, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe,
    Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
  tauto

/-- The nonnegative Lebesgue measure of the points of `Set.Ioc 0 1` whose `capOne` image lies in a
measurable set `B` is the Lebesgue measure of `B` in `[0, 1]`. -/
theorem lebesgueNNReal_Ioc_capOne (B : Set I) (hB : MeasurableSet B) :
    lebesgueNNReal {s ∈ Set.Ioc 0 1 | unitInterval.capOne s ∈ B} = volume B := by
  have hA : MeasurableSet (unitInterval.capOne ⁻¹' B) := continuous_capOne.measurable hB
  calc
    lebesgueNNReal {s ∈ Set.Ioc 0 1 | unitInterval.capOne s ∈ B} =
        (lebesgueNNReal.restrict (Set.Iic 1)) (unitInterval.capOne ⁻¹' B) := by
      rw [Measure.restrict_apply hA]
      apply measure_congr
      have hne : ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal, s ≠ 0 := by
        rw [ae_iff]
        simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
          Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
      filter_upwards [hne] with s hs
      simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      apply propext
      constructor
      · rintro ⟨⟨h0, h1⟩, h⟩
        exact ⟨h, h1⟩
      · rintro ⟨h, h1⟩
        exact ⟨⟨lt_of_le_of_ne s.2 (Ne.symm hs), h1⟩, h⟩
    _ = ((volume : Measure I).map unitInterval.toNNReal) (unitInterval.capOne ⁻¹' B) := by
      rw [volume_map_toNNReal]
    _ = volume (unitInterval.toNNReal ⁻¹' (unitInterval.capOne ⁻¹' B)) :=
      Measure.map_apply unitInterval.toNNReal_continuous.measurable hA
    _ = volume B := by
      congr 1
      ext t
      simp only [Set.mem_preimage, capOne_toNNReal_and_toNNReal_capOne.1]

end Kallenberg.Internal.StochasticIntegrators
