/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.SequenceRestrict
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks

/-! # Auxiliary results: Conditionally i.i.d. against conditional independence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.MixedPowers`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg.Internal.Exchangeability

section ConditionalLaw

variable {Ω T : Type*} [MeasurableSpace T] {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

/-- The indicator of `{Y ∈ B}` is integrable for a finite measure. -/
private lemma integrable_indicator_preimage [IsFiniteMeasure P] {Y : Ω → T} (hY : AEMeasurable Y P) {B : Set T}
    (hB : MeasurableSet B) : Integrable ((Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P :=
  (integrable_const 1).indicator₀ (hY.nullMeasurableSet_preimage hB)

/-- Integral form of `HasConditionalLaw`: a `𝓖`-measurable random probability measure `ν` is the
conditional law of `Y` given `𝓖` iff `P (G ∩ {Y ∈ B}) = ∫_G ν(B) dP` for all measurable `B` and all
`G` in `𝓖`. -/
theorem hasConditionalLaw_iff_measure_inter_eq [IsFiniteMeasure P] (h𝓖 : 𝓖 ≤ m) {Y : Ω → T} (hY : AEMeasurable Y P) {ν : Ω → Measure T}
    (hν : Measurable[𝓖] ν) (hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (ν ω)) :
    HasConditionalLaw 𝓖 Y ν P ↔ ∀ B, MeasurableSet B → ∀ G, MeasurableSet[𝓖] G → P (G ∩ Y ⁻¹' B) = ∫⁻ ω in G, ν ω B ∂P := by
  have hνB : ∀ B, MeasurableSet B → Measurable[𝓖] fun ω ↦ ν ω B := fun B hB ↦ (Measure.measurable_coe hB).comp hν
  have hint : ∀ B, MeasurableSet B → Integrable (fun ω ↦ (ν ω).real B) P := by
    intro B hB
    refine Integrable.of_bound ((hνB B hB).ennreal_toReal.mono h𝓖 le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [hν1] with ω hω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hset : ∀ B, MeasurableSet B → ∀ G : Set Ω, ∫ ω in G, (ν ω).real B ∂P = (∫⁻ ω in G, ν ω B ∂P).toReal := by
    intro B hB G
    refine integral_toReal ((hνB B hB).mono h𝓖 le_rfl).aemeasurable ?_
    filter_upwards [ae_restrict_of_ae hν1] with ω hω
    exact measure_lt_top _ _
  have hfin : ∀ (B : Set T) (G : Set Ω), ∫⁻ ω in G, ν ω B ∂P ≠ ∞ := by
    intro B G
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in G, 1 ∂P) (by simp) (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae hν1] with ω hω
    exact prob_le_one
  constructor
  · intro h B hB G hG
    have h1 := setIntegral_condExp h𝓖 (integrable_indicator_preimage hY hB) hG
    rw [setIntegral_indicator_preimage hY.restrict hB, Set.inter_comm _ G, setIntegral_congr_ae (g := fun ω ↦ (ν ω).real B) (h𝓖 G hG)
      ((h.condExp_eq B hB).mono fun ω hω _ ↦ hω), hset B hB G, measureReal_def] at h1
    exact ((ENNReal.toReal_eq_toReal_iff' (hfin B G) (measure_ne_top _ _)).1 h1).symm
  · intro h
    refine ⟨hY, fun B hB ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖 (integrable_indicator_preimage hY hB) (fun G _ _ ↦ (hint B hB).integrableOn)
      (fun G hG _ ↦ ?_) (hνB B hB).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
    rw [setIntegral_indicator_preimage hY.restrict hB, Set.inter_comm _ G, measureReal_def, h B hB G hG]
    exact hset B hB G

end ConditionalLaw

section Boxes

variable {Ω ι S : Type*} [MeasurableSpace S] {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

omit [MeasurableSpace S] in
/-- The event that the family `X` is in a box is an intersection of preimages. -/
private lemma preimage_pi_eq_iInter (X : ι → Ω → S) (s : Finset ι) (t : ι → Set S) :
    (fun ω i ↦ X i ω) ⁻¹' (s : Set ι).pi t = ⋂ i ∈ s, X i ⁻¹' t i := by
  ext ω
  simp [Set.mem_pi]

/-- Criterion for a conditional law `η^∞`: it is enough to test the boxes, that is, for
`𝓖`-measurable `η`, almost surely a probability measure, that
`P (G ∩ ⋂ i ∈ s, {X i ∈ t i}) = ∫_G ∏ i ∈ s, η (t i) dP` for all finite `s`, measurable `t i` and
`G` in `𝓖`. -/
theorem hasConditionalLaw_infinitePi_of_box [IsFiniteMeasure P] (h𝓖 : 𝓖 ≤ m) {X : ι → Ω → S} (hX : AEMeasurable (fun ω i ↦ X i ω) P)
    {η : Ω → Measure S} (hη : Measurable[𝓖] η) (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (hbox : ∀ (s : Finset ι) (t : ι → Set S), (∀ i, MeasurableSet (t i)) → ∀ G, MeasurableSet[𝓖] G →
      P (G ∩ ⋂ i ∈ s, X i ⁻¹' t i) = ∫⁻ ω in G, ∏ i ∈ s, η ω (t i) ∂P) :
    HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P := by
  have hν : Measurable[𝓖] fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω := measurable_infinitePi_const.comp hη
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ι ↦ η ω) := by
    filter_upwards [hη1] with ω hω
    infer_instance
  rw [hasConditionalLaw_iff_measure_inter_eq h𝓖 hX hν hν1]
  intro B hB G hG
  have hνG : AEMeasurable (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) (P.restrict G) := (hν.mono h𝓖 le_rfl).aemeasurable
  have hmap : ∀ A, MeasurableSet A → (P.restrict G).map (fun ω i ↦ X i ω) A = P (G ∩ (fun ω i ↦ X i ω) ⁻¹' A) := by
    intro A hA
    rw [Measure.map_apply_of_aemeasurable hX.restrict hA, Measure.restrict_apply' (h𝓖 G hG), Set.inter_comm]
  have hcyl : ∀ (s : Finset ι) (t : ι → Set S), (∀ i, MeasurableSet (t i)) →
      (P.restrict G).map (fun ω i ↦ X i ω) ((s : Set ι).pi t) =
        (P.restrict G).bind (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) ((s : Set ι).pi t) := by
    intro s t ht
    have hst : MeasurableSet ((s : Set ι).pi t) := .pi s.countable_toSet fun i _ ↦ ht i
    rw [hmap _ hst, Measure.bind_apply hst hνG, preimage_pi_eq_iInter, hbox s t ht G hG]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hη1] with ω hω
    exact (Measure.infinitePi_pi (fun _ : ι ↦ η ω) fun i _ ↦ ht i).symm
  have heq : (P.restrict G).map (fun ω i ↦ X i ω) = (P.restrict G).bind fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω := by
    refine ext_of_generate_finite (squareCylinders fun _ : ι ↦ {t : Set S | MeasurableSet t})
      (generateFrom_squareCylinders (ι := ι) (α := fun _ ↦ S)).symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) fun _ ↦ MeasurableSet.univ) ?_ ?_
    · rintro A ⟨s, t, ht, rfl⟩
      exact hcyl s t fun i ↦ ht i (Set.mem_univ i)
    · simpa using hcyl ∅ (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ
  rw [← hmap B hB, heq, Measure.bind_apply hB hνG]

/-- Criterion for a conditional law `η^∞`, form with integrals of real functions: it is enough that
`P (G ∩ ⋂ i ∈ s, {X i ∈ t i}) = ∫_G ∏ i ∈ s, η (t i) dP` for all finite `s`, measurable `t i` and
`G` in `𝓖`. -/
theorem hasConditionalLaw_infinitePi_of_integral_box [IsFiniteMeasure P] (h𝓖 : 𝓖 ≤ m) {X : ι → Ω → S}
    (hX : AEMeasurable (fun ω i ↦ X i ω) P) {η : Ω → Measure S} (hη : Measurable[𝓖] η) (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (hbox : ∀ (s : Finset ι) (t : ι → Set S), (∀ i, MeasurableSet (t i)) → ∀ G, MeasurableSet[𝓖] G →
      P.real (G ∩ ⋂ i ∈ s, X i ⁻¹' t i) = ∫ ω in G, ∏ i ∈ s, (η ω).real (t i) ∂P) :
    HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P := by
  refine hasConditionalLaw_infinitePi_of_box h𝓖 hX hη hη1 fun s t ht G hG ↦ ?_
  have h1 : ∀ᵐ ω ∂P.restrict G, ∏ i ∈ s, η ω (t i) ≤ 1 := by
    filter_upwards [ae_restrict_of_ae hη1] with ω hω
    exact Finset.prod_le_one fun i _ ↦ prob_le_one
  have hfin : ∫⁻ ω in G, ∏ i ∈ s, η ω (t i) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (b := ∫⁻ _ in G, 1 ∂P) (by simp) (lintegral_mono_ae h1)
  have hmeas : Measurable[m] fun ω ↦ ∏ i ∈ s, η ω (t i) :=
    Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_coe (ht i)).comp (hη.mono h𝓖 le_rfl)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin, ← measureReal_def, hbox s t ht G hG,
    ← integral_toReal hmeas.aemeasurable (h1.mono fun ω hω ↦ hω.trans_lt ENNReal.one_lt_top)]
  simp only [ENNReal.toReal_prod, measureReal_def]

/-- Criterion for a conditional law `η^∞`, form with conditional probabilities: it is enough that
`P (⋂ i ∈ s, {X i ∈ t i} | 𝓖) = ∏ i ∈ s, η (t i)` almost surely for all finite `s` and measurable
`t i`. -/
theorem hasConditionalLaw_infinitePi_of_condExp_box [IsFiniteMeasure P] (h𝓖 : 𝓖 ≤ m) {X : ι → Ω → S}
    (hX : AEMeasurable (fun ω i ↦ X i ω) P) {η : Ω → Measure S} (hη : Measurable[𝓖] η) (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (hbox : ∀ (s : Finset ι) (t : ι → Set S), (∀ i, MeasurableSet (t i)) →
      P⟦⋂ i ∈ s, X i ⁻¹' t i | 𝓖⟧ =ᵐ[P] fun ω ↦ ∏ i ∈ s, (η ω).real (t i)) :
    HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P := by
  refine hasConditionalLaw_infinitePi_of_integral_box h𝓖 hX hη hη1 fun s t ht G hG ↦ ?_
  have hst : MeasurableSet ((s : Set ι).pi t) := .pi s.countable_toSet fun i _ ↦ ht i
  have h1 := setIntegral_condExp h𝓖 (integrable_indicator_preimage hX hst) hG
  rw [setIntegral_indicator_preimage hX.restrict hst, Set.inter_comm _ G, preimage_pi_eq_iInter] at h1
  rw [← h1]
  exact setIntegral_congr_ae (h𝓖 G hG) ((hbox s t ht).mono fun ω hω _ ↦ hω)

/-- If the conditional law of the family `X` is `η^∞`, the conditional probability of a box is the
product of the `η (t i)`. -/
theorem condExp_box_of_hasConditionalLaw_infinitePi {X : ι → Ω → S} {η : Ω → Measure S} (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (h : HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P) (s : Finset ι) {t : ι → Set S}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    P⟦⋂ i ∈ s, X i ⁻¹' t i | 𝓖⟧ =ᵐ[P] fun ω ↦ ∏ i ∈ s, (η ω).real (t i) := by
  have h1 := h.condExp_eq ((s : Set ι).pi t) (.pi s.countable_toSet ht)
  rw [preimage_pi_eq_iInter] at h1
  filter_upwards [h1, hη1] with ω hω hω1
  rw [hω, measureReal_def, Measure.infinitePi_pi _ ht, ENNReal.toReal_prod]
  rfl

/-- If the conditional law of the family `X` is `η^∞`, the conditional law of each `X i` is `η`. -/
theorem hasConditionalLaw_apply_of_infinitePi {X : ι → Ω → S} {η : Ω → Measure S} (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (h : HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P) (i : ι) :
    HasConditionalLaw 𝓖 (X i) η P := by
  refine ⟨(measurable_pi_apply i).comp_aemeasurable h.aemeasurable, fun B hB ↦ ?_⟩
  simpa using condExp_box_of_hasConditionalLaw_infinitePi hη1 h {i} (t := fun _ ↦ B) fun _ _ ↦ hB

end Boxes

section Mixtures

variable {ι : Type*} {S : Type v} [MeasurableSpace S] {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A family of measurable maps is almost everywhere measurable as one map to the product space. -/
private lemma aemeasurable_family {X : ι → Ω → S} (hX : ∀ i, Measurable (X i)) : AEMeasurable (fun ω i ↦ X i ω) P :=
  (measurable_pi_iff.2 hX).aemeasurable

/-- Check of `IsConditionallyIID`: the variables `X i` are conditionally independent given `𝓖`, each
with the conditional law `η`. Here the `X i` are measurable for the σ-field `m` of the probability
space. -/
theorem isConditionallyIID_iff_iCondIndepField [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} {X : ι → Ω → S}
    {η : Ω → Measure S} (hX : ∀ i, Measurable[m] (X i)) :
    IsConditionallyIID 𝓖 X η P ↔ 𝓖 ≤ m ∧ Measurable[𝓖] η ∧ (∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)) ∧
      (∀ i, HasConditionalLaw 𝓖 (X i) η P) ∧ iCondIndepField 𝓖 (fun i ↦ MeasurableSpace.comap (X i) inferInstance) P := by
  classical
  constructor
  · intro h
    have hi := hasConditionalLaw_apply_of_infinitePi h.ae_isProbabilityMeasure h.hasConditionalLaw
    refine ⟨h.le, h.measurable, h.ae_isProbabilityMeasure, hi, fun s A hA ↦ ?_⟩
    choose! t ht htA using hA
    have hsets : ⋂ i ∈ s, A i = ⋂ i ∈ s, X i ⁻¹' t i := Set.iInter₂_congr fun i hi ↦ (htA i hi).symm
    rw [hsets]
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, (P⟦A i | 𝓖⟧) ω = (η ω).real (t i) := by
      rw [Finset.eventually_all]
      intro i his
      rw [← htA i his]
      exact (hi i).condExp_eq (t i) (ht i his)
    filter_upwards [condExp_box_of_hasConditionalLaw_infinitePi h.ae_isProbabilityMeasure h.hasConditionalLaw s ht, hall] with ω h1 h2
    rw [h1, Finset.prod_apply]
    exact (Finset.prod_congr rfl h2).symm
  · rintro ⟨h𝓖, hη, hη1, hi, hind⟩
    have hXm : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_family hX
    refine ⟨h𝓖, hη, hη1, hasConditionalLaw_infinitePi_of_condExp_box h𝓖 hXm hη hη1 fun s t ht ↦ ?_⟩
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, (P⟦X i ⁻¹' t i | 𝓖⟧) ω = (η ω).real (t i) := by
      rw [Finset.eventually_all]
      exact fun i _ ↦ (hi i).condExp_eq (t i) (ht i)
    filter_upwards [hind s (fun i ↦ X i ⁻¹' t i) fun i _ ↦ ⟨t i, ht i, rfl⟩, hall] with ω h1 h2
    rw [h1, Finset.prod_apply]
    exact Finset.prod_congr rfl h2

/-- Check of `IsConditionallyIID`: for a law `ν` that is not random, given the trivial σ-field, it
says that the `X i` are i.i.d. with the law `ν`. -/
theorem isConditionallyIID_bot_const_iff [IsProbabilityMeasure P] {X : ι → Ω → S} (hX : ∀ i, Measurable (X i)) {ν : Measure S}
    [IsProbabilityMeasure ν] : IsConditionallyIID ⊥ X (fun _ ↦ ν) P ↔ iIndepFun X P ∧ ∀ i, HasLaw (X i) ν P := by
  have hXm : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_family hX
  constructor
  · intro h
    have hlaw := Internal.BrownianCalculus.hasConditionalLaw_bot_iff.1 h.hasConditionalLaw
    have hi : ∀ i, HasLaw (X i) ν P := fun i ↦ Internal.BrownianCalculus.hasConditionalLaw_bot_iff.1
      (hasConditionalLaw_apply_of_infinitePi h.ae_isProbabilityMeasure h.hasConditionalLaw i)
    exact ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hi hXm).2 hlaw, hi⟩
  · rintro ⟨hind, hi⟩
    exact ⟨bot_le, measurable_const, .of_forall fun _ ↦ inferInstance,
      Internal.BrownianCalculus.hasConditionalLaw_bot_iff.2 (hind.hasLaw_infinitePi hi hXm)⟩

/-- The mass of an infinite power is at most `1`: it is `1` or the junk value `0`. -/
private lemma infinitePi_const_univ_le_one (μ : Measure S) : Measure.infinitePi (fun _ : ι ↦ μ) Set.univ ≤ 1 := by
  by_cases h : ∀ _ : ι, IsProbabilityMeasure μ
  · exact prob_le_one
  · rw [Measure.infinitePi, dite_eq_right h]
    simp

/-- Comparison of `IsIIDDirectedBy` with Mathlib's `HasCondDistrib`, for a kernel `κ` with
`κ μ = μ^∞`. Such a kernel exists by `measurable_infinitePi_const`. -/
theorem isIIDDirectedBy_iff_hasCondDistrib [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S} (hη : Measurable η)
    (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)) {κ : Kernel (Measure S) (ι → S)}
    (hκ : ∀ μ : Measure S, κ μ = Measure.infinitePi fun _ : ι ↦ μ) :
    IsIIDDirectedBy X η P ↔ HasCondDistrib (fun ω i ↦ X i ω) η κ P := by
  have hκfin : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun μ ↦ by rw [hκ]; exact infinitePi_const_univ_le_one μ⟩
  have hle : MeasurableSpace.comap η inferInstance ≤ m := hη.comap_le
  have hηc : Measurable[MeasurableSpace.comap η inferInstance] η := comap_measurable η
  have hν : Measurable[MeasurableSpace.comap η inferInstance] fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω :=
    measurable_infinitePi_const.comp hηc
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ι ↦ η ω) := by
    filter_upwards [hη1] with ω hω
    infer_instance
  have hright : ∀ (A : Set (Measure S)) (B : Set (ι → S)), MeasurableSet A → MeasurableSet B →
      (P.map η ⊗ₘ κ) (A ×ˢ B) = ∫⁻ ω in η ⁻¹' A, Measure.infinitePi (fun _ : ι ↦ η ω) B ∂P := by
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (κ.measurable_coe hB) hη]
    simp only [hκ]
  have hleft : AEMeasurable (fun ω i ↦ X i ω) P → ∀ (A : Set (Measure S)) (B : Set (ι → S)), MeasurableSet A → MeasurableSet B →
      P.map (fun ω ↦ (η ω, fun i ↦ X i ω)) (A ×ˢ B) = P (η ⁻¹' A ∩ (fun ω i ↦ X i ω) ⁻¹' B) := by
    intro hX A B hA hB
    rw [Measure.map_apply_of_aemeasurable (hη.aemeasurable.prodMk hX) (hA.prod hB)]
    rfl
  constructor
  · intro h
    have hX := h.hasConditionalLaw.aemeasurable
    have h1 := (hasConditionalLaw_iff_measure_inter_eq hle hX hν hν1).1 h.hasConditionalLaw
    refine ⟨hη.aemeasurable.prodMk hX, Measure.ext_prod fun {A B} hA hB ↦ ?_⟩
    rw [hleft hX A B hA hB, hright A B hA hB]
    exact h1 B hB _ ⟨A, hA, rfl⟩
  · intro h
    have hX : AEMeasurable (fun ω i ↦ X i ω) P := h.aemeasurable_snd
    refine ⟨hle, hηc, hη1, (hasConditionalLaw_iff_measure_inter_eq hle hX hν hν1).2 ?_⟩
    rintro B hB _ ⟨A, hA, rfl⟩
    rw [← hleft hX A B hA hB, h.map_eq, hright A B hA hB]

end Mixtures

end Kallenberg.Internal.Exchangeability
