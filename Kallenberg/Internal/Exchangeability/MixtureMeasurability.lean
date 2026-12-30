/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions

/-! # Auxiliary results: Measurability of infinite powers, mixtures

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.MixedPowers`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

section Mixtures

variable {ι : Type*}

/-- The product of probability measures `μ i` depends measurably on the family `μ`. -/
theorem measurable_infinitePi_coe {S : ι → Type*} [∀ i, MeasurableSpace (S i)] :
    Measurable fun μ : (i : ι) → ProbabilityMeasure (S i) ↦
      Measure.infinitePi fun i ↦ (μ i : Measure (S i)) := by
  classical
  let ν : ((i : ι) → ProbabilityMeasure (S i)) → Measure ((i : ι) → S i) :=
    fun μ => Measure.infinitePi (X := S) fun i ↦ (μ i : Measure (S i))
  have hν : ∀ a, IsProbabilityMeasure (ν a) := by
    intro a
    dsimp [ν]
    infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := ν) (mβ := inferInstance)
    (S := squareCylinders fun i ↦ {t : Set (S i) | MeasurableSet t}) ?_ ?_ ?_
  · exact (generateFrom_squareCylinders (ι := ι) (α := S)).symm
  · exact isPiSystem_squareCylinders (C := fun i => {t : Set (S i) | MeasurableSet t})
      (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (fun _ ↦ MeasurableSet.univ)
  · rintro A ⟨F, t, ht, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
    rw [show (fun μ : (i : ι) → ProbabilityMeasure (S i) ↦
        ν μ ((F : Set ι).pi t)) =
        fun μ => ∏ i ∈ F, (μ i : Measure (S i)) (t i) from ?_]
    · refine Finset.measurable_prod _ fun i _ => ?_
      have h1 : Measurable fun μ : (j : ι) → ProbabilityMeasure (S j) => (μ i : Measure (S i)) :=
        measurable_subtype_coe.comp (measurable_pi_apply i)
      exact (Measure.measurable_coe (ht i)).comp h1
    · funext μ
      dsimp [ν]
      exact Measure.infinitePi_pi (μ := fun i => (μ i : Measure (S i))) (fun i _ => ht i)

variable {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], used in Theorem 27.2: the infinite power `μ^∞` of a probability measure
depends measurably on `μ`. -/
theorem measurable_infinitePi_const_coe :
    Measurable fun μ : ProbabilityMeasure S ↦ Measure.infinitePi fun _ : ι ↦ (μ : Measure S) := by
  exact (measurable_infinitePi_coe (ι := ι) (S := fun _ : ι => S)).comp
    (measurable_pi_iff.2 fun _ => measurable_id)

/-- The map `μ ↦ μ^∞` is measurable on the space of all the measures on `S`. If `μ` is not a
probability measure, `μ^∞` is the junk value `0` (for `ι` nonempty). -/
theorem measurable_infinitePi_const : Measurable fun μ : Measure S ↦ Measure.infinitePi fun _ : ι ↦ μ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hne
  · have hconst : (fun μ : Measure S ↦ Measure.infinitePi fun _ : ι ↦ μ) =
        fun _ => Measure.infinitePi (fun _ : ι => (0 : Measure S)) := by
      funext μ
      ext A _
      by_cases hAne : A.Nonempty
      · have hAuniv : A = Set.univ := by
          ext x
          simp only [Set.mem_univ, iff_true]
          obtain ⟨y, hy⟩ := hAne
          rwa [Subsingleton.elim x y]
        rw [hAuniv]
        have h1 : ∀ i : ι, IsProbabilityMeasure ((fun _ : ι => μ) i) :=
          fun i => (hι.false i).elim
        have h2 : ∀ i : ι, IsProbabilityMeasure ((fun _ : ι => (0 : Measure S)) i) :=
          fun i => (hι.false i).elim
        rw [measure_univ, measure_univ]
      · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.1 hAne
        rw [hAempty, measure_empty, measure_empty]
    rw [hconst]
    exact measurable_const
  · let s : Set (Measure S) := {μ | IsProbabilityMeasure μ}
    have hs : MeasurableSet s := ProbabilityMeasure.measurableSet_isProbabilityMeasure
    refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
    · have hmeas_toProb : Measurable fun μ : s => (⟨μ.1, μ.2⟩ : ProbabilityMeasure S) :=
        measurable_subtype_coe.subtype_mk (h := fun μ : s => μ.2)
      have hcomp : Measurable fun μ : s =>
          Measure.infinitePi (fun _ : ι => ((⟨μ.1, μ.2⟩ : ProbabilityMeasure S) : Measure S)) :=
        measurable_infinitePi_const_coe.comp hmeas_toProb
      exact hcomp
    · have hzero : (sᶜ.domRestrict (fun μ : Measure S => Measure.infinitePi fun _ : ι => μ)) =
          fun _ => (0 : Measure (ι → S)) := by
        funext μ
        have hnot : ¬ IsProbabilityMeasure μ.1 := by
          have h : μ.1 ∈ ({x : Measure S | IsProbabilityMeasure x} : Set (Measure S))ᶜ := μ.2
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at h
          exact h
        dsimp only [Set.domRestrict]
        unfold Measure.infinitePi
        rw [dite_eq_right]
        intro hgood
        exact hnot (hgood hne.some)
      rw [hzero]
      exact measurable_const

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Backward implication of the characterization of mixed i.i.d. families by an `ℝ≥0∞`-valued
integral law. -/
private lemma isMixedIID_of_forall_lintegral_infinitePi {X : ι → Ω → S}
    (hX : AEMeasurable (fun ω i ↦ X i ω) P)
    {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} {η : Ω' → Measure S}
    (hP' : IsProbabilityMeasure P') (hη : Measurable η)
    (hη_prob : ∀ᵐ ω ∂P', IsProbabilityMeasure (η ω))
    (h_law : ∀ B, MeasurableSet B →
      P ((fun ω i ↦ X i ω) ⁻¹' B) =
        ∫⁻ ω, Measure.infinitePi (fun _ : ι ↦ η ω) B ∂P') :
    IsMixedIID X P := by
  classical
  let A : Set Ω' := {ω | IsProbabilityMeasure (η ω)}
  have hA : MeasurableSet A :=
    ProbabilityMeasure.measurableSet_isProbabilityMeasure.preimage hη
  have hA_nonempty : A.Nonempty := by
    have hne : (ae P').NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P')
    obtain ⟨ω, hω⟩ := hη_prob.exists
    exact ⟨ω, hω⟩
  obtain ⟨ω₀, hω₀⟩ := hA_nonempty
  let ν₀ : ProbabilityMeasure S := ⟨η ω₀, hω₀⟩
  let η' : Ω' → ProbabilityMeasure S := fun ω =>
    if h : ω ∈ A then ⟨η ω, h⟩ else ν₀
  have hη'_meas : Measurable η' := by
    have hf : Measurable fun ω : A =>
        (⟨η ω.1, ω.2⟩ : ProbabilityMeasure S) :=
      (hη.comp measurable_subtype_coe).subtype_mk (h := fun ω : A => ω.2)
    let Ac : Set Ω' := Aᶜ
    have hg : Measurable fun _ : Ac => ν₀ := measurable_const
    have hd := Measurable.dite (s := A)
      (f := fun ω : A => (⟨η ω.1, ω.2⟩ : ProbabilityMeasure S))
      (g := fun _ : Ac => ν₀) hf hg hA
    change Measurable (fun ω : Ω' =>
      if h : ω ∈ A then (⟨η ω, h⟩ : {μ : Measure S // IsProbabilityMeasure μ}) else
        (ν₀ : {μ : Measure S // IsProbabilityMeasure μ}))
    simpa [η', A] using hd
  let Q : Measure (ProbabilityMeasure S) := P'.map η'
  have hQ : IsProbabilityMeasure Q := inferInstance
  let g : ProbabilityMeasure S → Measure (ι → S) :=
    fun μ => Measure.infinitePi (fun _ : ι => (μ : Measure S))
  have hg_meas : Measurable g := measurable_infinitePi_const_coe
  have hg_aem : AEMeasurable g Q := hg_meas.aemeasurable
  refine ⟨hX, Q, hQ, ?_⟩
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hX hB, h_law B hB]
  rw [Measure.bind_apply hB hg_aem]
  have hB_meas : Measurable fun μ : ProbabilityMeasure S => g μ B :=
    (Measure.measurable_coe hB).comp hg_meas
  dsimp only [Q]
  rw [lintegral_map hB_meas hη'_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hη_prob] with ω hω
  have hη'ω : η' ω = ⟨η ω, hω⟩ := by
    simp [η', A, hω]
    rfl
  change Measure.infinitePi (fun _ : ι => η ω) B =
      Measure.infinitePi (fun _ : ι => (η' ω : Measure S)) B
  rw [hη'ω]
  simp

/-- Check of `IsMixedIID`: the law of `X` is `E η^∞`, for a random probability measure `η` defined
on some probability space. -/
theorem isMixedIID_iff_exists_lintegral_infinitePi {X : ι → Ω → S} (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    IsMixedIID X P ↔ ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ Measurable η ∧ (∀ᵐ ω ∂P', IsProbabilityMeasure (η ω)) ∧
        ∀ B, MeasurableSet B → P ((fun ω i ↦ X i ω) ⁻¹' B) = ∫⁻ ω, Measure.infinitePi (fun _ : ι ↦ η ω) B ∂P' := by
  constructor
  · rintro ⟨_, Q, hQ, hmap⟩
    refine ⟨ProbabilityMeasure S, inferInstance, Q,
      fun μ : ProbabilityMeasure S => (μ : Measure S), hQ, measurable_subtype_coe,
      Filter.Eventually.of_forall fun μ => inferInstance, ?_⟩
    intro B hB
    let g : ProbabilityMeasure S → Measure (ι → S) :=
      fun μ => Measure.infinitePi (fun _ : ι => (μ : Measure S))
    have hg_meas : Measurable g := measurable_infinitePi_const_coe
    have hg_aem : AEMeasurable g Q := hg_meas.aemeasurable
    rw [← Measure.map_apply_of_aemeasurable hX hB, hmap,
      Measure.bind_apply hB hg_aem]
  · rintro ⟨Ω', m', P', η, hP', hη, hη_prob, h_law⟩
    exact isMixedIID_of_forall_lintegral_infinitePi hX hP' hη hη_prob h_law

/-- [kallenberg2021], after Theorem 27.2: a conditionally i.i.d. family is mixed i.i.d. -/
theorem isMixedIID_of_isConditionallyIID [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) : IsMixedIID X P := by
  classical
  have hη_meas : Measurable[m] η := h.measurable.mono h.le le_rfl
  refine @isMixedIID_of_forall_lintegral_infinitePi ι S _ Ω m P X
    h.hasConditionalLaw.aemeasurable Ω m P η
    (inferInstance : IsProbabilityMeasure P) hη_meas h.ae_isProbabilityMeasure ?_
  intro B hB
  let ν : Ω → Measure (ι → S) := fun ω => Measure.infinitePi (fun _ : ι => η ω)
  have hcond : P[Set.indicator ((fun ω i ↦ X i ω) ⁻¹' B) fun _ => (1 : ℝ) | 𝓖] =ᵐ[P]
      fun ω => (ν ω).real B := by
    simpa only [ν] using h.hasConditionalLaw.condExp_eq B hB
  have hYpre : @NullMeasurableSet Ω m ((fun ω i ↦ X i ω) ⁻¹' B) P :=
    AEMeasurable.nullMeasurableSet_preimage (m := m)
      h.hasConditionalLaw.aemeasurable hB
  have hint_lhs :
      ∫ ω, P[Set.indicator ((fun ω i ↦ X i ω) ⁻¹' B) fun _ => (1 : ℝ) | 𝓖] ω ∂P =
        P.real ((fun ω i ↦ X i ω) ⁻¹' B) := by
    rw [integral_condExp h.le]
    rw [integral_indicator₀ hYpre]
    rw [setIntegral_const]
    simp
  have hint_eq :
      ∫ ω, P[Set.indicator ((fun ω i ↦ X i ω) ⁻¹' B) fun _ => (1 : ℝ) | 𝓖] ω ∂P =
        ∫ ω, (ν ω).real B ∂P := integral_congr_ae hcond
  have hreal : P.real ((fun ω i ↦ X i ω) ⁻¹' B) = ∫ ω, (ν ω).real B ∂P := by
    rw [← hint_eq, hint_lhs]
  have hZ_int : Integrable (fun ω => (ν ω).real B) P :=
    (integrable_condExp (f := Set.indicator ((fun ω i ↦ X i ω) ⁻¹' B) fun _ => (1 : ℝ))
      (m := 𝓖) (μ := P)).congr hcond
  have hZ_nonneg : 0 ≤ᵐ[P] fun ω => (ν ω).real B :=
    Filter.Eventually.of_forall fun ω => by
      change (0 : ℝ) ≤ (ν ω).real B
      rw [Measure.real_def]
      exact ENNReal.toReal_nonneg
  calc
    P ((fun ω i ↦ X i ω) ⁻¹' B) = ENNReal.ofReal (P.real ((fun ω i ↦ X i ω) ⁻¹' B)) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    _ = ENNReal.ofReal (∫ ω, (ν ω).real B ∂P) := by rw [hreal]
    _ = ∫⁻ ω, ENNReal.ofReal ((ν ω).real B) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nonneg
    _ = ∫⁻ ω, (ν ω) B ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [h.ae_isProbabilityMeasure] with ω hω
      have hνη : IsProbabilityMeasure (ν ω) := by
        dsimp [ν]
        infer_instance
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (ν ω) B)]

/-- [kallenberg2021], after Theorem 27.2: a mixed i.i.d. family is exchangeable. -/
theorem isExchangeable_of_isMixedIID {X : ι → Ω → S} (h : IsMixedIID X P) : IsExchangeable X P := by
  classical
  obtain ⟨hX, Q, hQ, hmap⟩ := h
  let g : ProbabilityMeasure S → Measure (ι → S) :=
    fun μ => Measure.infinitePi (fun _ : ι => (μ : Measure S))
  have hg_meas : Measurable g := measurable_infinitePi_const_coe
  have hg_aem : AEMeasurable g Q := hg_meas.aemeasurable
  have hperm_meas : ∀ (p : Equiv.Perm ι),
      Measurable fun x : ι → S => fun i => x (p i) := by
    intro p
    exact measurable_pi_iff.2 fun i => measurable_pi_apply (p i)
  have hperm_g : ∀ (p : Equiv.Perm ι) (μ : ProbabilityMeasure S),
      Measure.map (fun x : ι → S => fun i => x (p i)) (g μ) = g μ := by
    intro p μ
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ι => (μ : Measure S)) (f := (p : ι → ι)) p.injective
    simpa [g] using h
  have hmap_bind : ∀ (p : Equiv.Perm ι),
      Measure.map (fun x : ι → S => fun i => x (p i)) (Q.bind g) = Q.bind g := by
    intro p
    have hpm : Measurable fun x : ι → S => fun i => x (p i) := hperm_meas p
    have h := Measure.map_bind (m := Q) (f := g)
      (g := fun x : ι → S => fun i => x (p i)) hg_aem hpm.aemeasurable
    rw [h]
    simp_rw [hperm_g p]
  have hperm : ∀ (p : Equiv.Perm ι),
      IdentDistrib (fun ω i => X (p i) ω) (fun ω i => X i ω) P P := by
    intro p
    have hpm : Measurable fun x : ι → S => fun i => x (p i) := hperm_meas p
    refine ⟨?_, hX, ?_⟩
    · simpa [Function.comp_def] using hpm.comp_aemeasurable hX
    · calc
        Measure.map (fun ω i => X (p i) ω) P
            = Measure.map ((fun x : ι → S => fun i => x (p i)) ∘
                (fun ω i => X i ω)) P := rfl
        _ = Measure.map (fun x : ι → S => fun i => x (p i))
              (Measure.map (fun ω i => X i ω) P) :=
            (AEMeasurable.map_map_of_aemeasurable (g := fun x : ι → S => fun i => x (p i))
              (f := fun ω i => X i ω) (μ := P) hpm.aemeasurable hX).symm
        _ = Measure.map (fun x : ι → S => fun i => x (p i)) (Q.bind g) := by rw [hmap]
        _ = Q.bind g := hmap_bind p
        _ = Measure.map (fun ω i => X i ω) P := hmap.symm
  intro f hf g' hg'
  rcases hf with ⟨p, rfl⟩
  rcases hg' with ⟨q, rfl⟩
  exact (hperm p).trans (hperm q).symm

/-- If `X` is conditionally i.i.d. with the law `η` given `𝓖`, it is so given any σ-field between
`σ(η)` and `𝓖`; in particular `η` is a directing random measure of `X`. -/
theorem isConditionallyIID_of_le_of_measurable [IsProbabilityMeasure P] {𝓖 𝓗 : MeasurableSpace Ω} {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) (h𝓗 : 𝓗 ≤ 𝓖) (hη : Measurable[𝓗] η) : IsConditionallyIID 𝓗 X η P := by
  classical
  have h𝓗m : 𝓗 ≤ m := h𝓗.trans h.le
  refine ⟨h𝓗m, hη, h.ae_isProbabilityMeasure, ?_⟩
  refine ⟨h.hasConditionalLaw.aemeasurable, ?_⟩
  intro B hB
  let f : Ω → ℝ := Set.indicator ((fun ω i ↦ X i ω) ⁻¹' B) fun _ => (1 : ℝ)
  let ν : Ω → Measure (ι → S) := fun ω => Measure.infinitePi (fun _ : ι => η ω)
  let g : Ω → ℝ := fun ω => (ν ω).real B
  have hcond : P[f | 𝓖] =ᵐ[P] g := by
    simpa only [f, g, ν] using h.hasConditionalLaw.condExp_eq B hB
  have hνmeas : Measurable[𝓗] ν := by
    have h := (measurable_infinitePi_const (ι := ι) (S := S)).comp hη
    simpa [ν, Function.comp_def] using h
  have hνB_meas : Measurable[𝓗] fun ω => (ν ω) B := by
    have h := (Measure.measurable_coe hB).comp hνmeas
    simpa [Function.comp_def] using h
  have hg_meas : Measurable[𝓗] g := by
    have h := Measurable.ennreal_toReal hνB_meas
    simpa [g, Measure.real_def] using h
  have hg_strong : StronglyMeasurable[𝓗] g := hg_meas.stronglyMeasurable
  have hg_int : Integrable g P :=
    (integrable_condExp (f := f) (m := 𝓖) (m₀ := m) (μ := P)).congr hcond
  have htower : P[P[f | 𝓖] | 𝓗] =ᵐ[P] P[f | 𝓗] :=
    condExp_condExp_of_le (μ := P) h𝓗 h.le
  have hstep : P[P[f | 𝓖] | 𝓗] =ᵐ[P] P[g | 𝓗] :=
    condExp_congr_ae (μ := P) hcond
  have hfinal : P[g | 𝓗] = g :=
    condExp_of_stronglyMeasurable (m := 𝓗) (m₀ := m) (μ := P) h𝓗m hg_strong hg_int
  exact htower.symm.trans (hstep.trans (Filter.EventuallyEq.of_eq hfinal))

end Mixtures

end Kallenberg.Internal.Exchangeability
