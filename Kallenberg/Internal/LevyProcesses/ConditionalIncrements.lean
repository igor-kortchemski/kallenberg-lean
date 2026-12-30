/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.KilledSubordinatorIncrements

/-! # The conditional laws of the increments of a process with values in `[0, ∞]`

The condition of [kallenberg2021], Lemma 16.13, on the conditional laws of the increments of a
process `X` given its past, on the event that `X` is finite.

* `measure_inter_sub_mem_eq_mul_of_condExp`: the condition in integrated form.
* `condExp_of_isExtendedSubordinator_extension`: the condition holds for an extended subordinator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

section CondExpInterface

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- If, given the past up to time `s` and on `{X_s < ∞}`, the increment `X_{s+t} - X_s` has the law
of `X_t`, then for every event `A` of the past,
`P(A, X_s < ∞, X_{s+t} - X_s ∈ B) = P(A, X_s < ∞) P(X_t ∈ B)`. -/
lemma measure_inter_sub_mem_eq_mul_of_condExp
    (hXm : ∀ t, Measurable (X t))
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {B : Set ℝ≥0∞} (hB : MeasurableSet B)
    {A : Set Ω} (hA : MeasurableSet[Filtration.induced X hXm s] A) :
    P (A ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
      P (A ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B} := by
  let 𝓗 : Filtration ℝ≥0 m := Filtration.induced X hXm
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ B}
  let c : ℝ := P.real {ω | X t ω ∈ B}
  have hFm : MeasurableSet F := measurableSet_lt (hXm s) measurable_const
  have hEm : MeasurableSet E := ((hXm (s + t)).sub (hXm s)) hB
  have hAamb : MeasurableSet A := (𝓗.le s) A hA
  have hAFe : MeasurableSet (A ∩ F) := hAamb.inter hFm
  have hFe : MeasurableSet (A ∩ F ∩ E) := hAFe.inter hEm
  have hXs_ind : Measurable[𝓗 s] (X s) := by
    have hle : MeasurableSpace.comap (X s) inferInstance ≤ 𝓗 s := by
      change MeasurableSpace.comap (X s) inferInstance ≤
        ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
      exact le_iSup₂_of_le s le_rfl le_rfl
    exact Measurable.of_comap_le hle
  have hF_ind : MeasurableSet[𝓗 s] F := by
    have hlt : MeasurableSet {x : ℝ≥0∞ | x < ∞} := measurableSet_lt measurable_id measurable_const
    exact hXs_ind hlt
  have hAF_ind : MeasurableSet[𝓗 s] (A ∩ F) := hA.inter hF_ind
  have hf_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hEm
  -- Integrate the almost-sure identity over `A ∩ F`.
  have hstep1 : ∫ ω in A ∩ F, (condExp (𝓗 s) P (E.indicator (fun _ ↦ (1 : ℝ)))) ω ∂P =
      ∫ ω in A ∩ F, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    setIntegral_condExp (𝓗.le s) hf_int hAF_ind
  have hstep2 : ∫ ω in A ∩ F, (condExp (𝓗 s) P (E.indicator (fun _ ↦ (1 : ℝ)))) ω ∂P = c * P.real (A ∩ F) := by
    have hcongr := setIntegral_congr_ae hAFe (f := condExp (𝓗 s) P (E.indicator (fun _ ↦ (1 : ℝ))))
      (g := fun _ ↦ c) (μ := P) ?_
    · rw [hcongr, setIntegral_const, smul_eq_mul]
      ring
    · filter_upwards [hC s t hs ht B hB] with ω hω hmem
      exact hω hmem.2
  have hstep3 : ∫ ω in A ∩ F, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A ∩ F ∩ E) := by
    rw [setIntegral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]
  have hreal : P.real (A ∩ F ∩ E) = c * P.real (A ∩ F) := by
    rw [← hstep3, ← hstep1, hstep2]
  have h1 : P (A ∩ F ∩ E) = ENNReal.ofReal (P.real (A ∩ F ∩ E)) :=
    (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  have h2 : P (A ∩ F) = ENNReal.ofReal (P.real (A ∩ F)) :=
    (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  have h3 : P {ω | X t ω ∈ B} = ENNReal.ofReal (P.real {ω | X t ω ∈ B}) :=
    (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  rw [h1, h2, h3, hreal, ENNReal.ofReal_mul (measureReal_nonneg), mul_comm]

/-- The converse direction: the integrated form implies the condition on the conditional laws of the
increments. -/
private lemma condExp_indicator_eq_of_measure_inter_mul
    (hXm : ∀ t, Measurable (X t))
    (hint : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B →
      ∀ A : Set Ω, MeasurableSet[Filtration.induced X hXm s] A →
        P (A ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
          P (A ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, X s ω < ∞ →
      (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω =
        P.real {ω' | X t ω' ∈ B} := by
  classical
  let 𝓗 : Filtration ℝ≥0 m := Filtration.induced X hXm
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ B}
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  let f' : Ω → ℝ := (F ∩ E).indicator (fun _ ↦ (1 : ℝ))
  let c : ℝ := P.real {ω | X t ω ∈ B}
  let g : Ω → ℝ := F.indicator (fun _ ↦ c)
  have hFm : MeasurableSet F := measurableSet_lt (hXm s) measurable_const
  have hEm : MeasurableSet E := ((hXm (s + t)).sub (hXm s)) hB
  have hFEm : MeasurableSet (F ∩ E) := hFm.inter hEm
  have hXs_ind : Measurable[𝓗 s] (X s) := by
    have hle : MeasurableSpace.comap (X s) inferInstance ≤ 𝓗 s := by
      change MeasurableSpace.comap (X s) inferInstance ≤
        ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
      exact le_iSup₂_of_le s le_rfl le_rfl
    exact Measurable.of_comap_le hle
  have hF_ind : MeasurableSet[𝓗 s] F := by
    have hlt : MeasurableSet {x : ℝ≥0∞ | x < ∞} := measurableSet_lt measurable_id measurable_const
    exact hXs_ind hlt
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hEm
  have hf'_int : Integrable f' P := (integrable_const (1 : ℝ)).indicator hFEm
  have hg_int : Integrable g P := (integrable_const c).indicator hFm
  have hgm : AEStronglyMeasurable[𝓗 s] g P := by
    have hmeas : Measurable[𝓗 s] g :=
      (measurable_const (a := c)).indicator hF_ind
    exact hmeas.aestronglyMeasurable
  have hg_eq : ∀ A : Set Ω, MeasurableSet[𝓗 s] A → P A < ∞ →
      ∫ x in A, g x ∂P = ∫ x in A, f' x ∂P := by
    intro A hA _
    have hAamb : MeasurableSet A := (𝓗.le s) A hA
    have hpub := hint s t hs ht B hB A hA
    have hreal : P.real (A ∩ F ∩ E) = P.real (A ∩ F) * c := by
      change (P (A ∩ F ∩ E)).toReal = (P (A ∩ F)).toReal * (P {ω | X t ω ∈ B}).toReal
      rw [hpub, ENNReal.toReal_mul]
    calc
      ∫ x in A, g x ∂P = ∫ x in A ∩ F, c ∂P := by
        rw [show g = F.indicator (fun _ ↦ c) from rfl, setIntegral_indicator hFm]
      _ = P.real (A ∩ F) * c := by
        rw [setIntegral_const, smul_eq_mul]
      _ = P.real (A ∩ F ∩ E) := hreal.symm
      _ = P.real (A ∩ (F ∩ E)) := by rw [Set.inter_assoc]
      _ = ∫ x in A ∩ (F ∩ E), (1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x in A, f' x ∂P := by
        rw [show f' = (F ∩ E).indicator (fun _ ↦ (1 : ℝ)) from rfl,
          setIntegral_indicator hFEm]
  have hae1 : g =ᵐ[P] condExp (𝓗 s) P f' :=
    ae_eq_condExp_of_forall_setIntegral_eq (𝓗.le s) hf'_int
      (fun A _ _ ↦ hg_int.integrableOn) hg_eq hgm
  have hae2 : condExp (𝓗 s) P f' =ᵐ[P] F.indicator (condExp (𝓗 s) P f) := by
    have hf'eq : f' = F.indicator f := (Set.indicator_indicator F E (fun _ ↦ (1 : ℝ))).symm
    rw [hf'eq]
    exact condExp_indicator hf_int hF_ind
  have hae : g =ᵐ[P] F.indicator (condExp (𝓗 s) P f) := hae1.trans hae2
  filter_upwards [hae] with ω hω hFmem
  have hω' : c = (F.indicator (condExp (𝓗 s) P f)) ω := by
    have hgω : g ω = c := by simp [g, F, hFmem]
    rw [← hgω]
    exact hω
  have hFmem' : ω ∈ F := hFmem
  simpa [F, f, E, c, hFmem'] using hω'.symm

end CondExpInterface

section Reverse

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
/-- Step for the converse of the characterization of extended subordinators: if the process is an
extended subordinator on an extension of the probability space, then the integrated form of its
conditional increment law holds on the base space. -/
private lemma measure_inter_sub_mem_of_isExtendedSubordinator_extension
    (hXm : ∀ t, Measurable (X t))
    {Ω' : Type u} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (hX' : IsExtendedSubordinator (fun t ω ↦ X t (π ω)) P')
    {s t : ℝ≥0} {B : Set ℝ≥0∞} (hB : MeasurableSet B)
    {A : Set Ω} (hA : MeasurableSet[Filtration.induced X hXm s] A) :
    P (A ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
      P (A ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B} := by
  let Y : ℝ≥0 → Ω' → ℝ≥0∞ := fun r ω' => X r (π ω')
  have hYm : ∀ r, Measurable (Y r) := fun r => (hXm r).comp hπ.measurable
  have hle : (Filtration.induced X hXm s).comap π ≤ Filtration.induced Y hYm s := by
    change (⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance).comap π ≤
      ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (Y r) inferInstance
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun r => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hr => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun r (_ : r ≤ s) => MeasurableSpace.comap (Y r) inferInstance) r hr
  have hpre : ∀ C : Set Ω, MeasurableSet C → P' (π ⁻¹' C) = P C := by
    intro C hC
    rw [← hπ.map_eq, Measure.map_apply hπ.measurable hC]
  have hA' : MeasurableSet[Filtration.induced Y hYm s] (π ⁻¹' A) := by
    have h1 : MeasurableSet[(Filtration.induced X hXm s).comap π] (π ⁻¹' A) :=
      MeasurableSpace.measurableSet_comap.2 ⟨A, hA, rfl⟩
    exact hle _ h1
  have h' := measure_inter_sub_mem_of_isExtendedSubordinator hYm hX' (s := s) (t := t) hB hA'
  have hE : {ω' : Ω' | Y s ω' < ∞} = π ⁻¹' {ω : Ω | X s ω < ∞} := rfl
  have hF : {ω' : Ω' | Y (s + t) ω' - Y s ω' ∈ B} =
      π ⁻¹' {ω : Ω | X (s + t) ω - X s ω ∈ B} := rfl
  have hG : {ω' : Ω' | Y t ω' ∈ B} = π ⁻¹' {ω : Ω | X t ω ∈ B} := rfl
  rw [hE, hF, hG] at h'
  have hinter1 : π ⁻¹' A ∩ π ⁻¹' {ω : Ω | X s ω < ∞} ∩
      π ⁻¹' {ω : Ω | X (s + t) ω - X s ω ∈ B} =
      π ⁻¹' (A ∩ {ω : Ω | X s ω < ∞} ∩ {ω : Ω | X (s + t) ω - X s ω ∈ B}) := by
    ext x; simp
  have hinter2 : π ⁻¹' A ∩ π ⁻¹' {ω : Ω | X s ω < ∞} = π ⁻¹' (A ∩ {ω | X s ω < ∞}) := by
    ext x; simp
  have hmeasA : MeasurableSet (A ∩ {ω : Ω | X s ω < ∞} ∩ {ω : Ω | X (s + t) ω - X s ω ∈ B}) :=
    (((Filtration.induced X hXm).le s A hA).inter (measurableSet_lt (hXm s) measurable_const)).inter
      (((hXm (s + t)).sub (hXm s)) hB)
  have hmeasB : MeasurableSet (A ∩ {ω : Ω | X s ω < ∞}) :=
    ((Filtration.induced X hXm).le s A hA).inter (measurableSet_lt (hXm s) measurable_const)
  have hmeasX : MeasurableSet {ω : Ω | X t ω ∈ B} := (hXm t) hB
  rw [hinter1, hpre _ hmeasA, hinter2, hpre _ hmeasB, hpre _ hmeasX] at h'
  exact h'

/-- [kallenberg2021], Lemma 16.13, the reverse implication: if `X` is an extended subordinator on an
extension of the probability space, then, given the past up to time `s` and on `{X_s < ∞}`, the
increment `X_{s+t} - X_s` has the law of `X_t`. -/
lemma condExp_of_isExtendedSubordinator_extension
    (hXm : ∀ t, Measurable (X t))
    {Ω' : Type u} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (hX' : IsExtendedSubordinator (fun t ω ↦ X t (π ω)) P')
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, X s ω < ∞ →
      (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω =
        P.real {ω' | X t ω' ∈ B} := by
  exact condExp_indicator_eq_of_measure_inter_mul hXm
    (fun s t _ _ B hB A hA =>
      measure_inter_sub_mem_of_isExtendedSubordinator_extension hXm hπ hX' hB hA)
    hs ht hB

end Reverse

end Kallenberg.Internal.LevyProcesses
