/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.Markov.Kernels
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # Auxiliary results: The visits to a state form a regenerative set

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RegenerativeSets`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}
  {a : S} {R : Measure (ℝ≥0 → S)}

/-- The indicator process of the visits `{t ; X_t = a}` is progressive when `X` is adapted with
right-continuous paths in a Polish space. -/
private lemma isProgressive_indicator_eq_of_adapted_isCadlag
    (hAd : Adapted 𝓕 X) (hCad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    IsProgressive 𝓕 fun t ω ↦ ({t : ℝ≥0 | X t ω = a}).indicator (fun _ ↦ (1 : ℝ)) t := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ dist (X t ω) a
  have hY_ad : Adapted 𝓕 Y := fun t ↦
    (continuous_id.dist continuous_const).measurable.comp (hAd t)
  have hY_rc : ∀ ω, IsRightContinuous fun t ↦ Y t ω := fun ω ↦
    (hCad ω).isRightContinuous.continuous_comp (continuous_id.dist continuous_const)
  have hY_prog : IsProgressive 𝓕 Y :=
    (Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous hY_ad.stronglyAdapted hY_rc).isProgressive
  intro s
  have hind : Measurable (fun y : ℝ ↦ ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y) :=
    (measurable_const (a := (1 : ℝ))).indicator (measurableSet_singleton (0 : ℝ))
  have hcomp := hind.comp (hY_prog s)
  convert hcomp using 1
  ext p
  simp only [Function.comp_apply, Set.indicator, Set.mem_singleton_iff, Y,
    Set.mem_ofPred_eq]
  by_cases h : X (p.1 : ℝ≥0) p.2 = a
  · simp [h]
  · have hd : dist (X (p.1 : ℝ≥0) p.2) a ≠ 0 := by
      simpa [dist_eq_zero] using h
    simp [h, hd]

/-- The entry process of the visits to `a` is measurable into the path space. -/
private lemma measurable_entryTime_of_adapted_isCadlag [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hAd : Adapted 𝓕 X) (hCad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable fun ω ↦ entryTime {t : ℝ≥0 | X t ω = a} := by
  classical
  refine measurable_pi_iff.mpr fun r ↦ ?_
  let A : Set (ℝ≥0 × Ω) := {p | r ≤ p.1 ∧ X p.1 p.2 = a}
  have hprogA : IsProgressive 𝓕 fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
    intro s
    have h1 := (isProgressive_indicator_eq_of_adapted_isCadlag (a := a) hAd hCad) s
    have h2 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 s)]
        (fun p : Set.Iic s × Ω ↦ if r ≤ (p.1 : ℝ≥0) then (1 : ℝ) else 0) := by
      have hproj : Measurable[Subtype.instMeasurableSpace.prod (𝓕 s)]
          (fun p : Set.Iic s × Ω ↦ (p.1 : ℝ≥0)) :=
        measurable_subtype_coe.comp measurable_fst
      have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 s)]
          {p : Set.Iic s × Ω | r ≤ (p.1 : ℝ≥0)} :=
        hproj (measurableSet_Ici (a := r))
      exact measurable_const.indicator hset
    have hmul := h1.mul h2
    convert hmul using 1
    ext p
    simp only [Set.indicator, Set.mem_ofPred_eq, A]
    by_cases hx : X (p.1 : ℝ≥0) p.2 = a <;> by_cases hr : r ≤ (p.1 : ℝ≥0) <;> simp [hx, hr]
  have hτA : IsStoppingTime 𝓕 (debut A) := Kallenberg.isStoppingTime_debut h𝓕 hprogA
  have hmeas : Measurable (debut A) := hτA.measurable'
  convert hmeas using 1
  ext ω
  rfl

omit [PolishSpace S] [BorelSpace S] in
/-- The law of a regenerative process started at `a` is the law of its path on `ℝ≥0 → S`,
by the regeneration property at time `0`. -/
private lemma real_measure_eq_map_path_of_isRegenerativeAt
    (hX : IsRegenerativeAt X 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, X 0 ω = a)
    {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    R.real B = (P.map fun ω ↦ fun t ↦ X t ω).real B := by
  let Xpath : Ω → (ℝ≥0 → S) := fun ω t ↦ X t ω
  have hXpath : Measurable Xpath :=
    measurable_pi_iff.mpr fun t ↦ (hX.adapted t).mono (𝓕.le t) le_rfl
  let A : Set Ω := Xpath ⁻¹' B
  have hA_meas : MeasurableSet A := hXpath hB
  let τ0 : Ω → WithTop ℝ≥0 := fun _ ↦ 0
  let σ0 : Ω → ℝ≥0 := fun _ ↦ 0
  have hτ0 : IsStoppingTime 𝓕 τ0 := isStoppingTime_const 𝓕 0
  have hcond := hX.condProb_shift τ0 hτ0 σ0 (B := B) hB (by intro ω _; rfl)
  have hcond' : ∀ᵐ ω ∂P, (P⟦A | hτ0.ambientSpace⟧) ω = R.real B := by
    filter_upwards [hcond, h0] with ω hω h0ω
    have hev : {ω' | shiftPath (σ0 ω') (fun t ↦ X t ω') ∈ B ∧ τ0 ω' ≠ ⊤} = A := by
      ext ω'
      have hshift : shiftPath (0 : ℝ≥0) (fun t ↦ X t ω') = fun t ↦ X t ω' := by
        funext s
        simp [shiftPath]
      simp only [Set.mem_ofPred_eq, A, Xpath, τ0, σ0]
      rw [hshift]
      simp
    rw [hev] at hω
    exact hω (by simp [τ0]) h0ω
  have hτ0_le : hτ0.ambientSpace ≤ m := fun _ hA => hA.1
  have hIntCond : ∫ ω, (P⟦A | hτ0.ambientSpace⟧) ω ∂P = R.real B := by
    rw [integral_congr_ae hcond', integral_const]
    simp [measureReal_def]
  have hIntInd : ∫ ω, (Set.indicator A fun _ ↦ (1 : ℝ)) ω ∂P = (P.map Xpath).real B := by
    rw [integral_indicator_const (1 : ℝ) hA_meas]
    simp [A, Measure.map_apply hXpath hB, measureReal_def, smul_eq_mul]
  have hIntEq : ∫ ω, (P⟦A | hτ0.ambientSpace⟧) ω ∂P =
      ∫ ω, (Set.indicator A fun _ ↦ (1 : ℝ)) ω ∂P :=
    integral_condExp (μ := P) (m := hτ0.ambientSpace) (m₀ := m) hτ0_le (f := Set.indicator A fun _ ↦ (1 : ℝ))
  exact hIntCond.symm.trans (hIntEq.trans hIntInd)

end Process

/-- Step for `isRegenerativeSet_of_isRegenerativeAt`: on the space of right-continuous paths with
left limits, the set of the paths whose entry times to the state `a`, as a function of the starting
time, belong to a measurable set `B` is measurable for the completion of any probability measure. -/
theorem nullMeasurableSet_entryTime {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {a : S} (μ : Measure (CadlagPath S)) [IsProbabilityMeasure μ]
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) :
    NullMeasurableSet {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B} μ := by
  let 𝓕₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (CadlagPath S)) :=
    Filtration.induced (fun (t : ℝ≥0) (x : CadlagPath S) ↦ x.1 t)
      (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (CadlagPath S)) := 𝓕₀.rightCont
  let : 𝓕.IsRightContinuous := (inferInstance : 𝓕₀.rightCont.IsRightContinuous)
  have hcomp := Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed
    (Q := μ) (𝓕 := 𝓕)
  let : (𝓕.completed μ).IsRightContinuous := hcomp.1
  let : IsProbabilityMeasure μ.completion :=
    ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩
  let X : ℝ≥0 → NullMeasurableSpace (CadlagPath S) μ → S :=
    fun t x ↦ (show CadlagPath S from x).1 t
  have hAd_ind : Adapted 𝓕 (fun (t : ℝ≥0) (x : CadlagPath S) ↦ x.1 t) :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff
      (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)).1 (Filtration.le_rightCont 𝓕₀)
  have hAd : Adapted (𝓕.completed μ) X := by
    intro t
    exact Measurable.mono (hAd_ind t)
      (Measure.le_completionWithin (𝓕 t) (𝓕.le t) μ) le_rfl
  have hCad : ∀ ω, IsCadlag fun t ↦ X t ω := fun ω ↦ (show CadlagPath S from ω).2
  have hmeas : Measurable (fun x : NullMeasurableSpace (CadlagPath S) μ ↦
      entryTime {t : ℝ≥0 | X t x = a}) :=
    measurable_entryTime_of_adapted_isCadlag (P := μ.completion) (𝓕 := 𝓕.completed μ) (X := X)
      (a := a) hcomp.2 hAd hCad
  exact hmeas hB

/-- For a regenerative process, the law of its entry process evaluated on `B` equals the law `R` of
the process evaluated on any measurable set of paths whose trace on càdlàg paths agrees almost
surely with the entry-time event. -/
private lemma real_map_entryTime_eq_real_measure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : ℝ≥0 → Ω → S} {a : S} {R : Measure (ℝ≥0 → S)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt X 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, X 0 ω = a)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B)
    {B' : Set (ℝ≥0 → S)} (hB' : MeasurableSet B')
    (hC' : (Subtype.val ⁻¹' B' : Set (CadlagPath S)) =ᵐ[P.map fun ω ↦
      (⟨fun t ↦ X t ω, hX.isCadlag ω⟩ : CadlagPath S)]
      {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B}) :
    (P.map fun ω ↦ entryTime {t : ℝ≥0 | X t ω = a}).real B = R.real B' := by
  let Xpath : Ω → (ℝ≥0 → S) := fun ω t ↦ X t ω
  let Xcad : Ω → CadlagPath S := fun ω ↦ ⟨Xpath ω, hX.isCadlag ω⟩
  let μ : Measure (CadlagPath S) := P.map Xcad
  have hXpath : Measurable Xpath :=
    measurable_pi_iff.mpr fun t ↦ (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXcad : Measurable Xcad := by
    have h := Measurable.subtype_mk (p := IsCadlag) hXpath (h := fun ω ↦ hX.isCadlag ω)
    exact h
  have hRmeas : Measurable fun ω ↦ entryTime {t : ℝ≥0 | X t ω = a} :=
    measurable_entryTime_of_adapted_isCadlag (a := a) h𝓕 hX.adapted hX.isCadlag
  let C : Set (CadlagPath S) := {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B}
  have hC_null : NullMeasurableSet C μ := nullMeasurableSet_entryTime (a := a) μ hB
  have hR'B : (P.map fun ω ↦ entryTime {t : ℝ≥0 | X t ω = a}) B =
      P {ω | entryTime {t : ℝ≥0 | X t ω = a} ∈ B} :=
    Measure.map_apply hRmeas hB
  have hμC : μ C = P {ω | entryTime {t : ℝ≥0 | X t ω = a} ∈ B} := by
    have hpre : Xcad ⁻¹' C = {ω | entryTime {t : ℝ≥0 | X t ω = a} ∈ B} := by
      ext ω
      simp [C, Xcad, Xpath]
    rw [← hpre]
    exact Measure.map_apply₀ hXcad.aemeasurable hC_null
  have hμB' : μ (Subtype.val ⁻¹' B') = (P.map Xpath) B' := by
    have hset : MeasurableSet (Subtype.val ⁻¹' B' : Set (CadlagPath S)) :=
      hB'.preimage measurable_subtype_coe
    have hpre : Xcad ⁻¹' (Subtype.val ⁻¹' B') = Xpath ⁻¹' B' := by
      ext ω
      simp [Xcad]
    rw [show μ (Subtype.val ⁻¹' B') = P (Xcad ⁻¹' (Subtype.val ⁻¹' B')) from
      Measure.map_apply hXcad hset, hpre]
    exact (Measure.map_apply hXpath hB').symm
  have hMapEq : (P.map Xpath).real B' = R.real B' :=
    (real_measure_eq_map_path_of_isRegenerativeAt hX h0 hB').symm
  calc
    (P.map fun ω ↦ entryTime {t : ℝ≥0 | X t ω = a}).real B
        = (P {ω | entryTime {t : ℝ≥0 | X t ω = a} ∈ B}).toReal := by
            rw [measureReal_def, hR'B]
    _ = (μ C).toReal := by rw [hμC]
    _ = (μ (Subtype.val ⁻¹' B')).toReal := by rw [measure_congr hC']
    _ = ((P.map Xpath) B').toReal := by rw [hμB']
    _ = (P.map Xpath).real B' := by rw [measureReal_def]
    _ = R.real B' := hMapEq

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}

/-- [kallenberg2021], before Theorem 29.7: if `X` starts at `a` and is regenerative at `a`, then the
random set `{t ≥ 0 ; X_t = a}` is regenerative. Its law is that of its entry times under the law of
`X`. -/
theorem isRegenerativeSet_of_isRegenerativeAt [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {a : S}
    {R : Measure (ℝ≥0 → S)} (hX : IsRegenerativeAt X 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, X 0 ω = a) :
    IsRegenerativeSet (fun ω ↦ {t | X t ω = a}) 𝓕 (P.map fun ω ↦ entryTime {t | X t ω = a}) P := by
  classical
  let Ξ : Ω → Set ℝ≥0 := fun ω ↦ {t : ℝ≥0 | X t ω = a}
  let R' : Measure (ℝ≥0 → WithTop ℝ≥0) := P.map fun ω ↦ entryTime (Ξ ω)
  have hProg : IsProgressive 𝓕 fun t ω ↦ (Ξ ω).indicator (fun _ ↦ (1 : ℝ)) t :=
    isProgressive_indicator_eq_of_adapted_isCadlag (a := a) hX.adapted hX.isCadlag
  have hZero : ∀ᵐ ω ∂P, 0 ∈ Ξ ω := by
    filter_upwards [h0] with ω hω
    simpa [Ξ] using hω
  have hRightClosed : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∃ᶠ s in 𝓝[>] t, s ∈ Ξ ω) → t ∈ Ξ ω := by
    filter_upwards with ω t hfreq
    change X t ω = a
    by_contra hne
    have hcont : Tendsto (fun s : ℝ≥0 ↦ X s ω) (𝓝[>] t) (𝓝 (X t ω)) :=
      (hX.isCadlag ω).isRightContinuous t
    have hopen : ({a}ᶜ : Set S) ∈ 𝓝 (X t ω) :=
      isClosed_singleton.isOpen_compl.mem_nhds hne
    have hev : ∀ᶠ s in 𝓝[>] t, X s ω ∈ ({a}ᶜ : Set S) := hcont.eventually hopen
    obtain ⟨s, hs, hsc⟩ := (hfreq.and_eventually hev).exists
    exact hsc (by simpa [Ξ] using hs)
  refine ⟨hProg, inferInstance, hZero, hRightClosed, ?_⟩
  intro τ hτ σ B hB hτσ
  let C : Set (CadlagPath S) := {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B}
  let μ : Measure (CadlagPath S) := P.map fun ω ↦
    (⟨fun t ↦ X t ω, hX.isCadlag ω⟩ : CadlagPath S)
  have hC_null : NullMeasurableSet C μ := nullMeasurableSet_entryTime (a := a) μ hB
  obtain ⟨C₁, hC₁sub, hC₁m, hC₁ae⟩ := hC_null.exists_measurable_subset_ae_eq
  obtain ⟨C₂, hC₂sup, hC₂m, hC₂ae⟩ := hC_null.exists_measurable_superset_ae_eq
  have hC₁m' : ∃ B₁ : Set (ℝ≥0 → S), MeasurableSet B₁ ∧ Subtype.val ⁻¹' B₁ = C₁ := hC₁m
  have hC₂m' : ∃ B₂ : Set (ℝ≥0 → S), MeasurableSet B₂ ∧ Subtype.val ⁻¹' B₂ = C₂ := hC₂m
  obtain ⟨B₁, hB₁, hC₁eq⟩ := hC₁m'
  obtain ⟨B₂, hB₂, hC₂eq⟩ := hC₂m'
  have hC₁ae' : (Subtype.val ⁻¹' B₁ : Set (CadlagPath S)) =ᵐ[μ] C := by
    rw [hC₁eq]
    exact hC₁ae
  have hC₂ae' : (Subtype.val ⁻¹' B₂ : Set (CadlagPath S)) =ᵐ[μ] C := by
    rw [hC₂eq]
    exact hC₂ae
  have hR₁ : R'.real B = R.real B₁ := by
    simpa [R', Ξ] using real_map_entryTime_eq_real_measure h𝓕 hX h0 hB hB₁ hC₁ae'
  have hR₂ : R'.real B = R.real B₂ := by
    simpa [R', Ξ] using real_map_entryTime_eq_real_measure h𝓕 hX h0 hB hB₂ hC₂ae'
  let σ' : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  let O₁ : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ B₁ ∧ τ ω ≠ ⊤}
  let O₂ : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ B₂ ∧ τ ω ≠ ⊤}
  let E : Set Ω := {ω | entryTime {s : ℝ≥0 | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤}
  have hσ'eq : ∀ ω, τ ω ≠ ⊤ → σ' ω = σ ω := by
    intro ω hω
    have h' := hτσ ω hω
    change (τ ω).untopD 0 = σ ω
    rw [h', WithTop.untopD_coe]
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  have hXmeas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦
    (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦
    (hX.isCadlag ω).isRightContinuous
  have hσ' : Measurable σ' := hτ.measurable'.untopD 0
  have hShiftMeas : Measurable fun ω ↦ shiftPath (σ' ω) (fun t ↦ X t ω) :=
    Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hXmeas hXrc hσ'
  let Xshift : Ω → CadlagPath S := fun ω ↦
    CadlagPath.shift (σ' ω) (⟨fun t ↦ X t ω, hX.isCadlag ω⟩ : CadlagPath S)
  have hXshift : Measurable Xshift := by
    have h := Measurable.subtype_mk (p := IsCadlag) hShiftMeas
      (h := fun ω ↦ (CadlagPath.shift (σ' ω)
        (⟨fun t ↦ X t ω, hX.isCadlag ω⟩ : CadlagPath S)).2)
    exact h
  have hO₁_eq : O₁ = {ω | shiftPath (σ' ω) (fun t ↦ X t ω) ∈ B₁ ∧ τ ω ≠ ⊤} := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [O₁, h]
    · have hσ := hσ'eq ω h
      simp [O₁, h, hσ]
  have hO₂_eq : O₂ = {ω | shiftPath (σ' ω) (fun t ↦ X t ω) ∈ B₂ ∧ τ ω ≠ ⊤} := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [O₂, h]
    · have hσ := hσ'eq ω h
      simp [O₂, h, hσ]
  have hE_eq : E = {ω | entryTime {t : ℝ≥0 | shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) t = a} ∈ B ∧
      τ ω ≠ ⊤} := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [E, h]
    · have hσ := hσ'eq ω h
      have hset : {s : ℝ≥0 | σ ω + s ∈ Ξ ω} =
          {s : ℝ≥0 | shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) s = a} := by
        ext s
        simp only [Ξ, shiftPath, Set.mem_ofPred_eq]
        rw [hσ, add_comm]
      simp [E, h, hset]
  have hO₁_meas : MeasurableSet O₁ := by
    rw [hO₁_eq]
    exact (hShiftMeas hB₁).inter hτ.measurableSet_eq_top.compl
  have hO₂_meas : MeasurableSet O₂ := by
    rw [hO₂_eq]
    exact (hShiftMeas hB₂).inter hτ.measurableSet_eq_top.compl
  let E'' : Set Ω := {ω | entryTime {t : ℝ≥0 | shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) t = a} ∈ B}
  have hE''_null : NullMeasurableSet E'' P := by
    let μshift : Measure (CadlagPath S) := P.map Xshift
    have hCshift : NullMeasurableSet {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B} μshift :=
      nullMeasurableSet_entryTime (a := a) μshift hB
    have hpre : Xshift ⁻¹' {x : CadlagPath S | entryTime {t : ℝ≥0 | x.1 t = a} ∈ B} = E'' := by
      ext ω
      simp [Xshift, E'', CadlagPath.shift, shiftPath]
    rw [← hpre]
    exact hCshift.preimage (hXshift.quasiMeasurePreserving P)
  have hE_null : NullMeasurableSet E P := by
    have hE_split : E = E'' ∩ {ω | τ ω ≠ ⊤} := by
      rw [hE_eq]
      ext ω
      simp [E'']
    rw [hE_split]
    exact hE''_null.inter hτ.measurableSet_eq_top.compl.nullMeasurableSet
  have hO₁_int : Integrable (Set.indicator O₁ fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).integrableOn.integrable_indicator hO₁_meas
  have hO₂_int : Integrable (Set.indicator O₂ fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).integrableOn.integrable_indicator hO₂_meas
  have hE_int : Integrable (Set.indicator E fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hE_null
  have hO₁_sub : O₁ ⊆ E := by
    intro ω hω
    rcases hω with ⟨hB₁w, hτne⟩
    have hσ := hσ'eq ω hτne
    refine ⟨?_, hτne⟩
    have hset : {s : ℝ≥0 | σ ω + s ∈ Ξ ω} =
        {s : ℝ≥0 | shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) s = a} := by
      ext s
      simp only [Ξ, shiftPath, Set.mem_ofPred_eq]
      rw [hσ, add_comm]
    rw [hset]
    have hshift_eq : shiftPath (σ ω) (fun t : ℝ≥0 ↦ X t ω) =
        shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) := by rw [hσ]
    have hxC₁ : Xshift ω ∈ Subtype.val ⁻¹' B₁ := by
      rw [Set.mem_preimage]
      show shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) ∈ B₁
      rwa [← hshift_eq]
    have hxC₁' : Xshift ω ∈ C₁ := by
      rw [← hC₁eq]
      exact hxC₁
    have hxC : Xshift ω ∈ C := hC₁sub hxC₁'
    simpa [C, Xshift, CadlagPath.shift] using hxC
  have hE_sub : E ⊆ O₂ := by
    intro ω hω
    rcases hω with ⟨hentry, hτne⟩
    have hσ := hσ'eq ω hτne
    refine ⟨?_, hτne⟩
    have hset : {s : ℝ≥0 | σ ω + s ∈ Ξ ω} =
        {s : ℝ≥0 | shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) s = a} := by
      ext s
      simp only [Ξ, shiftPath, Set.mem_ofPred_eq]
      rw [hσ, add_comm]
    rw [hset] at hentry
    have hxC : Xshift ω ∈ C := by
      show entryTime {t : ℝ≥0 | (Xshift ω).1 t = a} ∈ B
      simpa [Xshift, CadlagPath.shift] using hentry
    have hxC₂ : Xshift ω ∈ Subtype.val ⁻¹' B₂ := by
      rw [hC₂eq]
      exact hC₂sup hxC
    have hB₂w : shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) ∈ B₂ := hxC₂
    have hshift_eq : shiftPath (σ ω) (fun t : ℝ≥0 ↦ X t ω) =
        shiftPath (σ' ω) (fun t : ℝ≥0 ↦ X t ω) := by rw [hσ]
    rwa [hshift_eq]
  have hle₁ : (P⟦O₁ | hτ.ambientSpace⟧) ≤ᵐ[P] (P⟦E | hτ.ambientSpace⟧) := by
    refine condExp_mono hO₁_int hE_int ?_
    filter_upwards with ω
    by_cases hω : ω ∈ O₁
    · have hωE := hO₁_sub hω
      simp [Set.indicator, hω, hωE]
    · by_cases hωE : ω ∈ E <;> simp [Set.indicator, hω, hωE]
  have hle₂ : (P⟦E | hτ.ambientSpace⟧) ≤ᵐ[P] (P⟦O₂ | hτ.ambientSpace⟧) := by
    refine condExp_mono hE_int hO₂_int ?_
    filter_upwards with ω
    by_cases hω : ω ∈ E
    · have hωO := hE_sub hω
      simp [Set.indicator, hω, hωO]
    · by_cases hωO : ω ∈ O₂ <;> simp [Set.indicator, hω, hωO]
  have hcond₁ := hX.condProb_shift τ hτ σ (B := B₁) hB₁ hτσ
  have hcond₂ := hX.condProb_shift τ hτ σ (B := B₂) hB₂ hτσ
  filter_upwards [hcond₁, hcond₂, hle₁, hle₂] with ω hω₁ hω₂ hle₁ω hle₂ω hτne hσmem
  have hσmem' : X (σ ω) ω = a := by simpa [Ξ] using hσmem
  have h1 : (P⟦O₁ | hτ.ambientSpace⟧) ω = R'.real B := by
    rw [hω₁ hτne hσmem', hR₁]
  have h2 : (P⟦O₂ | hτ.ambientSpace⟧) ω = R'.real B := by
    rw [hω₂ hτne hσmem', hR₂]
  exact le_antisymm (hle₂ω.trans_eq h2) (h1.symm.trans_le hle₁ω)

end Target

end Kallenberg.Internal.LocalTime
