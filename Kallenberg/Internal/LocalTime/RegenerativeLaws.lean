/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.LocalTime.EntryTimes

/-! # Laws and regeneration of an abstract regenerative set

For a regenerative set `Ξ` with law `R` (`IsRegenerativeSet`): the entry times are optional times,
`R` is the law of the entry process, the events of the entry process known at time `0` have
probability `0` or `1`, and the regeneration property at an optional time is put in the forms used
later: for events of full measure, in integrated form, and for events. The last theorem gives a
criterion for a sequence of optional times to be unbounded. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

section Regenerative

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The set `{t ; t ≥ r, t ∈ Ξ}` has a progressive indicator. -/
private lemma isProgressive_entrySet (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (r : ℝ≥0) :
    IsProgressive 𝓕 fun t ω ↦ ({p : ℝ≥0 × Ω | r ≤ p.1 ∧ p.1 ∈ Ξ p.2}).indicator
      (fun _ ↦ (1 : ℝ)) (t, ω) := by
  intro i
  have hprog := hΞ.isProgressive i
  let A : Set (ℝ≥0 × Ω) := {p | r ≤ p.1 ∧ p.1 ∈ Ξ p.2}
  let pfun : Set.Iic i × Ω → ℝ≥0 := fun p ↦ (p.1 : ℝ≥0)
  have hval : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] pfun :=
    measurable_subtype_coe.comp measurable_fst
  have hI : MeasurableSet (Set.Ici r : Set ℝ≥0) := measurableSet_Ici
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Set.Iic i × Ω | r ≤ pfun p} := hval hI
  have heq : (fun p : Set.Iic i × Ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2))
      = {p : Set.Iic i × Ω | r ≤ pfun p}.piecewise
          (fun p : Set.Iic i × Ω ↦ (Ξ p.2).indicator (fun _ ↦ (1 : ℝ)) p.1) (fun _ ↦ 0) := by
    funext p
    rcases p with ⟨⟨t, _⟩, ω⟩
    by_cases hr : r ≤ t
    · by_cases hm : t ∈ Ξ ω <;> simp [A, Set.indicator, pfun, hr, hm]
    · simp [A, Set.indicator, pfun, hr]
  rw [heq]
  exact Measurable.piecewise hset hprog measurable_const

/-- The entry time after `r` is optional. -/
theorem isStoppingTime_entryTime (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (r : ℝ≥0) : IsStoppingTime 𝓕 fun ω ↦ entryTime (Ξ ω) r :=
  Kallenberg.isStoppingTime_debut h𝓕 (isProgressive_entrySet hΞ r)

/-- The entry time after `r` is measurable in the ambient space. -/
theorem measurable_entryTime (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (r : ℝ≥0) : Measurable fun ω ↦ entryTime (Ξ ω) r := by
  apply measurable_of_Iic
  intro t
  cases t with
  | top => simp
  | coe t =>
      exact (𝓕.le t) {ω | entryTime (Ξ ω) r ≤ (t : WithTop ℝ≥0)}
        (isStoppingTime_entryTime h𝓕 hΞ r t)

/-- The entry process `r ↦ entryTime Ξ r` is measurable. -/
theorem measurable_entryProcess (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Measurable fun ω ↦ (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) :=
  measurable_pi_iff.mpr fun r ↦ measurable_entryTime h𝓕 hΞ r

/-- The law `R` is the law of the entry process under `P`. -/
theorem entryProcess_law_eq_map (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    R = P.map (fun ω ↦ (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r)) := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  let E : Ω → (ℝ≥0 → WithTop ℝ≥0) := fun ω r ↦ entryTime (Ξ ω) r
  have hE : Measurable E := measurable_entryProcess h𝓕 hΞ
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hE hB]
  change R B = P {ω | E ω ∈ B}
  obtain ⟨hτ0, _⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (0 : ℝ≥0)
  have hshift := hΞ.condProb_shift (fun _ ↦ 0) hτ0 (fun _ ↦ 0) hB (by intro ω _; rfl)
  have hset : {ω' : Ω | entryTime {s : ℝ≥0 | (0 : ℝ≥0) + s ∈ Ξ ω'} ∈ B ∧
      (0 : WithTop ℝ≥0) ≠ ⊤} = {ω | E ω ∈ B} := by
    ext ω
    have hfun : entryTime (Ξ ω) = E ω := rfl
    simp [hfun]
  have hcond : ∀ᵐ ω ∂P, condExp hτ0.ambientSpace P
      ({ω | E ω ∈ B}.indicator (fun _ ↦ (1 : ℝ))) ω = R.real B := by
    filter_upwards [hΞ.zero_mem, hshift] with ω h0 hc
    have hc' := hc (by simp) h0
    rw [hset] at hc'
    exact hc'
  have hAmeas : MeasurableSet {ω : Ω | E ω ∈ B} := hE hB
  have hle : hτ0.ambientSpace ≤ m := fun _ h ↦ h.1
  have hIntEq := integral_congr_ae (μ := P) hcond
  have hIntL : ∫ ω, condExp hτ0.ambientSpace P
      ({ω | E ω ∈ B}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P = P.real {ω | E ω ∈ B} := by
    rw [integral_condExp hle, integral_indicator hAmeas]
    simp [measureReal_def]
  have hIntR : ∫ ω, R.real B ∂P = R.real B := by
    rw [integral_const, probReal_univ, one_smul]
  have hreal : R.real B = P.real {ω | E ω ∈ B} := by
    rw [← hIntR, ← hIntEq, hIntL]
  have hfinR : R B ≠ ⊤ := measure_ne_top R B
  have hfinP : P {ω | E ω ∈ B} ≠ ⊤ := measure_ne_top P _
  rw [← ENNReal.toReal_eq_toReal_iff' hfinR hfinP]
  simpa [Measure.real] using hreal

omit [𝓕.IsRightContinuous] in
/-- Zero-one law for entry-process events measurable at time `0`. -/
theorem entryProcess_zero_one (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B)
    (hA : MeasurableSet[𝓕 0] {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈ B}) :
    R B = 0 ∨ R B = 1 := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  let E : Ω → (ℝ≥0 → WithTop ℝ≥0) := fun ω r ↦ entryTime (Ξ ω) r
  let A : Set Ω := {ω | E ω ∈ B}
  obtain ⟨hτ0, hτ0_amb⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (0 : ℝ≥0)
  have hshift := hΞ.condProb_shift (fun _ ↦ 0) hτ0 (fun _ ↦ 0) hB (by intro ω _; rfl)
  have hset : {ω' : Ω | entryTime {s : ℝ≥0 | (0 : ℝ≥0) + s ∈ Ξ ω'} ∈ B ∧
      (0 : WithTop ℝ≥0) ≠ ⊤} = A := by
    ext ω
    have hfun : entryTime (Ξ ω) = E ω := rfl
    simp [A, hfun]
  have hcond : ∀ᵐ ω ∂P, condExp hτ0.ambientSpace P
      (A.indicator (fun _ ↦ (1 : ℝ))) ω = R.real B := by
    filter_upwards [hΞ.zero_mem, hshift] with ω h0 hc
    have hc' := hc (by simp) h0
    rw [hset] at hc'
    exact hc'
  have hAamb : MeasurableSet[hτ0.ambientSpace] A := by
    rw [hτ0_amb]
    exact hA
  have hle : hτ0.ambientSpace ≤ m := fun _ h ↦ h.1
  have hAmeas_m : MeasurableSet A := (𝓕.le 0) A hA
  have hstrong : StronglyMeasurable[hτ0.ambientSpace] (A.indicator (fun _ ↦ (1 : ℝ))) :=
    (Measurable.indicator measurable_const hAamb).stronglyMeasurable
  have hInt : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hAmeas_m
  have hceq : condExp hτ0.ambientSpace P (A.indicator (fun _ ↦ (1 : ℝ))) =
      A.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hle hstrong hInt
  have hAe : ∀ᵐ ω ∂P, (Set.indicator A (fun _ ↦ (1 : ℝ))) ω = R.real B := by
    filter_upwards [hcond] with ω hω
    rw [hceq] at hω
    exact hω
  have hreal : R.real B = 0 ∨ R.real B = 1 := by
    by_contra h
    have hc0 : R.real B ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hc1 : R.real B ≠ 1 := fun h1 ↦ h (Or.inr h1)
    have hnull : P {ω : Ω | (Set.indicator A (fun _ ↦ (1 : ℝ))) ω ≠ R.real B} = 0 :=
      ae_iff.mp hAe
    have hsub : (Set.univ : Set Ω) ⊆
        {ω : Ω | (Set.indicator A (fun _ ↦ (1 : ℝ))) ω ≠ R.real B} := by
      intro ω _
      change A.indicator (fun _ ↦ (1 : ℝ)) ω ≠ R.real B
      by_cases hmem : ω ∈ A
      · rw [Set.indicator_of_mem hmem]
        exact hc1.symm
      · rw [Set.indicator_of_notMem hmem]
        exact hc0.symm
    have huniv : P (Set.univ : Set Ω) = 0 := measure_mono_null hsub hnull
    have hone : P (Set.univ : Set Ω) = 1 := measure_univ
    rw [hone] at huniv
    exact one_ne_zero huniv
  have hfinR : R B ≠ ⊤ := measure_ne_top R B
  rcases hreal with h0 | h1
  · left
    have hto : (R B).toReal = 0 := by simpa [Measure.real] using h0
    rcases (ENNReal.toReal_eq_zero_iff (R B)).mp hto with h | h
    · exact h
    · exact absurd h hfinR
  · right
    have hto : (R B).toReal = 1 := by simpa [Measure.real] using h1
    exact (ENNReal.toReal_eq_one_iff (R B)).mp hto

omit [𝓕.IsRightContinuous] in
/-- Strong regeneration transfers an event of law `R` of full measure to all finite optional times.
-/
theorem ae_shift_event_of_measure_eq_one (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {σ : Ω → ℝ≥0}
    (hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B)
    (hR : R B = 1)
    (hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (fun r : ℝ≥0 ↦ entryTime {s : ℝ≥0 | σ ω + s ∈ Ξ ω} r) ∈ B := by
  let A : Set Ω := {ω | (fun r : ℝ≥0 ↦ entryTime {s : ℝ≥0 | σ ω + s ∈ Ξ ω} r) ∈ B}
  let F : Set Ω := {ω | τ ω ≠ ⊤}
  let f : Ω → ℝ := (A ∩ F).indicator (fun _ ↦ (1 : ℝ))
  have hle : hτ.ambientSpace ≤ m := fun _ h ↦ h.1
  have hFamb : MeasurableSet[hτ.ambientSpace] F := by
    have hm : Measurable[hτ.ambientSpace] τ := Kallenberg.Internal.Martingale.measurable_ambientSpace hτ
    have h1 : MeasurableSet[hτ.ambientSpace] (τ ⁻¹' ({⊤} : Set (WithTop ℝ≥0))ᶜ) :=
      hm (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
    have h2 : {ω : Ω | τ ω ≠ ⊤} = (τ ⁻¹' ({⊤} : Set (WithTop ℝ≥0))ᶜ) := by
      ext ω
      simp
    change MeasurableSet[hτ.ambientSpace] {ω : Ω | τ ω ≠ ⊤}
    rw [h2]
    exact h1
  have hFm : MeasurableSet F := hle F hFamb
  have hshift := hΞ.condProb_shift τ hτ σ hB hτσ
  have hset : {ω' : Ω | (fun r : ℝ≥0 ↦ entryTime {s : ℝ≥0 | σ ω' + s ∈ Ξ ω'} r) ∈ B ∧
      τ ω' ≠ ⊤} = A ∩ F := by
    ext ω
    simp [A, F]
  have hRreal : R.real B = 1 := by
    rw [Measure.real, hR]
    simp
  have hcond : ∀ᵐ ω ∂P, ω ∈ F → condExp hτ.ambientSpace P f ω = 1 := by
    filter_upwards [hshift, hFG] with ω hc hfg
    intro hFmem
    have hc' := hc hFmem (hfg hFmem)
    rw [hset] at hc'
    rw [hc', hRreal]
  by_cases hFzero : P F = 0
  · have hnotF : ∀ᵐ ω ∂P, ω ∉ F := by
      rw [ae_iff]
      simpa [F] using hFzero
    filter_upwards [hnotF] with ω hω hne
    exact absurd hne hω
  · have hInt : Integrable f P := by
      by_contra hnot
      have hzero_ce : condExp hτ.ambientSpace P f = 0 := condExp_of_not_integrable hnot
      have hnotF : ∀ᵐ ω ∂P, ω ∉ F := by
        filter_upwards [hcond] with ω hω hFmem
        have h1 := hω hFmem
        rw [hzero_ce] at h1
        norm_num at h1
      rw [ae_iff] at hnotF
      apply hFzero
      convert hnotF using 2
      ext ω
      simp [F]
    have hIntEq : ∫ ω in F, condExp hτ.ambientSpace P f ω ∂P = ∫ ω in F, f ω ∂P :=
      setIntegral_condExp hle hInt hFamb
    have hleft : ∫ ω in F, condExp hτ.ambientSpace P f ω ∂P = P.real F := by
      have hc1 : ∀ᵐ ω ∂P, ω ∈ F → condExp hτ.ambientSpace P f ω = (1 : ℝ) := hcond
      calc
        ∫ ω in F, condExp hτ.ambientSpace P f ω ∂P
            = ∫ ω in F, (1 : ℝ) ∂P := setIntegral_congr_ae hFm hc1
        _ = P.real F := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hIntf : ∫ ω in F, f ω ∂P = P.real F := by
      rw [← hIntEq, hleft]
    have hg_nonneg : 0 ≤ᵐ[P.restrict F] (fun ω ↦ (1 : ℝ) - f ω) := by
      refine ae_of_all _ ?_
      intro ω
      by_cases hω : ω ∈ A ∩ F <;> simp [f, hω]
    have hg_int : IntegrableOn (fun ω ↦ (1 : ℝ) - f ω) F P := by
      have hg : Integrable (fun ω ↦ (1 : ℝ) - f ω) P :=
        (integrable_const (1 : ℝ)).sub hInt
      exact hg.integrableOn
    have hIntg : ∫ ω in F, ((1 : ℝ) - f ω) ∂P = 0 := by
      have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) (P.restrict F) :=
        (integrable_const (1 : ℝ)).integrableOn
      have hf : Integrable f (P.restrict F) := hInt.integrableOn
      change ∫ ω, ((1 : ℝ) - f ω) ∂(P.restrict F) = 0
      rw [integral_sub h1 hf]
      have h1eq : ∫ ω, (1 : ℝ) ∂(P.restrict F) = P.real F := by
        rw [integral_const, smul_eq_mul, mul_one]
        change (P.restrict F Set.univ).toReal = (P F).toReal
        rw [Measure.restrict_apply_univ]
      have hfeq : ∫ ω, f ω ∂(P.restrict F) = P.real F := hIntf
      rw [h1eq, hfeq, sub_self]
    have hae : (fun ω ↦ (1 : ℝ) - f ω) =ᵐ[P.restrict F] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hIntg
    have hae' : ∀ᵐ ω ∂P, ω ∈ F → (fun ω ↦ (1 : ℝ) - f ω) ω = 0 :=
      (ae_restrict_iff' hFm).mp hae
    filter_upwards [hae'] with ω hω hFmem
    have hzero : (1 : ℝ) - f ω = 0 := hω hFmem
    have hfone : f ω = 1 := by linarith
    have hmem : ω ∈ A ∩ F := by
      by_contra hnot
      change ((A ∩ F).indicator (fun _ ↦ (1 : ℝ))) ω = 1 at hfone
      rw [Set.indicator_of_notMem hnot] at hfone
      norm_num at hfone
    exact hmem.1

omit [𝓕.IsRightContinuous] in
/-- Strong regeneration in integrated form: at an optional time `τ` with values in `Ξ`, an event of
positive probability of the shifted set is independent of the past, with probability given by `R`.
The function `X` stands for the past. -/
theorem integrable_and_integral_mul_shift_event (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {σ : Ω → ℝ≥0}
    (hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) (hR : R B ≠ 0)
    (hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω) :
    Integrable ({ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ))) P ∧
      ∀ X : Ω → ℝ, StronglyMeasurable[hτ.ambientSpace] X → (∀ ω, |X ω| ≤ 1) → (∀ ω, τ ω = ⊤ → X ω = 0) →
        ∫ ω, X ω * {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          R.real B * ∫ ω, X ω ∂P := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  set f : Ω → ℝ := {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) with hf
  have hle : hτ.ambientSpace ≤ m := fun _ h ↦ h.1
  have hp : R.real B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top R B)).2 hR
  have hc : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (P[f | hτ.ambientSpace]) ω = R.real B := by
    filter_upwards [hΞ.condProb_shift τ hτ σ hB hτσ, hFG] with ω h1 h2 h3
    exact h1 h3 (h2 h3)
  have hint : Integrable f P := by
    by_contra hnot
    rw [condExp_of_not_integrable hnot] at hc
    apply hnot
    refine (integrable_zero Ω ℝ P).congr ?_
    filter_upwards [hc] with ω h
    have htop : τ ω = ⊤ := by
      by_contra hne
      exact hp (h hne).symm
    exact (Set.indicator_of_notMem (fun hmem ↦ hmem.2 htop) _).symm
  refine ⟨hint, fun X hX hX1 hX0 ↦ ?_⟩
  have hpull : P[X * f | hτ.ambientSpace] =ᵐ[P] X * P[f | hτ.ambientSpace] :=
    condExp_stronglyMeasurable_mul_of_bound hle hX hint 1 (ae_of_all _ hX1)
  calc ∫ ω, X ω * f ω ∂P = ∫ ω, (P[X * f | hτ.ambientSpace]) ω ∂P := (integral_condExp hle).symm
    _ = ∫ ω, R.real B * X ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hc] with ω h1 h2
        rw [h1, Pi.mul_apply]
        by_cases htop : τ ω = ⊤
        · rw [hX0 ω htop, zero_mul, mul_zero]
        · rw [h2 htop, mul_comm]
    _ = R.real B * ∫ ω, X ω ∂P := integral_const_mul _ _

omit [𝓕.IsRightContinuous] in
/-- Strong regeneration for events: at an optional time `τ` with values in `Ξ`, the shifted set has
law `R` and is independent of the past, on `{τ < ∞}`. With `G = {τ < ∞}` this is
`P (τ < ∞, Ξ - τ ∈ B) = R B * P (τ < ∞)`. -/
theorem measureReal_inter_shift_event (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {σ : Ω → ℝ≥0}
    (hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B)
    (hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω) {G : Set Ω} (hG : MeasurableSet[hτ.ambientSpace] G)
    (hGτ : ∀ ω ∈ G, τ ω ≠ ⊤) :
    P.real (G ∩ {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B}) = R.real B * P.real G := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  by_cases hR : R B = 0
  · have hRc : R Bᶜ = 1 := by rw [prob_compl_eq_one_sub hB, hR, tsub_zero]
    have hnull : P (G ∩ {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 (ae_shift_event_of_measure_eq_one hΞ hτ hτσ hB.compl hRc hFG))
      exact fun ω hω hnot ↦ hnot (hGτ ω hω.1) hω.2
    rw [measureReal_def, measureReal_def, hnull, hR]
    simp
  · obtain ⟨hint, hX⟩ := integrable_and_integral_mul_shift_event hΞ hτ hτσ hB hR hFG
    have h := hX (G.indicator fun _ ↦ (1 : ℝ)) (Measurable.indicator measurable_const hG).stronglyMeasurable
      (fun ω ↦ by by_cases hω : ω ∈ G <;> simp [hω])
      (fun ω htop ↦ Set.indicator_of_notMem (fun hω ↦ hGτ ω hω htop) _)
    set A : Set Ω := {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B ∧ τ ω ≠ ⊤} with hA
    have hGm : MeasurableSet G := hG.1
    have hAm : NullMeasurableSet A P := by
      have hpre : A = A.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' {1} := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hpre]
      exact hint.aemeasurable.nullMeasurable (measurableSet_singleton 1)
    have hGA : G ∩ {ω | entryTime {s | σ ω + s ∈ Ξ ω} ∈ B} = G ∩ A := by
      ext ω
      exact ⟨fun hω ↦ ⟨hω.1, hω.2, hGτ ω hω.1⟩, fun hω ↦ ⟨hω.1, hω.2.1⟩⟩
    have hprod : (fun ω ↦ G.indicator (fun _ ↦ (1 : ℝ)) ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) =
        (G ∩ A).indicator fun _ ↦ (1 : ℝ) := by
      ext ω
      by_cases h1 : ω ∈ G <;> by_cases h2 : ω ∈ A <;> simp [h1, h2]
    rw [hprod, integral_indicator₀ (hGm.nullMeasurableSet.inter hAm), integral_indicator hGm] at h
    simpa [hGA] using h

/-- For a right-continuous filtration, an event of `𝓕 t` for every `t > 0` is an event of `𝓕 0`. -/
theorem measurableSet_zero_of_forall_pos {A : Set Ω}
    (hA : ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] A) : MeasurableSet[𝓕 0] A := by
  rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕), Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  exact fun j hj => hA j hj

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Almost surely, the entry time after `r` is in `Ξ` if it is finite. -/
theorem ae_untopD_entryTime_mem (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, entryTime (Ξ ω) r ≠ ⊤ → (entryTime (Ξ ω) r).untopD 0 ∈ Ξ ω := by
  filter_upwards [hΞ.mem_of_frequently] with ω hright hne
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
  have hxmem : x ∈ Ξ ω := (entryTime_mem_and_eq_self_iff hright r).1 x hx.symm
  rw [← hx]
  rw [WithTop.untopD_coe]
  exact hxmem

omit [𝓕.IsRightContinuous] in
/-- Let `ρ n` be a nondecreasing sequence of optional times with values in `Ξ`, and let `B` be an
event of positive probability for the law `R`. If the event `B` for the set shifted by `ρ n` implies
`ρ n + δ ≤ ρ (n + 1)`, for a fixed `δ > 0`, then almost surely the sequence is unbounded. The proof
shows that `E e^{-ρ n}` tends to `0` geometrically. -/
theorem ae_forall_exists_lt_of_shift_event (hΞ : IsRegenerativeSet Ξ 𝓕 R P) {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)) (hmono : ∀ n ω, ρ n ω ≤ ρ (n + 1) ω)
    (hmem : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≠ ⊤ → (ρ n ω).untopD 0 ∈ Ξ ω)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) (hRB : R B ≠ 0) {δ : ℝ≥0} (hδ : 0 < δ)
    (hstep : ∀ n, ∀ᵐ ω ∂P, ∀ x : ℝ≥0, ρ n ω = x → entryTime {s | x + s ∈ Ξ ω} ∈ B →
      ((x + δ : ℝ≥0) : WithTop ℝ≥0) ≤ ρ (n + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < ρ n ω := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  let e : WithTop ℝ≥0 → ℝ := ENNReal.expNeg
  have he_top : e ⊤ = 0 := ENNReal.expNeg_top
  have he_coe (x : ℝ≥0) : e x = Real.exp (-(x : ℝ)) := ENNReal.expNeg_coe x
  have he0 (x : WithTop ℝ≥0) : 0 ≤ e x := Kallenberg.Internal.PointProcesses.expNeg_nonneg x
  have he1 (x : WithTop ℝ≥0) : e x ≤ 1 := Kallenberg.Internal.PointProcesses.expNeg_le_one x
  have he_anti : Antitone e := fun _ _ h ↦ Kallenberg.Internal.PointProcesses.expNeg_anti h
  set p : ℝ := R.real B with hp
  have hp0 : 0 < p := lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hRB).symm
  have hp1 : p ≤ 1 := measureReal_le_one
  set c : ℝ := 1 - Real.exp (-(δ : ℝ)) with hcdef
  have hc0 : 0 < c := by
    have hlt : Real.exp (-(δ : ℝ)) < Real.exp 0 := Real.exp_lt_exp.2 (neg_neg_of_pos (NNReal.coe_pos.2 hδ))
    rw [Real.exp_zero] at hlt
    linarith
  have hc1 : c ≤ 1 := by linarith [Real.exp_nonneg (-(δ : ℝ))]
  set a : ℕ → ℝ := fun n ↦ ∫ ω, e (ρ n ω) ∂P with ha
  have hmeas (n : ℕ) : Measurable[(hρ n).ambientSpace] fun ω ↦ e (ρ n ω) :=
    he_anti.measurable.comp (Kallenberg.Internal.Martingale.measurable_ambientSpace (hρ n))
  have hsm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ e (ρ n ω)) P :=
    ((hmeas n).mono (fun _ h ↦ h.1) le_rfl).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ ω ∂P, ‖e (ρ n ω)‖ ≤ 1 := ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (he0 _)]; exact he1 _
  have hint (n : ℕ) : Integrable (fun ω ↦ e (ρ n ω)) P := Integrable.of_bound (hsm n) 1 (hbd n)
  have hle (n : ℕ) : a (n + 1) ≤ (1 - c * p) * a n := by
    obtain ⟨hfint, hfX⟩ := integrable_and_integral_mul_shift_event hΞ (hρ n) (σ := fun ω ↦ (ρ n ω).untopD 0)
      (fun ω h ↦ eq_coe_untopD h) hB hRB (hmem n)
    have hX := hfX (fun ω ↦ e (ρ n ω)) (hmeas n).stronglyMeasurable
      (fun ω ↦ by rw [abs_of_nonneg (he0 _)]; exact he1 _) (fun ω h ↦ by simp only [h, he_top])
    set f : Ω → ℝ := {ω | entryTime {s | (ρ n ω).untopD 0 + s ∈ Ξ ω} ∈ B ∧ ρ n ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) with hf
    have hXfint : Integrable (fun ω ↦ e (ρ n ω) * f ω) P := hfint.bdd_mul (c := 1) (hsm n) (hbd n)
    calc a (n + 1) ≤ ∫ ω, (e (ρ n ω) - c * (e (ρ n ω) * f ω)) ∂P := by
          refine integral_mono_ae (hint (n + 1)) ((hint n).sub (hXfint.const_mul c)) ?_
          filter_upwards [hstep n] with ω hstep
          by_cases hω : ω ∈ {ω | entryTime {s | (ρ n ω).untopD 0 + s ∈ Ξ ω} ∈ B ∧ ρ n ω ≠ ⊤}
          · have hf1 : f ω = 1 := Set.indicator_of_mem hω _
            obtain ⟨hω1, hω2⟩ := hω
            obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hω2
            rw [← hx, WithTop.untopD_coe] at hω1
            simp only [hf1, ← hx]
            refine (he_anti (hstep x hx.symm hω1)).trans (le_of_eq ?_)
            rw [he_coe, he_coe, NNReal.coe_add, neg_add, Real.exp_add, hcdef]
            ring
          · have hf0 : f ω = 0 := Set.indicator_of_notMem hω _
            simp only [hf0, mul_zero, sub_zero]
            exact he_anti (hmono n ω)
      _ = a n - c * (p * a n) := by
          rw [integral_sub (hint n) (hXfint.const_mul c), integral_const_mul, hX]
      _ = (1 - c * p) * a n := by ring
  have hκ0 : 0 ≤ 1 - c * p := by nlinarith
  have hκ1 : 1 - c * p < 1 := by nlinarith [mul_pos hc0 hp0]
  have hbound (n : ℕ) : a n ≤ (1 - c * p) ^ n * a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc a (n + 1) ≤ (1 - c * p) * a n := hle n
        _ ≤ (1 - c * p) * ((1 - c * p) ^ n * a 0) := mul_le_mul_of_nonneg_left ih hκ0
        _ = (1 - c * p) ^ (n + 1) * a 0 := by ring
  have hlim : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ he0 _) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const (a 0)
  have hN (N : ℕ) : ∀ᵐ ω ∂P, ∃ n, ((N : ℝ≥0) : WithTop ℝ≥0) < ρ n ω := by
    have hle (n : ℕ) : Real.exp (-(N : ℝ)) * P.real {ω | ∀ n, ρ n ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} ≤ a n := by
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ he0 _) (hint n) (Real.exp (-(N : ℝ))))
      refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (Real.exp_nonneg _)
      have h1 := he_anti (hω n)
      rw [he_coe] at h1
      simpa using h1
    have hzero : P.real {ω | ∀ n, ρ n ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (ge_of_tendsto' hlim hle) (Real.exp_pos _)) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at hzero
    rw [ae_iff]
    convert hzero using 3
    simp
  filter_upwards [ae_all_iff.2 hN] with ω hω t
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  obtain ⟨n, hn⟩ := hω N
  exact ⟨n, lt_of_le_of_lt (WithTop.coe_le_coe.2 hNt) hn⟩

end Regenerative

end Kallenberg.Internal.LocalTime
