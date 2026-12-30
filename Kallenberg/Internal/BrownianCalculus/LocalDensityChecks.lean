/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results

The density process on every σ-field of the filtration: form with traces, existence, uniqueness.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DensityChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem trim_eq_withDensity_of_isLocalDensity {Z : ℝ≥0 → Ω → ℝ} (h : IsLocalDensity 𝓕 P Q Z) (t : ℝ≥0) :
    Q.trim (𝓕.le t) = (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) := by
  refine @Measure.ext Ω (𝓕 t) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq (𝓕.le t) hA, withDensity_apply _ hA]
  have hmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z t ω) :=
    (h.stronglyAdapted.adapted t).ennreal_ofReal
  rw [setLIntegral_trim (𝓕.le t) hmeas hA]
  exact h.measure_eq t A hA

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Check of `IsLocalDensity`: for an adapted process that is nonnegative almost surely, it is the
equality `Q = Z_t · P` between the restrictions to `𝓕 t`, for every `t`. -/
theorem isLocalDensity_iff_trim {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) (h0 : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω) :
    IsLocalDensity 𝓕 P Q Z ↔
      ∀ t, Q.trim (𝓕.le t) = (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) := by
  constructor
  · intro h t
    exact trim_eq_withDensity_of_isLocalDensity h t
  · intro h
    refine ⟨hZ, h0, fun t A hA ↦ ?_⟩
    have hAt := congrArg (fun μ : @Measure Ω (𝓕 t) ↦ μ A) (h t)
    rw [withDensity_apply _ hA] at hAt
    have hmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z t ω) :=
      (hZ.adapted t).ennreal_ofReal
    rw [trim_measurableSet_eq (𝓕.le t) hA, setLIntegral_trim (𝓕.le t) hmeas hA] at hAt
    exact hAt

end Checks

end Kallenberg.Internal.BrownianCalculus

namespace MeasureTheory

namespace IsLocalDensity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- On each `𝓕 t`, a local density sends every `P`-null event to a `Q`-null event. -/
theorem absolutelyContinuous_on (hZ : IsLocalDensity 𝓕 P Q Z) {t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) (hPA : P A = 0) : Q A = 0 := by
  rw [hZ.measure_eq t A hA]
  exact setLIntegral_measure_zero A (fun ω ↦ ENNReal.ofReal (Z t ω)) hPA

/-- For `X` measurable for `𝓕 t`, `X` is integrable for `Q` iff `X * Z t` is integrable for `P`, and
their integrals agree on every `𝓕 t`-measurable set. -/
theorem setIntegral_eq (hZ : IsLocalDensity 𝓕 P Q Z) (t : ℝ≥0) {X : Ω → ℝ} (hX : Measurable[𝓕 t] X) :
    (Integrable X Q ↔ Integrable (fun ω ↦ X ω * Z t ω) P) ∧
      ∀ {A : Set Ω}, MeasurableSet[𝓕 t] A →
        ∫ ω in A, X ω ∂Q = ∫ ω in A, X ω * Z t ω ∂P := by
  have hXstrong : StronglyMeasurable[𝓕 t] X := hX.stronglyMeasurable
  have hZstrong : StronglyMeasurable[𝓕 t] (Z t) := hZ.stronglyAdapted t
  have htrim : ∀ t, Q.trim (𝓕.le t) =
      (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) :=
    fun t ↦ Kallenberg.Internal.BrownianCalculus.trim_eq_withDensity_of_isLocalDensity hZ t
  have hnonneg : ∀ᵐ ω ∂(P.trim (𝓕.le t)), 0 ≤ Z t ω :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable (𝓕.le t) stronglyMeasurable_const hZstrong (hZ.nonneg t)
  have hmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z t ω) := hZstrong.measurable.ennreal_ofReal
  have hcongr : (fun ω ↦ (ENNReal.ofReal (Z t ω)).toReal • X ω)
      =ᵐ[P.trim (𝓕.le t)] (fun ω ↦ X ω * Z t ω) := by
    filter_upwards [hnonneg] with ω hω
    rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]
  constructor
  · constructor
    · intro hXQ
      have h1 : Integrable X (Q.trim (𝓕.le t)) := hXQ.trim (𝓕.le t) hXstrong
      rw [htrim t] at h1
      have h2 : Integrable (fun ω ↦ (ENNReal.ofReal (Z t ω)).toReal • X ω) (P.trim (𝓕.le t)) :=
        (integrable_withDensity_iff_integrable_smul' hmeas (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
      have h3 : Integrable (fun ω ↦ X ω * Z t ω) (P.trim (𝓕.le t)) :=
        (integrable_congr hcongr).mp h2
      exact integrable_of_integrable_trim (𝓕.le t) h3
    · intro hXZP
      have h3 : Integrable (fun ω ↦ X ω * Z t ω) (P.trim (𝓕.le t)) :=
        hXZP.trim (𝓕.le t) (hXstrong.mul hZstrong)
      have h2 : Integrable (fun ω ↦ (ENNReal.ofReal (Z t ω)).toReal • X ω) (P.trim (𝓕.le t)) :=
        (integrable_congr hcongr).mpr h3
      have h1 : Integrable X ((P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω)) :=
        (integrable_withDensity_iff_integrable_smul' hmeas (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr h2
      rw [← htrim t] at h1
      exact integrable_of_integrable_trim (𝓕.le t) h1
  · intro A hA
    have hQtrim : ∫ ω in A, X ω ∂Q = ∫ ω in A, X ω ∂(Q.trim (𝓕.le t)) :=
      setIntegral_trim (𝓕.le t) hXstrong hA
    have hPtrim : ∫ ω in A, X ω * Z t ω ∂P = ∫ ω in A, X ω * Z t ω ∂(P.trim (𝓕.le t)) :=
      setIntegral_trim (𝓕.le t) (hXstrong.mul hZstrong) hA
    rw [hQtrim, hPtrim, htrim t]
    have hstep : ∫ ω in A, X ω ∂((P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω))
        = ∫ ω in A, (ENNReal.ofReal (Z t ω)).toReal • X ω ∂(P.trim (𝓕.le t)) :=
      @setIntegral_withDensity_eq_setIntegral_toReal_smul Ω ℝ (𝓕 t) _ _ _ _
        A hmeas (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) X hA
    rw [hstep]
    exact setIntegral_congr_ae hA (hcongr.mono fun ω hω _ ↦ hω)

/-- For a local density process and a probability `Q`, `Z t` is integrable for `P` with integral
`1`. -/
theorem integrable (hZ : IsLocalDensity 𝓕 P Q Z) [IsProbabilityMeasure Q] (t : ℝ≥0) :
    Integrable (Z t) P ∧ ∫ ω, Z t ω ∂P = 1 := by
  have hX : Measurable[𝓕 t] (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
  have hset := hZ.setIntegral_eq t hX
  have hintQ : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hintP : Integrable (fun ω ↦ (1 : ℝ) * Z t ω) P := hset.1.mp hintQ
  have hint : Integrable (Z t) P := by simpa using hintP
  refine ⟨hint, ?_⟩
  have hA := hset.2 (A := Set.univ) (MeasurableSet.univ (α := Ω) (m := 𝓕 t))
  -- The set integral over univ is the full integral.
  rw [setIntegral_univ, setIntegral_univ] at hA
  have h1 : ∫ ω, (1 : ℝ) ∂Q = 1 := by
    rw [integral_const]
    simp [Measure.real_def]
  have hcongr : (fun ω ↦ (1 : ℝ) * Z t ω) = fun ω ↦ Z t ω := by
    funext ω; simp
  rw [h1, hcongr] at hA
  exact hA.symm

end IsLocalDensity

end MeasureTheory

namespace Kallenberg.Internal.BrownianCalculus

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

set_option linter.unusedSectionVars false in -- the main statement assumes the probability instances
/-- [kallenberg2021], before Lemma 19.18: a process `Z` with `Q = Z_t · P` on `𝓕 t` for every `t`
exists iff `Q ≪ P` on every `𝓕 t`; each `Z_t` is then unique almost surely for `P`, hence for `Q`.
-/
theorem exists_isLocalDensity_iff_and_unique :
    ((∃ Z : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z) ↔
        ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z → IsLocalDensity 𝓕 P Q Z' →
        ∀ t, Z t =ᵐ[P] Z' t ∧ Z t =ᵐ[Q] Z' t := by
  constructor
  · constructor
    · rintro ⟨Z, hZ⟩ t A hA hPA
      exact hZ.absolutelyContinuous_on hA hPA
    · intro hQP
      let f : (t : ℝ≥0) → Ω → ℝ≥0∞ := fun t ↦
        Measure.rnDeriv (Q.trim (𝓕.le t)) (P.trim (𝓕.le t))
      let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ (f t ω).toReal
      have hmeas : ∀ t, StronglyMeasurable[𝓕 t] (Z t) := by
        intro t
        exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).stronglyMeasurable
      have hnonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω :=
        fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
      have htrim : ∀ t, Q.trim (𝓕.le t) =
          (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) := by
        intro t
        have hAC : Q.trim (𝓕.le t) ≪ P.trim (𝓕.le t) := by
          refine Measure.AbsolutelyContinuous.mk ?_
          intro A hA hPA
          rw [trim_measurableSet_eq (𝓕.le t) hA] at hPA
          rw [trim_measurableSet_eq (𝓕.le t) hA]
          exact hQP t A hA hPA
        have hwd : (P.trim (𝓕.le t)).withDensity (f t) = Q.trim (𝓕.le t) :=
          Measure.withDensity_rnDeriv_eq _ _ hAC
        rw [← hwd]
        refine withDensity_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top (Q.trim (𝓕.le t)) (P.trim (𝓕.le t))] with ω hω
        exact (ENNReal.ofReal_toReal hω.ne).symm
      refine ⟨Z, (isLocalDensity_iff_trim hmeas hnonneg).mpr htrim⟩
  · intro Z Z' hZ hZ' t
    have hP : Z t =ᵐ[P] Z' t := by
      have hZmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z t ω) :=
        (hZ.stronglyAdapted.adapted t).ennreal_ofReal
      have hZ'meas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z' t ω) :=
        (hZ'.stronglyAdapted.adapted t).ennreal_ofReal
      have hEqTrim : (fun ω ↦ ENNReal.ofReal (Z t ω))
          =ᵐ[P.trim (𝓕.le t)] (fun ω ↦ ENNReal.ofReal (Z' t ω)) := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hZmeas hZ'meas ?_
        intro s hs _
        rw [setLIntegral_trim (𝓕.le t) hZmeas hs, setLIntegral_trim (𝓕.le t) hZ'meas hs,
          ← hZ.measure_eq t s hs, ← hZ'.measure_eq t s hs]
      have hEqP : (fun ω ↦ ENNReal.ofReal (Z t ω))
          =ᵐ[P] (fun ω ↦ ENNReal.ofReal (Z' t ω)) := ae_eq_of_ae_eq_trim hEqTrim
      filter_upwards [hEqP, hZ.nonneg t, hZ'.nonneg t] with ω hω hZω hZ'ω
      exact (ENNReal.ofReal_eq_ofReal_iff hZω hZ'ω).mp hω
    refine ⟨hP, ?_⟩
    have hN : MeasurableSet[𝓕 t] {ω | Z t ω ≠ Z' t ω} :=
      ((hZ.stronglyAdapted t).measurableSet_eq_fun (hZ'.stronglyAdapted t)).compl
    have hPN : P {ω | Z t ω ≠ Z' t ω} = 0 := by
      rw [← ae_iff]
      exact hP
    exact hZ.absolutelyContinuous_on hN hPN

end Checks

end Kallenberg.Internal.BrownianCalculus
