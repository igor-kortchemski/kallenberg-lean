/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.LocalDensityChecks
public import Mathlib.Probability.Martingale.Basic

/-! # Auxiliary results: the density process is a martingale; martingales for the two measures

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section SetIntegralCriterion

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 m}

/-- A continuous-time criterion for martingales: an integrable, strongly adapted process `f` is a
martingale for a finite measure `μ` iff the integrals of `f s` and `f t` over every `𝓕 s`-measurable
set agree for all `s ≤ t`. -/
theorem martingale_iff_setIntegral_eq {f : ℝ≥0 → Ω → ℝ} (hf : StronglyAdapted 𝓕 f)
    (hint : ∀ t, Integrable (f t) μ) :
    Martingale f 𝓕 μ ↔ ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫ ω in A, f s ω ∂μ = ∫ ω in A, f t ω ∂μ := by
  constructor
  · intro h s t hst A hA
    exact h.setIntegral_eq hst hA
  · intro h
    refine ⟨hf, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t) ?_ ?_ ?_).symm
    · intro A _ _
      exact (hint s).integrableOn
    · intro A hA _
      exact h s t hst A hA
    · exact (hf s).aestronglyMeasurable

end SetIntegralCriterion

section Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- For a local density, the `Q`-integral of a nonnegative `𝓕 t`-measurable variable is its
`P`-integral weighted by `Z t`. -/
theorem lintegral_eq_lintegral_mul_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) (t : ℝ≥0)
    {Y : Ω → ℝ≥0∞} (hY : Measurable[𝓕 t] Y) :
    ∫⁻ ω, Y ω ∂Q = ∫⁻ ω, Y ω * ENNReal.ofReal (Z t ω) ∂P := by
  have htrim : Q.trim (𝓕.le t) =
      (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) :=
    (isLocalDensity_iff_trim hZ.stronglyAdapted hZ.nonneg).mp hZ t
  have hPmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (Z t ω) :=
    (hZ.stronglyAdapted t).measurable.ennreal_ofReal
  calc
    ∫⁻ ω, Y ω ∂Q = ∫⁻ ω, Y ω ∂(Q.trim (𝓕.le t)) := (lintegral_trim (𝓕.le t) hY).symm
    _ = ∫⁻ ω, Y ω ∂((P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω)) := by
      rw [htrim]
    _ = ∫⁻ ω, (ENNReal.ofReal (Z t ω) * Y ω) ∂(P.trim (𝓕.le t)) :=
      lintegral_withDensity_eq_lintegral_mul (P.trim (𝓕.le t)) hPmeas hY
    _ = ∫⁻ ω, Y ω * ENNReal.ofReal (Z t ω) ∂(P.trim (𝓕.le t)) :=
      lintegral_congr fun ω ↦ mul_comm _ _
    _ = ∫⁻ ω, Y ω * ENNReal.ofReal (Z t ω) ∂P :=
      lintegral_trim (𝓕.le t) (hY.mul hPmeas)

/-- [kallenberg2021], Lemma 19.18 (i): if `Q = Z_t · P` on `𝓕 t` for every `t`, then `Z` is a
martingale for `P`. -/
theorem martingale_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) : Martingale Z 𝓕 P := by
  refine (martingale_iff_setIntegral_eq hZ.stronglyAdapted (fun t ↦ (hZ.integrable t).1)).2 ?_
  intro s t hst A hA
  have hs := (hZ.setIntegral_eq (X := fun _ : Ω ↦ (1 : ℝ)) s measurable_const).2 hA
  have ht := (hZ.setIntegral_eq (X := fun _ : Ω ↦ (1 : ℝ)) t measurable_const).2
    (𝓕.mono hst A hA)
  simp only [one_mul] at hs ht
  exact hs.symm.trans ht

/-- [kallenberg2021], Lemma 19.18 (iii): an adapted process `X` is a martingale for `Q` iff `X Z` is
a martingale for `P`. -/
theorem martingale_iff_martingale_mul_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    Martingale X 𝓕 Q ↔ Martingale (fun t ω ↦ X t ω * Z t ω) 𝓕 P := by
  have hXstrong : StronglyAdapted 𝓕 X := fun t ↦ (hX t).stronglyMeasurable
  have hXZstrong : StronglyAdapted 𝓕 (fun t ω ↦ X t ω * Z t ω) :=
    fun t ↦ (hXstrong t).mul (hZ.stronglyAdapted t)
  constructor
  · intro h
    have hintQ : ∀ t, Integrable (X t) Q := fun t ↦ h.integrable t
    have hintP : ∀ t, Integrable (fun ω ↦ X t ω * Z t ω) P :=
      fun t ↦ (hZ.setIntegral_eq t (hX t)).1.mp (hintQ t)
    refine (martingale_iff_setIntegral_eq hXZstrong hintP).2 ?_
    intro s t hst A hA
    have hXeq : ∫ ω in A, X s ω ∂Q = ∫ ω in A, X t ω ∂Q :=
      (martingale_iff_setIntegral_eq hXstrong hintQ).1 h s t hst A hA
    rw [← (hZ.setIntegral_eq s (hX s)).2 hA,
      ← (hZ.setIntegral_eq t (hX t)).2 (𝓕.mono hst A hA)]
    exact hXeq
  · intro h
    have hintP : ∀ t, Integrable (fun ω ↦ X t ω * Z t ω) P := fun t ↦ h.integrable t
    have hintQ : ∀ t, Integrable (X t) Q :=
      fun t ↦ (hZ.setIntegral_eq t (hX t)).1.mpr (hintP t)
    refine (martingale_iff_setIntegral_eq hXstrong hintQ).2 ?_
    intro s t hst A hA
    have hXZeq : ∫ ω in A, X s ω * Z s ω ∂P = ∫ ω in A, X t ω * Z t ω ∂P :=
      (martingale_iff_setIntegral_eq hXZstrong hintP).1 h s t hst A hA
    rw [(hZ.setIntegral_eq s (hX s)).2 hA,
      (hZ.setIntegral_eq t (hX t)).2 (𝓕.mono hst A hA)]
    exact hXZeq

end Martingale

end Kallenberg.Internal.BrownianCalculus
