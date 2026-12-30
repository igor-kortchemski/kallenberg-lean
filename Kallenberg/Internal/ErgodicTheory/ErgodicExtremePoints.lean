/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InvariantSetConditionalExpectations
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Order.CountableSeparating
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! # Auxiliary results: The ergodic measures are the extreme points of the invariant measures

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S}

/-- A probability measure that is almost everywhere invariant under a measurable flow and whose
level sets have trivial measure is almost everywhere constant. -/
private theorem ae_eq_const_of_ergodicFamily_of_forall_comp_ae_eq
    (hT : IsMeasurableFlow T) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : ErgodicFamily T μ)
    {f : S → ℝ≥0∞} (hf : Measurable f) (hf_inv : ∀ s, f ∘ T s =ᵐ[μ] f) :
    ∃ c : ℝ≥0∞, f =ᵐ[μ] Function.const S c := by
  have hlevel : ∀ c : ℝ≥0∞,
      μ (f ⁻¹' Set.Iio c) = 0 ∨ μ (f ⁻¹' Set.Iio c)ᶜ = 0 := by
    intro c
    let A : Set S := f ⁻¹' Set.Iio c
    have hAmeas : MeasurableSet A := hf measurableSet_Iio
    have hAae : ∀ s, T s ⁻¹' A =ᵐ[μ] A := by
      intro s
      have h := (hf_inv s).preimage (Set.Iio c)
      simpa only [A, Set.preimage_comp] using h
    obtain ⟨I, hI, hAI⟩ :=
      exists_measurableSet_jointInvariants_ae_eq_of_forall_preimage_ae_eq hT hAmeas hAae
    obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
    rcases hμ.measure_eq_zero_or hImeas hIinv with hI0 | hI0
    · left
      exact (measure_congr hAI).trans hI0
    · right
      exact (measure_congr (EventuallyEqSet.compl hAI)).trans hI0
  have hsep : ∀ U : Set ℝ≥0∞, U ∈ Set.range (Set.Iio : ℝ≥0∞ → Set ℝ≥0∞) →
      (∀ᵐ x ∂μ, f x ∈ U) ∨ (∀ᵐ x ∂μ, f x ∉ U) := by
    rintro U ⟨c, rfl⟩
    rcases hlevel c with h0 | htop
    · right
      simpa using measure_eq_zero_iff_ae_notMem.mp h0
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp htop] with x hx
      simpa using hx
  exact Filter.exists_eventuallyEq_const_of_forall_separating
    (l := ae μ) (f := f)
    (p := fun U : Set ℝ≥0∞ => U ∈ Set.range (Set.Iio : ℝ≥0∞ → Set ℝ≥0∞)) hsep

/-- On a probability space whose invariant family is ergodic, two invariant probability measures
related by absolute continuity are equal. -/
private theorem eq_of_absolutelyContinuous_of_ergodicFamily
    (hT : IsMeasurableFlow T) {μ ν : Measure S} (hμ : IsProbabilityMeasure μ)
    (hμerg : ErgodicFamily T μ) (hν : IsProbabilityMeasure ν)
    (hνinv : ∀ s, MeasurePreserving (T s) ν ν) (hνμ : ν ≪ μ) : ν = μ := by
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  let f : S → ℝ≥0∞ := ν.rnDeriv μ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν μ
  have hf_inv : ∀ s, f ∘ T s =ᵐ[μ] f := by
    intro s
    exact (hνinv s).rnDeriv_comp_aeEq (hμerg.measurePreserving s)
  obtain ⟨c, hc⟩ :=
    ae_eq_const_of_ergodicFamily_of_forall_comp_ae_eq hT hμerg hf_meas hf_inv
  have hν_eq : ν = c • μ := by
    ext s hs
    calc
      ν s = ∫⁻ x in s, f x ∂μ := (Measure.setLIntegral_rnDeriv hνμ s).symm
      _ = ∫⁻ x in s, c ∂μ :=
        lintegral_congr_ae (hc.filter_mono (ae_mono Measure.restrict_le_self))
      _ = c * μ s := setLIntegral_const s c
      _ = (c • μ) s := by rw [Measure.smul_apply, smul_eq_mul]
  have hc_one : c = 1 := by
    have h1 : (c • μ) Set.univ = 1 := by
      rw [← hν_eq]
      exact hν.measure_univ
    rw [Measure.smul_apply, hμ.measure_univ, smul_eq_mul, mul_one] at h1
    exact h1
  simpa [hc_one] using hν_eq

/-- An ergodic probability measure of a measurable flow is an extreme point of the invariant
probability measures. -/
private theorem mem_extremePoints_of_ergodicFamily_of_flow
    (hT : IsMeasurableFlow T) {μ : Measure S}
    (hμ : μ ∈ {ν : Measure S | IsProbabilityMeasure ν ∧ ErgodicFamily T ν}) :
    μ ∈ Set.extremePoints ℝ≥0∞
      {ν : Measure S | IsProbabilityMeasure ν ∧ ∀ s, MeasurePreserving (T s) ν ν} := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨hμ.1, hμ.2.measurePreserving⟩, ?_⟩
  intro ν₁ hν₁ ν₂ _ hseg
  rcases hseg with ⟨a, b, ha, _hb, _hab, hsum⟩
  have hν₁μ : ν₁ ≪ μ := by
    rw [← hsum]
    exact (Measure.absolutelyContinuous_smul ha.ne').add_right (b • ν₂)
  exact eq_of_absolutelyContinuous_of_ergodicFamily hT hμ.1 hμ.2 hν₁.1 hν₁.2 hν₁μ

/-- An extreme point of the invariant probability measures of a measurable flow is an ergodic
measure. -/
private theorem ergodicFamily_of_mem_extremePoints_of_flow {μ : Measure S}
    (hμ : μ ∈ Set.extremePoints ℝ≥0∞
      {ν : Measure S | IsProbabilityMeasure ν ∧ ∀ s, MeasurePreserving (T s) ν ν}) :
    ErgodicFamily T μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1.1
  have hinv : ∀ s, MeasurePreserving (T s) μ μ := hμ.1.2
  have : IsProbabilityMeasure μ := hprob
  refine ⟨hinv, ?_⟩
  intro I hImeas hIinv
  by_contra h
  push Not at h
  obtain ⟨hI0, hIc0⟩ := h
  let ν₁ : Measure S := ProbabilityTheory.cond μ I
  let ν₂ : Measure S := ProbabilityTheory.cond μ Iᶜ
  have hν₁prob : IsProbabilityMeasure ν₁ := ProbabilityTheory.cond_isProbabilityMeasure hI0
  have hν₂prob : IsProbabilityMeasure ν₂ :=
    ProbabilityTheory.cond_isProbabilityMeasure hIc0
  have hν₁inv : ∀ s, MeasurePreserving (T s) ν₁ ν₁ := by
    intro s
    have h := (hinv s).restrict_preimage hImeas
    rw [hIinv s] at h
    simpa [ν₁, ProbabilityTheory.cond] using h.smul_measure (μ I)⁻¹
  have hν₂inv : ∀ s, MeasurePreserving (T s) ν₂ ν₂ := by
    intro s
    have hpre : T s ⁻¹' Iᶜ = Iᶜ := by rw [Set.preimage_compl, hIinv s]
    have h := (hinv s).restrict_preimage hImeas.compl
    rw [hpre] at h
    simpa [ν₂, ProbabilityTheory.cond] using h.smul_measure (μ Iᶜ)⁻¹
  have hν₁P : ν₁ ∈ {ν : Measure S | IsProbabilityMeasure ν ∧ ∀ s, MeasurePreserving (T s) ν ν} :=
    ⟨hν₁prob, hν₁inv⟩
  have hν₂P : ν₂ ∈ {ν : Measure S | IsProbabilityMeasure ν ∧ ∀ s, MeasurePreserving (T s) ν ν} :=
    ⟨hν₂prob, hν₂inv⟩
  have hsum : μ I • ν₁ + μ Iᶜ • ν₂ = μ := by
    have h1 : μ I • ν₁ = μ.restrict I := by
      simp only [ν₁, ProbabilityTheory.cond, smul_smul]
      rw [ENNReal.mul_inv_cancel hI0 (measure_ne_top μ I), one_smul]
    have h2 : μ Iᶜ • ν₂ = μ.restrict Iᶜ := by
      simp only [ν₂, ProbabilityTheory.cond, smul_smul]
      rw [ENNReal.mul_inv_cancel hIc0 (measure_ne_top μ Iᶜ), one_smul]
    rw [h1, h2, Measure.restrict_add_restrict_compl hImeas]
  have hseg : μ ∈ openSegment ℝ≥0∞ ν₁ ν₂ := by
    refine ⟨μ I, μ Iᶜ, pos_iff_ne_zero.mpr hI0, pos_iff_ne_zero.mpr hIc0, ?_, hsum⟩
    exact (measure_add_measure_compl hImeas).trans hprob.measure_univ
  have hν₁eq : ν₁ = μ := hμ.2 hν₁P hν₂P hseg
  have hzero : ν₁ Iᶜ = 0 := by
    change ProbabilityTheory.cond μ I Iᶜ = 0
    rw [ProbabilityTheory.cond_apply hImeas]
    simp
  rw [hν₁eq] at hzero
  exact hIc0 hzero

/-- [kallenberg2021], Theorem 25.24 (i) (Krylov and Bogolioubov): the probability measures that are
invariant under a measurable flow `(T_s)`, `s ∈ ℝ^d`, form a convex set, whose extreme points are
the ergodic measures. The coefficients of convex combinations are in `[0, ∞]`, as in Mathlib's
`Ergodic.iff_mem_extremePoints`; since their sum is `1`, they are in `[0, 1]`. The space `S` need
not be a Borel space. -/
theorem convex_and_extremePoints_invariant_eq_ergodicFamily (hT : IsMeasurableFlow T) :
    Convex ℝ≥0∞ {μ : Measure S | IsProbabilityMeasure μ ∧ ∀ s, MeasurePreserving (T s) μ μ} ∧
      Set.extremePoints ℝ≥0∞ {μ : Measure S | IsProbabilityMeasure μ ∧ ∀ s, MeasurePreserving (T s) μ μ} =
        {μ : Measure S | IsProbabilityMeasure μ ∧ ErgodicFamily T μ} := by
  refine ⟨?_, ?_⟩
  · rw [convex_iff_add_mem]
    intro μ hμ ν hν a b _ha _hb hab
    refine ⟨?_, ?_⟩
    · refine ⟨?_⟩
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        hμ.1.measure_univ, hν.1.measure_univ, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, hab]
    · intro s
      exact ((hμ.2 s).smul_measure a).add_measure ((hν.2 s).smul_measure b)
  · ext μ
    constructor
    · intro hμ
      exact ⟨hμ.1.1, ergodicFamily_of_mem_extremePoints_of_flow hμ⟩
    · intro hμ
      exact mem_extremePoints_of_ergodicFamily_of_flow hT hμ

end Kallenberg.Internal.ErgodicTheory
