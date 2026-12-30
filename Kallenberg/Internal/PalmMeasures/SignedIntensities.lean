/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.PointIntensity
public import Kallenberg.Internal.PalmMeasures.PalmConditioning
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.PalmMass
-- `import all` for the private `isVAddStationaryPair_of_ae_eq`
import all Kallenberg.Internal.PalmMeasures.InvariantAgreement
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Identify signed limiting ratios under the original law

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

section Conditional

variable {Z : Type*} {mI mZ : MeasurableSpace Z} {Q : Measure Z} {f : Z → ℝ}

/-- For a bounded function, the conditional expectations of the positive and negative parts are
finite, and their difference is the conditional expectation of the function. -/
private theorem condLExp_ofReal_sub [IsFiniteMeasure Q] (hf : Measurable f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ z ∂Q, Q⁻[fun z ↦ ENNReal.ofReal (f z) | mI] z ≠ ∞ ∧
      Q⁻[fun z ↦ ENNReal.ofReal (-f z) | mI] z ≠ ∞ ∧
      (Q⁻[fun z ↦ ENNReal.ofReal (f z) | mI] z).toReal -
        (Q⁻[fun z ↦ ENNReal.ofReal (-f z) | mI] z).toReal = Q[f | mI] z := by
  have hfin : ∀ {g : Z → ℝ}, (∀ z, |g z| ≤ C) → ∫⁻ z, ENNReal.ofReal (g z) ∂Q ≠ ∞ := by
    intro g hg
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self (g z)).trans (hg z)))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)
  have hint : ∀ {g : Z → ℝ}, Measurable g → (∀ z, |g z| ≤ C) →
      Integrable (fun z ↦ (ENNReal.ofReal (g z)).toReal) Q := fun hgm hg ↦
    integrable_toReal_of_lintegral_ne_top hgm.ennreal_ofReal.aemeasurable (hfin hg)
  have hfC' : ∀ z, |-f z| ≤ C := fun z ↦ (abs_neg (f z)).trans_le (hfC z)
  have hdiff : (fun z ↦ (ENNReal.ofReal (f z)).toReal) -
      (fun z ↦ (ENNReal.ofReal (-f z)).toReal) = f := by
    funext z
    simp only [Pi.sub_apply, ENNReal.toReal_ofReal']
    rcases le_total 0 (f z) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hneg : Measurable fun z ↦ -f z := hf.neg
  have hsub := condExp_sub (hint hf hfC) (hint hneg hfC') mI
  rw [hdiff] at hsub
  filter_upwards [condLExp_ne_top (mΩ := mI) (hfin hfC), condLExp_ne_top (mΩ := mI) (hfin hfC'),
    toReal_condLExp mI hf.ennreal_ofReal.aemeasurable (hfin hfC),
    toReal_condLExp mI hneg.ennreal_ofReal.aemeasurable (hfin hfC'), hsub] with z h1 h2 h3 h4 h5
  refine ⟨h1, h2, ?_⟩
  rw [h3, h4, h5, Pi.sub_apply]

/-- The event of `condLExp_ofReal_sub` is measurable for the conditioning σ-field. -/
private theorem measurableSet_condLExp_ofReal_sub :
    MeasurableSet[mI] {z | Q⁻[fun z ↦ ENNReal.ofReal (f z) | mI] z ≠ ∞ ∧
      Q⁻[fun z ↦ ENNReal.ofReal (-f z) | mI] z ≠ ∞ ∧
      (Q⁻[fun z ↦ ENNReal.ofReal (f z) | mI] z).toReal -
        (Q⁻[fun z ↦ ENNReal.ofReal (-f z) | mI] z).toReal = Q[f | mI] z} := by
  have h1 : Measurable[mI] Q⁻[fun z ↦ ENNReal.ofReal (f z) | mI] := measurable_condLExp _ _ _
  have h2 : Measurable[mI] Q⁻[fun z ↦ ENNReal.ofReal (-f z) | mI] := measurable_condLExp _ _ _
  have h3 : Measurable[mI] Q[f | mI] := stronglyMeasurable_condExp.measurable
  have hs1 := h1 (measurableSet_singleton ∞).compl
  have hs2 := h2 (measurableSet_singleton ∞).compl
  have hs3 := measurableSet_eq_fun (h1.ennreal_toReal.sub h2.ennreal_toReal) h3
  exact hs1.inter (hs2.inter hs3)

end Conditional

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} [IsProbabilityMeasure P]

/-- The case of a measurable mark in `SignedIntensities.parts`. -/
private theorem parts_of_measurable (hη : Measurable η) (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) :
    ∃ U V : Ω → Measure (EuclideanSpace ℝ (Fin d)),
      IsStationaryRandomMeasure U P ∧ IsStationaryRandomMeasure V P ∧
      ∀ᵐ ω ∂P,
        U ω = (ξ ω).withDensity
          (fun x ↦ ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω)))) ∧
        V ω = (ξ ω).withDensity
          (fun x ↦ ENNReal.ofReal (-f (Measure.vaddPair (-x) (ξ ω, η ω)))) ∧
        sampleIntensity U P ω ≠ ∞ ∧ sampleIntensity V P ω ≠ ∞ ∧
        ((sampleIntensity U P ω).toReal - (sampleIntensity V P ω).toReal) /
            (sampleIntensity ξ P ω).toReal =
          (modifiedPalmDistribution ξ η P)[f | Measure.vaddPairInvariants
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
  have hfC' : ∀ z, |-f z| ≤ C := fun z ↦ (abs_neg (f z)).trans_le (hfC z)
  obtain ⟨U, hU, hUeq, hUint⟩ := PointIntensity.weighted hη hξ hst hf hfC
  obtain ⟨V, hV, hVeq, hVint⟩ := PointIntensity.weighted hη hξ hst hf.neg hfC'
  have hQ : IsProbabilityMeasure (modifiedPalmDistribution ξ η P) :=
    PalmMass.probability hξ hη.aemeasurable hpos
  have hcU := condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity hξ hη hst hpos
    hf.ennreal_ofReal
  have hcV := condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity hξ hη hst hpos
    hf.neg.ennreal_ofReal
  have hgood := (InvariantAgreement.events hξ hst hpos measurableSet_condLExp_ofReal_sub).1
    (condLExp_ofReal_sub (Q := modifiedPalmDistribution ξ η P) hf hfC)
  refine ⟨U, V, hU, hV, ?_⟩
  filter_upwards [hUeq, hVeq, hUint, hVint, hcU, hcV, hgood, hpos]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Pi.neg_apply] at h2 h4 h6
  rw [← h3] at h5
  rw [← h4] at h6
  obtain ⟨h7U, h7V, h7⟩ := h7
  rw [h5] at h7U h7
  rw [h6] at h7V h7
  refine ⟨h1, h2, fun h ↦ h7U ?_, fun h ↦ h7V ?_, ?_⟩
  · rw [h, ENNReal.top_div_of_ne_top h8.2.ne]
  · rw [h, ENNReal.top_div_of_ne_top h8.2.ne]
  · rw [← h7, ENNReal.toReal_div, ENNReal.toReal_div, sub_div]

/-- For a stationary pair with `0 < ξ̄ < ∞` almost surely and a bounded measurable function `f`,
the measures with densities the positive and negative parts of `x ↦ f (θ_{-x} (ξ, η))` with respect
to `ξ` have stationary versions with finite sample intensities. The difference of these intensities,
divided by `ξ̄`, is almost surely the conditional expectation of `f` for the modified Palm
distribution, given the invariant σ-field, taken at `(ξ, η)`. -/
theorem SignedIntensities.parts (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) :
    ∃ U V : Ω → Measure (EuclideanSpace ℝ (Fin d)),
      IsStationaryRandomMeasure U P ∧ IsStationaryRandomMeasure V P ∧
      ∀ᵐ ω ∂P,
        U ω = (ξ ω).withDensity
          (fun x ↦ ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω)))) ∧
        V ω = (ξ ω).withDensity
          (fun x ↦ ENNReal.ofReal (-f (Measure.vaddPair (-x) (ξ ω, η ω)))) ∧
        sampleIntensity U P ω ≠ ∞ ∧ sampleIntensity V P ω ≠ ∞ ∧
        ((sampleIntensity U P ω).toReal - (sampleIntensity V P ω).toReal) /
            (sampleIntensity ξ P ω).toReal =
          (modifiedPalmDistribution ξ η P)[f | Measure.vaddPairInvariants
            (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
  have hη : AEMeasurable η P := (hst 0).aemeasurable_snd.snd
  have hη_eq : η =ᵐ[P] hη.mk η := hη.ae_eq_mk
  have hQ : modifiedPalmDistribution ξ η P = modifiedPalmDistribution ξ (hη.mk η) P := by
    refine Measure.bind_congr_right ?_
    filter_upwards [hη_eq] with ω hω
    rw [hω]
  obtain ⟨U, V, hU, hV, h⟩ := parts_of_measurable hη.measurable_mk hξ
    (isVAddStationaryPair_of_ae_eq hst hη_eq) hpos hf hfC
  refine ⟨U, V, hU, hV, ?_⟩
  rw [hQ]
  filter_upwards [h, hη_eq] with ω hω hηω
  rw [hηω]
  exact hω

end Kallenberg.Internal.PalmMeasures
