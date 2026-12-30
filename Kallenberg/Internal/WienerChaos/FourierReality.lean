/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Auxiliary results: Hermitian symmetry and dilation in L²

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace Kallenberg.Internal.WienerChaos.FourierReality

/-- The map `u ↦ u ∘ (-·)` on `L²(ℝ)`. -/
private noncomputable def negLp (u : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (volume : Measure ℝ)) u

/-- Continuity of the map `u ↦ u ∘ (-·)` on `L²(ℝ)`. -/
private lemma continuous_negLp :
    Continuous (negLp : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :=
  (Lp.isometry_compMeasurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))).continuous

/-- Pointwise almost everywhere formula for `u ↦ u ∘ (-·)`. -/
private lemma coeFn_negLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, negLp u x = u (-x) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    (Measure.measurePreserving_neg (volume : Measure ℝ))] with x hx
  simpa [negLp, Function.comp_def] using hx

/-- Complex conjugation on `L²(ℝ)`, viewed as a real-linear map. -/
private noncomputable def conjLp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

/-- Continuity of complex conjugation on `L²(ℝ)`. -/
private lemma continuous_conjLp :
    Continuous (conjLp : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :=
  conjLp.continuous

/-- Pointwise almost everywhere formula for complex conjugation on `L²(ℝ)`. -/
private lemma coeFn_conjLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, conjLp u x = starRingEnd ℂ (u x) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.conjCLE.toContinuousLinearMap u] with x hx
  simpa [conjLp, Complex.conjCLE_apply] using hx

/-- Complex conjugation on `L²(ℝ)` applied to a Schwartz class. -/
private lemma conjLp_toLp (φ : 𝓢(ℝ, ℂ)) :
    conjLp (φ.toLp 2) =
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (φ.toLp 2), SchwartzMap.coeFn_toLp φ 2 volume,
    SchwartzMap.coeFn_toLp
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ) 2 volume]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp [SchwartzMap.postcompCLM_apply]

/-- Reflection followed by complex conjugation is the identity on `L²` functions that are symmetric
and real-valued almost everywhere in the sense of the hypothesis. -/
private lemma conjLp_negLp_eq_self (u : Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ᵐ x : ℝ, starRingEnd ℂ (u (-x)) = u x) :
    conjLp (negLp u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (negLp u), coeFn_negLp u, hu] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- Reflection of a Schwartz class as a Schwartz class. -/
private noncomputable def negSchwartz (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv ψ

/-- Pointwise formula for reflection of a Schwartz class. -/
private lemma negSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : negSchwartz ψ x = ψ (-x) := by
  simp [negSchwartz]

/-- Complex conjugation of a Schwartz class. -/
private noncomputable def conjSchwartz (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap ψ

/-- Pointwise formula for complex conjugation of a Schwartz class. -/
private lemma conjSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjSchwartz ψ x = starRingEnd ℂ (ψ x) := by
  simp [conjSchwartz, SchwartzMap.postcompCLM_apply]

/-- Reflection of a Schwartz class as an `L²` class. -/
private lemma negLp_toLp (ψ : 𝓢(ℝ, ℂ)) : negLp (ψ.toLp 2) = (negSchwartz ψ).toLp 2 := by
  have h := Lp.toLp_compMeasurePreserving (ψ.memLp 2 volume)
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hψ : ψ.toLp 2 = MemLp.toLp ψ (ψ.memLp 2 volume) := rfl
  rw [negLp, hψ, h]
  refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
  simp [negSchwartz_apply]

/-- The Fourier transform commutes with reflection followed by complex conjugation on `L²(ℝ)`. -/
private lemma fourier_conjLp_negLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (conjLp (negLp u)) = conjLp (𝓕 u) := by
  refine DenseRange.induction_on (p := fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
    𝓕 (conjLp (negLp u)) = conjLp (𝓕 u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top) u ?_
    fun ψ ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (continuous_conjLp.comp continuous_negLp))
      (continuous_conjLp.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  · change 𝓕 (conjLp (negLp (ψ.toLp 2))) = conjLp (𝓕 (ψ.toLp 2))
    rw [negLp_toLp ψ, conjLp_toLp (negSchwartz ψ), SchwartzMap.toLp_fourier_eq]
    rw [SchwartzMap.toLp_fourier_eq, conjLp_toLp (𝓕 ψ)]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun w => ?_)
    have hL : 𝓕 (conjSchwartz (negSchwartz ψ)) w =
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) *
          starRingEnd ℂ (ψ (-v)) := by
      rw [congrFun (SchwartzMap.fourier_coe (conjSchwartz (negSchwartz ψ))) w]
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul, conjSchwartz_apply, negSchwartz_apply]
    have hR : conjSchwartz (𝓕 ψ) w =
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) *
          starRingEnd ℂ (ψ (-v)) := by
      rw [conjSchwartz_apply, congrFun (SchwartzMap.fourier_coe ψ) w]
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      have hstep : ∀ v : ℝ,
          starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • ψ v) =
            Complex.exp (↑(2 * Real.pi * v * w) * Complex.I) * starRingEnd ℂ (ψ v) := by
        intro v
        rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1
        push_cast
        ring_nf
      simp_rw [hstep]
      rw [← integral_neg_eq_self
        (fun v : ℝ => Complex.exp (↑(2 * Real.pi * v * w) * Complex.I) *
          starRingEnd ℂ (ψ v)) (volume : Measure ℝ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only
      congr 2
      push_cast
      ring_nf
    exact hL.trans hR.symm

/-- The Fourier transform of an `L²` function that is symmetric and real-valued almost everywhere
in the sense of the hypothesis is real almost everywhere. -/
theorem real (u : Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ᵐ x : ℝ, starRingEnd ℂ (u (-x)) = u x) :
    ∀ᵐ w : ℝ, (((𝓕 u) w).re : ℂ) = (𝓕 u) w := by
  have hFix : 𝓕 u = conjLp (𝓕 u) := by
    calc
      𝓕 u = 𝓕 (conjLp (negLp u)) := by rw [conjLp_negLp_eq_self u hu]
      _ = conjLp (𝓕 u) := fourier_conjLp_negLp u
  have hFix_ae : ∀ᵐ w : ℝ, (𝓕 u) w = (conjLp (𝓕 u)) w :=
    Filter.Eventually.of_forall fun w =>
      congrFun (congrArg (fun v : Lp ℂ 2 (volume : Measure ℝ) => (v : ℝ → ℂ)) hFix) w
  have h₁ : ∀ᵐ w : ℝ, (𝓕 u) w = starRingEnd ℂ ((𝓕 u) w) := by
    filter_upwards [hFix_ae, coeFn_conjLp (𝓕 u)] with w hw hc
    calc
      (𝓕 u) w = (conjLp (𝓕 u)) w := hw
      _ = starRingEnd ℂ ((𝓕 u) w) := hc
  filter_upwards [h₁] with w hw
  exact Complex.conj_eq_iff_re.mp hw.symm

/-- Dilation and reflection preserve `L²(ℝ)` and preserve null sets in the reverse direction. -/
theorem dilate (u : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (fun s : ℝ ↦ u (-s/a)) 2 volume ∧
    ∀ p : ℝ → Prop, (∀ᵐ w : ℝ, p w) → ∀ᵐ s : ℝ, p (-s/a) := by
  let r : ℝ := -a⁻¹
  have hr : r ≠ 0 := by
    simp [r, ha.ne']
  have hmap : Measure.map (fun s : ℝ => -s / a) (volume : Measure ℝ) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ ℝ)⁻¹| • (volume : Measure ℝ) := by
    have hfun : (fun s : ℝ => -s / a) = fun s : ℝ => r • s := by
      ext s
      simp only [r, smul_eq_mul]
      ring
    rw [hfun, Measure.map_addHaar_smul (volume : Measure ℝ) hr]
  constructor
  · have hc : ENNReal.ofReal |(r ^ Module.finrank ℝ ℝ)⁻¹| ≠ ∞ := ENNReal.ofReal_ne_top
    have hu_map : MemLp u 2 (Measure.map (fun s : ℝ => -s / a) (volume : Measure ℝ)) := by
      rw [hmap]
      exact (Lp.memLp u).smul_measure hc
    have hcomp := hu_map.comp_of_map (f := fun s : ℝ => -s / a)
      (by fun_prop : AEMeasurable (fun s : ℝ => -s / a) (volume : Measure ℝ))
    simpa [Function.comp_def] using hcomp
  · intro p hp
    have hp_map : ∀ᵐ w ∂Measure.map (fun s : ℝ => -s / a) (volume : Measure ℝ), p w := by
      rw [hmap]
      exact Measure.ae_smul_measure hp _
    exact ae_of_ae_map (by fun_prop : AEMeasurable (fun s : ℝ => -s / a) (volume : Measure ℝ)) hp_map

end Kallenberg.Internal.WienerChaos.FourierReality
