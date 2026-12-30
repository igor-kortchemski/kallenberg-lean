/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.FourierShift
public import Kallenberg.Internal.WienerChaos.FourierReality
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Auxiliary results: Real spectral factor and autocorrelation

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`.

For a finite symmetric measure on `ℝ` with a density `g`, the Fourier transform of `√g` in `L²(ℝ)`
is real, and its autocorrelation is the characteristic function of the measure.

## Main statements

* `Kallenberg.Internal.WienerChaos.exists_memLp_ae_eq_fourier_and_charFun_eq_integral_mul`: the real
  spectral factor. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

namespace Kallenberg.Internal.WienerChaos

/-- The square root of the density of a finite measure is in `L²`. -/
private lemma memLp_sqrt_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ)) 2 volume := by
  have hm : Measurable fun x ↦ ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Measure.measurable_rnDeriv μ volume).ennreal_toReal.sqrt
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := volume)).congr (.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (Real.sq_sqrt ENNReal.toReal_nonneg).symm

/-- The density of a symmetric measure is even. -/
private lemma rnDeriv_neg_eq (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] :
    ∀ᵐ x : ℝ, μ.rnDeriv volume (-x) = μ.rnDeriv volume x := by
  have h := (measurableEmbedding_neg (α := ℝ)).rnDeriv_map μ volume
  have h₁ : μ.map (fun x ↦ -x) = μ := Measure.map_neg_eq_self μ
  have h₂ : (volume : Measure ℝ).map (fun x ↦ -x) = volume := Measure.map_neg_eq_self volume
  rw [h₁, h₂] at h
  exact h

/-- The characteristic function of a measure with a density, as an inner product of the square root
of the density with its modulation. -/
private lemma charFun_eq_inner {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    (h : MemLp (fun x ↦ ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ)) 2 volume) (t : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ))
    (hv : ∀ᵐ x : ℝ, v x = Complex.exp (↑(-(t * x)) * Complex.I) * h.toLp _ x) :
    charFun μ t = inner ℂ v (h.toLp _) := by
  rw [charFun_apply_real, ← integral_rnDeriv_smul hμ (f := fun x : ℝ ↦ Complex.exp (t * x * Complex.I)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv, h.coeFn_toLp] with x h₁ h₂
  have h₃ : ((μ.rnDeriv volume x).toReal : ℂ) =
      ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ) * ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h₄ : starRingEnd ℂ (↑(-(t * x)) * Complex.I) = t * x * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [RCLike.inner_apply, h₁, h₂, map_mul, ← Complex.exp_conj, h₄, Complex.conj_ofReal, Complex.real_smul, h₃]
  ring

/-- [kallenberg2021], formulas (7) and (8) in the proof of Proposition 14.20: let `μ` be a finite
symmetric measure with a density `g` for Lebesgue measure. Then `√g` is in `L²`, its Fourier
transform `f_s = (2π)^{-1/2} ∫ e^{isx} √g(x) dx`, taken in the sense of Plancherel, is almost
everywhere equal to a real function `f` in `L²`, and `∫ e^{itx} μ(dx) = ∫ f_s f_{s-t} ds` for every
real `t`. With Mathlib's transform `𝓕`, whose kernel is `e^{-2πixs}`, the book's transform is
`(2π)^{-1/2} 𝓕(√g)(-s/(2π))`. -/
theorem exists_memLp_ae_eq_fourier_and_charFun_eq_integral_mul {μ : Measure ℝ} [IsFiniteMeasure μ] [μ.IsNegInvariant] (hμ : μ ≪ volume) :
    ∃ (h : MemLp (fun x ↦ ((√(μ.rnDeriv volume x).toReal : ℝ) : ℂ)) 2 volume) (f : ℝ → ℝ), MemLp f 2 volume ∧
      (∀ᵐ s : ℝ, (f s : ℂ) = ((√(2 * Real.pi))⁻¹ : ℝ) * (𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-s / (2 * Real.pi))) ∧
        ∀ t, charFun μ t = ((∫ s, f s * f (s - t) : ℝ) : ℂ) := by
  have h := memLp_sqrt_rnDeriv μ
  have ha : 0 < 2 * Real.pi := Real.two_pi_pos
  have heven : ∀ᵐ x : ℝ, starRingEnd ℂ (h.toLp _ (-x)) = h.toLp _ x := by
    filter_upwards [rnDeriv_neg_eq μ, h.coeFn_toLp,
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₂, h₃, h₁, Complex.conj_ofReal]
  obtain ⟨hU, hnull⟩ := FourierReality.dilate (𝓕 (h.toLp _)) ha
  have hf : ∀ᵐ s : ℝ, (((√(2 * Real.pi))⁻¹ * ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-s / (2 * Real.pi))).re : ℝ) : ℂ) =
      ((√(2 * Real.pi))⁻¹ : ℝ) * (𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-s / (2 * Real.pi)) := by
    filter_upwards [hnull _ (FourierReality.real (h.toLp _) heven)] with s hs
    rw [Complex.ofReal_mul, hs]
  refine ⟨h, fun s ↦ (√(2 * Real.pi))⁻¹ * ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-s / (2 * Real.pi))).re,
    hU.re.const_mul _, hf, fun t ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := FourierShift.modulate (h.toLp _) t
  rw [charFun_eq_inner hμ h t v hv, ← Lp.inner_fourier_eq, L2.inner_def, ← integral_complex_ofReal]
  have hft : ∀ᵐ s : ℝ, _ := (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae hf
  have hB : ∀ᵐ s : ℝ, (((√(2 * Real.pi))⁻¹ * ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-s / (2 * Real.pi))).re *
      ((√(2 * Real.pi))⁻¹ * ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (-(s - t) / (2 * Real.pi))).re) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * inner ℂ ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (s / -(2 * Real.pi)))
        ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) (s / -(2 * Real.pi))) := by
    filter_upwards [hf, hft, hnull _ hv'] with s h₁ h₂ h₃
    have h₄ : -s / (2 * Real.pi) + t / (2 * Real.pi) = -(s - t) / (2 * Real.pi) := by ring
    have h₅ : s / -(2 * Real.pi) = -s / (2 * Real.pi) := by rw [div_neg, neg_div]
    have h₆ := congrArg (starRingEnd ℂ) h₂
    rw [← sub_eq_add_neg, Complex.conj_ofReal, map_mul, Complex.conj_ofReal] at h₆
    have h₇ : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ha.le]
    rw [Complex.ofReal_mul, h₁, h₆, h₅, h₃, h₄, RCLike.inner_apply, h₇]
    ring
  rw [integral_congr_ae hB, integral_const_mul,
    Measure.integral_comp_div (fun w ↦ inner ℂ ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) w)
      ((𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) w)) (-(2 * Real.pi)),
    abs_neg, abs_of_pos ha, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

end Kallenberg.Internal.WienerChaos
