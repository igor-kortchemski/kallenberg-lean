/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.Holder

/-! # Auxiliary results: Translation and modulation on vector-valued L²

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`.

The Fourier transform on `L²(ℝ)`, for functions with values in a complex Hilbert space, exchanges
translations and modulations. Both identities are first proved between classes, on the dense range
of the Schwartz functions, and only then evaluated almost everywhere.

## Main statements

* `Kallenberg.Internal.WienerChaos.FourierShift.translate`: the Fourier transform of a translate.
* `Kallenberg.Internal.WienerChaos.FourierShift.modulate`: the Fourier transform of a modulated
  function. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform ComplexInnerProductSpace SchwartzMap

namespace Kallenberg.Internal.WienerChaos.FourierShift

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The translation `u ↦ u (· + a)` on `L²(ℝ)`. -/
private noncomputable def shift (a : ℝ) (u : Lp F 2 (volume : Measure ℝ)) : Lp F 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun x ↦ x + a) (measurePreserving_add_right volume a) u

omit [InnerProductSpace ℂ F] in
private lemma continuous_shift (a : ℝ) : Continuous (shift (F := F) a) :=
  (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume a)).continuous

omit [InnerProductSpace ℂ F] in
private lemma coeFn_shift (a : ℝ) (u : Lp F 2 (volume : Measure ℝ)) : ∀ᵐ x : ℝ, shift a u x = u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

private lemma shift_toLp (a : ℝ) (ψ : 𝓢(ℝ, F)) :
    shift a (ψ.toLp 2) = (SchwartzMap.compSubConstCLM ℂ (-a) ψ).toLp 2 := by
  refine (Lp.toLp_compMeasurePreserving (ψ.memLp 2 volume) (measurePreserving_add_right volume a)).trans ?_
  refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
  simp [sub_neg_eq_add]

private lemma memLp_phase (a : ℝ) :
    MemLp (fun w : ℝ ↦ Complex.exp (↑(2 * Real.pi * a * w) * Complex.I)) ∞ volume :=
  memLp_top_of_bound (by fun_prop) 1 (.of_forall fun w ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-- The multiplication by `w ↦ exp (2πiaw)` on `L²(ℝ)`. -/
private noncomputable def phase (a : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2 ((memLp_phase a).toLp _)

private lemma coeFn_phase (a : ℝ) (u : Lp F 2 (volume : Measure ℝ)) :
    ∀ᵐ w : ℝ, phase a u w = Complex.exp (↑(2 * Real.pi * a * w) * Complex.I) • u w := by
  have h : phase a u =
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holder 2 ((memLp_phase a).toLp _) u := rfl
  rw [h]
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).coeFn_holder (r := 2)
    ((memLp_phase a).toLp _) u, (memLp_phase a).coeFn_toLp] with w h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.lsmul_apply]

private lemma fourier_compSubConst(a : ℝ) (ψ : 𝓢(ℝ, F)) (w : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ (-a) ψ) w = Complex.exp (↑(2 * Real.pi * a * w) * Complex.I) • 𝓕 ψ w := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) (ψ : ℝ → F) a) w
  have h₀ : (SchwartzMap.compSubConstCLM ℂ (-a) ψ : ℝ → F) = (ψ : ℝ → F) ∘ fun v ↦ v + a := by
    ext x
    simp [sub_neg_eq_add]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, h₀]
  refine h.trans ?_
  rw [Circle.smul_def, Real.fourierChar_apply, innerₗ_apply_apply, Real.inner_apply,
    ← mul_assoc]
  rfl

private lemma fourierInv_compSubConst (a : ℝ) (ψ : 𝓢(ℝ, F)) (w : ℝ) :
    𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-a) ψ) w =
      Complex.exp (↑(2 * Real.pi * (-a) * w) * Complex.I) • 𝓕⁻ ψ w := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (-innerₗ ℝ) (ψ : ℝ → F) a) w
  have h₀ : (SchwartzMap.compSubConstCLM ℂ (-a) ψ : ℝ → F) = (ψ : ℝ → F) ∘ fun v ↦ v + a := by
    ext x
    simp [sub_neg_eq_add]
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, h₀]
  refine h.trans ?_
  rw [Circle.smul_def, Real.fourierChar_apply, LinearMap.neg_apply, LinearMap.neg_apply, innerₗ_apply_apply,
    Real.inner_apply, ← neg_mul, ← mul_assoc]
  rfl

variable [CompleteSpace F]

private lemma fourier_shift (a : ℝ) (u : Lp F 2 (volume : Measure ℝ)) : 𝓕 (shift a u) = phase a (𝓕 u) := by
  refine DenseRange.induction_on (p := fun u : Lp F 2 (volume : Measure ℝ) ↦ 𝓕 (shift a u) = phase a (𝓕 u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top) u ?_ fun ψ ↦ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ F).continuous.comp (continuous_shift a))
      ((phase a).continuous.comp (Lp.fourierTransformₗᵢ ℝ F).continuous)
  · rw [SchwartzMap.toLpCLM_apply, shift_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (SchwartzMap.compSubConstCLM ℂ (-a) ψ)) 2 volume,
      SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, coeFn_phase a ((𝓕 ψ).toLp 2)] with w h₁ h₂ h₃
    rw [h₁, h₃, h₂, fourier_compSubConst]

private lemma fourierInv_shift (a : ℝ) (u : Lp F 2 (volume : Measure ℝ)) :
    𝓕⁻ (shift a u) = phase (-a) (𝓕⁻ u) := by
  refine DenseRange.induction_on (p := fun u : Lp F 2 (volume : Measure ℝ) ↦ 𝓕⁻ (shift a u) = phase (-a) (𝓕⁻ u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top) u ?_ fun ψ ↦ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ F).symm.continuous.comp (continuous_shift a))
      ((phase (-a)).continuous.comp (Lp.fourierTransformₗᵢ ℝ F).symm.continuous)
  · rw [SchwartzMap.toLpCLM_apply, shift_toLp, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
    refine Lp.ext ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-a) ψ)) 2 volume,
      SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, coeFn_phase (-a) ((𝓕⁻ ψ).toLp 2)] with w h₁ h₂ h₃
    rw [h₁, h₃, h₂, fourierInv_compSubConst]

/-- The Fourier transform on `L²(ℝ)`, for functions with values in a complex Hilbert space, changes
the translation `u ↦ u (· + a)` into the multiplication by `w ↦ exp (2πiaw)`. -/
theorem translate {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure ℝ)) (a : ℝ) :
    ∃ v : Lp F 2 (volume : Measure ℝ),
      (∀ᵐ x : ℝ, v x = u (x + a)) ∧
      ∀ᵐ w : ℝ, (𝓕 v) w = Complex.exp (↑(2 * Real.pi * a * w) * Complex.I) • (𝓕 u) w := by
  refine ⟨shift a u, coeFn_shift a u, ?_⟩
  rw [fourier_shift]
  exact coeFn_phase a (𝓕 u)

/-- The Fourier transform on `L²(ℝ)` changes the multiplication by `x ↦ exp (-itx)` into the
translation by `t / (2π)`. -/
theorem modulate (u : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) :
    ∃ v : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ x : ℝ, v x = Complex.exp (↑(-(t * x)) * Complex.I) * u x) ∧
      ∀ᵐ w : ℝ, (𝓕 v) w = (𝓕 u) (w + t / (2 * Real.pi)) := by
  refine ⟨𝓕⁻ (shift (t / (2 * Real.pi)) (𝓕 u)), ?_, ?_⟩
  · rw [fourierInv_shift, FourierTransform.fourierInv_fourier_eq]
    filter_upwards [coeFn_phase (-(t / (2 * Real.pi))) u] with x hx
    have h : 2 * Real.pi * -(t / (2 * Real.pi)) * x = -(t * x) := by
      have := Real.two_pi_pos.ne'
      field_simp
    rw [hx, h, smul_eq_mul]
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact coeFn_shift _ (𝓕 u)

end Kallenberg.Internal.WienerChaos.FourierShift
