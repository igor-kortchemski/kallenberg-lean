/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Auxiliary results: Cosine and sine classes and their Gram kernel

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.WienerChaos.TrigKernel

universe u

/-- The exponent `I * t * x` equals `(t * x) * I`. -/
private lemma exp_I_mul_eq (t x : ℝ) :
    Complex.exp (Complex.I * t * x) = Complex.exp ((t * x : ℝ) * Complex.I) := by
  have h : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  change Complex.exp (Complex.I * ↑t * ↑x) = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  rw [h]

/-- The map `x ↦ exp(I * t * x)` is continuous. -/
private lemma continuous_exp_I_mul (t : ℝ) :
    Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) := by
  fun_prop

/-- The map `x ↦ exp(I * t * x)` belongs to `L²(μ)` for a finite measure `μ`. -/
private lemma memLp_exp_I_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) 2 μ := by
  refine MemLp.of_bound (continuous_exp_I_mul t).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [exp_I_mul_eq, Complex.norm_exp_ofReal_mul_I]

/-- The integrand `x ↦ exp(↑t * ↑x * I)` of the characteristic function belongs to `L²(μ)`
for a finite measure `μ`. -/
private lemma memLp_exp_charFun_integrand (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) 2 μ := by
  have h : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (Complex.I * t * x) := by
    funext x
    have h' : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by ring
    rw [h']
  rw [h]
  exact memLp_exp_I_mul μ t

/-- The cosine component in `L²(μ)` of the exponential `x ↦ exp(I * t * x)`. -/
private noncomputable def cosLp (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp ℝ 2 μ :=
  (memLp_exp_I_mul μ t).re.toLp fun x ↦ RCLike.re (Complex.exp (Complex.I * t * x))

/-- The sine component in `L²(μ)` of the exponential `x ↦ exp(I * t * x)`. -/
private noncomputable def sinLp (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp ℝ 2 μ :=
  (memLp_exp_I_mul μ t).im.toLp fun x ↦ RCLike.im (Complex.exp (Complex.I * t * x))

/-- The real part of `exp(I * t * x)` is `cos(t * x)`. -/
private lemma re_exp_I_mul (t x : ℝ) :
    RCLike.re (Complex.exp (Complex.I * t * x)) = Real.cos (t * x) := by
  rw [exp_I_mul_eq]
  change (Complex.exp ((t * x : ℝ) * Complex.I)).re = Real.cos (t * x)
  rw [Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `exp(I * t * x)` is `sin(t * x)`. -/
private lemma im_exp_I_mul (t x : ℝ) :
    RCLike.im (Complex.exp (Complex.I * t * x)) = Real.sin (t * x) := by
  rw [exp_I_mul_eq]
  change (Complex.exp ((t * x : ℝ) * Complex.I)).im = Real.sin (t * x)
  rw [Complex.exp_ofReal_mul_I_im]

/-- Pointwise identity behind the Gram kernel of the cosine and sine classes. -/
private lemma inner_trig_pointwise (s t x : ℝ) :
    inner ℝ (RCLike.re (Complex.exp (Complex.I * s * x)))
        (RCLike.re (Complex.exp (Complex.I * t * x))) +
      inner ℝ (RCLike.im (Complex.exp (Complex.I * s * x)))
        (RCLike.im (Complex.exp (Complex.I * t * x))) =
      RCLike.re (Complex.exp (((t - s : ℝ) : ℂ) * (x : ℂ) * Complex.I)) := by
  rw [Real.inner_apply, Real.inner_apply, re_exp_I_mul s x, re_exp_I_mul t x,
    im_exp_I_mul s x, im_exp_I_mul t x]
  have h : ((t - s : ℝ) : ℂ) * (x : ℂ) * Complex.I = ((t * x - s * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  change Real.cos (s * x) * Real.cos (t * x) + Real.sin (s * x) * Real.sin (t * x) =
    (Complex.exp (((t - s : ℝ) : ℂ) * (x : ℂ) * Complex.I)).re
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_sub]
  ring

/-- [kallenberg2021], Proposition 14.19: the two `L²(μ)`-classes `C t` and `S t` given by
the real and imaginary parts of `x ↦ exp(I * t * x)` realize the kernel `(charFun μ (t - s)).re`,
and the real part of the complex Wiener integral against `exp(I * t * x)` is
`(ζ (C t)).re - (ζ (S t)).im`. -/
theorem coordinates (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ C S : ℝ → Lp ℝ 2 μ,
      (∀ s t, inner ℝ (C s) (C t) + inner ℝ (S s) (S t) = (charFun μ (t-s)).re) ∧
      ∀ {Ω : Type u} (ζ : Lp ℝ 2 μ → Ω → ℂ) (t : ℝ) (ω : Ω),
        (complexWienerIntegral ζ (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) ω).re =
          (ζ (C t) ω).re - (ζ (S t) ω).im := by
  refine ⟨cosLp μ, sinLp μ, ?_, ?_⟩
  · intro s t
    rw [L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner (cosLp μ s) (cosLp μ t))
        (L2.integrable_inner (sinLp μ s) (sinLp μ t))]
    rw [charFun_apply_real]
    change (∫ a : ℝ, inner ℝ (cosLp μ s a) (cosLp μ t a) +
        inner ℝ (sinLp μ s a) (sinLp μ t a) ∂μ) =
      RCLike.re (∫ x : ℝ, Complex.exp ((↑(t - s) : ℂ) * (↑x : ℂ) * Complex.I) ∂μ)
    rw [← integral_re (MemLp.integrable (by norm_num) (memLp_exp_charFun_integrand μ (t - s)))]
    apply integral_congr_ae
    have hCs : (cosLp μ s : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ RCLike.re (Complex.exp (Complex.I * s * x)) :=
      MemLp.coeFn_toLp (memLp_exp_I_mul μ s).re
    have hCt : (cosLp μ t : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ RCLike.re (Complex.exp (Complex.I * t * x)) :=
      MemLp.coeFn_toLp (memLp_exp_I_mul μ t).re
    have hSs : (sinLp μ s : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ RCLike.im (Complex.exp (Complex.I * s * x)) :=
      MemLp.coeFn_toLp (memLp_exp_I_mul μ s).im
    have hSt : (sinLp μ t : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ RCLike.im (Complex.exp (Complex.I * t * x)) :=
      MemLp.coeFn_toLp (memLp_exp_I_mul μ t).im
    filter_upwards [hCs, hCt, hSs, hSt] with x hs ht hss hts
    rw [hs, ht, hss, hts]
    exact inner_trig_pointwise s t x
  · intro Ω ζ t ω
    rw [complexWienerIntegral, dite_eq_left (memLp_exp_I_mul μ t)]
    change (ζ (cosLp μ t) ω + Complex.I * ζ (sinLp μ t) ω).re =
      (ζ (cosLp μ t) ω).re - (ζ (sinLp μ t) ω).im
    rw [Complex.add_re, Complex.I_mul_re]
    ring

end Kallenberg.Internal.WienerChaos.TrigKernel
