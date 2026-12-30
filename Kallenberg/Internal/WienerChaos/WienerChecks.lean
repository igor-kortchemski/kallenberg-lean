/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Auxiliary results: Wiener integral formulas and complex second moments

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

universe u v

namespace Kallenberg.Internal.WienerChaos

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The integral of a pointwise product equals the covariance when both integrals vanish. -/
private lemma integral_mul_eq_covariance_of_integral_eq_zero {X Y : Ω → ℝ}
    (hX : ∫ ω, X ω ∂P = 0) (hY : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, X ω * Y ω ∂P = cov[X, Y; P] := by
  simp only [covariance]
  congr 1 with ω
  rw [hX, hY]
  ring

/-- Check of `IsComplexIsonormal`: `E ζ_h ζ_k = 0`, and the mean of `ζ_h` times the conjugate of
`ζ_k` is `2 ⟪h, k⟫`. -/
theorem integral_mul_eq_zero_and_integral_mul_conj_eq_of_isComplexIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℂ}
    (hζ : IsComplexIsonormal ζ P) (h k : H) :
    ∫ ω, ζ h ω * ζ k ω ∂P = 0 ∧ ∫ ω, ζ h ω * starRingEnd ℂ (ζ k ω) ∂P = ((2 * inner ℝ h k : ℝ) : ℂ) := by
  have hMemRe (x : H) : MemLp (fun ω => (ζ x ω).re) 2 P :=
    (hζ.isIsonormal_re.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
  have hMemIm (x : H) : MemLp (fun ω => (ζ x ω).im) 2 P :=
    (hζ.isIsonormal_im.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
  have hZeroRe (x : H) : ∫ ω, (ζ x ω).re ∂P = 0 := hζ.isIsonormal_re.integral_eval x
  have hZeroIm (x : H) : ∫ ω, (ζ x ω).im ∂P = 0 := hζ.isIsonormal_im.integral_eval x
  have hAA : ∫ ω, (ζ h ω).re * (ζ k ω).re ∂P = inner ℝ h k := by
    rw [integral_mul_eq_covariance_of_integral_eq_zero (hZeroRe h) (hZeroRe k),
      hζ.isIsonormal_re.covariance_eval h k]
  have hBB : ∫ ω, (ζ h ω).im * (ζ k ω).im ∂P = inner ℝ h k := by
    rw [integral_mul_eq_covariance_of_integral_eq_zero (hZeroIm h) (hZeroIm k),
      hζ.isIsonormal_im.covariance_eval h k]
  have hAB : ∫ ω, (ζ h ω).re * (ζ k ω).im ∂P = 0 := by
    have hind : IndepFun (fun ω => (ζ h ω).re) (fun ω => (ζ k ω).im) P :=
      IndepFun.comp (f := fun ω (x : H) => (ζ x ω).re) (g := fun ω (x : H) => (ζ x ω).im)
        (φ := fun x : H → ℝ => x h) (ψ := fun x : H → ℝ => x k) hζ.indepFun
        (measurable_pi_apply h) (measurable_pi_apply k)
    rw [integral_mul_eq_covariance_of_integral_eq_zero (hZeroRe h) (hZeroIm k),
      hind.covariance_eq_zero (hMemRe h) (hMemIm k)]
  have hBA : ∫ ω, (ζ h ω).im * (ζ k ω).re ∂P = 0 := by
    have hind : IndepFun (fun ω => (ζ h ω).im) (fun ω => (ζ k ω).re) P :=
      (IndepFun.comp (f := fun ω (x : H) => (ζ x ω).re) (g := fun ω (x : H) => (ζ x ω).im)
        (φ := fun x : H → ℝ => x k) (ψ := fun x : H → ℝ => x h) hζ.indepFun
        (measurable_pi_apply k) (measurable_pi_apply h)).symm
    rw [integral_mul_eq_covariance_of_integral_eq_zero (hZeroIm h) (hZeroRe k),
      hind.covariance_eq_zero (hMemIm h) (hMemRe k)]
  have hIntAA : Integrable (fun ω => (ζ h ω).re * (ζ k ω).re) P :=
    MemLp.integrable_mul (hMemRe h) (hMemRe k)
  have hIntBB : Integrable (fun ω => (ζ h ω).im * (ζ k ω).im) P :=
    MemLp.integrable_mul (hMemIm h) (hMemIm k)
  have hIntAB : Integrable (fun ω => (ζ h ω).re * (ζ k ω).im) P :=
    MemLp.integrable_mul (hMemRe h) (hMemIm k)
  have hIntBA : Integrable (fun ω => (ζ h ω).im * (ζ k ω).re) P :=
    MemLp.integrable_mul (hMemIm h) (hMemRe k)
  have hpt1 : ∀ ω, ζ h ω * ζ k ω =
      (((ζ h ω).re * (ζ k ω).re - (ζ h ω).im * (ζ k ω).im : ℝ) : ℂ) +
        Complex.I * (((ζ h ω).im * (ζ k ω).re + (ζ h ω).re * (ζ k ω).im : ℝ) : ℂ) := by
    intro ω
    refine Complex.ext ?_ ?_
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  have h1 : ∫ ω, ζ h ω * ζ k ω ∂P = 0 := by
    let r : Ω → ℝ := fun ω => (ζ h ω).re * (ζ k ω).re - (ζ h ω).im * (ζ k ω).im
    let s : Ω → ℝ := fun ω => (ζ h ω).im * (ζ k ω).re + (ζ h ω).re * (ζ k ω).im
    have hr : Integrable r P := hIntAA.sub hIntBB
    have hs : Integrable s P := hIntBA.add hIntAB
    have hEq : ∫ ω, ζ h ω * ζ k ω ∂P = ∫ ω, ((r ω : ℂ) + Complex.I * (s ω : ℂ)) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall hpt1)
    rw [hEq, integral_add (μ := P) (f := fun ω => (r ω : ℂ)) (g := fun ω => Complex.I * (s ω : ℂ))
      hr.ofReal (hs.ofReal.const_mul Complex.I),
      integral_complex_ofReal, integral_const_mul, integral_complex_ofReal,
      integral_sub hIntAA hIntBB, integral_add hIntBA hIntAB, hAA, hBB, hBA, hAB]
    simp
  have hpt2 : ∀ ω, ζ h ω * starRingEnd ℂ (ζ k ω) =
      (((ζ h ω).re * (ζ k ω).re + (ζ h ω).im * (ζ k ω).im : ℝ) : ℂ) +
        Complex.I * (((ζ h ω).im * (ζ k ω).re - (ζ h ω).re * (ζ k ω).im : ℝ) : ℂ) := by
    intro ω
    refine Complex.ext ?_ ?_
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    · simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have h2 : ∫ ω, ζ h ω * starRingEnd ℂ (ζ k ω) ∂P = ((2 * inner ℝ h k : ℝ) : ℂ) := by
    let r : Ω → ℝ := fun ω => (ζ h ω).re * (ζ k ω).re + (ζ h ω).im * (ζ k ω).im
    let s : Ω → ℝ := fun ω => (ζ h ω).im * (ζ k ω).re - (ζ h ω).re * (ζ k ω).im
    have hr : Integrable r P := hIntAA.add hIntBB
    have hs : Integrable s P := hIntBA.sub hIntAB
    have hEq : ∫ ω, ζ h ω * starRingEnd ℂ (ζ k ω) ∂P = ∫ ω, ((r ω : ℂ) + Complex.I * (s ω : ℂ)) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall hpt2)
    rw [hEq, integral_add (μ := P) (f := fun ω => (r ω : ℂ)) (g := fun ω => Complex.I * (s ω : ℂ))
      hr.ofReal (hs.ofReal.const_mul Complex.I),
      integral_complex_ofReal, integral_const_mul, integral_complex_ofReal,
      integral_add hIntAA hIntBB, integral_sub hIntBA hIntAB, hAA, hBB, hBA, hAB]
    rw [two_mul]
    simp
  exact ⟨h1, h2⟩

/-- Check of `wienerIntegral`: the integrals of functions of `L²(μ)` have mean `0`, and the
covariance of `∫ f dζ` and `∫ g dζ` is `∫ f g dμ`. -/
theorem integral_wienerIntegral_eq_zero_and_covariance_eq {T : Type*} [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {f g : T → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, wienerIntegral ζ f ω ∂P = 0 ∧ cov[wienerIntegral ζ f, wienerIntegral ζ g; P] = ∫ x, f x * g x ∂μ := by
  have hWf : wienerIntegral ζ f = ζ (hf.toLp f) := by
    simp only [wienerIntegral, dite_eq_left hf]
  have hWg : wienerIntegral ζ g = ζ (hg.toLp g) := by
    simp only [wienerIntegral, dite_eq_left hg]
  constructor
  · rw [hWf]
    exact hζ.integral_eval (hf.toLp f)
  · rw [hWf, hWg, hζ.covariance_eval, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, Real.inner_apply]

/-- Check of `complexWienerIntegral`, and [kallenberg2021], before Proposition 14.19: for
`ζ = ξ + iη` and `f = g + ih`, with `g` and `h` real, the integral `ζ f` is
`ξ g - η h + i (ξ h + η g)`. This holds for every `ω`. -/
theorem complexWienerIntegral_add_I_mul {T : Type*} [MeasurableSpace T] {μ : Measure T} (ζ : Lp ℝ 2 μ → Ω → ℂ) {g h : T → ℝ} (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (ω : Ω) :
    complexWienerIntegral ζ (fun x ↦ (g x : ℂ) + Complex.I * h x) ω =
      ((wienerIntegral (fun k ω ↦ (ζ k ω).re) g ω - wienerIntegral (fun k ω ↦ (ζ k ω).im) h ω : ℝ) : ℂ) +
        Complex.I * ((wienerIntegral (fun k ω ↦ (ζ k ω).re) h ω + wienerIntegral (fun k ω ↦ (ζ k ω).im) g ω : ℝ) : ℂ) := by
  have hre : (fun x ↦ RCLike.re ((g x : ℂ) + Complex.I * h x)) = g := by
    funext x
    simp
  have him : (fun x ↦ RCLike.im ((g x : ℂ) + Complex.I * h x)) = h := by
    funext x
    simp
  have hF : MemLp (fun x ↦ (g x : ℂ) + Complex.I * h x) 2 μ := by
    rw [← memLp_re_im_iff]
    exact ⟨by rw [hre]; exact hg, by rw [him]; exact hh⟩
  have hLpRe : (hF.re.toLp fun x ↦ RCLike.re ((g x : ℂ) + Complex.I * h x)) = hg.toLp g := by
    refine MemLp.toLp_congr hF.re hg ?_
    filter_upwards with x
    exact congrFun hre x
  have hLpIm : (hF.im.toLp fun x ↦ RCLike.im ((g x : ℂ) + Complex.I * h x)) = hh.toLp h := by
    refine MemLp.toLp_congr hF.im hh ?_
    filter_upwards with x
    exact congrFun him x
  have hwg : wienerIntegral (fun k ω ↦ (ζ k ω).re) g ω = (ζ (hg.toLp g) ω).re := by
    simp only [wienerIntegral, dite_eq_left hg]
  have hwhi : wienerIntegral (fun k ω ↦ (ζ k ω).im) h ω = (ζ (hh.toLp h) ω).im := by
    simp only [wienerIntegral, dite_eq_left hh]
  have hwhr : wienerIntegral (fun k ω ↦ (ζ k ω).re) h ω = (ζ (hh.toLp h) ω).re := by
    simp only [wienerIntegral, dite_eq_left hh]
  have hwgi : wienerIntegral (fun k ω ↦ (ζ k ω).im) g ω = (ζ (hg.toLp g) ω).im := by
    simp only [wienerIntegral, dite_eq_left hg]
  simp only [complexWienerIntegral, dite_eq_left hF]
  rw [hLpRe, hLpIm, hwg, hwhi, hwhr, hwgi]
  apply Complex.ext <;> simp <;> ring

end Checks

end Kallenberg.Internal.WienerChaos
