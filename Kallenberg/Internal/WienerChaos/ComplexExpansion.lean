/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Kallenberg.Internal.WienerChaos.TrigKernel
import Kallenberg.Internal.WienerChaos.NoiseExtension
import Kallenberg.BrownianCalculus.DefinitionChecks
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Auxiliary results: Split the real Hilbert sum into complex noise

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u

namespace Kallenberg.Internal.WienerChaos

/-- In [kallenberg2021], Proposition 14.19 (Stone, Cramér), let `X` be a centered Gaussian process
on `ℝ` with spectral measure `μ`. On a probability space extending the original space by a
surjective measure-preserving map, there is a complex isonormal Gaussian process `ζ` on `L²(μ)` with
measurable coordinates. For every real `t`, the pullback of `X_t` is almost surely
`Re ∫ e^{itx} dζ_x`. It is not needed that `X` be assumed stationary or `L²`-continuous. The
existence of `μ` gives `L²`-continuity and, if every `X t` is measurable, stationarity. See
`isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure`. Conversely, these properties give a
spectral measure for a centered Gaussian process, by `existsUnique_hasSpectralMeasure`. The function
`x ↦ e^{itx}` is in `L²(μ)` because `μ` is finite. -/
theorem exists_extension_isComplexIsonormal_ae_eq_re_complexWienerIntegral {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Lp ℝ 2 μ → Ω' → ℂ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ h, Measurable (ζ h)) ∧ IsComplexIsonormal ζ P' ∧
        ∀ t : ℝ, ∀ᵐ ω ∂P', X t (π ω) = (complexWienerIntegral ζ (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) ω).re := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  classical
  obtain ⟨C, S, hGram, heval⟩ := Kallenberg.Internal.WienerChaos.TrigKernel.coordinates.{u} μ
  let l : Lp ℝ 2 μ → WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ) := fun h ↦ WithLp.toLp 2 (h, 0)
  let r : Lp ℝ 2 μ → WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ) := fun h ↦ WithLp.toLp 2 (0, h)
  let φ : ℝ → WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ) := fun t ↦ l (C t) - r (S t)
  have hcov : ∀ s t : ℝ, cov[X s, X t; P] = inner ℝ (φ s) (φ t) := by
    intro s t
    have h1 := hμ.covariance_eq_charFun s (t - s)
    rw [show s + (t - s) = t by ring] at h1
    have h2 : cov[X s, X t; P] = (charFun μ (t - s)).re := by
      rw [← h1]
      exact Complex.ofReal_re _
    have h3 : inner ℝ (φ s) (φ t) = (charFun μ (t - s)).re := by
      have h4 : inner ℝ (φ s) (φ t) =
          inner ℝ (C s) (C t) + inner ℝ (S s) (S t) := by
        dsimp only [φ, l, r]
        rw [WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub,
          inner_neg_neg]
      rw [h4]
      exact hGram s t
    rw [h2, h3]
  obtain ⟨Ω', m', P', π, W, hP', hπ, hπsurj, hWm, hW, hWX⟩ :=
    Kallenberg.Internal.WienerChaos.exists_extension_isIsonormal_ae_eq hX h0 hcov
  have : IsProbabilityMeasure P' := hP'
  let A : Lp ℝ 2 μ → Ω' → ℝ := fun h ω ↦ W (l h) ω
  let B : Lp ℝ 2 μ → Ω' → ℝ := fun h ω ↦ W (r h) ω
  have hA : IsIsonormal A P' :=
    { isGaussianProcess := hW.isGaussianProcess.comp_right l
      integral_eval := fun h ↦ hW.integral_eval (l h)
      covariance_eval := fun h k ↦ by
        rw [hW.covariance_eval (l h) (l k)]
        rw [WithLp.prod_inner_apply]
        simp [l] }
  have hB : IsIsonormal B P' :=
    { isGaussianProcess := hW.isGaussianProcess.comp_right r
      integral_eval := fun h ↦ hW.integral_eval (r h)
      covariance_eval := fun h k ↦ by
        rw [hW.covariance_eval (r h) (r k)]
        rw [WithLp.prod_inner_apply]
        simp [r] }
  have hAB : IsGaussianProcess (Sum.elim A B) P' := by
    have h : Sum.elim A B = W ∘ Sum.elim l r := by
      funext x
      cases x <;> rfl
    rw [h]
    exact hW.isGaussianProcess.comp_right (Sum.elim l r)
  have hzero : ∀ s t, cov[A s, B t; P'] = 0 := by
    intro s t
    rw [hW.covariance_eval (l s) (r t)]
    rw [WithLp.prod_inner_apply]
    simp [l, r]
  have hIndep : IndepFun (fun ω s ↦ A s ω) (fun ω t ↦ B t ω) P' :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hAB
      (fun s ↦ (hWm (l s)).aemeasurable) (fun t ↦ (hWm (r t)).aemeasurable) hzero
  let ζ : Lp ℝ 2 μ → Ω' → ℂ := fun h ω ↦ (A h ω : ℂ) + Complex.I * (B h ω : ℂ)
  have hζm : ∀ h, Measurable (ζ h) := fun h ↦ by
    dsimp only [ζ]
    exact (Complex.continuous_ofReal.measurable.comp (hWm (l h))).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hWm (r h))))
  have hζ_re : ∀ h ω, (ζ h ω).re = A h ω := by
    intro h ω
    dsimp only [ζ]
    rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
  have hζ_im : ∀ h ω, (ζ h ω).im = B h ω := by
    intro h ω
    dsimp only [ζ]
    rw [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  have hζ_iso : IsComplexIsonormal ζ P' :=
    { isIsonormal_re := by
        have h : (fun h ω ↦ (ζ h ω).re) = A := funext fun h ↦ funext fun ω ↦ hζ_re h ω
        rw [h]
        exact hA
      isIsonormal_im := by
        have h : (fun h ω ↦ (ζ h ω).im) = B := funext fun h ↦ funext fun ω ↦ hζ_im h ω
        rw [h]
        exact hB
      indepFun := by
        have h1 : (fun ω h ↦ (ζ h ω).re) = (fun ω h ↦ A h ω) :=
          funext fun ω ↦ funext fun h ↦ hζ_re h ω
        have h2 : (fun ω h ↦ (ζ h ω).im) = (fun ω h ↦ B h ω) :=
          funext fun ω ↦ funext fun h ↦ hζ_im h ω
        rw [h1, h2]
        exact hIndep }
  refine ⟨Ω', m', P', π, ζ, hP', hπ, hπsurj, hζm, hζ_iso, fun t ↦ ?_⟩
  have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hW (1 : ℝ) (-1 : ℝ)
    (l (C t)) (r (S t))).1
  filter_upwards [hWX t, hlin] with ω h1 h2
  rw [h1, heval ζ t ω, hζ_re (C t) ω, hζ_im (S t) ω]
  have hφ : φ t = (1 : ℝ) • l (C t) + (-1 : ℝ) • r (S t) := by
    dsimp only [φ]
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hφ, h2, one_mul, neg_one_mul]
  dsimp only [A, B]
  ring

end Kallenberg.Internal.WienerChaos
