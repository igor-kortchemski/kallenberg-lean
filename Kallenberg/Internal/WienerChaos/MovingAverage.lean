/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.SpectralChecks
public import Kallenberg.Internal.WienerChaos.FourierFactor
public import Kallenberg.Internal.WienerChaos.NoiseExtension
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Reflect and translate a single real kernel

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

universe u

namespace Kallenberg.Internal.WienerChaos

noncomputable section

/-- In [kallenberg2021], Proposition 14.20, let `X` be a centered Gaussian process on `ℝ` whose
spectral measure `μ` is absolutely continuous with respect to Lebesgue measure. There is a real
function `f` in `L²(ℝ)` and, on a probability space extending the original space by a surjective
measure-preserving map, an isonormal Gaussian process `ζ` on `L²(ℝ)` with measurable coordinates.
For every real `t`, the pullback of `X_t` is almost surely `∫ f(t - s) dζ_s`. As in Proposition
14.19, it is not needed that `X` be assumed stationary or `L²`-continuous. The function `f` is
chosen before the extension. For every `t`, the function `s ↦ f(t - s)` is in `L²(ℝ)`. -/
theorem exists_memLp_extension_isIsonormal_ae_eq_wienerIntegral {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) (hac : μ ≪ volume) :
    ∃ f : ℝ → ℝ, MemLp f 2 volume ∧
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Lp ℝ 2 (volume : Measure ℝ) → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ h, Measurable (ζ h)) ∧ IsIsonormal ζ P' ∧
          ∀ t : ℝ, ∀ᵐ ω ∂P', X t (π ω) = wienerIntegral ζ (fun s ↦ f (t - s)) ω := by
  have hμfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hμneg : μ.IsNegInvariant := (isNegInvariant_and_eq_of_hasSpectralMeasure hμ).1
  obtain ⟨h, f, hf, _hfourier, hcorr⟩ := exists_memLp_ae_eq_fourier_and_charFun_eq_integral_mul hac
  refine ⟨f, hf, ?_⟩
  have ht : ∀ t : ℝ, MemLp (fun x ↦ f (t - x)) 2 volume := fun t ↦
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  let φ : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦ (ht t).toLp (fun x ↦ f (t - x))
  have hφ : ∀ s t : ℝ, cov[X s, X t; P] = inner ℝ (φ s) (φ t) := by
    intro s t
    have hcov : cov[X s, X t; P] = (charFun μ (t - s)).re := by
      have h := hμ.covariance_eq_charFun s (t - s)
      have h' : ((cov[X s, X t; P] : ℝ) : ℂ) = charFun μ (t - s) := by
        simpa [add_sub_cancel] using h
      have := congrArg Complex.re h'
      simpa using this
    have hcov' : cov[X s, X t; P] = ∫ x, f x * f (x - (t - s)) := by
      rw [hcov, hcorr (t - s)]
      simp
    have hinner : inner ℝ (φ s) (φ t) = ∫ x, f (s - x) * f (t - x) := by
      rw [L2.inner_def]
      have hds : (fun x ↦ inner ℝ (φ s x) (φ t x)) =ᵐ[volume] fun x ↦ f (s - x) * f (t - x) := by
        filter_upwards [(ht s).coeFn_toLp, (ht t).coeFn_toLp] with x hsx htx
        rw [Real.inner_apply, hsx, htx]
      rw [integral_congr_ae hds]
    have hreindex : (∫ x, f (s - x) * f (t - x) ∂volume) = ∫ x, f x * f (x - (t - s)) := by
      have hsub := integral_sub_left_eq_self (fun y : ℝ ↦ f y * f (y - (t - s))) volume t
      rw [← hsub]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have h1 : t - x - (t - s) = s - x := by ring
      rw [h1, mul_comm]
    exact hcov'.trans (hreindex.symm.trans hinner.symm)
  obtain ⟨Ω', hΩ', P', π, ζ, hP', hmp, hsurj, hmeas, hζ, hXζ⟩ :=
    NoiseExtension.exists_extension_isIsonormal_ae_eq (H := Lp ℝ 2 (volume : Measure ℝ)) hX h0 hφ
  refine ⟨Ω', hΩ', P', π, ζ, hP', hmp, hsurj, hmeas, hζ, fun t ↦ ?_⟩
  have hw : wienerIntegral ζ (fun s ↦ f (t - s)) = ζ (φ t) := by
    unfold wienerIntegral
    rw [dite_eq_left (ht t)]
  rw [hw]
  exact hXζ t

end

end Kallenberg.Internal.WienerChaos
