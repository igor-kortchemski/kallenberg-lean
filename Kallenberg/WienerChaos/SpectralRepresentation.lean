/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.CompletionNoise
public import Kallenberg.Internal.WienerChaos.ComplexExpansion
public import Kallenberg.Internal.WienerChaos.FourierFactor
public import Kallenberg.Internal.WienerChaos.FourierReality
public import Kallenberg.Internal.WienerChaos.FourierShift
public import Kallenberg.Internal.WienerChaos.GaussianClosure
public import Kallenberg.Internal.WienerChaos.GaussianContinuity
public import Kallenberg.Internal.WienerChaos.MovingAverage
public import Kallenberg.Internal.WienerChaos.NoiseDifference
public import Kallenberg.Internal.WienerChaos.NoiseExtension
public import Kallenberg.Internal.WienerChaos.SpectralChecks
public import Kallenberg.Internal.WienerChaos.SpectralLimit
public import Kallenberg.Internal.WienerChaos.SpectrumExistence
public import Kallenberg.Internal.WienerChaos.SpectrumFromNoise
public import Kallenberg.Internal.WienerChaos.TrigKernel
public import Kallenberg.Internal.WienerChaos.WienerChecks
public import Kallenberg.Internal.WienerChaos.WindowSpectrum

/-! # Spectral representations and moving averages of stationary Gaussian processes

[kallenberg2021], 14.19, 14.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsL2Continuous`: it is the continuity of `t ↦ X t` as a map into the space `L²(P)`. -/
theorem isL2Continuous_iff_continuous_toLp {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] {X : T → Ω → E} :
    IsL2Continuous X P ↔ ∃ h : ∀ t, MemLp (X t) 2 P, Continuous fun t ↦ (h t).toLp (X t) := by
  exact Kallenberg.Internal.WienerChaos.isL2Continuous_iff_continuous_toLp

/-- Check of `HasSpectralMeasure`, and [kallenberg2021], before Proposition 14.19: a spectral
measure is symmetric, and a process has at most one. -/
theorem isNegInvariant_and_eq_of_hasSpectralMeasure {X : ℝ → Ω → ℝ} {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) :
    μ.IsNegInvariant ∧ ∀ ν, HasSpectralMeasure X ν P → ν = μ := by
  exact Kallenberg.Internal.WienerChaos.isNegInvariant_and_eq_of_hasSpectralMeasure hμ

/-- [kallenberg2021], before Proposition 14.19: by Bochner's theorem, a stationary, `L²`-continuous
process has a unique spectral measure. The process need not be Gaussian nor centered. -/
theorem existsUnique_hasSpectralMeasure [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hst : IsStationaryProcess X P) (hc : IsL2Continuous X P) :
    ∃! μ : Measure ℝ, HasSpectralMeasure X μ P := by
  exact Kallenberg.Internal.WienerChaos.existsUnique_hasSpectralMeasure hst hc

/-- Check of `HasSpectralMeasure`: a centered process with a spectral measure is `L²`-continuous. It
need not be Gaussian. -/
theorem isL2Continuous_of_hasSpectralMeasure {X : ℝ → Ω → ℝ} (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) :
    IsL2Continuous X P := by
  exact Kallenberg.Internal.WienerChaos.isL2Continuous_of_hasSpectralMeasure h0 hμ

/-- [kallenberg2021], before Proposition 14.19, where the process is only assumed continuous in
probability: for a centered Gaussian process, continuity in probability and `L²`-continuity are the
same. So `existsUnique_hasSpectralMeasure` applies to a stationary, centered Gaussian process that
is continuous in probability. -/
theorem isL2Continuous_iff_forall_tendstoInMeasure {T : Type*} [TopologicalSpace T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) : IsL2Continuous X P ↔ ∀ t, TendstoInMeasure P X (𝓝 t) (X t) := by
  exact Kallenberg.Internal.WienerChaos.isL2Continuous_iff_forall_tendstoInMeasure hX h0

/-- Check of `HasSpectralMeasure`, the converse of `existsUnique_hasSpectralMeasure` for a centered
Gaussian process with measurable variables: if it has a spectral measure, then it is stationary and
`L²`-continuous. The measurability of each `X t` is used for the stationarity only. Neither property
is needed as a hypothesis in the representations below. -/
theorem isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure {X : ℝ → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) : IsStationaryProcess X P ∧ IsL2Continuous X P := by
  exact Kallenberg.Internal.WienerChaos.isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure hXm hX h0 hμ

/-- Check of `IsComplexIsonormal`: `E ζ_h ζ_k = 0`, and the mean of `ζ_h` times the conjugate of
`ζ_k` is `2 ⟪h, k⟫`. -/
theorem integral_mul_eq_zero_and_integral_mul_conj_eq_of_isComplexIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℂ}
    (hζ : IsComplexIsonormal ζ P) (h k : H) :
    ∫ ω, ζ h ω * ζ k ω ∂P = 0 ∧ ∫ ω, ζ h ω * starRingEnd ℂ (ζ k ω) ∂P = ((2 * inner ℝ h k : ℝ) : ℂ) := by
  exact Kallenberg.Internal.WienerChaos.integral_mul_eq_zero_and_integral_mul_conj_eq_of_isComplexIsonormal hζ h k

/-- Check of `wienerIntegral`: the integrals of functions of `L²(μ)` have mean `0`, and the
covariance of `∫ f dζ` and `∫ g dζ` is `∫ f g dμ`. -/
theorem integral_wienerIntegral_eq_zero_and_covariance_eq {T : Type*} [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {f g : T → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, wienerIntegral ζ f ω ∂P = 0 ∧ cov[wienerIntegral ζ f, wienerIntegral ζ g; P] = ∫ x, f x * g x ∂μ := by
  exact Kallenberg.Internal.WienerChaos.integral_wienerIntegral_eq_zero_and_covariance_eq hζ hf hg

/-- Check of `complexWienerIntegral`, and [kallenberg2021], before Proposition 14.19: for
`ζ = ξ + iη` and `f = g + ih`, with `g` and `h` real, the integral `ζ f` is
`ξ g - η h + i (ξ h + η g)`. This holds for every `ω`. -/
theorem complexWienerIntegral_add_I_mul {T : Type*} [MeasurableSpace T] {μ : Measure T} (ζ : Lp ℝ 2 μ → Ω → ℂ) {g h : T → ℝ} (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (ω : Ω) :
    complexWienerIntegral ζ (fun x ↦ (g x : ℂ) + Complex.I * h x) ω =
      ((wienerIntegral (fun k ω ↦ (ζ k ω).re) g ω - wienerIntegral (fun k ω ↦ (ζ k ω).im) h ω : ℝ) : ℂ) +
        Complex.I * ((wienerIntegral (fun k ω ↦ (ζ k ω).re) h ω + wienerIntegral (fun k ω ↦ (ζ k ω).im) g ω : ℝ) : ℂ) := by
  exact Kallenberg.Internal.WienerChaos.complexWienerIntegral_add_I_mul ζ hg hh ω

end Checks

/-! ### Gaussian processes as images of an isonormal process -/

/-- The common step of the proofs of [kallenberg2021], Propositions 14.19 and 14.20, where the book
refers to the transfer theorem 8.17: if the covariance of a centered Gaussian process `X` is
`⟪φ s, φ t⟫` for vectors `φ t` of a real inner product space `H`, then on an extension of the
probability space there is an isonormal Gaussian process `ζ` on `H` with `X t = ζ (φ t)` almost
surely, for every `t`. The index set `T` is any set, and `H` need not be separable nor complete. -/
theorem exists_extension_isIsonormal_ae_eq {T : Type*} {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {φ : T → H}
    (hφ : ∀ s t, cov[X s, X t; P] = inner ℝ (φ s) (φ t)) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : H → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ h, Measurable (ζ h)) ∧ IsIsonormal ζ P' ∧
        ∀ t, ∀ᵐ ω ∂P', X t (π ω) = ζ (φ t) ω := by
  exact Kallenberg.Internal.WienerChaos.exists_extension_isIsonormal_ae_eq hX h0 hφ

/-! ### 14.19: the spectral representation -/

section Spectral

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
  exact Kallenberg.Internal.WienerChaos.exists_extension_isComplexIsonormal_ae_eq_re_complexWienerIntegral hX h0 hμ

/-- For the converse in the setting of [kallenberg2021], Proposition 14.19, let `μ` be a finite
symmetric measure and `ζ` a complex isonormal Gaussian process on `L²(μ)`. Then
`Y_t = Re ∫ e^{itx} dζ_x` is a centered Gaussian process with spectral measure `μ`. In the
covariance of `Y`, the two sine integrals contribute `+ ∫ sin(sx) sin(tx) μ(dx)`. -/
theorem isGaussianProcess_and_hasSpectralMeasure_re_complexWienerIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [μ.IsNegInvariant] {ζ : Lp ℝ 2 μ → Ω → ℂ} (hζ : IsComplexIsonormal ζ P) :
    let Y : ℝ → Ω → ℝ := fun t ω ↦ (complexWienerIntegral ζ (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) ω).re
    IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧ HasSpectralMeasure Y μ P := by
  exact Kallenberg.Internal.WienerChaos.isGaussianProcess_and_hasSpectralMeasure_re_complexWienerIntegral hζ

end Spectral

/-! ### 14.20: the moving average representation -/

section MovingAverage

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
  exact Kallenberg.Internal.WienerChaos.exists_memLp_ae_eq_fourier_and_charFun_eq_integral_mul hμ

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
  exact Kallenberg.Internal.WienerChaos.exists_memLp_extension_isIsonormal_ae_eq_wienerIntegral hX h0 hμ hac

end MovingAverage

end Kallenberg
