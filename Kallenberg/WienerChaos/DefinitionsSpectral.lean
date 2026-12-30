/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Markov.Definitions
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Definitions: spectral measures and Wiener integrals

[kallenberg2021], 14.19, 14.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

universe u v

/-! ### Definitions -/

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Proposition 14.19: the process `X` is `L²`-continuous: its variables are in
`L²`, and `X s → X t` in `L²` as `s → t`. Nothing is said of the paths. -/
structure IsL2Continuous {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] (X : T → Ω → E) (P : Measure Ω) : Prop where
  memLp : ∀ t, MemLp (X t) 2 P
  tendsto_eLpNorm_sub : ∀ t, Tendsto (fun s ↦ eLpNorm (X s - X t) 2 P) (𝓝 t) (𝓝 0)

/-- Before Proposition 14.19 of [kallenberg2021], a spectral measure `μ` of a process `X` is a
finite measure with `cov (X s, X (s + t)) = ∫ e^{itx} μ(dx)` for all real `s` and `t`. The
underlying measure `P` is finite, and each `X t` belongs to `L²(P)`. The covariance depends only on
`t` and, for a centered process, is `E X_s X_{s+t}`. The symmetry of `μ` follows from the
definition. See `Kallenberg.isNegInvariant_and_eq_of_hasSpectralMeasure`. Requiring finite second
moments ensures that the covariance describes the process even when the integral convention assigns
zero to a nonintegrable function. -/
structure HasSpectralMeasure (X : ℝ → Ω → ℝ) (μ : Measure ℝ) (P : Measure Ω) : Prop where
  isFiniteMeasure_base : IsFiniteMeasure P
  memLp : ∀ t, MemLp (X t) 2 P
  isFiniteMeasure : IsFiniteMeasure μ
  covariance_eq_charFun : ∀ s t, ((cov[X s, X (s + t); P] : ℝ) : ℂ) = charFun μ t

/-- [kallenberg2021], before Proposition 14.19: `ζ = ξ + iη` is a complex isonormal Gaussian process
on the real inner product space `H`, for instance a Hilbert space: its real part `ξ` and its
imaginary part `η` are independent, as processes, and both are isonormal Gaussian processes on `H`.
-/
structure IsComplexIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ζ : H → Ω → ℂ) (P : Measure Ω) : Prop where
  isIsonormal_re : IsIsonormal (fun h ω ↦ (ζ h ω).re) P
  isIsonormal_im : IsIsonormal (fun h ω ↦ (ζ h ω).im) P
  indepFun : IndepFun (fun ω h ↦ (ζ h ω).re) (fun ω h ↦ (ζ h ω).im) P

section WienerIntegrals

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

open Classical in
/-- [kallenberg2021], before Proposition 14.19: the Wiener integral `∫ f dζ = ζ f` of a function `f`
in `L²(μ)`, for a process `ζ` on `L²(μ)`, meant to be isonormal. It is `0` if `f` is not in `L²(μ)`.
For a given `f` it is one random variable; the paths `f ↦ ∫ f dζ` need not be linear. -/
noncomputable def wienerIntegral (ζ : Lp ℝ 2 μ → Ω → ℝ) (f : T → ℝ) : Ω → ℝ :=
  if hf : MemLp f 2 μ then ζ (hf.toLp f) else 0

open Classical in
/-- [kallenberg2021], before Proposition 14.19: the integral `∫ f dζ = ζ (Re f) + i ζ (Im f)` of a
complex function `f` in `L²(μ)`, for a complex process `ζ` on the real space `L²(μ)`, meant to be
complex isonormal. It is `0` if `f` is not in `L²(μ)`. The formula of the book, with the real and
imaginary parts of `ζ`, is `Kallenberg.complexWienerIntegral_add_I_mul`. -/
noncomputable def complexWienerIntegral (ζ : Lp ℝ 2 μ → Ω → ℂ) (f : T → ℂ) : Ω → ℂ :=
  if hf : MemLp f 2 μ then fun ω ↦ ζ (hf.re.toLp fun x ↦ RCLike.re (f x)) ω + Complex.I * ζ (hf.im.toLp fun x ↦ RCLike.im (f x)) ω else 0

end WienerIntegrals

end ProbabilityTheory
