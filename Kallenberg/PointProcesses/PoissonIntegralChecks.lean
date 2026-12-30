/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks

/-! # Poisson integrals and their approximations

[kallenberg2021], 15.20 to 15.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks: the function `ψ` and the values of a Poisson process -/

section ChecksPoisson

/-- Check of `ENNReal.oneSubExpNeg`: it is `1 - e^{-x}` for a real `x ≥ 0`, and it is `1` at `∞`. -/
theorem oneSubExpNeg_spec :
    (∀ x : ℝ≥0, ENNReal.oneSubExpNeg x = ENNReal.ofReal (1 - Real.exp (-x))) ∧ ENNReal.oneSubExpNeg ∞ = 1 := by
  exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_spec

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure S}
  {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}

/-- A Poisson process can only live on a probability space: the mass of the empty set has a Poisson
law. -/
theorem isProbabilityMeasure_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P) : IsProbabilityMeasure P := by
  exact Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hξ

/-- Almost surely, the values of a Poisson process are σ-finite measures. Hence the product measures
in 15.21 to 15.24 are almost surely the usual ones, and Tonelli's theorem applies to them. -/
theorem ae_sigmaFinite_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P) : ∀ᵐ ω ∂P, SigmaFinite (ξ ω) := by
  exact Kallenberg.Internal.PointProcesses.ae_sigmaFinite_of_isPoissonProcess hξ

/-- The double integral `ξ η f` is a random variable, up to a null set. Independence is not needed,
so that this contains `ξ² f`. -/
theorem aemeasurable_lintegral_prod_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) : AEMeasurable (fun ω ↦ ∫⁻ z, f z ∂(ξ ω).prod (η ω)) P := by
  exact Kallenberg.Internal.PointProcesses.aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hf

end ChecksPoisson

/-- On a localized space, a Poisson process with boundedly finite intensity is almost surely
boundedly finite. -/
theorem ae_isBoundedlyFinite_of_isPoissonProcess {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := by
  exact Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_of_isPoissonProcess hξ

/-! ### Checks: approximating sequences and the existence of an integral -/

section ChecksIntegral

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- Check of `IsElementaryApprox`: every measurable function has an approximating sequence, which
may start with any given elementary function `g` dominated by `f`. Hence the functions of
`elementaryIntegralLaws` are exactly those that occur in approximating sequences. -/
theorem exists_isElementaryApprox [LocalizedSpace S] {f g : S → ℝ} (hf : Measurable f) (hg : IsElementaryAbsLE f g) :
    ∃ u, IsElementaryApprox f u ∧ u 0 = g := by
  exact Kallenberg.Internal.PointProcesses.exists_isElementaryApprox hf hg

/-- Check of `IsElementaryAbsLE`: the zero function is elementary and dominated by every function.
-/
theorem isElementaryAbsLE_zero (f : S → ℝ) : IsElementaryAbsLE f 0 := by
  exact Kallenberg.Internal.PointProcesses.isElementaryAbsLE_zero f

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ ζ : Ω → Measure S} {f : S → ℝ}

/-- Check of `elementaryIntegral`: for random measures that are almost surely boundedly finite, the
elementary integrals are random variables, and both integrals are almost surely those of integrable
functions. -/
theorem aemeasurable_elementaryIntegral (hξ : Measurable ξ) (hζ : Measurable ζ) (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite)
    (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite) {g : S → ℝ} (hg : IsElementaryAbsLE f g) :
    AEMeasurable (elementaryIntegral ξ ζ g) P ∧ ∀ᵐ ω ∂P, Integrable g (ξ ω) ∧ Integrable g (ζ ω) := by
  exact Kallenberg.Internal.PointProcesses.aemeasurable_elementaryIntegral hξ hζ hξb hζb hg

/-- Check of `HasIntegralInProbability`: the integral is unique up to a null set. -/
theorem ae_eq_of_hasIntegralInProbability [LocalizedSpace S] {Z Z' : Ω → ℝ} (hZ : HasIntegralInProbability ξ ζ f Z P)
    (hZ' : HasIntegralInProbability ξ ζ f Z' P) : Z =ᵐ[P] Z' := by
  exact Kallenberg.Internal.PointProcesses.ae_eq_of_hasIntegralInProbability hZ hZ'

/-- Check of `ExistsIntegralInProbability`: it is enough that the elementary integrals converge in
probability along each approximating sequence. The limit is then automatically independent of the
sequence. -/
theorem existsIntegralInProbability_iff_forall_exists [LocalizedSpace S] [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (hζ : Measurable ζ) (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite)
    (hf : Measurable f) :
    ExistsIntegralInProbability ξ ζ f P ↔ ∀ u : ℕ → S → ℝ, IsElementaryApprox f u →
      ∃ Z : Ω → ℝ, TendstoInMeasure P (fun n ↦ elementaryIntegral ξ ζ (u n)) atTop Z := by
  exact Kallenberg.Internal.PointProcesses.existsIntegralInProbability_iff_forall_exists hξ hζ hξb hζb hf

/-- Check of `HasIntegralInProbability`: if `f` is itself bounded with bounded support, then the
integral `(ξ - ζ) f` exists and is the elementary one. This contains the three integrals of the
book. -/
theorem hasIntegralInProbability_elementaryIntegral [IsProbabilityMeasure P] (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite) (hf : IsElementaryAbsLE f f) :
    HasIntegralInProbability ξ ζ f (elementaryIntegral ξ ζ f) P := by
  exact Kallenberg.Internal.PointProcesses.hasIntegralInProbability_elementaryIntegral hξ hζ hξb hζb hf

/-- Check of `elementaryIntegralLaws`: tightness says that the elementary integrals of all
elementary functions dominated by `f` are bounded in probability, uniformly. -/
theorem isTightMeasureSet_elementaryIntegralLaws_iff (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite) :
    IsTightMeasureSet (elementaryIntegralLaws ξ ζ f P) ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ g : S → ℝ, IsElementaryAbsLE f g →
      P {ω | M < |elementaryIntegral ξ ζ g ω|} ≤ ε := by
  exact Kallenberg.Internal.PointProcesses.isTightMeasureSet_elementaryIntegralLaws_iff hξ hζ hξb hζb

/-- Check of `HasIntegralInProbability` for `μ = 0`: the integrals `ξ f`, `(ξ - ξ') f` and
`(ξ - μ) f` of every measurable function exist and are zero. For `μ = 0` the first and the third are
the same. -/
theorem hasIntegralInProbability_of_intensity_zero [LocalizedSpace S] {ξ' : Ω → Measure S} (hξ : IsPoissonProcess ξ 0 P)
    (hξ' : IsPoissonProcess ξ' 0 P) (hf : Measurable f) :
    HasIntegralInProbability ξ (fun _ ↦ 0) f 0 P ∧ HasIntegralInProbability ξ ξ' f 0 P := by
  exact Kallenberg.Internal.PointProcesses.hasIntegralInProbability_of_intensity_zero hξ hξ' hf

/-- Check of `HasIntegralInProbability` for one atom, `μ = c δ_s`: the three integrals of every
measurable function exist. They are `f(s) N`, `f(s) (N - N')` and `f(s) (N - c)`, where `N` and `N'`
are the total masses of `ξ` and `ξ'`. -/
theorem hasIntegralInProbability_of_intensity_dirac [LocalizedSpace S] {ξ' : Ω → Measure S} {c : ℝ≥0} {s : S}
    (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P) (hξ' : IsPoissonProcess ξ' (c • Measure.dirac s) P)
    (hf : Measurable f) :
    HasIntegralInProbability ξ (fun _ ↦ 0) f (fun ω ↦ f s * (ξ ω).real Set.univ) P ∧
      HasIntegralInProbability ξ ξ' f (fun ω ↦ f s * ((ξ ω).real Set.univ - (ξ' ω).real Set.univ)) P ∧
      HasIntegralInProbability ξ (fun _ ↦ c • Measure.dirac s) f (fun ω ↦ f s * ((ξ ω).real Set.univ - c)) P := by
  exact Kallenberg.Internal.PointProcesses.hasIntegralInProbability_of_intensity_dirac hξ hξ' hf

end ChecksIntegral

end Kallenberg

