/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.CompensatedPoissonIntegral

/-! # Existence of Poisson integrals

[kallenberg2021], 15.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Proposition 15.20: existence of Poisson integrals -/

section PoissonIntegrals

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
  {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ}

/-- [kallenberg2021], Proposition 15.20 (i): for a Poisson process `ξ` with intensity `μ` and a
measurable `f : S → ℝ`, the integral `ξ f` exists iff `μ (|f| ∧ 1) < ∞`, and iff the approximating
elementary integrals form a tight family. The book assumes that `μ` is diffuse, which is not needed.
-/
theorem existsIntegralInProbability_poisson_iff (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔ ∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔
        IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ ↦ 0) f P)) := by
  exact Kallenberg.Internal.PointProcesses.existsIntegralInProbability_poisson_iff hξ hf

/-- [kallenberg2021], Proposition 15.20 (ii): for independent Poisson processes `ξ`, `ξ'` with the
same intensity `μ` and a measurable `f : S → ℝ`, the integral `(ξ - ξ') f` exists iff
`μ (f² ∧ 1) < ∞`, and iff the approximating elementary integrals form a tight family. The book
assumes that `μ` is diffuse, which is not needed. -/
theorem existsIntegralInProbability_symmetrized_iff (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ ξ' f P ↔ ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ ξ' f P ↔ IsTightMeasureSet (elementaryIntegralLaws ξ ξ' f P)) := by
  exact Kallenberg.Internal.PointProcesses.existsIntegralInProbability_symmetrized_iff hξ hξ' hind hf

/-- [kallenberg2021], Proposition 15.20 (iii): for a Poisson process `ξ` with intensity `μ` and a
measurable `f : S → ℝ`, the integral `(ξ - μ) f` exists iff `μ (f² ∧ |f|) < ∞`, and iff the
approximating elementary integrals form a tight family. The book assumes that `μ` is diffuse, which
is not needed. -/
theorem existsIntegralInProbability_compensated_iff (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ ↦ μ) f P ↔ ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) |f s|) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ (fun _ ↦ μ) f P ↔
        IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ ↦ μ) f P)) := by
  exact Kallenberg.Internal.PointProcesses.existsIntegralInProbability_compensated_iff hξ hf

/-- Check of `HasIntegralInProbability`, for `ξ f`: the integral exists iff `f` is almost surely
integrable with respect to `ξ`, and it is then almost surely the usual integral. -/
theorem existsIntegralInProbability_poisson_iff_ae_integrable (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔ ∀ᵐ ω ∂P, Integrable f (ξ ω)) ∧
      ∀ Z : Ω → ℝ, HasIntegralInProbability ξ (fun _ ↦ 0) f Z P → ∀ᵐ ω ∂P, Z ω = ∫ s, f s ∂ξ ω := by
  exact Kallenberg.Internal.PointProcesses.existsIntegralInProbability_poisson_iff_ae_integrable hξ hf

/-- Check of `HasIntegralInProbability`, for `ξ f` with `f ≥ 0`: the variable `Z` is the integral
iff it is almost surely the Lebesgue integral of `f` with respect to `ξ`, which is then almost
surely finite. -/
theorem hasIntegralInProbability_poisson_iff_lintegral (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ≥0} (hf : Measurable f)
    (Z : Ω → ℝ) :
    HasIntegralInProbability ξ (fun _ ↦ 0) (fun s ↦ (f s : ℝ)) Z P ↔
      ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ ENNReal.ofReal (Z ω) = ∫⁻ s, f s ∂ξ ω := by
  exact Kallenberg.Internal.PointProcesses.hasIntegralInProbability_poisson_iff_lintegral hξ hf Z

end PoissonIntegrals

end Kallenberg

