/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Internal.BrownianCalculus.PoissonCompensatorReduction
public import Kallenberg.Internal.BrownianCalculus.GaussianCompensatorReduction

/-! # Conditional Gaussian and Poisson reductions

[kallenberg2021], 19.14, 19.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### 19.14 and 19.15: conditional Gauss and Poisson reductions -/

section Reduction

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}

/-- [kallenberg2021], Proposition 19.14, the integrals: let `M` be a continuous local martingale in
`ℝ^d` with `Q i j = [M^i, M^j]`, and let `U t i` be in `L(M^i)`, for `t` in any set `T`. If the
integrals `∑_{i, j} ∫_0^u U_t^i U_t^j d[M^i, M^j]` have a finite limit as `u → ∞`, almost surely,
for each `t`, then the integrals `X_t = ∑_i ∫_0^∞ U_t^i dM^i` exist. -/
theorem exists_isTerminalIntegral_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hU : ∀ t i, IsMartingaleIntegrand 𝓕 P (fun r ω ↦ M r ω i) (U t i))
    (hρ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U t i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ t t ω))) :
    ∃ X : T → Ω → ℝ, ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isTerminalIntegral_of_tendsto h𝓕 hM hQ hU hρ

/-- [kallenberg2021], Proposition 19.14: let `M` be a continuous local martingale in `ℝ^d`; let `ξ`
be a quasi-left-continuous point process on `(0, ∞)` with marks in a Borel space `K`, at most one at
each time, with compensator `ξ'`; let `V` be a predictable map from `ℝ₊ × K` to `S ∪ {Δ}`, here
`S ⊕ Unit`; and let `U t i` be progressive, in `L(M^i)`. Suppose that the random measure
`μ = ξ' ∘ V⁻¹` on `S`, and the variables `ρ s t = ∑_{i, j} ∫_0^∞ U_s^i U_t^j d[M^i, M^j]`, are
`𝓕 0`-measurable, up to null sets. Let `η = ξ ∘ V⁻¹` on `S`, and `X_t = ∑_i ∫_0^∞ U_t^i dM^i`. Then,
given `𝓕 0`: (i) `η` and `X` are independent; (ii) `η` is Poisson with intensity `μ`; (iii) `X` is
centered Gaussian with covariance `ρ`. The integrals `X_t` exist by
`exists_isTerminalIntegral_of_tendsto`; the conditions that `M` is a continuous local martingale and
`U t i` is in `L(M^i)` are used only through their existence. -/
theorem isConditionallyPoisson_and_isConditionallyCenteredGaussian (h𝓕 : 𝓕.IsCompleteFor P) {K S : Type*} [MeasurableSpace K]
    [StandardBorelSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j)) {ξ ξ' : Ω → Measure (ℝ≥0 × K)}
    (hξ : IsMarkedPointProcess ξ P) (hξ' : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω) atTop (𝓝 (ρ s t ω)))
    {X : T → Ω → ℝ} (hX : ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t)) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) :
    CondIndepField (𝓕 0) (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance) P ∧
      IsConditionallyPoisson (𝓕 0) η μ P ∧ IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
  exact Kallenberg.Internal.BrownianCalculus.isConditionallyPoisson_and_isConditionallyCenteredGaussian h𝓕 hQ hξ hξ' hql hV hμ hμξ hρ0 hρ hX hη

/-- [kallenberg2021], Proposition 19.15: let `(τ j, χ j)`, `j ∈ J`, be adapted pairs in
`(0, ∞) × K j` with orthogonal times, compensators `η j` and discounted compensators `ζ j`, as in
Theorem 10.27. Let `Y j` be predictable maps from `ℝ₊ × K j` to `S j` such that almost surely the
image of `ζ j` by `Y j` is at most `μ j`, for some `𝓕 0`-measurable random probability measures
`μ j` on `S j`. Let `γ_j = Y_j (τ_j, χ_j)`, and let `X` be as in 19.14, for a continuous local
martingale `M` in `ℝ^d` and progressive `U t i` in `L(M^i)`, with `ρ s t` measurable for `𝓕 0`.
Then, given `𝓕 0`: (i) `X` and all the `γ_j` are independent; (ii) `γ_j` has the law `μ j`; (iii)
`X` is centered Gaussian with covariance `ρ`. The index `none` stands for `X`. The conditions on `M`
and `U t i` are used only through the existence of the integrals `X_t`. -/
theorem hasConditionalLaw_and_isConditionallyCenteredGaussian (h𝓕 : 𝓕.IsCompleteFor P) {J : Type*} {K S : J → Type*}
    [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)] [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j)) {τ : J → Ω → WithTop ℝ≥0}
    {χ : ∀ j, Ω → K j} {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst) {Y : ∀ j, ℝ≥0 → Ω → K j → S j}
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) {μ : ∀ j, Ω → Measure (S j)} (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω)) (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω) atTop (𝓝 (ρ s t ω)))
    {X : T → Ω → ℝ} (hX : ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t)) :
    iCondIndepField (𝓕 0) (fun o : Option J ↦ o.elim (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance)
      fun j ↦ MeasurableSpace.comap (valueAtPair (Y j) (τ j) (χ j)) inferInstance) P ∧
      (∀ j, HasConditionalLaw (𝓕 0) (valueAtPair (Y j) (τ j) (χ j)) (μ j) P) ∧
        IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
  exact Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_and_isConditionallyCenteredGaussian h𝓕 hQ hη hζ hfin horth hY hμ hμ1 hle hρ0 hρ hX

end Reduction

end Kallenberg

