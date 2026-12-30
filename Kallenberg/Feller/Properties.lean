/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.FellerProperties
public import Kallenberg.Internal.Feller.UniformSemigroupContinuity

/-! # Continuity properties of transition semigroups

[kallenberg2021], 17.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### 17.3: the Feller properties -/

section FellerProperties

/-- [kallenberg2021], before Lemma 17.3: a transition semigroup `μ` of probability kernels on `S`
gives a Feller semigroup on `C₀(S)` iff (F1) `T_t` maps `C₀(S)` into itself for every `t`, and (F2)
`T_t f (x) → f(x)` as `t → 0`, for all `f ∈ C₀(S)` and `x ∈ S`. -/
theorem exists_isFellerSemigroup_iff {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) :
    (∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧
        ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (μ t).transitionOp f x) ↔
      (∀ t (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x, g x = (μ t).transitionOp f x) ∧
        ∀ (f : C₀(S, ℝ)) (x : S), Tendsto (fun t ↦ (μ t).transitionOp f x) (𝓝 0) (𝓝 (f x)) := by
  exact Kallenberg.Internal.Feller.exists_isFellerSemigroup_iff hμ

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S}
  {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
  {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}

/-- [kallenberg2021], Lemma 17.3, (F1) ⇔ (i): let `μ` be a transition semigroup of probability
kernels on a compact metric space, and for every state `x` let `X^x` be a Markov process with
transition kernels `μ`, started from `x`. Then `T_t` maps `C(S)` into itself for every `t` iff
`X_t^x → X_t^y` in distribution as `x → y`, for all `t` and `y`. The processes can live on different
spaces. They exist by Theorem 11.4. -/
theorem continuous_transitionOp_iff_tendstoInDistribution (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ t (f : C(S, ℝ)), Continuous ((μ t).transitionOp f)) ↔
      ∀ t y, TendstoInDistribution (fun x ↦ X x t) (𝓝 y) (X y t) P (P y) := by
  exact Kallenberg.Internal.Feller.continuous_transitionOp_iff_tendstoInDistribution hμ hX h0

/-- [kallenberg2021], Lemma 17.3, (F2) ⇔ (ii): with the same `μ` and `X^x`, `T_t f (x) → f(x)` as
`t → 0` for all `f ∈ C(S)` and `x ∈ S` iff `X_t^x → x` in probability as `t → 0`, for all `x`. -/
theorem tendsto_transitionOp_iff_tendstoInMeasure (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ (f : C(S, ℝ)) (x : S), Tendsto (fun t ↦ (μ t).transitionOp f x) (𝓝 0) (𝓝 (f x))) ↔
      ∀ x, TendstoInMeasure (P x) (X x) (𝓝 0) fun _ ↦ x := by
  exact Kallenberg.Internal.Feller.tendsto_transitionOp_iff_tendstoInMeasure hμ hX h0

/-- [kallenberg2021], Lemma 17.3, (F3) ⇔ (iii): with the same `μ` and `X^x`, `T_t f → f` uniformly
on `S` as `t → 0`, for all `f ∈ C(S)`, iff `sup_x E_x (ρ(X_s, X_t) ∧ 1) → 0` as `|s - t| → 0`. Here
(F1) is not assumed. -/
theorem tendstoUniformly_transitionOp_iff_iSup_integral_dist (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ f : C(S, ℝ), TendstoUniformly (fun t ↦ (μ t).transitionOp f) f (𝓝 0)) ↔
      Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦ ⨆ x, ∫ ω, min (dist (X x p.1 ω) (X x p.2 ω)) 1 ∂P x)
        (comap (fun p : ℝ≥0 × ℝ≥0 ↦ dist p.1 p.2) (𝓝 0)) (𝓝 0) := by
  exact Kallenberg.Internal.Feller.tendstoUniformly_transitionOp_iff_iSup_integral_dist hμ hX h0

end FellerProperties

end Kallenberg

