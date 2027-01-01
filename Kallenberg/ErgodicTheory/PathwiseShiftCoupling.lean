/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.PathwiseShiftCoupling

/-! # Almost sure couplings by shifts that are not jointly measurable

[kallenberg2021], 25.25.

* `θ` is a semigroup of maps of `U`, and each `θ t` is measurable. The map `(x, t) ↦ θ t x` is not
  assumed to be measurable on `U × ℝ≥0`, as it is in `IsMeasurableFlow`. It is only asked that
  `(ω, t) ↦ θ t (X ω)` is measurable, and the same for `Y`. If `U` is a set of paths that is stable
  under the shifts, with the trace of the product σ-field, this says that the processes `X` and `Y`
  are product-measurable.
* An extension of a probability space is a probability space with a surjective, measure preserving
  map `π` onto it. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

/-! ### 25.25: almost sure couplings without a jointly measurable shift -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] [StandardBorelSpace U] {θ : ℝ≥0 → U → U}

/-- [kallenberg2021], Theorem 25.25, last part, for (ii), on a Borel space whose shifts need not be
jointly measurable: if `(σ, θ_σ X)` and `(τ, θ_τ Y)` have the same law, then on an extension of the
probability space of `X` there are a random element `Y'`, such that `(σ, Y')` has the law of
`(τ, Y)`, and a random time `δ ≥ 0` with `θ_{σ+δ} X = θ_{σ+δ} Y'` almost surely. The common time
`σ + δ` may be later than the given time `σ`; it is not claimed that `δ = 0` is possible. For
jointly measurable shifts, see `eq_on_jointTail_iff_exists_extension_shift_eq`. -/
theorem exists_extension_shift_eq_of_identDistrib_prodMk (hθ : ∀ t, Measurable (θ t)) (hadd : ∀ s t, θ (s + t) = θ s ∘ θ t)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1)) {Y : Ω' → U} (hY : Measurable Y)
    (hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1)) {σ : Ω → ℝ≥0} (hσ : Measurable σ) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    (h : IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X ω))) (fun ω ↦ (τ ω, θ (τ ω) (Y ω))) P P') :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (δ : Ω₁ → ℝ≥0),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable δ ∧
        IdentDistrib (fun ω ↦ (σ (π ω), Y' ω)) (fun ω ↦ (τ ω, Y ω)) P₁ P' ∧
          ∀ᵐ ω ∂P₁, θ (σ (π ω) + δ ω) (X (π ω)) = θ (σ (π ω) + δ ω) (Y' ω) := by
  exact Internal.ErgodicTheory.PathwiseShiftCoupling.exists_extension_shift_eq_of_identDistrib_prodMk hθ hadd hX hY hYθ hσ hτ h

/-- [kallenberg2021], Theorem 25.25, last part, for (ii'), on a Borel space whose shifts need not be
jointly measurable: if `θ_σ X` and `θ_τ Y` have the same law, then on an extension of the
probability space of `X` there are `τ'` and `Y'`, such that `(τ', Y')` has the law of `(τ, Y)`, and
a random time `δ ≥ 0` with `θ_{σ+δ} X = θ_{τ'+δ} Y'` almost surely. Both times may be later, by the
same `δ`, than the times `σ` and `τ'`; it is not claimed that `δ = 0` is possible. For jointly
measurable shifts, see `eq_on_jointInvariants_iff_exists_extension_shift_eq`. -/
theorem exists_extension_shift_eq_of_identDistrib_shift (hθ : ∀ t, Measurable (θ t)) (hadd : ∀ s t, θ (s + t) = θ s ∘ θ t)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1)) {Y : Ω' → U} (hY : Measurable Y)
    (hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1)) {σ : Ω → ℝ≥0} (hσ : Measurable σ) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    (h : IdentDistrib (fun ω ↦ θ (σ ω) (X ω)) (fun ω ↦ θ (τ ω) (Y ω)) P P') :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (τ' δ : Ω₁ → ℝ≥0),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable τ' ∧ Measurable δ ∧
        IdentDistrib (fun ω ↦ (τ' ω, Y' ω)) (fun ω ↦ (τ ω, Y ω)) P₁ P' ∧
          ∀ᵐ ω ∂P₁, θ (σ (π ω) + δ ω) (X (π ω)) = θ (τ' ω + δ ω) (Y' ω) := by
  exact Internal.ErgodicTheory.PathwiseShiftCoupling.exists_extension_shift_eq_of_identDistrib_shift hθ hadd hX hY hYθ hσ hτ h

end Coupling

end Kallenberg
