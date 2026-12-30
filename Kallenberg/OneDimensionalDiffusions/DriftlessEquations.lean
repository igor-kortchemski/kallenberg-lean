/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BackwardClock
public import Kallenberg.Internal.OneDimensionalDiffusions.DifferenceTime
public import Kallenberg.Internal.OneDimensionalDiffusions.ForwardClock
public import Kallenberg.Internal.OneDimensionalDiffusions.LawCriterion
public import Kallenberg.Internal.OneDimensionalDiffusions.RateSubstitution
public import Kallenberg.Internal.OneDimensionalDiffusions.ReciprocalClock
public import Kallenberg.Internal.OneDimensionalDiffusions.ScalarBracket
public import Kallenberg.Internal.OneDimensionalDiffusions.SolutionClock
public import Kallenberg.Internal.OneDimensionalDiffusions.VacuousLaw

/-! # Scalar equations without drift, and the local time of the difference of two solutions

[kallenberg2021], 33.1, 33.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### 33.1, 33.2: equations without drift, singular sets -/

section Driftless

/-- In [kallenberg2021], Theorem 33.1 (i) (Engelbert and Schmidt), let `σ` be measurable. Weak
existence holds for `dX = σ(X) dB` for every initial law if and only if `S_σ ⊆ N_σ`, where `S_σ` is
the set of points near which `σ⁻²` is not integrable and `N_σ` is the set of zeros of `σ`. -/
theorem forall_weakExistence_iff_singularitySet_subset {σ : ℝ → ℝ} (hσ : Measurable σ) :
    (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → WeakExistence (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ↔
      (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0} := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.forall_weakExistence_iff_singularitySet_subset hσ

/-- In [kallenberg2021], Theorem 33.1 (ii) (Engelbert and Schmidt), let `σ` be measurable and
suppose `S_σ ⊆ N_σ`, so that weak existence holds for every initial law. Then uniqueness in law
holds for `dX = σ(X) dB` for every initial law if and only if `S_σ = N_σ`. -/
theorem forall_uniquenessInLaw_iff_singularitySet_eq {σ : ℝ → ℝ} (hσ : Measurable σ)
    (h : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0}) :
    (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → UniquenessInLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ↔
      (reciprocalSquareMeasure σ).singularitySet = {x | σ x = 0} := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.forall_uniquenessInLaw_iff_singularitySet_eq hσ h

/-- The hypothesis `S_σ ⊆ N_σ` of `forall_uniquenessInLaw_iff_singularitySet_eq` cannot be omitted.
The proof constructs a positive measurable `σ` such that `σ⁻²` has infinite integral on every
nonempty open interval. Thus `S_σ = ℝ` and `N_σ = ∅`. There is no weak solution for any initial law,
so uniqueness in law holds vacuously. -/
theorem exists_forall_uniquenessInLaw_and_singularitySet_ne :
    ∃ σ : ℝ → ℝ, Measurable σ ∧
      (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → UniquenessInLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ∧
        (reciprocalSquareMeasure σ).singularitySet ≠ {x | σ x = 0} := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_forall_uniquenessInLaw_and_singularitySet_ne

end Driftless

/-! ### 33.4: the local time at zero of a difference of solutions -/

section Difference

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b₁ b₂ : ℝ → ℝ} {X₁ X₂ : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- In [kallenberg2021], Lemma 33.4, let `X₁` and `X₂` solve the equations `(σ, b₁)` and `(σ, b₂)`
for the same filtration and Brownian motion. Suppose `σ` satisfies condition (9) and `b₁` and `b₂`
are measurable. Then every version `L` of the local time of `X₁ - X₂` at level `0` is almost surely
zero at all times. -/
theorem localTime_sub_eq_zero_of_isSDESolution (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁) (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂)
    {L : ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ X₁ ω t 0 - X₂ ω t 0) 0 L) : ∀ᵐ ω ∂P, ∀ t, L t ω = 0 := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.localTime_sub_eq_zero_of_isSDESolution hσ hb₁ hb₂ hX₁ hX₂ hL

end Difference

end Kallenberg
