/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.JordanIntegrals
public import Kallenberg.Internal.PotentialTheory.PlateIdentity
public import Kallenberg.Internal.PotentialTheory.PlatePotentials
public import Kallenberg.Internal.PotentialTheory.SignedPlates

/-! # The condenser problem

[kallenberg2021], 34.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### The setting: Brownian motion and an open set `D` -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.17: the condenser -/

/-- Check of `IsCondenserMeasure`: the two equations say that the Green potential of `ν`, a
difference of two finite integrals, is `0` on `B` and `1` on `K`. -/
theorem isCondenserMeasure_iff_integral (hQ : IsBrownianFamily Q) (hD : IsOpen D) {B K : Set (EuclideanSpace ℝ (Fin d))}
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))} :
    IsCondenserMeasure Q D B K ν ↔
      ν.totalVariation (B ∪ K)ᶜ = 0 ∧ (∀ x ∈ B ∪ K, greenPotential Q D ν.totalVariation x < ⊤) ∧
        (∀ x ∈ B, ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.posPart -
          ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.negPart = 0) ∧
        ∀ x ∈ K, ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.posPart -
          ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.negPart = 1 := by
  exact Kallenberg.Internal.PotentialTheory.isCondenserMeasure_iff_integral hQ hD

/-- [kallenberg2021], Corollary 34.17, the condenser theorem: let `D` be a Greenian open set, `B`
closed in `D` and `K ⊆ D` compact, both with regular boundary, and disjoint. Put `μ = μ_K^{D \ B}`.
Then there is exactly one finite signed measure `ν` on `B ∪ K`, with a potential that is finite
there, such that `G^D ν = 0` on `B` and `G^D ν = 1` on `K`, and it is `ν = μ - μ H_B^D`. -/
theorem exists_isCondenserMeasure_and_unique (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {B K : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRegularClosedIn Q D B) (hK : K ∈ regularCompacts Q D) (hBK : Disjoint B K) :
    IsFiniteMeasure ((equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) ∧
      ∃ ν : SignedMeasure (EuclideanSpace ℝ (Fin d)), IsCondenserMeasure Q D B K ν ∧
        (∀ A, MeasurableSet A → ν A = (equilibriumMeasure Q (D \ B) K).real A -
          ((equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)).real A) ∧
        ∀ ν', IsCondenserMeasure Q D B K ν' → ν' = ν := by
  exact Kallenberg.Internal.PotentialTheory.exists_isCondenserMeasure_and_unique hQ hD hG hB hK hBK

/-- [kallenberg2021], Corollary 34.17, uniqueness for signed measures that need not be finite: let
`α` and `β` be any two measures on `B ∪ K`, with `G^D β` finite on `B ∪ K`, `G^D α = G^D β` on `B`
and `G^D α = 1 + G^D β` on `K`. Then `α + μ H_B^D = β + μ`, where `μ = μ_K^{D \ B}`. The difference
`α - β` need not be defined as a signed measure, both masses can be infinite; where it is, it equals
`μ - μ H_B^D`. -/
theorem add_bind_hittingKernel_eq_add_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {B K : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRegularClosedIn Q D B) (hK : K ∈ regularCompacts Q D) (hBK : Disjoint B K)
    {α β : Measure (EuclideanSpace ℝ (Fin d))} (hα : α (B ∪ K)ᶜ = 0) (hβ : β (B ∪ K)ᶜ = 0) (hfin : ∀ x ∈ B ∪ K, greenPotential Q D β x < ⊤)
    (h0 : ∀ x ∈ B, greenPotential Q D α x = greenPotential Q D β x) (h1 : ∀ x ∈ K, greenPotential Q D α x = 1 + greenPotential Q D β x) :
    α + (equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) =
      β + equilibriumMeasure Q (D \ B) K := by
  exact Kallenberg.Internal.PotentialTheory.add_bind_hittingKernel_eq_add_equilibriumMeasure hQ hD hG hB hK hBK hα hβ hfin h0 h1

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
