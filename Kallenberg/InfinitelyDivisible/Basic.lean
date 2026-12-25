/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.InfinitelyDivisible.CompoundPoisson
public import Kallenberg.Internal.InfinitelyDivisible.Iid
public import Kallenberg.Internal.InfinitelyDivisible.Approximation

/-! # Compound Poisson approximation and infinite divisibility

[kallenberg2021], 7.1 to 7.4.

Rows of arrays are finite here. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg

variable {d : ℕ}

/-! ### 7.1 -/

/-- [kallenberg2021], Lemma 7.1: for a finite nonzero measure `ν` without mass at `0`, the compound
Poisson law, the law of a random walk with steps `ν / ‖ν‖` at an independent Poisson time of mean
`‖ν‖`, the law of `∫ x η(dx)` for a Poisson process `η` of intensity `ν`, and the law with
characteristic function `exp ∫ (e^{iux} - 1) ν(dx)` are the same. -/
theorem compoundPoisson_tfae (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) (hν0 : ν {0} = 0) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    [μ = ν.compoundPoisson,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
        (κ : Ω → ℕ), IsProbabilityMeasure P ∧ (∀ k, HasLaw (X k) ((ν Set.univ)⁻¹ • ν) P) ∧
          iIndepFun X P ∧ HasLaw κ (poissonMeasure (ν Set.univ).toNNReal) P ∧
          IndepFun κ (fun ω k ↦ X k ω) P ∧
          HasLaw (fun ω ↦ ∑ k ∈ Finset.range (κ ω), X k ω) μ P,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (η : Ω → Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P ∧
          IsPoissonProcess η ν P ∧ HasLaw (fun ω ↦ ∫ x, x ∂η ω) μ P,
      ∀ u, charFun μ u = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν)].TFAE := by
  exact Kallenberg.Internal.InfinitelyDivisible.compoundPoisson_tfae ν hν hν0 μ

/-- [kallenberg2021], Lemma 7.1, uniqueness: a compound Poisson law determines its characteristic
measure off `0`. -/
theorem compoundPoisson_injective (ν ν' : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hν : ν {0} = 0) (hν' : ν' {0} = 0)
    (h : ν.compoundPoisson = ν'.compoundPoisson) : ν = ν' := by
  exact Kallenberg.Internal.InfinitelyDivisible.compoundPoisson_injective ν ν' hν hν' h

/-! ### 7.2 and 7.3 -/

section Arrays

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
  {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
  {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Proposition 7.2(i): for a null array in the nonnegative orthant, the row sums
and those of the associated compound Poisson array are equivalent along subsequences. -/
theorem subseqEquiv_compoundPoisson_of_nonneg (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') : SubseqEquiv μ μ' := by
  exact Kallenberg.Internal.InfinitelyDivisible.subseqEquiv_compoundPoisson_of_nonneg hnull hpos hindep hlaw hμ hμ'

/-- [kallenberg2021], Proposition 7.2(ii): the same for a null array of symmetric vectors. -/
theorem subseqEquiv_compoundPoisson_of_symmetric (hnull : IsNullArray ξ P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') : SubseqEquiv μ μ' := by
  exact Kallenberg.Internal.InfinitelyDivisible.subseqEquiv_compoundPoisson_of_symmetric hnull hsymm hindep hlaw hμ
    hμ'

/-- [kallenberg2021], Proposition 7.2(iii): the same for an i.i.d. array. -/
theorem subseqEquiv_compoundPoisson_of_iid (hiid : IsIIDArray ξ P)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') : SubseqEquiv μ μ' := by
  exact Kallenberg.Internal.InfinitelyDivisible.subseqEquiv_compoundPoisson_of_iid hiid hindep hlaw hμ hμ'

/-- [kallenberg2021], Lemma 7.3: an i.i.d. array with tight row sums is a null array. -/
theorem _root_.ProbabilityTheory.IsIIDArray.isNullArray_of_isTightMeasureSet (hiid : IsIIDArray ξ P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map fun ω ↦ ∑ j, ξ n j ω)) :
    IsNullArray ξ P := by
  exact Kallenberg.Internal.InfinitelyDivisible.IsIIDArray.isNullArray_of_isTightMeasureSet hiid htight

end Arrays

/-! ### 7.4 -/

/-- [kallenberg2021], Corollary 7.4: a law is infinitely divisible iff it is a weak limit of
compound Poisson laws. The zero characteristic measure is allowed. -/
theorem isInfinitelyDivisible_iff_exists_tendsto_compoundPoisson
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    (μ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible ↔
      ∃ (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
        (ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
        (∀ n, IsFiniteMeasure (ν n) ∧ ν n {0} = 0) ∧
          (∀ n, (ρ n : Measure (EuclideanSpace ℝ (Fin d))) = (ν n).compoundPoisson) ∧
          Tendsto ρ atTop (𝓝 μ) := by
  exact Kallenberg.Internal.InfinitelyDivisible.isInfinitelyDivisible_iff_exists_tendsto_compoundPoisson μ

end Kallenberg
