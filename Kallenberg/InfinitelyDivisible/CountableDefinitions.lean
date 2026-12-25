/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.Definitions
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Definitions for countable rows of nonnegative terms

[kallenberg2021], Chapter 7.

Rows are countable, finite or infinite, and their terms nonnegative. Row sums are taken
coordinatewise in `[0, ∞]` and viewed in `[-∞, ∞]^d`. No row sum is assumed to be finite; the limits
are laws on `ℝ^d`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg

variable {d : ℕ}

/-- A vector of `ℝ^d`, viewed in `[-∞, ∞]^d`. -/
def extVec (x : EuclideanSpace ℝ (Fin d)) : Fin d → EReal := fun i ↦ (x i : EReal)

/-- The coordinatewise sum in `[0, ∞]` of a family of vectors with nonnegative coordinates, viewed
in `[-∞, ∞]^d`. Negative coordinates count as `0`. -/
noncomputable def extSum {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin d)) : Fin d → EReal :=
  fun i ↦ ((∑' j, ENNReal.ofReal (x j i) : ℝ≥0∞) : EReal)

/-- The supremum in `[-∞, ∞]` of a family of real numbers, with value `0` for the empty family. -/
noncomputable def extSup {κ : Type*} (x : κ → ℝ) : EReal :=
  open Classical in if Nonempty κ then ⨆ j, (x j : EReal) else 0

/-- `E(X; |X| ≤ h)`. -/
noncomputable def truncMeanOf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω in {ω | ‖X ω‖ ≤ h}, X ω ∂P

/-- `R` is the sum of the vectors `X j` in probability, in `[-∞, ∞]^d`: the limit in probability of
the sums over finite sets of indices. As `[-∞, ∞]^d` is compact and metrizable, convergence in
probability is tested on continuous real functions. -/
def IsExtSumInProbability {κ Ω : Type*} [MeasurableSpace Ω] (X : κ → Ω → EuclideanSpace ℝ (Fin d))
    (R : Ω → Fin d → EReal) (P : Measure Ω) : Prop :=
  AEMeasurable R P ∧ ∀ f : C(Fin d → EReal, ℝ),
    TendstoInMeasure P (fun (s : Finset κ) ω ↦ f (extVec (∑ j ∈ s, X j ω))) atTop
      (fun ω ↦ f (R ω))

/-- The relation `∼` of Proposition 7.2 for sequences of random vectors in `[-∞, ∞]^d`: along every
subsequence, one side converges in distribution to a law on `ℝ^d` iff the other does, with the same
limit. -/
def ExtSubseqEquiv {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (S : ℕ → Ω → Fin d → EReal) (P : Measure Ω) [IsProbabilityMeasure P]
    (S' : ℕ → Ω' → Fin d → EReal) (P' : Measure Ω') [IsProbabilityMeasure P'] : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
    TendstoInDistribution (fun n ↦ S (k n)) atTop extVec (fun _ ↦ P)
        (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
      TendstoInDistribution (fun n ↦ S' (k n)) atTop extVec (fun _ ↦ P')
        (ρ : Measure (EuclideanSpace ℝ (Fin d)))

end Kallenberg
