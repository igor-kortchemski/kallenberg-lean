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
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.InfinitelyDivisible.Closure
public import Kallenberg.Internal.InfinitelyDivisible.Orthant
public import Kallenberg.Internal.InfinitelyDivisible.Necessity

/-! # The Lévy–Khinchin representation and convergence of characteristics

[kallenberg2021], 7.5 to 7.7.

In Theorem 7.7 (iii) the truncation `x ≤ h` can be read componentwise or for the Euclidean norm. The
theorem is proved for the norm; for the componentwise reading there is a counterexample. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg

variable {d : ℕ}

/-! ### 7.5 and 7.6 -/

/-- [kallenberg2021], Theorem 7.5(i): a law on `ℝ^d` is infinitely divisible iff it has the
Lévy–Itô representation for some characteristic triple. -/
theorem isInfinitelyDivisible_iff_exists_hasCharacteristics
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    μ.IsInfinitelyDivisible ↔ ∃ T : LevyTriple d, HasCharacteristics μ T := by
  exact Kallenberg.Internal.InfinitelyDivisible.isInfinitelyDivisible_iff_exists_hasCharacteristics μ

/-- [kallenberg2021], Theorem 7.5(ii): a law on the nonnegative orthant is infinitely divisible iff
it is the law of `a + ∫ x η(dx)` for some characteristic pair. -/
theorem isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) :
    μ.IsInfinitelyDivisible ↔ ∃ T : OrthantPair d, HasOrthantCharacteristics μ T := by
  exact Kallenberg.Internal.InfinitelyDivisible.isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics μ hμ

/-- [kallenberg2021], Theorem 7.5, uniqueness of the triple. -/
theorem _root_.ProbabilityTheory.HasCharacteristics.unique {μ : Measure (EuclideanSpace ℝ (Fin d))} {T T' : LevyTriple d}
    (h : HasCharacteristics μ T) (h' : HasCharacteristics μ T') : T = T' := by
  exact Kallenberg.Internal.InfinitelyDivisible.levyTriple_eq_of_cexp_levyExponent_eq fun u ↦
    (Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent h u).symm.trans
      (Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent h' u)

/-- [kallenberg2021], Theorem 7.5, uniqueness of the pair. -/
theorem _root_.ProbabilityTheory.HasOrthantCharacteristics.unique {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T T' : OrthantPair d} (h : HasOrthantCharacteristics μ T)
    (h' : HasOrthantCharacteristics μ T') : T = T' := by
  exact Kallenberg.Internal.InfinitelyDivisible.orthantPair_eq_of_orthantExponent_eq fun u hu ↦
    neg_injective (Real.exp_injective
      ((Kallenberg.Internal.InfinitelyDivisible.laplaceTransform_eq_exp_neg_orthantExponent h hu).symm.trans
        (Kallenberg.Internal.InfinitelyDivisible.laplaceTransform_eq_exp_neg_orthantExponent h' hu)))

/-- [kallenberg2021], Theorem 7.5: every characteristic triple occurs. -/
theorem _root_.ProbabilityTheory.LevyTriple.exists_hasCharacteristics (T : LevyTriple d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ HasCharacteristics μ T := by
  exact Kallenberg.Internal.InfinitelyDivisible.exists_hasCharacteristics T

/-- [kallenberg2021], Theorem 7.5: every characteristic pair occurs, for a law on the orthant. -/
theorem _root_.ProbabilityTheory.OrthantPair.exists_hasOrthantCharacteristics (T : OrthantPair d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      μ (nonnegOrthant d)ᶜ = 0 ∧ HasOrthantCharacteristics μ T := by
  exact Kallenberg.Internal.InfinitelyDivisible.exists_hasOrthantCharacteristics T

/-- [kallenberg2021], Corollary 7.6(i), the Lévy–Khinchin formula on `ℝ^d`. -/
theorem _root_.ProbabilityTheory.HasCharacteristics.charFun_eq {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (u : EuclideanSpace ℝ (Fin d)) :
    charFun μ u = cexp (⟪u, T.drift⟫ * I - (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
      ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂T.levy) := by
  exact Kallenberg.Internal.InfinitelyDivisible.cexp_levyExponent_of_eq_formula
    (Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent h) u

/-- [kallenberg2021], Corollary 7.6(ii), the Laplace form on the nonnegative orthant. -/
theorem _root_.ProbabilityTheory.HasOrthantCharacteristics.laplaceTransform_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : OrthantPair d} (h : HasOrthantCharacteristics μ T) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    laplaceTransform μ u =
      Real.exp (-(⟪u, T.drift⟫ + ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy)) := by
  exact Kallenberg.Internal.InfinitelyDivisible.laplaceTransform_eq_exp_neg_orthantExponent h hu

/-! ### 7.7 -/

section Convergence

variable {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
  {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 7.7(i): infinitely divisible laws are closed under weak convergence.
-/
theorem isInfinitelyDivisible_of_tendsto
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible)
    (h : Tendsto μ atTop (𝓝 μ₀)) :
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible := by
  exact Kallenberg.Internal.InfinitelyDivisible.isInfinitelyDivisible_of_tendsto hμ h

/-- [kallenberg2021], Theorem 7.7(ii): convergence of infinitely divisible laws on `ℝ^d` in terms of
their characteristics, for `h > 0` such that `ν` does not charge the sphere of radius `h`. -/
theorem tendsto_iff_characteristics {T : ℕ → LevyTriple d} {T₀ : LevyTriple d}
    (hμ : ∀ n, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n))
    (hμ₀ : HasCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) T₀) {h : ℝ} (hh : 0 < h)
    (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
        Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
  exact Kallenberg.Internal.InfinitelyDivisible.tendsto_iff_characteristics hμ hμ₀ hh hsphere

/-- [kallenberg2021], Theorem 7.7(iii): the same on the nonnegative orthant, with the cutoff
`|x| ≤ h` for the Euclidean norm. -/
theorem tendsto_iff_orthantCharacteristics {T : ℕ → OrthantPair d} {T₀ : OrthantPair d}
    (hμ : ∀ n, HasOrthantCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n))
    (hμ₀ : HasOrthantCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) T₀) {h : ℝ}
    (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
  exact Kallenberg.Internal.InfinitelyDivisible.tendsto_iff_orthantCharacteristics hμ hμ₀ hh hsphere

end Convergence

/-- [kallenberg2021], Theorem 7.7(iii), counterexample to the componentwise reading: `d = 2`,
`h = 1`, Lévy measures `δ_(1+1/(n+1), 1)` and `δ_(1, 1)`. -/
theorem not_tendstoIffOrthantCharacteristicsComponentwiseCutoff :
    ¬ TendstoIffOrthantCharacteristicsComponentwiseCutoff := by
  exact Kallenberg.Internal.InfinitelyDivisible.not_tendstoIffOrthantCharacteristicsComponentwiseCutoff

end Kallenberg
