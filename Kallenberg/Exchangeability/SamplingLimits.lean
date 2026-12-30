/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.Internal.Exchangeability.GridComparison
public import Kallenberg.Internal.Exchangeability.SamplingEquivalence
public import Kallenberg.Internal.Exchangeability.SamplingRealization
public import Kallenberg.Internal.Exchangeability.SamplingTightness
public import Kallenberg.Internal.Exchangeability.UniformRows

/-! # Convergence of the partial sums of exchangeable sequences

[kallenberg2021], 27.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### 27.14: limits of sampling processes -/

section SamplingProcesses

variable {Ω : ℕ → Type u} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
  {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.14 (Hagberg), first implication: for every `n` let `ξ n j`,
`j < m n`, be exchangeable random variables, with `m n → ∞`, and let almost surely
`X n t = ∑_{j + 1 ≤ m_n t} ξ_{nj}` for all `t`, see `gridPartialSum`. If `X n → Z` in distribution
for the Skorohod topology on `[0, 1]`, for any process `Z`, then `Z` is exchangeable and directed by
some pair `(α', ν')`, and the pairs `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}})` tend to `(α', ν')` in
distribution, for the weak topology on the finite measures. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak_sum [IsProbabilityMeasure P']
    (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t) {Z : Ω' → CadlagMap I ℝ}
    (h : TendstoInDistribution X atTop Z P P') :
    ∃ (α' : Ω' → ℝ) (ν' : Ω' → Measure ℝ), IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P' ∧
      TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω) (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω) atTop α' ν' P P' := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak_sum hξ hm hX h

/-- [kallenberg2021], Theorem 27.14 (Hagberg), for a given limit: for every `n` let `ξ n j`,
`j < m n`, be exchangeable random variables, with `m n → ∞`, let almost surely
`X n t = ∑_{j + 1 ≤ m_n t} ξ_{nj}` for all `t`, see `gridPartialSum`, and let `Z` be an exchangeable
process on `[0, 1]` directed by `(α', ν')`. Then `X n → Z` in distribution for the Skorohod topology
iff `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}}) → (α', ν')` in distribution, for the weak topology on the
finite measures. -/
theorem tendstoInDistribution_iff_tendstoInLawProdWeak_sum [IsProbabilityMeasure P'] (hξ : ∀ n, IsExchangeable (ξ n) (P n))
    (hm : Tendsto m atTop atTop) (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    {Z : Ω' → CadlagMap I ℝ} {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (hZ : IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω) (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω) atTop α' ν' P P' := by
  exact Kallenberg.Internal.Exchangeability.tendstoInDistribution_iff_tendstoInLawProdWeak_sum hξ hm hX hZ

/-- [kallenberg2021], Theorem 27.14 (Hagberg), second implication, when only the limit of the pairs
is given: for every `n` let `ξ n j`, `j < m n`, be exchangeable random variables, with `m n → ∞`,
and let almost surely `X n t = ∑_{j + 1 ≤ m_n t} ξ_{nj}` for all `t`, see `gridPartialSum`. If the
pairs `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}})` tend in distribution to `(α', ν')`, for the weak
topology on the finite measures, for any random variable `α'` and any almost surely finite random
measure `ν'`, then on some extension of the probability space of `(α', ν')` there is an exchangeable
process `Z` directed by `(α', ν')`, and `X n → Z` in distribution for the Skorohod topology. That
`P'` is a probability measure follows from `h`. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution_sum (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t) {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ} (hα' : AEMeasurable α' P')
    (hν' : AEMeasurable ν' P') (hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω))
    (h : TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω) (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω) atTop α' ν' P P') :
    ∃ (Ω'' : Type v) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'') (π : Ω'' → Ω') (Z : Ω'' → CadlagMap I ℝ),
      MeasurePreserving π P'' P' ∧ Function.Surjective π ∧
        IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) (fun ω ↦ α' (π ω)) (fun ω ↦ ν' (π ω)) P'' ∧ TendstoInDistribution X atTop Z P P'' := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution_sum hξ hm hX hα' hν' hfin h

end SamplingProcesses

end Kallenberg
