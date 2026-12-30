/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.DriverExtension
public import Kallenberg.Internal.Exchangeability.GridMaximal
public import Kallenberg.Internal.Exchangeability.IncrementLimits
public import Kallenberg.Internal.Exchangeability.IntervalScaling
public import Kallenberg.Internal.Exchangeability.JointLimit
public import Kallenberg.Internal.Exchangeability.OptionalWindows
public import Kallenberg.Internal.Exchangeability.PairTightness
public import Kallenberg.Internal.Exchangeability.PrescribedLimit
public import Kallenberg.Internal.Exchangeability.ProcessLimit
public import Kallenberg.Internal.Exchangeability.TransformLimit
public import Kallenberg.FunctionalConvergence.SkorohodSpace

/-! # Convergence of exchangeable processes on the unit interval

[kallenberg2021], 27.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### 27.12: limits of exchangeable processes -/

section ExchangeableProcesses

variable {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.12, first implication: let `X n` be exchangeable processes on
`[0, 1]` directed by the pairs `(α n, ν n)`. If `X n → Z` in distribution for the Skorohod topology,
for any process `Z`, then `Z` is exchangeable and directed by some pair `(α', ν')`, and
`(α n, ν n) → (α', ν')` in distribution, for the weak topology on the finite measures. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak [IsProbabilityMeasure P']
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {Z : Ω' → CadlagMap I ℝ}
    (h : TendstoInDistribution X atTop Z P P') :
    ∃ (α' : Ω' → ℝ) (ν' : Ω' → Measure ℝ), IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P' ∧
      TendstoInLawProdWeak α ν atTop α' ν' P P' := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak hX h

/-- [kallenberg2021], Theorem 27.12, for a given limit: let `X n` be exchangeable processes on
`[0, 1]` directed by the pairs `(α n, ν n)`, and `Z` an exchangeable process directed by `(α', ν')`.
Then `X n → Z` in distribution for the Skorohod topology iff `(α n, ν n) → (α', ν')` in
distribution, for the weak topology on the finite measures. -/
theorem tendstoInDistribution_iff_tendstoInLawProdWeak_of_isExchangeableProcessDirectedBy [IsProbabilityMeasure P']
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {Z : Ω' → CadlagMap I ℝ} {α' : Ω' → ℝ}
    {ν' : Ω' → Measure ℝ} (hZ : IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P') :
    TendstoInDistribution X atTop Z P P' ↔ TendstoInLawProdWeak α ν atTop α' ν' P P' := by
  exact Kallenberg.Internal.Exchangeability.tendstoInDistribution_iff_tendstoInLawProdWeak_of_isExchangeableProcessDirectedBy hX hZ

/-- [kallenberg2021], Theorem 27.12, second implication, when only the limit of the pairs is given:
let `X n` be exchangeable processes on `[0, 1]` directed by the pairs `(α n, ν n)`. If
`(α n, ν n) → (α', ν')` in distribution, for any random variable `α'` and any almost surely finite
random measure `ν'`, then on some extension of the probability space of `(α', ν')` there is an
exchangeable process `Z` directed by `(α', ν')`, and `X n → Z` in distribution for the Skorohod
topology. In particular `ν'` is almost surely of the form (12). That `P'` is a probability measure
follows from `h`. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (hα' : AEMeasurable α' P') (hν' : AEMeasurable ν' P') (hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω))
    (h : TendstoInLawProdWeak α ν atTop α' ν' P P') :
    ∃ (Ω'' : Type v) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'') (π : Ω'' → Ω') (Z : Ω'' → CadlagMap I ℝ),
      MeasurePreserving π P'' P' ∧ Function.Surjective π ∧
        IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) (fun ω ↦ α' (π ω)) (fun ω ↦ ν' (π ω)) P'' ∧ TendstoInDistribution X atTop Z P P'' := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution hX hα' hν' hfin h

end ExchangeableProcesses

end Kallenberg
