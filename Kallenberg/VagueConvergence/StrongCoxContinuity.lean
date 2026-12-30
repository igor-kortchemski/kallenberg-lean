/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.PoissonTotalVariation
public import Kallenberg.Internal.VagueConvergence.LocalTotalVariation

/-! # Local total variation convergence for Cox processes

[kallenberg2021], 23.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### 23.21 and 23.22: Cox processes and thinnings -/

section StrongCoxContinuity

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Theorem 23.22, first part: let `ζ, ξ_1, ξ_2, …` be Cox processes directed by
the random measures `θ, η_1, η_2, …`. If `‖η_n - θ‖_B → 0` in probability for every bounded
measurable set `B`, then for every such `B` the law of the restriction of `ξ_n` to `B` converges in
total variation to that of `ζ`. The space is any localized Borel space. -/
theorem tendstoInLawLocalTotalVariation_of_isCoxProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ η : ℕ → Ω → Measure S} {ζ θ : Ω → Measure S} (hξ : ∀ n, IsCoxProcess (ξ n) (η n) P) (hζ : IsCoxProcess ζ θ P)
    (h : TendstoInMeasureLocalTotalVariation η atTop θ P) : TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawLocalTotalVariation_of_isCoxProcess hξ hζ h

omit [StandardBorelSpace S] in
/-- [kallenberg2021], Theorem 23.22, second part: if the directing measures `ν, μ_1, μ_2, …` are not
random, that is, for Poisson processes, the two convergences are equivalent. The processes may be
defined on different probability spaces. The first convergence is then the one of the first part,
see `tendstoInMeasureLocalTotalVariation_const_iff`. -/
theorem tendstoLocallyInTotalVariation_iff_tendstoInLawLocalTotalVariation_of_isCoxProcess {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} {μ : ℕ → Measure S} {ν : Measure S}
    (hξ : ∀ n, IsCoxProcess (ξ n) (fun _ ↦ μ n) (P n)) (hζ : IsCoxProcess ζ (fun _ ↦ ν) P') :
    Measure.TendstoLocallyInTotalVariation μ atTop ν ↔ TendstoInLawLocalTotalVariation ξ atTop ζ P P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoLocallyInTotalVariation_iff_tendstoInLawLocalTotalVariation_of_isCoxProcess hξ hζ

end StrongCoxContinuity

end Kallenberg

