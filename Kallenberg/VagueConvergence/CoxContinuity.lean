/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.CoxTransformContinuity
public import Kallenberg.Internal.VagueConvergence.ThinningContinuity
public import Kallenberg.Internal.VagueConvergence.CoxLimitExistence
public import Kallenberg.Internal.VagueConvergence.PointProcessLimitExistence

/-! # Cox process and thinning convergence

[kallenberg2021], 23.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### 23.21 and 23.22: Cox processes and thinnings -/

section CoxContinuity

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ η : ∀ n, Ω n → Measure S} {ζ θ : Ω' → Measure S}

/-- [kallenberg2021], Theorem 23.21, for Cox processes with a given limit: let `ξ_n` be a Cox
process directed by `η_n`, and `ζ` a Cox process directed by `θ`. Then `ξ_n → ζ` in distribution for
the vague topology iff `η_n → θ`, and in that case `(ξ_n, η_n) → (ζ, θ)` jointly. -/
theorem tendstoInLawVague_iff_and_pair_of_isCoxProcess (hξ : ∀ n, IsCoxProcess (ξ n) (η n) (P n)) (hζ : IsCoxProcess ζ θ P') :
    (TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague η atTop θ P P') ∧
      (TendstoInLawVague η atTop θ P P' → TendstoInLawVaguePair ξ η atTop ζ θ P P') := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_iff_and_pair_of_isCoxProcess hξ hζ

/-- [kallenberg2021], Theorem 23.21, for Cox processes, existence of the other limit: let `ξ_n` be a
Cox process directed by `η_n`. If one of the sequences `ξ_n` and `η_n` converges in distribution to
some random measure `ζ`, for the vague topology, then there are a random measure `θ₀` and a Cox
process `ζ₀` directed by `θ₀` such that `ξ_n → ζ₀`, `η_n → θ₀` and `(ξ_n, η_n) → (ζ₀, θ₀)`, and `ζ`
has the law of `ζ₀`, or of `θ₀`, respectively. In the first case it is not assumed that `ζ` is a
point process. -/
theorem exists_isCoxProcess_of_tendstoInLawVague (hξ : ∀ n, IsCoxProcess (ξ n) (η n) (P n)) (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) ∧
      (TendstoInLawVague η atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) := by
  exact Kallenberg.Internal.VagueConvergence.exists_isCoxProcess_of_tendstoInLawVague hξ hζ

/-- [kallenberg2021], Theorem 23.21, for thinnings with a given limit: for a fixed `p` in `(0, 1]`,
let `ξ_n` be a `p`-thinning of the point process `η_n`, and `ζ` a `p`-thinning of the point process
`θ`. Then `ξ_n → ζ` in distribution for the vague topology iff `η_n → θ`, and in that case
`(ξ_n, η_n) → (ζ, θ)` jointly. -/
theorem tendstoInLawVague_iff_and_pair_of_isThinning {p : I} (hp : 0 < p) (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p) (P n))
    (hζ : IsThinning ζ θ (fun _ ↦ p) P') :
    (TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague η atTop θ P P') ∧
      (TendstoInLawVague η atTop θ P P' → TendstoInLawVaguePair ξ η atTop ζ θ P P') := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_iff_and_pair_of_isThinning hp hξ hζ

/-- [kallenberg2021], Theorem 23.21, for thinnings, existence of the other limit: for a fixed `p` in
`(0, 1]`, let `ξ_n` be a `p`-thinning of the point process `η_n`. If one of the sequences `ξ_n` and
`η_n` converges in distribution to some random measure `ζ`, for the vague topology, then there are a
point process `θ₀` and a `p`-thinning `ζ₀` of `θ₀` such that `ξ_n → ζ₀`, `η_n → θ₀` and
`(ξ_n, η_n) → (ζ₀, θ₀)`, and `ζ` has the law of `ζ₀`, or of `θ₀`, respectively. It is not assumed
that `ζ` is a point process. -/
theorem exists_isThinning_of_tendstoInLawVague {p : I} (hp : 0 < p) (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p) (P n))
    (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ₀ θ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧
          TendstoInLawVague ξ atTop ζ₀ P P₀ ∧ TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) ∧
      (TendstoInLawVague η atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ₀ θ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧
            TendstoInLawVague ξ atTop ζ₀ P P₀ ∧ TendstoInLawVague η atTop θ₀ P P₀ ∧
              TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) := by
  exact Kallenberg.Internal.VagueConvergence.exists_isThinning_of_tendstoInLawVague hp hξ hζ

end CoxContinuity

end Kallenberg

