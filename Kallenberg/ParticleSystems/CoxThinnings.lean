/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
public import Kallenberg.Internal.ParticleSystems.CompatibleMetric
public import Kallenberg.Internal.ParticleSystems.ScaledParent
public import Kallenberg.Internal.ParticleSystems.ThinningCriterion
public import Kallenberg.Internal.ParticleSystems.ThinningLimits
public import Kallenberg.Internal.ParticleSystems.TransferDirector
public import Kallenberg.Internal.ParticleSystems.TwoRates

/-! # Limits of thinnings and Cox processes

[kallenberg2021], 30.7, 30.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### 30.7: limits of thinnings -/

section Thinnings

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ → I} {ξ η : ∀ n, Ω n → Measure S}

/-- [kallenberg2021], Corollary 30.7, with a given limit: let `ξ_n` be a `p_n`-thinning of the point
process `η_n`, with `p_n → 0`, and let `ζ` be a Cox process directed by `θ`. Then `ξ_n → ζ` in
distribution for the vague topology iff `p_n η_n → θ`. -/
theorem tendstoInLawVague_iff_of_isThinning_of_tendsto_zero (hp : Tendsto p atTop (𝓝 0))
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p n) (P n)) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P') :
    TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ P P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_iff_of_isThinning_of_tendsto_zero hp hξ hζ

/-- [kallenberg2021], Corollary 30.7, existence of the other limit: let `ξ_n` be a `p_n`-thinning of
the point process `η_n`, with `p_n → 0`. If one of the sequences `ξ_n` and `p_n η_n` converges in
distribution to some random measure `ζ`, for the vague topology, then there are a random measure
`θ₀` and a Cox process `ζ₀` directed by `θ₀` such that `ξ_n → ζ₀` and `p_n η_n → θ₀`, and `ζ` has
the law of `ζ₀`, or of `θ₀`, respectively. -/
theorem exists_isCoxProcess_of_tendstoInLawVague_of_isThinning (hp : Tendsto p atTop (𝓝 0))
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) := by
  exact Kallenberg.Internal.ParticleSystems.exists_isCoxProcess_of_tendstoInLawVague_of_isThinning hp hξ hζ

end Thinnings

/-! ### 30.8: Mecke's characterization of Cox processes -/

section CoxCriterion

variable {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- For the equivalence in [kallenberg2021], Corollary 30.8 (Mecke), let `ξ` be a measurable random
element of the space of measures on `S`. The following conditions are equivalent. First, `ξ` is a
Cox process directed by some random measure on an extension of the probability space. Second, `ξ`
has the law of a Cox process. Third, for every `p ∈ (0, 1)`, `ξ` has the law of a `p`-thinning of
some point process. Fourth, for some sequence `p_n ∈ [0, 1]` with `p_n → 0`, `ξ` has the law of a
`p_n`-thinning of some point process for every `n`. Each condition implies that `ξ` is a point
process. For an example where the extension in the first condition is needed, see
`exists_forall_isThinning_and_not_isCoxProcess`. -/
theorem isCoxProcess_tfae_isThinning {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    List.TFAE [
      ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : Ω' → Measure S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsCoxProcess (fun ω ↦ ξ (π ω)) η P',
      ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ η : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ η P₀ ∧ IdentDistrib ξ ζ P P₀,
      ∀ p : I, 0 < p → p < 1 →
        ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀,
      ∃ p : ℕ → I, Tendsto p atTop (𝓝 0) ∧
        ∀ n, ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p n) P₀ ∧ IdentDistrib ξ ζ P P₀] := by
  exact Kallenberg.Internal.ParticleSystems.isCoxProcess_tfae_isThinning hξ

/-- [kallenberg2021], Corollary 30.8 (Mecke), last assertion: let `ξ` be a Cox process directed by
`η`. If `ξ` has the law of a `p`-thinning of a point process `ξ₀`, for some `p` in `(0, 1]`, then
`ξ₀` is a Cox process, on an extension of its probability space, and its directing measure has the
law of `p⁻¹ η`. This holds for every such `ξ₀`. -/
theorem exists_extension_isCoxProcess_of_isThinning {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {p : I} (hp : 0 < p)
    {Ω₀ : Type w} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ζ ξ₀ : Ω₀ → Measure S}
    (hζ : IsThinning ζ ξ₀ (fun _ ↦ p) P₀) (hid : IdentDistrib ξ ζ P P₀) :
    ∃ (Ω' : Type (max w v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω₀) (θ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P₀ ∧ Function.Surjective π ∧ IsCoxProcess (fun ω ↦ ξ₀ (π ω)) θ P' ∧
        IdentDistrib θ (fun ω ↦ (ENNReal.ofReal p)⁻¹ • η ω) P' P := by
  exact Kallenberg.Internal.ParticleSystems.exists_extension_isCoxProcess_of_isThinning hξ hp hζ hid

/-- [kallenberg2021], Corollary 30.8: on the given probability space there may be no directing
measure. On a space `S` with one point, let `ξ` be a point process whose number of points has a
mixed Poisson law, with the parameters `1` and `2` and weights `1/2`, defined on the space of its
values. For every `p` in `(0, 1)` it has the law of a `p`-thinning, but it is not a Cox process
directed by a random measure defined on this space. -/
theorem exists_forall_isThinning_and_not_isCoxProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure Unit), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      (∀ p : I, 0 < p → p < 1 →
        ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure Unit),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀) ∧
        ¬ ∃ η : Ω → Measure Unit, IsCoxProcess ξ η P := by
  exact Kallenberg.Internal.ParticleSystems.exists_forall_isThinning_and_not_isCoxProcess

end CoxCriterion

end Kallenberg
