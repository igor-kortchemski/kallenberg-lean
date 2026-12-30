/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.ArrayChecks
public import Kallenberg.Internal.ParticleSystems.CompoundLaws
public import Kallenberg.Internal.ParticleSystems.CompoundSum
public import Kallenberg.Internal.ParticleSystems.LaplaceOrder
public import Kallenberg.Internal.ParticleSystems.RowLaplace
public import Kallenberg.Internal.ParticleSystems.VariationVague

/-! # Compound Poisson random measures and comparison of laws of random measures

[kallenberg2021], 30.2, 30.4 to 30.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksArrays

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- Check of `IsNullRandomMeasureArray`: for random measures that are independent within each row,
the array is null iff, for every bounded measurable set `B`, the masses `ξ_{nj} B` are a null array
of random variables as defined for Chapter 6. They are almost surely finite; the value `∞` is read
as `0`. -/
theorem isNullRandomMeasureArray_iff_forall_isNullArray [Bornology S] {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → Measure S}
    (hξ : ∀ n j, IsRandomMeasure (ξ n j) P) (hind : ∀ n, iIndepFun (ξ n) P) :
    IsNullRandomMeasureArray ξ P ↔
      ∀ B, MeasurableSet B → Bornology.IsBounded B → IsNullArray (fun n j ω ↦ (ξ n j ω B).toReal) P := by
  exact Kallenberg.Internal.ParticleSystems.isNullRandomMeasureArray_iff_forall_isNullArray hξ hind

/-- Check of `IsCompoundPoissonRandomMeasure`: if `η` is a Poisson process on the space of the
measures on `S`, with intensity `Λ`, then `∫ μ η(dμ)` is a compound Poisson process with
characteristic measure `Λ`. -/
theorem isCompoundPoissonRandomMeasure_join {η : Ω → Measure (Measure S)} {Λ : Measure (Measure S)} (hη : IsPoissonProcess η Λ P) :
    IsCompoundPoissonRandomMeasure (fun ω ↦ (η ω).join) Λ P := by
  exact Kallenberg.Internal.ParticleSystems.isCompoundPoissonRandomMeasure_join hη

/-- Check of `IsCompoundPoissonRandomMeasure`: a compound Poisson process with characteristic
measure `Λ` exists, if `Λ` is σ-finite off the zero measure. The mass at the zero measure is
arbitrary. -/
theorem exists_isCompoundPoissonRandomMeasure (Λ : Measure (Measure S)) [SigmaFinite (Λ.restrict {0}ᶜ)] :
    ∃ Q : Measure (Measure S), IsProbabilityMeasure Q ∧ IsCompoundPoissonRandomMeasure (fun μ : Measure S ↦ μ) Λ Q := by
  exact Kallenberg.Internal.ParticleSystems.exists_isCompoundPoissonRandomMeasure Λ

/-- Check of `IsCompoundPoissonRandomMeasure`: its Laplace transform is
`E e^{-ζ f} = exp (-∫ (1 - e^{-μ f}) Λ(dμ))`, for measurable functions `f` with values in `[0, ∞]`.
The integral on the right may be infinite; then both sides are `0`. The zero measure does not
contribute. -/
theorem integral_expNeg_of_isCompoundPoissonRandomMeasure {ζ : Ω → Measure S} {Λ : Measure (Measure S)}
    (hζ : IsCompoundPoissonRandomMeasure ζ Λ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P =
      ENNReal.expNeg (∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂Λ) := by
  exact Kallenberg.Internal.ParticleSystems.integral_expNeg_of_isCompoundPoissonRandomMeasure hζ hf

/-- [kallenberg2021], formula (1) of Chapter 30: for a compound Poisson process `ζ` associated with
the random measure `ξ`, `E e^{-ζ f} = exp (E e^{-ξ f} - 1)`. Here `f` is any measurable function
with values in `[0, ∞]`. -/
theorem integral_expNeg_of_isCompoundPoissonRandomMeasure_map [IsProbabilityMeasure P] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {ξ : Ω → Measure S} (hξ : Measurable ξ) {ζ : Ω' → Measure S}
    (hζ : IsCompoundPoissonRandomMeasure ζ (P.map ξ) P') {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' = Real.exp ((∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P) - 1) := by
  exact Kallenberg.Internal.ParticleSystems.integral_expNeg_of_isCompoundPoissonRandomMeasure_map hξ hζ hf

/-- [kallenberg2021], before Lemma 30.2: let `ξ_j` be independent random measures whose sum is
almost surely finite on bounded sets, and let `ζ_j` be independent compound Poisson processes
associated with the `ξ_j`. Then `∑_j ζ_j` is almost surely finite on bounded sets, and it is a
compound Poisson process whose characteristic measure is the sum of the laws of the `ξ_j`. If there
are infinitely many terms, this sum can have an infinite mass at the zero measure. -/
theorem isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum [Bornology S] [LocalizedSpace S] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {ι : Type*} [Countable ι] {ξ : ι → Ω → Measure S} (hξ : ∀ j, Measurable (ξ j)) (hind : iIndepFun ξ P)
    (hfin : ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ j ω).IsBoundedlyFinite) {ζ : ι → Ω' → Measure S}
    (hζ : ∀ j, IsCompoundPoissonRandomMeasure (ζ j) (P.map (ξ j)) P') (hindζ : iIndepFun ζ P') :
    IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ j ω) P' ∧
      IsCompoundPoissonRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ j ω) (Measure.sum fun j ↦ P.map (ξ j)) P' := by
  exact Kallenberg.Internal.ParticleSystems.isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum hξ hind hfin hζ hindζ

end ChecksArrays

section ChecksEquivalence

/-- Check of `SubseqEquivInLawVague`: the limits may be random measures `ζ` on any probability
space. The case `k = id` is that of the full sequences. -/
theorem tendstoInLawVague_iff_of_subseqEquivInLawVague {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} {Ω' : ℕ → Type*}
    {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (h : SubseqEquivInLawVague ξ η P P') {k : ℕ → ℕ} (hk : StrictMono k) {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ζ : Ω₀ → Measure S} (hζ : IsRandomMeasure ζ P₀) :
    TendstoInLawVague (fun n ↦ ξ (k n)) atTop ζ (fun n ↦ P (k n)) P₀ ↔
      TendstoInLawVague (fun n ↦ η (k n)) atTop ζ (fun n ↦ P' (k n)) P₀ := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_iff_of_subseqEquivInLawVague h hk hζ

/-- Check of `EquivInLawLocalTotalVariation`: two equivalent families have the same limits for the
local convergence in total variation. -/
theorem tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation {S : Type*} [MeasurableSpace S] [Bornology S] {ι : Type*}
    {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {Ω' : ι → Type*}
    {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω' i → Measure S}
    (h : EquivInLawLocalTotalVariation ξ η l P P') {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} {ζ : Ω₀ → Measure S} :
    TendstoInLawLocalTotalVariation ξ l ζ P P₀ ↔ TendstoInLawLocalTotalVariation η l ζ P' P₀ := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation h

/-- Check of `EquivInLawTotalVariation`: on a bounded space, the local version is the same relation.
-/
theorem equivInLawLocalTotalVariation_iff_equivInLawTotalVariation {S : Type*} [MeasurableSpace S] [Bornology S] [BoundedSpace S]
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {Ω' : ι → Type*}
    {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω' i → Measure S}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i)) :
    EquivInLawLocalTotalVariation ξ η l P P' ↔ EquivInLawTotalVariation ξ η l P P' := by
  exact Kallenberg.Internal.ParticleSystems.equivInLawLocalTotalVariation_iff_equivInLawTotalVariation hξ hη

/-- Check of `EquivInLawLocalTotalVariation`: for random measures, it implies the relation `∼` for
the vague topology. -/
theorem subseqEquivInLawVague_of_equivInLawLocalTotalVariation {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P' n))
    (h : EquivInLawLocalTotalVariation ξ η atTop P P') : SubseqEquivInLawVague ξ η P P' := by
  exact Kallenberg.Internal.ParticleSystems.subseqEquivInLawVague_of_equivInLawLocalTotalVariation hξ hη h

/-- Check of `HasTightBoundedMasses`: on a metric space whose closed balls are compact, it is vague
tightness. -/
theorem isVaguelyTight_iff_hasTightBoundedMasses {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ξ : ∀ i, Ω i → Measure S} (hξ : ∀ i, IsRandomMeasure (ξ i) (P i)) : IsVaguelyTight ξ P ↔ HasTightBoundedMasses ξ P := by
  exact Kallenberg.Internal.ParticleSystems.isVaguelyTight_iff_hasTightBoundedMasses hξ

end ChecksEquivalence

end Kallenberg
