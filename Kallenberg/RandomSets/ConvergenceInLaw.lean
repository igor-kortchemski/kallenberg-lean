/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
public import Kallenberg.Internal.RandomSets.ClusterIdentity
public import Kallenberg.Internal.RandomSets.ContinuityClass
public import Kallenberg.Internal.RandomSets.FellCriteria
public import Kallenberg.Internal.RandomSets.FellFilterLimits
public import Kallenberg.Internal.RandomSets.OuterHitBounds
public import Kallenberg.VagueConvergence.Definitions

/-! # Convergence in law of random closed sets

[kallenberg2021], 23.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definition -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S] [MeasurableSpace S] {φ : Ω → FellCloseds S}

/-- For an almost everywhere measurable random closed set `φ` under a probability measure `P`, a set
`B` belongs to `hittingContinuitySets φ P` exactly when it is Borel, its closure is compact, and `φ`
misses its interior and its closure with the same probability. The classes of closed sets missing
the interior and missing the compact closure are Borel for the Fell topology on any space `S`. Their
inverse images under `φ` are measurable for the completion of `P`. -/
theorem mem_hittingContinuitySets_iff [IsProbabilityMeasure P] (hφ : AEMeasurable φ P) {B : Set S} :
    B ∈ hittingContinuitySets φ P ↔ MeasurableSet B ∧ IsCompact (closure B) ∧
      P {ω | (φ ω : Set S) ∩ interior B = ∅} = P {ω | (φ ω : Set S) ∩ closure B = ∅} := by
  exact Kallenberg.Internal.RandomSets.mem_hittingContinuitySets_iff hφ

/-- [kallenberg2021], before Theorem 23.24: the class `Ŝ_φ` is separating. The measurability of `φ`
is not used: the function `B ↦ P {φ ∩ B ≠ ∅}`, read with the outer measure, is non-decreasing for
every map `φ`. -/
theorem isSeparatingClass_hittingContinuitySets [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] [IsFiniteMeasure P] :
    IsSeparatingClass (hittingContinuitySets φ P) := by
  exact Kallenberg.Internal.RandomSets.isSeparatingClass_hittingContinuitySets

end Checks

/-! ### 23.24: convergence of random closed sets -/

section Convergence

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space S] {φ : ∀ i, Ω i → FellCloseds S} {ψ : Ω' → FellCloseds S}

/-- In [kallenberg2021], Theorem 23.24 (Norberg, Kallenberg), let `𝒰` be a separating class such
that `ψ` meets the interior and the closure of each `U ∈ 𝒰` with the same probability. For almost
everywhere measurable random closed sets `φ_i` and `ψ`, convergence `φ_i → ψ` in distribution is
equivalent to `P_i {φ_i ∩ U = ∅} → P' {ψ ∩ U = ∅}` for every `U ∈ 𝒰`, where `P_i` and `P'` are the
respective probability measures. It is not needed that the sets in `𝒰` be Borel; for the others,
these are outer probabilities. -/
theorem tendstoInLaw_fellCloseds_iff_tendsto_measure_inter_eq_empty (hφ : ∀ i, AEMeasurable (φ i) (P i)) (hψ : AEMeasurable ψ P') {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) (hcont : ∀ U ∈ 𝒰, hittingFunction ψ P' (interior U) = hittingFunction ψ P' (closure U)) :
    TendstoInLaw φ l ψ P P' ↔
      ∀ U ∈ 𝒰, Tendsto (fun i ↦ P i {ω | (φ i ω : Set S) ∩ U = ∅}) l (𝓝 (P' {ω | (ψ ω : Set S) ∩ U = ∅})) := by
  exact Kallenberg.Internal.RandomSets.tendstoInLaw_fellCloseds_iff_tendsto_measure_inter_eq_empty hφ hψ h𝒰 hcont

/-- [kallenberg2021], Theorem 23.24, last sentence: in the criterion one may take for `𝒰` the whole
class `Ŝ_ψ`. -/
theorem tendstoInLaw_fellCloseds_iff_forall_mem_hittingContinuitySets [MeasurableSpace S] [BorelSpace S] (hφ : ∀ i, AEMeasurable (φ i) (P i))
    (hψ : AEMeasurable ψ P') :
    TendstoInLaw φ l ψ P P' ↔
      ∀ U ∈ hittingContinuitySets ψ P', Tendsto (fun i ↦ P i {ω | (φ i ω : Set S) ∩ U = ∅}) l (𝓝 (P' {ω | (ψ ω : Set S) ∩ U = ∅})) := by
  exact Kallenberg.Internal.RandomSets.tendstoInLaw_fellCloseds_iff_forall_mem_hittingContinuitySets hφ hψ

/-- [kallenberg2021], Theorem 23.24, written with the hitting functions `h(U) = P {φ ∩ U ≠ ∅}`: the
convergence in distribution of `φ_i` to `ψ` is the convergence of the hitting functions on `𝒰`. -/
theorem tendstoInLaw_fellCloseds_iff_tendsto_hittingFunction (hφ : ∀ i, AEMeasurable (φ i) (P i)) (hψ : AEMeasurable ψ P') {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) (hcont : ∀ U ∈ 𝒰, hittingFunction ψ P' (interior U) = hittingFunction ψ P' (closure U)) :
    TendstoInLaw φ l ψ P P' ↔ ∀ U ∈ 𝒰, Tendsto (fun i ↦ hittingFunction (φ i) (P i) U) l (𝓝 (hittingFunction ψ P' U)) := by
  exact Kallenberg.Internal.RandomSets.tendstoInLaw_fellCloseds_iff_tendsto_hittingFunction hφ hψ h𝒰 hcont

end Convergence

end Kallenberg
