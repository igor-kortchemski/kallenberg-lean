/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
public import Kallenberg.Internal.RandomSets.OuterHitBounds
public import Kallenberg.Internal.RandomSets.ClusterIdentity
public import Kallenberg.Internal.RandomSets.FellFilterLimits
public import Kallenberg.Internal.RandomSets.ContinuityClass
public import Kallenberg.VagueConvergence.Definitions
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Avoidance and hitting criteria for convergence in law

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.ConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

namespace FellCriteria

/-- If bounds `q i U` and `p U` lie between the hitting masses of the interior and the closure of
`U` for the laws of `φ i` and `ψ`, and the two bound masses coincide for `ψ`, then the convergence
in law of `φ` to `ψ` is equivalent to the convergence of `q i U` to `p U` on `𝒰`. -/
private lemma tendstoInLaw_iff_tendsto_of_bounds
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] {φ : ∀ i, Ω i → FellCloseds S} {ψ : Ω' → FellCloseds S}
    (hφ : ∀ i, AEMeasurable (φ i) (P i)) (hψ : AEMeasurable ψ P')
    {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    (hcont : ∀ U ∈ 𝒰, hittingFunction ψ P' (interior U) = hittingFunction ψ P' (closure U))
    {q : ι → Set S → ℝ≥0∞} {p : Set S → ℝ≥0∞}
    (hi : ∀ i, ∀ U ∈ 𝒰,
      q i U ∈ Set.Icc
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U))))
    (hp : ∀ U ∈ 𝒰,
      p U ∈ Set.Icc
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U)))) :
    TendstoInLaw φ l ψ P P' ↔ ∀ U ∈ 𝒰, Tendsto (fun i ↦ q i U) l (𝓝 (p U)) := by
  let M : ι → ProbabilityMeasure (FellCloseds S) := fun i ↦ ((P i).map (φ i)).toProbabilityMeasure
  let μ : ProbabilityMeasure (FellCloseds S) := (P'.map ψ).toProbabilityMeasure
  have he : ∀ U ∈ 𝒰, (μ : Measure (FellCloseds S)) (FellCloseds.hit (interior U)) =
      (μ : Measure (FellCloseds S)) (FellCloseds.hit (closure U)) :=
    fun U hU ↦ (OuterHitBounds.bounds hψ (h𝒰.isCompact_closure U hU)).2.2 (hcont U hU)
  have hcrit := FellFilterLimits.criterion (l := l) (M := M) (μ := μ) (q := q) (p := p) h𝒰 hi hp he
    (fun ν hν ↦ ClusterIdentity.eq_of_bounds h𝒰 hν hp)
  rw [Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution (l := l) hφ hψ]
  constructor
  · intro h
    exact hcrit.mp h.tendsto
  · intro h
    exact ⟨hφ, hψ, hcrit.mpr h⟩

end FellCriteria

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space S] {φ : ∀ i, Ω i → FellCloseds S} {ψ : Ω' → FellCloseds S}

/-- In [kallenberg2021], Theorem 23.24 (Norberg, Kallenberg), let `𝒰` be a separating class such
that `ψ` meets the interior and the closure of each `U ∈ 𝒰` with the same probability. For almost
everywhere measurable random closed sets `φ_i` and `ψ`, convergence `φ_i → ψ` in distribution is
equivalent to `P_i {φ_i ∩ U = ∅} → P' {ψ ∩ U = ∅}` for every `U ∈ 𝒰`, where `P_i` and `P'` are the
respective probability measures. It is not needed that the sets in `𝒰` be Borel. -/
theorem tendstoInLaw_fellCloseds_iff_tendsto_measure_inter_eq_empty (hφ : ∀ i, AEMeasurable (φ i) (P i))
    (hψ : AEMeasurable ψ P') {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    (hcont : ∀ U ∈ 𝒰, hittingFunction ψ P' (interior U) = hittingFunction ψ P' (closure U)) :
    TendstoInLaw φ l ψ P P' ↔
      ∀ U ∈ 𝒰, Tendsto (fun i ↦ P i {ω | (φ i ω : Set S) ∩ U = ∅}) l (𝓝 (P' {ω | (ψ ω : Set S) ∩ U = ∅})) := by
  have hi : ∀ i, ∀ U ∈ 𝒰,
      (1 - P i {ω | (φ i ω : Set S) ∩ U = ∅}) ∈ Set.Icc
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U))) :=
    fun i U hU ↦ (OuterHitBounds.bounds (hφ i) (h𝒰.isCompact_closure U hU)).2.1
  have hp : ∀ U ∈ 𝒰,
      (1 - P' {ω | (ψ ω : Set S) ∩ U = ∅}) ∈ Set.Icc
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U))) :=
    fun U hU ↦ (OuterHitBounds.bounds hψ (h𝒰.isCompact_closure U hU)).2.1
  rw [FellCriteria.tendstoInLaw_iff_tendsto_of_bounds (q := fun i U ↦ 1 - P i {ω | (φ i ω : Set S) ∩ U = ∅})
    (p := fun U ↦ 1 - P' {ω | (ψ ω : Set S) ∩ U = ∅}) hφ hψ h𝒰 hcont hi hp]
  constructor
  · intro h U hU
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) (h U hU) (Or.inl ENNReal.one_ne_top)
    have hpt : ∀ i, (1 : ℝ≥0∞) - ((1 : ℝ≥0∞) - P i {ω | (φ i ω : Set S) ∩ U = ∅}) =
        P i {ω | (φ i ω : Set S) ∩ U = ∅} :=
      fun i ↦ ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    have hlim : (1 : ℝ≥0∞) - ((1 : ℝ≥0∞) - P' {ω | (ψ ω : Set S) ∩ U = ∅}) =
        P' {ω | (ψ ω : Set S) ∩ U = ∅} :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    simpa only [hpt, hlim] using hsub
  · intro h U hU
    exact ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) (h U hU) (Or.inl ENNReal.one_ne_top)

/-- [kallenberg2021], Theorem 23.24, last sentence: in the criterion one may take for `𝒰` the whole
class `Ŝ_ψ` of hitting continuity sets. -/
theorem tendstoInLaw_fellCloseds_iff_forall_mem_hittingContinuitySets [MeasurableSpace S] [BorelSpace S]
    (hφ : ∀ i, AEMeasurable (φ i) (P i)) (hψ : AEMeasurable ψ P') :
    TendstoInLaw φ l ψ P P' ↔
      ∀ U ∈ hittingContinuitySets ψ P',
        Tendsto (fun i ↦ P i {ω | (φ i ω : Set S) ∩ U = ∅}) l (𝓝 (P' {ω | (ψ ω : Set S) ∩ U = ∅})) := by
  exact tendstoInLaw_fellCloseds_iff_tendsto_measure_inter_eq_empty hφ hψ
    (isSeparatingClass_hittingContinuitySets (φ := ψ) (P := P'))
    (fun _ hU ↦ hU.2.2)

/-- [kallenberg2021], Theorem 23.24, written with the hitting functions `h(U) = P {φ ∩ U ≠ ∅}`:
convergence in distribution of `φ_i` to `ψ` is equivalent to the convergence of the hitting
functions on `𝒰`. -/
theorem tendstoInLaw_fellCloseds_iff_tendsto_hittingFunction (hφ : ∀ i, AEMeasurable (φ i) (P i))
    (hψ : AEMeasurable ψ P') {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    (hcont : ∀ U ∈ 𝒰, hittingFunction ψ P' (interior U) = hittingFunction ψ P' (closure U)) :
    TendstoInLaw φ l ψ P P' ↔
      ∀ U ∈ 𝒰, Tendsto (fun i ↦ hittingFunction (φ i) (P i) U) l (𝓝 (hittingFunction ψ P' U)) := by
  have hi : ∀ i, ∀ U ∈ 𝒰,
      P i (φ i ⁻¹' FellCloseds.hit U) ∈ Set.Icc
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        ((((P i).map (φ i)).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U))) :=
    fun i U hU ↦ (OuterHitBounds.bounds (hφ i) (h𝒰.isCompact_closure U hU)).1
  have hp : ∀ U ∈ 𝒰,
      P' (ψ ⁻¹' FellCloseds.hit U) ∈ Set.Icc
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (interior U)))
        (((P'.map ψ).toProbabilityMeasure : Measure (FellCloseds S))
          (FellCloseds.hit (closure U))) :=
    fun U hU ↦ (OuterHitBounds.bounds hψ (h𝒰.isCompact_closure U hU)).1
  rw [FellCriteria.tendstoInLaw_iff_tendsto_of_bounds
    (q := fun i U ↦ P i (φ i ⁻¹' FellCloseds.hit U))
    (p := fun U ↦ P' (ψ ⁻¹' FellCloseds.hit U)) hφ hψ h𝒰 hcont hi hp]
  simp only [hittingFunction, Measure.real_def]
  constructor
  · intro h U hU
    exact (ENNReal.tendsto_toReal_iff (fi := l)
      (f := fun i ↦ P i (φ i ⁻¹' FellCloseds.hit U)) (x := P' (ψ ⁻¹' FellCloseds.hit U))
      (fun i ↦ measure_ne_top (P i) _) (measure_ne_top P' _)).mpr (h U hU)
  · intro h U hU
    exact (ENNReal.tendsto_toReal_iff (fi := l)
      (f := fun i ↦ P i (φ i ⁻¹' FellCloseds.hit U)) (x := P' (ψ ⁻¹' FellCloseds.hit U))
      (fun i ↦ measure_ne_top (P i) _) (measure_ne_top P' _)).mp (h U hU)

end Kallenberg.Internal.RandomSets
