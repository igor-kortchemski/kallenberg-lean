/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.DefinitionsConvergence
public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Kallenberg.Internal.RandomSets.FellMetric
import Kallenberg.Internal.RandomSets.HitSubbasis
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Ultrafilter

/-! # Auxiliary results: Weak convergence along arbitrary filters

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.ConvergenceInLaw`.

Weak convergence of laws on the space of closed sets, along an arbitrary filter, is equivalent to
the convergence of set functions squeezed between the masses of the hitting events of the interiors
and of the closures of the sets of a separating class. The space of laws is compact, so it is enough
to identify the cluster points. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

namespace Kallenberg.Internal.RandomSets.FellFilterLimits

/-- If laws on the space of closed sets converge along a filter, then the lower and upper limits of
a function squeezed between the masses of the hitting events of the interior and of the closure of
`U` lie between the corresponding masses for the limit law. -/
private lemma le_liminf_and_limsup_le {ι S : Type*} {f : Filter ι} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {U : Set S} (hU : IsCompact (closure U))
    {M : ι → ProbabilityMeasure (FellCloseds S)} {ν : ProbabilityMeasure (FellCloseds S)} {q : ι → ℝ≥0∞}
    (hi : ∀ i, q i ∈ Set.Icc ((M i : Measure _) (FellCloseds.hit (interior U))) ((M i : Measure _) (FellCloseds.hit (closure U))))
    (ht : Tendsto M f (𝓝 ν)) :
    (ν : Measure _) (FellCloseds.hit (interior U)) ≤ f.liminf q ∧ f.limsup q ≤ (ν : Measure _) (FellCloseds.hit (closure U)) := by
  obtain ⟨_, _⟩ := compactSpace_and_metrizableSpace_fellCloseds (S := S)
  exact ⟨(ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (HitSubbasis.open_hit isOpen_interior)).trans
      (liminf_le_liminf (Eventually.of_forall fun i ↦ (hi i).1)),
    (limsup_le_limsup (Eventually.of_forall fun i ↦ (hi i).2)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (HitSubbasis.closed_hit hU))⟩

/-- Let `𝒰` be a separating class, let `q i U` lie between the masses that the law `M i` gives to
the sets of the closed sets hitting the interior and the closure of `U`, and let `p U` lie between
the same masses for the law `μ`, which are equal. If `μ` is the only law with these bounds for `p`,
then `M` converges weakly to `μ` along the filter `l` iff `q i U` converges to `p U` along `l` for
all `U` in `𝒰`. The filter is arbitrary. -/
theorem criterion {ι S : Type*} {l : Filter ι} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {𝒰 : Set (Set S)} (hs : IsSeparatingClass 𝒰)
    {M : ι → ProbabilityMeasure (FellCloseds S)} {μ : ProbabilityMeasure (FellCloseds S)}
    {q : ι → Set S → ℝ≥0∞} {p : Set S → ℝ≥0∞}
    (hi : ∀ i, ∀ U ∈ 𝒰, q i U ∈ Set.Icc ((M i : Measure _) (FellCloseds.hit (interior U)))
      ((M i : Measure _) (FellCloseds.hit (closure U))))
    (hp : ∀ U ∈ 𝒰, p U ∈ Set.Icc ((μ : Measure _) (FellCloseds.hit (interior U)))
      ((μ : Measure _) (FellCloseds.hit (closure U))))
    (he : ∀ U ∈ 𝒰, (μ : Measure _) (FellCloseds.hit (interior U)) =
      (μ : Measure _) (FellCloseds.hit (closure U)))
    (uniq : ∀ ν : ProbabilityMeasure (FellCloseds S),
      (∀ U ∈ 𝒰, p U ∈ Set.Icc ((ν : Measure _) (FellCloseds.hit (interior U)))
        ((ν : Measure _) (FellCloseds.hit (closure U)))) → ν = μ) :
    Tendsto M l (𝓝 μ) ↔ ∀ U ∈ 𝒰, Tendsto (fun i ↦ q i U) l (𝓝 (p U)) := by
  constructor
  · intro ht U hU
    obtain ⟨hlow, hup⟩ := le_liminf_and_limsup_le (hs.isCompact_closure U hU) (fun i ↦ hi i U hU) ht
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact ((hp U hU).2.trans (he U hU).ge).trans hlow
    · exact hup.trans ((he U hU).ge.trans (hp U hU).1)
  · intro h
    obtain ⟨_, _⟩ := compactSpace_and_metrizableSpace_fellCloseds (S := S)
    refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ uniq ν fun U hU ↦ ?_
    obtain ⟨u, hu, ht⟩ := mapClusterPt_iff_ultrafilter.1 hν
    obtain ⟨hlow, hup⟩ := le_liminf_and_limsup_le (hs.isCompact_closure U hU) (fun i ↦ hi i U hU) ht
    have hlim : Tendsto (fun i ↦ q i U) (u : Filter ι) (𝓝 (p U)) := (h U hU).mono_left hu
    rw [hlim.liminf_eq] at hlow
    rw [hlim.limsup_eq] at hup
    exact ⟨hlow, hup⟩

end Kallenberg.Internal.RandomSets.FellFilterLimits
