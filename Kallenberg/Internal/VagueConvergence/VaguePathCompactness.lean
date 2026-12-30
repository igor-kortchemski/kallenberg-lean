/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.VagueCadlagPaths
import Kallenberg.Internal.VagueConvergence.MassContainment
import Kallenberg.Internal.VagueConvergence.VagueCoordinates
import Kallenberg.Internal.VagueConvergence.JointOscillation
import Kallenberg.Internal.VagueConvergence.TriplePartition
import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.FunctionalConvergence.PathCompactness
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.UniformSpace.Real

/-! # Auxiliary results: Compactness for one sequence and all tests

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-- Postcomposition with the test integral of `f` maps relatively compact sets of paths to
relatively compact sets. -/
private lemma isCompact_closure_postcomp_image {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [Bornology S] {f : S → ℝ≥0} (hf : IsVagueTestFunction f)
    {A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S))} (hA : IsCompact (closure A)) :
    IsCompact (closure (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral hf) '' A)) := by
  have hK : IsCompact (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral hf) '' closure A) :=
    hA.image (continuous_cadlagMap_postcomp (BoundedlyFiniteMeasure.testIntegral hf))
  exact hK.closure_of_subset (Set.image_mono subset_closure)

section LocallyCompact

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [Bornology S]

/-- [kallenberg2021], Theorem A5.7: on a locally compact, second countable Hausdorff space `S`,
there is a sequence `f_0, f_1, …` in `Ĉ_S` such that, for every set `A` of càdlàg paths in `𝓜_S`,
the set `A` is relatively compact for the Skorohod topology iff for every `j` the set of the real
paths `t ↦ x_t f_j`, `x ∈ A`, is relatively compact. The sequence does not depend on `A`. -/
theorem exists_seq_forall_isCompact_closure_cadlagMap_iff_testIntegral
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ (f : ℕ → S → ℝ≥0) (hf : ∀ j, IsVagueTestFunction (f j)),
      ∀ A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)),
      IsCompact (closure A) ↔
        ∀ j, IsCompact (closure (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j)) '' A)) := by
  obtain ⟨f, hf, hp, hsep⟩ := VagueCoordinates.exists_testIntegral_isClosedEmbedding (S := S) hb
  refine ⟨f, hf, fun A => ?_⟩
  constructor
  · intro hA j
    exact isCompact_closure_postcomp_image (hf j) hA
  · intro hc
    let p : ℕ → C(BoundedlyFiniteMeasure S, ℝ≥0) :=
      fun j => BoundedlyFiniteMeasure.testIntegral (hf j)
    have hp' : Topology.IsClosedEmbedding (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) => p j μ) := hp
    have hsep' : ∀ a b c : BoundedlyFiniteMeasure S, a ≠ b → b ≠ c →
        ∃ j, p j a ≠ p j b ∧ p j b ≠ p j c := hsep
    let P : BoundedlyFiniteMeasure S → (ℕ → ℝ≥0) := fun μ j => p j μ
    let upgradedPi : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace (ℕ → ℝ≥0) :=
      TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → ℝ≥0)
    let comapMetric : MetricSpace (BoundedlyFiniteMeasure S) := hp'.isEmbedding.comapMetricSpace P
    have completeSpace : CompleteSpace (BoundedlyFiniteMeasure S) :=
      VagueCoordinates.completeSpace_comapMetricSpace_of_isClosedEmbedding hp'
    rw [Kallenberg.isCompact_closure_cadlagMap_iff (S := BoundedlyFiniteMeasure S) dense_univ (B := A)]
    constructor
    · intro t _
      obtain ⟨K, hK, hv⟩ := MassContainment.exists_isCompact_of_isCompact_closure_postcomp p hp' hc t
      refine hK.closure_of_subset (s := (fun x : CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S) ↦ x t) '' A) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hv x hx t le_rfl
    · intro t ht
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨r, _hr0, h0r, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      have hr_pos : 0 < r := ENNReal.ofReal_pos.mp h0r
      obtain ⟨K, hK, hv⟩ := MassContainment.exists_isCompact_of_isCompact_closure_postcomp p hp' hc t
      have hsmall := JointOscillation.eventually_forall_dist_le p hsep' hc hK hv (ε := r / 6) (by linarith)
      have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := eventually_mem_nhdsWithin
      filter_upwards [hsmall, hpos] with h hh hpos'
      refine iSup₂_le fun x hx => ?_
      calc modifiedModulus x t h
          ≤ ENNReal.ofReal (6 * (r / 6)) :=
            TriplePartition.modulus_le x ht hpos' (by linarith) (hh x hx).1 (hh x hx).2
        _ = ENNReal.ofReal r := by ring_nf
        _ ≤ ε := le_of_lt hrε

/-- [kallenberg2021], Theorem A5.7, with all the test functions: a set `A` of càdlàg paths in `𝓜_S`
is relatively compact for the Skorohod topology iff for every `f` in `Ĉ_S` the set of the real paths
`t ↦ x_t f`, `x ∈ A`, is relatively compact. -/
theorem isCompact_closure_cadlagMap_iff_forall_testIntegral
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S))} :
    IsCompact (closure A) ↔ ∀ (f : S → ℝ≥0) (hf : IsVagueTestFunction f),
      IsCompact (closure (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral hf) '' A)) := by
  constructor
  · intro hA f hf
    exact isCompact_closure_postcomp_image hf hA
  · intro h
    obtain ⟨f, hf, hseq⟩ := exists_seq_forall_isCompact_closure_cadlagMap_iff_testIntegral (S := S) hb
    exact (hseq A).mpr (fun j => h (f j) (hf j))

end LocallyCompact

end Kallenberg.Internal.VagueConvergence
