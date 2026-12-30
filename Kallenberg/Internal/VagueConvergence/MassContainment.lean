/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.DefinitionsMeasurePaths
import Kallenberg.VagueConvergence.VagueCompactness
import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.VagueConvergence.RenewalVagueComparison
-- `import all` for the private `measure_le_lintegral_of_testFunction_eq_one`
import all Kallenberg.Internal.VagueConvergence.RenewalVagueComparison

/-! # Auxiliary results: Compact inverse images from local mass bounds

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence.MassContainment

/-- There is a sequence of nonnegative continuous functions with bounded support that dominates the
mass of every bounded measurable set, uniformly over all boundedly finite measures. -/
theorem exists_dominating_testFunctions {S : Type*} [MetricSpace S] [MeasurableSpace S] :
    ∃ c : ℕ → S → ℝ≥0, (∀ n, IsVagueTestFunction (c n)) ∧
      ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ n, ∀ μ : BoundedlyFiniteMeasure S,
        (μ : Measure S) B ≤ ∫⁻ s, (c n s : ℝ≥0∞) ∂(μ : Measure S) := by
  by_cases hS : IsEmpty S
  · refine ⟨fun _ _ => 0, fun _ => Kallenberg.Internal.VagueConvergence.isVagueTestFunction_zero, ?_⟩
    intro B hBmeas _
    refine ⟨0, fun μ => ?_⟩
    exact Kallenberg.Internal.VagueConvergence.measure_le_lintegral_of_testFunction_eq_one hBmeas
      (fun s _ => (hS.false s).elim) (μ : Measure S)
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hS
    refine ⟨fun n => Kallenberg.Internal.VagueConvergence.radialCutoff x₀ n,
      fun n => Kallenberg.Internal.VagueConvergence.isVagueTestFunction_radialCutoff x₀ n, ?_⟩
    intro B hBmeas hBbdd
    obtain ⟨r, hr⟩ := hBbdd.subset_closedBall x₀
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, fun μ => ?_⟩
    refine Kallenberg.Internal.VagueConvergence.measure_le_lintegral_of_testFunction_eq_one hBmeas ?_ (μ : Measure S)
    intro s hs
    exact Kallenberg.Internal.VagueConvergence.radialCutoff_eq_one
      (Metric.closedBall_subset_closedBall hn (hr hs))

/-- A continuous map from the space of boundedly finite measures to `ℕ → ℝ≥0` whose coordinates
dominate the mass of every bounded measurable set is proper, when bounded sets have compact
closure. -/
theorem isProperMap_of_forall_measure_le
    {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    (p : ℕ → C(BoundedlyFiniteMeasure S, ℝ≥0))
    (h : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ j, ∀ μ : BoundedlyFiniteMeasure S,
      (μ : Measure S) B ≤ (p j μ : ℝ≥0∞)) :
    IsProperMap (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) ↦ p j μ) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_pi fun j => (p j).continuous, ?_⟩
  intro K hK
  let f : BoundedlyFiniteMeasure S → ℕ → ℝ≥0 := fun μ j => p j μ
  have hclosed : IsClosed (f ⁻¹' K) :=
    hK.isClosed.preimage (continuous_pi fun j => (p j).continuous)
  rw [← hclosed.closure_eq]
  refine Kallenberg.isCompact_closure_boundedlyFiniteMeasure_iff.mpr ⟨?_, ?_⟩
  · intro B hBmeas hBbdd
    obtain ⟨j, hj⟩ := h B hBmeas hBbdd
    obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_apply j).continuousOn
    refine lt_of_le_of_lt (iSup₂_le fun μ hμ => ?_)
      (show (R : ℝ≥0∞) < ∞ from ENNReal.coe_lt_top)
    have hle : (f μ) j ≤ R := hR ⟨f μ, hμ, rfl⟩
    exact (hj μ).trans (ENNReal.coe_le_coe.mpr hle)
  · intro B _ hBbdd
    have hKc : IsCompact (closure B) := (hb B).mp hBbdd
    refine le_antisymm ?_ zero_le
    refine iInf₂_le_of_le (closure B) hKc ?_
    have hdiff : B \ closure B = ∅ := by
      rw [Set.sdiff_eq_empty]
      exact subset_closure
    simp [hdiff]

/-- If the joint map `a ↦ (j ↦ p j a)` from `E` to `ℕ → ℝ≥0` is a closed embedding and maps a
set `A` of càdlàg paths to path sets with relatively compact coordinate ranges on `[0, T]`, then
all values of the paths in `A` up to time `T` lie in a common compact set. -/
theorem exists_isCompact_of_isCompact_closure_postcomp
    {E : Type*} [TopologicalSpace E] (p : ℕ → C(E, ℝ≥0))
    (hp : Topology.IsClosedEmbedding (fun (a : E) (j : ℕ) ↦ p j a))
    {A : Set (CadlagMap ℝ≥0 E)} (hc : ∀ j, IsCompact (closure (CadlagMap.postcomp (p j) '' A)))
    (T : ℝ≥0) : ∃ K : Set E, IsCompact K ∧ ∀ x ∈ A, ∀ t ≤ T, x t ∈ K := by
  let Kj : ℕ → Set ℝ≥0 := fun j =>
    closure (⋃ s ∈ Set.Iic T,
      (fun y : CadlagMap ℝ≥0 ℝ≥0 ↦ y s) '' (CadlagMap.postcomp (p j) '' A))
  have hKj : ∀ j, IsCompact (Kj j) := fun j =>
    Kallenberg.isCompact_closure_biUnion_eval_of_isCompact_closure (hc j) T
  have hKpi : IsCompact {v : ℕ → ℝ≥0 | ∀ j, v j ∈ Kj j} := isCompact_pi_infinite hKj
  let K : Set E := (fun (a : E) (j : ℕ) ↦ p j a) ⁻¹' {v : ℕ → ℝ≥0 | ∀ j, v j ∈ Kj j}
  refine ⟨K, hp.isCompact_preimage hKpi, ?_⟩
  intro x hx t ht
  change (fun (a : E) (j : ℕ) ↦ p j a) (x t) ∈ {v : ℕ → ℝ≥0 | ∀ j, v j ∈ Kj j}
  intro j
  have hmem : (fun y : CadlagMap ℝ≥0 ℝ≥0 ↦ y t) (CadlagMap.postcomp (p j) x) ∈
      (fun y : CadlagMap ℝ≥0 ℝ≥0 ↦ y t) '' (CadlagMap.postcomp (p j) '' A) :=
    ⟨CadlagMap.postcomp (p j) x, ⟨x, hx, rfl⟩, rfl⟩
  refine subset_closure ?_
  refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
  exact hmem

end Kallenberg.Internal.VagueConvergence.MassContainment
