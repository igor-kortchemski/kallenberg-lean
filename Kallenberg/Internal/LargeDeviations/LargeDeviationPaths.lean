/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Large deviations helpers: continuous paths on the half-line

Compactness of the intervals `[0, T]` of `ℝ≥0`, integrability of continuous paths on them, open sets
of paths for the topology of uniform convergence on compact sets, and the speed `ε²` of Schilder's
theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The speed `ε²` tends to `0` from the right as `ε` does. -/
theorem tendsto_sq_nhdsGT_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (Set.mem_Ioi.1 hε) 2

/-- The interval `[0, T]` of `ℝ≥0` is a compact space. -/
theorem compactSpace_Iic (T : ℝ≥0) : CompactSpace (Set.Iic T) := by
  rw [← isCompact_iff_compactSpace, ← Set.Icc_bot]
  exact isCompact_Icc

/-- A continuous path is integrable on `(0, t]` for `lebesgueNNReal`. -/
theorem integrableOn_Ioc_lebesgueNNReal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ≥0 → E} (hf : Continuous f) (t : ℝ≥0) : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal := by
  refine hf.continuousOn.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self ?_
  have hle : lebesgueNNReal (Set.Ioc 0 t) ≤ (t : ℝ≥0∞) := by
    rw [← Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic t]
    exact measure_mono Set.Ioc_subset_Iic_self
  exact ne_top_of_le_ne_top (by simp) hle

/-- An open set of paths contains, with a path, all the paths that are uniformly close to it on some
interval `[0, R]`. -/
theorem exists_forall_dist_lt_subset_of_isOpen {E : Type*} [PseudoMetricSpace E] {G : Set C(ℝ≥0, E)} (hG : IsOpen G) {x : C(ℝ≥0, E)}
    (hx : x ∈ G) : ∃ (R : ℝ≥0) (δ : ℝ), 0 < δ ∧ {y : C(ℝ≥0, E) | ∀ t : ℝ≥0, t ≤ R → dist (y t) (x t) < δ} ⊆ G := by
  have hUnif : (uniformity C(ℝ≥0, E)).HasBasis
      (fun p : Set ℝ≥0 × ℝ ↦ IsCompact p.1 ∧ 0 < p.2)
      (fun p ↦ {fg : C(ℝ≥0, E) × C(ℝ≥0, E) | ∀ t ∈ p.1, dist (fg.1 t) (fg.2 t) < p.2}) :=
    (Metric.uniformity_basis_dist (α := E)).compactConvergenceUniformity
  obtain ⟨⟨K, δ⟩, ⟨hK, hδ⟩, hsub⟩ := (nhds_basis_uniformity hUnif).mem_iff.mp (hG.mem_nhds hx)
  obtain ⟨R, hR⟩ := hK.bddAbove
  exact ⟨R, δ, hδ, fun y hy ↦ hsub fun t ht ↦ hy t (hR ht)⟩

end Kallenberg.Internal.LargeDeviations
