/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.CompactRange
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel

/-! # Auxiliary results: Compact containment for marginal laws

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Theorem 23.8 (iii): if the càdlàg processes `X i` are tight for the Skorohod
topology, then for every `t` the variables `X i s`, for all `i` and all `s ≤ t` together, are tight
in `S`. -/
theorem isTightMeasureSet_biUnion_eval_cadlagMap {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : ∀ i, Ω i → CadlagMap ℝ≥0 S} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) (t : ℝ≥0) :
    IsTightMeasureSet (⋃ s ∈ Set.Iic t, Set.range fun i ↦ (P i).map fun ω ↦ X i ω s) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  intro ε hε
  obtain ⟨B, hB, hBε⟩ := h ε hε
  let metrizableCadlag : TopologicalSpace.MetrizableSpace (CadlagMap ℝ≥0 S) :=
    Kallenberg.Internal.FunctionalConvergence.metrizableSpace_cadlagMap_nnreal
  have hB_cl : IsCompact (closure B) := by
    rw [hB.isClosed.closure_eq]
    exact hB
  let C : Set S := closure (⋃ s ∈ Set.Iic t, (fun x : CadlagMap ℝ≥0 S ↦ x s) '' B)
  have hC : IsCompact C :=
    Kallenberg.Internal.FunctionalConvergence.isCompact_closure_biUnion_eval_of_isCompact_closure hB_cl t
  refine ⟨C, hC, ?_⟩
  intro μ hμ
  obtain ⟨s, hs, i, rfl⟩ := Set.mem_iUnion₂.1 hμ
  have hEval : Measurable fun (x : CadlagMap ℝ≥0 S) ↦ x s := measurable_cadlagMap_eval s
  have hEval_i : AEMeasurable (fun ω ↦ X i ω s) (P i) := hEval.comp_aemeasurable (hX i)
  change (P i).map (fun ω ↦ X i ω s) Cᶜ ≤ ε
  rw [Measure.map_apply_of_aemeasurable hEval_i hC.isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ X i ω s) ⁻¹' Cᶜ ⊆ X i ⁻¹' Bᶜ := by
    intro ω hω hωB
    exact hω (subset_closure (Set.mem_iUnion₂.2 ⟨s, hs, ⟨X i ω, hωB, rfl⟩⟩))
  exact (measure_mono hsub).trans
    ((Measure.le_map_apply (hX i) Bᶜ).trans (hBε ((P i).map (X i)) ⟨i, rfl⟩))

end Kallenberg.Internal.FunctionalConvergence
