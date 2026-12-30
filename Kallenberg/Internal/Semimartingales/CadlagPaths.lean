/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Càdlàg paths: finite sums and localization

Finite sums of real paths that are right-continuous, or right-continuous with left limits, and the
fact that being càdlàg is a local property. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- A finite sum of right-continuous paths is right-continuous. -/
theorem isRightContinuous_finsetSum {ι : Type*} (s : Finset ι) {x : ι → ℝ≥0 → ℝ}
    (hx : ∀ i ∈ s, IsRightContinuous (x i)) : IsRightContinuous fun t ↦ ∑ i ∈ s, x i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- A finite sum of càdlàg paths is càdlàg. -/
theorem isCadlag_finsetSum {ι : Type*} (s : Finset ι) {x : ι → ℝ≥0 → ℝ}
    (hx : ∀ i ∈ s, IsCadlag (x i)) : IsCadlag fun t ↦ ∑ i ∈ s, x i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- A path which agrees near each time with a càdlàg path is càdlàg. -/
theorem isCadlag_of_forall_exists_eventuallyEq {x : ℝ≥0 → ℝ}
    (h : ∀ t : ℝ≥0, ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧ x =ᶠ[𝓝 t] g) : IsCadlag x := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨g, hg, hxg⟩ := h t
    exact (hg.isRightContinuous t).congr_of_eventuallyEq (hxg.filter_mono nhdsWithin_le_nhds) hxg.eq_of_nhds
  · obtain ⟨g, hg, hxg⟩ := h t
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT t
    exact ⟨l, hl.congr' (hxg.filter_mono nhdsWithin_le_nhds).symm⟩

end Kallenberg.Internal.Semimartingales
