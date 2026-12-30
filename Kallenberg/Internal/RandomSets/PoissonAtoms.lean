/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.HittingLaws
public import Kallenberg.InfinitelyDivisible.Definitions
import Kallenberg.Measure.Localized
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.Topology.Bornology.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Real.ENatENNReal

/-! # Auxiliary results: Simultaneous atomicity on a localized space

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.PoissonUnions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets.PoissonAtoms

/-- Simultaneous atomicity of a Poisson process on a standard Borel space: almost surely, a
measurable set has positive measure iff it contains a point of positive measure, and the active
points in any set of finite intensity are finite. -/
theorem atoms {Ω : Type*} {X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] {P : Measure Ω} {η : Ω → Measure X} {ν : Measure X}
    (hη : IsPoissonProcess η ν P) (E : ℕ → Set X) (hm : ∀ n, MeasurableSet (E n))
    (hf : ∀ n, ν (E n) < ∞) :
    ∀ᵐ ω ∂P,
      (∀ B : Set X, MeasurableSet B → (0 < η ω B ↔ ∃ x ∈ B, 0 < η ω {x})) ∧
        ∀ n, {x ∈ E n | 0 < η ω {x}}.Finite := by
  classical
  have hν_sigmaFinite : SigmaFinite ν := hη.sigmaFinite
  have hP_prob : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hη
  let boundedSets : Set (Set X) := {B : Set X | ∃ n, B ⊆ spanningSets ν n}
  let hX_bornology : Bornology X := Bornology.ofBounded boundedSets
    ⟨0, Set.empty_subset _⟩
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      obtain ⟨n, hn⟩ := hs₁
      exact ⟨n, hs₂.trans hn⟩)
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      obtain ⟨n₁, hn₁⟩ := hs₁
      obtain ⟨n₂, hn₂⟩ := hs₂
      exact ⟨max n₁ n₂, Set.union_subset
        (hn₁.trans (monotone_spanningSets ν (Nat.le_max_left n₁ n₂)))
        (hn₂.trans (monotone_spanningSets ν (Nat.le_max_right n₁ n₂)))⟩)
    (fun x ↦ by
      have hx : x ∈ ⋃ n, spanningSets ν n := by
        rw [iUnion_spanningSets ν]
        exact Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨n, Set.singleton_subset_iff.mpr hn⟩)
  have hbounded_iff : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ n, s ⊆ spanningSets ν n :=
    fun s ↦ Bornology.isBounded_ofBounded_iff boundedSets
  have hX_localized : LocalizedSpace X :=
    ⟨spanningSets ν, monotone_spanningSets ν, measurableSet_spanningSets ν,
      fun n ↦ (hbounded_iff (spanningSets ν n)).2 ⟨n, subset_rfl⟩,
      fun B hB ↦ (hbounded_iff B).1 hB⟩
  have hν_boundedlyFinite : ν.IsBoundedlyFinite := by
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hbounded_iff B).1 hB
    exact (measure_mono hn).trans_lt (measure_spanningSets_lt_top ν n)
  have hpt : IsPointProcess η P := Kallenberg.isPointProcess_of_isPoissonProcess hη
  have hae_fin : ∀ᵐ ω ∂P, ∀ n, η ω (E n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact Kallenberg.Internal.PointProcesses.ae_apply_lt_top_of_isPoissonProcess hη (hm n) (hf n).ne
  filter_upwards [hpt.ae_isBoundedlyFinite, hpt.ae_isPointMeasure, hae_fin] with ω hbf hpm hfin
  obtain ⟨ι, hι_countable, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpm
  let hι : Countable ι := hι_countable
  have hsum_apply : ∀ B : Set X, MeasurableSet B →
      η ω B = (({i : ι | s i ∈ B} : Set ι).encard : ℝ≥0∞) := by
    intro B hB
    rw [← hs]
    exact Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s hB
  constructor
  · intro B hB
    constructor
    · intro hBpos
      rw [hsum_apply B hB] at hBpos
      have hne : ({i : ι | s i ∈ B} : Set ι).encard ≠ 0 := by
        simpa using hBpos.ne'
      obtain ⟨i, hi⟩ := Set.encard_ne_zero.mp hne
      refine ⟨s i, hi, ?_⟩
      rw [hsum_apply {s i} (measurableSet_singleton (s i))]
      have hposE : (0 : ℕ∞) < ({j : ι | s j ∈ ({s i} : Set X)} : Set ι).encard := by
        refine Set.encard_pos.2 ⟨i, ?_⟩
        rw [Set.mem_ofPred_eq]
        exact Set.mem_singleton (s i)
      simpa using (ENat.toENNReal_lt (m := (0 : ℕ∞))
        (n := ({j : ι | s j ∈ ({s i} : Set X)} : Set ι).encard)).2 hposE
    · rintro ⟨x, hxB, hxpos⟩
      exact lt_of_lt_of_le hxpos (measure_mono (Set.singleton_subset_iff.mpr hxB))
  · intro n
    have hI_fin : ({i : ι | s i ∈ E n} : Set ι).Finite := by
      rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← hsum_apply (E n) (hm n)]
      exact hfin n
    refine (Set.Finite.image s hI_fin).subset ?_
    rintro x ⟨hxE, hxpos⟩
    rw [hsum_apply {x} (measurableSet_singleton x)] at hxpos
    have hne : ({i : ι | s i ∈ ({x} : Set X)} : Set ι).encard ≠ 0 := by
      simpa using hxpos.ne'
    obtain ⟨i, hi⟩ := Set.encard_ne_zero.mp hne
    have hsix : s i = x := by simpa using hi
    exact ⟨i, by simpa [hsix] using hxE, hsix⟩

end Kallenberg.Internal.RandomSets.PoissonAtoms
