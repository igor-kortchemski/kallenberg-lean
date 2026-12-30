/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.GreenCapacity
public import Kallenberg.Internal.RandomSets.RegularWindows

import Kallenberg.Internal.RandomSets.ClassRefinement
import Kallenberg.Internal.RandomSets.CountableTests
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic

/-! # Auxiliary results: Alternation and outer continuity on the subtype

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets.CapacityLimits

open RegularWindows

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The capacity in `D` of a subset `A` of `D`, as the real value of the Green capacity of its
ambient image. -/
noncomputable def cost (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (A : Set D) : ℝ :=
  (greenCapacity Q D (Subtype.val '' A)).toReal

private lemma unionDifference_cost_eq (l : List (Set D)) (U : Set D) :
    unionDifference (cost Q D) l U =
      unionDifference (fun K : Set (EuclideanSpace ℝ (Fin d)) ↦ (greenCapacity Q D K).toReal)
        (l.map (fun V : Set D ↦ (Subtype.val '' V : Set (EuclideanSpace ℝ (Fin d))))) (Subtype.val '' U) := by
  induction l generalizing U with
  | nil => rfl
  | cons V l ih =>
      simp only [List.map_cons, unionDifference]
      rw [ih (U ∪ V), ih U, Set.image_union]

private lemma greenCapacity_empty :
    greenCapacity Q D (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  unfold greenCapacity equilibriumMeasure
  split_ifs with h
  · have hfront := h.choose_spec.measure_compl_frontier
    simpa [frontier_empty] using hfront
  · rfl

private lemma cost_empty : cost Q D (∅ : Set D) = 0 := by
  simp only [cost, Set.image_empty, greenCapacity_empty, ENNReal.toReal_zero]

private lemma isAlternatingOn_cost (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    IsAlternatingOn (cost Q D) (tests Q D) := by
  intro l hl hmem U hU
  have hmap_ne : (l.map (fun V : Set D ↦ (Subtype.val '' V : Set (EuclideanSpace ℝ (Fin d))))) ≠ [] := by
    simpa [List.map_eq_nil_iff] using hl
  have hmap_mem : ∀ W ∈ l.map (fun V : Set D ↦ (Subtype.val '' V : Set (EuclideanSpace ℝ (Fin d)))),
      W ∈ regularCompacts Q D := by
    intro W hW
    rcases List.mem_map.mp hW with ⟨V, hVl, rfl⟩
    exact hmem V hVl
  have hUmem : Subtype.val '' U ∈ regularCompacts Q D := hU
  have halt := isAlternatingOn_greenCapacity hQ hD hG
    (l.map (fun V : Set D ↦ (Subtype.val '' V : Set (EuclideanSpace ℝ (Fin d))))) hmap_ne hmap_mem
    (Subtype.val '' U) hUmem
  rw [List.length_map, ← unionDifference_cost_eq] at halt
  exact halt

private lemma data_outer (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    ∀ A ∈ tests Q D, ∀ r : ℝ, cost Q D A < r →
      ∃ V ∈ tests Q D, A ⊆ interior V ∧ cost Q D V < r := by
  intro A hA r hlt
  obtain ⟨hsep, hcompact, -⟩ := RegularWindows.isSeparatingClass_tests_and_unionClosed (Q := Q) (D := D) hQ hD
  have hDcompact : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨𝒱, h𝒱sub, h𝒱count, h𝒱sep⟩ :=
    exists_countable_isSeparatingClass (S := D) hsep
  have h𝒱countable : Countable ↥𝒱 := h𝒱count.to_subtype
  have hBasis : (𝓝ˢ A).HasBasis (fun V : ↥𝒱 ↦ A ⊆ interior (V : Set D)) Subtype.val := by
    rw [Filter.hasBasis_iff]
    intro t
    constructor
    · intro ht
      rw [← subset_interior_iff_mem_nhdsSet] at ht
      obtain ⟨V, hV, hAV, hVt⟩ :=
        exists_subset_interior_and_closure_subset_of_isSeparatingClass (S := D) h𝒱sep
          (hcompact A hA) isOpen_interior ht
      refine ⟨⟨V, hV⟩, hAV, ?_⟩
      exact (subset_closure.trans hVt).trans interior_subset
    · rintro ⟨V, hAV, hVt⟩
      exact Filter.mem_of_superset (subset_interior_iff_mem_nhdsSet.mp hAV) hVt
  have hCountGen : Filter.IsCountablyGenerated (𝓝ˢ A) := hBasis.isCountablyGenerated
  obtain ⟨x, hx_int, hx_basis⟩ := hBasis.exists_antitone_subbasis
  let V : ℕ → Set D := fun n ↦ (x n).val
  have hVmem : ∀ n, V n ∈ tests Q D := fun n ↦ h𝒱sub (x n).2
  have hVint : ∀ n, A ⊆ interior (V n) := hx_int
  have hVanti : Antitone V := hx_basis.antitone
  have hVinter : ⋂ n, V n = A := by
    apply Set.Subset.antisymm
    · intro y hy
      by_contra hyA
      have hcompl : ({y}ᶜ : Set D) ∈ 𝓝ˢ A := by
        have hAcompl : A ⊆ interior ({y}ᶜ : Set D) := by
          rw [isOpen_compl_singleton.interior_eq]
          intro a ha rfl
          exact hyA ha
        exact subset_interior_iff_mem_nhdsSet.mp hAcompl
      obtain ⟨n, hn⟩ := hx_basis.mem_iff.mp hcompl
      exact (hn (Set.mem_iInter.mp hy n)) rfl
    · intro a ha
      exact Set.mem_iInter.mpr fun n ↦ interior_subset (hVint n ha)
  have hKmem : ∀ n, Subtype.val '' V n ∈ regularCompacts Q D := fun n ↦ hVmem n
  have hKanti : Antitone fun n ↦ Subtype.val '' V n := fun m n hmn ↦ Set.image_mono (hVanti hmn)
  have hInterImage : (Subtype.val '' A) = ⋂ n, Subtype.val '' V n := by
    rw [← hVinter]
    exact Subtype.val_injective.injOn.image_iInter_eq (s := V)
  have hKlim : (⋂ n, Subtype.val '' V n) ∈ regularCompacts Q D := by
    rw [← hInterImage]
    exact hA
  have htend := tendsto_equilibriumMeasure_of_antitone (Q := Q) (D := D) hQ hD hG hKmem hKanti hKlim
  let m : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ ⟨equilibriumMeasure Q D (Subtype.val '' V n), inferInstance⟩
  let mlim : FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨equilibriumMeasure Q D (⋂ n, Subtype.val '' V n), inferInstance⟩
  have hmass : Tendsto (fun n ↦ (m n).mass) atTop (𝓝 mlim.mass) := htend.mass
  have hreal : Tendsto (fun n ↦ ((m n).mass : ℝ)) atTop (𝓝 (mlim.mass : ℝ)) :=
    NNReal.tendsto_coe.mpr hmass
  have hcostn : ∀ n, ((m n).mass : ℝ) = cost Q D (V n) := fun n ↦ rfl
  have hcostlim : (mlim.mass : ℝ) = cost Q D A := by
    dsimp only [mlim, FiniteMeasure.mass, FiniteMeasure.mk_apply]
    rw [← hInterImage]
    simp only [cost, greenCapacity, ENNReal.coe_toNNReal_eq_toReal]
  simp_rw [hcostn] at hreal
  rw [hcostlim] at hreal
  have hEv : ∀ᶠ n in atTop, cost Q D (V n) < r := (tendsto_order.mp hreal).2 r hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  exact ⟨V N, hVmem N, hVint N, hN N le_rfl⟩

/-- For a Brownian family `Q` and an open Greenian set `D`, the capacity `cost Q D` is
alternating on `tests Q D` ([kallenberg2021], Corollary 34.16 (i)), vanishes at `∅`, and is outer
regular on `tests Q D` (a consequence of [kallenberg2021], Corollary 34.16 (ii)). -/
theorem isAlternatingOn_cost_and_outerRegular (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    IsAlternatingOn (cost Q D) (tests Q D) ∧ cost Q D ∅ = 0 ∧
      ∀ A ∈ tests Q D, ∀ r : ℝ, cost Q D A < r →
        ∃ V ∈ tests Q D, A ⊆ interior V ∧ cost Q D V < r :=
  ⟨isAlternatingOn_cost hQ hD hG, cost_empty, data_outer hQ hD hG⟩

end Kallenberg.Internal.RandomSets.CapacityLimits
