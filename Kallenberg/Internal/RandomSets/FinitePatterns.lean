/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.PotentialTheory.AlternatingHittingProcess
-- `import all` for the private `missWeight`, `missWeight_nonneg`, `sum_missWeight`
import all Kallenberg.Internal.PotentialTheory.AlternatingHittingProcess

/-! # Auxiliary results: Finite laws for arbitrary finite tests

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`.

Finitely many sets of the class are first completed to a finite class `T` closed under unions. The
largest set `U` of `T` missed by the random closed set is drawn with the weights given by the
iterated differences; the random closed set is then a finite set, with one point in `V \ U` for each
`V` in `T` which is not contained in `U`. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open Kallenberg.Internal.PotentialTheory
open scoped Classical ENNReal

namespace Kallenberg.Internal.RandomSets.FinitePatterns

/-- Finitely many sets of a class containing `∅` and closed under unions lie in a finite subclass
with the same two properties. -/
private lemma exists_finset_unionClosed {S : Type*} {𝒰 : Set (Set S)} (he : ∅ ∈ 𝒰) (hu : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) (t : Finset (Set S))
    (ht : ∀ U ∈ t, U ∈ 𝒰) :
    ∃ T : Finset (Set S), (∀ U ∈ T, U ∈ 𝒰) ∧ ∅ ∈ T ∧ (∀ U ∈ t, U ∈ T) ∧ ∀ U ∈ T, ∀ V ∈ T, U ∪ V ∈ T := by
  have hmem : ∀ a : Finset (Set S), a ⊆ t → ⋃₀ (a : Set (Set S)) ∈ 𝒰 := by
    intro a
    induction a using Finset.induction_on with
    | empty => simpa using he
    | insert A a _ ih =>
      intro ha
      rw [Finset.coe_insert, Set.sUnion_insert]
      exact hu _ (ht A (ha (Finset.mem_insert_self A a))) _ (ih ((Finset.subset_insert A a).trans ha))
  refine ⟨t.powerset.image fun a : Finset (Set S) ↦ ⋃₀ (a : Set (Set S)), fun U hU ↦ ?_, ?_, fun U hU ↦ ?_, fun U hU V hV ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hU
    exact hmem a (Finset.mem_powerset.1 ha)
  · exact Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset t, by simp⟩
  · exact Finset.mem_image.2 ⟨{U}, Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hU), by simp⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hV
    exact Finset.mem_image.2 ⟨a ∪ b, Finset.mem_powerset.2 (Finset.union_subset (Finset.mem_powerset.1 ha) (Finset.mem_powerset.1 hb)),
      by rw [Finset.coe_union, Set.sUnion_union]⟩

/-- For a finite class `T` and a set `U`, there is a finite closed set which hits exactly the sets
of `T` not contained in `U`. -/
private lemma exists_finite_mem_hit_iff {S : Type*} [TopologicalSpace S] [T2Space S] (T : Finset (Set S)) (U : Set S) :
    ∃ F : FellCloseds S, (F : Set S).Finite ∧ ∀ W ∈ T, F ∈ FellCloseds.hit W ↔ ¬ W ⊆ U := by
  choose x hxV hxU using fun V : {V // V ∈ T.filter fun V ↦ ¬ V ⊆ U} ↦ Set.not_subset.1 (Finset.mem_filter.1 V.2).2
  have hfin : (Set.range x).Finite := Set.finite_range x
  refine ⟨Closeds.mk (Set.range x) hfin.isClosed, hfin, fun W hW ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨_, ⟨V, rfl⟩, hy⟩ hWU
    exact hxU V (hWU hy)
  · exact ⟨x ⟨W, Finset.mem_filter.2 ⟨hW, h⟩⟩, ⟨_, rfl⟩, hxV ⟨W, Finset.mem_filter.2 ⟨hW, h⟩⟩⟩

/-- Let `𝒰` be a class of sets containing `∅` and closed under unions, and let `p` be alternating on
`𝒰`, with `p ∅ = 0` and `p ≤ 1`. For finitely many sets `U` of `𝒰`, there is a probability measure
on the space of closed sets, carried by the finite sets, which gives the mass `p U` to the closed
sets that hit `U`. The sets of `𝒰` need not be measurable. -/
theorem realize {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSingletonClass (FellCloseds S)] {𝒰 : Set (Set S)} (he : ∅ ∈ 𝒰)
    (hu : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {p : Set S → ℝ} (hp : IsAlternatingOn p 𝒰) (h0 : p ∅ = 0) (h1 : ∀ U ∈ 𝒰, p U ≤ 1) (s : Finset 𝒰) :
    ∃ μ : Measure (FellCloseds S), IsProbabilityMeasure μ ∧ (∀ᵐ F : FellCloseds S ∂μ, (F : Set S).Finite) ∧
      ∀ U ∈ s, μ.real (FellCloseds.hit U.val) = p U.val := by
  obtain ⟨T, hT𝒰, hempty, hsT, hunion⟩ := exists_finset_unionClosed he hu (s.image Subtype.val) fun U hU ↦ by
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.1 hU
    exact V.2
  have hpT : IsAlternatingOn p (T : Set (Set S)) := fun l hl hlT U hU ↦ hp l hl (fun V hV ↦ hT𝒰 V (hlT V hV)) U (hT𝒰 U hU)
  set w : Set S → ℝ := missWeight T fun V ↦ 1 - p V with hw
  have hsum : ∀ W ∈ T, ∑ U ∈ T, (if W ⊆ U then w U else 0) = 1 - p W := fun W hW ↦ sum_missWeight hunion (fun V ↦ 1 - p V) hW
  have htot : ∑ U ∈ T, w U = 1 := by simpa [h0] using hsum ∅ hempty
  have hw0 : ∀ U ∈ T, 0 ≤ w U := fun U hU ↦ missWeight_nonneg hpT (fun V hV ↦ h1 V (hT𝒰 V hV)) hU
  choose F hFfin hFhit using exists_finite_mem_hit_iff T
  let μ : Measure (FellCloseds S) := ∑ U ∈ T, ENNReal.ofReal (w U) • Measure.dirac (F U)
  have hμ : ∀ E : Set (FellCloseds S), μ E = ENNReal.ofReal (∑ U ∈ T, if F U ∈ E then w U else 0) := by
    intro E
    rw [ENNReal.ofReal_sum_of_nonneg fun U hU ↦ by split_ifs <;> simp [hw0 U hU]]
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Measure.dirac_apply]
    by_cases hU : F U ∈ E <;> simp [hU]
  refine ⟨μ, ⟨?_⟩, ?_, fun W hW ↦ ?_⟩
  · rw [hμ]
    simp [htot]
  · rw [ae_iff, hμ]
    simp [hFfin]
  · have hWT : W.val ∈ T := hsT _ (Finset.mem_image_of_mem _ hW)
    have h2 : ∀ U ∈ T, (if F U ∈ FellCloseds.hit W.val then w U else 0) = w U - if W.val ⊆ U then w U else 0 := by
      intro U _
      by_cases hU : W.val ⊆ U
      · rw [ite_eq_right (fun h ↦ (hFhit U _ hWT).1 h hU), ite_eq_left hU, sub_self]
      · rw [ite_eq_left ((hFhit U _ hWT).2 hU), ite_eq_right hU, sub_zero]
    rw [measureReal_def, hμ, ENNReal.toReal_ofReal (Finset.sum_nonneg fun U hU ↦ by split_ifs <;> simp [hw0 U hU]), Finset.sum_congr rfl h2,
      Finset.sum_sub_distrib, htot, hsum _ hWT]
    ring

end Kallenberg.Internal.RandomSets.FinitePatterns
