/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! # Auxiliary results

The tail σ-field, and the trivial exactly invariant σ-field on the space of all paths.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- Check of `MeasurableSpace.jointTail`: the invariant σ-field is contained in the tail σ-field,
`𝓘 ⊆ 𝓣`. -/
theorem jointInvariants_le_jointTail {A : Type*} (θ : A → S → S) :
    MeasurableSpace.jointInvariants θ ≤ MeasurableSpace.jointTail θ := by
  refine le_iInf fun t => ?_
  intro I hI
  obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
  rw [MeasurableSpace.measurableSet_comap]
  exact ⟨I, hImeas, hIinv t⟩

/-- Check of `MeasurableSpace.jointTail`: on sequences, a set is in the tail σ-field iff, for every
`n`, it is determined in a measurable way by the terms of index at least `n`. -/
theorem jointTail_shiftPath_nat :
    MeasurableSpace.jointTail (fun n : ℕ ↦ shiftPath (S := S) n) =
      ⨅ n : ℕ, ⨆ k ≥ n, MeasurableSpace.comap (fun x : ℕ → S ↦ x k) inferInstance := by
  simp only [MeasurableSpace.jointTail]
  refine iInf_congr fun n ↦ ?_
  change (MeasurableSpace.pi : MeasurableSpace (ℕ → S)).comap (shiftPath (S := S) n) =
    ⨆ k, ⨆ (_ : k ≥ n), MeasurableSpace.comap (fun x : ℕ → S ↦ x k) inferInstance
  rw [MeasurableSpace.pi]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def,
    shiftPath]
  apply le_antisymm
  · refine iSup_le fun u ↦ ?_
    refine le_iSup_of_le (u + n) ?_
    refine le_iSup_of_le ?_ le_rfl
    simp [add_comm]
  · refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    obtain ⟨u, rfl⟩ := exists_add_of_le hs
    rw [add_comm]
    exact le_iSup_of_le u le_rfl

/-- A measurable set of paths is determined by countably many coordinates: if two paths agree on
some countable set of times `D`, then one belongs to the set iff the other does. -/
theorem exists_countable_coordinates_of_measurableSet {T : Type*} {A : Set (T → S)}
    (hA : MeasurableSet A) :
    ∃ D : Set T, D.Countable ∧ ∀ x y : T → S, (∀ t ∈ D, x t = y t) → (x ∈ A ↔ y ∈ A) := by
  let C : Set (Set (T → S)) :=
    {B | ∃ (t : T) (U : Set S), MeasurableSet U ∧ (fun x : T → S ↦ x t) ⁻¹' U = B}
  have hA' : MeasurableSet[MeasurableSpace.generateFrom C] A := by
    rw [← MeasurableSpace.pi_eq_generateFrom_projections]
    exact hA
  clear hA
  change MeasurableSpace.GenerateMeasurable C A at hA'
  induction hA' with
  | basic B hB =>
      rcases hB with ⟨t, U, _, rfl⟩
      refine ⟨{t}, countable_singleton t, ?_⟩
      intro x y hxy
      simp only [Set.mem_preimage]
      rw [hxy t (mem_singleton t)]
  | empty =>
      refine ⟨∅, countable_empty, ?_⟩
      intro x y _
      simp
  | compl B _ ih =>
      obtain ⟨D, hD, hdet⟩ := ih
      refine ⟨D, hD, fun x y hxy => ?_⟩
      exact not_congr (hdet x y hxy)
  | iUnion f _ ih =>
      choose D hD using ih
      refine ⟨⋃ n, D n, countable_iUnion fun n => (hD n).1, fun x y hxy => ?_⟩
      have hxy' : ∀ n, ∀ t ∈ D n, x t = y t := fun n t ht => hxy t (mem_iUnion.2 ⟨n, ht⟩)
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hxn⟩
        exact ⟨n, ((hD n).2 x y (hxy' n)).1 hxn⟩
      · rintro ⟨n, hyn⟩
        exact ⟨n, ((hD n).2 x y (hxy' n)).2 hyn⟩

/-- If for every countable set `D` of times there is a shift `h` with `d + h ∉ D` for all `d ∈ D`,
then the exactly invariant σ-field on all paths is trivial. -/
theorem jointInvariants_shiftPath_eq_bot_of_forall_countable {T : Type*} [Add T]
    (hT : ∀ D : Set T, D.Countable → ∃ h : T, ∀ d ∈ D, d + h ∉ D) :
    MeasurableSpace.jointInvariants (fun t : T ↦ shiftPath (S := S) t) = ⊥ := by
  apply le_antisymm
  · intro I hI
    rw [MeasurableSpace.measurableSet_bot_iff]
    obtain ⟨hImeas, hInv⟩ := measurableSet_jointInvariants_iff.mp hI
    obtain ⟨D, hDc, hDdet⟩ := exists_countable_coordinates_of_measurableSet hImeas
    obtain ⟨h, hh⟩ := hT D hDc
    have htriv : ∀ x y : T → S, x ∈ I ↔ y ∈ I := by
      classical
      intro x y
      let z : T → S := fun t => if t ∈ D then x t else y t
      have hxz : x ∈ I ↔ z ∈ I := by
        apply hDdet x z
        intro t ht
        change x t = (if t ∈ D then x t else y t)
        rw [ite_eq_left ht]
      have hzy : z ∈ I ↔ y ∈ I := by
        have hzy' : shiftPath h z ∈ I ↔ shiftPath h y ∈ I := by
          apply hDdet (shiftPath h z) (shiftPath h y)
          intro d hd
          have hmem : d + h ∉ D := hh d hd
          change (if d + h ∈ D then x (d + h) else y (d + h)) = y (d + h)
          rw [ite_eq_right hmem]
        have hzmem : z ∈ I ↔ shiftPath h z ∈ I := by
          simpa only [Set.mem_preimage] using (Set.ext_iff.mp (hInv h) z).symm
        have hymem : y ∈ I ↔ shiftPath h y ∈ I := by
          simpa only [Set.mem_preimage] using (Set.ext_iff.mp (hInv h) y).symm
        exact hzmem.trans (hzy'.trans hymem.symm)
      exact hxz.trans hzy
    by_cases hne : I.Nonempty
    · right
      ext y
      simp only [Set.mem_univ, iff_true]
      exact (htriv hne.some y).mp hne.some_mem
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hne ⟨x, hx⟩
  · exact bot_le

/-- For every countable set `D` of nonnegative reals there is a nonnegative shift `h` such that
`d + h ∉ D` for all `d ∈ D`. -/
private lemma exists_add_notMem_of_countable_nnreal (D : Set ℝ≥0) (hD : D.Countable) :
    ∃ h : ℝ≥0, ∀ d ∈ D, d + h ∉ D := by
  let Bad : Set ℝ≥0 := {x | ∃ d ∈ D, d + x ∈ D}
  have hBad : Bad.Countable := by
    have himg : Bad ⊆ (fun p : ℝ≥0 × ℝ≥0 => p.2 - p.1) '' (D ×ˢ D) := by
      rintro x ⟨d, hd, hdx⟩
      refine ⟨(d, d + x), ⟨hd, hdx⟩, ?_⟩
      simp
    exact (hD.prod hD).image _ |>.mono himg
  have hnot : ¬ (Set.univ : Set ℝ≥0).Countable := by
    intro hc
    let f : ℝ → ℝ≥0 := fun x => ⟨Real.exp x, (Real.exp_pos x).le⟩
    have hf : Function.Injective f := by
      intro x y hxy
      exact Real.exp_injective (congrArg Subtype.val hxy)
    have hsub : f '' (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ≥0) := by
      rintro _ ⟨x, -, rfl⟩
      exact mem_univ _
    have hR : (Set.univ : Set ℝ).Countable :=
      Set.countable_of_injective_of_countable_image (fun x _ y _ hxy => hf hxy) (hc.mono hsub)
    exact (Set.not_countable_univ (α := ℝ)) hR
  have hsub : ¬ (Set.univ : Set ℝ≥0) ⊆ Bad := fun hsub => hnot (hBad.mono hsub)
  obtain ⟨h, -, hh⟩ := Set.not_subset.1 hsub
  refine ⟨h, fun d hd hmem => hh ?_⟩
  exact ⟨d, hd, hmem⟩

/-- The exactly invariant σ-field is trivial on the space of all paths with times in `[0, ∞)`. -/
theorem jointInvariants_shiftPath_nnreal_eq_bot :
    MeasurableSpace.jointInvariants (fun t : ℝ≥0 ↦ shiftPath (S := S) t) = ⊥ :=
  jointInvariants_shiftPath_eq_bot_of_forall_countable fun _ hD =>
    exists_add_notMem_of_countable_nnreal _ hD

/-- For every countable set `D` of points of `ℝ^d`, `d ≥ 1`, there is a shift `h` such that
`x + h ∉ D` for all `x ∈ D`. -/
private lemma exists_add_notMem_of_countable_euclideanSpace {d : ℕ} (hd : 0 < d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : D.Countable) :
    ∃ h : EuclideanSpace ℝ (Fin d), ∀ x ∈ D, x + h ∉ D := by
  let i₀ : Fin d := ⟨0, hd⟩
  let Bad : Set ℝ :=
    {s | ∃ x : EuclideanSpace ℝ (Fin d), x ∈ D ∧ x + EuclideanSpace.single i₀ s ∈ D}
  have hBad : Bad.Countable := by
    have himg : Bad ⊆
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.2 i₀ - p.1 i₀) ''
          (D ×ˢ D) := by
      rintro s ⟨x, hx, hxs⟩
      refine ⟨(x, x + EuclideanSpace.single i₀ s), ⟨hx, ?_⟩, ?_⟩
      · exact hxs
      · simp [i₀]
    exact (hD.prod hD).image _ |>.mono himg
  have hnot : ¬ (Set.univ : Set ℝ).Countable := Set.not_countable_univ
  have hsub : ¬ (Set.univ : Set ℝ) ⊆ Bad := fun hsub => hnot (hBad.mono hsub)
  obtain ⟨s, -, hs⟩ := Set.not_subset.1 hsub
  refine ⟨EuclideanSpace.single i₀ s, fun x hx hmem => hs ⟨x, hx, hmem⟩⟩

/-- The exactly invariant σ-field is trivial on the space of all paths with times in `ℝ^d`, for
`d ≥ 1`. -/
theorem jointInvariants_shiftPath_euclideanSpace_eq_bot {d : ℕ} (hd : 0 < d) :
    MeasurableSpace.jointInvariants (fun t : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := S) t) = ⊥ :=
  jointInvariants_shiftPath_eq_bot_of_forall_countable fun _ hD =>
    exists_add_notMem_of_countable_euclideanSpace hd _ hD

end Kallenberg.Internal.ErgodicTheory
