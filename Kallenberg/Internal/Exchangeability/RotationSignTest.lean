/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.RotationMatrixAction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.HasLaw

/-! # A test by the change of sign for rotatable families

The members of a rotatable family have symmetric laws. For a Gaussian vector `Y`, the vector `σ Y`
with `σ = 1 {Y^k > 0}`, a random multiple of the identity matrix, has no symmetric law. This gives
matrix mixtures that are not rotatable, when the matrix depends on the Gaussian family. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The members of a rotatable family have symmetric laws. -/
theorem identDistrib_neg_of_isRotatable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] {X : ι → Ω → E}
    (hX : IsRotatable X P) (i : ι) : IdentDistrib (fun ω ↦ -X i ω) (X i) P P := by
  have hU : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  obtain ⟨k, hk⟩ : ∃ k : Fin 1 ↪ ι, k 0 = i := ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
  simpa [Function.comp_def, hk] using (hX 1 k ⟨-1, hU⟩).comp (measurable_pi_apply 0)

/-- A nondegenerate centered Gaussian law on the line charges the positive half-line. -/
theorem gaussianReal_setOf_pos_ne_zero {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v {x : ℝ | 0 < x} ≠ 0 := by
  intro h
  have h1 : volume (Set.Ioi (0 : ℝ)) = 0 := gaussianReal_absolutelyContinuous' 0 hv h
  simp at h1

/-- The random matrix `1 {Z > 0}` is measurable. -/
theorem measurable_ite_pos_one_zero {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable fun ω ↦ if 0 < Z ω then (1 : Matrix (Fin d) (Fin d) ℝ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_const hZ) measurable_const measurable_const

/-- If the coordinate `Y^k` of a random vector `Y` is a nondegenerate centered Gaussian variable,
then the law of `1 {Y^k > 0} Y` is not symmetric. -/
theorem not_identDistrib_neg_toEuclideanLin_ite {Y : Ω → EuclideanSpace ℝ (Fin d)} {k : Fin d} {v : ℝ≥0} (hv : v ≠ 0)
    (hY : HasLaw (fun ω ↦ Y ω k) (gaussianReal 0 v) P) :
    ¬ IdentDistrib (fun ω ↦ -Matrix.toEuclideanLin (if 0 < Y ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (Y ω))
      (fun ω ↦ Matrix.toEuclideanLin (if 0 < Y ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (Y ω)) P P := by
  intro h
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < x k} := measurableSet_lt measurable_const (by fun_prop)
  have hval (ω : Ω) : Matrix.toEuclideanLin (if 0 < Y ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (Y ω) k =
      if 0 < Y ω k then Y ω k else 0 := by
    split_ifs <;> simp
  have h1 := h.measure_mem_eq hs
  have e1 : (fun ω ↦ -Matrix.toEuclideanLin (if 0 < Y ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (Y ω)) ⁻¹' {x | 0 < x k} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PiLp.neg_apply, hval] at hω
    split_ifs at hω <;> linarith
  have e2 : (fun ω ↦ Matrix.toEuclideanLin (if 0 < Y ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (Y ω)) ⁻¹' {x | 0 < x k} =
      (fun ω ↦ Y ω k) ⁻¹' {x | 0 < x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hval]
    split_ifs with hω <;> simp [hω]
  rw [e1, e2, measure_empty] at h1
  have hs' : MeasurableSet {x : ℝ | 0 < x} := measurableSet_Ioi
  refine gaussianReal_setOf_pos_ne_zero hv ?_
  rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hs']
  exact h1.symm

/-- Let `B` be a process in `ℝᵈ` that starts at `0`, such that the coordinate `B_r^k` is a
nondegenerate centered Gaussian variable. Then the increments of the process `1 {B_r^k > 0} B` are
not rotatable. -/
theorem not_hasRotatableIncrements_toEuclideanLin_ite {T : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T]
    {B : T → Ω → EuclideanSpace ℝ (Fin d)} (hB0 : ∀ ω, B 0 ω = 0) {r : T} (hr : 0 ≤ r) {k : Fin d} {v : ℝ≥0} (hv : v ≠ 0)
    (hB : HasLaw (fun ω ↦ B r ω k) (gaussianReal 0 v) P) :
    ¬ HasRotatableIncrements (fun t ω ↦ Matrix.toEuclideanLin (if 0 < B r ω k then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) (B t ω)) P := by
  intro h
  have h1 := identDistrib_neg_of_isRotatable
    (h 1 (fun _ ↦ 0) (fun _ ↦ r) (dist 0 r) ⟨fun _ ↦ hr, fun _ ↦ rfl, Subsingleton.pairwise⟩) 0
  simp only [hB0, map_zero, sub_zero] at h1
  exact not_identDistrib_neg_toEuclideanLin_ite hv hB h1

end Kallenberg.Internal.Exchangeability
