/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Auxiliary results: From short transitions to continuous path laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory.CylinderSteps

/-! ### Propagation of restricted marginal equalities across time intervals -/

/-- Restricted marginal equality propagates from a time `s` to a later time `t` whenever
`(t : ℝ) - s ≤ n * ε`. -/
private theorem map_eval_eq_of_sub_le_mul {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    (step : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - ↑s ≤ ε →
      ∀ D : Set C(ℝ≥0, Fin d → ℝ), MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t))
    (t : ℝ≥0) (n : ℕ) :
    ∀ (s : ℝ≥0) (D : Set C(ℝ≥0, Fin d → ℝ)), s ≤ t → (t : ℝ) - ↑s ≤ (n : ℝ) * ε →
      MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t) := by
  induction n with
  | zero =>
      intro s D hst hle hD heq
      have hts : t = s := by
        exact_mod_cast (le_antisymm (by simpa using hle) (by exact_mod_cast hst))
      rw [hts]
      exact heq
  | succ n ih =>
      intro s D hst hle hD heq
      by_cases hgap : (t : ℝ) - ↑s ≤ ε
      · exact step s t hst hgap D hD heq
      · have hε_lt : ε < (t : ℝ) - ↑s := lt_of_not_ge hgap
        let s' : ℝ≥0 := s + ε.toNNReal
        have hε_nonneg : 0 ≤ ε := le_of_lt hε
        have hs'_coe : (s' : ℝ) = (s : ℝ) + ε := by
          simp [s', Real.coe_toNNReal ε hε_nonneg]
        have hss' : s ≤ s' := le_add_right le_rfl
        have hst' : s' ≤ t := by
          have h1 : (s' : ℝ) ≤ (t : ℝ) := by
            rw [hs'_coe]
            linarith
          exact_mod_cast h1
        have hgap' : (s' : ℝ) - ↑s ≤ ε := by
          rw [hs'_coe]
          linarith
        have heq' : (Q.restrict D).map (fun x ↦ x s') = (R.restrict D).map (fun x ↦ x s') :=
          step s s' hss' hgap' D hD heq
        have hD' : MeasurableSet[evalFiltration (Fin d → ℝ) s'] D :=
          ((evalFiltration (Fin d → ℝ)).mono hss') D hD
        have hle' : (t : ℝ) - ↑s' ≤ (n : ℝ) * ε := by
          rw [hs'_coe]
          have hle'' : (t : ℝ) - ↑s ≤ ((n : ℝ) + 1) * ε := by
            simpa [Nat.cast_add, Nat.cast_one] using hle
          linarith
        exact ih s' D hst' hle' hD' heq'

/-- Restricted marginal equality propagates from any time `s` to any later time `t`. -/
private theorem map_eval_eq_of_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    (step : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - ↑s ≤ ε →
      ∀ D : Set C(ℝ≥0, Fin d → ℝ), MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t))
    {s t : ℝ≥0} (hst : s ≤ t) {D : Set C(ℝ≥0, Fin d → ℝ)}
    (hD : MeasurableSet[evalFiltration (Fin d → ℝ) s] D)
    (heq : (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s)) :
    (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((t : ℝ) - ↑s) / ε)
  have hn' : (t : ℝ) - ↑s < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hn
  exact map_eval_eq_of_sub_le_mul hε step t n s D hst hn'.le hD heq

/-- If the pushforwards of two restricted measures along a measurable map coincide, then the
restricting sets have the same measure. -/
private lemma measure_restrict_eq_of_map_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {Q R : Measure Ω} {D : Set Ω} {f : Ω → β} (hf : Measurable f)
    (h : (Q.restrict D).map f = (R.restrict D).map f) : Q D = R D := by
  have h1 := congrArg (fun μ : Measure β ↦ μ Set.univ) h
  simpa [Measure.map_apply hf MeasurableSet.univ, Measure.restrict_apply_univ] using h1

/-! ### Finite cylinder events -/

/-- The cylinder event determined by a finite set of times and measurable sections. -/
private def pathCylinder {d : ℕ} (B : ℝ≥0 → Set (Fin d → ℝ)) (S : Finset ℝ≥0) :
    Set C(ℝ≥0, Fin d → ℝ) :=
  {x | ∀ i ∈ S, x i ∈ B i}

/-- For a finite cylinder event, the restricted marginals at any upper bound of the times agree. -/
private theorem pathCylinder_marginals {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    (h₀ : Q.map (fun x ↦ x 0) = R.map (fun x ↦ x 0))
    (step : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - ↑s ≤ ε →
      ∀ D : Set C(ℝ≥0, Fin d → ℝ), MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t))
    (B : ℝ≥0 → Set (Fin d → ℝ)) (hB : ∀ i, MeasurableSet (B i)) (S : Finset ℝ≥0) :
    ∀ t : ℝ≥0, (∀ i ∈ S, i ≤ t) →
      MeasurableSet[evalFiltration (Fin d → ℝ) t] (pathCylinder B S) ∧
      (Q.restrict (pathCylinder B S)).map (fun x ↦ x t) =
        (R.restrict (pathCylinder B S)).map (fun x ↦ x t) := by
  induction S using Finset.induction_on_max with
  | empty =>
      intro t _
      have hD : pathCylinder B ∅ = Set.univ := by
        ext x
        simp [pathCylinder]
      rw [hD]
      constructor
      · exact MeasurableSet.univ
      · have h := map_eval_eq_of_le hε step (zero_le : (0 : ℝ≥0) ≤ t) (D := Set.univ) MeasurableSet.univ
          (by simpa [Measure.restrict_univ] using h₀)
        simpa [Measure.restrict_univ] using h
  | insert a S' hlt ih =>
      intro t ht
      have ha_le_t : a ≤ t := ht a (Finset.mem_insert_self a S')
      have hS'_le_a : ∀ i ∈ S', i ≤ a := fun i hi ↦ le_of_lt (hlt i hi)
      obtain ⟨hD'_meas, hD'_marg⟩ := ih a hS'_le_a
      have hD_eq : pathCylinder B (insert a S') =
          (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x a) ⁻¹' (B a) ∩ pathCylinder B S' := by
        ext x
        simp only [pathCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Finset.mem_insert]
        constructor
        · intro h
          exact ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩
        · rintro ⟨ha, hS⟩ i (rfl | hi)
          · exact ha
          · exact hS i hi
      have hE_meas_a : MeasurableSet[evalFiltration (Fin d → ℝ) a]
          ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x a) ⁻¹' (B a)) :=
        (Kallenberg.Internal.StochasticEquations.measurable_eval_evalFiltration (d := d) a) (hB a)
      have hE_meas_full : MeasurableSet
          ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x a) ⁻¹' (B a)) :=
        (evalFiltration (Fin d → ℝ)).le a _ hE_meas_a
      have hD_meas_a : MeasurableSet[evalFiltration (Fin d → ℝ) a]
          (pathCylinder B (insert a S')) := by
        rw [hD_eq]
        exact hE_meas_a.inter hD'_meas
      have hD_meas_t : MeasurableSet[evalFiltration (Fin d → ℝ) t]
          (pathCylinder B (insert a S')) :=
        ((evalFiltration (Fin d → ℝ)).mono ha_le_t) _ hD_meas_a
      have h_a_eq : (Q.restrict (pathCylinder B (insert a S'))).map (fun x ↦ x a) =
          (R.restrict (pathCylinder B (insert a S'))).map (fun x ↦ x a) := by
        rw [hD_eq]
        have hQ : (Q.restrict ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x a) ⁻¹' (B a) ∩
              pathCylinder B S')).map (fun x ↦ x a) =
            ((Q.restrict (pathCylinder B S')).map (fun x ↦ x a)).restrict (B a) := by
          rw [← Measure.restrict_restrict hE_meas_full]
          exact (Measure.restrict_map (ContinuousMap.measurable_eval (X := ℝ≥0)
            (Y := Fin d → ℝ) a) (hB a)).symm
        have hR : (R.restrict ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x a) ⁻¹' (B a) ∩
              pathCylinder B S')).map (fun x ↦ x a) =
            ((R.restrict (pathCylinder B S')).map (fun x ↦ x a)).restrict (B a) := by
          rw [← Measure.restrict_restrict hE_meas_full]
          exact (Measure.restrict_map (ContinuousMap.measurable_eval (X := ℝ≥0)
            (Y := Fin d → ℝ) a) (hB a)).symm
        rw [hQ, hR, hD'_marg]
      have h_t_eq : (Q.restrict (pathCylinder B (insert a S'))).map (fun x ↦ x t) =
          (R.restrict (pathCylinder B (insert a S'))).map (fun x ↦ x t) :=
        map_eval_eq_of_le hε step ha_le_t hD_meas_a h_a_eq
      exact ⟨hD_meas_t, h_t_eq⟩

/-- A finite cylinder event has the same measure under two probability laws satisfying the
short-step marginal condition. -/
private lemma pathCylinder_measure_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    (h₀ : Q.map (fun x ↦ x 0) = R.map (fun x ↦ x 0))
    (step : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - ↑s ≤ ε →
      ∀ D : Set C(ℝ≥0, Fin d → ℝ), MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t))
    (B : ℝ≥0 → Set (Fin d → ℝ)) (hB : ∀ i, MeasurableSet (B i)) (S : Finset ℝ≥0) :
    Q (pathCylinder B S) = R (pathCylinder B S) := by
  let t : ℝ≥0 := S.sup (fun i ↦ i)
  have ht : ∀ i ∈ S, i ≤ t := by
    intro i hi
    dsimp [t]
    exact Finset.le_sup (f := fun i : ℝ≥0 ↦ i) hi
  obtain ⟨_, h_marg⟩ := pathCylinder_marginals hε h₀ step B hB S t ht
  exact measure_restrict_eq_of_map_eq
    (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Fin d → ℝ) t) h_marg

/-! ### Uniqueness from short-step marginal equalities -/

/-- If two probability laws on the path space have the same time-`0` marginal and, on every past
event, agreement of the restricted `s`-marginals propagates across every time gap at most `ε`,
then the two laws coincide. -/
theorem determine {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (h₀ : Q.map (fun x ↦ x 0) = R.map (fun x ↦ x 0))
    (step : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - ↑s ≤ ε →
      ∀ D : Set C(ℝ≥0, Fin d → ℝ), MeasurableSet[evalFiltration (Fin d → ℝ) s] D →
      (Q.restrict D).map (fun x ↦ x s) = (R.restrict D).map (fun x ↦ x s) →
      (Q.restrict D).map (fun x ↦ x t) = (R.restrict D).map (fun x ↦ x t)) :
    Q = R := by
  let j : C(ℝ≥0, Fin d → ℝ) → (ℝ≥0 → (Fin d → ℝ)) := fun x i ↦ x i
  let C : Set (Set (ℝ≥0 → (Fin d → ℝ))) :=
    squareCylinders (fun _ : ℝ≥0 ↦ {s : Set (Fin d → ℝ) | MeasurableSet s})
  let π : Set (Set C(ℝ≥0, Fin d → ℝ)) := {s | ∃ t ∈ C, j ⁻¹' t = s}
  have hπ_pi : IsPiSystem π :=
    IsPiSystem.comap (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (by simp)) j
  have hgen : MeasurableSpace.generateFrom π = (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) := by
    have h1 : MeasurableSpace.pi.comap j = (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    calc MeasurableSpace.generateFrom π
        = (MeasurableSpace.generateFrom C).comap j := by
            rw [show π = Set.preimage j '' C from rfl, ← MeasurableSpace.comap_generateFrom]
      _ = MeasurableSpace.pi.comap j := by rw [generateFrom_squareCylinders]
      _ = (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) := h1
  have h_cyl : ∀ s ∈ π, Q s = R s := by
    rintro s ⟨t, ht, rfl⟩
    obtain ⟨S, B, hB, rfl⟩ := ht
    have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
    have h_eq : j ⁻¹' ((S : Set ℝ≥0).pi B) = pathCylinder B S := by
      ext x
      simp only [j, Set.mem_preimage, Set.mem_pi, pathCylinder, Set.mem_ofPred_eq, Finset.mem_coe]
    rw [h_eq]
    exact pathCylinder_measure_eq hε h₀ step B hB_meas S
  refine MeasureTheory.ext_of_generate_finite π hgen.symm hπ_pi h_cyl ?_
  simp

end Kallenberg.Internal.PotentialTheory.CylinderSteps
