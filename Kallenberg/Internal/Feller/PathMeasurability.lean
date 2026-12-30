/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.FellerPathChecks
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Markov.Shift

/-! # Auxiliary results: measurability on the canonical space

Lemmas for the proofs of the statements of `Kallenberg.Feller.Paths`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section PathMeasurability

variable {S : Type*} [TopologicalSpace S]

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The coordinate evaluation at a fixed time is measurable for the Feller filtration at that time.
-/
private lemma measurable_fellerFiltration_eval (t : ℝ≥0) :
    Measurable[fellerFiltration S t] fun x : FellerPath S ↦ x.1 t := by
  have hX : ∀ t : ℝ≥0, Measurable fun x : FellerPath S ↦ x.1 t :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun x : FellerPath S ↦ x.1 t) inferInstance ≤
    ((Filtration.induced (fun (t : ℝ≥0) (x : FellerPath S) ↦ x.1 t) hX).rightCont) t
  have h1 : MeasurableSpace.comap (fun x : FellerPath S ↦ x.1 t) inferInstance ≤
      (Filtration.induced (fun (t : ℝ≥0) (x : FellerPath S) ↦ x.1 t) hX) t :=
    le_iSup₂_of_le t le_rfl le_rfl
  exact le_trans h1 ((Filtration.le_rightCont _) t)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The supremum of the Feller filtration is the full measurable space of the canonical path space.
-/
private lemma iSup_fellerFiltration_eq :
    ⨆ t, fellerFiltration S t = (inferInstance : MeasurableSpace (FellerPath S)) := by
  apply le_antisymm
  · exact iSup_le fun t ↦ (fellerFiltration S).le t
  · change MeasurableSpace.comap (Subtype.val : FellerPath S → ℝ≥0 → OnePoint S)
      MeasurableSpace.pi ≤ ⨆ t, fellerFiltration S t
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def]
    exact iSup_le fun t ↦ ((measurable_fellerFiltration_eval (S := S) t).comap_le).trans
      (le_iSup (fun s ↦ fellerFiltration S s) t)

/-- Joint measurability of the evaluation on the canonical path space. -/
private lemma measurable_eval_fellerPath :
    Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.1 p.1 := by
  have : PolishSpace (OnePoint S) := polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  refine Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun (t : ℝ≥0) (p : ℝ≥0 × FellerPath S) ↦ p.2.1 t) ?_ ?_
    (ρ := fun p : ℝ≥0 × FellerPath S ↦ p.1) measurable_fst
  · intro t
    exact ((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_snd
  · intro p
    exact p.2.2.isCadlag.isRightContinuous

/-- Joint measurability of the shift on the canonical path space. -/
private lemma measurable_fellerShift :
    Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.shift p.1 := by
  have hval : Measurable fun p : ℝ≥0 × FellerPath S ↦ (p.2.shift p.1).1 := by
    refine Measurable.of_eval fun t ↦ ?_
    have hcomp : Measurable fun p : ℝ≥0 × FellerPath S ↦ (t + p.1, p.2) :=
      (measurable_const.add measurable_fst).prodMk measurable_snd
    have h : Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.1 (t + p.1) := by
      simpa only [Function.comp_def] using measurable_eval_fellerPath.comp hcomp
    simpa only [FellerPath.shift, shiftPath] using h
  exact hval.subtype_mk (h := fun p : ℝ≥0 × FellerPath S ↦ (p.2.shift p.1).2)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The canonical process is adapted to the Feller filtration. -/
theorem adapted_eval : Adapted (fellerFiltration S) fun t (x : FellerPath S) ↦ x.1 t :=
  fun t ↦ measurable_fellerFiltration_eval t

/-- For a measurable finite random time on the canonical space, the evaluated path is measurable. -/
theorem measurable_fellerPath_eval_comp {σ : FellerPath S → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun x : FellerPath S ↦ x.1 (σ x) :=
  measurable_eval_fellerPath.comp (hσ.prodMk measurable_id)

/-- For a measurable finite random time on the canonical space, the shifted path is measurable. -/
theorem measurable_fellerPath_shift_comp {σ : FellerPath S → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun x : FellerPath S ↦ x.shift (σ x) :=
  measurable_fellerShift.comp (hσ.prodMk measurable_id)

-- The unused instance is kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], before Theorem 17.17: the events of `𝓕_∞ = ⨆ t, 𝓕 t` are all events of the
canonical space, and `ζ` is an optional time. -/
theorem iSup_fellerFiltration_and_isStoppingTime_terminalTime :
    ⨆ t, fellerFiltration S t = (inferInstance : MeasurableSpace (FellerPath S)) ∧
      IsStoppingTime (fellerFiltration S) fun x ↦ terminalTime x.1 := by
  refine ⟨iSup_fellerFiltration_eq, fun t ↦ ?_⟩
  have hset : {x : FellerPath S | terminalTime x.1 ≤ (t : WithTop ℝ≥0)} =
      {x : FellerPath S | x.1 t = OnePoint.infty} := by
    ext x
    exact (eq_infty_iff_terminalTime_le x t).1.symm
  rw [hset]
  exact (measurable_fellerFiltration_eval t) (measurableSet_singleton OnePoint.infty)

/-- The evaluation `X_s` and the shift `θ_s` are measurable in the pair of the time and the path. -/
theorem measurable_eval_and_fellerShift :
    (Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.1 p.1) ∧
      Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.shift p.1 := by
  exact ⟨measurable_eval_fellerPath, measurable_fellerShift⟩

end PathMeasurability

end Kallenberg.Internal.Feller
