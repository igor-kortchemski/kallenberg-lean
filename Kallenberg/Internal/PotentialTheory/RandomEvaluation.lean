/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Measurable last exits and positions

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace RandomEvaluation

/-- For an open set `D` and a closed set `K`, the last exit time from `K` before the exit from `D`
is measurable as a function of the continuous path. -/
theorem last {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {D K : Set E} (hD : IsOpen D) (hK : IsClosed K) :
    Measurable (lastExitTime D K) := by
  refine measurable_of_Ioi fun x ↦ ?_
  by_cases hx : x = ⊤
  · subst hx
    have h : (lastExitTime D K) ⁻¹' Set.Ioi (⊤ : WithTop ℝ≥0) = ∅ := by
      ext ω
      simp
    rw [h]
    exact MeasurableSet.empty
  · obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hx
    have hdom : Measurable (domainExitTime D) := measurable_domainExitTime hD
    have hhit : Measurable (fun ω : ContinuousPath E ↦
        hittingPos (fun t (η : ContinuousPath E) ↦ η.1 t) K ω) := by
      simpa [Set.inter_univ] using
        (measurable_hittingPos_inter (E := E) (D := Set.univ) (C := K) isOpen_univ hK)
    have hshift : Measurable (fun ω : ContinuousPath E ↦ ω.shift s) :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
    have h1 : MeasurableSet {ω : ContinuousPath E | (s : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt measurable_const hdom
    have h2 : MeasurableSet {ω : ContinuousPath E | (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift s)} := by
      have heq : {ω : ContinuousPath E | (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift s)} =
          {ω : ContinuousPath E |
            hittingPos (fun t (η : ContinuousPath E) ↦ η.1 t) K (ω.shift s) <
              domainExitTime D (ω.shift s)} := by
        ext ω
        exact lastExitTime_pos_iff D K (ω.shift s)
      rw [heq]
      exact measurableSet_lt (hhit.comp hshift) (hdom.comp hshift)
    have heq : (lastExitTime D K) ⁻¹' Set.Ioi (s : WithTop ℝ≥0) =
        {ω : ContinuousPath E | (s : WithTop ℝ≥0) < domainExitTime D ω} ∩
          {ω : ContinuousPath E | (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift s)} := by
      ext ω
      rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff]
      simpa using LastVisits.add_lt_lastExitTime_iff D K ω s 0
    rw [heq]
    exact h1.inter h2

/-- For a measurable random time `σ` on the space of continuous paths, the value `ω ↦ ω(σ ω)` at
the time `0` when `σ ω = ⊤` is measurable. -/
theorem eval {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {σ : ContinuousPath E → WithTop ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω : ContinuousPath E ↦ ω.1 ((σ ω).untopD 0)) :=
  Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hσ.untopD 0)

/-- For a kernel `Q` and a measurable random time `σ`, the value kernel at a measurable set `A` is
`Q x {ω | σ ω < ⊤ ∧ ω(σ ω) ∈ A}`. -/
theorem valueKernel_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (Q : Kernel E (ContinuousPath E)) (σ : ContinuousPath E → WithTop ℝ≥0) (hσ : Measurable σ)
    (x : E) {A : Set E} (hA : MeasurableSet A) :
    valueKernel Q σ x A = Q x {ω | σ ω < ⊤ ∧ ω.1 ((σ ω).untopD 0) ∈ A} := by
  classical
  have htop : MeasurableSet {ω : ContinuousPath E | σ ω < ⊤} :=
    measurableSet_lt hσ measurable_const
  have heval : Measurable fun ω : ContinuousPath E ↦ ω.1 ((σ ω).untopD 0) :=
    RandomEvaluation.eval hσ
  have hpre : MeasurableSet ((fun ω : ContinuousPath E ↦ ω.1 ((σ ω).untopD 0)) ⁻¹' A) :=
    heval hA
  rw [valueKernel, dite_eq_left htop, Kernel.map_apply' _ heval x hA, Kernel.restrict_apply,
    Measure.restrict_apply hpre]
  congr 1
  ext ω
  simp [and_comm]

end RandomEvaluation

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- For an open set `D` and a closed set `K`, the quitting kernel `quittingKernel Q D K` gives
`Q x {0 < γ < ⊤ ∧ X_γ ∈ A}`, where `γ` is the last exit time from `K` before the exit from `D`. -/
theorem quittingKernel_apply (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    quittingKernel Q D K x A =
      Q x {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤ ∧
        ω.1 ((lastExitTime D K ω).untopD 0) ∈ A} := by
  classical
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK
  have hmeas : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} :=
    (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  have heval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((lastExitTime D K ω).untopD 0) :=
    RandomEvaluation.eval hlast
  have hpre : MeasurableSet ((fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((lastExitTime D K ω).untopD 0)) ⁻¹' A) :=
    heval hA
  rw [quittingKernel, dite_eq_left hmeas, Kernel.map_apply' _ heval x hA, Kernel.restrict_apply,
    Measure.restrict_apply hpre]
  congr 1
  ext ω
  simp [and_comm, and_assoc]

end Kallenberg.Internal.PotentialTheory
