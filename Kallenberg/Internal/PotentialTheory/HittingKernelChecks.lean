/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Auxiliary results: Hitting kernels and killed transitions: measurability checks

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExitTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Check of `hittingKernel`: when `{τ_B < ζ}` and `X_{τ_B}` are measurable, it is
`P_x {τ_B < ζ, X_{τ_B} ∈ dy}`. -/
theorem hittingKernel_apply_of_measurable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    (P : Kernel E Ω) {X : ℝ≥0 → Ω → E} {ζ : Ω → WithTop ℝ≥0} {B : Set E}
    (h : MeasurableSet {ω | hittingPos X B ω < ζ ω})
    (hX : Measurable fun ω ↦ X ((hittingPos X B ω).untopD 0) ω) (x : E) :
    hittingKernel P X ζ B x =
      ((P x).restrict {ω | hittingPos X B ω < ζ ω}).map
        fun ω ↦ X ((hittingPos X B ω).untopD 0) ω := by
  classical
  simp only [hittingKernel, h, ↓reduceDIte, Kernel.map_apply _ hX, Kernel.restrict_apply]

/-- The hitting time of a countable union is the infimum of the hitting times. -/
private lemma hittingPos_iUnion {S Ω : Type*} {X : ℝ≥0 → Ω → S} (B : ℕ → Set S) (ω : Ω) :
    hittingPos X (⋃ n, B n) ω = ⨅ n, hittingPos X (B n) ω := by
  unfold hittingPos
  apply le_antisymm
  · refine le_iInf fun n ↦ sInf_le_sInf (Set.image_mono fun t ht ↦ ?_)
    exact ⟨ht.1, Set.mem_iUnion.2 ⟨n, ht.2⟩⟩
  · refine le_sInf fun a ha ↦ ?_
    obtain ⟨t, ⟨ht0, htB⟩, rfl⟩ := ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 htB
    exact (iInf_le (fun n ↦ sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ X t ω ∈ B n})) n).trans (sInf_le ⟨t, ⟨ht0, hn⟩, rfl⟩)

/-- For continuous paths in a normed space, the hitting time of the intersection of a closed set
with an open set is measurable. -/
theorem measurable_hittingPos_inter {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {D C : Set E} (hD : IsOpen D) (hC : IsClosed C) :
    Measurable (hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ D)) := by
  obtain ⟨G, hGclosed, -, hGunion, -⟩ := hD.exists_iUnion_isClosed
  have hCD : C ∩ D = ⋃ n, C ∩ G n := by
    rw [← hGunion, Set.inter_iUnion]
  have hhit (ω : ContinuousPath E) :
      hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ D) ω =
        ⨅ n, hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ G n) ω := by
    rw [hCD]
    exact hittingPos_iUnion (fun n ↦ C ∩ G n) ω
  have hweakn (n : ℕ) : IsWeaklyOptional (Filtration.pathRightCont (S := E) Continuous)
      (hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ G n)) :=
    Kallenberg.isWeaklyOptional_hittingPos_of_isClosed
      Kallenberg.Internal.LocalTime.adapted_pathRightCont (fun ω ↦ ω.2) (hC.inter (hGclosed n))
  obtain ⟨hweak, -⟩ := Kallenberg.isWeaklyOptional_iInf hweakn
  have hstop := (Kallenberg.isWeaklyOptional_iff
    (𝓕 := Filtration.pathRightCont (S := E) Continuous)
    (τ := fun ω ↦ ⨅ n, hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ G n) ω)).mp hweak
  have hrc : (Filtration.pathRightCont (S := E) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  rw [Filtration.IsRightContinuous.eq
    (𝓕 := Filtration.pathRightCont (S := E) Continuous) (h := hrc)] at hstop
  rw [show hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ D) =
    fun ω ↦ ⨅ n, hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (C ∩ G n) ω from funext hhit]
  exact hstop.measurable'

/-- Check of `hittingKernel`: the measurability conditions hold for continuous paths, for the exit
time from an open set `D` and a subset of `D` that is closed in `D`. -/
theorem measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        hittingPos (fun t ω ↦ ω.1 t) (C ∩ D) ω < domainExitTime D ω} ∧
      Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ω.1 ((hittingPos (fun t ω ↦ ω.1 t) (C ∩ D) ω).untopD 0) := by
  have hτ := measurable_hittingPos_inter hD hC
  refine ⟨measurableSet_lt hτ (measurable_domainExitTime hD), ?_⟩
  exact Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hτ.untopD 0)

/-- Check of `killedTransitionENNReal`: for a bounded, measurable `f ≥ 0` it is
`killedTransition`. -/
theorem ofReal_killedTransition_eq {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    (P : Kernel E Ω) [IsFiniteKernel P] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    (ζ : Ω → WithTop ℝ≥0) (t : ℝ≥0) {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∃ C, ∀ x, f x ≤ C) (x : E) :
    ENNReal.ofReal (killedTransition P X ζ t f x) =
      killedTransitionENNReal P X ζ t (fun y ↦ ENNReal.ofReal (f y)) x := by
  obtain ⟨C, hC⟩ := hfb
  have hC0 : 0 ≤ C := (hf0 x).trans (hC x)
  have hfi : Integrable (fun ω ↦ f (X t ω))
      ((P x).restrict {ω | (t : WithTop ℝ≥0) < ζ ω}) :=
    (integrable_const C).mono (hf.comp (hX t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hf0 _)]
        simpa [Real.norm_of_nonneg hC0] using hC (X t ω))
  exact ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun ω ↦ hf0 _)

end Kallenberg.Internal.PotentialTheory
