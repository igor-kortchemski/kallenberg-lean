/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.VisitPartition
public import Kallenberg.Internal.PotentialTheory.ExcursionStops
public import Kallenberg.Internal.PotentialTheory.CountKernels
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity

/-! # Auxiliary results: Occupation split by visits

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.SegmentOccupation

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' F : Set (EuclideanSpace ℝ (Fin d))}

/-- The integral of a measurable function for the extended hitting kernel is the sum over `j` of the
expectations of its values at the finite hitting times. -/
private lemma lintegral_extendedHittingKernel (hD : IsOpen D) (hD' : IsOpen D') (hF : IsClosed F)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(extendedHittingKernel Q D D' F) x =
      ∑' j, ∫⁻ ω in {ω | excursionHittingTime D D' F j ω < ⊤}, g (ω.1 ((excursionHittingTime D D' F j ω).untopD 0)) ∂Q x := by
  rw [extendedHittingKernel, Kernel.sum_apply, lintegral_sum_measure]
  refine tsum_congr fun j ↦ ?_
  have hτ := (CountKernels.times hD hD' hF j).1
  have htop : MeasurableSet {ω | excursionHittingTime D D' F j ω < ⊤} := measurableSet_lt hτ measurable_const
  have hev := RandomEvaluation.eval hτ
  rw [valueKernel, dite_eq_left htop, Kernel.map_apply _ hev, Kernel.restrict_apply, lintegral_map hg hev]

/-- Let `D ⊆ D'` be open and `F ⊆ D` compact. For a Brownian family, the sum over `j` of the
expectations of a functional `J ≥ 0` of the path after the `j`-th hitting time of `F`, where this
time is finite, is the integral of `y ↦ E_y J` for the extended hitting kernel. -/
theorem restart (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F) (hFD : F ⊆ D)
    (x : EuclideanSpace ℝ (Fin d)) {J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hj : Measurable J) :
    (∑' j, ∫⁻ ω in {ω | excursionHittingTime D D' F j ω < ⊤}, J (ω.shift ((excursionHittingTime D D' F j ω).untopD 0)) ∂Q x) =
      ∫⁻ y, ∫⁻ w, J w ∂Q y ∂(extendedHittingKernel Q D D' F) x := by
  rw [lintegral_extendedHittingKernel hD hD' hF.isClosed x hj.lintegral_kernel]
  refine tsum_congr fun j ↦ ?_
  have hτ := isStoppingTime_excursionHittingTime hD hD' hDD' hF.isClosed hFD j
  exact (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).setLIntegral_shift x hτ
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iio) (fun ω hω ↦ ne_of_lt hω) hj

/-- The occupation functional before the exit from an open set is a measurable function of the path.
-/
private lemma measurable_occupation (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 t) ∂lebesgueNNReal := by
  have heval : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ p.2.1 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (fun ω ↦ ω.2) (fun t ↦ Internal.LocalTime.measurable_continuousPath_eval t)
  have hS : MeasurableSet {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 | (p.2 : WithTop ℝ≥0) < domainExitTime D p.1} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_snd) ((measurable_domainExitTime hD).comp measurable_fst)
  have h := ((hf.comp (heval.comp measurable_swap)).indicator hS).lintegral_prod_right' (ν := lebesgueNNReal)
  convert h using 2 with ω
  rw [← lintegral_indicator (measurableSet_lt WithTop.measurable_coe measurable_const)]
  rfl

/-- The occupation before the exit from `D`, for the path after a finite `j`-th hitting time, is the
occupation of the original path during the `j`-th piece. -/
private lemma occupation_shift (hD : IsOpen D) (hDD' : D ⊆ D') (hF : IsClosed F) (hFD : F ⊆ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    {ω | excursionHittingTime D D' F j ω < ⊤}.indicator
      (fun ω ↦ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D (ω.shift ((excursionHittingTime D D' F j ω).untopD 0))},
        f ((ω.shift ((excursionHittingTime D D' F j ω).untopD 0)).1 t) ∂lebesgueNNReal) ω =
      ∫⁻ t in VisitPartition.piece D D' F ω j, f (ω.1 t) ∂lebesgueNNReal := by
  have hm := (VisitPartition.partition hD hDD' hF hFD ω).2.1 j
  by_cases hτ : excursionHittingTime D D' F j ω = ⊤
  · have hp : VisitPartition.piece D D' F ω j = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t ht ↦ ?_
      have h := ht.1
      rw [hτ] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top t))
    rw [hp, Measure.restrict_empty, lintegral_zero_measure]
    exact Set.indicator_of_notMem (show ω ∉ {ω | excursionHittingTime D D' F j ω < ⊤} from fun h ↦ ne_of_lt h hτ) _
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτ
    rw [Set.indicator_of_mem (show ω ∈ {ω | excursionHittingTime D D' F j ω < ⊤} from lt_top_iff_ne_top.2 hτ), ← hs, WithTop.untopD_coe,
      ← lintegral_indicator (measurableSet_lt WithTop.measurable_coe measurable_const), ← lintegral_indicator hm]
    have hG : Measurable ((VisitPartition.piece D D' F ω j).indicator fun t ↦ f (ω.1 t)) :=
      (hf.comp ω.2.measurable).indicator hm
    have hmem : ∀ t : ℝ≥0, t ∈ VisitPartition.piece D D' F ω j ↔
        s ≤ t ∧ (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) := fun t ↦ by
      change excursionHittingTime D D' F j ω ≤ t ∧ (t : WithTop ℝ≥0) < _ ↔ _
      rw [iteratedTime_of_eq_coe _ _ hs.symm, ← hs, WithTop.coe_le_coe]
    have h1 := Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right hG s
    rw [← lintegral_indicator measurableSet_Ici, Set.indicator_indicator,
      Set.inter_eq_self_of_subset_right (show VisitPartition.piece D D' F ω j ⊆ Set.Ici s from fun t ht ↦ ((hmem t).1 ht).1)] at h1
    rw [← h1]
    refine lintegral_congr fun r ↦ ?_
    have h2 : r ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D (ω.shift s)} ↔ r + s ∈ VisitPartition.piece D D' F ω j := by
      rw [hmem, WithTop.coe_add, add_comm (r : WithTop ℝ≥0), WithTop.add_lt_add_iff_left WithTop.coe_ne_top]
      exact ⟨fun h ↦ ⟨le_add_self, h⟩, fun h ↦ h.2⟩
    by_cases hr : r + s ∈ VisitPartition.piece D D' F ω j
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (h2.2 hr)]
      rfl
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem fun h ↦ hr (h2.1 h)]

/-- The integral of the Green potential of `1_A` for the extended hitting kernel is the expected
occupation of `A` during the union of the pieces. -/
private lemma lintegral_greenPotential_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F)
    (hFD : F ⊆ D) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))} (ha : MeasurableSet A) :
    ∫⁻ y, greenPotential Q D (volume.restrict A) y ∂(extendedHittingKernel Q D D' F) x =
      ∫⁻ ω, ∫⁻ t in ⋃ j, VisitPartition.piece D D' F ω j, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q x := by
  have hf : Measurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator ha
  have hJ := measurable_occupation hD hf
  have hτ := fun j ↦ (CountKernels.times hD hD' hF.isClosed j).1
  have htop : ∀ j, MeasurableSet {ω | excursionHittingTime D D' F j ω < ⊤} := fun j ↦ measurableSet_lt (hτ j) measurable_const
  have hv : ∀ y ∈ D, greenPotential Q D (volume.restrict A) y =
      ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q y := by
    intro y hy
    obtain ⟨h1, h2⟩ := lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD hf hy
    rw [h1, ← h2]
    congr 1
    exact (withDensity_indicator_one ha).symm
  rw [lintegral_extendedHittingKernel hD hD' hF.isClosed x (measurable_greenPotential hQ hD _)]
  calc _ = ∑' j, ∫⁻ ω in {ω | excursionHittingTime D D' F j ω < ⊤}, (∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D w},
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 t) ∂lebesgueNNReal ∂Q (ω.1 ((excursionHittingTime D D' F j ω).untopD 0))) ∂Q x :=
        tsum_congr fun j ↦ setLIntegral_congr_fun (htop j) fun ω hω ↦
          hv _ (hFD ((excursionHittingTime_le_and_exists_notMem hD hDD' hF.isClosed hFD ω j).2.1 hω).1)
    _ = _ := (lintegral_extendedHittingKernel hD hD' hF.isClosed x hJ.lintegral_kernel).symm
    _ = _ := (restart hQ hD hD' hDD' hF hFD x hJ).symm
    _ = ∑' j, ∫⁻ ω, ∫⁻ t in VisitPartition.piece D D' F ω j, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q x := by
        refine tsum_congr fun j ↦ ?_
        rw [← lintegral_indicator (htop j)]
        exact lintegral_congr fun ω ↦ occupation_shift hD hDD' hF.isClosed hFD hf ω j
    _ = ∫⁻ ω, ∑' j, ∫⁻ t in VisitPartition.piece D D' F ω j, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q x := by
        refine (lintegral_tsum fun j ↦ Measurable.aemeasurable ?_).symm
        have hθ := Kallenberg.Internal.LocalTime.measurable_continuousPath_shift ((hτ j).untopD 0)
        convert (hJ.comp hθ).indicator (htop j) using 1
        exact funext fun ω ↦ (occupation_shift hD hDD' hF.isClosed hFD hf ω j).symm
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        obtain ⟨h1, h2, -⟩ := VisitPartition.partition hD hDD' hF.isClosed hFD ω
        exact (lintegral_iUnion h2 h1 _).symm

/-- Let `D ⊆ D'` be open, `F ⊆ D` compact and `A` measurable. For a Brownian family, the integral of
the Green potential in `D` of `1_A` for the extended hitting kernel is at most the expected time
spent in `A` before the exit from `D'`, with equality if `A ⊆ F`. -/
theorem occupy (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F) (hFD : F ⊆ D)
    (x : EuclideanSpace ℝ (Fin d)) (A : Set (EuclideanSpace ℝ (Fin d))) (ha : MeasurableSet A) :
    let v := greenPotential Q D (volume.restrict A)
    let b := ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω}, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q x
    (∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x) ≤ b ∧ (A ⊆ F → (∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x) = b) := by
  intro v b
  have hle : (∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x) ≤ b := by
    rw [lintegral_greenPotential_eq hQ hD hD' hDD' hF hFD x ha]
    refine lintegral_mono fun ω ↦ lintegral_mono_set (Set.iUnion_subset fun j t ht ↦ ?_)
    exact ((VisitPartition.partition hD hDD' hF.isClosed hFD ω).2.2.1 j t ht).1
  refine ⟨hle, fun hAF ↦ le_antisymm hle ?_⟩
  rw [lintegral_greenPotential_eq hQ hD hD' hDD' hF hFD x ha]
  refine lintegral_mono fun ω ↦ ?_
  obtain ⟨-, h2, -, h4⟩ := VisitPartition.partition hD hDD' hF.isClosed hFD ω
  rw [← lintegral_indicator (measurableSet_lt WithTop.measurable_coe measurable_const), ← lintegral_indicator (MeasurableSet.iUnion h2)]
  have hae : ∀ᵐ t ∂lebesgueNNReal, t ≠ 0 := by
    rw [ae_iff]
    simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  refine lintegral_mono_ae (hae.mono fun t ht ↦ ?_)
  by_cases h : (t : WithTop ℝ≥0) < domainExitTime D' ω ∧ ω.1 t ∈ A
  · obtain ⟨j, hj⟩ := h4 t (pos_iff_ne_zero.2 ht) h.1 (hAF h.2)
    rw [Set.indicator_of_mem (Set.mem_iUnion.2 ⟨j, hj⟩)]
    exact Set.indicator_le_self _ _ t
  · refine le_of_eq_of_le ?_ bot_le
    by_cases h1 : (t : WithTop ℝ≥0) < domainExitTime D' ω
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω} from h1),
        Set.indicator_of_notMem fun h2 ↦ h ⟨h1, h2⟩]
      rfl
    · exact Set.indicator_of_notMem (show t ∉ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω} from h1) _

end Kallenberg.Internal.PotentialTheory.SegmentOccupation
