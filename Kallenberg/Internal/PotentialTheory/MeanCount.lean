/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.SegmentOccupation
public import Kallenberg.Internal.PotentialTheory.ComponentHeat
-- `import all` for the private `measurable_occupation`
import all Kallenberg.Internal.PotentialTheory.SegmentOccupation
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials
-- `import all` for the private `measurableSet_lt_domainExitTime_pathRightCont`
import all Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Uniform mean number of visits

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace MeanCount

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' F : Set (EuclideanSpace ℝ (Fin d))}

/-- The extended hitting kernel `H_F^{D,D'}` is supported on the compact set `F`: for every starting
point, it gives measure `0` to `Fᶜ`. -/
theorem support (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F)
    (hFD : F ⊆ D) (x : EuclideanSpace ℝ (Fin d)) :
    (extendedHittingKernel Q D D' F) x Fᶜ = 0 := by
  -- `hQ` is kept in the interface of the route; the support argument does not need it.
  have _ := hQ
  have hFc : MeasurableSet Fᶜ := hF.isClosed.measurableSet.compl
  rw [(extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD' hF.isClosed x hFc).1]
  refine ENNReal.tsum_eq_zero.2 fun j ↦ ?_
  have hempty : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      excursionHittingTime D D' F j ω < ⊤ ∧
        ω.1 ((excursionHittingTime D D' F j ω).untopD 0) ∈ Fᶜ} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hτ hmem
    exact hmem ((excursionHittingTime_le_and_exists_notMem hD hDD' hF.isClosed hFD ω j).2.1 hτ).1
  rw [hempty, measure_empty]

/-- For `D ⊆ D'` open and `D'` Greenian, the smaller open set `D` is Greenian. -/
private lemma isGreenian_of_subset (hDD' : D ⊆ D') (hG : IsGreenian Q D') :
    IsGreenian Q D := by
  rcases hG with h3 | hfin
  · exact Or.inl h3
  · refine Or.inr fun x hx ↦ ?_
    filter_upwards [hfin x (hDD' hx)] with ω hω
    exact lt_of_le_of_lt (domainExitTime_le_of_subset hDD' ω) hω

/-- The occupation of a set during the initial unit interval is at most `1`. -/
private lemma initial_cost (A : Set (EuclideanSpace ℝ (Fin d))) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ∫⁻ t in Set.Ico (0 : ℝ≥0) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ≤ 1 := by
  calc ∫⁻ t in Set.Ico (0 : ℝ≥0) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal
      ≤ ∫⁻ _ in Set.Ico (0 : ℝ≥0) 1, (1 : ℝ≥0∞) ∂lebesgueNNReal :=
        lintegral_mono fun t ↦ Set.indicator_le_self A (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t)
    _ = lebesgueNNReal (Set.Ico (0 : ℝ≥0) 1) := by rw [setLIntegral_const, one_mul]
    _ = 1 := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
        norm_num

/-- Splitting the occupation integral of a measurable set at time `1`: the initial part costs at
most `1`, and the rest is the occupation of the shifted path, on the event `{1 < ζ_{D'}}`. -/
private lemma occupation_le_one_add_shift (hD' : IsOpen D') {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω},
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) ≤
      (1 : ℝ≥0∞) + {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (1 : WithTop ℝ≥0) < domainExitTime D' ω}.indicator
        (fun ω ↦ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)},
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((ω.shift 1).1 t) ∂lebesgueNNReal) ω := by
  set Sω : Set ℝ≥0 := {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω}
  have hSmeas : MeasurableSet Sω := measurableSet_lt WithTop.measurable_coe measurable_const
  by_cases h1 : (1 : WithTop ℝ≥0) < domainExitTime D' ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (1 : WithTop ℝ≥0) < domainExitTime D' ω} from h1)]
    have hterm := (isTerminalTime_domainExitTime_and_mem_frontier (D := D') hD').1
    have hζ : domainExitTime D' ω = (1 : ℝ≥0) + domainExitTime D' (ω.shift 1) :=
      hterm.eq_add_shift 1 ω h1
    have hS_eq : Sω = Set.Ico (0 : ℝ≥0) 1 ∪ (Set.Ici (1 : ℝ≥0) ∩ Sω) := by
      ext t
      constructor
      · intro ht
        rcases lt_or_ge t 1 with ht1 | ht1
        · exact Or.inl ⟨zero_le, ht1⟩
        · exact Or.inr ⟨ht1, ht⟩
      · rintro (⟨-, ht⟩ | ⟨-, ht⟩)
        · exact (WithTop.coe_lt_coe.2 ht).trans h1
        · exact ht
    have hmeas_Ici : MeasurableSet (Set.Ici (1 : ℝ≥0)) := measurableSet_Ici
    have hmeas_int : MeasurableSet (Set.Ici (1 : ℝ≥0) ∩ Sω) := hmeas_Ici.inter hSmeas
    have hdisj : Disjoint (Set.Ico (0 : ℝ≥0) 1) (Set.Ici (1 : ℝ≥0) ∩ Sω) := by
      rw [Set.disjoint_left]
      rintro t ⟨-, ht⟩ ⟨ht1, -⟩
      exact (not_lt_of_ge ht1) ht
    have hsplit : (∫⁻ t in Sω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) =
        (∫⁻ t in Set.Ico (0 : ℝ≥0) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) +
          ∫⁻ t in Set.Ici (1 : ℝ≥0) ∩ Sω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal := by
      conv_lhs => rw [hS_eq]
      rw [lintegral_union hmeas_int hdisj]
    have hsecond : (∫⁻ t in Set.Ici (1 : ℝ≥0) ∩ Sω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) =
        ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)},
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((ω.shift 1).1 t) ∂lebesgueNNReal := by
      let G : ℝ≥0 → ℝ≥0∞ := fun t ↦
        (Set.Ici (1 : ℝ≥0) ∩ Sω).indicator (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t)) t
      have hGmeas : Measurable G :=
        ((measurable_one.indicator hA).comp ω.2.measurable).indicator (hmeas_Ici.inter hSmeas)
      have hG_eq1 : (∫⁻ t in Set.Ici (1 : ℝ≥0) ∩ Sω,
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) =
          ∫⁻ t in Set.Ici (1 : ℝ≥0), G t ∂lebesgueNNReal := by
        rw [← lintegral_indicator (hmeas_Ici.inter hSmeas), ← lintegral_indicator hmeas_Ici]
        refine lintegral_congr fun t ↦ ?_
        dsimp only [G]
        by_cases ht : t ∈ Set.Ici (1 : ℝ≥0)
        · by_cases hs : t ∈ Sω
          · have hmem : t ∈ Set.Ici (1 : ℝ≥0) ∩ Sω := ⟨ht, hs⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          · have hmem : t ∉ Set.Ici (1 : ℝ≥0) ∩ Sω := fun h ↦ hs h.2
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem ht, Set.indicator_of_notMem hmem]
        · have hmem : t ∉ Set.Ici (1 : ℝ≥0) ∩ Sω := fun h ↦ ht h.1
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem ht]
      have hSshift : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)} :=
        measurableSet_lt WithTop.measurable_coe measurable_const
      rw [hG_eq1, ← Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right hGmeas 1,
        ← lintegral_indicator hSshift]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [G]
      by_cases hr : (r : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)
      · have hmem : r + 1 ∈ Set.Ici (1 : ℝ≥0) ∩ Sω := by
          refine ⟨?_, ?_⟩
          · exact le_add_of_nonneg_left (a := (1 : ℝ≥0)) (b := r) zero_le
          · change ((r + 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D' ω
            have h1 : ((r + 1 : ℝ≥0) : WithTop ℝ≥0) =
                ((1 : ℝ≥0) : WithTop ℝ≥0) + (r : WithTop ℝ≥0) := by
              rw [add_comm (r : ℝ≥0) 1, WithTop.coe_add]
            rw [h1, hζ, WithTop.add_lt_add_iff_left (WithTop.coe_ne_top (a := (1 : ℝ≥0)))]
            exact hr
        have hrmem : r ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)} := hr
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrmem]
        rfl
      · have hmem : r + 1 ∉ Set.Ici (1 : ℝ≥0) ∩ Sω := by
          intro h
          apply hr
          have hS : ((r + 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D' ω := h.2
          have h1 : ((r + 1 : ℝ≥0) : WithTop ℝ≥0) =
              ((1 : ℝ≥0) : WithTop ℝ≥0) + (r : WithTop ℝ≥0) := by
            rw [add_comm (r : ℝ≥0) 1, WithTop.coe_add]
          rw [h1, hζ, WithTop.add_lt_add_iff_left (WithTop.coe_ne_top (a := (1 : ℝ≥0)))] at hS
          exact hS
        have hrmem : r ∉ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)} := hr
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hrmem]
    calc (∫⁻ t in Sω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal)
        = (∫⁻ t in Set.Ico (0 : ℝ≥0) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) +
            ∫⁻ t in Set.Ici (1 : ℝ≥0) ∩ Sω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal := hsplit
      _ = (∫⁻ t in Set.Ico (0 : ℝ≥0) 1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) +
            ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)},
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((ω.shift 1).1 t) ∂lebesgueNNReal := by
          rw [hsecond]
      _ ≤ 1 + ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' (ω.shift 1)},
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((ω.shift 1).1 t) ∂lebesgueNNReal :=
          add_le_add_left (initial_cost A ω) _
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (1 : WithTop ℝ≥0) < domainExitTime D' ω} from h1)]
    rw [add_zero]
    have hsub : Sω ⊆ Set.Ico (0 : ℝ≥0) 1 := by
      intro t ht
      exact ⟨zero_le, WithTop.coe_lt_coe.1 (lt_of_lt_of_le ht (le_of_not_gt h1))⟩
    exact (lintegral_mono_set hsub).trans (initial_cost A ω)

/-- The extended hitting kernel `H_F^{D,D'}` has a uniform finite total mass when `D'` is Greenian
and `F ⊆ D` is compact. -/
theorem bound (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D')
    (hG : IsGreenian Q D') (hF : IsCompact F) (hFD : F ⊆ D) :
    ∃ C : ℝ≥0, ∀ x : EuclideanSpace ℝ (Fin d),
      (extendedHittingKernel Q D D' F) x Set.univ ≤ C := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · refine ⟨0, fun x ↦ ?_⟩
    have h := support hQ hD hD' hDD' hF hFD x
    simpa using h.le
  · obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R + 1)
    have hAopen : IsOpen A := Metric.isOpen_ball
    have hAbdd : Bornology.IsBounded A := Metric.isBounded_ball
    have hFA : F ⊆ A := hR.trans (Metric.closedBall_subset_ball (by linarith))
    have hFmeas : MeasurableSet F := hF.isClosed.measurableSet
    have hGD : IsGreenian Q D := isGreenian_of_subset hDD' hG
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := A.indicator fun _ ↦ (1 : ℝ≥0∞)
    have hf : Measurable f := measurable_one.indicator hAopen.measurableSet
    let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := greenPotential Q D (volume.restrict A)
    have hv_pos : ∀ y ∈ F, 0 < v y := by
      intro y hy
      have hyD : y ∈ D := hFD hy
      have hyA : y ∈ A := hFA hy
      have hU_open : IsOpen (connectedComponentIn D y ∩ A) :=
        hD.connectedComponentIn.inter hAopen
      have hU_ne : (connectedComponentIn D y ∩ A).Nonempty :=
        ⟨y, mem_connectedComponentIn hyD, hyA⟩
      have hvol : 0 < volume (connectedComponentIn D y ∩ A) :=
        hU_open.measure_pos volume hU_ne
      have hmeas_g : Measurable (greenFunction Q D y) :=
        (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
      have hpos : 0 < ∫⁻ z, greenFunction Q D y z ∂(volume.restrict A) := by
        rw [lintegral_pos_iff_support hmeas_g, Measure.restrict_apply (measurableSet_support hmeas_g)]
        refine lt_of_lt_of_le hvol (measure_mono ?_)
        rintro z ⟨hzcomp, hzA⟩
        refine ⟨?_, hzA⟩
        exact Function.mem_support.2 (ne_of_gt ((ComponentHeat.greenFunction_pos_iff_mem_connectedComponentIn hQ hD hyD z).2 hzcomp))
      exact hpos
    have hv_exc : IsExcessiveOn Q v D := isExcessiveOn_greenPotential hQ hD (volume.restrict A)
    have hv_lsc : LowerSemicontinuousOn v D :=
      ((isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD v).1 hv_exc).2
    obtain ⟨y0, hy0F, hmin⟩ := (hv_lsc.mono hFD).exists_isMinOn hFne hF
    obtain ⟨CD, hCD⟩ := exists_greenPotential_restrict_le hQ hD hGD hAbdd
    have hv0_pos : 0 < v y0 := hv_pos y0 hy0F
    have hv0_lt : v y0 < ⊤ := lt_of_le_of_lt (hCD y0) ENNReal.coe_lt_top
    let δ : ℝ≥0 := (v y0).toNNReal
    have hδ_coe : (δ : ℝ≥0∞) = v y0 := ENNReal.coe_toNNReal hv0_lt.ne
    have hδ_pos : 0 < δ := ENNReal.toNNReal_pos hv0_pos.ne' hv0_lt.ne
    have hδ_le : ∀ y ∈ F, (δ : ℝ≥0∞) ≤ v y := fun y hy ↦ by
      rw [hδ_coe]
      exact (isMinOn_iff.1 hmin) y hy
    obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le hQ hD' hG hAbdd
    let J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω}, f (ω.1 t) ∂lebesgueNNReal
    let b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ∫⁻ ω, J ω ∂Q x
    have hocc_le : ∀ x, ∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x ≤ b x := by
      intro x
      obtain ⟨h, -⟩ := SegmentOccupation.occupy hQ hD hD' hDD' hF hFD x A hAopen.measurableSet
      simpa only [b, J, f, v] using h
    have hdelta_le : ∀ x, (δ : ℝ≥0∞) * (extendedHittingKernel Q D D' F) x Set.univ ≤
        ∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x := by
      intro x
      have hsuppF : (extendedHittingKernel Q D D' F) x Fᶜ = 0 :=
        support hQ hD hD' hDD' hF hFD x
      have huniv : (extendedHittingKernel Q D D' F) x F =
          (extendedHittingKernel Q D D' F) x Set.univ := by
        have h := measure_add_measure_compl (μ := (extendedHittingKernel Q D D' F) x) hFmeas
        rw [hsuppF, add_zero] at h
        exact h
      calc (δ : ℝ≥0∞) * (extendedHittingKernel Q D D' F) x Set.univ
          = (δ : ℝ≥0∞) * (extendedHittingKernel Q D D' F) x F := by rw [huniv]
        _ = ∫⁻ y in F, (δ : ℝ≥0∞) ∂(extendedHittingKernel Q D D' F) x := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in F, v y ∂(extendedHittingKernel Q D D' F) x :=
            setLIntegral_mono' hFmeas fun y hy ↦ hδ_le y hy
        _ ≤ ∫⁻ y, v y ∂(extendedHittingKernel Q D D' F) x := setLIntegral_le_lintegral _ _
    have hJmeas : Measurable J :=
      SegmentOccupation.measurable_occupation hD' hf
    have hb_interior : ∀ y ∈ D', b y ≤ (C : ℝ≥0∞) := by
      intro y hy
      have h1 := (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD' hf hy).1
      have h2 := (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD' hf hy).2
      have hby : b y = greenPotential Q D' (volume.restrict A) y := by
        change (∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω},
          f (ω.1 t) ∂lebesgueNNReal ∂Q y) = _
        rw [h1, ← h2]
        have hf_eq : f = A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
          funext z
          dsimp only [f]
          by_cases hz : z ∈ A
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            simp
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        rw [hf_eq, withDensity_indicator_one hAopen.measurableSet]
      rw [hby]
      exact hC y
    have hb_bound : ∀ x, b x ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) := by
      intro x
      have hprob : IsProbabilityMeasure (Q x) :=
        (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
      let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
        {ω | (1 : WithTop ℝ≥0) < domainExitTime D' ω}
      have hSmeas : MeasurableSet S := measurableSet_lt measurable_const (measurable_domainExitTime hD')
      have hS_stop : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous (1 : ℝ≥0)] S :=
        measurableSet_lt_domainExitTime_pathRightCont hD' 1
      have hshift := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).setLIntegral_shift_const x 1 hS_stop hJmeas
      have hsecond_bound : (∫⁻ ω in S, J (ω.shift 1) ∂Q x) ≤ (C : ℝ≥0∞) := by
        rw [hshift]
        calc (∫⁻ ω in S, ∫⁻ ω', J ω' ∂Q (ω.1 1) ∂Q x)
            ≤ ∫⁻ ω in S, (C : ℝ≥0∞) ∂Q x :=
              setLIntegral_mono' hSmeas fun ω hω ↦
                hb_interior (ω.1 1) (domainExitTime_mem_of_lt ω (by norm_num : (0 : ℝ≥0) < 1) hω)
          _ = (C : ℝ≥0∞) * Q x S := setLIntegral_const S C
          _ ≤ (C : ℝ≥0∞) * 1 := by
              gcongr
              calc Q x S ≤ Q x Set.univ := measure_mono (Set.subset_univ S)
                _ = 1 := hprob.measure_univ
          _ = (C : ℝ≥0∞) := mul_one _
      calc b x = ∫⁻ ω, J ω ∂Q x := rfl
        _ ≤ ∫⁻ ω, ((1 : ℝ≥0∞) + S.indicator (fun ω ↦ J (ω.shift 1)) ω) ∂Q x :=
            lintegral_mono fun ω ↦ by
              simpa only [S, J, f] using occupation_le_one_add_shift hD' hAopen.measurableSet ω
        _ = (∫⁻ ω, (1 : ℝ≥0∞) ∂Q x) + ∫⁻ ω, S.indicator (fun ω ↦ J (ω.shift 1)) ω ∂Q x :=
            lintegral_add_left measurable_const _
        _ = 1 + ∫⁻ ω in S, J (ω.shift 1) ∂Q x := by
            rw [lintegral_const, hprob.measure_univ, mul_one, lintegral_indicator hSmeas]
        _ ≤ 1 + (C : ℝ≥0∞) := add_le_add_right hsecond_bound 1
        _ = ((1 + C : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    refine ⟨(1 + C : ℝ≥0) / δ, fun x ↦ ?_⟩
    have hle : (δ : ℝ≥0∞) * (extendedHittingKernel Q D D' F) x Set.univ ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) :=
      ((hdelta_le x).trans (hocc_le x)).trans (hb_bound x)
    have hfin : (extendedHittingKernel Q D D' F) x Set.univ ≠ ⊤ := by
      intro htop
      have hlt : (δ : ℝ≥0∞) * (extendedHittingKernel Q D D' F) x Set.univ < ⊤ :=
        lt_of_le_of_lt hle ENNReal.coe_lt_top
      rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hδ_pos.ne')] at hlt
      exact lt_irrefl _ hlt
    have htoNN : δ * ((extendedHittingKernel Q D D' F) x Set.univ).toNNReal ≤ 1 + C := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]
      exact hle
    have htoNN_div : ((extendedHittingKernel Q D D' F) x Set.univ).toNNReal ≤ (1 + C : ℝ≥0) / δ := by
      rw [le_div_iff₀ hδ_pos, mul_comm]
      exact htoNN
    rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe]
    exact htoNN_div

end MeanCount

end Kallenberg.Internal.PotentialTheory
