/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.LocalTime.FiveTypes
public import Kallenberg.Internal.LocalTime.ClockDrift
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.DenseClock
public import Kallenberg.Internal.LocalTime.FiniteIntensity
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.HoldingClock
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Mathlib.MeasureTheory.Measure.Support
import all Kallenberg.Internal.LocalTime.LastReturn

/-! # Auxiliary results: Assembly across the three regimes

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

The set of visits to `a` is of one of five types. It is not locally finite, since its closure is
perfect. If it is the whole half-line, the excursion law is `0` and the local time is `t`. If it is
a union of intervals with exponential lengths, the local time is a multiple of the time spent at
`a`. If it is nowhere dense, the excursion law is infinite, and the local time comes from the
matching of the long excursions with the marks of a Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Sets of times -/

/-- The closure of a locally finite set of times that contains `0` is not perfect. -/
theorem ClockExistence.not_perfect_closure_of_finite {C : Set ℝ≥0} (h0 : 0 ∈ C) (hfin : ∀ t, (C ∩ Set.Iic t).Finite) :
    ¬ Perfect (closure C) := by
  intro hp
  have hF : ((C ∩ Set.Iic 1) \ {0}).Finite := (hfin 1).subset Set.sdiff_subset
  have hU : Set.Iio (1 : ℝ≥0) ∩ ((C ∩ Set.Iic 1) \ {0})ᶜ ∈ 𝓝 (0 : ℝ≥0) :=
    inter_mem (Iio_mem_nhds one_pos) (hF.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  obtain ⟨y, ⟨⟨hy1, hyF⟩, hyC⟩, hy0⟩ := accPt_iff_nhds.1 (hp.acc 0 (subset_closure h0)) _ hU
  have hy : y ∈ closure (C ∩ Set.Iic 1) :=
    closure_mono (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self) (isOpen_Iio.closure_inter ⟨hyC, hy1⟩)
  rw [(hfin 1).isClosed.closure_eq] at hy
  exact hyF ⟨hy, hy0⟩

/-- The whole half-line has no gaps. -/
theorem ClockExistence.gapStarts_univ : gapStarts (Set.univ : Set ℝ≥0) = ∅ :=
  gapStarts_univ_eq_empty

/-- The support of Lebesgue measure on `ℝ≥0` is the whole half-line. -/
theorem ClockExistence.support_lebesgueNNReal : lebesgueNNReal.support = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (mem_nhdsWithin_of_mem_nhds hU)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
  exact tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hu)

/-! ### The three regimes -/

section Regimes

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

omit [PolishSpace S] [BorelSpace S] in
/-- If almost surely `X` stays at `a` for ever, then the time `t` is an excursion local time for the
excursion law `0`, with the constant `1`. -/
theorem ClockExistence.isExcursionLocalTime_time (h : ∀ᵐ ω ∂P, (X ω).timesAt a = Set.univ) :
    IsExcursionLocalTime 𝓕 P a X 0 1 fun t _ ↦ (t : ℝ) where
  adapted _ := measurable_const
  ae_zero := .of_forall fun _ ↦ NNReal.coe_zero
  ae_monotone := .of_forall fun _ ↦ NNReal.coe_mono
  ae_continuous := .of_forall fun _ ↦ NNReal.continuous_coe
  ae_support_eq := h.mono fun ω hω ↦ by
    rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal, ClockExistence.support_lebesgueNNReal, hω, closure_univ]
  ae_lebesgueNNReal_eq := h.mono fun ω hω t ↦ by
    rw [hω, Set.univ_inter, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, NNReal.coe_one, one_mul, ENNReal.ofReal_coe_nnreal]
  exists_isExcursionPointProcess := by
    refine ⟨Ω, m, P, id, fun _ ↦ 0, MeasurePreserving.id P, Function.surjective_id, inferInstance, ?_, ?_⟩
    · rw [Measure.prod_zero]
      exact Kallenberg.Internal.LevyProcesses.isPoissonProcess_zero
    · filter_upwards [h] with ω hω
      have he : IsEmpty (gapStarts ((X (id ω)).timesAt a)) := by
        rw [id, hω, ClockExistence.gapStarts_univ]
        infer_instance
      rw [Measure.restrict_zero, CadlagPath.excursionPointMeasure, Measure.sum_of_isEmpty]

variable [𝓕.IsRightContinuous]

/-- If the visits to `a` are almost surely nowhere dense without isolated points, and their closure
is almost surely perfect, then there is an excursion local time for every excursion law. -/
theorem ClockExistence.exists_of_isNowhereDense (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hperf : ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt a))) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (h : ∀ᵐ ω ∂P, IsNowhereDense ((X ω).timesAt a) ∧ Preperfect ((X ω).timesAt a)) :
    ∃ (c : ℝ≥0) (L : ℝ≥0 → Ω → ℝ), IsExcursionLocalTime 𝓕 P a X ν c L := by
  have hi : ν Set.univ = ∞ := by
    by_contra hne
    exact FiniteIntensity.not_isFiniteMeasure_of_ae_isNowhereDense_preperfect h𝓕 hX h0 hν h ⟨lt_top_iff_ne_top.2 hne⟩
  obtain ⟨L, hL, hs, hξ⟩ := DenseClock.exists_dense h𝓕 hX h0 hν hi hperf (h.mono fun _ h ↦ h.1)
  obtain ⟨c, hc⟩ := occupation h𝓕 hX h0 hL hs
  exact ⟨c, L, hL.1, hL.2.1.mono fun _ h ↦ h.1, hL.2.1.mono fun _ h ↦ h.2.1, hL.2.1.mono fun _ h ↦ h.2.2.1, hs, hc, hξ⟩

/-- [kallenberg2021], Theorem 29.11 (Lévy, Itô), existence: let `X` start at `a` and be regenerative
at `a`, with the closure of the set of visits to `a` almost surely perfect. Then for every excursion
law `ν` there are a constant `c ≥ 0` and an excursion local time `L`. -/
theorem exists_isExcursionLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hperf : ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt a))) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) :
    ∃ (c : ℝ≥0) (L : ℝ≥0 → Ω → ℝ), IsExcursionLocalTime 𝓕 P a X ν c L := by
  obtain ⟨⟨i, hi, -⟩, -⟩ := Kallenberg.existsUnique_regenerativeSetCase_of_isRegenerativeAt h𝓕 hX h0
  match i, hi with
  | 0, hi =>
    obtain ⟨ω, h1, h2, h3⟩ := (h0.and (hperf.and hi)).exists
    exact (ClockExistence.not_perfect_closure_of_finite h1 h3 h2).elim
  | 1, hi =>
    have huniv : ∀ᵐ ω ∂P, (X ω).timesAt a = Set.univ := hi
    have hcrit : criticalExcursionLength a X P = 0 :=
      (critical_zero_iff_const h0).2 (huniv.mono fun ω h t ↦ (h ▸ Set.mem_univ t : t ∈ (X ω).timesAt a))
    rw [eq_zero_of_criticalExcursionLength_eq_zero hν hcrit]
    exact ⟨1, _, ClockExistence.isExcursionLocalTime_time huniv⟩
  | 2, hi => exact HoldingClock.exists_of_holding h𝓕 hX h0 hν hi
  | 3, hi => exact ClockExistence.exists_of_isNowhereDense h𝓕 hX h0 hperf hν (Eventually.mono hi fun _ h ↦ ⟨h.1, h.2.1⟩)
  | 4, hi => exact ClockExistence.exists_of_isNowhereDense h𝓕 hX h0 hperf hν (Eventually.mono hi fun _ h ↦ ⟨h.1, h.2.1⟩)

end Regimes

end Kallenberg.Internal.LocalTime
