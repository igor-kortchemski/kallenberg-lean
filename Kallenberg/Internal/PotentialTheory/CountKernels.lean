/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Markov.StrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Kernel.Basic

/-! # Auxiliary results: Measurability and counting formulas

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Excursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace CountKernels

/-- The hitting time of a closed set by a continuous path is measurable. -/
private lemma measurable_hittingPos_closed {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) :
    Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K) := by
  have h : Measurable (domainExitTime (E := EuclideanSpace ℝ (Fin d)) Kᶜ) :=
    measurable_domainExitTime (E := EuclideanSpace ℝ (Fin d)) (D := Kᶜ) hK.isOpen_compl
  convert h using 1
  funext ω
  simp [domainExitTime]

/-- The hitting time of a closed set before the exit from an open set is measurable. -/
private lemma measurable_hittingTimeBeforeExit {d : ℕ} {D' K : Set (EuclideanSpace ℝ (Fin d))}
    (hD' : IsOpen D') (hK : IsClosed K) :
    Measurable (hittingTimeBeforeExit D' K) := by
  unfold hittingTimeBeforeExit
  exact Measurable.ite (measurableSet_lt (measurable_hittingPos_closed hK)
    (measurable_domainExitTime hD')) (measurable_hittingPos_closed hK) measurable_const

/-- The iterated time of measurable random times along shifts of continuous paths is measurable. -/
private lemma measurable_iteratedTime_shift {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {σ τ : ContinuousPath E → WithTop ℝ≥0} (hσ : Measurable σ) (hτ : Measurable τ) :
    Measurable (iteratedTime ContinuousPath.shift σ τ) := by
  have hσu : Measurable fun ω : ContinuousPath E ↦ WithTop.untopD (α := ℝ≥0) 0 (σ ω) :=
    (WithTop.measurable_untopD (0 : ℝ≥0)).comp hσ
  have hshift : Measurable fun ω : ContinuousPath E ↦
      ω.shift (WithTop.untopD (α := ℝ≥0) 0 (σ ω)) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift hσu
  have hτshift : Measurable fun ω : ContinuousPath E ↦
      τ (ω.shift (WithTop.untopD (α := ℝ≥0) 0 (σ ω))) :=
    hτ.comp hshift
  have hcoe : Measurable fun ω : ContinuousPath E ↦
      ((WithTop.untopD (α := ℝ≥0) 0 (σ ω)) : WithTop ℝ≥0) :=
    hσu.withTop_coe
  have hadd : Measurable fun ω : ContinuousPath E ↦
      ((WithTop.untopD (α := ℝ≥0) 0 (σ ω)) : WithTop ℝ≥0) +
        τ (ω.shift (WithTop.untopD (α := ℝ≥0) 0 (σ ω))) := by
    have h_add : Measurable (fun p : (WithTop ℝ≥0) × (WithTop ℝ≥0) ↦ p.1 + p.2) := by
      have h : Measurable (fun p : ENNReal × ENNReal ↦ p.1 + p.2) := measurable_add
      exact h
    exact h_add.comp (hcoe.prodMk hτshift)
  have htop : MeasurableSet {ω : ContinuousPath E | σ ω = ⊤} := by
    have h := hσ (measurableSet_singleton (⊤ : WithTop ℝ≥0))
    convert h using 1
    ext ω
    simp
  have hfun : (fun ω : ContinuousPath E ↦ iteratedTime ContinuousPath.shift σ τ ω) =
      fun ω ↦ if σ ω = ⊤ then (⊤ : WithTop ℝ≥0) else
        ((WithTop.untopD (α := ℝ≥0) 0 (σ ω)) : WithTop ℝ≥0) +
          τ (ω.shift (WithTop.untopD (α := ℝ≥0) 0 (σ ω))) := by
    funext ω
    by_cases h : σ ω = ⊤
    · rw [iteratedTime_of_eq_top _ _ h, ite_eq_left h]
    · have hcoe_eq : ((WithTop.untopD (α := ℝ≥0) 0 (σ ω) : ℝ≥0) : WithTop ℝ≥0) = σ ω := by
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← ht, WithTop.untopD_coe]
      rw [iteratedTime_of_eq_coe _ _ (show σ ω = ↑(WithTop.untopD (α := ℝ≥0) 0 (σ ω)) from hcoe_eq.symm)]
      rw [ite_eq_right h]
  change Measurable fun ω : ContinuousPath E ↦ iteratedTime ContinuousPath.shift σ τ ω
  rw [hfun]
  exact Measurable.ite htop measurable_const hadd

/-- For open sets `D`, `D'` and a closed set `K`, the hitting times and quitting times of the
successive excursions in `D` before the exit from `D'` are measurable. -/
theorem times {d : ℕ} {D D' : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hD' : IsOpen D') {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (j : ℕ) :
    Measurable (excursionHittingTime D D' K j) ∧ Measurable (excursionQuittingTime D D' K j) := by
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK
  have hhit : Measurable (hittingTimeBeforeExit D' K) := measurable_hittingTimeBeforeExit hD' hK
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact hhit
      · simpa only [excursionQuittingTime, excursionHittingTime] using
          measurable_iteratedTime_shift hhit hlast
  | succ j ih =>
      obtain ⟨ih_hit, ih_quit⟩ := ih
      have hstep : Measurable (iteratedTime ContinuousPath.shift (excursionQuittingTime D D' K j)
          (hittingTimeBeforeExit D' K)) := measurable_iteratedTime_shift ih_quit hhit
      have hhit_succ : Measurable (excursionHittingTime D D' K (j + 1)) := by
        simpa only [excursionHittingTime, excursionQuittingTime] using hstep
      have hquit_succ : Measurable (excursionQuittingTime D D' K (j + 1)) :=
        measurable_iteratedTime_shift hhit_succ hlast
      exact ⟨hhit_succ, hquit_succ⟩

end CountKernels

variable {d : ℕ} {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of the extended kernels: they are the expected numbers of the `j` for which `X(τ_j)`,
respectively `X(γ_j)`, is in the set `A`. -/
theorem extendedHittingKernel_apply_and_extendedQuittingKernel_apply
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (hD : IsOpen D) (hD' : IsOpen D')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    extendedHittingKernel Q D D' K x A =
        ∑' j, Q x {ω | excursionHittingTime D D' K j ω < ⊤ ∧ ω.1 ((excursionHittingTime D D' K j ω).untopD 0) ∈ A} ∧
      extendedQuittingKernel Q D D' K x A =
        ∑' j, Q x {ω | excursionQuittingTime D D' K j ω < ⊤ ∧ ω.1 ((excursionQuittingTime D D' K j ω).untopD 0) ∈ A} := by
  have htimes (j : ℕ) :
      Measurable (excursionHittingTime D D' K j) ∧ Measurable (excursionQuittingTime D D' K j) :=
    CountKernels.times hD hD' hK j
  constructor
  · unfold extendedHittingKernel
    rw [Kernel.sum_apply' _ x hA]
    congr 1
    funext j
    exact RandomEvaluation.valueKernel_apply Q (excursionHittingTime D D' K j) (htimes j).1 x hA
  · unfold extendedQuittingKernel
    rw [Kernel.sum_apply' _ x hA]
    congr 1
    funext j
    exact RandomEvaluation.valueKernel_apply Q (excursionQuittingTime D D' K j) (htimes j).2 x hA

end Kallenberg.Internal.PotentialTheory
