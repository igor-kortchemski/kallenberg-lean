/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.VisitMatching
public import Kallenberg.Internal.PotentialTheory.SegmentOccupation
public import Kallenberg.Internal.PotentialTheory.SingleExcursion
-- `import all` for the private `excursionHittingTime_succ_eq_top`, `excursionQuittingTime_eq_top_of_hittingTime_eq_top`
import all Kallenberg.Internal.PotentialTheory.SingleExcursion
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Auxiliary results: Summing the shifted laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.ExcursionBind

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' F K : Set (EuclideanSpace ℝ (Fin d))}

/-- The event that the `i`-th quitting time (for `b = true`) or hitting time (for `b = false`) of
`K` is finite, with a position in `A`. -/
private def visitEvent (D K A : Set (EuclideanSpace ℝ (Fin d))) (b : Bool) (V : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
  {p | (if b then excursionQuittingTime D V K i p else excursionHittingTime D V K i p) < ⊤ ∧
    p.1 ((if b then excursionQuittingTime D V K i p else excursionHittingTime D V K i p).untopD 0) ∈ A}

/-- The events of a finite hitting or quitting time with a position in a measurable set are
measurable. -/
private lemma measurableSet_visitEvent (hD : IsOpen D) (hD' : IsOpen D') (hK : IsClosed K) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (b : Bool) (i : ℕ) : MeasurableSet (visitEvent D K A b D' i) := by
  obtain ⟨h1, h2⟩ := CountKernels.times hD hD' hK i
  cases b with
  | false => exact (measurableSet_lt h1 measurable_const).inter (RandomEvaluation.eval h1 hA)
  | true => exact (measurableSet_lt h2 measurable_const).inter (RandomEvaluation.eval h2 hA)

/-- The expected number of the finite hitting or quitting times of `K` with a position in `A` is the
integral, for the extended hitting kernel of `F`, of the probability of the same event for the first
excursion in `D` before the exit from `D`. -/
private lemma tsum_visitEvent (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F) (hFD : F ⊆ D)
    (hK : IsCompact K) (hKD : K ⊆ D) (hKF : K ⊆ interior F) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (b : Bool) :
    ∑' i, Q x (visitEvent D K A b D' i) = ∫⁻ y, Q y (visitEvent D K A b D 0) ∂(extendedHittingKernel Q D D' F) x := by
  have hm := measurableSet_visitEvent hD hD' hK.isClosed hA b
  have hJ : Measurable ((visitEvent D K A b D 0).indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_visitEvent hD hD hK.isClosed hA b 0)
  have hτ := fun j ↦ (CountKernels.times hD hD' hF.isClosed j).1
  have htop : ∀ j, MeasurableSet {ω | excursionHittingTime D D' F j ω < ⊤} := fun j ↦ measurableSet_lt (hτ j) measurable_const
  calc ∑' i, Q x (visitEvent D K A b D' i)
      = ∑' i, ∫⁻ ω, (visitEvent D K A b D' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Q x :=
        tsum_congr fun i ↦ (lintegral_indicator_one (hm i)).symm
    _ = ∫⁻ ω, ∑' i, (visitEvent D K A b D' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Q x :=
        (lintegral_tsum fun i ↦ (measurable_const.indicator (hm i)).aemeasurable).symm
    _ = ∫⁻ ω, ∑' j, {ω | excursionHittingTime D D' F j ω < ⊤}.indicator (fun ω ↦ (visitEvent D K A b D 0).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (ω.shift ((excursionHittingTime D D' F j ω).untopD 0))) ω ∂Q x :=
        lintegral_congr fun ω ↦ VisitMatching.matchVisits hD hD' hDD' hF hFD hK hKD hKF ω A b
    _ = ∑' j, ∫⁻ ω in {ω | excursionHittingTime D D' F j ω < ⊤}, (visitEvent D K A b D 0).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (ω.shift ((excursionHittingTime D D' F j ω).untopD 0)) ∂Q x := by
        refine (lintegral_tsum fun j ↦ Measurable.aemeasurable ?_).trans (tsum_congr fun j ↦ lintegral_indicator (htop j) _)
        exact (hJ.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_shift ((hτ j).untopD 0))).indicator (htop j)
    _ = ∫⁻ y, ∫⁻ w, (visitEvent D K A b D 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂Q y ∂(extendedHittingKernel Q D D' F) x :=
        SegmentOccupation.restart hQ hD hD' hDD' hF hFD x hJ
    _ = _ := lintegral_congr fun y ↦ lintegral_indicator_one (measurableSet_visitEvent hD hD hK.isClosed hA b 0)

/-- For `D' = D` only the first excursion counts. -/
private lemma tsum_visitEvent_self (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (y : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (b : Bool) : ∑' i, Q y (visitEvent D K A b D i) = Q y (visitEvent D K A b D 0) := by
  refine tsum_eq_single 0 fun i hi ↦ ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h : visitEvent D K A b D (i + 1) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have hτ := excursionHittingTime_succ_eq_top hD hK hKD ω i
    cases b with
    | false => exact hω.1.ne hτ
    | true => exact hω.1.ne (excursionQuittingTime_eq_top_of_hittingTime_eq_top hτ)
  rw [h, measure_empty]

/-- Let `D ⊆ D'` be open, `F ⊆ D` compact and `K` a compact subset of the interior of `F`. For a
Brownian family, the extended hitting and quitting kernels of `K` are the extended hitting kernel of
`F` followed by the hitting kernel, respectively the quitting kernel, of `K` in `D`. -/
theorem factor (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') (hF : IsCompact F) (hFD : F ⊆ D)
    (hK : IsCompact K) (hKD : K ⊆ D) (hKF : K ⊆ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    extendedHittingKernel Q D D' K x = ((extendedHittingKernel Q D D' F) x).bind
        (hittingKernel Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (domainExitTime D) K) ∧
      extendedQuittingKernel Q D D' K x = ((extendedHittingKernel Q D D' F) x).bind (quittingKernel Q D K) := by
  obtain ⟨h1, h2⟩ := extendedHittingKernel_self_and_extendedQuittingKernel_self Q hD hK.isClosed hKD
  rw [← h1, ← h2]
  constructor
  · refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD' hK.isClosed x hA).1]
    refine (tsum_visitEvent hQ hD hD' hDD' hF hFD hK hKD hKF x hA false).trans (lintegral_congr fun y ↦ ?_)
    rw [(extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD hK.isClosed y hA).1]
    exact (tsum_visitEvent_self hD hK.isClosed hKD y A false).symm
  · refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD' hK.isClosed x hA).2]
    refine (tsum_visitEvent hQ hD hD' hDD' hF hFD hK hKD hKF x hA true).trans (lintegral_congr fun y ↦ ?_)
    rw [(extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD hK.isClosed y hA).2]
    exact (tsum_visitEvent_self hD hK.isClosed hKD y A true).symm

end Kallenberg.Internal.PotentialTheory.ExcursionBind
