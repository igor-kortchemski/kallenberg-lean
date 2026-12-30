/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
public import Kallenberg.Internal.Feller.CharacteristicOperatorFormula

/-! # Exit of a continuous path from a ball

Pathwise facts on the exit time of a ball for a continuous path started at the centre: the path
stays in the closed ball up to the exit time, and this time is the hitting time of the sphere. The
file also has the real forms of `timeToENNReal` and of the Lebesgue measure of the times before a
finite extended time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- On a finite extended time, `timeToENNReal` has the expected real value. -/
lemma toReal_timeToENNReal_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    (timeToENNReal a).toReal = ((a.untopD 0 : ℝ≥0) : ℝ) := by
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 ha
  rfl

/-- On a finite extended time, `timeToENNReal` is `ENNReal.ofReal` of its finite representative. -/
lemma timeToENNReal_eq_ofReal_untopD_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    timeToENNReal a = ENNReal.ofReal ((a.untopD 0 : ℝ≥0) : ℝ) := by
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 ha
  change (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ)
  exact ENNReal.ofReal_coe_nnreal.symm

/-- The Lebesgue measure of the set of times before a finite extended time `a`, as a real number, is
`a`. -/
lemma lebesgueNNReal_real_coe_lt_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    lebesgueNNReal.real {s : ℝ≥0 | (s : WithTop ℝ≥0) < a} = ((a.untopD 0 : ℝ≥0) : ℝ) := by
  rw [Measure.real_def, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt,
    toReal_timeToENNReal_of_ne_top ha]

/-- Up to the exit time from a ball, included, a continuous path started at the centre stays in the
closed ball. -/
lemma mem_closedBall_of_le_domainExitTime_ball {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ domainExitTime (Metric.ball x r) ω) :
    ω.1 s ∈ Metric.closedBall x r := by
  have hstart : ω.1 0 ∈ Metric.ball x r := by
    rw [hω0]
    exact Metric.mem_ball_self hr
  by_cases hs0 : s = 0
  · subst s
    exact Metric.ball_subset_closedBall hstart
  rcases eq_or_lt_of_le hs with heq | hlt
  · have hmem := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart
      (heq ▸ WithTop.coe_lt_top s)
    rw [← heq, WithTop.untopD_coe] at hmem
    exact Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hmem)
  · exact Metric.ball_subset_closedBall
      (domainExitTime_mem_of_lt ω (pos_iff_ne_zero.2 hs0) hlt)

/-- Almost surely, Brownian motion started at the centre of a ball stays in the closed ball up to
its exit time from the ball capped at a natural number, included. -/
lemma ae_mem_closedBall_min_domainExitTime_ball {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) ≤ min (domainExitTime (Metric.ball x r) ω) (((n : ℝ≥0) : WithTop ℝ≥0)) →
      ω.1 s ∈ Metric.closedBall x r := by
  filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0 s hs
  exact mem_closedBall_of_le_domainExitTime_ball x hr ω hω0 (hs.trans (min_le_left _ _))

/-- For a continuous path started at the center, hitting the sphere is the same time as exiting the
open ball. -/
lemma hittingPos_sphere_eq_domainExitTime_ball {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x) :
    hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (Metric.sphere x r) ω = domainExitTime (Metric.ball x r) ω := by
  let τS := hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
    (Metric.sphere x r) ω
  let τ := domainExitTime (Metric.ball x r) ω
  have hstart : ω.1 0 ∈ Metric.ball x r := by rw [hω0]; exact Metric.mem_ball_self hr
  apply le_antisymm
  · change τS ≤ τ
    by_cases hfin : τ < ⊤
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      have hτ : τ = (t : WithTop ℝ≥0) := ht.symm
      have hpos : 0 < τ :=
        ((isTerminalTime_domainExitTime_and_mem_frontier Metric.isOpen_ball).2 ω hstart).1
      have ht0 : 0 < t := by
        rw [hτ] at hpos
        exact WithTop.coe_pos.1 hpos
      have hmem := domainExitTime_mem_frontier_of_mem Metric.isOpen_ball hstart hfin
      change ω.1 ((τ).untopD 0) ∈ frontier (Metric.ball x r) at hmem
      rw [hτ, WithTop.untopD_coe] at hmem
      have hle : τS ≤ (t : WithTop ℝ≥0) := by
        apply sInf_le
        exact ⟨t, ⟨ht0, Metric.frontier_ball_subset_sphere hmem⟩, rfl⟩
      rw [hτ]
      exact hle
    · have htop : τ = ⊤ := top_unique (le_of_not_gt hfin)
      rw [htop]
      exact le_top
  · change τ ≤ τS
    unfold τS τ domainExitTime hittingPos
    apply sInf_le_sInf
    apply Set.image_mono
    rintro t ⟨ht0, htS⟩
    refine ⟨ht0, ?_⟩
    intro hb
    rw [Metric.mem_sphere] at htS
    rw [Metric.mem_ball] at hb
    rw [htS] at hb
    exact (lt_irrefl _ hb).elim

/-- The hitting time of a sphere is measurable on continuous paths. -/
lemma measurable_hittingPos_sphere {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measurable (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (Metric.sphere x r)) := by
  simpa using (measurable_hittingPos_inter (E := EuclideanSpace ℝ (Fin d))
    (D := Set.univ) (C := Metric.sphere x r) isOpen_univ Metric.isClosed_sphere)

end Kallenberg.Internal.PotentialTheory
