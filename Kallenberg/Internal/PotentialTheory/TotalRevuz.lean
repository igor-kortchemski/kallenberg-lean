/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.GreenLoss
public import Kallenberg.Internal.PotentialTheory.TerminalMartingale
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.LocalTime.RevuzMeasures
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `eventually_lt_domainExitTime_ball`
import all Kallenberg.Internal.PotentialTheory.ClockPatching
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Stationary mass by ball exhaustion

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.TotalRevuz

/-- A point `x` belongs to the ball `B(0, n + 1)` once `n` is at least `⌊‖x‖⌋`. -/
private lemma mem_ball_of_floor_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hn : Nat.floor ‖x‖ ≤ n) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
  have h2' : (Nat.floor ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- A point `x` does not belong to the ball `B(0, n + 1)` when `n` is smaller than `⌊‖x‖⌋`. -/
private lemma notMem_ball_of_lt_floor {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hn : n < Nat.floor ‖x‖) :
    x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
  intro hmem
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have h1 : (n : ℝ) + 1 ≤ (Nat.floor ‖x‖ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have h2 : (Nat.floor ‖x‖ : ℝ) ≤ ‖x‖ := by
    simpa using Nat.floor_le (norm_nonneg x)
  linarith

/-- Stopping a continuous additive functional at the exit time of a larger open set increases
its value at time one almost surely. -/
private lemma ae_ofReal_stoppedProcess_mono {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hsub : D₁ ⊆ D₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx₁ : x ∈ D₁) :
    (fun ω => ENNReal.ofReal
      (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D₁) 1 ω)) ≤ᵐ[Q x]
    (fun ω => ENNReal.ofReal
      (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D₂) 1 ω)) := by
  have h1 := (StoppedClock.cutPath (Q := Q) hQ hD₁ hA).2 x hx₁
  have h2 := (StoppedClock.cutPath (Q := Q) hQ hD₂ hA).2 x (hsub hx₁)
  filter_upwards [h1, h2, hA.ae_monotone x] with ω hω1 hω2 hmonoA
  have e1 : stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D₁) 1 ω =
      A (min (1 : WithTop ℝ≥0) (domainExitTime D₁ ω)).untopA ω := by
    rw [hω1 1]
    rfl
  have e2 : stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D₂) 1 ω =
      A (min (1 : WithTop ℝ≥0) (domainExitTime D₂ ω)).untopA ω := by
    rw [hω2 1]
    rfl
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal (hmonoA ?_)
  have hleζ : domainExitTime D₁ ω ≤ domainExitTime D₂ ω :=
    domainExitTime_le_of_subset hsub ω
  exact WithTop.untopA_mono
    (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := (1 : ℝ≥0))) (min_le_left _ _))
    (min_le_min_left _ hleζ)

/-- The mass of the whole space of the Revuz measure of a continuous additive functional of
Brownian motion is the integral over the state space of the expectation of `A_1`. -/
private lemma revuzMeasure_univ_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A Set.univ =
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x := by
  calc
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A Set.univ
        = ∫⁻ y, (1 : ℝ≥0∞) ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A := by
          rw [lintegral_one]
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic (1 : ℝ≥0), (1 : ℝ≥0∞) ∂pathMeasure (fun t ↦ A t ω) ∂Q x :=
          Kallenberg.lintegral_revuzMeasure hQ hA measurable_const
    _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x := by
          refine lintegral_congr fun x => lintegral_congr_ae ?_
          filter_upwards [hA.ae_monotone x, hA.ae_continuous x, hA.ae_zero x] with ω hmono hcont hzero
          rw [setLIntegral_const, one_mul]
          have hspec := Kallenberg.pathMeasure_spec hmono hcont.isRightContinuous
          have hset : Set.Iic (1 : ℝ≥0) = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 1 := by
            ext s
            constructor
            · intro hs
              by_cases h0 : s = 0
              · exact Or.inl h0
              · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
            · rintro (rfl | hs)
              · exact (bot_le : (0 : ℝ≥0) ≤ 1)
              · exact hs.2
          have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 1) := by
            rw [Set.disjoint_left]
            intro s hs1 hs2
            exact hs2.1.ne' hs1
          rw [hset, measure_union hdisj measurableSet_Ioc, hspec.2.1 0,
            Kallenberg.pathJump_zero, ENNReal.ofReal_zero, zero_add, hspec.1 0 1,
            hzero, sub_zero]

/-- The Green-potential loss on a bounded open set `D` equals the occupation-time integral on `D`
of the functional killed at the exit from `D`. -/
private lemma integral_eq_lebesgue {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (ha : IsInducedAdditiveFunctional Q ν A) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    (∫⁻ y in D, ∫⁻ ω, ENNReal.ofReal
        (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D) 1 ω) ∂Q y ∂volume) =
      ∫⁻ y in D, ∫⁻ ω,
        lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν := by
  classical
  let C : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime D)
  have hcut := StoppedClock.cutPath hQ hD ha.isContinuousPathAdditiveFunctional
  have hC_killed : IsKilledAdditiveFunctional Q D C := hcut.1
  have hC_indist : ∀ x ∈ D, Indistinguishable (Q x) C
      (stoppedProcess A (domainExitTime D)) := hcut.2
  let U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := additivePotential Q C 0
  have hU_eq : ∀ x ∈ D, U x = greenPotential Q D ν x := by
    intro x hx
    calc U x = ∫⁻ ω, terminalValue C ω ∂Q x := StoppedClock.total hQ hD hC_killed hx
      _ = ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime D)) ω ∂Q x := by
            refine lintegral_congr_ae ?_
            filter_upwards [hC_indist x hx] with ω hω
            simp only [terminalValue]
            congr 1
            funext t
            exact congrArg ENNReal.ofReal (hω t)
      _ = greenPotential Q D ν x := ha.lintegral_eq D hD hDb x hx
  have hU_fin : ∀ x ∈ D, U x ≠ ∞ := by
    intro x hx
    obtain ⟨K, hK⟩ := hν D hD hDb
    rw [hU_eq x hx]
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hK x hx)
  have hsub : ∀ x ∈ D,
      greenPotential Q D ν x -
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1
          (greenPotential Q D ν) x =
      ∫⁻ ω, ENNReal.ofReal (C 1 ω) ∂Q x := by
    intro x hx
    have hpot := (TerminalMartingale.potential hQ hD hC_killed hU_fin).2 x hx
    have hdecomp : U x = (∫⁻ ω, ENNReal.ofReal (C 1 ω) ∂Q x) +
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1 U x :=
      hpot.2.1 1
    have htrans : killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1 U x =
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1
          (greenPotential Q D ν) x := by
      unfold killedTransitionENNReal
      have hmeasSet : MeasurableSet
          {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (1 : WithTop ℝ≥0) < domainExitTime D ω} :=
        measurableSet_lt measurable_const (measurable_domainExitTime hD)
      have hstart : ∀ᵐ ω ∂Q x, ω.1 0 = x :=
        (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x
      refine setLIntegral_congr_fun_ae hmeasSet ?_
      filter_upwards [hstart] with ω hω0 hmem
      have hmem0 : ω.1 0 ∈ D := by rw [hω0]; exact hx
      have hmemD : ω.1 1 ∈ D :=
        (lt_domainExitTime_iff hD hmem0 1).1 hmem 1 le_rfl
      exact hU_eq _ hmemD
    have huniq : U x = greenPotential Q D ν x := hU_eq x hx
    have huniq_fin : greenPotential Q D ν x ≠ ∞ := huniq ▸ hU_fin x hx
    have hgp_eq : greenPotential Q D ν x = (∫⁻ ω, ENNReal.ofReal (C 1 ω) ∂Q x) +
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1
          (greenPotential Q D ν) x := by
      rw [← huniq, ← htrans]
      exact hdecomp
    exact ENNReal.sub_eq_of_eq_add' huniq_fin hgp_eq
  change (∫⁻ y in D, ∫⁻ ω, ENNReal.ofReal (C 1 ω) ∂Q y ∂volume) = _
  calc
    (∫⁻ y in D, ∫⁻ ω, ENNReal.ofReal (C 1 ω) ∂Q y ∂volume)
        = ∫⁻ x in D, (greenPotential Q D ν x -
            killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) 1
              (greenPotential Q D ν) x) := by
          exact (setLIntegral_congr_fun (μ := volume) hD.measurableSet hsub).symm
    _ = ∫⁻ y in D, ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν :=
          GreenLoss.lintegral_greenPotential_sub_killedTransition_eq_occupation hQ hν hD hDb 1

/-- The total mass of the Revuz measure of a continuous additive functional of Brownian motion
induced by a measure `ν` with bounded Green potentials equals `ν(ℝ^d)`. Identifying the Revuz
measure is a project addition, not part of [kallenberg2021], Proposition 34.32. -/
theorem revuzMeasure_univ_eq_of_isInducedAdditiveFunctional {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (ha : IsInducedAdditiveFunctional Q ν A) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A Set.univ = ν Set.univ := by
  classical
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)
  have hB_open : ∀ n, IsOpen (B n) := fun _ => Metric.isOpen_ball
  have hB_bdd : ∀ n, Bornology.IsBounded (B n) := fun _ => Metric.isBounded_ball
  have hB_sub : ∀ n, B n ⊆ B (n + 1) := by
    intro n
    refine Metric.ball_subset_ball ?_
    have h : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact h
  have hA_caf : IsContinuousPathAdditiveFunctional Q A := ha.isContinuousPathAdditiveFunctional
  let C : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun n => stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime (B n))
  have hC_killed : ∀ n, IsKilledAdditiveFunctional Q (B n) (C n) := fun n =>
    (StoppedClock.cutPath hQ (hB_open n) hA_caf).1
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n =>
    (B n).indicator fun x => ∫⁻ ω, ENNReal.ofReal (C n 1 ω) ∂Q x
  let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n =>
    (B n).indicator fun x => ∫⁻ ω,
      lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ∂Q x
  have hC_meas : ∀ n, Measurable (C n 1) := fun n =>
    ((hC_killed n).adapted 1).mono ((Filtration.pathRightCont Continuous).le 1) le_rfl
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    ((hC_meas n).ennreal_ofReal.lintegral_kernel).indicator (hB_open n).measurableSet
  have hG_meas : ∀ n, Measurable (G n) := fun n =>
    ((GreenLoss.measurable_occupationLength (hB_open n) 1).lintegral_kernel).indicator
      (hB_open n).measurableSet
  have hF_mono : ∀ᵐ x ∂volume, Monotone fun n => F n x := by
    refine ae_of_all _ fun x => ?_
    refine monotone_nat_of_le_succ fun n => ?_
    by_cases hx : x ∈ B n
    · have hx' : x ∈ B (n + 1) := hB_sub n hx
      have hFx : F n x = ∫⁻ ω, ENNReal.ofReal (C n 1 ω) ∂Q x := by
        simp only [F, Set.indicator_of_mem hx]
      have hFx' : F (n + 1) x = ∫⁻ ω, ENNReal.ofReal (C (n + 1) 1 ω) ∂Q x := by
        simp only [F, Set.indicator_of_mem hx']
      rw [hFx, hFx']
      exact lintegral_mono_ae (ae_ofReal_stoppedProcess_mono hQ hA_caf
        (hB_open n) (hB_open (n + 1)) (hB_sub n) hx)
    · have hFn : F n x = 0 := by simp only [F, Set.indicator_of_notMem hx]
      rw [hFn]
      exact zero_le
  have hG_mono : ∀ᵐ x ∂ν, Monotone fun n => G n x := by
    refine ae_of_all _ fun x => ?_
    refine monotone_nat_of_le_succ fun n => ?_
    by_cases hx : x ∈ B n
    · have hx' : x ∈ B (n + 1) := hB_sub n hx
      have hGx : G n x = ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ∂Q x := by
        simp only [G, Set.indicator_of_mem hx]
      have hGx' : G (n + 1) x = ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B (n + 1)) ω} ∂Q x := by
        simp only [G, Set.indicator_of_mem hx']
      rw [hGx, hGx']
      exact lintegral_mono fun ω =>
        measure_mono (fun s ⟨hs1, hsζ⟩ =>
          ⟨hs1, lt_of_lt_of_le hsζ (domainExitTime_le_of_subset (hB_sub n) ω)⟩)
    · have hGn : G n x = 0 := by simp only [G, Set.indicator_of_notMem hx]
      rw [hGn]
      exact zero_le
  have hG_tendsto : ∀ᵐ x ∂ν, Tendsto (fun n => G n x) atTop (𝓝 (1 : ℝ≥0∞)) := by
    refine ae_of_all _ fun x => ?_
    let N0 : ℕ := Nat.floor ‖x‖
    let fG : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
      if n < N0 then 0 else
        lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω}
    have hfG_eq : ∀ n, ∫⁻ ω, fG n ω ∂Q x = G n x := by
      intro n
      by_cases hn : n < N0
      · have h1 : fG n = fun _ => (0 : ℝ≥0∞) := by funext ω; simp [fG, hn]
        have h2 : x ∉ B n := notMem_ball_of_lt_floor hn
        calc ∫⁻ ω, fG n ω ∂Q x = ∫⁻ ω, (0 : ℝ≥0∞) ∂Q x := by rw [h1]
          _ = 0 := lintegral_zero
          _ = G n x := by simp only [G, Set.indicator_of_notMem h2]
      · have hn0 : ¬ n < N0 := hn
        have h1 : fG n = fun ω => lebesgueNNReal
            {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} := by
          funext ω; simp [fG, hn0]
        have hmem : x ∈ B n := mem_ball_of_floor_le (le_of_not_gt hn0)
        calc ∫⁻ ω, fG n ω ∂Q x =
            ∫⁻ ω, lebesgueNNReal
              {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ∂Q x := by rw [h1]
          _ = G n x := by simp only [G, Set.indicator_of_mem hmem]
    have hfG_meas : ∀ n, Measurable (fG n) := by
      intro n
      by_cases hn : n < N0
      · have h1 : fG n = fun _ => (0 : ℝ≥0∞) := by funext ω; simp [fG, hn]
        rw [h1]
        exact measurable_const
      · have hn0 : ¬ n < N0 := hn
        have h1 : fG n = fun ω => lebesgueNNReal
            {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} := by
          funext ω; simp [fG, hn0]
        rw [h1]
        exact GreenLoss.measurable_occupationLength (hB_open n) 1
    have hfG_mono : ∀ᵐ ω ∂Q x, Monotone fun n => fG n ω := by
      refine ae_of_all _ fun ω => ?_
      refine monotone_nat_of_le_succ fun n => ?_
      by_cases hn : n < N0
      · have hzero : fG n ω = 0 := by simp [fG, hn]
        rw [hzero]
        exact zero_le
      · have hn0 : ¬ n < N0 := hn
        have hn1 : ¬ n + 1 < N0 := by omega
        have hle : lebesgueNNReal
              {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ≤
            lebesgueNNReal
              {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B (n + 1)) ω} :=
          measure_mono (fun s ⟨hs1, hsζ⟩ =>
            ⟨hs1, lt_of_lt_of_le hsζ (domainExitTime_le_of_subset (hB_sub n) ω)⟩)
        simpa only [fG, ite_eq_right hn0, ite_eq_right hn1] using hle
    have hfG_tendsto : ∀ᵐ ω ∂Q x, Tendsto (fun n => fG n ω) atTop
        (𝓝 (lebesgueNNReal (Set.Iic (1 : ℝ≥0)))) := by
      refine ae_of_all _ fun ω => ?_
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ClockPatching.eventually_lt_domainExitTime_ball (d := d) ω 1)
      have hev : ∀ᶠ n in atTop, fG n ω = lebesgueNNReal (Set.Iic (1 : ℝ≥0)) := by
        refine eventually_atTop.2 ⟨max N0 N, fun n hn => ?_⟩
        have hn0 : ¬ n < N0 := by omega
        have hnN : N ≤ n := le_trans (le_max_right _ _) hn
        have hset : {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} =
            Set.Iic (1 : ℝ≥0) := by
          ext s
          exact ⟨fun h => h.1, fun hs1 =>
            ⟨hs1, lt_of_le_of_lt (WithTop.coe_le_coe.2 hs1) (hN n hnN)⟩⟩
        simp only [fG, ite_eq_right hn0, hset]
      exact (tendsto_congr' hev).2 tendsto_const_nhds
    have hinnerG : Tendsto (fun n => ∫⁻ ω, fG n ω ∂Q x) atTop
        (𝓝 (∫⁻ ω, lebesgueNNReal (Set.Iic (1 : ℝ≥0)) ∂Q x)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hfG_meas n).aemeasurable) hfG_mono hfG_tendsto
    have hlim : ∫⁻ ω, lebesgueNNReal (Set.Iic (1 : ℝ≥0)) ∂Q x = 1 := by
      have hIic : lebesgueNNReal (Set.Iic (1 : ℝ≥0)) = (1 : ℝ≥0∞) := by
        rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
        norm_num
      have hprob : IsProbabilityMeasure (Q x) :=
        (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
      rw [hIic, lintegral_one, hprob.measure_univ]
    have h1 : Tendsto (fun n => G n x) atTop
        (𝓝 (∫⁻ ω, lebesgueNNReal (Set.Iic (1 : ℝ≥0)) ∂Q x)) :=
      hinnerG.congr' (Eventually.of_forall fun n => hfG_eq n)
    rwa [hlim] at h1
  have hF_tendsto : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x)) := by
    refine ae_of_all _ fun x => ?_
    let N0 : ℕ := Nat.floor ‖x‖
    let fF : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
      if n < N0 then 0 else ENNReal.ofReal (C n 1 ω)
    have hfF_eq : ∀ n, ∫⁻ ω, fF n ω ∂Q x = F n x := by
      intro n
      by_cases hn : n < N0
      · have h1 : fF n = fun _ => (0 : ℝ≥0∞) := by funext ω; simp [fF, hn]
        have h2 : x ∉ B n := notMem_ball_of_lt_floor hn
        calc ∫⁻ ω, fF n ω ∂Q x = ∫⁻ ω, (0 : ℝ≥0∞) ∂Q x := by rw [h1]
          _ = 0 := lintegral_zero
          _ = F n x := by simp only [F, Set.indicator_of_notMem h2]
      · have hn0 : ¬ n < N0 := hn
        have h1 : fF n = fun ω => ENNReal.ofReal (C n 1 ω) := by
          funext ω; simp [fF, hn0]
        have hmem : x ∈ B n := mem_ball_of_floor_le (le_of_not_gt hn0)
        calc ∫⁻ ω, fF n ω ∂Q x = ∫⁻ ω, ENNReal.ofReal (C n 1 ω) ∂Q x := by rw [h1]
          _ = F n x := by simp only [F, Set.indicator_of_mem hmem]
    have hfF_meas : ∀ n, Measurable (fF n) := by
      intro n
      by_cases hn : n < N0
      · have h1 : fF n = fun _ => (0 : ℝ≥0∞) := by funext ω; simp [fF, hn]
        rw [h1]
        exact measurable_const
      · have hn0 : ¬ n < N0 := hn
        have h1 : fF n = fun ω => ENNReal.ofReal (C n 1 ω) := by
          funext ω; simp [fF, hn0]
        rw [h1]
        exact (hC_meas n).ennreal_ofReal
    have hmono_ae : ∀ᵐ ω ∂Q x, ∀ n, N0 ≤ n →
        ENNReal.ofReal (C n 1 ω) ≤ ENNReal.ofReal (C (n + 1) 1 ω) := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : N0 ≤ n
      · have hmem : x ∈ B n := mem_ball_of_floor_le hn
        have hle := ae_ofReal_stoppedProcess_mono hQ hA_caf
          (hB_open n) (hB_open (n + 1)) (hB_sub n) hmem
        filter_upwards [hle] with ω hω _
        exact hω
      · exact Eventually.of_forall fun ω h => absurd h hn
    have hfF_mono : ∀ᵐ ω ∂Q x, Monotone fun n => fF n ω := by
      filter_upwards [hmono_ae] with ω hω
      refine monotone_nat_of_le_succ fun n => ?_
      by_cases hn : n < N0
      · have hzero : fF n ω = 0 := by simp [fF, hn]
        rw [hzero]
        exact zero_le
      · have hn0 : ¬ n < N0 := hn
        have hn1 : ¬ n + 1 < N0 := by omega
        have hnN : N0 ≤ n := le_of_not_gt hn0
        simpa only [fF, ite_eq_right hn0, ite_eq_right hn1] using hω n hnN
    have hC_ev_eq : ∀ᵐ ω ∂Q x, ∃ N : ℕ, ∀ n ≥ N, C n 1 ω = A 1 ω := by
      have hAll : ∀ᵐ ω ∂Q x, ∀ n, N0 ≤ n →
          C n 1 ω = stoppedProcess A (domainExitTime (B n)) 1 ω := by
        refine ae_all_iff.2 fun n => ?_
        by_cases hn : N0 ≤ n
        · have hmem : x ∈ B n := mem_ball_of_floor_le hn
          have hind := (StoppedClock.cutPath hQ (hB_open n) hA_caf).2 x hmem
          filter_upwards [hind] with ω hω _
          exact hω 1
        · exact Eventually.of_forall fun ω h => absurd h hn
      filter_upwards [hAll] with ω hω
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ClockPatching.eventually_lt_domainExitTime_ball (d := d) ω 1)
      have hN' : ∀ n ≥ N, (1 : WithTop ℝ≥0) < domainExitTime (B n) ω := by
        simpa only [B, ClockPatching.ball, WithTop.coe_one] using hN
      refine ⟨max N0 N, fun n hn => ?_⟩
      have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
      have hnN : N ≤ n := le_trans (le_max_right _ _) hn
      rw [hω n hn0]
      simp only [stoppedProcess]
      have hmin : min ((1 : ℝ≥0) : WithTop ℝ≥0) (domainExitTime (B n) ω) = ((1 : ℝ≥0) : WithTop ℝ≥0) :=
        min_eq_left (le_of_lt (hN' n hnN))
      rw [hmin, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
    have hfF_tendsto : ∀ᵐ ω ∂Q x, Tendsto (fun n => fF n ω) atTop
        (𝓝 (ENNReal.ofReal (A 1 ω))) := by
      filter_upwards [hC_ev_eq] with ω hN
      obtain ⟨N, hN⟩ := hN
      have hev : ∀ᶠ n in atTop, fF n ω = ENNReal.ofReal (A 1 ω) := by
        refine eventually_atTop.2 ⟨max N0 N, fun n hn => ?_⟩
        have hn0 : ¬ n < N0 := by omega
        have hnN : N ≤ n := le_trans (le_max_right _ _) hn
        simp only [fF, ite_eq_right hn0, hN n hnN]
      exact (tendsto_congr' hev).2 tendsto_const_nhds
    have hinnerF : Tendsto (fun n => ∫⁻ ω, fF n ω ∂Q x) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hfF_meas n).aemeasurable) hfF_mono hfF_tendsto
    exact hinnerF.congr' (Eventually.of_forall fun n => hfF_eq n)
  have hFG_eq : ∀ n, ∫⁻ x, F n x ∂volume = ∫⁻ x, G n x ∂ν := by
    intro n
    have h1 : ∫⁻ x, F n x ∂volume =
        ∫⁻ x in B n, ∫⁻ ω, ENNReal.ofReal (C n 1 ω) ∂Q x ∂volume :=
      lintegral_indicator (hB_open n).measurableSet
        (fun x => ∫⁻ ω, ENNReal.ofReal (C n 1 ω) ∂Q x)
    have h2 : ∫⁻ x, G n x ∂ν =
        ∫⁻ x in B n, ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ∂Q x ∂ν :=
      lintegral_indicator (hB_open n).measurableSet
        (fun x => ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ 1 ∧ (s : WithTop ℝ≥0) < domainExitTime (B n) ω} ∂Q x)
    rw [h1, h2]
    exact integral_eq_lebesgue hQ hν ha (hB_open n) (hB_bdd n)
  have hG_outer : Tendsto (fun n => ∫⁻ x, G n x ∂ν) atTop (𝓝 (ν Set.univ)) := by
    have h := lintegral_tendsto_of_tendsto_of_monotone
      (μ := ν) (f := G) (F := fun _ => (1 : ℝ≥0∞))
      (fun n => (hG_meas n).aemeasurable) hG_mono hG_tendsto
    simpa only [lintegral_one] using h
  have hF_outer : Tendsto (fun n => ∫⁻ x, F n x ∂volume) atTop
      (𝓝 (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x ∂volume)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (μ := volume) (f := F) (F := fun x => ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x)
      (fun n => (hF_meas n).aemeasurable) hF_mono hF_tendsto
  have hF_outer' : Tendsto (fun n => ∫⁻ x, F n x ∂volume) atTop (𝓝 (ν Set.univ)) :=
    hG_outer.congr' (Eventually.of_forall fun n => (hFG_eq n).symm)
  have hL : ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x ∂volume = ν Set.univ :=
    tendsto_nhds_unique hF_outer hF_outer'
  calc
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A Set.univ
        = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (A 1 ω) ∂Q x ∂volume :=
          revuzMeasure_univ_eq hQ hA_caf
    _ = ν Set.univ := hL

end Kallenberg.Internal.PotentialTheory.TotalRevuz
